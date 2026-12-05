module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.TerrainGeom
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Embedded Shortest-Path Trees on Polyhedral Terrains

Given a polyhedral terrain `T`, a root `o ∈ T.base.outer.region`, and any finite target set
`V₀ ⊆ T.base.outer.region`, this module constructs a finite non-crossing piecewise-linear
shortest-path tree `EmbeddedSPT T o ho V₀` whose edges are straight segments inside single faces of
`T.base` and whose root-to-vertex and LCA-to-vertex paths are global constant-speed shortest paths
on `T.surface`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2103_05931

section EmbeddedSPTDef

/-- **Finite Embedded Shortest-Path Tree**: a finite vertex set `verts ⊆ T.base.outer.region`
containing `{o} ∪ V₀` equipped with a spanning tree `tree` whose edges are non-crossing straight
segments inside single faces of `T.base`, such that every root-to-vertex and LCA-to-vertex tree
path is a global constant-speed shortest path on `T.surface`. -/
structure EmbeddedSPT (T : PolyhedralTerrain) (o : ℂ) (ho : o ∈ T.base.outer.region)
    (V₀ : Finset ℂ) where
  /-- Finite vertex set in `T.base.outer.region`. -/
  verts : Finset ℂ
  /-- Root `o` is a vertex. -/
  root_mem : o ∈ verts
  /-- Every target point in `V₀` is a vertex. -/
  targets_sub : V₀ ⊆ verts
  /-- Every vertex lies in `T.base.outer.region`. -/
  verts_sub : ∀ v ∈ verts, v ∈ T.base.outer.region
  /-- The spanning tree graph on `↥verts`. -/
  tree : SimpleGraph ↥verts
  /-- `tree` is a tree (connected and acyclic). -/
  isTree : tree.IsTree
  /-- Every edge of `tree` lies inside a single triangular face of `T.base`. -/
  edge_in_face : ∀ u v : ↥verts, tree.Adj u v →
    ∃ i : Fin T.base.numFaces, u.1 ∈ T.base.faceSet i ∧ v.1 ∈ T.base.faceSet i
  /-- Every edge of `tree` either lies inside `faceSet i` or its open segment misses `faceSet i`. -/
  edge_face_dichotomy : ∀ (u v : ↥verts) (i : Fin T.base.numFaces), tree.Adj u v →
    (u.1 ∈ T.base.faceSet i ∧ v.1 ∈ T.base.faceSet i) ∨
      Disjoint (openSegment ℝ u.1 v.1) (T.base.faceSet i)
  /-- No vertex of `verts` lies in the open segment of any tree edge. -/
  no_vert_in_openEdge : ∀ u v w : ↥verts, tree.Adj u v → w.1 ∉ openSegment ℝ u.1 v.1
  /-- Distinct tree edges have disjoint open segments. -/
  edges_disjoint_open : ∀ u₁ v₁ u₂ v₂ : ↥verts, tree.Adj u₁ v₁ → tree.Adj u₂ v₂ →
    s(u₁, v₁) ≠ s(u₂, v₂) → Disjoint (openSegment ℝ u₁.1 v₁.1) (openSegment ℝ u₂.1 v₂.1)
  /-- Every vertex `x` has a global constant-speed shortest path from `o` to `x` whose projected
  image is the union of closed segments along the unique tree path from `o` to `x`. -/
  path_isGeodesic : ∀ x : ↥verts,
    ∃ (p : tree.Walk ⟨o, root_mem⟩ x) (γ : ℝ → ↥T.surface),
      p.IsPath ∧
      γ 0 = T.homeomorphBase ⟨o, ho⟩ ∧
      γ 1 = T.homeomorphBase ⟨x.1, verts_sub x.1 x.2⟩ ∧
      ContinuousOn γ (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        T.geodesicDist (γ s) (γ t) = |t - s| * T.geodesicDist (γ 0) (γ 1)) ∧
      (fun t ↦ projFromR3 (γ t).1) '' Set.Icc (0 : ℝ) 1 =
        (if x = ⟨o, root_mem⟩ then {o} else
          ⋃ e ∈ p.edges,
            Sym2.lift ⟨fun a b ↦ segment ℝ a.1 b.1, fun a b ↦ segment_symm ℝ a.1 b.1⟩ e)
  /-- For any `x, y : ↥verts`, the unique tree path `p` from `x` to `y` decomposes at its lowest
  common ancestor `w` into two global constant-speed shortest paths `w ⇝ x` and `w ⇝ y` whose
  projected images cover the tree edges of `p`. -/
  lca_paths_isGeodesic : ∀ x y : ↥verts,
    ∃ (w : ↥verts) (p : tree.Walk x y) (γ₁ γ₂ : ℝ → ↥T.surface),
      p.IsPath ∧
      γ₁ 0 = T.homeomorphBase ⟨w.1, verts_sub w.1 w.2⟩ ∧
      γ₁ 1 = T.homeomorphBase ⟨x.1, verts_sub x.1 x.2⟩ ∧
      ContinuousOn γ₁ (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        T.geodesicDist (γ₁ s) (γ₁ t) = |t - s| * T.geodesicDist (γ₁ 0) (γ₁ 1)) ∧
      γ₂ 0 = T.homeomorphBase ⟨w.1, verts_sub w.1 w.2⟩ ∧
      γ₂ 1 = T.homeomorphBase ⟨y.1, verts_sub y.1 y.2⟩ ∧
      ContinuousOn γ₂ (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        T.geodesicDist (γ₂ s) (γ₂ t) = |t - s| * T.geodesicDist (γ₂ 0) (γ₂ 1)) ∧
      (fun t ↦ projFromR3 (γ₁ t).1) '' Set.Icc (0 : ℝ) 1 ∪
        (fun t ↦ projFromR3 (γ₂ t).1) '' Set.Icc (0 : ℝ) 1 =
        (if x = y then {x.1} else
          ⋃ e ∈ p.edges,
            Sym2.lift ⟨fun a b ↦ segment ℝ a.1 b.1, fun a b ↦ segment_symm ℝ a.1 b.1⟩ e)

end EmbeddedSPTDef

section EmbeddedSPTProof

/-- Tree-consistency between two arc-length geodesics from `o`. -/
private def PairConsistent (T : PolyhedralTerrain) (o : ↥T.surface)
    {u v : ↥T.surface} (α : TerrainArcGeo T o u) (β : TerrainArcGeo T o v) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) (T.geodesicDist o u),
    ∀ t ∈ Set.Icc (0 : ℝ) (T.geodesicDist o v),
      α.curve s = β.curve t → s = t ∧ ∀ r ∈ Set.Icc (0 : ℝ) s, α.curve r = β.curve r

/-- Splicing a finite family of arc-length geodesics from `o` into a pairwise-consistent family. -/
private lemma exists_consistent_family (T : PolyhedralTerrain) (o : ↥T.surface)
    {m : ℕ} (pts : Fin m → ↥T.surface) :
    ∃ (geo : ∀ i : Fin m, TerrainArcGeo T o (pts i)),
      ∀ i j : Fin m, PairConsistent T o (geo i) (geo j) := by
  classical
  induction m with
  | zero => exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨geoPrev, hprev⟩ := ih (fun i : Fin m ↦ pts i.castSucc)
    obtain ⟨β₀⟩ := T.exists_arcGeo o (pts (Fin.last m))
    set L := T.geodesicDist o (pts (Fin.last m))
    have hL : 0 ≤ L := T.geodesicDist_nonneg o _
    by_cases hm0 : m = 0
    · subst hm0
      have huniq : ∀ i : Fin (0 + 1), Fin.last 0 = i := fun i ↦ Fin.ext (by omega)
      refine ⟨fun i ↦ (huniq i) ▸ β₀, fun i j ↦ ?_⟩
      have hij : i = j := Fin.ext (by omega)
      subst hij
      intro s hs t ht heq
      have h1 := ((huniq i) ▸ β₀ : TerrainArcGeo T o (pts i)).dist_from_start hs
      have h2 := ((huniq i) ▸ β₀ : TerrainArcGeo T o (pts i)).dist_from_start ht
      rw [heq] at h1
      exact ⟨by linarith, fun _ _ ↦ rfl⟩
    · let U : Set ↥T.surface :=
        ⋃ i : Fin m, (geoPrev i).curve '' Set.Icc 0 (T.geodesicDist o (pts i.castSucc))
      have hU_comp : IsCompact U := isCompact_iUnion fun i ↦
        isCompact_Icc.image_of_continuousOn (geoPrev i).cont
      let K : Set ℝ := {s ∈ Set.Icc 0 L | β₀.curve s ∈ U}
      have h0K : (0 : ℝ) ∈ K := by
        refine ⟨Set.left_mem_Icc.mpr hL, ?_⟩
        let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
        exact Set.mem_iUnion.mpr ⟨i0, 0, Set.left_mem_Icc.mpr (T.geodesicDist_nonneg o _),
          by rw [(geoPrev i0).start_eq, β₀.start_eq]⟩
      have hK_comp : IsCompact K := by
        have hpre : IsClosed {t : ↥(Set.Icc (0 : ℝ) L) | β₀.curve t.1 ∈ U} :=
          hU_comp.isClosed.preimage (continuousOn_iff_continuous_domRestrict.mp β₀.cont)
        have hK_eq : K = Subtype.val '' {t : ↥(Set.Icc (0 : ℝ) L) | β₀.curve t.1 ∈ U} := by
          ext s; constructor
          · intro hs; exact ⟨⟨s, hs.1⟩, hs.2, rfl⟩
          · rintro ⟨⟨s, hs1⟩, hs2, rfl⟩; exact ⟨hs1, hs2⟩
        rw [hK_eq]
        have : CompactSpace ↥(Set.Icc (0 : ℝ) L) := isCompact_iff_compactSpace.mp isCompact_Icc
        exact hpre.isCompact.image continuous_subtype_val
      have hbddA : BddAbove K := isCompact_Icc.bddAbove.mono fun _ h ↦ h.1
      set sStar : ℝ := sSup K
      have hsStar_K : sStar ∈ K := hK_comp.isClosed.csSup_mem ⟨0, h0K⟩ hbddA
      obtain ⟨iStar, tStar, htStar_icc, htStar_eq⟩ := Set.mem_iUnion.mp hsStar_K.2
      have hts_eq : tStar = sStar := by
        have h1 := (geoPrev iStar).dist_from_start htStar_icc
        have h2 := β₀.dist_from_start hsStar_K.1
        rw [htStar_eq] at h1; linarith
      subst hts_eq
      let βcurve : ℝ → ↥T.surface := fun s ↦
        if s ≤ sStar then (geoPrev iStar).curve s else β₀.curve s
      have hβ_sStar : βcurve sStar = β₀.curve sStar := by simp [βcurve, htStar_eq]
      have hβ_cont : ContinuousOn βcurve (Set.Icc 0 L) := by
        have h1 : ContinuousOn βcurve (Set.Icc 0 sStar) := by
          refine ((geoPrev iStar).cont.mono (Set.Icc_subset_Icc_right htStar_icc.2)).congr ?_
          intro s hs; simp [βcurve, hs.2]
        have h2 : ContinuousOn βcurve (Set.Icc sStar L) := by
          refine (β₀.cont.mono (Set.Icc_subset_Icc_left hsStar_K.1.1)).congr ?_
          intro s hs
          rcases eq_or_lt_of_le hs.1 with rfl | hlt
          · exact hβ_sStar
          · simp [βcurve, not_le.mpr hlt]
        rw [← Set.Icc_union_Icc_eq_Icc hsStar_K.1.1 hsStar_K.1.2]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have hβ_geo : ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L,
          T.geodesicDist (βcurve s) (βcurve t) = |t - s| := by
        suffices hle : ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L, s ≤ t →
            T.geodesicDist (βcurve s) (βcurve t) = t - s by
          intro s hs t ht
          rcases le_total s t with hst | hts
          · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hle s hs t ht hst
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts), T.geodesicDist_comm]
            exact hle t ht s hs hts
        intro s hs t ht hst
        have hdist_o : ∀ r ∈ Set.Icc (0 : ℝ) L, T.geodesicDist o (βcurve r) = r := by
          intro r hr
          by_cases hrs : r ≤ sStar
          · simp only [βcurve, hrs, ↓reduceIte]
            exact (geoPrev iStar).dist_from_start ⟨hr.1, hrs.trans htStar_icc.2⟩
          · simp only [βcurve, hrs, ↓reduceIte]
            exact β₀.dist_from_start hr
        have hlow : t - s ≤ T.geodesicDist (βcurve s) (βcurve t) := by
          have htri := T.geodesicDist_triangle o (βcurve s) (βcurve t)
          rw [hdist_o s hs, hdist_o t ht] at htri
          linarith
        have hup : T.geodesicDist (βcurve s) (βcurve t) ≤ t - s := by
          by_cases hts : t ≤ sStar
          · have hss : s ≤ sStar := hst.trans hts
            simp only [βcurve, hss, hts, ↓reduceIte]
            rw [(geoPrev iStar).isGeo s ⟨hs.1, hss.trans htStar_icc.2⟩
              t ⟨ht.1, hts.trans htStar_icc.2⟩, abs_of_nonneg (sub_nonneg.mpr hst)]
          · by_cases hss : s ≤ sStar
            · have htri := T.geodesicDist_triangle (βcurve s) (βcurve sStar) (βcurve t)
              have h1 : T.geodesicDist (βcurve s) (βcurve sStar) = sStar - s := by
                simp only [βcurve, hss, le_rfl, ↓reduceIte]
                rw [(geoPrev iStar).isGeo s ⟨hs.1, hss.trans htStar_icc.2⟩ sStar htStar_icc,
                  abs_of_nonneg (sub_nonneg.mpr hss)]
              have h2 : T.geodesicDist (βcurve sStar) (βcurve t) = t - sStar := by
                rw [hβ_sStar]
                simp only [βcurve, hts, ↓reduceIte]
                rw [β₀.isGeo sStar hsStar_K.1 t ht, abs_of_nonneg (by linarith)]
              linarith
            · simp only [βcurve, hss, hts, ↓reduceIte]
              rw [β₀.isGeo s hs t ht, abs_of_nonneg (sub_nonneg.mpr hst)]
        exact le_antisymm hup hlow
      let β : TerrainArcGeo T o (pts (Fin.last m)) :=
        { curve := βcurve
          start_eq := by simp [βcurve, hsStar_K.1.1, (geoPrev iStar).start_eq]
          end_eq := by
            change βcurve L = pts (Fin.last m)
            rcases eq_or_lt_of_le hsStar_K.1.2 with heq | hlt
            · rw [← heq, hβ_sStar, heq]; exact β₀.end_eq
            · simp only [βcurve, not_le.mpr hlt, ↓reduceIte]; exact β₀.end_eq
          cont := hβ_cont
          isGeo := hβ_geo }
      let geo : ∀ i : Fin (m + 1), TerrainArcGeo T o (pts i) := Fin.lastCases β geoPrev
      refine ⟨geo, fun i j ↦ ?_⟩
      have hcons_prev_β : ∀ k : Fin m, PairConsistent T o (geoPrev k) β := by
        intro k s hs t ht heq
        have hst : s = t := by
          have h1 := (geoPrev k).dist_from_start hs
          have h2 := β.dist_from_start ht
          rw [heq] at h1; linarith
        subst hst
        have hs_le : s ≤ sStar := by
          by_contra hgt
          have hgt' : sStar < s := not_le.mp hgt
          have hmemK : s ∈ K := by
            refine ⟨ht, Set.mem_iUnion.mpr ⟨k, s, hs, ?_⟩⟩
            have : β.curve s = β₀.curve s := by simp [β, βcurve, hgt]
            rw [← this, heq]
          exact not_lt_of_ge (le_csSup hbddA hmemK) hgt'
        have heq_star : (geoPrev k).curve s = (geoPrev iStar).curve s := by
          simpa [β, βcurve, hs_le] using heq
        have hprev_k := (hprev k iStar s hs s ⟨hs.1, hs_le.trans htStar_icc.2⟩ heq_star).2
        refine ⟨rfl, fun r hr ↦ ?_⟩
        have hr_le : r ≤ sStar := hr.2.trans hs_le
        simpa [β, βcurve, hr_le] using hprev_k r hr
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro s hs t ht heq
          have h1 := (geo (Fin.last m)).dist_from_start hs
          have h2 := (geo (Fin.last m)).dist_from_start ht
          rw [heq] at h1
          exact ⟨by linarith, fun _ _ ↦ rfl⟩
        · dsimp only [geo]; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          intro s hs t ht heq
          have h1 := hcons_prev_β j' t ht s hs heq.symm
          exact ⟨h1.1.symm, fun r hr ↦ (h1.2 r ⟨hr.1, hr.2.trans h1.1.symm.le⟩).symm⟩
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · dsimp only [geo]; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          exact hcons_prev_β i'
        · dsimp only [geo]; simp only [Fin.lastCases_castSucc]
          exact hprev i' j'

/-- If `f` is affine on `[a, b]` and misses `V` on `(a, b)`, then `V` misses
`openSegment ℝ (f a) (f b)`. -/
private lemma openSegment_inter_empty_of_consecutive {V : Finset ℂ}
    {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Set.Icc a b,
      f t = (1 - (t - a) / (b - a)) • f a + ((t - a) / (b - a)) • f b)
    (hno : ∀ t ∈ Set.Ioo a b, f t ∉ V) :
    ∀ z ∈ V, z ∉ openSegment ℝ (f a) (f b) := by
  intro z hz hmem
  rw [openSegment_eq_image] at hmem
  obtain ⟨μ, ⟨h0, h1⟩, hz_eq⟩ := hmem
  let t : ℝ := a + μ * (b - a)
  have hpos : 0 < b - a := sub_pos.mpr hab
  have ht_ioo : t ∈ Set.Ioo a b := ⟨by dsimp [t]; nlinarith, by dsimp [t]; nlinarith⟩
  have hlam : (t - a) / (b - a) = μ := by
    dsimp only [t]
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hpos.ne']
  have hft : f t = z := by
    dsimp only at hz_eq
    rw [hseg t ⟨ht_ioo.1.le, ht_ioo.2.le⟩, hlam, hz_eq]
  exact hno t ht_ioo (hft ▸ hz)

/-- Along an affine reparametrization on `[a, b]`, the image of `(a, b)` is `openSegment`, and the
image of `[a, b]` is `segment`. -/
private lemma image_Ioo_Icc_eq_segment {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Set.Icc a b,
      f t = (1 - (t - a) / (b - a)) • f a + ((t - a) / (b - a)) • f b) :
    f '' Set.Ioo a b = openSegment ℝ (f a) (f b) ∧
    f '' Set.Icc a b = segment ℝ (f a) (f b) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  constructor
  · ext z; constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hseg t ⟨ht.1.le, ht.2.le⟩, openSegment_eq_image]
      exact ⟨(t - a) / (b - a),
        ⟨div_pos (sub_pos.mpr ht.1) hpos, (div_lt_one hpos).mpr (by linarith [ht.2])⟩, rfl⟩
    · intro hz
      rw [openSegment_eq_image] at hz
      obtain ⟨μ, ⟨h0, h1⟩, rfl⟩ := hz
      let t : ℝ := a + μ * (b - a)
      have ht : t ∈ Set.Ioo a b := ⟨by dsimp [t]; nlinarith, by dsimp [t]; nlinarith⟩
      refine ⟨t, ht, ?_⟩
      rw [hseg t ⟨ht.1.le, ht.2.le⟩]
      have hμ : (t - a) / (b - a) = μ := by
        dsimp only [t]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hpos.ne']
      rw [hμ]
  · ext z; constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hseg t ht, segment_eq_image]
      exact ⟨(t - a) / (b - a),
        ⟨div_nonneg (sub_nonneg.mpr ht.1) hpos.le, (div_le_one hpos).mpr (by linarith [ht.2])⟩, rfl⟩
    · intro hz
      rw [segment_eq_image] at hz
      obtain ⟨μ, ⟨h0, h1⟩, rfl⟩ := hz
      let t : ℝ := a + μ * (b - a)
      have ht : t ∈ Set.Icc a b := ⟨by dsimp [t]; nlinarith, by dsimp [t]; nlinarith⟩
      refine ⟨t, ht, ?_⟩
      rw [hseg t ht]
      have hμ : (t - a) / (b - a) = μ := by
        dsimp only [t]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hpos.ne']
      rw [hμ]

/-- Helper: a parent-pointer graph with strictly decreasing real potential `dO` is acyclic. -/
private lemma parent_graph_isAcyclic {α : Type*}
    (root : α) (parent : α → α) (dO : α → ℝ)
    (hpar_lt : ∀ x : α, x ≠ root → dO (parent x) < dO x) :
    let tree : SimpleGraph α :=
      { Adj := fun u v ↦ (u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u hu ↦ by
          rcases hu with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;>
          exact ne_of_lt (hpar_lt u hne) (congrArg dO heq)⟩ }
    tree.IsAcyclic := by
  classical
  intro tree v c hc
  have hdist_ne : ∀ u w : α, tree.Adj u w → dO u ≠ dO w := by
    intro u w hadj
    rcases hadj with ⟨hu, rfl⟩ | ⟨hw, rfl⟩
    · exact ne_of_gt (hpar_lt u hu)
    · exact ne_of_lt (hpar_lt w hw)
  have hne_supp : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨u, hu_mem, hu_max⟩ := c.support.toFinset.exists_max_image dO hne_supp
  have hu_supp : u ∈ c.support := List.mem_toFinset.mp hu_mem
  let c' := c.rotate u hu_supp
  have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hu_supp).mpr hc
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  cases hc'_eq : c' with
  | nil => rw [hc'_eq] at hlen; simp at hlen
  | cons hadj_ua rest =>
    rename_i a
    have ha_c' : a ∈ c'.support := by rw [hc'_eq]; simp
    have ha_supp : a ∈ c.support := (SimpleGraph.Walk.mem_support_rotate_iff c u hu_supp).mp ha_c'
    have hda_lt : dO a < dO u :=
      lt_of_le_of_ne (hu_max a (List.mem_toFinset.mpr ha_supp)) (hdist_ne u a hadj_ua).symm
    cases hc'_rev : c'.reverse with
    | nil =>
      have hlenr := SimpleGraph.Walk.length_reverse c'
      rw [hc'_rev] at hlenr; simp at hlenr; omega
    | cons hadj_ub rest' =>
      rename_i b
      have hb_supp : b ∈ c.support := by
        have : b ∈ c'.reverse.support := by rw [hc'_rev]; simp
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        exact (SimpleGraph.Walk.mem_support_rotate_iff c u hu_supp).mp this
      have hdb_lt : dO b < dO u :=
        lt_of_le_of_ne (hu_max b (List.mem_toFinset.mpr hb_supp)) (hdist_ne u b hadj_ub).symm
      have hua_par : parent u = a := by
        rcases hadj_ua with ⟨_, h⟩ | ⟨ha_ne, h⟩
        · exact h
        · exfalso; exact not_lt_of_gt hda_lt (h ▸ hpar_lt a ha_ne)
      have hub_par : parent u = b := by
        rcases hadj_ub with ⟨_, h⟩ | ⟨hb_ne, h⟩
        · exact h
        · exfalso; exact not_lt_of_gt hdb_lt (h ▸ hpar_lt b hb_ne)
      have hab_eq : a = b := hua_par.symm.trans hub_par
      have hnodup := hc'.edges_nodup
      have hlast : s(u, b) ∈ rest.edges := by
        have hrev_edges : c'.reverse.edges = c'.edges.reverse :=
          SimpleGraph.Walk.edges_reverse c'
        have hhead_rev : c'.edges.reverse.head? = some s(u, b) := by
          rw [← hrev_edges, hc'_rev]; simp
        rw [hc'_eq, SimpleGraph.Walk.edges_cons, List.reverse_cons] at hhead_rev
        have hrest_ne : rest.edges ≠ [] := by
          intro hnil
          have h1 : rest.length = 0 := by rw [← SimpleGraph.Walk.length_edges, hnil]; rfl
          rw [hc'_eq, SimpleGraph.Walk.length_cons, h1] at hlen; omega
        have hrev_ne : rest.edges.reverse ≠ [] := by simpa using hrest_ne
        rw [List.head?_append_of_ne_nil _ hrev_ne] at hhead_rev
        exact List.mem_reverse.mp (List.mem_of_head? hhead_rev)
      rw [hc'_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      exact hnodup.1 (hab_eq ▸ hlast)

/-- Helper: `dropUntil` commutes with `concat` when the target vertex belongs to the prefix walk. -/
private lemma walk_dropUntil_concat {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {u v z w : α} (p : G.Walk u v) (h : G.Adj v z) (hw : w ∈ p.support) :
    (p.concat h).dropUntil w (by rw [SimpleGraph.Walk.support_concat]; simp [hw]) =
      (p.dropUntil w hw).concat h := by
  induction p with
  | nil =>
    rename_i u0
    have hwu : w = u0 := by simpa using hw
    subst hwu
    simp [SimpleGraph.Walk.dropUntil_first]
  | @cons a b c hadj rest ih =>
    by_cases haw : a = w
    · subst haw
      simp [SimpleGraph.Walk.dropUntil_first]
    · have hwrest : w ∈ rest.support := by
        simpa [Ne.symm haw] using hw
      have h1 : ((SimpleGraph.Walk.cons hadj rest).concat h).dropUntil w
          (by rw [SimpleGraph.Walk.support_concat]; exact List.mem_append_left _ hw) =
          (rest.concat h).dropUntil w
            (by rw [SimpleGraph.Walk.support_concat]; exact List.mem_append_left _ hwrest) := by
        change (SimpleGraph.Walk.cons hadj (rest.concat h)).dropUntil w _ = _
        simp only [SimpleGraph.Walk.dropUntil, haw, ↓reduceDIte]
      have h2 : (SimpleGraph.Walk.cons hadj rest).dropUntil w hw =
          rest.dropUntil w hwrest := by
        simp only [SimpleGraph.Walk.dropUntil, haw, ↓reduceDIte]
      rw [h1, h2]
      exact ih h hwrest

/-- Helper: a path from `w` to `w` has no edges. -/
private lemma edges_eq_nil_of_isPath_self {α : Type*} {G : SimpleGraph α} {w : α}
    (p : G.Walk w w) (hp : p.IsPath) : p.edges = [] := by
  cases p with
  | nil => rfl
  | cons hadj rest =>
    exfalso
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 (SimpleGraph.Walk.end_mem_support rest)

/-- Helper: along a walk whose support has strictly increasing `dO`, every vertex in
`q.dropUntil w hw` is either `w` or has strictly larger `dO`. -/
private lemma dropUntil_dO_ge {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (dO : α → ℝ) {a b w : α} (q : G.Walk a b) (hw : w ∈ q.support)
    (hpw : List.Pairwise (fun u v : α ↦ dO u < dO v) q.support) :
    ∀ z ∈ (q.dropUntil w hw).support, w = z ∨ dO w < dO z := by
  induction q with
  | nil =>
    rename_i a0
    intro z hz
    have hwa : w = a0 := by simpa using hw
    subst hwa
    rw [SimpleGraph.Walk.dropUntil_first] at hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact Or.inl hz.symm
  | @cons u v c hadj rest ihq =>
    intro z hz
    by_cases huw : u = w
    · subst huw
      rw [SimpleGraph.Walk.dropUntil_first, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzr
      · exact Or.inl rfl
      · exact Or.inr ((List.pairwise_cons.mp hpw).1 z hzr)
    · have hwrest : w ∈ rest.support := by simpa [Ne.symm huw] using hw
      have hdp : (SimpleGraph.Walk.cons hadj rest).dropUntil w hw =
          rest.dropUntil w hwrest := by
        simp only [SimpleGraph.Walk.dropUntil, huw, ↓reduceDIte]
      rw [hdp] at hz
      exact ihq hwrest (List.pairwise_cons.mp hpw).2 z hz

/-- Helper: branch timestamp `sSup {s | (geo k).curve s = (geo l).curve s}` belongs to that set. -/
private lemma branchTime_mem {T : PolyhedralTerrain} {oS : ↥T.surface} {m : ℕ}
    {pts : Fin m → ↥T.surface} (geo : ∀ i : Fin m, TerrainArcGeo T oS (pts i)) (k l : Fin m) :
    let L := fun i ↦ T.geodesicDist oS (pts i)
    let S := {s ∈ Set.Icc (0 : ℝ) (min (L k) (L l)) | (geo k).curve s = (geo l).curve s}
    sSup S ∈ S := by
  intro L S
  have h0S : (0 : ℝ) ∈ S :=
    ⟨Set.left_mem_Icc.mpr (le_min (T.geodesicDist_nonneg oS _) (T.geodesicDist_nonneg oS _)),
      by rw [(geo k).start_eq, (geo l).start_eq]⟩
  have hS_comp : IsCompact S := by
    have hc1 : ContinuousOn (geo k).curve (Set.Icc 0 (min (L k) (L l))) :=
      (geo k).cont.mono (Set.Icc_subset_Icc_right (min_le_left _ _))
    have hc2 : ContinuousOn (geo l).curve (Set.Icc 0 (min (L k) (L l))) :=
      (geo l).cont.mono (Set.Icc_subset_Icc_right (min_le_right _ _))
    have hcl : IsClosed {t : ↥(Set.Icc (0 : ℝ) (min (L k) (L l))) |
        (geo k).curve t.1 = (geo l).curve t.1} :=
      isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hc1)
        (continuousOn_iff_continuous_domRestrict.mp hc2)
    have hS_eq : S = Subtype.val '' {t : ↥(Set.Icc (0 : ℝ) (min (L k) (L l))) |
        (geo k).curve t.1 = (geo l).curve t.1} := by
      ext s; constructor
      · intro hs; exact ⟨⟨s, hs.1⟩, hs.2, rfl⟩
      · rintro ⟨⟨s, hs1⟩, hs2, rfl⟩; exact ⟨hs1, hs2⟩
    rw [hS_eq]
    have : CompactSpace ↥(Set.Icc (0 : ℝ) (min (L k) (L l))) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    exact hcl.isCompact.image continuous_subtype_val
  exact hS_comp.isClosed.csSup_mem ⟨0, h0S⟩ (isCompact_Icc.bddAbove.mono fun _ h ↦ h.1)

/-- Construction of a finite embedded shortest-path tree `EmbeddedSPT T o ho V₀` for any root `o`
and finite target set `V₀ ⊆ T.base.outer.region`. -/
theorem PolyhedralTerrain.exists_embedded_spt (T : PolyhedralTerrain) (o : ℂ)
    (ho : o ∈ T.base.outer.region) (V₀ : Finset ℂ) (hV₀ : ∀ v ∈ V₀, v ∈ T.base.outer.region) :
    Nonempty (EmbeddedSPT T o ho V₀) := by
  classical
  let oS : ↥T.surface := T.homeomorphBase ⟨o, ho⟩
  let targets : Finset ℂ := insert o V₀
  have htargets_sub : ∀ v ∈ targets, v ∈ T.base.outer.region := fun v hv ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact ho
    · exact hV₀ v hv'
  let idxToPt : Fin targets.card → ↥T.surface := fun k ↦
    let v := targets.equivFin.symm k
    T.homeomorphBase ⟨v.1, htargets_sub v.1 v.2⟩
  obtain ⟨geo, hcons⟩ := exists_consistent_family T oS idxToPt
  let L : Fin targets.card → ℝ := fun k ↦ T.geodesicDist oS (idxToPt k)
  have hL_nonneg : ∀ k, 0 ≤ L k := fun k ↦ T.geodesicDist_nonneg oS _
  let faceEndpts : Fin targets.card → Fin T.base.numFaces → Finset ℝ := fun k i ↦
    let S := {t ∈ Set.Icc (0 : ℝ) (L k) | projFromR3 ((geo k).curve t).1 ∈ T.base.faceSet i}
    if S.Nonempty then {sInf S, sSup S} else ∅
  let branchTime : Fin targets.card → Fin targets.card → ℝ := fun k l ↦
    sSup {s ∈ Set.Icc (0 : ℝ) (min (L k) (L l)) | (geo k).curve s = (geo l).curve s}
  have hbranch_mem := fun k l ↦ branchTime_mem geo k l
  let rawTimes : Fin targets.card → Finset ℝ := fun k ↦
    ({0, L k} : Finset ℝ) ∪ Finset.univ.biUnion (faceEndpts k) ∪ Finset.univ.image (branchTime k)
  have hraw_sub : ∀ k, ∀ t ∈ rawTimes k, t ∈ Set.Icc (0 : ℝ) (L k) := by
    intro k t ht
    rcases Finset.mem_union.mp ht with ht1 | ht2
    · rcases Finset.mem_union.mp ht1 with h0L | hf
      · rcases Finset.mem_insert.mp h0L with rfl | hL'
        · exact Set.left_mem_Icc.mpr (hL_nonneg k)
        · rw [Finset.mem_singleton.mp hL']; exact Set.right_mem_Icc.mpr (hL_nonneg k)
      · obtain ⟨i, _, hti⟩ := Finset.mem_biUnion.mp hf
        dsimp only [faceEndpts] at hti
        split_ifs at hti with hne
        · have hfc := T.geodesic_inter_faceSet_eq_segment (geo k).cont (geo k).isGeo i hne
          rcases Finset.mem_insert.mp hti with rfl | hsup
          · exact hfc.1.1
          · rw [Finset.mem_singleton.mp hsup]; exact hfc.2.1.1
        · exact absurd hti (Finset.notMem_empty _)
    · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp ht2
      have hb := (hbranch_mem k l).1
      exact ⟨hb.1, hb.2.trans (min_le_left _ _)⟩
  let V : Finset ℂ :=
    Finset.univ.biUnion fun k : Fin targets.card ↦
      (rawTimes k).image fun t ↦ projFromR3 ((geo k).curve t).1
  have hV_sub : ∀ v ∈ V, v ∈ T.base.outer.region := by
    intro v hv
    obtain ⟨k, _, hv'⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv'
    exact (T.proj_mem_base _).1
  have htargets_V : targets ⊆ V := by
    intro v hv
    let k := targets.equivFin ⟨v, hv⟩
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨L k, ?_, ?_⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
    · rw [(geo k).end_eq]
      simp [idxToPt, k, T.lift_eq_liftToR3]
  have ho_V : o ∈ V := htargets_V (Finset.mem_insert_self o V₀)
  have hV₀_V : V₀ ⊆ V := fun v hv ↦ htargets_V (Finset.mem_insert_of_mem hv)
  let dO : ↥V → ℝ := fun x ↦ T.geodesicDist oS (T.homeomorphBase ⟨x.1, hV_sub x.1 x.2⟩)
  have hx_on_geo : ∀ x : ↥V, ∃ k : Fin targets.card,
      dO x ≤ L k ∧ (geo k).curve (dO x) = T.homeomorphBase ⟨x.1, hV_sub x.1 x.2⟩ := by
    intro x
    obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp x.2
    obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp hxk
    have ht_icc := hraw_sub k t ht
    have heq_surf : (geo k).curve t = T.homeomorphBase ⟨x.1, hV_sub x.1 x.2⟩ := by
      apply Subtype.ext
      rw [PolyhedralTerrain.homeomorphBase_apply_val, ← htx, (T.proj_mem_base _).2]
    have hdt : dO x = t := by
      change T.geodesicDist oS (T.homeomorphBase ⟨x.1, hV_sub x.1 x.2⟩) = t
      rw [← heq_surf, (geo k).dist_from_start ht_icc]
    exact ⟨k, hdt ▸ ht_icc.2, hdt ▸ heq_surf⟩
  have hgeo_agree_prefix : ∀ {x : ↥V} {k l : Fin targets.card},
      dO x ≤ L k → (geo k).curve (dO x) = T.homeomorphBase ⟨x.1, hV_sub x.1 x.2⟩ →
      dO x ≤ L l → (geo l).curve (dO x) = T.homeomorphBase ⟨x.1, hV_sub x.1 x.2⟩ →
      ∀ r ∈ Set.Icc (0 : ℝ) (dO x), (geo k).curve r = (geo l).curve r := by
    intro x k l hdk hkx hdl hlx r hr
    have hd0 : 0 ≤ dO x := T.geodesicDist_nonneg oS _
    exact (hcons k l (dO x) ⟨hd0, hdk⟩ (dO x) ⟨hd0, hdl⟩ (hkx.trans hlx.symm)).2 r hr
  have hconsec_in_face : ∀ (k : Fin targets.card) {t₁ t₂ : ℝ},
      0 ≤ t₁ → t₁ < t₂ → t₂ ≤ L k →
      (∀ t ∈ Set.Ioo t₁ t₂, projFromR3 ((geo k).curve t).1 ∉ V) →
      ∃ i : Fin T.base.numFaces,
        (∀ t ∈ Set.Icc t₁ t₂, projFromR3 ((geo k).curve t).1 ∈ T.base.faceSet i) ∧
        (∀ t ∈ Set.Icc t₁ t₂, projFromR3 ((geo k).curve t).1 =
          (1 - (t - t₁) / (t₂ - t₁)) • projFromR3 ((geo k).curve t₁).1 +
            ((t - t₁) / (t₂ - t₁)) • projFromR3 ((geo k).curve t₂).1) := by
    intro k t₁ t₂ ht1 ht12 ht2 hno
    let tm : ℝ := (t₁ + t₂) / 2
    have htm_btwn : t₁ < tm ∧ tm < t₂ := ⟨by dsimp [tm]; linarith, by dsimp [tm]; linarith⟩
    have htm_icc : tm ∈ Set.Icc 0 (L k) := ⟨ht1.trans htm_btwn.1.le, htm_btwn.2.le.trans ht2⟩
    have htm_base : projFromR3 ((geo k).curve tm).1 ∈ T.base.outer.region := (T.proj_mem_base _).1
    rw [T.base.cover] at htm_base
    obtain ⟨i, hi_tm⟩ := Set.mem_iUnion.mp htm_base
    have hi_tm' : projFromR3 ((geo k).curve tm).1 ∈ T.base.faceSet i := by
      rwa [T.base.faceSet_eq_convexHull]
    set S := {t ∈ Set.Icc (0 : ℝ) (L k) | projFromR3 ((geo k).curve t).1 ∈ T.base.faceSet i}
    have hne : S.Nonempty := ⟨tm, htm_icc, hi_tm'⟩
    have hfc := T.geodesic_inter_faceSet_eq_segment (geo k).cont (geo k).isGeo i hne
    set a := sInf S
    set b := sSup S
    have ha_V : projFromR3 ((geo k).curve a).1 ∈ V :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨a,
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by
            dsimp only [faceEndpts]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
            exact Finset.mem_insert_self a _⟩)), rfl⟩⟩
    have hb_V : projFromR3 ((geo k).curve b).1 ∈ V :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨b,
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by
            dsimp only [faceEndpts]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩)), rfl⟩⟩
    have htm_ab : tm ∈ Set.Icc a b := hfc.2.2.1 ▸ ⟨htm_icc, hi_tm'⟩
    have ha_le : a ≤ t₁ := by
      by_contra hgt
      exact hno a ⟨not_le.mp hgt, lt_of_le_of_lt htm_ab.1 htm_btwn.2⟩ ha_V
    have hb_ge : t₂ ≤ b := by
      by_contra hlt
      exact hno b ⟨lt_of_lt_of_le htm_btwn.1 htm_ab.2, not_le.mp hlt⟩ hb_V
    have hsub_ab : Set.Icc t₁ t₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc ha_le hb_ge
    refine ⟨i, fun t ht ↦ (hfc.2.2.1.symm ▸ hsub_ab ht).2, fun t ht ↦ ?_⟩
    have hab_lt : a < b := lt_of_le_of_lt ha_le (lt_of_lt_of_le ht12 hb_ge)
    have hba_ne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab_lt)
    have h21_ne : t₂ - t₁ ≠ 0 := ne_of_gt (sub_pos.mpr ht12)
    have h1 := (hfc.2.2.2 t₁ (hsub_ab (Set.left_mem_Icc.mpr ht12.le))).2 hab_lt
    have h2 := (hfc.2.2.2 t₂ (hsub_ab (Set.right_mem_Icc.mpr ht12.le))).2 hab_lt
    have ht_eq := (hfc.2.2.2 t (hsub_ab ht)).2 hab_lt
    rw [ht_eq, h1, h2]
    set l1 := (t₁ - a) / (b - a)
    set l2 := (t₂ - a) / (b - a)
    set lt := (t - a) / (b - a)
    set μ := (t - t₁) / (t₂ - t₁)
    have hμ_id : (1 - μ) * l1 + μ * l2 = lt := by
      simp only [l1, l2, lt, μ]; field_simp; ring
    have hμ_id1 : (1 - μ) * (1 - l1) + μ * (1 - l2) = 1 - lt := by linarith
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    calc (1 - lt) • projFromR3 ((geo k).curve a).1 + lt • projFromR3 ((geo k).curve b).1
        = ((1 - μ) * (1 - l1) + μ * (1 - l2)) • projFromR3 ((geo k).curve a).1 +
            ((1 - μ) * l1 + μ * l2) • projFromR3 ((geo k).curve b).1 := by rw [hμ_id, hμ_id1]
      _ = ((1 - μ) * (1 - l1)) • projFromR3 ((geo k).curve a).1 +
            ((1 - μ) * l1) • projFromR3 ((geo k).curve b).1 +
          ((μ * (1 - l2)) • projFromR3 ((geo k).curve a).1 +
            (μ * l2) • projFromR3 ((geo k).curve b).1) := by
          rw [add_smul, add_smul]; abel
  choose geoIdx hgeoIdx_le hgeoIdx_eq using hx_on_geo
  let strictlyEarlier : ↥V → Finset ↥V := fun x ↦
    Finset.univ.filter fun y : ↥V ↦
      dO y < dO x ∧ (geo (geoIdx x)).curve (dO y) = T.homeomorphBase ⟨y.1, hV_sub y.1 y.2⟩
  have hroot_dO : dO ⟨o, ho_V⟩ = 0 := T.geodesicDist_self oS
  have hdO_pos_of_ne : ∀ x : ↥V, x ≠ ⟨o, ho_V⟩ → 0 < dO x := by
    intro x hx
    refine lt_of_le_of_ne (T.geodesicDist_nonneg oS _) fun h0 ↦ hx ?_
    have hle := T.dist_le_geodesicDist oS (T.homeomorphBase ⟨x.1, hV_sub x.1 x.2⟩)
    have hd0 : dist oS.1 (T.homeomorphBase ⟨x.1, hV_sub x.1 x.2⟩).1 = 0 :=
      le_antisymm (hle.trans_eq h0.symm) dist_nonneg
    have hsurf : oS = T.homeomorphBase ⟨x.1, hV_sub x.1 x.2⟩ := Subtype.ext (dist_eq_zero.mp hd0)
    have hbase := congrArg (fun p ↦ projFromR3 p.1) hsurf
    simp only [oS, PolyhedralTerrain.homeomorphBase_apply_val, T.lift_eq_liftToR3,
      projFromR3_liftToR3] at hbase
    exact Subtype.ext hbase.symm
  have hearlier_ne : ∀ x : ↥V, x ≠ ⟨o, ho_V⟩ → (strictlyEarlier x).Nonempty := by
    intro x hx
    refine ⟨⟨o, ho_V⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rw [hroot_dO]; exact hdO_pos_of_ne x hx
    · rw [hroot_dO, (geo (geoIdx x)).start_eq]
  let parent : ↥V → ↥V := fun x ↦
    if hx : x = ⟨o, ho_V⟩ then ⟨o, ho_V⟩
    else Classical.choose ((strictlyEarlier x).exists_max_image dO (hearlier_ne x hx))
  have hparent_spec : ∀ x : ↥V, x ≠ ⟨o, ho_V⟩ →
      dO (parent x) < dO x ∧
      (geo (geoIdx x)).curve (dO (parent x)) =
        T.homeomorphBase ⟨(parent x).1, hV_sub (parent x).1 (parent x).2⟩ ∧
      ∀ t ∈ Set.Ioo (dO (parent x)) (dO x),
        projFromR3 ((geo (geoIdx x)).curve t).1 ∉ V := by
    intro x hx
    have hch := Classical.choose_spec ((strictlyEarlier x).exists_max_image dO (hearlier_ne x hx))
    have hpar_eq : parent x =
        Classical.choose ((strictlyEarlier x).exists_max_image dO (hearlier_ne x hx)) := by
      simp [parent, hx]
    rw [← hpar_eq] at hch
    have hmem := Finset.mem_filter.mp hch.1
    refine ⟨hmem.2.1, hmem.2.2, fun t ht htV ↦ ?_⟩
    let y : ↥V := ⟨projFromR3 ((geo (geoIdx x)).curve t).1, htV⟩
    have hy_surf : (geo (geoIdx x)).curve t = T.homeomorphBase ⟨y.1, hV_sub y.1 y.2⟩ :=
      Subtype.ext (by
        rw [PolyhedralTerrain.homeomorphBase_apply_val]
        exact (T.proj_mem_base _).2.symm)
    have ht_icc : t ∈ Set.Icc 0 (L (geoIdx x)) :=
      ⟨(T.geodesicDist_nonneg oS _).trans ht.1.le, ht.2.le.trans (hgeoIdx_le x)⟩
    have hdy : dO y = t := by
      change T.geodesicDist oS (T.homeomorphBase ⟨y.1, hV_sub y.1 y.2⟩) = t
      rw [← hy_surf, (geo (geoIdx x)).dist_from_start ht_icc]
    have hy_earl : y ∈ strictlyEarlier x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hdy ▸ ht.2, hdy ▸ hy_surf⟩
    have hle := hch.2 y hy_earl
    linarith [ht.1]
  let tree : SimpleGraph ↥V :=
    { Adj := fun u v ↦ (u ≠ ⟨o, ho_V⟩ ∧ parent u = v) ∨ (v ≠ ⟨o, ho_V⟩ ∧ parent v = u)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u hu ↦ by
        rcases hu with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;>
        exact ne_of_lt (hparent_spec u hne).1 (congrArg dO heq)⟩ }
  -- Reachability from root `o` along `parent` with strictly increasing `dO` and dropUntil images.
  have hreach_root : ∀ n : ℕ, ∀ x : ↥V,
      (Finset.univ.filter (fun y : ↥V ↦ dO y < dO x)).card ≤ n →
      ∃ p : tree.Walk ⟨o, ho_V⟩ x, p.IsPath ∧
        (List.Pairwise (fun a b : ↥V ↦ dO a < dO b) p.support) ∧
        (∀ z ∈ p.support, dO z ≤ dO x ∧
          (geo (geoIdx x)).curve (dO z) = T.homeomorphBase ⟨z.1, hV_sub z.1 z.2⟩) ∧
        (∀ w (hw : w ∈ p.support),
          (fun t ↦ projFromR3 ((geo (geoIdx x)).curve t).1) '' Set.Icc (dO w) (dO x) =
            if w = x then {x.1} else
              ⋃ e ∈ (p.dropUntil w hw).edges, Sym2.lift
                ⟨fun a b ↦ segment ℝ a.1 b.1, fun a b ↦ segment_symm ℝ a.1 b.1⟩ e) := by
    intro n
    induction n with
    | zero =>
      intro x hcard
      have hx_o : x = ⟨o, ho_V⟩ := by
        by_contra hne
        have hpos : 0 < (Finset.univ.filter (fun y : ↥V ↦ dO y < dO x)).card :=
          Finset.card_pos.mpr ⟨⟨o, ho_V⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot_dO.symm ▸ hdO_pos_of_ne x hne⟩⟩
        omega
      subst hx_o
      refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, List.pairwise_singleton _ _,
        ?_, ?_⟩
      · intro z hz
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz
        exact ⟨le_rfl, by rw [hroot_dO, (geo (geoIdx ⟨o, ho_V⟩)).start_eq]⟩
      · intro w hw
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        subst hw
        simp only [hroot_dO, Set.Icc_self, Set.image_singleton,
          (geo (geoIdx ⟨o, ho_V⟩)).start_eq, ↓reduceIte]
        simp [oS, T.lift_eq_liftToR3]
    | succ n ih =>
      intro x hcard
      by_cases hx_o : x = ⟨o, ho_V⟩
      · subst hx_o
        refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, List.pairwise_singleton _ _,
          ?_, ?_⟩
        · intro z hz
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          subst hz
          exact ⟨le_rfl, by rw [hroot_dO, (geo (geoIdx ⟨o, ho_V⟩)).start_eq]⟩
        · intro w hw
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
          subst hw
          simp only [hroot_dO, Set.Icc_self, Set.image_singleton,
            (geo (geoIdx ⟨o, ho_V⟩)).start_eq, ↓reduceIte]
          simp [oS, T.lift_eq_liftToR3]
      · set px := parent x
        have hspec := hparent_spec x hx_o
        have hsub_lt : (Finset.univ.filter (fun y : ↥V ↦ dO y < dO px)) ⊂
            (Finset.univ.filter (fun y : ↥V ↦ dO y < dO x)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y,
            (Finset.mem_filter.mp hy).2.trans hspec.1⟩, fun heq ↦ ?_⟩
          have hmem : px ∈ Finset.univ.filter (fun y : ↥V ↦ dO y < dO x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ px, hspec.1⟩
          rw [← heq] at hmem
          exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
        have hpx_card : (Finset.univ.filter (fun y : ↥V ↦ dO y < dO px)).card ≤ n := by
          have := Finset.card_lt_card hsub_lt; omega
        obtain ⟨p0, hp0_path, hp0_pw, hp0_supp, hp0_drop⟩ := ih px hpx_card
        have hadj : tree.Adj px x := Or.inr ⟨hx_o, rfl⟩
        let p : tree.Walk ⟨o, ho_V⟩ x := p0.concat hadj
        have hx_not_mem : x ∉ p0.support := fun hmem ↦ not_lt_of_ge (hp0_supp x hmem).1 hspec.1
        have hp_path : p.IsPath := hp0_path.concat hx_not_mem hadj
        have hp_pw : List.Pairwise (fun a b : ↥V ↦ dO a < dO b) p.support := by
          rw [SimpleGraph.Walk.support_concat, List.pairwise_append]
          refine ⟨hp0_pw, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
          rw [List.mem_singleton.mp hb]
          exact lt_of_le_of_lt (hp0_supp a ha).1 hspec.1
        have hagree : ∀ r ∈ Set.Icc (0 : ℝ) (dO px),
            (geo (geoIdx x)).curve r = (geo (geoIdx px)).curve r :=
          hgeo_agree_prefix (hspec.1.le.trans (hgeoIdx_le x)) hspec.2.1
            (hgeoIdx_le px) (hgeoIdx_eq px)
        obtain ⟨_, _, hseg_e⟩ := hconsec_in_face (geoIdx x) (T.geodesicDist_nonneg oS _) hspec.1
          (hgeoIdx_le x) hspec.2.2
        have hpx_proj : projFromR3 ((geo (geoIdx x)).curve (dO px)).1 = px.1 := by
          rw [hspec.2.1, PolyhedralTerrain.homeomorphBase_apply_val, T.lift_eq_liftToR3,
            projFromR3_liftToR3]
        have hx_proj : projFromR3 ((geo (geoIdx x)).curve (dO x)).1 = x.1 := by
          rw [hgeoIdx_eq x, PolyhedralTerrain.homeomorphBase_apply_val, T.lift_eq_liftToR3,
            projFromR3_liftToR3]
        have hseg_img : (fun t ↦ projFromR3 ((geo (geoIdx x)).curve t).1) ''
            Set.Icc (dO px) (dO x) = segment ℝ px.1 x.1 := by
          have := (image_Ioo_Icc_eq_segment hspec.1 hseg_e).2
          rwa [hpx_proj, hx_proj] at this
        refine ⟨p, hp_path, hp_pw, ?_, ?_⟩
        · intro z hz
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz0 | rfl
          · have hz_spec := hp0_supp z hz0
            refine ⟨hz_spec.1.trans hspec.1.le, ?_⟩
            rw [hagree (dO z) ⟨T.geodesicDist_nonneg oS _, hz_spec.1⟩]
            exact hz_spec.2
          · exact ⟨le_rfl, hgeoIdx_eq z⟩
        · intro w hw
          by_cases hwx : w = x
          · subst hwx
            simp only [Set.Icc_self, Set.image_singleton, hgeoIdx_eq w, ↓reduceIte]
            simp [T.lift_eq_liftToR3]
          · simp only [hwx, ↓reduceIte]
            have hw0 : w ∈ p0.support := by
              rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
              exact hw.resolve_right hwx
            have hdw_le : dO w ≤ dO px := (hp0_supp w hw0).1
            rw [← Set.Icc_union_Icc_eq_Icc hdw_le hspec.1.le, Set.image_union, hseg_img]
            have hpre_img : (fun t ↦ projFromR3 ((geo (geoIdx x)).curve t).1) ''
                Set.Icc (dO w) (dO px) =
                (fun t ↦ projFromR3 ((geo (geoIdx px)).curve t).1) ''
                  Set.Icc (dO w) (dO px) :=
              Set.image_congr fun t ht ↦ by
                rw [hagree t ⟨(T.geodesicDist_nonneg oS _).trans ht.1, ht.2⟩]
            rw [hpre_img, hp0_drop w hw0, walk_dropUntil_concat p0 hadj hw0,
              SimpleGraph.Walk.edges_concat, List.concat_eq_append]
            by_cases hwpx : w = px
            · subst hwpx
              simp only [↓reduceIte]
              have hnil : (p0.dropUntil px hw0).edges = [] :=
                edges_eq_nil_of_isPath_self (p0.dropUntil px hw0) (hp0_path.dropUntil hw0)
              rw [hnil, List.nil_append]
              simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left, Sym2.lift_mk]
              exact Set.union_eq_right.mpr
                (Set.singleton_subset_iff.mpr (left_mem_segment ℝ px.1 x.1))
            · simp only [hwpx, ↓reduceIte]
              ext z
              simp only [Set.mem_union, Set.mem_iUnion, List.mem_append, List.mem_singleton,
                exists_prop]
              constructor
              · rintro (⟨e, he, hz⟩ | hz)
                · exact ⟨e, Or.inl he, hz⟩
                · exact ⟨s(px, x), Or.inr rfl, by simpa using hz⟩
              · rintro ⟨e, he | rfl, hz⟩
                · exact Or.inl ⟨e, he, hz⟩
                · exact Or.inr (by simpa using hz)
  have hconn : tree.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨o, ho_V⟩, fun x ↦ ?_⟩
    obtain ⟨p, _, _, _, _⟩ := hreach_root (Fintype.card ↥V) x (Finset.card_le_univ _)
    exact ⟨p⟩
  have htree : tree.IsTree :=
    ⟨hconn, parent_graph_isAcyclic ⟨o, ho_V⟩ parent dO (fun x hx ↦ (hparent_spec x hx).1)⟩
  -- Edge geometric properties: single face, face dichotomy, no interior vertices, geodesic data.
  have hedge_props : ∀ u v : ↥V, tree.Adj u v →
      (∃ i : Fin T.base.numFaces, u.1 ∈ T.base.faceSet i ∧ v.1 ∈ T.base.faceSet i) ∧
      (∀ w : ↥V, w.1 ∉ openSegment ℝ u.1 v.1) ∧
      (∃ (k : Fin targets.card) (t₁ t₂ : ℝ),
        0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ L k ∧
        (fun t ↦ projFromR3 ((geo k).curve t).1) '' Set.Ioo t₁ t₂ = openSegment ℝ u.1 v.1 ∧
        (∀ t ∈ Set.Ioo t₁ t₂, projFromR3 ((geo k).curve t).1 ∉ V) ∧
        ({projFromR3 ((geo k).curve t₁).1, projFromR3 ((geo k).curve t₂).1} : Set ℂ) =
          {u.1, v.1}) := by
    intro u v hadj
    suffices hdir : ∀ x : ↥V, x ≠ ⟨o, ho_V⟩ →
        (∃ i : Fin T.base.numFaces, (parent x).1 ∈ T.base.faceSet i ∧ x.1 ∈ T.base.faceSet i) ∧
        (∀ w : ↥V, w.1 ∉ openSegment ℝ (parent x).1 x.1) ∧
        (∃ (k : Fin targets.card) (t₁ t₂ : ℝ),
          0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ L k ∧
          (fun t ↦ projFromR3 ((geo k).curve t).1) '' Set.Ioo t₁ t₂ =
            openSegment ℝ (parent x).1 x.1 ∧
          (∀ t ∈ Set.Ioo t₁ t₂, projFromR3 ((geo k).curve t).1 ∉ V) ∧
          ({projFromR3 ((geo k).curve t₁).1, projFromR3 ((geo k).curve t₂).1} : Set ℂ) =
            {(parent x).1, x.1}) by
      rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · obtain ⟨⟨i, hi1, hi2⟩, hno, k, t1, t2, h0, h12, h2L, himg, hnoV, hpset⟩ := hdir u hu
        refine ⟨⟨i, hi2, hi1⟩, fun w hw ↦ hno w (openSegment_symm ℝ u.1 (parent u).1 ▸ hw),
          k, t1, t2, h0, h12, h2L, by rwa [openSegment_symm], hnoV,
          by rw [hpset, Set.pair_comm]⟩
      · exact hdir v hv
    intro x hx
    have hspec := hparent_spec x hx
    obtain ⟨i, hface, hseg⟩ := hconsec_in_face (geoIdx x) (T.geodesicDist_nonneg oS _) hspec.1
      (hgeoIdx_le x) hspec.2.2
    have hpx_proj : projFromR3 ((geo (geoIdx x)).curve (dO (parent x))).1 = (parent x).1 := by
      rw [hspec.2.1]; simp [T.lift_eq_liftToR3]
    have hx_proj : projFromR3 ((geo (geoIdx x)).curve (dO x)).1 = x.1 := by
      rw [hgeoIdx_eq x]; simp [T.lift_eq_liftToR3]
    refine ⟨⟨i, hpx_proj ▸ hface (dO (parent x)) (Set.left_mem_Icc.mpr hspec.1.le),
      hx_proj ▸ hface (dO x) (Set.right_mem_Icc.mpr hspec.1.le)⟩, ?_,
      geoIdx x, dO (parent x), dO x, T.geodesicDist_nonneg oS _, hspec.1, hgeoIdx_le x, ?_,
      hspec.2.2, by rw [hpx_proj, hx_proj]⟩
    · intro w
      have h1 := openSegment_inter_empty_of_consecutive hspec.1 hseg hspec.2.2 w.1 w.2
      rwa [hpx_proj, hx_proj] at h1
    · have := (image_Ioo_Icc_eq_segment hspec.1 hseg).1
      rwa [hpx_proj, hx_proj] at this
  have hedge_face_dich : ∀ (u v : ↥V) (i : Fin T.base.numFaces), tree.Adj u v →
      (u.1 ∈ T.base.faceSet i ∧ v.1 ∈ T.base.faceSet i) ∨
        Disjoint (openSegment ℝ u.1 v.1) (T.base.faceSet i) := by
    intro u v i hadj
    by_cases hdisj : Disjoint (openSegment ℝ u.1 v.1) (T.base.faceSet i)
    · exact Or.inr hdisj
    · left
      rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨z, hz_seg, hz_face⟩ := hdisj
      obtain ⟨_, _, k, t₁, t₂, ht1, ht12, ht2, himg, hnoV, hpset⟩ := hedge_props u v hadj
      rw [← himg] at hz_seg
      obtain ⟨s, hs, rfl⟩ := hz_seg
      set S := {t ∈ Set.Icc (0 : ℝ) (L k) | projFromR3 ((geo k).curve t).1 ∈ T.base.faceSet i}
      have hne : S.Nonempty := ⟨s, ⟨ht1.trans hs.1.le, hs.2.le.trans ht2⟩, hz_face⟩
      have hfc := T.geodesic_inter_faceSet_eq_segment (geo k).cont (geo k).isGeo i hne
      set a := sInf S
      set b := sSup S
      have ha_V : projFromR3 ((geo k).curve a).1 ∈ V :=
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨a,
          Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by
              dsimp only [faceEndpts]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
              exact Finset.mem_insert_self a _⟩)), rfl⟩⟩
      have hb_V : projFromR3 ((geo k).curve b).1 ∈ V :=
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨b,
          Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by
              dsimp only [faceEndpts]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩)), rfl⟩⟩
      have hs_ab : s ∈ Set.Icc a b := hfc.2.2.1 ▸ ⟨⟨ht1.trans hs.1.le, hs.2.le.trans ht2⟩, hz_face⟩
      have ha_le : a ≤ t₁ := by
        by_contra hgt
        exact hnoV a ⟨not_le.mp hgt, lt_of_le_of_lt hs_ab.1 hs.2⟩ ha_V
      have hb_ge : t₂ ≤ b := by
        by_contra hlt
        exact hnoV b ⟨lt_of_lt_of_le hs.1 hs_ab.2, not_le.mp hlt⟩ hb_V
      have ht1_ab : t₁ ∈ Set.Icc a b := ⟨ha_le, ht12.le.trans hb_ge⟩
      have ht2_ab : t₂ ∈ Set.Icc a b := ⟨ha_le.trans ht12.le, hb_ge⟩
      have ht1_S : projFromR3 ((geo k).curve t₁).1 ∈ T.base.faceSet i :=
        (hfc.2.2.1.symm ▸ ht1_ab).2
      have ht2_S : projFromR3 ((geo k).curve t₂).1 ∈ T.base.faceSet i :=
        (hfc.2.2.1.symm ▸ ht2_ab).2
      have hu_mem : u.1 ∈ ({projFromR3 ((geo k).curve t₁).1,
          projFromR3 ((geo k).curve t₂).1} : Set ℂ) := hpset.symm ▸ Set.mem_insert _ _
      have hv_mem : v.1 ∈ ({projFromR3 ((geo k).curve t₁).1,
          projFromR3 ((geo k).curve t₂).1} : Set ℂ) :=
        hpset.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
      constructor
      · rcases hu_mem with hu | hu <;> rwa [hu]
      · rcases hv_mem with hv | hv <;> rwa [hv]
  have hedges_disj : ∀ u₁ v₁ u₂ v₂ : ↥V, tree.Adj u₁ v₁ → tree.Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) → Disjoint (openSegment ℝ u₁.1 v₁.1) (openSegment ℝ u₂.1 v₂.1) := by
    intro u₁ v₁ u₂ v₂ h1 h2 hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    obtain ⟨_, _, k₁, a₁, b₁, ha1, hab1, hb1, himg1, hno1, hpset1⟩ := hedge_props u₁ v₁ h1
    obtain ⟨_, _, k₂, a₂, b₂, ha2, hab2, hb2, himg2, hno2, hpset2⟩ := hedge_props u₂ v₂ h2
    rw [← himg1] at hz1
    rw [← himg2] at hz2
    obtain ⟨s₁, hs1, hzs1⟩ := hz1
    obtain ⟨s₂, hs2, hzs2⟩ := hz2
    have hsurf_eq : (geo k₁).curve s₁ = (geo k₂).curve s₂ := by
      apply Subtype.ext
      dsimp only at hzs1 hzs2
      rw [← (T.proj_mem_base ((geo k₁).curve s₁)).2, ← (T.proj_mem_base ((geo k₂).curve s₂)).2,
        hzs1, hzs2]
    have hs1_icc : s₁ ∈ Set.Icc 0 (L k₁) := ⟨ha1.trans hs1.1.le, hs1.2.le.trans hb1⟩
    have hs2_icc : s₂ ∈ Set.Icc 0 (L k₂) := ⟨ha2.trans hs2.1.le, hs2.2.le.trans hb2⟩
    have hs_eq : s₁ = s₂ := (hcons k₁ k₂ s₁ hs1_icc s₂ hs2_icc hsurf_eq).1
    subst hs_eq
    set bt := branchTime k₁ k₂
    have hbt_ge : s₁ ≤ bt := by
      have hmem : s₁ ∈ {s ∈ Set.Icc (0 : ℝ) (min (L k₁) (L k₂)) |
          (geo k₁).curve s = (geo k₂).curve s} :=
        ⟨⟨hs1_icc.1, le_min hs1_icc.2 hs2_icc.2⟩, hsurf_eq⟩
      exact le_csSup (isCompact_Icc.bddAbove.mono fun _ h ↦ h.1) hmem
    have hbt_V : projFromR3 ((geo k₁).curve bt).1 ∈ V :=
      Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_univ k₁, Finset.mem_image.mpr ⟨bt,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k₂, Finset.mem_univ k₂, rfl⟩), rfl⟩⟩
    have hb1_le : b₁ ≤ bt := by
      by_contra hlt
      exact hno1 bt ⟨lt_of_lt_of_le hs1.1 hbt_ge, not_le.mp hlt⟩ hbt_V
    have hbt_eq_k2 : (geo k₁).curve bt = (geo k₂).curve bt := (hbranch_mem k₁ k₂).2
    have hb2_le : b₂ ≤ bt := by
      by_contra hlt
      exact hno2 bt ⟨lt_of_lt_of_le hs2.1 hbt_ge, not_le.mp hlt⟩ (hbt_eq_k2 ▸ hbt_V)
    have hagree_bt : ∀ r ∈ Set.Icc (0 : ℝ) bt, (geo k₁).curve r = (geo k₂).curve r :=
      (hcons k₁ k₂ bt ⟨(hbranch_mem k₁ k₂).1.1, (hbranch_mem k₁ k₂).1.2.trans (min_le_left _ _)⟩
        bt ⟨(hbranch_mem k₁ k₂).1.1, (hbranch_mem k₁ k₂).1.2.trans (min_le_right _ _)⟩
        hbt_eq_k2).2
    have hmemV_of_pair : ∀ {p : ℂ} {u v : ↥V}, p ∈ ({u.1, v.1} : Set ℂ) → p ∈ V := by
      rintro p u v (rfl | rfl)
      · exact u.2
      · exact v.2
    have ha1_V : projFromR3 ((geo k₁).curve a₁).1 ∈ V :=
      hmemV_of_pair (hpset1 ▸ Set.mem_insert _ _)
    have hb1_V : projFromR3 ((geo k₁).curve b₁).1 ∈ V :=
      hmemV_of_pair (hpset1 ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have ha2_V : projFromR3 ((geo k₂).curve a₂).1 ∈ V :=
      hmemV_of_pair (hpset2 ▸ Set.mem_insert _ _)
    have hb2_V : projFromR3 ((geo k₂).curve b₂).1 ∈ V :=
      hmemV_of_pair (hpset2 ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have ha_eq : a₁ = a₂ := by
      apply le_antisymm
      · by_contra hgt
        have h1' : (geo k₁).curve a₁ = (geo k₂).curve a₁ :=
          hagree_bt a₁ ⟨ha1, hab1.le.trans hb1_le⟩
        exact hno2 a₁ ⟨not_le.mp hgt, hs1.1.trans hs2.2⟩ (h1' ▸ ha1_V)
      · by_contra hgt
        have h1' : (geo k₁).curve a₂ = (geo k₂).curve a₂ :=
          hagree_bt a₂ ⟨ha2, hab2.le.trans hb2_le⟩
        exact hno1 a₂ ⟨not_le.mp hgt, hs2.1.trans hs1.2⟩ (h1'.symm ▸ ha2_V)
    have hb_eq : b₁ = b₂ := by
      apply le_antisymm
      · by_contra hgt
        have h1' : (geo k₁).curve b₂ = (geo k₂).curve b₂ :=
          hagree_bt b₂ ⟨ha2.trans hab2.le, hb2_le⟩
        exact hno1 b₂ ⟨hs1.1.trans hs2.2, not_le.mp hgt⟩ (h1'.symm ▸ hb2_V)
      · by_contra hgt
        have h1' : (geo k₁).curve b₁ = (geo k₂).curve b₁ :=
          hagree_bt b₁ ⟨ha1.trans hab1.le, hb1_le⟩
        exact hno2 b₁ ⟨hs2.1.trans hs1.2, not_le.mp hgt⟩ (h1' ▸ hb1_V)
    subst ha_eq; subst hb_eq
    have heq_a : (geo k₁).curve a₁ = (geo k₂).curve a₁ := hagree_bt a₁ ⟨ha1, hab1.le.trans hb1_le⟩
    have heq_b : (geo k₁).curve b₁ = (geo k₂).curve b₁ := hagree_bt b₁ ⟨ha1.trans hab1.le, hb1_le⟩
    have hpair_eq : ({u₁.1, v₁.1} : Set ℂ) = {u₂.1, v₂.1} := by
      rw [← hpset1, ← hpset2, heq_a, heq_b]
    apply hne
    have h1u : u₁.1 ∈ ({u₂.1, v₂.1} : Set ℂ) := hpair_eq ▸ Set.mem_insert _ _
    have h1v : v₁.1 ∈ ({u₂.1, v₂.1} : Set ℂ) :=
      hpair_eq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have huv1 : u₁ ≠ v₁ := tree.ne_of_adj h1
    rcases h1u with hu | hu <;> rcases h1v with hv | hv
    · exact absurd (Subtype.ext (hu.trans hv.symm)) huv1
    · rw [Subtype.ext hu, Subtype.ext hv]
    · rw [Subtype.ext hu, Subtype.ext hv, Sym2.eq_swap]
    · exact absurd (Subtype.ext (hu.trans hv.symm)) huv1
  refine ⟨{
    verts := V
    root_mem := ho_V
    targets_sub := hV₀_V
    verts_sub := hV_sub
    tree := tree
    isTree := htree
    edge_in_face := fun u v h ↦ (hedge_props u v h).1
    edge_face_dichotomy := hedge_face_dich
    no_vert_in_openEdge := fun u v w h ↦ (hedge_props u v h).2.1 w
    edges_disjoint_open := hedges_disj
    path_isGeodesic := fun x ↦ ?_
    lca_paths_isGeodesic := fun x y ↦ ?_ }⟩
  · obtain ⟨p, hp_path, _, _, hp_drop⟩ := hreach_root (Fintype.card ↥V) x (Finset.card_le_univ _)
    have hrep := reparam_arcGeo_subinterval (geo (geoIdx x)) le_rfl (T.geodesicDist_nonneg oS _)
      (hgeoIdx_le x)
    refine ⟨p, fun t ↦ (geo (geoIdx x)).curve (0 + t * (dO x - 0)), hp_path,
      by rw [hrep.1, (geo (geoIdx x)).start_eq],
      by rw [hrep.2.1, hgeoIdx_eq x], hrep.2.2.1, hrep.2.2.2.1, ?_⟩
    have himg : (fun t ↦ projFromR3 ((geo (geoIdx x)).curve (0 + t * (dO x - 0))).1) ''
        Set.Icc (0 : ℝ) 1 =
        (fun s ↦ projFromR3 ((geo (geoIdx x)).curve s).1) '' Set.Icc (0 : ℝ) (dO x) := by
      have := congrArg (Set.image fun q : ↥T.surface ↦ projFromR3 q.1) hrep.2.2.2.2
      simpa [Set.image_image] using this
    rw [himg]
    have hdrop0 := hp_drop ⟨o, ho_V⟩ p.start_mem_support
    rw [hroot_dO] at hdrop0
    rw [hdrop0]
    by_cases hox : x = ⟨o, ho_V⟩
    · subst hox; simp
    · have hox' : (⟨o, ho_V⟩ : ↥V) ≠ x := Ne.symm hox
      simp only [hox, hox', ↓reduceIte]
      have hdp_eq : p.dropUntil ⟨o, ho_V⟩ p.start_mem_support = p := by
        cases p <;> simp [SimpleGraph.Walk.dropUntil]
      rw [hdp_eq]
  · obtain ⟨px, hpx_path, hpx_pw, hpx_supp, hpx_drop⟩ :=
      hreach_root (Fintype.card ↥V) x (Finset.card_le_univ _)
    obtain ⟨py, hpy_path, hpy_pw, hpy_supp, hpy_drop⟩ :=
      hreach_root (Fintype.card ↥V) y (Finset.card_le_univ _)
    let common : Finset ↥V := px.support.toFinset ∩ py.support.toFinset
    have hcomm_ne : common.Nonempty := ⟨⟨o, ho_V⟩,
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr px.start_mem_support,
        List.mem_toFinset.mpr py.start_mem_support⟩⟩
    obtain ⟨w, hw_comm, hw_max⟩ := common.exists_max_image dO hcomm_ne
    have hwx_supp : w ∈ px.support := List.mem_toFinset.mp (Finset.mem_inter.mp hw_comm).1
    have hwy_supp : w ∈ py.support := List.mem_toFinset.mp (Finset.mem_inter.mp hw_comm).2
    let pwx : tree.Walk w x := px.dropUntil w hwx_supp
    let pwy : tree.Walk w y := py.dropUntil w hwy_supp
    have hpwx_path : pwx.IsPath := hpx_path.dropUntil hwx_supp
    have hpwy_path : pwy.IsPath := hpy_path.dropUntil hwy_supp
    have hinter_w : ∀ z, z ∈ pwx.support → z ∈ pwy.support → z = w := by
      intro z hzx hzy
      have hz_px : z ∈ px.support :=
        SimpleGraph.Walk.support_dropUntil_subset_support px hwx_supp hzx
      have hz_py : z ∈ py.support :=
        SimpleGraph.Walk.support_dropUntil_subset_support py hwy_supp hzy
      have hdz_le : dO z ≤ dO w := hw_max z (Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr hz_px, List.mem_toFinset.mpr hz_py⟩)
      rcases dropUntil_dO_ge dO px hwx_supp hpx_pw z hzx with rfl | hlt
      · rfl
      · exact absurd hlt (not_lt_of_ge hdz_le)
    let p : tree.Walk x y := pwx.reverse.append pwy
    have hp_path : p.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hsupp' : p.support = pwx.reverse.support ++ pwy.support.tail :=
        SimpleGraph.Walk.support_append pwx.reverse pwy
      rw [hsupp', List.nodup_append]
      refine ⟨hpwx_path.reverse.support_nodup, hpwy_path.support_nodup.tail, fun a ha b hb hab ↦ ?_⟩
      subst hab
      have ha_pwx : a ∈ pwx.support := by simpa [SimpleGraph.Walk.support_reverse] using ha
      have ha_pwy : a ∈ pwy.support := List.mem_of_mem_tail hb
      have haw : a = w := hinter_w a ha_pwx ha_pwy
      subst haw
      have hnd := hpwy_path.support_nodup
      cases hpwy : pwy with
      | nil =>
        rw [hpwy] at hb
        simp at hb
      | cons _ rest =>
        rw [hpwy, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        rw [hpwy, SimpleGraph.Walk.support_cons, List.tail_cons] at hb
        exact hnd.1 hb
    have hrepx := reparam_arcGeo_subinterval (geo (geoIdx x)) (T.geodesicDist_nonneg oS _)
      (hpx_supp w hwx_supp).1 (hgeoIdx_le x)
    have hrepy := reparam_arcGeo_subinterval (geo (geoIdx y)) (T.geodesicDist_nonneg oS _)
      (hpy_supp w hwy_supp).1 (hgeoIdx_le y)
    refine ⟨w, p, fun t ↦ (geo (geoIdx x)).curve (dO w + t * (dO x - dO w)),
      fun t ↦ (geo (geoIdx y)).curve (dO w + t * (dO y - dO w)), hp_path,
      by rw [hrepx.1, (hpx_supp w hwx_supp).2], by rw [hrepx.2.1, hgeoIdx_eq x],
      hrepx.2.2.1, hrepx.2.2.2.1,
      by rw [hrepy.1, (hpy_supp w hwy_supp).2], by rw [hrepy.2.1, hgeoIdx_eq y],
      hrepy.2.2.1, hrepy.2.2.2.1, ?_⟩
    have himgx : (fun t ↦ projFromR3 ((geo (geoIdx x)).curve (dO w + t * (dO x - dO w))).1) ''
        Set.Icc (0 : ℝ) 1 =
        (fun s ↦ projFromR3 ((geo (geoIdx x)).curve s).1) '' Set.Icc (dO w) (dO x) := by
      have := congrArg (Set.image fun q : ↥T.surface ↦ projFromR3 q.1) hrepx.2.2.2.2
      simpa [Set.image_image] using this
    have himgy : (fun t ↦ projFromR3 ((geo (geoIdx y)).curve (dO w + t * (dO y - dO w))).1) ''
        Set.Icc (0 : ℝ) 1 =
        (fun s ↦ projFromR3 ((geo (geoIdx y)).curve s).1) '' Set.Icc (dO w) (dO y) := by
      have := congrArg (Set.image fun q : ↥T.surface ↦ projFromR3 q.1) hrepy.2.2.2.2
      simpa [Set.image_image] using this
    rw [himgx, himgy, hpx_drop w hwx_supp, hpy_drop w hwy_supp]
    have hedges_p : p.edges = pwx.edges.reverse ++ pwy.edges := by
      simp [p, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse]
    by_cases hxy : x = y
    · subst hxy
      have hwx' : w = x := by
        rcases dropUntil_dO_ge dO px hwx_supp hpx_pw x pwx.end_mem_support with h | hlt
        · exact h
        · exfalso
          have hle := hw_max x (Finset.mem_inter.mpr
            ⟨List.mem_toFinset.mpr px.end_mem_support, List.mem_toFinset.mpr py.end_mem_support⟩)
          linarith
      simp [hwx']
    · simp only [hxy, ↓reduceIte]
      have hedge_mem_w : ∀ {a : ↥V} (q : tree.Walk w a), w ≠ a →
          w.1 ∈ ⋃ e ∈ q.edges,
            Sym2.lift ⟨fun u v ↦ segment ℝ u.1 v.1, fun u v ↦ segment_symm ℝ u.1 v.1⟩ e := by
        intro a q hwa
        cases q with
        | nil => exact absurd rfl hwa
        | cons hadj rest =>
          rename_i b
          exact Set.mem_iUnion₂.mpr ⟨s(w, b), by simp, by simpa using left_mem_segment ℝ w.1 b.1⟩
      by_cases hwx : w = x
      · subst hwx
        have hwy : w ≠ y := hxy
        simp only [hwy, ↓reduceIte]
        have hnil : pwx.edges = [] := edges_eq_nil_of_isPath_self pwx hpwx_path
        rw [hedges_p, hnil, List.reverse_nil, List.nil_append]
        exact Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (hedge_mem_w pwy hwy))
      · by_cases hwy : w = y
        · subst hwy
          simp only [hwx, ↓reduceIte]
          have hnil : pwy.edges = [] := edges_eq_nil_of_isPath_self pwy hpwy_path
          rw [hedges_p, hnil, List.append_nil]
          have hrev_u : (⋃ e ∈ pwx.edges.reverse,
              Sym2.lift ⟨fun u v ↦ segment ℝ u.1 v.1, fun u v ↦ segment_symm ℝ u.1 v.1⟩ e) =
              ⋃ e ∈ pwx.edges,
              Sym2.lift ⟨fun u v ↦ segment ℝ u.1 v.1, fun u v ↦ segment_symm ℝ u.1 v.1⟩ e := by
            ext z; simp
          rw [hrev_u]
          exact Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr (hedge_mem_w pwx hwx))
        · simp only [hwx, hwy, ↓reduceIte, hedges_p]
          ext z
          simp only [Set.mem_union, Set.mem_iUnion, List.mem_append, List.mem_reverse, exists_prop]
          dsimp only [pwx, pwy]
          constructor
          · rintro (⟨e, he, hz⟩ | ⟨e, he, hz⟩)
            · exact ⟨e, Or.inl he, hz⟩
            · exact ⟨e, Or.inr he, hz⟩
          · rintro ⟨e, he | he, hz⟩
            · exact Or.inl ⟨e, he, hz⟩
            · exact Or.inr ⟨e, he, hz⟩

end EmbeddedSPTProof

end Papers.arxiv_2103_05931
