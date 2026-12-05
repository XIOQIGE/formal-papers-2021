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

public import Papers.arxiv_2103_05931.TerrainSweep

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Shortest-Path Separators on Polyhedral Terrains (Theorem 4 / `thm7`)

This module proves **Theorem 4** (`\label{thm7}`, `main.tex` lines 677–680; citing
Abam–de Berg–Seraji, SODA 2017) unconditionally under standard Lean axioms (zero megatheorems):

1. `TerrainGeodesic`, `TerrainSpSeparatorBoundary`, and `TerrainBalancedSpSeparator`:
   genuine intrinsic constant-speed geodesic separators on `↥T.surface`, bounded either by a single
   boundary-to-boundary shortest path `π(u, v)` (`u, v ∈ ∂𝒯`) or by a shortest-path triangle
   `Δ(u, v, w)` (`π(u, v)`, `π(v, w)`, `π(w, u)`), separating `↥T.surface` into closed regions
   `regionIn` and `regionOut` with `regionIn ∪ regionOut = Set.univ`, `regionIn ∩ regionOut ⊆ Γ`,
   and `2|P|/9 ≤ |P ∩ regionIn| ≤ 2|P|/3`.
2. `TerrainBalancedSpSeparator.exists_geodesic_inter`: every geodesic between a point in
   `regionIn` and a point in `regionOut` intersects one of the `≤ 3` bounding shortest paths of
   the separator.
3. `terrain_balanced_sp_separator` (**Theorem 4 / `thm7`**): existence of a
   `TerrainBalancedSpSeparator T P` for every polyhedral terrain `T` and finite point set
   `P : Finset ↥T.surface` with `2 ≤ P.card` (the sharp threshold given `thm7_false_n_eq_one` in
   `TerrainGeom.lean`).
-/

public section

open scoped BigOperators
open SimpleGraph

namespace Papers.arxiv_2103_05931

section SeparatorDefs

/-- A constant-speed shortest path (geodesic) parametrized on `[0, 1]` on a polyhedral terrain. -/
structure TerrainGeodesic (T : PolyhedralTerrain) where
  /-- Parametrized curve `[0, 1] → ↥T.surface`. -/
  curve : ℝ → ↥T.surface
  /-- Continuity on `[0, 1]`. -/
  cont : ContinuousOn curve (Set.Icc 0 1)
  /-- Exact constant-speed geodesic distance property on `[0, 1]`. -/
  isGeo : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    T.geodesicDist (curve s) (curve t) = |t - s| * T.geodesicDist (curve 0) (curve 1)

namespace TerrainGeodesic

/-- The trace (image of `[0, 1]`) of a terrain geodesic. -/
def trace {T : PolyhedralTerrain} (γ : TerrainGeodesic T) : Set ↥T.surface :=
  γ.curve '' Set.Icc 0 1

theorem trace_eq {T : PolyhedralTerrain} (γ : TerrainGeodesic T) :
    γ.trace = γ.curve '' Set.Icc 0 1 := by rfl

theorem isCompact_trace {T : PolyhedralTerrain} (γ : TerrainGeodesic T) :
    IsCompact γ.trace :=
  isCompact_Icc.image_of_continuousOn γ.cont

theorem trace_nonempty {T : PolyhedralTerrain} (γ : TerrainGeodesic T) :
    γ.trace.Nonempty :=
  ⟨γ.curve 0, 0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩

/-- Reversing the parametrization of a constant-speed terrain geodesic (`t ↦ γ (1 - t)`). -/
def reverse {T : PolyhedralTerrain} (γ : TerrainGeodesic T) : TerrainGeodesic T where
  curve t := γ.curve (1 - t)
  cont := γ.cont.comp (continuous_const.sub continuous_id).continuousOn
    fun t ht ↦ ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  isGeo s hs t ht := by
    have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    rw [γ.isGeo (1 - s) hs' (1 - t) ht', sub_zero, sub_self, T.geodesicDist_comm (γ.curve 1)]
    have hdiff : (1 - t) - (1 - s) = -(t - s) := by ring
    rw [hdiff, abs_neg]

theorem reverse_curve_zero {T : PolyhedralTerrain} (γ : TerrainGeodesic T) :
    γ.reverse.curve 0 = γ.curve 1 := by
  change γ.curve (1 - 0) = γ.curve 1; rw [sub_zero]

theorem reverse_curve_one {T : PolyhedralTerrain} (γ : TerrainGeodesic T) :
    γ.reverse.curve 1 = γ.curve 0 := by
  change γ.curve (1 - 1) = γ.curve 0; rw [sub_self]

theorem reverse_trace {T : PolyhedralTerrain} (γ : TerrainGeodesic T) :
    γ.reverse.trace = γ.trace := by
  ext p
  simp only [trace, reverse, Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩, by ring_nf⟩

end TerrainGeodesic

/-- The bounding shortest-path configuration of a balanced sp-separator (`main.tex` lines 673–680):
either a single shortest path `π(u, v)` connecting two boundary points `u, v ∈ ∂𝒯`, or an
sp-triangle `Δ(u, v, w)` bounded by three shortest paths `π(u, v)`, `π(v, w)`, `π(w, u)`. -/
inductive TerrainSpSeparatorBoundary (T : PolyhedralTerrain) where
  | path (γ : TerrainGeodesic T) (h0 : (γ.curve 0).1 ∈ T.boundary)
      (h1 : (γ.curve 1).1 ∈ T.boundary)
  | triangle (u v w : ↥T.surface) (γ₁ γ₂ γ₃ : TerrainGeodesic T)
      (h10 : γ₁.curve 0 = u) (h11 : γ₁.curve 1 = v)
      (h20 : γ₂.curve 0 = v) (h21 : γ₂.curve 1 = w)
      (h30 : γ₃.curve 0 = w) (h31 : γ₃.curve 1 = u)

namespace TerrainSpSeparatorBoundary

/-- List of the `1` or `3` bounding constant-speed shortest paths of the separator. -/
def paths {T : PolyhedralTerrain} : TerrainSpSeparatorBoundary T → List (TerrainGeodesic T)
  | .path γ _ _ => [γ]
  | .triangle _ _ _ γ₁ γ₂ γ₃ _ _ _ _ _ _ => [γ₁, γ₂, γ₃]

theorem paths_length_le_three {T : PolyhedralTerrain} (b : TerrainSpSeparatorBoundary T) :
    b.paths.length ≤ 3 := by
  cases b <;> simp [paths]

/-- Union of the traces of the bounding shortest paths. -/
def trace {T : PolyhedralTerrain} (b : TerrainSpSeparatorBoundary T) : Set ↥T.surface :=
  ⋃ γ ∈ b.paths, γ.trace

theorem trace_eq {T : PolyhedralTerrain} (b : TerrainSpSeparatorBoundary T) :
    b.trace = ⋃ γ ∈ b.paths, γ.trace := by rfl

end TerrainSpSeparatorBoundary

/-- **Balanced sp-separator on a polyhedral terrain** (`main.tex` Theorem 4 / `thm7`, lines
677–680): a separator bounded by a boundary-to-boundary shortest path or an sp-triangle
`Δ(u, v, w)` partitioning `↥T.surface` into two closed regions `regionIn`, `regionOut` that cover
`↥T.surface`, intersect only along the bounding shortest paths, and satisfy
`2|P|/9 ≤ |P ∩ regionIn| ≤ 2|P|/3`. -/
structure TerrainBalancedSpSeparator (T : PolyhedralTerrain) (P : Finset ↥T.surface) where
  /-- Bounding boundary-to-boundary shortest path or sp-triangle. -/
  boundary : TerrainSpSeparatorBoundary T
  /-- Closed inner region (`π⁺(u, v)` or `Δ`). -/
  regionIn : Set ↥T.surface
  /-- Closed outer region (`cl(𝒯 \ regionIn)`). -/
  regionOut : Set ↥T.surface
  /-- `regionIn` is closed in `↥T.surface`. -/
  isClosed_in : IsClosed regionIn
  /-- `regionOut` is closed in `↥T.surface`. -/
  isClosed_out : IsClosed regionOut
  /-- `regionIn` and `regionOut` cover the terrain `↥T.surface`. -/
  cover : regionIn ∪ regionOut = Set.univ
  /-- Every point in `regionIn ∩ regionOut` lies on one of the bounding shortest paths. -/
  inter_subset : regionIn ∩ regionOut ⊆ boundary.trace
  /-- The subset `S_in = P ∩ regionIn`. -/
  pointsIn : Finset ↥T.surface
  /-- Exact characterization of `pointsIn = P ∩ regionIn`. -/
  mem_pointsIn_iff : ∀ p : ↥T.surface, p ∈ pointsIn ↔ p ∈ P ∧ p ∈ regionIn
  /-- Lower balance bound `2|P|/9 ≤ |P ∩ regionIn|`. -/
  card_in_ge : (2 * (P.card : ℝ)) / 9 ≤ (pointsIn.card : ℝ)
  /-- Upper balance bound `|P ∩ regionIn| ≤ 2|P|/3`. -/
  card_in_le : (pointsIn.card : ℝ) ≤ (2 * (P.card : ℝ)) / 3

/-- Every geodesic between a point `p ∈ regionIn` and a point `q ∈ regionOut` crosses one of the
`≤ 3` bounding shortest paths `γ ∈ sep.boundary.paths` at some point `r ∈ γ.trace` satisfying
`T.geodesicDist p r + T.geodesicDist r q = T.geodesicDist p q`. -/
theorem TerrainBalancedSpSeparator.exists_geodesic_inter {T : PolyhedralTerrain}
    {P : Finset ↥T.surface} (sep : TerrainBalancedSpSeparator T P)
    {p q : ↥T.surface} (hp : p ∈ sep.regionIn) (hq : q ∈ sep.regionOut) :
    ∃ γ ∈ sep.boundary.paths, ∃ r ∈ γ.trace,
      T.geodesicDist p r + T.geodesicDist r q = T.geodesicDist p q := by
  obtain ⟨α, hα0, hα1, hα_cont, hα_geo, _⟩ := T.exists_geodesicCurve p q
  let K : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | α t ∈ sep.regionIn}
  have h0K : (0 : ℝ) ∈ K := ⟨Set.left_mem_Icc.mpr zero_le_one, hα0.symm ▸ hp⟩
  have hK_comp : IsCompact K := by
    have hpre : IsClosed {t : ↥(Set.Icc (0 : ℝ) 1) | α t.1 ∈ sep.regionIn} :=
      sep.isClosed_in.preimage (continuousOn_iff_continuous_domRestrict.mp hα_cont)
    have hK_eq : K = Subtype.val '' {t : ↥(Set.Icc (0 : ℝ) 1) | α t.1 ∈ sep.regionIn} := by
      ext t; constructor
      · intro ht; exact ⟨⟨t, ht.1⟩, ht.2, rfl⟩
      · rintro ⟨⟨t, ht1⟩, ht2, rfl⟩; exact ⟨ht1, ht2⟩
    rw [hK_eq]
    have : CompactSpace ↥(Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact hpre.isCompact.image continuous_subtype_val
  have hbddA : BddAbove K := isCompact_Icc.bddAbove.mono fun _ h ↦ h.1
  set tStar : ℝ := sSup K
  have htStar_K : tStar ∈ K := hK_comp.isClosed.csSup_mem ⟨0, h0K⟩ hbddA
  have htStar_out : α tStar ∈ sep.regionOut := by
    rcases eq_or_lt_of_le htStar_K.1.2 with h1 | hlt
    · rw [h1, hα1]; exact hq
    · have hmem_cl : tStar ∈ closure {t ∈ Set.Icc (0 : ℝ) 1 | α t ∈ sep.regionOut} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        set δ : ℝ := min ((1 - tStar) / 2) (ε / 2)
        have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
        have ht'1 : tStar + δ ≤ 1 := by
          have := min_le_left ((1 - tStar) / 2) (ε / 2); linarith
        have ht'_icc : tStar + δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [htStar_K.1.1], ht'1⟩
        have ht'_notK : tStar + δ ∉ K := fun hm ↦
          not_lt_of_ge (le_csSup hbddA hm) (by linarith)
        have ht'_notIn : α (tStar + δ) ∉ sep.regionIn := fun hm ↦ ht'_notK ⟨ht'_icc, hm⟩
        have ht'_out : α (tStar + δ) ∈ sep.regionOut := by
          have huniv : α (tStar + δ) ∈ sep.regionIn ∪ sep.regionOut := by
            rw [sep.cover]; trivial
          exact huniv.resolve_left ht'_notIn
        refine ⟨tStar + δ, ⟨ht'_icc, ht'_out⟩, ?_⟩
        rw [Real.dist_eq, show tStar - (tStar + δ) = -δ by ring, abs_neg, abs_of_pos hδ0]
        have := min_le_right ((1 - tStar) / 2) (ε / 2); linarith
      have hcl_out : IsClosed {t ∈ Set.Icc (0 : ℝ) 1 | α t ∈ sep.regionOut} := by
        have hpre : IsClosed {t : ↥(Set.Icc (0 : ℝ) 1) | α t.1 ∈ sep.regionOut} :=
          sep.isClosed_out.preimage (continuousOn_iff_continuous_domRestrict.mp hα_cont)
        have hEq : {t ∈ Set.Icc (0 : ℝ) 1 | α t ∈ sep.regionOut} =
            Subtype.val '' {t : ↥(Set.Icc (0 : ℝ) 1) | α t.1 ∈ sep.regionOut} := by
          ext t; constructor
          · intro ht; exact ⟨⟨t, ht.1⟩, ht.2, rfl⟩
          · rintro ⟨⟨t, ht1⟩, ht2, rfl⟩; exact ⟨ht1, ht2⟩
        rw [hEq]
        have : CompactSpace ↥(Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
        exact (hpre.isCompact.image continuous_subtype_val).isClosed
      rw [hcl_out.closure_eq] at hmem_cl
      exact hmem_cl.2
  have hmem_tr : α tStar ∈ sep.boundary.trace := sep.inter_subset ⟨htStar_K.2, htStar_out⟩
  obtain ⟨γ, hγ, hr⟩ := Set.mem_iUnion₂.mp (sep.boundary.trace_eq ▸ hmem_tr)
  refine ⟨γ, hγ, α tStar, hr, ?_⟩
  have h1 := hα_geo 0 (Set.left_mem_Icc.mpr zero_le_one) tStar htStar_K.1
  have h2 := hα_geo tStar htStar_K.1 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [hα0, sub_zero, abs_of_nonneg htStar_K.1.1] at h1
  rw [hα1, abs_of_nonneg (sub_nonneg.mpr htStar_K.1.2)] at h2
  rw [h1, h2]; ring

end SeparatorDefs

section Helpers

/-- Every boundary point of a closed CCW triangle lies on one of its three closed edges. -/
private lemma closedTri_sdiff_openTri_subset {a b c z : ℂ} (hpos : 0 < orient2D a b c)
    (hz_cl : z ∈ closedTri a b c) (hz_not : z ∉ openTri a b c) :
    z ∈ segment ℝ a b ∨ z ∈ segment ℝ b c ∨ z ∈ segment ℝ c a := by
  rw [mem_closedTri_iff] at hz_cl
  rw [mem_openTri_iff] at hz_not
  set Δ := orient2D a b c
  have hsum : orient2D b c z + orient2D c a z + orient2D a b z = Δ := orient2D_sum_eq a b c z
  have hbar := barycentric_eq a b c z hpos.ne'
  have hzero : orient2D a b z = 0 ∨ orient2D b c z = 0 ∨ orient2D c a z = 0 := by
    by_contra hall; push Not at hall
    exact hz_not ⟨lt_of_le_of_ne hz_cl.1 (Ne.symm hall.1),
      lt_of_le_of_ne hz_cl.2.1 (Ne.symm hall.2.1),
      lt_of_le_of_ne hz_cl.2.2 (Ne.symm hall.2.2)⟩
  rcases hzero with h0 | h0 | h0
  · left
    refine ⟨orient2D b c z / Δ, orient2D c a z / Δ, div_nonneg hz_cl.2.1 hpos.le,
      div_nonneg hz_cl.2.2 hpos.le, ?_, ?_⟩
    · rw [← add_div, show orient2D b c z + orient2D c a z = Δ by linarith, div_self hpos.ne']
    · rw [h0, zero_div, zero_smul, add_zero] at hbar; exact hbar.symm
  · right; left
    refine ⟨orient2D c a z / Δ, orient2D a b z / Δ, div_nonneg hz_cl.2.2 hpos.le,
      div_nonneg hz_cl.1 hpos.le, ?_, ?_⟩
    · rw [← add_div, show orient2D c a z + orient2D a b z = Δ by linarith, div_self hpos.ne']
    · rw [h0, zero_div, zero_smul, zero_add] at hbar; exact hbar.symm
  · right; right
    refine ⟨orient2D a b z / Δ, orient2D b c z / Δ, div_nonneg hz_cl.1 hpos.le,
      div_nonneg hz_cl.2.1 hpos.le, ?_, ?_⟩
    · rw [← add_div, show orient2D a b z + orient2D b c z = Δ by linarith, div_self hpos.ne']
    · rw [h0, zero_div, zero_smul, add_zero] at hbar
      exact (add_comm _ _).trans hbar.symm

/-- Lift a straight segment inside a single face `i` of `T.base` to a `TerrainGeodesic T` whose
projected trace is `segment ℝ z₁ z₂`. -/
private noncomputable def faceSegGeodesic (T : PolyhedralTerrain) (i : Fin T.base.numFaces)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ T.base.faceSet i) (hz₂ : z₂ ∈ T.base.faceSet i) :
    TerrainGeodesic T where
  curve t :=
    let u := max 0 (min 1 t)
    ⟨T.lift ((1 - u) • z₁ + u • z₂),
      T.surface_eq_image.symm ▸ ⟨_, T.base.faceSet_subset i (T.base.convex_faceSet i hz₁ hz₂
        (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _)))
        (le_max_left _ _) (by ring)), rfl⟩⟩
  cont := (T.segment_isGeodesic_of_mem_faceSet i hz₁ hz₂).2.2.1
  isGeo := (T.segment_isGeodesic_of_mem_faceSet i hz₁ hz₂).2.2.2.2

private lemma faceSegGeodesic_spec (T : PolyhedralTerrain) (i : Fin T.base.numFaces)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ T.base.faceSet i) (hz₂ : z₂ ∈ T.base.faceSet i) :
    (faceSegGeodesic T i hz₁ hz₂).curve 0 = T.homeomorphBase ⟨z₁, T.base.faceSet_subset i hz₁⟩ ∧
    (faceSegGeodesic T i hz₁ hz₂).curve 1 = T.homeomorphBase ⟨z₂, T.base.faceSet_subset i hz₂⟩ ∧
    (fun t ↦ projFromR3 ((faceSegGeodesic T i hz₁ hz₂).curve t).1) '' Set.Icc (0 : ℝ) 1 =
      segment ℝ z₁ z₂ := by
  have h := T.segment_isGeodesic_of_mem_faceSet i hz₁ hz₂
  refine ⟨h.1, h.2.1, ?_⟩
  ext z
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, (h.2.2.2.1 t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, h.2.2.2.1 t ht⟩

/-- Injectivity of `projFromR3` on `↥T.surface`. -/
private lemma surface_eq_of_proj_eq (T : PolyhedralTerrain) {p q : ↥T.surface}
    (h : projFromR3 p.1 = projFromR3 q.1) : p = q := by
  have h' : (T.homeomorphBase.symm p).1 = (T.homeomorphBase.symm q).1 := by
    simpa only [PolyhedralTerrain.homeomorphBase_symm_apply_val] using h
  have := congrArg T.homeomorphBase (Subtype.ext h')
  simpa using this

/-- If `projFromR3 p.1` lies in `(fun t ↦ projFromR3 (γ.curve t).1) '' [0, 1]`, then
`p ∈ γ.trace`. -/
private lemma mem_trace_of_proj_mem {T : PolyhedralTerrain} (γ : TerrainGeodesic T)
    {p : ↥T.surface} (h : projFromR3 p.1 ∈ (fun t ↦ projFromR3 (γ.curve t).1) '' Set.Icc 0 1) :
    p ∈ γ.trace := by
  obtain ⟨t, ht, hEq⟩ := h
  exact ⟨t, ht, surface_eq_of_proj_eq T hEq⟩

/-- Small-set case (`2 ≤ P.card ≤ 4`) of Theorem 4: a homothetically shrunken triangle around a
single point `p₀ ∈ P` inside a face containing `proj(p₀)` isolates `{p₀}` with count
`1 ∈ [2n/9, 2n/3]`. -/
private lemma exists_separator_small (T : PolyhedralTerrain) (P : Finset ↥T.surface)
    (hP2 : 2 ≤ P.card) (hP4 : P.card ≤ 4) :
    Nonempty (TerrainBalancedSpSeparator T P) := by
  classical
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  set z₀ : ℂ := projFromR3 p₀.1
  have hz₀_reg : z₀ ∈ T.base.outer.region := (T.proj_mem_base p₀).1
  have hz₀_cov : z₀ ∈ ⋃ i : Fin T.base.numFaces, convexHull ℝ (Set.range (T.base.faces i).points) :=
    T.base.cover ▸ hz₀_reg
  obtain ⟨i, hi_z₀⟩ := Set.mem_iUnion.mp hz₀_cov
  have hz₀_face : z₀ ∈ T.base.faceSet i := (T.base.faceSet_eq_convexHull i).symm ▸ hi_z₀
  obtain ⟨a, b, c, hpos, _, hface_eq⟩ := T.base.exists_face_ccw i
  have ha_f : a ∈ T.base.faceSet i := by
    rw [hface_eq, mem_closedTri_iff]; simp [← orient2D_cyclic a b c, hpos.le]
  have hb_f : b ∈ T.base.faceSet i := by
    rw [hface_eq, mem_closedTri_iff]; simp [orient2D_cyclic c a b, hpos.le]
  have hc_f : c ∈ T.base.faceSet i := by
    rw [hface_eq, mem_closedTri_iff]; simp [hpos.le]
  let P' : Finset ↥T.surface := P.erase p₀
  have hP'_card : P'.card = P.card - 1 := Finset.card_erase_of_mem hp₀
  have hP'_ne : P'.Nonempty := Finset.card_pos.mp (by omega)
  set dMin : ℝ := P'.inf' hP'_ne fun p ↦ dist (projFromR3 p.1) z₀
  have hdMin_pos : 0 < dMin := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    have hne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
    exact dist_pos.mpr fun hEq ↦ hne (surface_eq_of_proj_eq T hEq)
  set M : ℝ := max (dist a z₀) (max (dist b z₀) (dist c z₀)) + 1
  have hM_pos : 0 < M := by positivity
  set r : ℝ := min (1 / 2) (dMin / (2 * M))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_le1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  set a' : ℂ := (1 - r) • z₀ + r • a
  set b' : ℂ := (1 - r) • z₀ + r • b
  set c' : ℂ := (1 - r) • z₀ + r • c
  have ha'_f : a' ∈ T.base.faceSet i :=
    T.base.convex_faceSet i hz₀_face ha_f (sub_nonneg.mpr hr_le1) hr_pos.le (by ring)
  have hb'_f : b' ∈ T.base.faceSet i :=
    T.base.convex_faceSet i hz₀_face hb_f (sub_nonneg.mpr hr_le1) hr_pos.le (by ring)
  have hc'_f : c' ∈ T.base.faceSet i :=
    T.base.convex_faceSet i hz₀_face hc_f (sub_nonneg.mpr hr_le1) hr_pos.le (by ring)
  have hori_scale : orient2D a' b' c' = r ^ 2 * orient2D a b c := by
    simp only [a', b', c', orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hpos' : 0 < orient2D a' b' c' := by rw [hori_scale]; positivity
  have hz₀_cl : z₀ ∈ closedTri a' b' c' := by
    have hz₀_cl0 : z₀ ∈ closedTri a b c := hface_eq ▸ hz₀_face
    rw [mem_closedTri_iff] at hz₀_cl0 ⊢
    have h1 : orient2D a' b' z₀ = r ^ 2 * orient2D a b z₀ := by
      simp only [a', b', orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    have h2 : orient2D b' c' z₀ = r ^ 2 * orient2D b c z₀ := by
      simp only [b', c', orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    have h3 : orient2D c' a' z₀ = r ^ 2 * orient2D c a z₀ := by
      simp only [c', a', orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    rw [h1, h2, h3]
    exact ⟨mul_nonneg (sq_nonneg r) hz₀_cl0.1, mul_nonneg (sq_nonneg r) hz₀_cl0.2.1,
      mul_nonneg (sq_nonneg r) hz₀_cl0.2.2⟩
  have hrad : ∀ z ∈ closedTri a' b' c', dist z z₀ < dMin := by
    intro z hz
    rw [mem_closedTri_iff] at hz
    set Δ := orient2D a' b' c'
    set w₁ := orient2D b' c' z / Δ
    set w₂ := orient2D c' a' z / Δ
    set w₃ := orient2D a' b' z / Δ
    have hw1 : 0 ≤ w₁ := div_nonneg hz.2.1 hpos'.le
    have hw2 : 0 ≤ w₂ := div_nonneg hz.2.2 hpos'.le
    have hw3 : 0 ≤ w₃ := div_nonneg hz.1 hpos'.le
    have hsum : w₁ + w₂ + w₃ = 1 := by
      simp only [w₁, w₂, w₃]
      rw [← add_div, ← add_div, orient2D_sum_eq, div_self hpos'.ne']
    have hsub : z - z₀ = r • (w₁ • (a - z₀) + w₂ • (b - z₀) + w₃ • (c - z₀)) := by
      have hbar := barycentric_eq a' b' c' z hpos'.ne'
      change z = w₁ • a' + w₂ • b' + w₃ • c' at hbar
      have hz0_eq : z₀ = (w₁ + w₂ + w₃) • z₀ := by rw [hsum, one_smul]
      calc z - z₀ = (w₁ • a' + w₂ • b' + w₃ • c') - (w₁ + w₂ + w₃) • z₀ := by
            rw [← hbar, ← hz0_eq]
        _ = w₁ • (a' - z₀) + w₂ • (b' - z₀) + w₃ • (c' - z₀) := by module
        _ = w₁ • (r • (a - z₀)) + w₂ • (r • (b - z₀)) + w₃ • (r • (c - z₀)) := by
            have ha1 : a' - z₀ = r • (a - z₀) := by simp only [a']; module
            have hb1 : b' - z₀ = r • (b - z₀) := by simp only [b']; module
            have hc1 : c' - z₀ = r • (c - z₀) := by simp only [c']; module
            rw [ha1, hb1, hc1]
        _ = r • (w₁ • (a - z₀) + w₂ • (b - z₀) + w₃ • (c - z₀)) := by module
    have hnorm_sum : ‖w₁ • (a - z₀) + w₂ • (b - z₀) + w₃ • (c - z₀)‖ ≤ M := by
      have haM : ‖a - z₀‖ ≤ M := by
        rw [← dist_eq_norm]; linarith [le_max_left (dist a z₀) (max (dist b z₀) (dist c z₀))]
      have hbM : ‖b - z₀‖ ≤ M := by
        rw [← dist_eq_norm]
        linarith [le_trans (le_max_left (dist b z₀) (dist c z₀))
          (le_max_right (dist a z₀) (max (dist b z₀) (dist c z₀)))]
      have hcM : ‖c - z₀‖ ≤ M := by
        rw [← dist_eq_norm]
        linarith [le_trans (le_max_right (dist b z₀) (dist c z₀))
          (le_max_right (dist a z₀) (max (dist b z₀) (dist c z₀)))]
      calc ‖w₁ • (a - z₀) + w₂ • (b - z₀) + w₃ • (c - z₀)‖
          ≤ ‖w₁ • (a - z₀) + w₂ • (b - z₀)‖ + ‖w₃ • (c - z₀)‖ := norm_add_le _ _
        _ ≤ ‖w₁ • (a - z₀)‖ + ‖w₂ • (b - z₀)‖ + ‖w₃ • (c - z₀)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = w₁ * ‖a - z₀‖ + w₂ * ‖b - z₀‖ + w₃ * ‖c - z₀‖ := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg hw1, abs_of_nonneg hw2, abs_of_nonneg hw3]
        _ ≤ w₁ * M + w₂ * M + w₃ * M := by gcongr
        _ = M := by rw [← add_mul, ← add_mul, hsum, one_mul]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    have hr_le : r ≤ dMin / (2 * M) := min_le_right _ _
    calc r * ‖w₁ • (a - z₀) + w₂ • (b - z₀) + w₃ • (c - z₀)‖
        ≤ (dMin / (2 * M)) * M := by gcongr
      _ = dMin / 2 := by field_simp [hM_pos.ne']
      _ < dMin := by linarith
  let γ₁ := faceSegGeodesic T i ha'_f hb'_f
  let γ₂ := faceSegGeodesic T i hb'_f hc'_f
  let γ₃ := faceSegGeodesic T i hc'_f ha'_f
  have h1 := faceSegGeodesic_spec T i ha'_f hb'_f
  have h2 := faceSegGeodesic_spec T i hb'_f hc'_f
  have h3 := faceSegGeodesic_spec T i hc'_f ha'_f
  let bdy : TerrainSpSeparatorBoundary T :=
    .triangle (T.homeomorphBase ⟨a', T.base.faceSet_subset i ha'_f⟩)
      (T.homeomorphBase ⟨b', T.base.faceSet_subset i hb'_f⟩)
      (T.homeomorphBase ⟨c', T.base.faceSet_subset i hc'_f⟩)
      γ₁ γ₂ γ₃ h1.1 h1.2.1 h2.1 h2.2.1 h3.1 h3.2.1
  refine ⟨{
    boundary := bdy
    regionIn := {p : ↥T.surface | projFromR3 p.1 ∈ closedTri a' b' c'}
    regionOut := {p : ↥T.surface | projFromR3 p.1 ∉ openTri a' b' c'}
    isClosed_in := (isClosed_closedTri a' b' c').preimage
      (continuous_projFromR3.comp continuous_subtype_val)
    isClosed_out := (isOpen_openTri a' b' c').isClosed_compl.preimage
      (continuous_projFromR3.comp continuous_subtype_val)
    cover := by
      ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases hopen : projFromR3 p.1 ∈ openTri a' b' c'
      · exact Or.inl (openTri_subset_closedTri a' b' c' hopen)
      · exact Or.inr hopen
    inter_subset := by
      intro p ⟨hp_in, hp_out⟩
      rw [bdy.trace_eq]
      rcases closedTri_sdiff_openTri_subset hpos' hp_in hp_out with hseg | hseg | hseg
      · exact Set.mem_iUnion₂.mpr ⟨γ₁, by simp [bdy, TerrainSpSeparatorBoundary.paths],
          mem_trace_of_proj_mem γ₁ (h1.2.2.symm ▸ hseg)⟩
      · exact Set.mem_iUnion₂.mpr ⟨γ₂, by simp [bdy, TerrainSpSeparatorBoundary.paths],
          mem_trace_of_proj_mem γ₂ (h2.2.2.symm ▸ hseg)⟩
      · exact Set.mem_iUnion₂.mpr ⟨γ₃, by simp [bdy, TerrainSpSeparatorBoundary.paths],
          mem_trace_of_proj_mem γ₃ (h3.2.2.symm ▸ hseg)⟩
    pointsIn := {p₀}
    mem_pointsIn_iff := by
      intro p
      simp only [Finset.mem_singleton, Set.mem_ofPred_eq]
      constructor
      · rintro rfl; exact ⟨hp₀, hz₀_cl⟩
      · rintro ⟨hpP, hp_cl⟩
        by_contra hne
        have hp' : p ∈ P' := Finset.mem_erase.mpr ⟨hne, hpP⟩
        exact not_lt_of_ge (Finset.inf'_le (f := fun q : ↥T.surface ↦ dist (projFromR3 q.1) z₀)
          hp') (hrad _ hp_cl)
    card_in_ge := by
      rw [Finset.card_singleton, Nat.cast_one]
      have hle4 : (P.card : ℝ) ≤ 4 := by exact_mod_cast hP4
      linarith
    card_in_le := by
      rw [Finset.card_singleton, Nat.cast_one]
      have hge2 : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP2
      linarith
  }⟩

/-- Tree path edges depend only on endpoints up to equality of the starting vertex. -/
private lemma treePath_edges_cast {V : Type*} {G : SimpleGraph V} {u₁ u₂ v : V} (h : u₁ = u₂)
    (p : G.Walk u₁ v) (q : G.Walk u₂ v) (hTree : G.IsTree) (hp : p.IsPath) (hq : q.IsPath) :
    p.edges = q.edges := by
  subst h
  rw [(hTree.existsUnique_path u₁ v).unique hp hq]

/-- Any vertex of `M.spt.verts` lying in `triClosed τ` (`τ ∈ M.tris`) is one of the three vertices
of `τ`. -/
private lemma mem_tri_of_mem_triClosed {T : PolyhedralTerrain} {P : Finset ↥T.surface}
    (M : GluedTriangulation T P) {τ : Finset ↥M.spt.verts} (hτ : τ ∈ M.tris)
    {x : ↥M.spt.verts} (hx : x.1 ∈ triClosed τ) : x ∈ τ := by
  obtain ⟨a, b, c, rfl, htri⟩ := M.tri_spec τ hτ
  have hx_cl : x.1 ∈ closedTri a.1 b.1 c.1 := (triClosed_eq_closedTri htri.orient_pos) ▸ hx
  have hx_not : x.1 ∉ openTri a.1 b.1 c.1 := htri.no_vert_in x
  have hseg_or_end : ∀ {u v : ↥M.spt.verts}, M.G.Adj u v → x.1 ∈ segment ℝ u.1 v.1 →
      x = u ∨ x = v := by
    intro u v huv hseg
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr hxv
      · exfalso
        have hopen : x.1 ∈ openSegment ℝ u.1 v.1 := by
          obtain ⟨r, s, hr, hs, hrs, hEq⟩ := hseg
          have hr_pos : 0 < r := lt_of_le_of_ne hr fun h0 ↦ hxv (Subtype.ext (by
            have hs1 : s = 1 := by linarith
            rw [← hEq, ← h0, hs1]; simp))
          have hs_pos : 0 < s := lt_of_le_of_ne hs fun h0 ↦ hxu (Subtype.ext (by
            have hr1 : r = 1 := by linarith
            rw [← hEq, ← h0, hr1]; simp))
          exact ⟨r, s, hr_pos, hs_pos, hrs, hEq⟩
        exact M.adm.no_vert_in_openEdge u v x huv hopen
  rcases closedTri_sdiff_openTri_subset htri.orient_pos hx_cl hx_not with h1 | h2 | h3
  · rcases hseg_or_end htri.adj_ab h1 with rfl | rfl <;> simp
  · rcases hseg_or_end htri.adj_bc h2 with rfl | rfl <;> simp
  · rcases hseg_or_end htri.adj_ca h3 with rfl | rfl <;> simp

/-- Points of `P` whose planar projection lies in `regionOf M ℱ`. -/
private noncomputable def regPts {T : PolyhedralTerrain} {P : Finset ↥T.surface}
    (M : GluedTriangulation T P) (ℱ : Finset (Finset ↥M.spt.verts)) : Finset ↥T.surface := by
  classical
  exact P.filter fun p ↦ projFromR3 p.1 ∈ regionOf M ℱ

private lemma mem_regPts_iff {T : PolyhedralTerrain} {P : Finset ↥T.surface}
    (M : GluedTriangulation T P) {ℱ : Finset (Finset ↥M.spt.verts)} {p : ↥T.surface} :
    p ∈ regPts M ℱ ↔ p ∈ P ∧ projFromR3 p.1 ∈ regionOf M ℱ := by
  classical
  simp [regPts]

/-- Building a `TerrainBalancedSpSeparator` from a prefix sweep `prefixSweep M m`
(`1 ≤ m < M.bdLen`) when its point count lies in `[2|P|/9, 2|P|/3]`. -/
private lemma separator_of_prefixSweep {T : PolyhedralTerrain} {P : Finset ↥T.surface}
    (M : GluedTriangulation T P) {m : ℕ} (hm1 : 1 ≤ m) (hm : m < M.bdLen)
    (hlo : 2 * P.card ≤ 9 * (regPts M (prefixSweep M m)).card)
    (hhi : 3 * (regPts M (prefixSweep M m)).card ≤ 2 * P.card) :
    Nonempty (TerrainBalancedSpSeparator T P) := by
  classical
  have h0 : 0 < M.bdLen := Nat.lt_of_lt_of_le (by decide) M.bdLen_ge
  let v_m : ↥M.spt.verts := M.bdVert ⟨m, hm⟩
  have hvm_ne : v_m ≠ ⟨M.root, M.spt.root_mem⟩ := by
    intro hEq
    have hEq' : M.bdVert ⟨m, hm⟩ = M.bdVert ⟨0, h0⟩ := hEq.trans M.bdVert_zero.symm
    have hval : m = 0 := congrArg Fin.val (M.bdVert_inj hEq')
    omega
  obtain ⟨p, γfun, hp_path, hγ0, hγ1, hγ_cont, hγ_geo, hγ_img⟩ := M.spt.path_isGeodesic v_m
  let γ : TerrainGeodesic T := ⟨γfun, hγ_cont, hγ_geo⟩
  have hγ0_bd : (γ.curve 0).1 ∈ T.boundary := by
    change (γfun 0).1 ∈ T.boundary
    rw [hγ0, PolyhedralTerrain.homeomorphBase_apply_val, T.boundary_eq_image]
    exact ⟨M.root, M.root_bd, rfl⟩
  have hγ1_bd : (γ.curve 1).1 ∈ T.boundary := by
    change (γfun 1).1 ∈ T.boundary
    rw [hγ1, PolyhedralTerrain.homeomorphBase_apply_val, T.boundary_eq_image]
    exact ⟨v_m.1, (M.bdVert_mem_iff v_m).mpr ⟨⟨m, hm⟩, rfl⟩, rfl⟩
  have hedges_eq : p.edges = (treePath M (M.bdVert ⟨0, h0⟩) v_m).edges :=
    treePath_edges_cast M.bdVert_zero.symm p (treePath M (M.bdVert ⟨0, h0⟩) v_m)
      M.spt.isTree hp_path (treePath_isPath M _ _)
  let ℱ := prefixSweep M m
  have hℱ_sub : ℱ ⊆ M.tris := prefixSweep_subset M m
  refine ⟨{
    boundary := .path γ hγ0_bd hγ1_bd
    regionIn := {q : ↥T.surface | projFromR3 q.1 ∈ regionOf M ℱ}
    regionOut := {q : ↥T.surface | projFromR3 q.1 ∈ regionOf M (M.tris \ ℱ)}
    isClosed_in := (isClosed_regionOf M hℱ_sub).preimage
      (continuous_projFromR3.comp continuous_subtype_val)
    isClosed_out := (isClosed_regionOf M Finset.sdiff_subset).preimage
      (continuous_projFromR3.comp continuous_subtype_val)
    cover := by
      ext q; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hq_reg : projFromR3 q.1 ∈ regionOf M ℱ ∪ regionOf M (M.tris \ ℱ) := by
        rw [regionOf_union_compl M hℱ_sub]; exact (T.proj_mem_base q).1
      exact hq_reg
    inter_subset := by
      intro q ⟨hq1, hq2⟩
      have hq_cut : projFromR3 q.1 ∈ ⋃ e ∈ cutEdges M ℱ, edgeSeg M e :=
        regionOf_inter_sdiff_subset_cutEdges M hℱ_sub ⟨hq1, hq2⟩
      obtain ⟨e, he_cut, hq_e⟩ := Set.mem_iUnion₂.mp hq_cut
      have he_p : e ∈ p.edges := by
        rw [hedges_eq]
        exact List.mem_toFinset.mp (cutEdges_prefixSweep_subset M hm he_cut)
      have hq_img : projFromR3 q.1 ∈ (fun t ↦ projFromR3 (γ.curve t).1) '' Set.Icc 0 1 := by
        change projFromR3 q.1 ∈ (fun t ↦ projFromR3 (γfun t).1) '' Set.Icc 0 1
        rw [hγ_img]
        simp only [hvm_ne, ↓reduceIte]
        induction e using Sym2.ind with | _ a b =>
          rw [edgeSeg_mk] at hq_e
          exact Set.mem_iUnion₂.mpr ⟨s(a, b), he_p, hq_e⟩
      rw [TerrainSpSeparatorBoundary.trace_eq]
      exact Set.mem_iUnion₂.mpr ⟨γ, by simp [TerrainSpSeparatorBoundary.paths],
        mem_trace_of_proj_mem γ hq_img⟩
    pointsIn := regPts M ℱ
    mem_pointsIn_iff := fun q ↦ mem_regPts_iff M
    card_in_ge := by
      have hlo' : (2 * P.card : ℝ) ≤ (9 * (regPts M ℱ).card : ℝ) := by exact_mod_cast hlo
      linarith
    card_in_le := by
      have hhi' : (3 * (regPts M ℱ).card : ℝ) ≤ (2 * P.card : ℝ) := by exact_mod_cast hhi
      linarith
  }⟩

/-- Building a `TerrainBalancedSpSeparator` from a cotree subtree `subTrisOf M x (some τ₀)`
when its point count lies in `[2|P|/9, 2|P|/3]`. -/
private lemma separator_of_subTrisOf {T : PolyhedralTerrain} {P : Finset ↥T.surface}
    (M : GluedTriangulation T P) {x : Option ↥M.tris} {τ₀ : ↥M.tris}
    (hxy : (cotree M).Adj x (some τ₀))
    (hx_root : ((cotree M).deleteEdges {s(x, some τ₀)}).Reachable none x)
    (hlo : 2 * P.card ≤ 9 * (regPts M (subTrisOf M x (some τ₀))).card)
    (hhi : 3 * (regPts M (subTrisOf M x (some τ₀))).card ≤ 2 * P.card) :
    Nonempty (TerrainBalancedSpSeparator T P) := by
  classical
  obtain ⟨e₀, he0_spec, _⟩ := existsUnique_nonTreeEdge_of_cotree_adj M hxy
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    have huv_adj : M.G.Adj u₀ v₀ := ((mem_nonTreeEdges_iff M).mp he0_spec.1).1
    have huv_ne : u₀ ≠ v₀ := M.G.ne_of_adj huv_adj
    have hbd_eq := bdEdges_subTrisOf M hxy hx_root he0_spec
    obtain ⟨w, p, γ₁fun, γ₂fun, hp_path, h10, h11, h1_cont, h1_geo, h20, h21, h2_cont, h2_geo,
      h12_img⟩ := M.spt.lca_paths_isGeodesic u₀ v₀
    have hp_eq : p = treePath M u₀ v₀ := treePath_unique M p hp_path
    obtain ⟨i, hu₀_f, hv₀_f⟩ := M.edge_in_face u₀ v₀ huv_adj
    let γ₃ : TerrainGeodesic T := faceSegGeodesic T i hu₀_f hv₀_f
    have h3_spec := faceSegGeodesic_spec T i hu₀_f hv₀_f
    let γ₁ : TerrainGeodesic T := ⟨γ₁fun, h1_cont, h1_geo⟩
    let γ₂ : TerrainGeodesic T := ⟨γ₂fun, h2_cont, h2_geo⟩
    let γ₂r : TerrainGeodesic T := γ₂.reverse
    let uS : ↥T.surface := T.homeomorphBase ⟨u₀.1, M.spt.verts_sub u₀.1 u₀.2⟩
    let vS : ↥T.surface := T.homeomorphBase ⟨v₀.1, M.spt.verts_sub v₀.1 v₀.2⟩
    let wS : ↥T.surface := T.homeomorphBase ⟨w.1, M.spt.verts_sub w.1 w.2⟩
    have h30 : γ₃.curve 0 = uS := by
      have := h3_spec.1; exact this.trans (congrArg T.homeomorphBase (Subtype.ext rfl))
    have h31 : γ₃.curve 1 = vS := by
      have := h3_spec.2.1; exact this.trans (congrArg T.homeomorphBase (Subtype.ext rfl))
    have h2r0 : γ₂r.curve 0 = vS := γ₂.reverse_curve_zero.trans h21
    have h2r1 : γ₂r.curve 1 = wS := γ₂.reverse_curve_one.trans h20
    let bdy : TerrainSpSeparatorBoundary T :=
      .triangle uS vS wS γ₃ γ₂r γ₁ h30 h31 h2r0 h2r1 h10 h11
    let ℱ := subTrisOf M x (some τ₀)
    have hℱ_sub : ℱ ⊆ M.tris := subTrisOf_subset M _ _
    refine ⟨{
      boundary := bdy
      regionIn := {q : ↥T.surface | projFromR3 q.1 ∈ regionOf M ℱ}
      regionOut := {q : ↥T.surface | projFromR3 q.1 ∈ regionOf M (M.tris \ ℱ)}
      isClosed_in := (isClosed_regionOf M hℱ_sub).preimage
        (continuous_projFromR3.comp continuous_subtype_val)
      isClosed_out := (isClosed_regionOf M Finset.sdiff_subset).preimage
        (continuous_projFromR3.comp continuous_subtype_val)
      cover := by
        ext q; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hq_reg : projFromR3 q.1 ∈ regionOf M ℱ ∪ regionOf M (M.tris \ ℱ) := by
          rw [regionOf_union_compl M hℱ_sub]; exact (T.proj_mem_base q).1
        exact hq_reg
      inter_subset := by
        intro q ⟨hq1, hq2⟩
        have hq_cut : projFromR3 q.1 ∈ ⋃ e ∈ cutEdges M ℱ, edgeSeg M e :=
          regionOf_inter_sdiff_subset_cutEdges M hℱ_sub ⟨hq1, hq2⟩
        obtain ⟨e, he_cut, hq_e⟩ := Set.mem_iUnion₂.mp hq_cut
        have he_bd : e ∈ insert s(u₀, v₀) (treePath M u₀ v₀).edges.toFinset :=
          hbd_eq ▸ cutEdges_subset_bdEdges M hℱ_sub he_cut
        rw [bdy.trace_eq]
        rcases Finset.mem_insert.mp he_bd with rfl | he_p
        · rw [edgeSeg_mk] at hq_e
          exact Set.mem_iUnion₂.mpr ⟨γ₃, by simp [bdy, TerrainSpSeparatorBoundary.paths],
            mem_trace_of_proj_mem γ₃ (h3_spec.2.2.symm ▸ hq_e)⟩
        · have he_p' : e ∈ p.edges := hp_eq ▸ List.mem_toFinset.mp he_p
          have hq_u : projFromR3 q.1 ∈
              (fun t ↦ projFromR3 (γ₁fun t).1) '' Set.Icc (0 : ℝ) 1 ∪
              (fun t ↦ projFromR3 (γ₂fun t).1) '' Set.Icc (0 : ℝ) 1 := by
            rw [h12_img]
            simp only [huv_ne, ↓reduceIte]
            induction e using Sym2.ind with | _ a b =>
              rw [edgeSeg_mk] at hq_e
              exact Set.mem_iUnion₂.mpr ⟨s(a, b), he_p', hq_e⟩
          rcases hq_u with hq_1 | hq_2
          · exact Set.mem_iUnion₂.mpr ⟨γ₁, by simp [bdy, TerrainSpSeparatorBoundary.paths],
              mem_trace_of_proj_mem γ₁ hq_1⟩
          · have hq_tr2 : q ∈ γ₂.trace := mem_trace_of_proj_mem γ₂ hq_2
            exact Set.mem_iUnion₂.mpr ⟨γ₂r, by simp [bdy, TerrainSpSeparatorBoundary.paths],
              γ₂.reverse_trace.symm ▸ hq_tr2⟩
      pointsIn := regPts M ℱ
      mem_pointsIn_iff := fun q ↦ mem_regPts_iff M
      card_in_ge := by
        have hlo' : (2 * P.card : ℝ) ≤ (9 * (regPts M ℱ).card : ℝ) := by exact_mod_cast hlo
        linarith
      card_in_le := by
        have hhi' : (3 * (regPts M ℱ).card : ℝ) ≤ (2 * P.card : ℝ) := by exact_mod_cast hhi
        linarith
    }⟩

/-- Dual-tree descent on a cotree subtree whose point count exceeds `2|P|/3`, finding a descendant
cotree subtree with point count in `[2|P|/9, 2|P|/3]` (requires `5 ≤ P.card`). -/
private lemma dual_tree_descent {T : PolyhedralTerrain} {P : Finset ↥T.surface}
    (M : GluedTriangulation T P) (hP5 : 5 ≤ P.card) :
    ∀ k : ℕ, ∀ (x : Option ↥M.tris) (τ₀ : ↥M.tris),
      (cotree M).Adj x (some τ₀) →
      ((cotree M).deleteEdges {s(x, some τ₀)}).Reachable none x →
      (subTrisOf M x (some τ₀)).card ≤ k →
      2 * P.card < 3 * (regPts M (subTrisOf M x (some τ₀))).card →
      Nonempty (TerrainBalancedSpSeparator T P) := by
  classical
  intro k
  induction k with
  | zero =>
    intro x τ₀ _ _ hcard _
    have hmem : τ₀.1 ∈ subTrisOf M x (some τ₀) := (mem_subTrisOf_iff M).mpr (Reachable.refl _)
    have hpos : 0 < (subTrisOf M x (some τ₀)).card := Finset.card_pos.mpr ⟨τ₀.1, hmem⟩
    omega
  | succ k ih =>
    intro x τ₀ hxy hx_root hcard hgt
    let cnt : Finset (Finset ↥M.spt.verts) → ℕ := fun ℱ ↦ (regPts M ℱ).card
    change 2 * P.card < 3 * cnt (subTrisOf M x (some τ₀)) at hgt
    obtain ⟨u₀, v₀, w₀, S₁, S₂, hτ₀_eq, _, hdecomp, _, _, hlt1, hlt2, hS1_spec, hS2_spec⟩ :=
      subTrisOf_decomp M hxy hx_root
    have hcard_single : ∀ z : ℂ, (P.filter fun p ↦ projFromR3 p.1 = z).card ≤ 1 := fun z ↦
      Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦
        surface_eq_of_proj_eq T
          ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    have hproj_in_τ0 : ∀ p ∈ P, projFromR3 p.1 ∈ triClosed τ₀.1 →
        projFromR3 p.1 = u₀.1 ∨ projFromR3 p.1 = v₀.1 ∨ projFromR3 p.1 = w₀.1 := by
      intro p hp hcl
      let vx : ↥M.spt.verts := ⟨projFromR3 p.1, M.spt.targets_sub (M.pts_sub p hp)⟩
      have hvx : vx ∈ τ₀.1 := mem_tri_of_mem_triClosed M τ₀.2 hcl
      rw [hτ₀_eq] at hvx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvx
      rcases hvx with h1 | h2 | h3
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (Or.inl (congrArg Subtype.val h2))
      · exact Or.inr (Or.inr (congrArg Subtype.val h3))
    have hreg_decomp : regionOf M (subTrisOf M x (some τ₀)) =
        triClosed τ₀.1 ∪ regionOf M S₁ ∪ regionOf M S₂ := by
      rw [hdecomp, regionOf_union, regionOf_union]
      congr 2; ext z; simp [mem_regionOf_iff]
    rcases hS1_spec with rfl | ⟨τ₁, hadj1, hroot1, rfl, hv1, hw1⟩
    · rcases hS2_spec with rfl | ⟨τ₂, hadj2, hroot2, rfl, hw2, hu2⟩
      · exfalso
        have hsub3 : regPts M (subTrisOf M x (some τ₀)) ⊆
            (P.filter fun p ↦ projFromR3 p.1 = u₀.1) ∪
            ((P.filter fun p ↦ projFromR3 p.1 = v₀.1) ∪
             (P.filter fun p ↦ projFromR3 p.1 = w₀.1)) := by
          intro p hp
          obtain ⟨hpP, hreg⟩ := (mem_regPts_iff M).mp hp
          rw [hreg_decomp, regionOf_empty, Set.union_empty, Set.union_empty] at hreg
          rcases hproj_in_τ0 p hpP hreg with h1 | h2 | h3
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP, h1⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP, h2⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, h3⟩))
        have hle3 : cnt (subTrisOf M x (some τ₀)) ≤ 3 :=
          (Finset.card_le_card hsub3).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add (hcard_single u₀.1)
              ((Finset.card_union_le _ _).trans
                (Nat.add_le_add (hcard_single v₀.1) (hcard_single w₀.1)))))
        omega
      · have hsub : regPts M (subTrisOf M x (some τ₀)) ⊆
            regPts M (subTrisOf M (some τ₀) (some τ₂)) ∪
            (P.filter fun p ↦ projFromR3 p.1 = v₀.1) := by
          intro p hp
          obtain ⟨hpP, hreg⟩ := (mem_regPts_iff M).mp hp
          rw [hreg_decomp, regionOf_empty, Set.union_empty] at hreg
          rcases hreg with hcl | hS2
          · rcases hproj_in_τ0 p hpP hcl with hu | hv | hw
            · exact Finset.mem_union_left _ ((mem_regPts_iff M).mpr ⟨hpP, hu ▸ hu2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, hv⟩)
            · exact Finset.mem_union_left _ ((mem_regPts_iff M).mpr ⟨hpP, hw ▸ hw2⟩)
          · exact Finset.mem_union_left _ ((mem_regPts_iff M).mpr ⟨hpP, hS2⟩)
        have hle : cnt (subTrisOf M x (some τ₀)) ≤ cnt (subTrisOf M (some τ₀) (some τ₂)) + 1 :=
          (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (hcard_single v₀.1) _))
        have hge29 : 2 * P.card ≤ 9 * cnt (subTrisOf M (some τ₀) (some τ₂)) := by omega
        by_cases hhi2 : 3 * cnt (subTrisOf M (some τ₀) (some τ₂)) ≤ 2 * P.card
        · exact separator_of_subTrisOf M hadj2 hroot2 hge29 hhi2
        · exact ih (some τ₀) τ₂ hadj2 hroot2 (by omega) (Nat.lt_of_not_ge hhi2)
    · rcases hS2_spec with rfl | ⟨τ₂, hadj2, hroot2, rfl, hw2, hu2⟩
      · have hsub : regPts M (subTrisOf M x (some τ₀)) ⊆
            regPts M (subTrisOf M (some τ₀) (some τ₁)) ∪
            (P.filter fun p ↦ projFromR3 p.1 = u₀.1) := by
          intro p hp
          obtain ⟨hpP, hreg⟩ := (mem_regPts_iff M).mp hp
          rw [hreg_decomp, regionOf_empty, Set.union_empty] at hreg
          rcases hreg with hcl | hS1
          · rcases hproj_in_τ0 p hpP hcl with hu | hv | hw
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, hu⟩)
            · exact Finset.mem_union_left _ ((mem_regPts_iff M).mpr ⟨hpP, hv ▸ hv1⟩)
            · exact Finset.mem_union_left _ ((mem_regPts_iff M).mpr ⟨hpP, hw ▸ hw1⟩)
          · exact Finset.mem_union_left _ ((mem_regPts_iff M).mpr ⟨hpP, hS1⟩)
        have hle : cnt (subTrisOf M x (some τ₀)) ≤ cnt (subTrisOf M (some τ₀) (some τ₁)) + 1 :=
          (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (hcard_single u₀.1) _))
        have hge29 : 2 * P.card ≤ 9 * cnt (subTrisOf M (some τ₀) (some τ₁)) := by omega
        by_cases hhi1 : 3 * cnt (subTrisOf M (some τ₀) (some τ₁)) ≤ 2 * P.card
        · exact separator_of_subTrisOf M hadj1 hroot1 hge29 hhi1
        · exact ih (some τ₀) τ₁ hadj1 hroot1 (by omega) (Nat.lt_of_not_ge hhi1)
      · have hsub : regPts M (subTrisOf M x (some τ₀)) ⊆
            regPts M (subTrisOf M (some τ₀) (some τ₁)) ∪
            regPts M (subTrisOf M (some τ₀) (some τ₂)) := by
          intro p hp
          obtain ⟨hpP, hreg⟩ := (mem_regPts_iff M).mp hp
          rw [hreg_decomp] at hreg
          rcases hreg with (hcl | hS1) | hS2
          · rcases hproj_in_τ0 p hpP hcl with hu | hv | hw
            · exact Finset.mem_union_right _ ((mem_regPts_iff M).mpr ⟨hpP, hu ▸ hu2⟩)
            · exact Finset.mem_union_left _ ((mem_regPts_iff M).mpr ⟨hpP, hv ▸ hv1⟩)
            · exact Finset.mem_union_left _ ((mem_regPts_iff M).mpr ⟨hpP, hw ▸ hw1⟩)
          · exact Finset.mem_union_left _ ((mem_regPts_iff M).mpr ⟨hpP, hS1⟩)
          · exact Finset.mem_union_right _ ((mem_regPts_iff M).mpr ⟨hpP, hS2⟩)
        have hle : cnt (subTrisOf M x (some τ₀)) ≤
            cnt (subTrisOf M (some τ₀) (some τ₁)) + cnt (subTrisOf M (some τ₀) (some τ₂)) :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        by_cases h1 : 2 * P.card ≤ 9 * cnt (subTrisOf M (some τ₀) (some τ₁))
        · by_cases hhi1 : 3 * cnt (subTrisOf M (some τ₀) (some τ₁)) ≤ 2 * P.card
          · exact separator_of_subTrisOf M hadj1 hroot1 h1 hhi1
          · exact ih (some τ₀) τ₁ hadj1 hroot1 (by omega) (Nat.lt_of_not_ge hhi1)
        · have h2 : 2 * P.card ≤ 9 * cnt (subTrisOf M (some τ₀) (some τ₂)) := by omega
          by_cases hhi2 : 3 * cnt (subTrisOf M (some τ₀) (some τ₂)) ≤ 2 * P.card
          · exact separator_of_subTrisOf M hadj2 hroot2 h2 hhi2
          · exact ih (some τ₀) τ₂ hadj2 hroot2 (by omega) (Nat.lt_of_not_ge hhi2)

end Helpers

section MainTheorem

/-- **Theorem 4 (`\label{thm7}`, `main.tex` lines 677–680)** (Abam–de Berg–Seraji, SODA 2017):
for every triangulated polyhedral terrain `T` and every finite set `P` of `n ≥ 2` points on
`T.surface`, there exists a balanced sp-separator — either a boundary-to-boundary shortest path
`π(u, v)` (`u, v ∈ ∂𝒯`) or a shortest-path triangle `Δ(u, v, w)` — partitioning `T.surface` into
closed regions `regionIn`, `regionOut` with `2n / 9 ≤ |P ∩ regionIn| ≤ 2n / 3`.

(The `2 ≤ P.card` hypothesis is sharp: `thm7_false_n_eq_one` in `TerrainGeom.lean` proves that no
natural number lies in `[2/9, 2/3]` when `n = 1`.) -/
theorem terrain_balanced_sp_separator (T : PolyhedralTerrain) (P : Finset ↥T.surface)
    (hP : 2 ≤ P.card) :
    Nonempty (TerrainBalancedSpSeparator T P) := by
  classical
  by_cases hle4 : P.card ≤ 4
  · exact exists_separator_small T P hP hle4
  · have hP5 : 5 ≤ P.card := by omega
    obtain ⟨M⟩ := exists_gluedTriangulation T P
    let cnt : Finset (Finset ↥M.spt.verts) → ℕ := fun ℱ ↦ (regPts M ℱ).card
    have hcnt_zero : cnt (prefixSweep M 0) = 0 := by
      have hemp : regPts M (prefixSweep M 0) = ∅ := by
        ext p; simp [mem_regPts_iff, prefixSweep_zero, regionOf_empty]
      simp [cnt, hemp]
    have hcnt_full : cnt (prefixSweep M M.bdLen) = P.card := by
      have hfilt : regPts M (prefixSweep M M.bdLen) = P := by
        ext p; simp only [mem_regPts_iff, prefixSweep_full, regionOf_all, and_iff_left_iff_imp]
        intro _; exact (T.proj_mem_base p).1
      simp [cnt, hfilt]
    have hex_ge : ∃ m : ℕ, 2 * P.card ≤ 9 * cnt (prefixSweep M m) :=
      ⟨M.bdLen, by rw [hcnt_full]; omega⟩
    let mStar : ℕ := Nat.find hex_ge
    have hmStar_ge : 2 * P.card ≤ 9 * cnt (prefixSweep M mStar) := Nat.find_spec hex_ge
    have hmStar_pos : 0 < mStar := by
      by_contra h0
      have h0' : mStar = 0 := by omega
      rw [h0', hcnt_zero] at hmStar_ge; omega
    have hmStar_le : mStar ≤ M.bdLen := Nat.find_min' hex_ge (by rw [hcnt_full]; omega)
    let m : ℕ := mStar - 1
    have hm_succ : m + 1 = mStar := by omega
    have hm_lt : m < M.bdLen := by omega
    have hm_lt_ge : 9 * cnt (prefixSweep M m) < 2 * P.card :=
      Nat.lt_of_not_ge (Nat.find_min hex_ge (by omega : m < mStar))
    by_cases hhi : 3 * cnt (prefixSweep M mStar) ≤ 2 * P.card
    · have hmStar_lt : mStar < M.bdLen := by
        by_contra hge
        have hEq : mStar = M.bdLen := by omega
        rw [hEq, hcnt_full] at hhi; omega
      exact separator_of_prefixSweep M (by omega) hmStar_lt hmStar_ge hhi
    · have hsub_un : regPts M (prefixSweep M mStar) ⊆
          regPts M (prefixSweep M m) ∪ regPts M (bdBranch M ⟨m, hm_lt⟩) := by
        intro p hp
        obtain ⟨hpP, hreg⟩ := (mem_regPts_iff M).mp hp
        rw [← hm_succ, prefixSweep_succ M hm_lt, regionOf_union] at hreg
        rcases hreg with h1 | h2
        · exact Finset.mem_union_left _ ((mem_regPts_iff M).mpr ⟨hpP, h1⟩)
        · exact Finset.mem_union_right _ ((mem_regPts_iff M).mpr ⟨hpP, h2⟩)
      have hcnt_un : cnt (prefixSweep M mStar) ≤
          cnt (prefixSweep M m) + cnt (bdBranch M ⟨m, hm_lt⟩) :=
        (Finset.card_le_card hsub_un).trans (Finset.card_union_le _ _)
      have hbr_ge : 2 * P.card ≤ 9 * cnt (bdBranch M ⟨m, hm_lt⟩) := by omega
      have hbr_ne : bdBranch M ⟨m, hm_lt⟩ ≠ ∅ := by
        intro hemp; rw [hemp] at hbr_ge
        have h0 : regPts M ∅ = ∅ := by ext p; simp [mem_regPts_iff, regionOf_empty]
        have h0' : cnt ∅ = 0 := by simp [cnt, h0]
        omega
      have hnt : bEdge M ⟨m, hm_lt⟩ ∉ M.spt.tree.edgeSet := fun ht ↦
        hbr_ne ((bdBranch_spec M ⟨m, hm_lt⟩).1 ht)
      obtain ⟨τ, hadj, hbr_eq, _, _⟩ := (bdBranch_spec M ⟨m, hm_lt⟩).2 hnt
      rw [hbr_eq] at hbr_ge
      by_cases hhi_br : 3 * cnt (subTrisOf M none (some τ)) ≤ 2 * P.card
      · exact separator_of_subTrisOf M hadj (Reachable.refl none) hbr_ge hhi_br
      · exact dual_tree_descent M hP5 (subTrisOf M none (some τ)).card none τ hadj
          (Reachable.refl none) le_rfl (Nat.lt_of_not_ge hhi_br)

end MainTheorem

end Papers.arxiv_2103_05931
