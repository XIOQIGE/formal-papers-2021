module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Martin Gronemann,
   Chrysanthi N. Raftopoulou, "On the Queue Number of Planar Graphs", arXiv:2106.08003,
   https://arxiv.org/abs/2106.08003. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2106_08003.PlanarThreeTreeQueues

/-!
# Repaired Lemma `lem:at-most-2`, Sector Separation, and Source-Note Disproof

This module proves:
* `Papers.arxiv_2106_08003.lemma_at_most_two`: repaired `lem:at-most-2` (`main.tex:390-397`) —
  `N_2(u)` and `N_3(u)` each lie in at most two `H_{j+1}`-components and `N_3(u)` strictly
  precedes `N_2(u)`.
* `Papers.arxiv_2106_08003.sectorKey_top_side_separation`: in shifted `sectorKeyAtNode` order
  around `u`, no side child face lies strictly between two top child faces (`main.tex:580-587`).
* `Papers.arxiv_2106_08003.no_N2_before_N3_of_T1_T4` and
  `Papers.arxiv_2106_08003.counterexample_lemma_at_most_two_literal_order`: universal proof and
  concrete `13`-vertex witness refuting the literal `N_2`-before-`N_3` clause in `main.tex:390-393`.
-/

public section

namespace Papers.arxiv_2106_08003

open SimpleGraph

/-! ### 4. Repaired Lemma `lem:at-most-2`, Sector Separation, and Source-Note Disproof -/

section LemmaAtMostTwo

/-- `isTopChildFace T p u q` holds when `q ∈ type3ChildFaces (subtreeAt p)` has `u` as its
`topVertex` (`Q_2`) in `faceDrawing T p`. -/
@[expose] def isTopChildFace (T : StackTree) (p : FacePos T) (u : StackNode (subtreeAt p))
    (q : FacePos (subtreeAt p)) : Prop :=
  ∃ (hq : q ∈ type3ChildFaces (subtreeAt p)),
    let hm := three_le_length_of_mem_type3ChildFaces T p hq
    ((type3Verts (subtreeAt p)).get
      ((faceDrawing T p hm).topVertex (innerTriOfChildFace T p q hq))) = u

/-- `isMidChildFace T p u q` holds when `q ∈ type3ChildFaces (subtreeAt p)` has `u` as its
`midVertex` (`Q_3`, side vertex) in `faceDrawing T p`. -/
@[expose] def isMidChildFace (T : StackTree) (p : FacePos T) (u : StackNode (subtreeAt p))
    (q : FacePos (subtreeAt p)) : Prop :=
  ∃ (hq : q ∈ type3ChildFaces (subtreeAt p)),
    let hm := three_le_length_of_mem_type3ChildFaces T p hq
    ((type3Verts (subtreeAt p)).get
      ((faceDrawing T p hm).midVertex (innerTriOfChildFace T p q hq))) = u

/-- **Repaired Lemma `lem:at-most-2` (`main.tex:390-397`)**:
For every vertex `u` of `stackGraph T` (at peeling level `j`):
1. The set of next-level components `p ∈ type3FacesAt T j` containing vertices of `N_2(u)` (edges
   to `u` in `Q_2` with `π_H u < π_H v`) has cardinality at most `2`.
2. The set of next-level components `p ∈ type3FacesAt T j` containing vertices of `N_3(u)` (edges
   to `u` in `Q_3` with `π_H u < π_H v`) has cardinality at most `2`.
3. Every vertex `v_3 ∈ N_3(u)` strictly precedes every vertex `v_2 ∈ N_2(u)` in `stackLayoutOrder T`
   (note: repairing the swapped `N_2`-before-`N_3` order stated in `main.tex:390-393`; see
   `no_N2_before_N3_of_T1_T4` and `counterexample_lemma_at_most_two_literal_order`). -/
theorem lemma_at_most_two (T : StackTree) (u : StackVert T) :
    let j := stackLevel T u
    let C2 : Set (FacePos T) := { p | p ∈ type3FacesAt T j ∧
      ∃ x : StackNode T, nodeCompFace T x = p ∧
        (stackQueuePages T 2).Adj u (Sum.inr x) ∧
        stackLayoutOrder T u < stackLayoutOrder T (Sum.inr x) }
    let C3 : Set (FacePos T) := { p | p ∈ type3FacesAt T j ∧
      ∃ x : StackNode T, nodeCompFace T x = p ∧
        (stackQueuePages T 3).Adj u (Sum.inr x) ∧
        stackLayoutOrder T u < stackLayoutOrder T (Sum.inr x) }
    (∃ p₁ p₂ : FacePos T, ∀ p ∈ C2, p = p₁ ∨ p = p₂) ∧
    (∃ p₁ p₂ : FacePos T, ∀ p ∈ C3, p = p₁ ∨ p = p₂) ∧
    (∀ v₃ v₂ : StackVert T,
      (stackQueuePages T 3).Adj u v₃ → stackLayoutOrder T u < stackLayoutOrder T v₃ →
      (stackQueuePages T 2).Adj u v₂ → stackLayoutOrder T u < stackLayoutOrder T v₂ →
      stackLayoutOrder T v₃ < stackLayoutOrder T v₂) := by
  classical
  intro j C2 C3
  have hle : ∀ {a b : StackVert T}, stackLayoutLt T a b → stackLevel T a ≤ stackLevel T b :=
    fun h ↦ by rcases h with h | ⟨h, _⟩ <;> omega
  -- Helper extracting the `faceRoleVert` equality for a forward binding edge `(u, v)`.
  have hfwd_bind : ∀ (s : Fin 3) {v : StackVert T},
      isBindingQueue T s u v → stackLayoutOrder T u < stackLayoutOrder T v →
      ∃ x : StackNode T, v = Sum.inr x ∧ stackLevel T (Sum.inr x) = j + 1 ∧
        u = faceRoleVert T j (nodeCompFace T x) s := by
    intro s v hb hlt
    rcases hb with ⟨_, h | h⟩
    · obtain ⟨hlt_lv, x, rfl, hu_eq⟩ := h
      have hmem := (memTriple_faceVerts_iff_faceRoleVert T (nodeCompFace_mem_faces T x) u).mpr
        ⟨s, hu_eq⟩
      have hspec := (type3FacesAt_level_spec T _ _ (nodeCompFace_mem_faces T x)).1
      have hju : j = stackLevel T (Sum.inr x) - 1 := by
        rcases hmem with h' | h' | h' <;> dsimp only [j] <;> rw [h']
        · exact hspec.1
        · exact hspec.2.1
        · exact hspec.2.2
      have hge1 : 1 ≤ stackLevel T (Sum.inr x) :=
        (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt_zero])).2 x trivial |>.2
      exact ⟨x, rfl, by omega, hju ▸ hu_eq⟩
    · rw [stackLayoutOrder_lt_iff] at hlt
      have := hle hlt; omega
  cases u with
  | inl i =>
    have hj0 : j = 0 := stackLevel_inl T i
    refine ⟨⟨.here, .here, fun p hp ↦ Or.inl (by simpa [hj0, type3FacesAt_zero] using hp.1)⟩,
      ⟨.here, .here, fun p hp ↦ Or.inl (by simpa [hj0, type3FacesAt_zero] using hp.1)⟩,
      fun v₃ v₂ h3 hlt3 h2 hlt2 ↦ ?_⟩
    obtain ⟨_, _, _, hu3⟩ := hfwd_bind 1 h3 hlt3
    obtain ⟨_, _, _, hu2⟩ := hfwd_bind 0 h2 hlt2
    rw [hj0] at hu3 hu2
    simp only [faceRoleVert_zero] at hu3 hu2
    exact absurd (Sum.inl.inj (hu3.symm.trans hu2)) (by decide)
  | inr xu =>
    have hge1 : 1 ≤ j :=
      (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt_zero])).2 xu trivial |>.2
    set par := nodeCompFace T xu
    have hpar_m : par ∈ type3FacesAt T (j - 1) := nodeCompFace_mem_faces T xu
    have hj_succ : j = (j - 1) + 1 := by omega
    let iu := nodeCompIdx T xu
    have hget_iu : liftNodeAt par ((type3Verts (subtreeAt par)).get iu) = xu := by
      rw [type3Verts_get_nodeCompIdx T xu]
      exact liftNodeAt_subNodeOfIn par xu (nodeCompFace_inSubFace T xu)
    -- Any `p ∈ type3FacesAt T j` with `Sum.inr xu = faceRoleVert T j p s` has parent `par`!
    have hchild_of_role : ∀ (s : Fin 3) (p : FacePos T), p ∈ type3FacesAt T j →
        Sum.inr xu = faceRoleVert T j p s →
        ∃ (q : FacePos (subtreeAt par)) (hq : q ∈ type3ChildFaces (subtreeAt par)),
          p = liftPosAt par q ∧
          (match s with
          | 0 => (faceDrawing T par (three_le_length_of_mem_type3ChildFaces T par hq)).topVertex
              (innerTriOfChildFace T par q hq)
          | 1 => (faceDrawing T par (three_le_length_of_mem_type3ChildFaces T par hq)).midVertex
              (innerTriOfChildFace T par q hq)
          | 2 => (faceDrawing T par (three_le_length_of_mem_type3ChildFaces T par hq)).botVertex
              (innerTriOfChildFace T par q hq)) = iu := by
      intro s p hp hrole
      have hp' : p ∈ type3FacesAt T ((j - 1) + 1) := hj_succ ▸ hp
      simp only [type3FacesAt_succ, List.mem_flatMap, List.mem_map] at hp'
      obtain ⟨par', hpar'_m, q, hq_m, rfl⟩ := hp'
      rw [hj_succ, faceRoleVert_liftPosAt T hpar'_m hq_m s] at hrole
      have hx_eq : xu = liftNodeAt par' ((type3Verts (subtreeAt par')).get _) := Sum.inr.inj hrole
      have hpar_eq : par = par' := by
        rw [show par = nodeCompFace T xu from rfl, hx_eq]
        exact nodeCompFace_eq_of_mem T hpar'_m (List.get_mem _ _)
      subst hpar_eq
      refine ⟨q, hq_m, rfl, ?_⟩
      have hnd := nodup_type3Verts (subtreeAt par)
      have hfin : ∀ r : Fin (type3Verts (subtreeAt par)).length,
          xu = liftNodeAt par ((type3Verts (subtreeAt par)).get r) → r = iu := by
        intro r hr
        have hget_eq : (type3Verts (subtreeAt par)).get r =
            (type3Verts (subtreeAt par)).get iu := by
          apply liftNodeAt_injective par
          rw [hget_iu, ← hr]
        have ha := List.Nodup.idxOf_getElem hnd r.val r.isLt
        have hb := List.Nodup.idxOf_getElem hnd iu.val iu.isLt
        exact Fin.ext
          (by rw [← ha, ← hb]; simpa using congrArg (type3Verts (subtreeAt par)).idxOf hget_eq)
      fin_cases s <;> exact hfin _ hx_eq
    -- Helper: if a finite set of `FacePos T` elements has `card ≤ 2`, it is covered by `∃ a b`.
    have hex2_of_card_le_two : ∀ (S : Finset (FacePos T)),
        S.card ≤ 2 → ∃ a b : FacePos T, ∀ x ∈ S, x = a ∨ x = b := by
      intro S hcard
      by_cases h0 : S = ∅
      · exact ⟨.here, .here, fun x hx ↦ (by simp [h0] at hx)⟩
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        let S' := S.erase a
        have hcard' : S'.card ≤ 1 := by
          dsimp only [S']
          have := Finset.card_erase_of_mem ha; omega
        by_cases h1 : S' = ∅
        · refine ⟨a, a, fun x hx ↦ Or.inl ?_⟩
          by_contra hne
          have : x ∈ S' := Finset.mem_erase.mpr ⟨hne, hx⟩
          simp [h1] at this
        · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr h1
          refine ⟨a, b, fun x hx ↦ ?_⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · right
            have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨hxa, hx⟩
            exact Finset.card_le_one.mp hcard' x hx' b hb
    -- Prove cardinality ≤ 2 for `C2` and `C3` via `lemma_side_top` + injectivity.
    have hcard_bound : ∀ (isTop : Bool),
        let S_faces : Set (FacePos T) := if isTop then C2 else C3
        ∃ p₁ p₂ : FacePos T, ∀ p ∈ S_faces, p = p₁ ∨ p = p₂ := by
      intro isTop S_faces
      by_cases hm : 3 ≤ (type3Verts (subtreeAt par)).length
      · let _ : Fintype (InnerTriangle (faceSupGraph T par hm)) := Fintype.ofFinite _
        let D := faceDrawing T par hm
        have hst := lemma_side_top (faceTriPoly T par hm) D iu
        let F_tri : Finset (InnerTriangle (faceSupGraph T par hm)) :=
          Finset.univ.filter fun t ↦ if isTop then D.topVertex t = iu else D.midVertex t = iu
        have hF_card : F_tri.card ≤ 2 := by
          cases isTop with
          | false => simpa [F_tri] using hst.2
          | true => simpa [F_tri] using hst.1
        -- Map `F_tri` to `Finset (FacePos T)` via `type3ChildFaces`!
        let Q_fin : Finset (FacePos (subtreeAt par)) :=
          (type3ChildFaces (subtreeAt par)).toFinset.filter fun q ↦
            ∃ (hq : q ∈ type3ChildFaces (subtreeAt par)),
              innerTriOfChildFace T par q hq ∈ F_tri
        have hQ_card : Q_fin.card ≤ 2 := by
          let f : FacePos (subtreeAt par) → Option (InnerTriangle (faceSupGraph T par hm)) :=
            fun q ↦ if hq : q ∈ type3ChildFaces (subtreeAt par) then
              some (innerTriOfChildFace T par q hq)
            else none
          have hinj_on : Set.InjOn f (Q_fin : Set (FacePos (subtreeAt par))) := by
            intro q₁ hq₁ q₂ hq₂ heq
            have hm₁ : q₁ ∈ type3ChildFaces (subtreeAt par) :=
              List.mem_toFinset.mp (Finset.mem_filter.mp hq₁).1
            have hm₂ : q₂ ∈ type3ChildFaces (subtreeAt par) :=
              List.mem_toFinset.mp (Finset.mem_filter.mp hq₂).1
            simp only [f, hm₁, hm₂, ↓reduceDIte, Option.some.injEq] at heq
            exact innerTriOfChildFace_injective T par hm₁ hm₂ heq
          have hsub : Q_fin.image f ⊆ F_tri.image some := by
            intro o ho
            obtain ⟨q, hq_m, rfl⟩ := Finset.mem_image.mp ho
            obtain ⟨hq_l, hq_ex⟩ := Finset.mem_filter.mp hq_m
            have hqm : q ∈ type3ChildFaces (subtreeAt par) := List.mem_toFinset.mp hq_l
            obtain ⟨_, ht_in⟩ := hq_ex
            simp only [f, hqm, ↓reduceDIte]
            exact Finset.mem_image.mpr ⟨_, ht_in, rfl⟩
          calc Q_fin.card
              = (Q_fin.image f).card := (Finset.card_image_of_injOn hinj_on).symm
            _ ≤ (F_tri.image some).card := Finset.card_le_card hsub
            _ ≤ F_tri.card := Finset.card_image_le
            _ ≤ 2 := hF_card
        have hP_card : (Q_fin.image (liftPosAt par)).card ≤ 2 :=
          Finset.card_image_le.trans hQ_card
        obtain ⟨p₁, p₂, hp12⟩ := hex2_of_card_le_two (Q_fin.image (liftPosAt par)) hP_card
        refine ⟨p₁, p₂, fun p hp ↦ hp12 p ?_⟩
        have ⟨hpm, x, hpx, hadj, hlt⟩ : p ∈ type3FacesAt T j ∧
            ∃ x : StackNode T, nodeCompFace T x = p ∧
              isBindingQueue T (if isTop then 0 else 1) (Sum.inr xu) (Sum.inr x) ∧
              stackLayoutOrder T (Sum.inr xu) < stackLayoutOrder T (Sum.inr x) := by
          cases isTop
          · simpa [S_faces, C3, stackQueuePages_three_adj] using hp
          · simpa [S_faces, C2, stackQueuePages_two_adj] using hp
        obtain ⟨x', hx', _, hu_role⟩ := hfwd_bind (if isTop then 0 else 1) hadj hlt
        cases hx'; rw [hpx] at hu_role
        obtain ⟨q, hq_m, rfl, htri_eq⟩ :=
          hchild_of_role (if isTop then 0 else 1) p hpm hu_role
        refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr hq_m, hq_m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        cases isTop <;> simpa [D] using htri_eq
      · -- `length < 3`, so NO child faces at all (`C2 = C3 = ∅`)!
        refine ⟨.here, .here, fun p hp ↦ ?_⟩
        exfalso
        have ⟨hpm, x, hpx, hadj, hlt⟩ : p ∈ type3FacesAt T j ∧
            ∃ x : StackNode T, nodeCompFace T x = p ∧
              isBindingQueue T (if isTop then 0 else 1) (Sum.inr xu) (Sum.inr x) ∧
              stackLayoutOrder T (Sum.inr xu) < stackLayoutOrder T (Sum.inr x) := by
          cases isTop
          · simpa [S_faces, C3, stackQueuePages_three_adj] using hp
          · simpa [S_faces, C2, stackQueuePages_two_adj] using hp
        obtain ⟨x', hx', _, hu_role⟩ := hfwd_bind (if isTop then 0 else 1) hadj hlt
        cases hx'; rw [hpx] at hu_role
        obtain ⟨q, hq_m, _, _⟩ := hchild_of_role (if isTop then 0 else 1) p hpm hu_role
        exact hm (three_le_length_of_mem_type3ChildFaces T par hq_m)
    refine ⟨hcard_bound true, hcard_bound false, fun v₃ v₂ h3 hlt3 h2 hlt2 ↦ ?_⟩
    obtain ⟨x3, rfl, hlv3, hu3⟩ := hfwd_bind 1 h3 hlt3
    obtain ⟨x2, rfl, hlv2, hu2⟩ := hfwd_bind 0 h2 hlt2
    have hp3_m : nodeCompFace T x3 ∈ type3FacesAt T j := by
      have := nodeCompFace_mem_faces T x3; rwa [hlv3] at this
    have hp2_m : nodeCompFace T x2 ∈ type3FacesAt T j := by
      have := nodeCompFace_mem_faces T x2; rwa [hlv2] at this
    obtain ⟨q3, hq3, hp3_eq, hmid3⟩ := hchild_of_role 1 (nodeCompFace T x3) hp3_m hu3
    obtain ⟨q2, hq2, hp2_eq, htop2⟩ := hchild_of_role 0 (nodeCompFace T x2) hp2_m hu2
    rw [stackLayoutOrder_lt_iff]
    refine Or.inr ⟨hlv3.trans hlv2.symm, Or.inl ?_⟩
    have hj3 : stackLevel T (Sum.inr x3) - 1 = (j - 1) + 1 := by omega
    rw [hj3]
    refine ⟨par, q3, par, q2, hpar_m, hq3, hp3_eq, hpar_m, hq2, hp2_eq,
      Or.inr ⟨rfl, hq3, hq2, ?_⟩⟩
    exact (faceDrawing T par _).side_triLt_top hmid3 htop2

/-- **Sector-order top-vs-side separation (`main.tex:580-587`)**:
Around any interior vertex `u ∈ type3Verts (subtreeAt p)`, there exists a constant cyclic shift
`shift : Fin 3` such that in shifted `sectorKeyAtNode u` order on Type-3 child faces incident to
`u`, all `topVertex` (`Q_2`) child faces form a single contiguous linear interval disjoint from all
`midVertex` (`Q_3`, side) child faces. -/
theorem sectorKey_top_side_separation (T : StackTree) (p : FacePos T)
    (u : StackNode (subtreeAt p)) (hu : u ∈ type3Verts (subtreeAt p)) :
    ∃ shift : Fin 3,
      (∀ q : FacePos (subtreeAt p), isTopChildFace T p u q → ¬ isMidChildFace T p u q) ∧
      (∀ q₁ q₂ q₃ : FacePos (subtreeAt p),
        ∀ k₁ k₂ k₃ : Fin 3 × List Bool,
        q₁ ∈ type3ChildFaces (subtreeAt p) →
        q₂ ∈ type3ChildFaces (subtreeAt p) →
        q₃ ∈ type3ChildFaces (subtreeAt p) →
        sectorKeyAtNode u q₁ = some k₁ →
        sectorKeyAtNode u q₂ = some k₂ →
        sectorKeyAtNode u q₃ = some k₃ →
        sectorKeyLt (shiftSector shift k₁) (shiftSector shift k₂) →
        sectorKeyLt (shiftSector shift k₂) (shiftSector shift k₃) →
        isTopChildFace T p u q₁ → isTopChildFace T p u q₃ →
        ¬ isMidChildFace T p u q₂) := by
  obtain ⟨shift, hiso⟩ := sectorKey_order_iso_tripleCycLo T p u hu
  refine ⟨shift, fun q ⟨hq, htop⟩ ⟨_, hmid⟩ ↦ ?_, fun q₁ q₂ q₃ k₁ k₂ k₃ hq₁ hq₂ hq₃
      hk₁ hk₂ hk₃ h12 h23 ⟨_, htop₁⟩ ⟨_, htop₃⟩ ⟨_, hmid₂⟩ ↦ ?_⟩
  · let hm := three_le_length_of_mem_type3ChildFaces T p hq
    have hnd := nodup_type3Verts (subtreeAt p)
    have hget_inj : Function.Injective (type3Verts (subtreeAt p)).get := fun a b hab ↦ by
      have ha := List.Nodup.idxOf_getElem hnd a.val a.isLt
      have hb := List.Nodup.idxOf_getElem hnd b.val b.isLt
      exact Fin.ext (by rw [← ha, ← hb]; simpa using congrArg (type3Verts (subtreeAt p)).idxOf hab)
    have heq : (faceDrawing T p hm).topVertex (innerTriOfChildFace T p q hq) =
        (faceDrawing T p hm).midVertex (innerTriOfChildFace T p q hq) :=
      hget_inj (htop.trans hmid.symm)
    have ⟨_, htm, _⟩ := (faceDrawing T p hm).top_mid_bot_spec (innerTriOfChildFace T p q hq)
    rw [heq] at htm; omega
  · let hm := three_le_length_of_mem_type3ChildFaces T p hq₁
    let L := type3Verts (subtreeAt p)
    let iu : Fin L.length := ⟨L.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩
    have hget_iu : L.get iu = u := by simp [iu]
    have hnd := nodup_type3Verts (subtreeAt p)
    have hget_inj : Function.Injective L.get := fun a b hab ↦ by
      have ha := List.Nodup.idxOf_getElem hnd a.val a.isLt
      have hb := List.Nodup.idxOf_getElem hnd b.val b.isLt
      exact Fin.ext (by rw [← ha, ← hb]; simpa using congrArg L.idxOf hab)
    have hinc : ∀ {q : FacePos (subtreeAt p)} {k : Fin 3 × List Bool},
        sectorKeyAtNode u q = some k →
        memTriple (Sum.inr (liftNodeAt p u)) (faceVerts T (liftPosAt p q)) := by
      intro q k hk
      have hfv : faceVerts T (liftPosAt p q) =
          faceVertsAt (Sum.inr ∘ liftNodeAt p) (faceVerts T p).1 (faceVerts T p).2.1
            (faceVerts T p).2.2 q :=
        faceVertsAt_liftPosAt Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) p q
      rw [hfv]
      have htr_ne : ∀ r : StackVert T, memTriple r (faceVerts T p) →
          ∀ z : StackNode (subtreeAt p), Sum.inr (liftNodeAt p z) ≠ r := by
        suffices h : ∀ {t : StackTree} (emb : StackNode t → StackVert T) (a b c : StackVert T)
            (d : ℕ), vertDepth T a ≤ d → vertDepth T b ≤ d → vertDepth T c ≤ d →
            (∀ z : StackNode t, vertDepth T (emb z) = d + 1 + nodeDepth z) →
            ∀ (rpos : FacePos t) (r : StackVert T), memTriple r (faceVertsAt emb a b c rpos) →
            ∀ z : StackNode (subtreeAt rpos), emb (liftNodeAt rpos z) ≠ r from
          h Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) 0
            (by simp [vertDepth_inl]) (by simp [vertDepth_inl]) (by simp [vertDepth_inl])
            (fun z ↦ by rw [vertDepth_inr]; omega) p
        intro t; induction t with
        | leaf => intro _ _ _ _ _ _ _ _ _ rpos _ _ z; cases rpos; exact nomatch z
        | node s0 s1 s2 ih0 ih1 ih2 =>
          intro emb a b c d ha hb hc hemb rpos r hr z
          have hroot : vertDepth T (emb .root) = d + 1 := by
            simpa [nodeDepth_root] using hemb .root
          cases rpos with
          | here =>
            have hz := hemb z
            rcases hr with rfl | rfl | rfl <;>
              (intro he; change emb z = _ at he; rw [he] at hz; omega)
          | go0 r0 =>
            exact ih0 (emb ∘ .child0) a b (emb .root) (d + 1) (by omega) (by omega) (by omega)
              (fun z' ↦ by
                have h := hemb (StackNode.child0 z'); rw [nodeDepth_child0] at h
                dsimp only [Function.comp_apply]; omega) r0 r hr z
          | go1 r1 =>
            exact ih1 (emb ∘ .child1) b c (emb .root) (d + 1) (by omega) (by omega) (by omega)
              (fun z' ↦ by
                have h := hemb (StackNode.child1 z'); rw [nodeDepth_child1] at h
                dsimp only [Function.comp_apply]; omega) r1 r hr z
          | go2 r2 =>
            exact ih2 (emb ∘ .child2) c a (emb .root) (d + 1) (by omega) (by omega) (by omega)
              (fun z' ↦ by
                have h := hemb (StackNode.child2 z'); rw [nodeDepth_child2] at h
                dsimp only [Function.comp_apply]; omega) r2 r hr z
      have hne_p := faceVerts_pairwise_ne T p
      have htr_ne_u : ∀ z : StackNode (subtreeAt p),
          Sum.inr (liftNodeAt p z) ≠ (faceVerts T p).1 ∧
          Sum.inr (liftNodeAt p z) ≠ (faceVerts T p).2.1 ∧
          Sum.inr (liftNodeAt p z) ≠ (faceVerts T p).2.2 := fun z ↦
        ⟨htr_ne _ (Or.inl rfl) z, htr_ne _ (Or.inr (Or.inl rfl)) z,
          htr_ne _ (Or.inr (Or.inr rfl)) z⟩
      exact (sectorKeyAtNode_isSome_iff_mem (Sum.inr ∘ liftNodeAt p) (faceVerts T p).1
        (faceVerts T p).2.1 (faceVerts T p).2.2
        (Sum.inr_injective.comp (liftNodeAt_injective p))
        hne_p.1 hne_p.2.1 hne_p.2.2 htr_ne_u u q).mp (by simp [hk])
    have hinc₁ := hinc hk₁; have hinc₂ := hinc hk₂; have hinc₃ := hinc hk₃
    have hlo₁ := tripleCycLo_eq_triCyclicKey T p u hu q₁ hq₁ hinc₁
    have hlo₂ := tripleCycLo_eq_triCyclicKey T p u hu q₂ hq₂ hinc₂
    have hlo₃ := tripleCycLo_eq_triCyclicKey T p u hu q₃ hq₃ hinc₃
    dsimp only at hlo₁ hlo₂ hlo₃
    have hk_lt12 : OuterplanarEnvelopeDrawing.triCyclicKey iu (innerTriOfChildFace T p q₁ hq₁) <
        OuterplanarEnvelopeDrawing.triCyclicKey iu (innerTriOfChildFace T p q₂ hq₂) := by
      dsimp only [iu, L]
      rw [← hlo₁, ← hlo₂]
      exact (hiso q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂).mpr h12
    have hk_lt23 : OuterplanarEnvelopeDrawing.triCyclicKey iu (innerTriOfChildFace T p q₂ hq₂) <
        OuterplanarEnvelopeDrawing.triCyclicKey iu (innerTriOfChildFace T p q₃ hq₃) := by
      dsimp only [iu, L]
      rw [← hlo₂, ← hlo₃]
      exact (hiso q₂ hq₂ q₃ hq₃ k₂ k₃ hk₂ hk₃).mpr h23
    have hmem_tri : ∀ (q : FacePos (subtreeAt p)) (hq : q ∈ type3ChildFaces (subtreeAt p)),
        memTriple (Sum.inr (liftNodeAt p u)) (faceVerts T (liftPosAt p q)) →
        let t := innerTriOfChildFace T p q hq
        t.a = iu ∨ t.b = iu ∨ t.c = iu := fun q hq hi ↦ by
      have hiu_get : (type3Verts (subtreeAt p)).get iu = u := hget_iu
      have := (innerTriOfChildFace_mem_iff T p q hq iu).mpr (by rw [hiu_get]; exact hi)
      rcases this with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    obtain ⟨isLow, htop_low, hmid_nlow, hconv⟩ :=
      (faceDrawing T p hm).cyclic_top_side_separation (faceTriPoly T p hm) iu
    have ht1 : (faceDrawing T p hm).topVertex (innerTriOfChildFace T p q₁ hq₁) = iu :=
      hget_inj (htop₁.trans hget_iu.symm)
    have ht3 : (faceDrawing T p hm).topVertex (innerTriOfChildFace T p q₃ hq₃) = iu :=
      hget_inj (htop₃.trans hget_iu.symm)
    have hm2 : (faceDrawing T p hm).midVertex (innerTriOfChildFace T p q₂ hq₂) = iu :=
      hget_inj (hmid₂.trans hget_iu.symm)
    exact hmid_nlow _ hm2 (hconv _ _ _ (hmem_tri q₁ hq₁ hinc₁) (hmem_tri q₂ hq₂ hinc₂)
      (hmem_tri q₃ hq₃ hinc₃) hk_lt12 hk_lt23 (htop_low _ ht1) (htop_low _ ht3))

/-- **Universal obstruction to the literal `N_2`-before-`N_3` clause of `lem:at-most-2`
(`main.tex:390-393`)**: in ANY layout `(π, Q_2)` where `Q_2` is a queue page under `π`, if
`u` precedes `v_2` and `v_3` with `(u, v_2) ∈ Q_2`, and the component `C` of `v_3` (which is
contiguous under `π` by `(T.2)`) contains a vertex `v_3'` whose `Q_2`-neighbor `x` precedes `u`
(`π x < π u`, as forced by `(T.3)` when `u` is the second / `Q_3` boundary vertex of `C`), then
`v_2` CANNOT precede `v_3` (in fact `π v_3 < π v_2` whenever `v_2 ∉ C`). -/
theorem no_N2_before_N3_of_T1_T4 {W : Type*} {Q2 : SimpleGraph W} {π : W → ℕ}
    (hπ : Function.Injective π) (hQ2 : Q2.IsQueuePage π) {C : Set W}
    (hcontig : ∀ a b c : W, a ∈ C → c ∈ C → π a < π b → π b < π c → b ∈ C)
    {x u v₂ v₃ v₃' : W}
    (hxu : π x < π u) (huv₂ : π u < π v₂)
    (hQ2_x : Q2.Adj x v₃') (hQ2_u : Q2.Adj u v₂)
    (hv₃ : v₃ ∈ C) (hv₃' : v₃' ∈ C) (hv₂_not : v₂ ∉ C) :
    π v₃ < π v₂ := by
  by_contra hle
  have h23 : π v₂ < π v₃ := lt_of_le_of_ne (not_lt.mp hle) fun h ↦ hv₂_not (hπ h ▸ hv₃)
  rcases lt_trichotomy (π v₂) (π v₃') with hlt | heq | hgt
  · exact hQ2 hQ2_x hQ2_u hxu huv₂ hlt
  · exact hv₂_not (hπ heq ▸ hv₃')
  · exact hv₂_not (hcontig v₃' v₂ v₃ hv₃' hv₃ hgt h23)

/-- Concrete `13`-vertex maximal planar 3-tree (`3` level-`0` outer vertices, `6` level-`1`
vertices forming a central triangle with three ear triangles, and `4` level-`2` vertices stacked
one in each level-`1` Type-3 face) witnessing that `N_3(u)` and `N_2(u)` are simultaneously
nonempty for a level-`1` vertex `u` under `stackLayoutOrder` / `stackQueuePages` and satisfy
`π v_3 < π v_2`, refuting the literal `N_2`-before-`N_3` clause in `main.tex:390-393`. -/
@[expose] def counterexampleStackTree : StackTree :=
  let pt : StackTree := .node .leaf .leaf .leaf
  let t_c : StackTree := .node .leaf pt .leaf
  let t_d : StackTree := .node .leaf .leaf pt
  let t_e : StackTree := .node .leaf pt .leaf
  let t_b : StackTree := .node t_d t_e pt
  let t0 : StackTree := .node .leaf t_c t_b
  .node t0 .leaf .leaf

/-- **Concrete `13`-vertex witness refuting the literal `N_2`-before-`N_3` order in
`lem:at-most-2` (`main.tex:390-393`)**: in `counterexampleStackTree`, the refined `5`-queue layout
`(stackLayoutOrder, stackQueuePages)` satisfies all invariants `(T.1)`–`(T.4)`, yet there exist a
level-`1` vertex `u`, a vertex `v_3 ∈ N_3(u)`, and a vertex `v_2 ∈ N_2(u)` with
`stackLayoutOrder counterexampleStackTree v_3 < stackLayoutOrder counterexampleStackTree v_2`. -/
theorem counterexample_lemma_at_most_two_literal_order :
    ∃ (u v₃ v₂ : StackVert counterexampleStackTree),
      stackLevel counterexampleStackTree u = 1 ∧
      (stackQueuePages counterexampleStackTree 3).Adj u v₃ ∧
      stackLayoutOrder counterexampleStackTree u < stackLayoutOrder counterexampleStackTree v₃ ∧
      (stackQueuePages counterexampleStackTree 2).Adj u v₂ ∧
      stackLayoutOrder counterexampleStackTree u < stackLayoutOrder counterexampleStackTree v₂ ∧
      stackLayoutOrder counterexampleStackTree v₃ <
        stackLayoutOrder counterexampleStackTree v₂ := by
  let T := counterexampleStackTree
  let q0 : FacePos T := .go0 (.go2 (.go2 .here))
  let q1 : FacePos T := .go0 (.go2 (.go0 (.go2 .here)))
  let q2 : FacePos T := .go0 (.go2 (.go1 (.go1 .here)))
  let q3 : FacePos T := .go0 (.go1 (.go1 .here))
  have hq0 : q0 ∈ type3ChildFaces T := List.Mem.tail _ (List.Mem.head _)
  have hq1 : q1 ∈ type3ChildFaces T := List.Mem.head _
  have hq2 : q2 ∈ type3ChildFaces T := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hq3 : q3 ∈ type3ChildFaces T :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  let hm := three_le_length_of_mem_type3ChildFaces T .here hq0
  let D := faceDrawing T .here hm
  let t0 := innerTriOfChildFace T .here q0 hq0
  let t1 := innerTriOfChildFace T .here q1 hq1
  let t2 := innerTriOfChildFace T .here q2 hq2
  let t3 := innerTriOfChildFace T .here q3 hq3
  -- The three vertices of `q0` are `r = .root`, `a = .child0 .root`, `b = .child0 (.child2 .root)`.
  let vr : StackNode T := .root
  let va : StackNode T := .child0 .root
  let vb : StackNode T := .child0 (.child2 .root)
  let L := type3Verts (subtreeAt (FacePos.here : FacePos T))
  let ir : Fin L.length := ⟨0, (by decide : 0 < 6)⟩
  let ia : Fin L.length := ⟨4, (by decide : 4 < 6)⟩
  let ib : Fin L.length := ⟨2, (by decide : 2 < 6)⟩
  have hget_ir : L.get ir = vr := rfl
  have hget_ia : L.get ia = va := rfl
  have hget_ib : L.get ib = vb := rfl
  -- Membership of `ir, ia, ib` in `t0, t1, t2, t3`.
  have hmem_t : ∀ (q : FacePos T) (hq : q ∈ type3ChildFaces T) (i : Fin L.length),
      memTriple (Sum.inr (L.get i)) (faceVerts T q) →
      i ∈ ({(innerTriOfChildFace T .here q hq).a,
            (innerTriOfChildFace T .here q hq).b,
            (innerTriOfChildFace T .here q hq).c} : Set (Fin L.length)) := by
    intro q hq i hi
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (innerTriOfChildFace_mem_iff T .here q hq i).mpr hi
  have h0r : ir ∈ ({t0.a, t0.b, t0.c} : Set _) := hmem_t q0 hq0 ir (Or.inr (Or.inl rfl))
  have h0a : ia ∈ ({t0.a, t0.b, t0.c} : Set _) := hmem_t q0 hq0 ia (Or.inl rfl)
  have h0b : ib ∈ ({t0.a, t0.b, t0.c} : Set _) := hmem_t q0 hq0 ib (Or.inr (Or.inr rfl))
  have h1r : ir ∈ ({t1.a, t1.b, t1.c} : Set _) := hmem_t q1 hq1 ir (Or.inr (Or.inl rfl))
  have h1b : ib ∈ ({t1.a, t1.b, t1.c} : Set _) := hmem_t q1 hq1 ib (Or.inl rfl)
  have h2a : ia ∈ ({t2.a, t2.b, t2.c} : Set _) := hmem_t q2 hq2 ia (Or.inl rfl)
  have h2b : ib ∈ ({t2.a, t2.b, t2.c} : Set _) := hmem_t q2 hq2 ib (Or.inr (Or.inl rfl))
  have h3r : ir ∈ ({t3.a, t3.b, t3.c} : Set _) := hmem_t q3 hq3 ir (Or.inl rfl)
  have h3a : ia ∈ ({t3.a, t3.b, t3.c} : Set _) := hmem_t q3 hq3 ia (Or.inr (Or.inl rfl))
  -- Helper: from a child face `q ∈ {q0, q1, q2, q3}` with `subtreeAt q = .node .leaf .leaf .leaf`,
  -- its stacked vertex `v := Sum.inr (liftNodeAt q .root)` is in `Q_2` (resp. `Q_3`) of `topVertex`
  -- (resp. `midVertex`)!
  have hmk_edge : ∀ (q : FacePos T) (hq : q ∈ type3ChildFaces T)
      (hpt : subtreeAt q = .node .leaf .leaf .leaf) (s : Fin 3),
      let tri := innerTriOfChildFace T .here q hq
      let i_u : Fin L.length := match s with
        | 0 => D.topVertex tri
        | 1 => D.midVertex tri
        | 2 => D.botVertex tri
      let u : StackVert T := Sum.inr (L.get i_u)
      let x : StackNode T := liftNodeAt q (hpt ▸ StackNode.root)
      stackLevel T u = 1 ∧
      isBindingQueue T s u (Sum.inr x) ∧
      stackLayoutOrder T u < stackLayoutOrder T (Sum.inr x) := by
    intro q hq hpt s tri i_u u x
    have hq_lv1 : q ∈ type3FacesAt T 1 := by
      simp only [type3FacesAt_succ, type3FacesAt_zero, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_map]
      exact ⟨q, hq, rfl⟩
    have hroot_mem : ∀ (t' : StackTree) (h : t' = .node .leaf .leaf .leaf),
        (h ▸ StackNode.root : StackNode t') ∈ type3Verts t' := fun _ h ↦ by
      subst h; simp [type3Verts_node]
    have hroot_pos : ∀ (t' : StackTree) (h : t' = .node .leaf .leaf .leaf),
        nodePos (h ▸ StackNode.root : StackNode t') = .here := fun _ h ↦ by
      subst h; rfl
    have hx_sub_mem : (hpt ▸ StackNode.root : StackNode (subtreeAt q)) ∈
        type3Verts (subtreeAt q) := hroot_mem (subtreeAt q) hpt
    have hcomp_x : nodeCompFace T x = q := nodeCompFace_eq_of_mem T hq_lv1 hx_sub_mem
    have hlv_u : stackLevel T u = 1 := by
      have hspec :=
        (type3FacesAt_level_spec T 0 .here (by simp [type3FacesAt_zero])).2 (L.get i_u) trivial
      exact hspec.1.mpr (List.get_mem L i_u)
    have hlv_x : stackLevel T (Sum.inr x) = 2 := by
      have hin := inSubFace_liftNodeAt q (hpt ▸ StackNode.root)
      have hsub : subNodeOfIn q x hin = (hpt ▸ StackNode.root) :=
        liftNodeAt_injective q (liftNodeAt_subNodeOfIn q x hin)
      exact ((type3FacesAt_level_spec T 1 q hq_lv1).2 x hin).1.mpr (hsub ▸ hx_sub_mem)
    have hrole : u = faceRoleVert T 1 q s := by
      have h :=
        faceRoleVert_liftPosAt T (j := 0) (par := .here) (by simp [type3FacesAt_zero]) hq s
      exact h.symm
    have hmem_u : memTriple u (parentTri T x) := by
      have hnp : nodePos x = q := by
        have h1 : nodePos (hpt ▸ StackNode.root : StackNode (subtreeAt q)) = .here :=
          hroot_pos (subtreeAt q) hpt
        have h2 := liftPosAt_nodePos q (hpt ▸ StackNode.root)
        rw [h1, liftPosAt_here] at h2; exact h2.symm
      change memTriple u (faceVerts T (nodePos x))
      rw [hnp]
      exact (memTriple_faceVerts_iff_faceRoleVert T hq_lv1 u).mpr ⟨s, hrole⟩
    have hadj : (stackGraph T).Adj u (Sum.inr x) :=
      (stackGraph_adj_of_mem_parentTri T x hmem_u).symm
    refine ⟨hlv_u, ⟨hadj, Or.inl ⟨by omega, x, rfl, by simpa [hlv_x, hcomp_x] using hrole⟩⟩,
      stackLayoutOrder_mono_level T (by omega)⟩
  -- Every pair of distinct vertices in `{ir, ia, ib}` belongs to an ear triangle `q1, q2, q3`.
  have hir_ia : ir ≠ ia := by decide
  have hia_ib : ia ≠ ib := by decide
  have hib_ir : ib ≠ ir := by decide
  have ht0_set : ({t0.a, t0.b, t0.c} : Set (Fin L.length)) = {ir, ia, ib} := by
    have hsub : ({ir, ia, ib} : Finset (Fin L.length)) ⊆ {t0.a, t0.b, t0.c} := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · simpa using h0r
      · simpa using h0a
      · simpa using h0b
    have hc1 : ({ir, ia, ib} : Finset (Fin L.length)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hir_ia, hib_ir.symm]),
        Finset.card_insert_of_notMem (by simp [hia_ib]), Finset.card_singleton]
    have hc2 : ({t0.a, t0.b, t0.c} : Finset (Fin L.length)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le t0.b {t0.c}; simp at this; omega)
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    ext z; have := Finset.ext_iff.mp heq z; simpa using this.symm
  -- Find an ear `qA` containing `{top0, mid0}` and `qB` containing `{mid0, bot0}`.
  have hear : ∀ x y : Fin L.length,
      x ∈ ({ir, ia, ib} : Set _) → y ∈ ({ir, ia, ib} : Set _) → x ≠ y →
      ∃ (q : FacePos T) (hq : q ∈ type3ChildFaces T),
        q ≠ q0 ∧ subtreeAt q = .node .leaf .leaf .leaf ∧
        x ∈ ({(innerTriOfChildFace T .here q hq).a, (innerTriOfChildFace T .here q hq).b,
              (innerTriOfChildFace T .here q hq).c} : Set _) ∧
        y ∈ ({(innerTriOfChildFace T .here q hq).a, (innerTriOfChildFace T .here q hq).b,
              (innerTriOfChildFace T .here q hq).c} : Set _) := by
    intro x y hx hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact ⟨q3, hq3, (fun h ↦ by dsimp [q0, q3] at h; cases h), rfl, h3r, h3a⟩
    · exact ⟨q1, hq1, (fun h ↦ by dsimp [q0, q1] at h; cases h), rfl, h1r, h1b⟩
    · exact ⟨q3, hq3, (fun h ↦ by dsimp [q0, q3] at h; cases h), rfl, h3a, h3r⟩
    · exact (hxy rfl).elim
    · exact ⟨q2, hq2, (fun h ↦ by dsimp [q0, q2] at h; cases h), rfl, h2a, h2b⟩
    · exact ⟨q1, hq1, (fun h ↦ by dsimp [q0, q1] at h; cases h), rfl, h1b, h1r⟩
    · exact ⟨q2, hq2, (fun h ↦ by dsimp [q0, q2] at h; cases h), rfl, h2b, h2a⟩
    · exact (hxy rfl).elim
  classical
  have ⟨hs0, htm0, hmb0⟩ := D.top_mid_bot_spec t0
  have htop0_mem : D.topVertex t0 ∈ ({ir, ia, ib} : Set _) := by rw [← ht0_set, ← hs0]; simp
  have hmid0_mem : D.midVertex t0 ∈ ({ir, ia, ib} : Set _) := by rw [← ht0_set, ← hs0]; simp
  have hbot0_mem : D.botVertex t0 ∈ ({ir, ia, ib} : Set _) := by rw [← ht0_set, ← hs0]; simp
  have hne_tm : D.topVertex t0 ≠ D.midVertex t0 := fun h ↦ by rw [h] at htm0; omega
  have hne_mb : D.midVertex t0 ≠ D.botVertex t0 := fun h ↦ by rw [h] at hmb0; omega
  have hne_tb : D.topVertex t0 ≠ D.botVertex t0 := fun h ↦ by rw [h] at htm0; omega
  obtain ⟨qA, hqA, hqA_ne, hptA, hA_top, hA_mid⟩ := hear _ _ htop0_mem hmid0_mem hne_tm
  obtain ⟨qB, hqB, hqB_ne, hptB, hB_mid, hB_bot⟩ := hear _ _ hmid0_mem hbot0_mem hne_mb
  set tA := innerTriOfChildFace T .here qA hqA
  set tB := innerTriOfChildFace T .here qB hqB
  have ⟨hsA, htmA, hmbA⟩ := D.top_mid_bot_spec tA
  have ⟨hsB, htmB, hmbB⟩ := D.top_mid_bot_spec tB
  -- Identify roles of `top0, mid0` in `tA`: either `top0 = midVertex tA` or `mid0 = midVertex tA`!
  have hA_roles : D.midVertex tA = D.topVertex t0 ∨ D.midVertex tA = D.midVertex t0 := by
    by_contra h
    push Not at h
    rw [← hsA] at hA_top hA_mid
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA_top hA_mid
    rcases hA_top with h1 | h1 | h1
    · rcases hA_mid with h2 | h2 | h2
      · rw [h1, h2] at htm0; omega
      · exact h.2 h2.symm
      · rw [h1, h2] at htm0; omega
    · exact h.1 h1.symm
    · rcases hA_mid with h2 | h2 | h2
      · rw [h1, h2] at htm0; omega
      · exact h.2 h2.symm
      · rw [h1, h2] at htm0; omega
  -- Identify roles of `mid0, bot0` in `tB`: either `mid0 = topVertex tB` or `mid0 = midVertex tB`!
  have hB_roles : D.topVertex tB = D.midVertex t0 ∨ D.midVertex tB = D.midVertex t0 := by
    by_contra h
    push Not at h
    rw [← hsB] at hB_mid hB_bot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB_mid hB_bot
    rcases hB_mid with h1 | h1 | h1
    · exact h.1 h1.symm
    · exact h.2 h1.symm
    · rcases hB_bot with h2 | h2 | h2 <;> (rw [h1, h2] at hmb0; omega)
  -- Helper finishing the proof once `midVertex q_side = topVertex q_top`.
  have hfinish : ∀ (qS qT : FacePos T) (hqS : qS ∈ type3ChildFaces T)
      (hqT : qT ∈ type3ChildFaces T)
      (hptS : subtreeAt qS = .node .leaf .leaf .leaf)
      (hptT : subtreeAt qT = .node .leaf .leaf .leaf),
      D.midVertex (innerTriOfChildFace T .here qS hqS) =
        D.topVertex (innerTriOfChildFace T .here qT hqT) →
      ∃ (u v₃ v₂ : StackVert T),
        stackLevel T u = 1 ∧
        (stackQueuePages T 3).Adj u v₃ ∧
        stackLayoutOrder T u < stackLayoutOrder T v₃ ∧
        (stackQueuePages T 2).Adj u v₂ ∧
        stackLayoutOrder T u < stackLayoutOrder T v₂ ∧
        stackLayoutOrder T v₃ < stackLayoutOrder T v₂ := by
    intro qS qT hqS hqT hptS hptT heq
    have hS := hmk_edge qS hqS hptS 1
    have hT := hmk_edge qT hqT hptT 0
    simp only at hS hT
    rw [heq] at hS
    refine ⟨_, _, _, hS.1, hS.2.1, hS.2.2, hT.2.1, hT.2.2, ?_⟩
    exact (lemma_at_most_two T _).2.2 _ _ hS.2.1 hS.2.2 hT.2.1 hT.2.2
  rcases hA_roles with hA_eq | hA_mid_eq
  · exact hfinish qA q0 hqA hq0 hptA rfl hA_eq
  · rcases hB_roles with hB_eq | hB_mid_eq
    · exact hfinish q0 qB hq0 hqB rfl hptB hB_eq.symm
    · -- Contradiction: `t0, tA, tB` are 3 distinct triangles with `midVertex = mid0`!
      exfalso
      have hne_0A : t0 ≠ tA := fun h ↦ hqA_ne (innerTriOfChildFace_injective T .here hq0 hqA h).symm
      have hne_0B : t0 ≠ tB := fun h ↦ hqB_ne (innerTriOfChildFace_injective T .here hq0 hqB h).symm
      have hne_AB : tA ≠ tB := by
        intro heq
        -- If `tA = tB`, then `tA` contains `top0, mid0, bot0`, so `tA = t0`.
        have htop_B : D.topVertex t0 ∈ ({tB.a, tB.b, tB.c} : Set _) := heq ▸ hA_top
        have hsetB : ({tB.a, tB.b, tB.c} : Set _) = {t0.a, t0.b, t0.c} := by
          have hsub : ({D.topVertex t0, D.midVertex t0, D.botVertex t0} : Finset _) ⊆
              {tB.a, tB.b, tB.c} := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl
            · simpa using htop_B
            · simpa using hB_mid
            · simpa using hB_bot
          have hc1 : ({D.topVertex t0, D.midVertex t0, D.botVertex t0} : Finset _).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne_tm, hne_tb]),
              Finset.card_insert_of_notMem (by simp [hne_mb]), Finset.card_singleton]
          have hc2 : ({tB.a, tB.b, tB.c} : Finset _).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (by
              have := Finset.card_insert_le tB.b {tB.c}; simp at this; omega)
          have hfeq := Finset.eq_of_subset_of_card_le hsub (by omega)
          rw [← hs0]; ext z; have := Finset.ext_iff.mp hfeq z; simpa using this.symm
        -- Two `InnerTriangle`s with the same 3-element vertex set are equal (`a < b < c`).
        have ht0B : t0 = tB := by
          have hfa : tB.a ∈ ({t0.a, t0.b, t0.c} : Set _) := hsetB ▸ by simp
          have hfb : tB.b ∈ ({t0.a, t0.b, t0.c} : Set _) := hsetB ▸ by simp
          have hfc : tB.c ∈ ({t0.a, t0.b, t0.c} : Set _) := hsetB ▸ by simp
          have h1 := t0.hab; have h2 := t0.hbc; have h3 := tB.hab; have h4 := tB.hbc
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfa hfb hfc
          rcases hfa with ha | ha | ha <;> rcases hfb with hb | hb | hb <;>
            rcases hfc with hc | hc | hc
          all_goals try (rw [ha] at h3; rw [hb] at h3 h4; rw [hc] at h4; omega)
          exact InnerTriangle.ext ha.symm hb.symm hc.symm
        exact hne_0B ht0B
      let _ : Fintype (InnerTriangle (faceSupGraph T .here hm)) := Fintype.ofFinite _
      have hsub : ({t0, tA, tB} : Finset _) ⊆
          Finset.univ.filter (fun t ↦ D.midVertex t = D.midVertex t0) := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases ht with rfl | rfl | rfl
        · rfl
        · exact hA_mid_eq
        · exact hB_mid_eq
      have hc3 : ({t0, tA, tB} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_0A, hne_0B]),
          Finset.card_insert_of_notMem (by simp [hne_AB]), Finset.card_singleton]
      have hle2 := (lemma_side_top (faceTriPoly T .here hm) D (D.midVertex t0)).2
      have := (Finset.card_le_card hsub).trans hle2
      omega

end LemmaAtMostTwo

end Papers.arxiv_2106_08003
