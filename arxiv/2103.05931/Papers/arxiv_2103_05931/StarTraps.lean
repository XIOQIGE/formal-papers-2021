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

public import Papers.arxiv_2103_05931.TrapGraph

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Local Boundary Geometry and Adjacent-Slab Star Adjacency

This module proves the foundational local boundary geometry of the vertical trapezoidal
decomposition of a generic polygonal domain `(P, hgen)`:

1. `PolygonalDomain.at_most_two_edges_through_point`: at most two boundary edges meet at any point.
2. `PolygonalDomain.not_active_succ_same_slab`: no two vertically consecutive slots in a slab can
   both be active.
3. `PolygonalDomain.starTraps_diff_slab_adj`: any two active trapezoids in consecutive slabs whose
   closures intersect must share a nondegenerate vertical portal (`P.trapRightAdj hgen τ₁ τ₂`).
-/

public section

namespace Papers.arxiv_2103_05931

/-! ### 1. Boundary & Connectedness Utilities -/

section BoundaryHelpers

/-- No open set containing a boundary point of `P` can be contained in `P.freeSpace`. -/
private lemma not_subset_freeSpace_of_open_mem_boundary (P : PolygonalDomain)
    {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hzU : z ∈ U) (hzbd : z ∈ P.boundary) :
    ¬ (U ⊆ P.freeSpace) := by
  intro hsub
  rw [PolygonalDomain.boundary_eq_union] at hzbd
  rcases hzbd with hout | hhole
  · have hz_cl : z ∈ closure (TauCeti.jordanOutside P.outer.boundary) := by
      rw [P.outer.isJordanCurve_boundary.closure_jordanOutside_eq_union]
      exact Or.inl hout
    obtain ⟨w, hwU, hw_out⟩ := mem_closure_iff.mp hz_cl U hU hzU
    have hw_free : w ∈ P.freeSpace := hsub hwU
    rw [PolygonalDomain.freeSpace_eq_sdiff] at hw_free
    exact TauCeti.mem_jordanOutside_iff.mp hw_out
      (SimplePolygonDomain.region_eq_filledHull _ ▸ hw_free.1)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hhole
    have hz_cl : z ∈ closure (P.holes i).interior := by
      rw [SimplePolygonDomain.interior_eq_jordanInside,
        (P.holes i).isJordanCurve_boundary.closure_jordanInside]
      exact TauCeti.subset_filledHull hi
    obtain ⟨w, hwU, hw_int⟩ := mem_closure_iff.mp hz_cl U hU hzU
    have hw_free : w ∈ P.freeSpace := hsub hwU
    rw [PolygonalDomain.freeSpace_eq_sdiff] at hw_free
    exact hw_free.2 (Set.mem_iUnion.mpr ⟨i, hw_int⟩)

/-- Any preconnected set disjoint from `P.boundary` that intersects `P.interiorFreeSpace` is
entirely contained in `P.interiorFreeSpace`. -/
theorem PolygonalDomain.subset_interiorFreeSpace_of_preconnected_disjoint (P : PolygonalDomain)
    {S : Set ℂ} (hS : IsPreconnected S) (hdisj : Disjoint S P.boundary)
    {w₀ : ℂ} (hw₀S : w₀ ∈ S) (hw₀I : w₀ ∈ P.interiorFreeSpace) :
    S ⊆ P.interiorFreeSpace := by
  let V : Set ℂ := (P.outer.region)ᶜ ∪ ⋃ i : Fin P.numHoles, (P.holes i).interior
  have hV_open : IsOpen V :=
    P.outer.isCompact_region.isClosed.isOpen_compl.union
      (isOpen_iUnion fun i ↦ by
        rw [SimplePolygonDomain.interior_eq_jordanInside]
        exact (P.holes i).isJordanCurve_boundary.isOpen_jordanInside)
  have hdisj_UV : Disjoint P.interiorFreeSpace V := by
    rw [Set.disjoint_left]
    intro z hz hV
    rw [P.mem_interiorFreeSpace_iff] at hz
    rcases hV with hout | hhole
    · exact hout (SimplePolygonDomain.region_eq_filledHull _ ▸
        TauCeti.jordanInside_subset_filledHull _
          (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hz.1))
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hhole
      exact hz.2 i (SimplePolygonDomain.region_eq_filledHull _ ▸
        TauCeti.jordanInside_subset_filledHull _
          (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hi))
  have hcover : S ⊆ P.interiorFreeSpace ∪ V := by
    intro z hz
    have hnbd : z ∉ P.boundary := Set.disjoint_left.mp hdisj hz
    rw [PolygonalDomain.boundary_eq_union, Set.mem_union, not_or] at hnbd
    by_cases hreg : z ∈ P.outer.region
    · have hz_out_int : z ∈ P.outer.interior := by
        rw [SimplePolygonDomain.interior_eq_jordanInside, TauCeti.mem_jordanInside_iff]
        exact ⟨SimplePolygonDomain.region_eq_filledHull _ ▸ hreg, hnbd.1⟩
      by_cases hhole : ∃ i : Fin P.numHoles, z ∈ (P.holes i).region
      · obtain ⟨i, hi⟩ := hhole
        right; right
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [SimplePolygonDomain.interior_eq_jordanInside, TauCeti.mem_jordanInside_iff]
        exact ⟨SimplePolygonDomain.region_eq_filledHull _ ▸ hi,
          fun h ↦ hnbd.2 (Set.mem_iUnion.mpr ⟨i, h⟩)⟩
      · push Not at hhole
        left
        exact (P.mem_interiorFreeSpace_iff).mpr ⟨hz_out_int, hhole⟩
    · right; left; exact hreg
  intro z hz
  by_contra hnot
  have hzV : z ∈ V := (hcover hz).resolve_left hnot
  obtain ⟨w, -, hw1, hw2⟩ := hS P.interiorFreeSpace V P.isOpen_interiorFreeSpace hV_open
    hcover ⟨w₀, hw₀S, hw₀I⟩ ⟨z, hz, hzV⟩
  exact Set.disjoint_left.mp hdisj_UV hw1 hw2

/-- Every point `z ∈ P.edgeSet e` with `e ∈ P.slabEdges s` and `z.re = x` has `z.im = edgeY e x`. -/
theorem PolygonalDomain.mem_edgeSet_of_slabEdge (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {s : Fin P.numSlabs} {e : P.VertIdx} (he : e ∈ P.slabEdges s) {z : ℂ}
    (hL : P.slabLeft s ≤ z.re) (hR : z.re ≤ P.slabRight s) (him : z.im = P.edgeY e z.re) :
    z ∈ P.edgeSet e := by
  have hcross := (P.edgeCrossesSlab_iff s e).mp ((P.mem_slabEdges_iff s e).mp he)
  exact (P.mem_edgeSet_iff_eq_edgeY hgen e z).mpr ⟨⟨hcross.1.trans hL, hR.trans hcross.2⟩, him⟩

theorem convex_halfSpace_re_lt (c : ℝ) : Convex ℝ {w : ℂ | w.re < c} := by
  intro a ha b hb s₁ s₂ hs₁ hs₂ hs12
  change (s₁ • a + s₂ • b).re < c
  have hre : (s₁ • a + s₂ • b).re = s₁ * a.re + s₂ * b.re := by simp [Complex.real_smul]
  rw [hre]
  have hc : s₁ * c + s₂ * c = c := by rw [← add_mul, hs12, one_mul]
  rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
  · have : s₂ = 1 := by linarith
    subst this; simpa using hb
  · nlinarith [show a.re < c from ha, show b.re < c from hb]

theorem convex_halfSpace_re_gt (c : ℝ) : Convex ℝ {w : ℂ | c < w.re} := by
  intro a ha b hb s₁ s₂ hs₁ hs₂ hs12
  change c < (s₁ • a + s₂ • b).re
  have hre : (s₁ • a + s₂ • b).re = s₁ * a.re + s₂ * b.re := by simp [Complex.real_smul]
  rw [hre]
  have hc : s₁ * c + s₂ * c = c := by rw [← add_mul, hs12, one_mul]
  rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
  · have : s₂ = 1 := by linarith
    subst this; simpa using hb
  · nlinarith [show c < a.re from ha, show c < b.re from hb]

/-- If `z = P.vert v` lies on edge `e`, then `v` is one of the two endpoints `e` or
`P.nextVertIdx e`, so `z.re` is `P.edgeXMin e` or `P.edgeXMax e`. -/
theorem PolygonalDomain.vert_eq_endpoints_of_mem_edgeSet (P : PolygonalDomain) {v e : P.VertIdx}
    (hz : P.vert v ∈ P.edgeSet e) :
    v = e ∨ v = P.nextVertIdx e := by
  have hc : v.1 = e.1 := by
    by_contra hne
    exact Set.disjoint_left.mp (P.disjoint_comp_boundary hne)
      (P.edgeSet_subset_comp_boundary v (P.vert_mem_edgeSet v))
      (P.edgeSet_subset_comp_boundary e hz)
  rcases v with ⟨cv, kv⟩
  rcases e with ⟨ce, ke⟩
  dsimp only at hc; subst hc
  by_cases h1 : kv = ke
  · left; subst h1; rfl
  · by_cases h2 : kv = finRotate (P.compPoly cv).poly.numVertices ke
    · right; rw [P.nextVertIdx_eq]; subst h2; rfl
    · exfalso
      rw [P.vert_eq, P.edgeSet_eq] at hz
      exact (P.compPoly cv).poly.isSimple.apply_notMem_edgeSet h1 h2 hz

/-- At most two boundary edges of `P` can pass through any point `z : ℂ`. -/
theorem PolygonalDomain.at_most_two_edges_through_point (P : PolygonalDomain) {z : ℂ}
    {e₁ e₂ e₃ : P.VertIdx}
    (h1 : z ∈ P.edgeSet e₁) (h2 : z ∈ P.edgeSet e₂) (h3 : z ∈ P.edgeSet e₃) :
    e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃ := by
  by_contra h
  push Not at h
  obtain ⟨h12, h13, h23⟩ := h
  obtain ⟨v, rfl⟩ := P.exists_vert_of_mem_edgeSet_inter h12 h1 h2
  have hv_mem : ∀ {e : P.VertIdx}, P.vert v ∈ P.edgeSet e →
      e = v ∨ P.nextVertIdx e = v := fun he ↦
    (P.vert_eq_endpoints_of_mem_edgeSet he).imp Eq.symm Eq.symm
  have hnext_inj : Function.Injective P.nextVertIdx := by
    rintro ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ heq
    rw [P.nextVertIdx_eq, P.nextVertIdx_eq] at heq
    have hc : c₁ = c₂ := congrArg Sigma.fst heq
    subst hc
    have hk : finRotate (P.compPoly c₁).poly.numVertices k₁ =
        finRotate (P.compPoly c₁).poly.numVertices k₂ := eq_of_heq (Sigma.mk.inj heq).2
    exact congrArg (Sigma.mk c₁) ((finRotate _).injective hk)
  rcases hv_mem h1 with rfl | h1' <;>
  rcases hv_mem h2 with rfl | h2' <;>
  rcases hv_mem h3 with rfl | h3'
  · exact h12 rfl
  · exact h12 rfl
  · exact h13 rfl
  · exact h23 (hnext_inj (h2'.trans h3'.symm))
  · exact h23 rfl
  · exact h13 (hnext_inj (h1'.trans h3'.symm))
  · exact h12 (hnext_inj (h1'.trans h2'.symm))
  · exact h12 (hnext_inj (h1'.trans h2'.symm))

/-- A small ball around `z` avoids every boundary edge not in `{e₁, e₂}` when no other edge
contains `z`. -/
theorem PolygonalDomain.exists_ball_avoid_other_edges (P : PolygonalDomain) {z : ℂ}
    (e₁ e₂ : P.VertIdx) (honly : ∀ e : P.VertIdx, z ∈ P.edgeSet e → e = e₁ ∨ e = e₂) :
    ∃ r > 0, ∀ e : P.VertIdx, e ≠ e₁ → e ≠ e₂ → Disjoint (Metric.ball z r) (P.edgeSet e) := by
  let S : Set ℂ := ⋃ (e : P.VertIdx) (_ : e ≠ e₁ ∧ e ≠ e₂), P.edgeSet e
  have hS_closed : IsClosed S :=
    isClosed_iUnion_of_finite fun e ↦ isClosed_iUnion_of_finite fun _ ↦ P.isClosed_edgeSet e
  have hz_not : z ∉ S := by
    intro hz
    simp only [S, Set.mem_iUnion] at hz
    obtain ⟨e, ⟨h1, h2⟩, hze⟩ := hz
    rcases honly e hze with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl z hz_not
  refine ⟨r, hr_pos, fun e h1 h2 ↦ Set.disjoint_left.mpr fun w hw hwe ↦ ?_⟩
  exact hr_sub hw (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨⟨h1, h2⟩, hwe⟩⟩)

/-- Every boundary point of `P` belongs to `P.freeSpace`. -/
private lemma boundary_subset_freeSpace (P : PolygonalDomain) : P.boundary ⊆ P.freeSpace := by
  intro x hx
  rw [PolygonalDomain.freeSpace_eq_sdiff]
  rw [PolygonalDomain.boundary_eq_union] at hx
  rcases hx with ho | hh
  · refine ⟨SimplePolygonDomain.region_eq_filledHull _ ▸ TauCeti.subset_filledHull ho, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro i hi
    have hsub : (P.holes i).interior ⊆ P.outer.interior := by
      rw [SimplePolygonDomain.interior_eq_jordanInside,
        SimplePolygonDomain.interior_eq_jordanInside]
      exact (TauCeti.jordanInside_subset_filledHull _).trans
        ((P.holes_strictlyEnclosed i).filledHull_subset_jordanInside
          (P.holes i).isJordanCurve_boundary P.outer.isJordanCurve_boundary)
    exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _)
      (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hsub hi) ho
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hh
    refine ⟨?_, ?_⟩
    · rw [SimplePolygonDomain.region_eq_filledHull]
      exact TauCeti.jordanInside_subset_filledHull _
        ((P.holes_strictlyEnclosed i).filledHull_subset_jordanInside
          (P.holes i).isJordanCurve_boundary P.outer.isJordanCurve_boundary
          (TauCeti.subset_filledHull hi))
    · simp only [Set.mem_iUnion, not_exists]
      intro j hj
      by_cases hji : j = i
      · subst hji
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _)
          (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hj) hi
      · exact Set.disjoint_left.mp (P.holes_disjoint j i hji)
          (SimplePolygonDomain.region_eq_filledHull _ ▸
            TauCeti.jordanInside_subset_filledHull _
              (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hj))
          (SimplePolygonDomain.region_eq_filledHull _ ▸ TauCeti.subset_filledHull hi)

/-- No two vertically consecutive slots `j` and `j + 1` in the same slab can both be active. -/
theorem PolygonalDomain.not_active_succ_same_slab (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {τ₁ τ₂ : P.ActiveTrap hgen}
    (hs : τ₁.1.1 = τ₂.1.1) (hj : τ₁.1.2.1 + 1 = τ₂.1.2.1) : False := by
  rcases τ₁ with ⟨⟨s, j₁⟩, h₁⟩
  rcases τ₂ with ⟨⟨s₂, j₂⟩, h₂⟩
  dsimp only at hs hj; subst hs
  have hj1_lt : j₁.1 < (P.slabEdges s).card - 1 := j₁.2
  have hj2_lt : j₂.1 < (P.slabEdges s).card - 1 := j₂.2
  set eB := P.slabEdge hgen s ⟨j₁.1, by omega⟩
  set eM := P.slabEdge hgen s ⟨j₁.1 + 1, by omega⟩
  set eT := P.slabEdge hgen s ⟨j₂.1 + 1, by omega⟩
  let m : ℂ := ⟨P.slabMid s, P.edgeY eM (P.slabMid s)⟩
  let U : Set ℂ :=
    {w : ℂ | P.slabLeft s < w.re ∧ w.re < P.slabRight s ∧
      P.edgeY eB w.re < w.im ∧ w.im < P.edgeY eT w.re}
  have hU_open : IsOpen U := by
    have o1 : IsOpen {w : ℂ | P.slabLeft s < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have o2 : IsOpen {w : ℂ | w.re < P.slabRight s} :=
      isOpen_lt Complex.continuous_re continuous_const
    have o3 : IsOpen {w : ℂ | P.edgeY eB w.re < w.im} :=
      isOpen_lt ((P.continuous_edgeY eB).comp Complex.continuous_re) Complex.continuous_im
    have o4 : IsOpen {w : ℂ | w.im < P.edgeY eT w.re} :=
      isOpen_lt Complex.continuous_im ((P.continuous_edgeY eT).comp Complex.continuous_re)
    convert ((o1.inter o2).inter o3).inter o4 using 1
    ext w; simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  have hmU : m ∈ U := by
    refine ⟨P.slabLeft_lt_slabMid s, P.slabMid_lt_slabRight s, ?_, ?_⟩
    · exact P.slabEdge_strictMono_mid hgen s (Fin.mk_lt_mk.mpr (by omega))
    · exact P.slabEdge_strictMono_mid hgen s (Fin.mk_lt_mk.mpr (by omega))
  have hmbd : m ∈ P.boundary := by
    rw [P.boundary_eq_iUnion_edgeSet]
    refine Set.mem_iUnion.mpr ⟨eM, P.mem_edgeSet_of_slabEdge hgen (P.slabEdge_mem hgen s _)
      (P.slabLeft_lt_slabMid s).le (P.slabMid_lt_slabRight s).le rfl⟩
  refine not_subset_freeSpace_of_open_mem_boundary P hU_open hmU hmbd fun w hw ↦ ?_
  rcases lt_trichotomy w.im (P.edgeY eM w.re) with hlt | heq | hgt
  · have hw1 : w ∈ P.openTrapRaw hgen s j₁ :=
      (P.mem_openTrapRaw_iff hgen s j₁ w).mpr ⟨hw.1, hw.2.1, hw.2.2.1, hlt⟩
    exact P.interiorFreeSpace_subset_freeSpace (h₁ hw1)
  · have hwb : w ∈ P.boundary := by
      rw [P.boundary_eq_iUnion_edgeSet]
      exact Set.mem_iUnion.mpr ⟨eM, P.mem_edgeSet_of_slabEdge hgen (P.slabEdge_mem hgen s _)
        hw.1.le hw.2.1.le heq⟩
    exact boundary_subset_freeSpace P hwb
  · have heM_eq : P.slabEdge hgen s ⟨j₂.1, by omega⟩ = eM := by
      dsimp only [eM]; congr 1; exact Fin.ext hj.symm
    have hw2 : w ∈ P.openTrapRaw hgen s j₂ :=
      (P.mem_openTrapRaw_iff hgen s j₂ w).mpr ⟨hw.1, hw.2.1, heM_eq ▸ hgt, hw.2.2.2⟩
    exact P.interiorFreeSpace_subset_freeSpace (h₂ hw2)

end BoundaryHelpers


section AdjacentSlabStar


/-- Helper for Lemma 3 Subcases C/D: an open box around `z` bisected by a continuous x-monotone
curve `f` whose upper and lower halves both avoid `P.boundary` and meet `P.interiorFreeSpace`
contradicts `z ∈ P.boundary`. -/
private lemma false_of_bisecting_curve (P : PolygonalDomain) {z : ℂ} (hzbd : z ∈ P.boundary)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {f : ℝ → ℝ}
    (hf_bnd : ∀ x, |x - z.re| < δ → |f x - z.im| < η / 2)
    (hcurve_bd : ∀ w : ℂ, |w.re - z.re| < δ → |w.im - z.im| < η → w.im = f w.re → w ∈ P.boundary)
    (habove_disj : ∀ w : ℂ, |w.re - z.re| < δ → |w.im - z.im| < η → f w.re < w.im →
      w ∉ P.boundary)
    (hbelow_disj : ∀ w : ℂ, |w.re - z.re| < δ → |w.im - z.im| < η → w.im < f w.re →
      w ∉ P.boundary)
    {w₁ w₂ : ℂ}
    (hw₁_box : |w₁.re - z.re| < δ ∧ |w₁.im - z.im| < η ∧ f w₁.re < w₁.im)
    (hw₁_int : w₁ ∈ P.interiorFreeSpace)
    (hw₂_box : |w₂.re - z.re| < δ ∧ |w₂.im - z.im| < η ∧ w₂.im < f w₂.re)
    (hw₂_int : w₂ ∈ P.interiorFreeSpace) : False := by
  let B : Set ℂ := {w : ℂ | |w.re - z.re| < δ ∧ |w.im - z.im| < η}
  have hB_open : IsOpen B :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const))
      continuous_const).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
        continuous_const)
  have hzB : z ∈ B := ⟨by simpa using hδ, by simpa using hη⟩
  let B_above : Set ℂ := {w : ℂ | w ∈ B ∧ f w.re < w.im}
  let B_below : Set ℂ := {w : ℂ | w ∈ B ∧ w.im < f w.re}
  have habove_conn : IsPreconnected B_above := by
    let pTop : ℂ := ⟨z.re, z.im + 3 * η / 4⟩
    have hpTop : pTop ∈ B_above :=
      ⟨⟨by simp [pTop, hδ], by dsimp only [pTop]; rw [add_sub_cancel_left,
        abs_of_pos (by positivity)]; linarith⟩,
        by have := (abs_lt.mp (hf_bnd z.re (by simpa using hδ))).2; dsimp only [pTop]; linarith⟩
    refine isPreconnected_of_forall_pair fun a ha b hb ↦ ?_
    have hjoin : ∀ w ∈ B_above, JoinedIn B_above w pTop := by
      intro w hw
      let wMid : ℂ := ⟨w.re, z.im + 3 * η / 4⟩
      have hseg1 : JoinedIn B_above w wMid := by
        let S₁ : Set ℂ := segment ℝ w wMid
        have hS₁ : S₁ ⊆ B_above := by
          rintro u ⟨s₁, s₂, hs₁, hs₂, hs12, rfl⟩
          have hre : (s₁ • w + s₂ • wMid).re = w.re := by
            simp [Complex.real_smul, wMid, ← add_mul, hs12]
          have him : (s₁ • w + s₂ • wMid).im = s₁ * w.im + s₂ * (z.im + 3 * η / 4) := by
            simp [Complex.real_smul, wMid]
          have hfx := abs_lt.mp (hf_bnd w.re hw.1.1)
          have hwi := abs_lt.mp hw.1.2
          refine ⟨⟨by rw [hre]; exact hw.1.1, by
            rw [him, abs_lt]
            have h1 : s₁ * (z.im - η) + s₂ * (z.im - η) = z.im - η := by
              rw [← add_mul, hs12, one_mul]
            have h2 : s₁ * (z.im + η) + s₂ * (z.im + η) = z.im + η := by
              rw [← add_mul, hs12, one_mul]
            constructor <;> nlinarith⟩, ?_⟩
          rw [hre, him]
          have h3 : s₁ * f w.re + s₂ * f w.re = f w.re := by rw [← add_mul, hs12, one_mul]
          rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
          · have : s₂ = 1 := by linarith
            subst this; linarith
          · nlinarith [hw.2]
        exact (convex_segment w wMid).isPathConnected ⟨w, left_mem_segment ℝ w wMid⟩
          |>.joinedIn w (left_mem_segment ℝ w wMid) wMid (right_mem_segment ℝ w wMid)
          |>.mono hS₁
      have hseg2 : JoinedIn B_above wMid pTop := by
        let S₂ : Set ℂ := segment ℝ wMid pTop
        have hS₂ : S₂ ⊆ B_above := by
          rintro u ⟨s₁, s₂, hs₁, hs₂, hs12, rfl⟩
          have hre : (s₁ • wMid + s₂ • pTop).re = s₁ * w.re + s₂ * z.re := by
            simp [Complex.real_smul, wMid, pTop]
          have him : (s₁ • wMid + s₂ • pTop).im = z.im + 3 * η / 4 := by
            simp [Complex.real_smul, wMid, pTop, ← add_mul, hs12]
          have hre_dist : |(s₁ • wMid + s₂ • pTop).re - z.re| < δ := by
            rw [hre]
            have hsub : s₁ * w.re + s₂ * z.re - z.re = s₁ * (w.re - z.re) := by
              calc s₁ * w.re + s₂ * z.re - z.re
                  = s₁ * w.re + s₂ * z.re - (s₁ + s₂) * z.re := by rw [hs12, one_mul]
                _ = s₁ * (w.re - z.re) := by ring
            rw [hsub, abs_mul, abs_of_nonneg hs₁]
            have : s₁ ≤ 1 := by linarith
            nlinarith [hw.1.1, abs_nonneg (w.re - z.re)]
          refine ⟨⟨hre_dist, by
            rw [him, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith⟩, ?_⟩
          have hfx := (abs_lt.mp (hf_bnd _ hre_dist)).2
          linarith
        exact (convex_segment wMid pTop).isPathConnected ⟨wMid, left_mem_segment ℝ wMid pTop⟩
          |>.joinedIn wMid (left_mem_segment ℝ wMid pTop) pTop (right_mem_segment ℝ wMid pTop)
          |>.mono hS₂
      exact hseg1.trans hseg2
    obtain ⟨γ, hγ⟩ := (hjoin a ha).trans (hjoin b hb).symm
    exact ⟨Set.range γ, Set.range_subset_iff.mpr hγ, ⟨0, γ.source⟩, ⟨1, γ.target⟩,
      isPreconnected_range γ.continuous⟩
  have hbelow_conn : IsPreconnected B_below := by
    let pBot : ℂ := ⟨z.re, z.im - 3 * η / 4⟩
    refine isPreconnected_of_forall_pair fun a ha b hb ↦ ?_
    have hjoin : ∀ w ∈ B_below, JoinedIn B_below w pBot := by
      intro w hw
      let wMid : ℂ := ⟨w.re, z.im - 3 * η / 4⟩
      have hseg1 : JoinedIn B_below w wMid := by
        let S₁ : Set ℂ := segment ℝ w wMid
        have hS₁ : S₁ ⊆ B_below := by
          rintro u ⟨s₁, s₂, hs₁, hs₂, hs12, rfl⟩
          have hre : (s₁ • w + s₂ • wMid).re = w.re := by
            simp [Complex.real_smul, wMid, ← add_mul, hs12]
          have him : (s₁ • w + s₂ • wMid).im = s₁ * w.im + s₂ * (z.im - 3 * η / 4) := by
            simp [Complex.real_smul, wMid]
          have hfx := abs_lt.mp (hf_bnd w.re hw.1.1)
          have hwi := abs_lt.mp hw.1.2
          refine ⟨⟨by rw [hre]; exact hw.1.1, by
            rw [him, abs_lt]
            have h1 : s₁ * (z.im - η) + s₂ * (z.im - η) = z.im - η := by
              rw [← add_mul, hs12, one_mul]
            have h2 : s₁ * (z.im + η) + s₂ * (z.im + η) = z.im + η := by
              rw [← add_mul, hs12, one_mul]
            constructor <;> nlinarith⟩, ?_⟩
          rw [hre, him]
          have h3 : s₁ * f w.re + s₂ * f w.re = f w.re := by rw [← add_mul, hs12, one_mul]
          rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
          · have : s₂ = 1 := by linarith
            subst this; linarith
          · nlinarith [hw.2]
        exact (convex_segment w wMid).isPathConnected ⟨w, left_mem_segment ℝ w wMid⟩
          |>.joinedIn w (left_mem_segment ℝ w wMid) wMid (right_mem_segment ℝ w wMid)
          |>.mono hS₁
      have hseg2 : JoinedIn B_below wMid pBot := by
        let S₂ : Set ℂ := segment ℝ wMid pBot
        have hS₂ : S₂ ⊆ B_below := by
          rintro u ⟨s₁, s₂, hs₁, hs₂, hs12, rfl⟩
          have hre : (s₁ • wMid + s₂ • pBot).re = s₁ * w.re + s₂ * z.re := by
            simp [Complex.real_smul, wMid, pBot]
          have him : (s₁ • wMid + s₂ • pBot).im = z.im - 3 * η / 4 := by
            simp [Complex.real_smul, wMid, pBot, ← add_mul, hs12]
          have hre_dist : |(s₁ • wMid + s₂ • pBot).re - z.re| < δ := by
            rw [hre]
            have hsub : s₁ * w.re + s₂ * z.re - z.re = s₁ * (w.re - z.re) := by
              calc s₁ * w.re + s₂ * z.re - z.re
                  = s₁ * w.re + s₂ * z.re - (s₁ + s₂) * z.re := by rw [hs12, one_mul]
                _ = s₁ * (w.re - z.re) := by ring
            rw [hsub, abs_mul, abs_of_nonneg hs₁]
            have : s₁ ≤ 1 := by linarith
            nlinarith [hw.1.1, abs_nonneg (w.re - z.re)]
          refine ⟨⟨hre_dist, by
            rw [him, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith⟩, ?_⟩
          have hfx := (abs_lt.mp (hf_bnd _ hre_dist)).1
          linarith
        exact (convex_segment wMid pBot).isPathConnected ⟨wMid, left_mem_segment ℝ wMid pBot⟩
          |>.joinedIn wMid (left_mem_segment ℝ wMid pBot) pBot (right_mem_segment ℝ wMid pBot)
          |>.mono hS₂
      exact hseg1.trans hseg2
    obtain ⟨γ, hγ⟩ := (hjoin a ha).trans (hjoin b hb).symm
    exact ⟨Set.range γ, Set.range_subset_iff.mpr hγ, ⟨0, γ.source⟩, ⟨1, γ.target⟩,
      isPreconnected_range γ.continuous⟩
  have habove_sub : B_above ⊆ P.interiorFreeSpace :=
    P.subset_interiorFreeSpace_of_preconnected_disjoint habove_conn
      (Set.disjoint_left.mpr fun w hw ↦ habove_disj w hw.1.1 hw.1.2 hw.2)
      ⟨⟨hw₁_box.1, hw₁_box.2.1⟩, hw₁_box.2.2⟩ hw₁_int
  have hbelow_sub : B_below ⊆ P.interiorFreeSpace :=
    P.subset_interiorFreeSpace_of_preconnected_disjoint hbelow_conn
      (Set.disjoint_left.mpr fun w hw ↦ hbelow_disj w hw.1.1 hw.1.2 hw.2)
      ⟨⟨hw₂_box.1, hw₂_box.2.1⟩, hw₂_box.2.2⟩ hw₂_int
  refine not_subset_freeSpace_of_open_mem_boundary P hB_open hzB hzbd fun w hw ↦ ?_
  rcases lt_trichotomy w.im (f w.re) with hlt | heq | hgt
  · exact P.interiorFreeSpace_subset_freeSpace (hbelow_sub ⟨hw, hlt⟩)
  · exact boundary_subset_freeSpace P (hcurve_bd w hw.1 hw.2 heq)
  · exact P.interiorFreeSpace_subset_freeSpace (habove_sub ⟨hw, hgt⟩)

private lemma botEdge_ne_topEdge (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (τ : P.ActiveTrap hgen) : P.botEdge hgen τ ≠ P.topEdge hgen τ := fun h ↦ by
  have hlt_j : τ.1.2.1 < (P.slabEdges τ.1.1).card - 1 := τ.1.2.2
  have hlt := P.slabEdge_strictMono_mid hgen τ.1.1
    (show (⟨τ.1.2.1, by omega⟩ : Fin (P.slabEdges τ.1.1).card) <
      ⟨τ.1.2.1 + 1, by omega⟩ from Nat.lt_succ_self _)
  rw [← P.botEdge_eq_slabEdge hgen τ, ← P.topEdge_eq_slabEdge hgen τ, h] at hlt
  exact lt_irrefl _ hlt

private lemma re_eq_edgeXMin_or_edgeXMax (P : PolygonalDomain) {z : ℂ} {e v : P.VertIdx}
    (hv : z = P.vert v) (he : z ∈ P.edgeSet e) :
    z.re = P.edgeXMin e ∨ z.re = P.edgeXMax e := by
  rw [hv] at he ⊢
  rcases P.vert_eq_endpoints_of_mem_edgeSet he with hve | hve
  · rw [hve, P.edgeXMin_eq_min, P.edgeXMax_eq_max]
    rcases le_total (P.vert e).re (P.vert (P.nextVertIdx e)).re with hle | hle
    · left; exact (min_eq_left hle).symm
    · right; exact (max_eq_left hle).symm
  · rw [hve, P.edgeXMin_eq_min, P.edgeXMax_eq_max]
    rcases le_total (P.vert e).re (P.vert (P.nextVertIdx e)).re with hle | hle
    · right; exact (max_eq_right hle).symm
    · left; exact (min_eq_right hle).symm

/-- Shared slab-boundary x-coordinate equality and trapezoid bounds for a point lying in two
consecutive active trapezoids. -/
private lemma closedTrap_succ_re (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {z : ℂ} {τ₁ τ₂ : P.ActiveTrap hgen} (hsucc : τ₁.1.1.1 + 1 = τ₂.1.1.1)
    (hz₁ : z ∈ P.closedTrap hgen τ₁) (hz₂ : z ∈ P.closedTrap hgen τ₂) :
    (P.slabLeft τ₁.1.1 ≤ z.re ∧ z.re ≤ P.slabRight τ₁.1.1 ∧
      P.edgeY (P.botEdge hgen τ₁) z.re ≤ z.im ∧ z.im ≤ P.edgeY (P.topEdge hgen τ₁) z.re) ∧
    (P.slabLeft τ₂.1.1 ≤ z.re ∧ z.re ≤ P.slabRight τ₂.1.1 ∧
      P.edgeY (P.botEdge hgen τ₂) z.re ≤ z.im ∧ z.im ≤ P.edgeY (P.topEdge hgen τ₂) z.re) ∧
    P.slabRight τ₁.1.1 = P.slabLeft τ₂.1.1 ∧
    z.re = P.slabRight τ₁.1.1 ∧ z.re = P.slabLeft τ₂.1.1 := by
  have hz₁' := (P.mem_closedTrap_iff hgen τ₁ z).mp hz₁
  have hz₂' := (P.mem_closedTrap_iff hgen τ₂ z).mp hz₂
  have hx0 : P.slabRight τ₁.1.1 = P.slabLeft τ₂.1.1 := P.slabRight_eq_slabLeft_succ hsucc
  have hz_re : z.re = P.slabRight τ₁.1.1 := le_antisymm hz₁'.2.1 (hx0 ▸ hz₂'.1)
  exact ⟨hz₁', hz₂', hx0, hz_re, hz_re.trans hx0⟩

private lemma wedge_left_false (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {z : ℂ} {τ₁ τ₂ : P.ActiveTrap hgen} (hsucc : τ₁.1.1.1 + 1 = τ₂.1.1.1)
    (hz₁ : z ∈ P.closedTrap hgen τ₁) (hz₂ : z ∈ P.closedTrap hgen τ₂)
    (hB1 : P.yBotRight hgen τ₁ = z.im) (hT1 : P.yTopRight hgen τ₁ = z.im) : False := by
    obtain ⟨hz₁', hz₂', hx0, hz_re, hz_re2⟩ := closedTrap_succ_re P hgen hsucc hz₁ hz₂
    set s₁ := τ₁.1.1; set s₂ := τ₂.1.1
    set eB₁ := P.botEdge hgen τ₁; set eT₁ := P.topEdge hgen τ₁
    set eB₂ := P.botEdge hgen τ₂; set eT₂ := P.topEdge hgen τ₂
    have hb₂ : P.yBotLeft hgen τ₂ ≤ z.im := by rw [P.yBotLeft_eq, ← hz_re2]; exact hz₂'.2.2.1
    have ht₂ : z.im ≤ P.yTopLeft hgen τ₂ := by rw [P.yTopLeft_eq, ← hz_re2]; exact hz₂'.2.2.2
    have he1_ne : eB₁ ≠ eT₁ := botEdge_ne_topEdge P hgen τ₁
    have hre_end_e : ∀ e v : P.VertIdx, z = P.vert v → z ∈ P.edgeSet e →
        z.re = P.edgeXMin e ∨ z.re = P.edgeXMax e := fun _ _ hv he ↦
      re_eq_edgeXMin_or_edgeXMax P hv he
    have hz_B1 : z ∈ P.edgeSet eB₁ := P.mem_edgeSet_of_slabEdge hgen
      (P.botEdge_mem_slabEdges hgen τ₁) hz₁'.1 hz₁'.2.1
      (by rw [hz_re, ← P.yBotRight_eq]; exact hB1.symm)
    have hz_T1 : z ∈ P.edgeSet eT₁ := P.mem_edgeSet_of_slabEdge hgen
      (P.topEdge_mem_slabEdges hgen τ₁) hz₁'.1 hz₁'.2.1
      (by rw [hz_re, ← P.yTopRight_eq]; exact hT1.symm)
    obtain ⟨v, hv⟩ := P.exists_vert_of_mem_edgeSet_inter he1_ne hz_B1 hz_T1
    have honly : ∀ e : P.VertIdx, z ∈ P.edgeSet e → e = eB₁ ∨ e = eT₁ := fun e he ↦ by
      rcases P.at_most_two_edges_through_point hz_B1 hz_T1 he with h | h | h
      · exact (he1_ne h).elim
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    have hB1_xmax : P.edgeXMax eB₁ = z.re := by
      have hc := (P.edgeCrossesSlab_iff s₁ eB₁).mp
        ((P.mem_slabEdges_iff s₁ eB₁).mp (P.botEdge_mem_slabEdges hgen τ₁))
      rcases hre_end_e eB₁ v hv hz_B1 with h | h
      · exfalso; linarith [P.slabLeft_lt_slabRight s₁, hc.1]
      · exact h.symm
    have hT1_xmax : P.edgeXMax eT₁ = z.re := by
      have hc := (P.edgeCrossesSlab_iff s₁ eT₁).mp
        ((P.mem_slabEdges_iff s₁ eT₁).mp (P.topEdge_mem_slabEdges hgen τ₁))
      rcases hre_end_e eT₁ v hv hz_T1 with h | h
      · exfalso; linarith [P.slabLeft_lt_slabRight s₁, hc.1]
      · exact h.symm
    have hB2_lt : P.edgeY eB₂ z.re < z.im := by
      refine lt_of_le_of_ne (by rw [hz_re2, ← P.yBotLeft_eq]; exact hb₂) fun heq ↦ ?_
      have hm := P.mem_edgeSet_of_slabEdge hgen (P.botEdge_mem_slabEdges hgen τ₂)
        hz₂'.1 hz₂'.2.1 heq.symm
      have hc := (P.edgeCrossesSlab_iff s₂ eB₂).mp
        ((P.mem_slabEdges_iff s₂ eB₂).mp (P.botEdge_mem_slabEdges hgen τ₂))
      rcases honly _ hm with h | h
      · have h2 : P.slabRight s₂ ≤ P.edgeXMax eB₁ := by rw [← h]; exact hc.2
        linarith [P.slabLeft_lt_slabRight s₂, hB1_xmax]
      · have h2 : P.slabRight s₂ ≤ P.edgeXMax eT₁ := by rw [← h]; exact hc.2
        linarith [P.slabLeft_lt_slabRight s₂, hT1_xmax]
    have hT2_gt : z.im < P.edgeY eT₂ z.re := by
      refine lt_of_le_of_ne (by rw [hz_re2, ← P.yTopLeft_eq]; exact ht₂) fun heq ↦ ?_
      have hm := P.mem_edgeSet_of_slabEdge hgen (P.topEdge_mem_slabEdges hgen τ₂)
        hz₂'.1 hz₂'.2.1 heq
      have hc := (P.edgeCrossesSlab_iff s₂ eT₂).mp
        ((P.mem_slabEdges_iff s₂ eT₂).mp (P.topEdge_mem_slabEdges hgen τ₂))
      rcases honly _ hm with h | h
      · have h2 : P.slabRight s₂ ≤ P.edgeXMax eB₁ := by rw [← h]; exact hc.2
        linarith [P.slabLeft_lt_slabRight s₂, hB1_xmax]
      · have h2 : P.slabRight s₂ ≤ P.edgeXMax eT₁ := by rw [← h]; exact hc.2
        linarith [P.slabLeft_lt_slabRight s₂, hT1_xmax]
    obtain ⟨r₁, hr₁, hr₁_avoid⟩ := P.exists_ball_avoid_other_edges eB₁ eT₁ honly
    have ho_2 : IsOpen {w : ℂ | P.edgeY eB₂ w.re < w.im ∧ w.im < P.edgeY eT₂ w.re} :=
      (isOpen_lt ((P.continuous_edgeY eB₂).comp Complex.continuous_re) Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im ((P.continuous_edgeY eT₂).comp Complex.continuous_re))
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp ho_2 z ⟨hB2_lt, hT2_gt⟩
    let r : ℝ := min (min r₁ r₂) (min (P.slabRight s₁ - P.slabLeft s₁) (P.slabRight s₂ -
      P.slabLeft s₂))
    have hr_pos : 0 < r := by
      have := P.slabLeft_lt_slabRight s₁; have := P.slabLeft_lt_slabRight s₂
      dsimp only [r]; positivity
    have hr_le_r1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hr_le_r2 : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hr_le_s1 : r ≤ P.slabRight s₁ - P.slabLeft s₁ :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hr_le_s2 : r ≤ P.slabRight s₂ - P.slabLeft s₂ :=
      (min_le_right _ _).trans (min_le_right _ _)
    let A_right : Set ℂ := Metric.ball z r ∩ {w : ℂ | z.re < w.re}
    let A_top : Set ℂ := Metric.ball z r ∩ {w : ℂ | P.edgeY eT₁ w.re < w.im}
    let A_bot : Set ℂ := Metric.ball z r ∩ {w : ℂ | w.im < P.edgeY eB₁ w.re}
    have hAr_conv : Convex ℝ A_right := (convex_ball z r).inter (convex_halfSpace_re_gt z.re)
    have hAt_conv : Convex ℝ A_top := by
      refine (convex_ball z r).inter fun a ha b hb s₁ s₂ hs₁ hs₂ hs12 ↦ ?_
      change P.edgeY eT₁ (s₁ • a + s₂ • b).re < (s₁ • a + s₂ • b).im
      have hre : (s₁ • a + s₂ • b).re = s₁ * a.re + s₂ * b.re := by simp [Complex.real_smul]
      have him : (s₁ • a + s₂ • b).im = s₁ * a.im + s₂ * b.im := by simp [Complex.real_smul]
      rw [hre, him, P.edgeY_convex_comb eT₁ hs12]
      rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
      · have : s₂ = 1 := by linarith
        subst this; simpa using hb
      · nlinarith [show P.edgeY eT₁ a.re < a.im from ha, show P.edgeY eT₁ b.re < b.im from hb]
    have hAb_conv : Convex ℝ A_bot := by
      refine (convex_ball z r).inter fun a ha b hb s₁ s₂ hs₁ hs₂ hs12 ↦ ?_
      change (s₁ • a + s₂ • b).im < P.edgeY eB₁ (s₁ • a + s₂ • b).re
      have hre : (s₁ • a + s₂ • b).re = s₁ * a.re + s₂ * b.re := by simp [Complex.real_smul]
      have him : (s₁ • a + s₂ • b).im = s₁ * a.im + s₂ * b.im := by simp [Complex.real_smul]
      rw [hre, him, P.edgeY_convex_comb eB₁ hs12]
      rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
      · have : s₂ = 1 := by linarith
        subst this; simpa using hb
      · nlinarith [show a.im < P.edgeY eB₁ a.re from ha, show b.im < P.edgeY eB₁ b.re from hb]
    have hne_rt : (A_right ∩ A_top).Nonempty := by
      have ho : IsOpen {x : ℝ | P.edgeY eT₁ x < z.im + r / 2} :=
        isOpen_lt (P.continuous_edgeY eT₁) continuous_const
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp ho z.re
        (by change P.edgeY (P.topEdge hgen τ₁) z.re < z.im + r / 2
            rw [hz_re, ← P.yTopRight_eq, hT1]; linarith)
      let d : ℝ := min (δ / 2) (r / 4)
      have hd : 0 < d := by positivity
      let w : ℂ := ⟨z.re + d, z.im + r / 2⟩
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Complex.dist_eq]
        have hnorm := Complex.norm_le_abs_re_add_abs_im (w - z)
        have h1 : |(w - z).re| = d := by
          rw [Complex.sub_re]; dsimp only [w]; rw [add_sub_cancel_left, abs_of_pos hd]
        have h2 : |(w - z).im| = r / 2 := by
          rw [Complex.sub_im]; dsimp only [w]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        have : d ≤ r / 4 := min_le_right _ _
        linarith
      have hdist : dist (z.re + d) z.re < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
        exact (min_le_left _ _).trans_lt (by linarith)
      exact ⟨w, ⟨hw_ball, by change z.re < z.re + d; linarith⟩, ⟨hw_ball, hsub hdist⟩⟩
    have hne_rb : (A_right ∩ A_bot).Nonempty := by
      have ho : IsOpen {x : ℝ | z.im - r / 2 < P.edgeY eB₁ x} :=
        isOpen_lt continuous_const (P.continuous_edgeY eB₁)
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp ho z.re
        (by change z.im - r / 2 < P.edgeY (P.botEdge hgen τ₁) z.re
            rw [hz_re, ← P.yBotRight_eq, hB1]; linarith)
      let d : ℝ := min (δ / 2) (r / 4)
      have hd : 0 < d := by positivity
      let w : ℂ := ⟨z.re + d, z.im - r / 2⟩
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Complex.dist_eq]
        have hnorm := Complex.norm_le_abs_re_add_abs_im (w - z)
        have h1 : |(w - z).re| = d := by
          rw [Complex.sub_re]; dsimp only [w]; rw [add_sub_cancel_left, abs_of_pos hd]
        have h2 : |(w - z).im| = r / 2 := by
          rw [Complex.sub_im]; dsimp only [w]; rw [sub_sub_cancel_left, abs_neg,
            abs_of_pos (by positivity)]
        have : d ≤ r / 4 := min_le_right _ _
        linarith
      have hdist : dist (z.re + d) z.re < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
        exact (min_le_left _ _).trans_lt (by linarith)
      exact ⟨w, ⟨hw_ball, by change z.re < z.re + d; linarith⟩, ⟨hw_ball, hsub hdist⟩⟩
    let W_out : Set ℂ := (A_right ∪ A_top) ∪ A_bot
    have hWout_conn : IsPreconnected W_out := by
      have h1 : IsPreconnected (A_right ∪ A_top) :=
        hAr_conv.isPreconnected.union' hne_rt hAt_conv.isPreconnected
      refine h1.union' ?_ hAb_conv.isPreconnected
      obtain ⟨w, hwr, hwb⟩ := hne_rb
      exact ⟨w, Or.inl hwr, hwb⟩
    have hball_re : ∀ w ∈ Metric.ball z r, P.slabLeft s₁ < w.re ∧ w.re < P.slabRight s₂ := by
      intro w hw
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      have hre := (Complex.abs_re_le_norm (w - z)).trans_lt hw
      rw [Complex.sub_re, abs_lt] at hre
      exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have hWout_disj : Disjoint W_out P.boundary := by
      rw [Set.disjoint_left]
      intro w hw hbd
      have hw_ball : w ∈ Metric.ball z r := by
        rcases hw with (h | h) | h <;> exact h.1
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hwe⟩ := hbd
      by_cases h1 : e = eB₁
      · subst h1
        have hm := (P.mem_edgeSet_iff_eq_edgeY hgen eB₁ w).mp hwe
        have h1_lt : τ₁.1.2.1 < (P.slabEdges τ₁.1.1).card - 1 := τ₁.1.2.2
        have hle := P.slabEdge_mono_Icc hgen τ₁.1.1
          (show (⟨τ₁.1.2.1, by omega⟩ : Fin (P.slabEdges τ₁.1.1).card) ≤
            ⟨τ₁.1.2.1 + 1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
          (hball_re w hw_ball).1.le (by linarith [hm.1.2])
        rw [← P.botEdge_eq_slabEdge hgen τ₁, ← P.topEdge_eq_slabEdge hgen τ₁] at hle
        rcases hw with (⟨_, h2⟩ | ⟨_, h2⟩) | ⟨_, h2⟩
        · change z.re < w.re at h2; linarith [hm.1.2]
        · change P.edgeY eT₁ w.re < w.im at h2; linarith [hle, hm.2]
        · change w.im < P.edgeY eB₁ w.re at h2; linarith [hle, hm.2]
      · by_cases h2 : e = eT₁
        · subst h2
          have hm := (P.mem_edgeSet_iff_eq_edgeY hgen eT₁ w).mp hwe
          have h1_lt : τ₁.1.2.1 < (P.slabEdges τ₁.1.1).card - 1 := τ₁.1.2.2
          have hle := P.slabEdge_mono_Icc hgen τ₁.1.1
            (show (⟨τ₁.1.2.1, by omega⟩ : Fin (P.slabEdges τ₁.1.1).card) ≤
              ⟨τ₁.1.2.1 + 1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
            (hball_re w hw_ball).1.le (by linarith [hm.1.2])
          rw [← P.botEdge_eq_slabEdge hgen τ₁, ← P.topEdge_eq_slabEdge hgen τ₁] at hle
          rcases hw with (⟨_, h2⟩ | ⟨_, h2⟩) | ⟨_, h2⟩
          · change z.re < w.re at h2; linarith [hm.1.2]
          · change P.edgeY eT₁ w.re < w.im at h2; linarith [hle, hm.2]
          · change w.im < P.edgeY eB₁ w.re at h2; linarith [hle, hm.2]
        · exact Set.disjoint_left.mp (hr₁_avoid e h1 h2)
            (Metric.ball_subset_ball hr_le_r1 hw_ball) hwe
    have hw_seed : ∃ w ∈ W_out, w ∈ P.interiorFreeSpace := by
      let w : ℂ := ⟨z.re + r / 2, z.im⟩
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Complex.dist_eq]
        have hnorm := Complex.norm_le_abs_re_add_abs_im (w - z)
        have h1 : |(w - z).re| = r / 2 := by
          rw [Complex.sub_re]; dsimp only [w]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        have h2 : |(w - z).im| = 0 := by rw [Complex.sub_im]; dsimp only [w]; simp
        linarith
      have hw_open : w ∈ P.openTrap hgen τ₂ := by
        have h2 := hr₂_sub (Metric.ball_subset_ball hr_le_r2 hw_ball)
        exact (P.mem_openTrap_iff hgen τ₂ w).mpr
          ⟨by dsimp only [w]; linarith, (hball_re w hw_ball).2, h2.1, h2.2⟩
      exact ⟨w, Or.inl (Or.inl ⟨hw_ball, by change z.re < z.re + r / 2; linarith⟩),
        P.openTrap_subset_interiorFreeSpace hgen τ₂ hw_open⟩
    obtain ⟨w_s, hw_sW, hw_sI⟩ := hw_seed
    have hWout_sub : W_out ⊆ P.interiorFreeSpace :=
      P.subset_interiorFreeSpace_of_preconnected_disjoint hWout_conn hWout_disj hw_sW hw_sI
    have hzbd : z ∈ P.boundary := P.boundary_eq_iUnion_edgeSet ▸ Set.mem_iUnion.mpr ⟨eB₁, hz_B1⟩
    refine not_subset_freeSpace_of_open_mem_boundary P Metric.isOpen_ball
      (Metric.mem_ball_self hr_pos) hzbd fun w hw ↦ ?_
    by_cases h1 : w ∈ W_out
    · exact P.interiorFreeSpace_subset_freeSpace (hWout_sub h1)
    · have hw_re_le : w.re ≤ z.re := by
        by_contra hgt; push Not at hgt; exact h1 (Or.inl (Or.inl ⟨hw, hgt⟩))
      have hw_im_le : w.im ≤ P.edgeY eT₁ w.re := by
        by_contra hgt; push Not at hgt; exact h1 (Or.inl (Or.inr ⟨hw, hgt⟩))
      have hw_im_ge : P.edgeY eB₁ w.re ≤ w.im := by
        by_contra hlt; push Not at hlt; exact h1 (Or.inr ⟨hw, hlt⟩)
      rcases eq_or_lt_of_le hw_re_le with hreq | hlt_re
      · have him_eq : w.im = z.im := by
          rw [hreq, hz_re] at hw_im_le hw_im_ge
          rw [← P.yBotRight_eq, hB1] at hw_im_ge
          rw [← P.yTopRight_eq, hT1] at hw_im_le
          linarith
        have : w = z := Complex.ext hreq him_eq
        rw [this]; exact boundary_subset_freeSpace P hzbd
      · rcases eq_or_lt_of_le hw_im_ge with hbe | hblt
        · exact boundary_subset_freeSpace P (P.boundary_eq_iUnion_edgeSet ▸
            Set.mem_iUnion.mpr ⟨eB₁, P.mem_edgeSet_of_slabEdge hgen
              (P.botEdge_mem_slabEdges hgen τ₁) (hball_re w hw).1.le (by linarith) hbe.symm⟩)
        · rcases eq_or_lt_of_le hw_im_le with hte | htlt
          · exact boundary_subset_freeSpace P (P.boundary_eq_iUnion_edgeSet ▸
              Set.mem_iUnion.mpr ⟨eT₁, P.mem_edgeSet_of_slabEdge hgen
                (P.topEdge_mem_slabEdges hgen τ₁) (hball_re w hw).1.le (by linarith) hte⟩)
          · exact P.interiorFreeSpace_subset_freeSpace (P.openTrap_subset_interiorFreeSpace hgen τ₁
              ((P.mem_openTrap_iff hgen τ₁ w).mpr ⟨(hball_re w hw).1, by linarith, hblt, htlt⟩))
private lemma wedge_right_false (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {z : ℂ} {τ₁ τ₂ : P.ActiveTrap hgen} (hsucc : τ₁.1.1.1 + 1 = τ₂.1.1.1)
    (hz₁ : z ∈ P.closedTrap hgen τ₁) (hz₂ : z ∈ P.closedTrap hgen τ₂)
    (hB2 : P.yBotLeft hgen τ₂ = z.im) (hT2 : P.yTopLeft hgen τ₂ = z.im) : False := by
    obtain ⟨hz₁', hz₂', hx0, hz_re, hz_re2⟩ := closedTrap_succ_re P hgen hsucc hz₁ hz₂
    set s₁ := τ₁.1.1; set s₂ := τ₂.1.1
    set eB₁ := P.botEdge hgen τ₁; set eT₁ := P.topEdge hgen τ₁
    set eB₂ := P.botEdge hgen τ₂; set eT₂ := P.topEdge hgen τ₂
    have hb₁ : P.yBotRight hgen τ₁ ≤ z.im := by rw [P.yBotRight_eq, ← hz_re]; exact hz₁'.2.2.1
    have ht₁ : z.im ≤ P.yTopRight hgen τ₁ := by rw [P.yTopRight_eq, ← hz_re]; exact hz₁'.2.2.2
    have he2_ne : eB₂ ≠ eT₂ := botEdge_ne_topEdge P hgen τ₂
    have hre_end_e : ∀ e v : P.VertIdx, z = P.vert v → z ∈ P.edgeSet e →
        z.re = P.edgeXMin e ∨ z.re = P.edgeXMax e := fun _ _ hv he ↦
      re_eq_edgeXMin_or_edgeXMax P hv he
    have hz_B2 : z ∈ P.edgeSet eB₂ := P.mem_edgeSet_of_slabEdge hgen
      (P.botEdge_mem_slabEdges hgen τ₂) hz₂'.1 hz₂'.2.1
      (by rw [hz_re2, ← P.yBotLeft_eq]; exact hB2.symm)
    have hz_T2 : z ∈ P.edgeSet eT₂ := P.mem_edgeSet_of_slabEdge hgen
      (P.topEdge_mem_slabEdges hgen τ₂) hz₂'.1 hz₂'.2.1
      (by rw [hz_re2, ← P.yTopLeft_eq]; exact hT2.symm)
    obtain ⟨v, hv⟩ := P.exists_vert_of_mem_edgeSet_inter he2_ne hz_B2 hz_T2
    have honly : ∀ e : P.VertIdx, z ∈ P.edgeSet e → e = eB₂ ∨ e = eT₂ := fun e he ↦ by
      rcases P.at_most_two_edges_through_point hz_B2 hz_T2 he with h | h | h
      · exact (he2_ne h).elim
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    have hB2_xmin : P.edgeXMin eB₂ = z.re := by
      have hc := (P.edgeCrossesSlab_iff s₂ eB₂).mp
        ((P.mem_slabEdges_iff s₂ eB₂).mp (P.botEdge_mem_slabEdges hgen τ₂))
      rcases hre_end_e eB₂ v hv hz_B2 with h | h
      · exact h.symm
      · exfalso; linarith [P.slabLeft_lt_slabRight s₂, hc.2]
    have hT2_xmin : P.edgeXMin eT₂ = z.re := by
      have hc := (P.edgeCrossesSlab_iff s₂ eT₂).mp
        ((P.mem_slabEdges_iff s₂ eT₂).mp (P.topEdge_mem_slabEdges hgen τ₂))
      rcases hre_end_e eT₂ v hv hz_T2 with h | h
      · exact h.symm
      · exfalso; linarith [P.slabLeft_lt_slabRight s₂, hc.2]
    have hB1_lt : P.edgeY eB₁ z.re < z.im := by
      refine lt_of_le_of_ne (by rw [hz_re, ← P.yBotRight_eq]; exact hb₁) fun heq ↦ ?_
      have hm := P.mem_edgeSet_of_slabEdge hgen (P.botEdge_mem_slabEdges hgen τ₁)
        hz₁'.1 hz₁'.2.1 heq.symm
      have hc := (P.edgeCrossesSlab_iff s₁ eB₁).mp
        ((P.mem_slabEdges_iff s₁ eB₁).mp (P.botEdge_mem_slabEdges hgen τ₁))
      rcases honly _ hm with h | h
      · have h1 : P.edgeXMin eB₂ ≤ P.slabLeft s₁ := by rw [← h]; exact hc.1
        linarith [P.slabLeft_lt_slabRight s₁, hB2_xmin]
      · have h1 : P.edgeXMin eT₂ ≤ P.slabLeft s₁ := by rw [← h]; exact hc.1
        linarith [P.slabLeft_lt_slabRight s₁, hT2_xmin]
    have hT1_gt : z.im < P.edgeY eT₁ z.re := by
      refine lt_of_le_of_ne (by rw [hz_re, ← P.yTopRight_eq]; exact ht₁) fun heq ↦ ?_
      have hm := P.mem_edgeSet_of_slabEdge hgen (P.topEdge_mem_slabEdges hgen τ₁)
        hz₁'.1 hz₁'.2.1 heq
      have hc := (P.edgeCrossesSlab_iff s₁ eT₁).mp
        ((P.mem_slabEdges_iff s₁ eT₁).mp (P.topEdge_mem_slabEdges hgen τ₁))
      rcases honly _ hm with h | h
      · have h1 : P.edgeXMin eB₂ ≤ P.slabLeft s₁ := by rw [← h]; exact hc.1
        linarith [P.slabLeft_lt_slabRight s₁, hB2_xmin]
      · have h1 : P.edgeXMin eT₂ ≤ P.slabLeft s₁ := by rw [← h]; exact hc.1
        linarith [P.slabLeft_lt_slabRight s₁, hT2_xmin]
    obtain ⟨r₁, hr₁, hr₁_avoid⟩ := P.exists_ball_avoid_other_edges eB₂ eT₂ honly
    have ho_1 : IsOpen {w : ℂ | P.edgeY eB₁ w.re < w.im ∧ w.im < P.edgeY eT₁ w.re} :=
      (isOpen_lt ((P.continuous_edgeY eB₁).comp Complex.continuous_re) Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im ((P.continuous_edgeY eT₁).comp Complex.continuous_re))
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp ho_1 z ⟨hB1_lt, hT1_gt⟩
    let r : ℝ := min (min r₁ r₂) (min (P.slabRight s₁ - P.slabLeft s₁) (P.slabRight s₂ -
      P.slabLeft s₂))
    have hr_pos : 0 < r := by
      have := P.slabLeft_lt_slabRight s₁; have := P.slabLeft_lt_slabRight s₂
      dsimp only [r]; positivity
    have hr_le_r1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hr_le_r2 : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hr_le_s1 : r ≤ P.slabRight s₁ - P.slabLeft s₁ :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hr_le_s2 : r ≤ P.slabRight s₂ - P.slabLeft s₂ :=
      (min_le_right _ _).trans (min_le_right _ _)
    let A_left : Set ℂ := Metric.ball z r ∩ {w : ℂ | w.re < z.re}
    let A_top : Set ℂ := Metric.ball z r ∩ {w : ℂ | P.edgeY eT₂ w.re < w.im}
    let A_bot : Set ℂ := Metric.ball z r ∩ {w : ℂ | w.im < P.edgeY eB₂ w.re}
    have hAl_conv : Convex ℝ A_left := (convex_ball z r).inter (convex_halfSpace_re_lt z.re)
    have hAt_conv : Convex ℝ A_top := by
      refine (convex_ball z r).inter fun a ha b hb s₁ s₂ hs₁ hs₂ hs12 ↦ ?_
      change P.edgeY eT₂ (s₁ • a + s₂ • b).re < (s₁ • a + s₂ • b).im
      have hre : (s₁ • a + s₂ • b).re = s₁ * a.re + s₂ * b.re := by simp [Complex.real_smul]
      have him : (s₁ • a + s₂ • b).im = s₁ * a.im + s₂ * b.im := by simp [Complex.real_smul]
      rw [hre, him, P.edgeY_convex_comb eT₂ hs12]
      rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
      · have : s₂ = 1 := by linarith
        subst this; simpa using hb
      · nlinarith [show P.edgeY eT₂ a.re < a.im from ha, show P.edgeY eT₂ b.re < b.im from hb]
    have hAb_conv : Convex ℝ A_bot := by
      refine (convex_ball z r).inter fun a ha b hb s₁ s₂ hs₁ hs₂ hs12 ↦ ?_
      change (s₁ • a + s₂ • b).im < P.edgeY eB₂ (s₁ • a + s₂ • b).re
      have hre : (s₁ • a + s₂ • b).re = s₁ * a.re + s₂ * b.re := by simp [Complex.real_smul]
      have him : (s₁ • a + s₂ • b).im = s₁ * a.im + s₂ * b.im := by simp [Complex.real_smul]
      rw [hre, him, P.edgeY_convex_comb eB₂ hs12]
      rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
      · have : s₂ = 1 := by linarith
        subst this; simpa using hb
      · nlinarith [show a.im < P.edgeY eB₂ a.re from ha, show b.im < P.edgeY eB₂ b.re from hb]
    have hne_lt : (A_left ∩ A_top).Nonempty := by
      have ho : IsOpen {x : ℝ | P.edgeY eT₂ x < z.im + r / 2} :=
        isOpen_lt (P.continuous_edgeY eT₂) continuous_const
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp ho z.re
        (by change P.edgeY (P.topEdge hgen τ₂) z.re < z.im + r / 2
            rw [hz_re2, ← P.yTopLeft_eq, hT2]; linarith)
      let d : ℝ := min (δ / 2) (r / 4)
      have hd : 0 < d := by positivity
      let w : ℂ := ⟨z.re - d, z.im + r / 2⟩
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Complex.dist_eq]
        have hnorm := Complex.norm_le_abs_re_add_abs_im (w - z)
        have h1 : |(w - z).re| = d := by
          rw [Complex.sub_re]; dsimp only [w]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hd]
        have h2 : |(w - z).im| = r / 2 := by
          rw [Complex.sub_im]; dsimp only [w]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        have : d ≤ r / 4 := min_le_right _ _
        linarith
      have hdist : dist (z.re - d) z.re < δ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd]
        exact (min_le_left _ _).trans_lt (by linarith)
      exact ⟨w, ⟨hw_ball, by change z.re - d < z.re; linarith⟩, ⟨hw_ball, hsub hdist⟩⟩
    have hne_lb : (A_left ∩ A_bot).Nonempty := by
      have ho : IsOpen {x : ℝ | z.im - r / 2 < P.edgeY eB₂ x} :=
        isOpen_lt continuous_const (P.continuous_edgeY eB₂)
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp ho z.re
        (by change z.im - r / 2 < P.edgeY (P.botEdge hgen τ₂) z.re
            rw [hz_re2, ← P.yBotLeft_eq, hB2]; linarith)
      let d : ℝ := min (δ / 2) (r / 4)
      have hd : 0 < d := by positivity
      let w : ℂ := ⟨z.re - d, z.im - r / 2⟩
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Complex.dist_eq]
        have hnorm := Complex.norm_le_abs_re_add_abs_im (w - z)
        have h1 : |(w - z).re| = d := by
          rw [Complex.sub_re]; dsimp only [w]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hd]
        have h2 : |(w - z).im| = r / 2 := by
          rw [Complex.sub_im]; dsimp only [w]; rw [sub_sub_cancel_left, abs_neg,
            abs_of_pos (by positivity)]
        have : d ≤ r / 4 := min_le_right _ _
        linarith
      have hdist : dist (z.re - d) z.re < δ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd]
        exact (min_le_left _ _).trans_lt (by linarith)
      exact ⟨w, ⟨hw_ball, by change z.re - d < z.re; linarith⟩, ⟨hw_ball, hsub hdist⟩⟩
    let W_out : Set ℂ := (A_left ∪ A_top) ∪ A_bot
    have hWout_conn : IsPreconnected W_out := by
      have h1 : IsPreconnected (A_left ∪ A_top) :=
        hAl_conv.isPreconnected.union' hne_lt hAt_conv.isPreconnected
      refine h1.union' ?_ hAb_conv.isPreconnected
      obtain ⟨w, hwl, hwb⟩ := hne_lb
      exact ⟨w, Or.inl hwl, hwb⟩
    have hball_re : ∀ w ∈ Metric.ball z r, P.slabLeft s₁ < w.re ∧ w.re < P.slabRight s₂ := by
      intro w hw
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      have hre := (Complex.abs_re_le_norm (w - z)).trans_lt hw
      rw [Complex.sub_re, abs_lt] at hre
      exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have hWout_disj : Disjoint W_out P.boundary := by
      rw [Set.disjoint_left]
      intro w hw hbd
      have hw_ball : w ∈ Metric.ball z r := by
        rcases hw with (h | h) | h <;> exact h.1
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hwe⟩ := hbd
      by_cases h1 : e = eB₂
      · subst h1
        have hm := (P.mem_edgeSet_iff_eq_edgeY hgen eB₂ w).mp hwe
        have h2_lt : τ₂.1.2.1 < (P.slabEdges τ₂.1.1).card - 1 := τ₂.1.2.2
        have hle := P.slabEdge_mono_Icc hgen τ₂.1.1
          (show (⟨τ₂.1.2.1, by omega⟩ : Fin (P.slabEdges τ₂.1.1).card) ≤
            ⟨τ₂.1.2.1 + 1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
          (by linarith [hm.1.1]) (hball_re w hw_ball).2.le
        rw [← P.botEdge_eq_slabEdge hgen τ₂, ← P.topEdge_eq_slabEdge hgen τ₂] at hle
        rcases hw with (⟨_, h2⟩ | ⟨_, h2⟩) | ⟨_, h2⟩
        · change w.re < z.re at h2; linarith [hm.1.1]
        · change P.edgeY eT₂ w.re < w.im at h2; linarith [hle, hm.2]
        · change w.im < P.edgeY eB₂ w.re at h2; linarith [hle, hm.2]
      · by_cases h2 : e = eT₂
        · subst h2
          have hm := (P.mem_edgeSet_iff_eq_edgeY hgen eT₂ w).mp hwe
          have h2_lt : τ₂.1.2.1 < (P.slabEdges τ₂.1.1).card - 1 := τ₂.1.2.2
          have hle := P.slabEdge_mono_Icc hgen τ₂.1.1
            (show (⟨τ₂.1.2.1, by omega⟩ : Fin (P.slabEdges τ₂.1.1).card) ≤
              ⟨τ₂.1.2.1 + 1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
            (by linarith [hm.1.1]) (hball_re w hw_ball).2.le
          rw [← P.botEdge_eq_slabEdge hgen τ₂, ← P.topEdge_eq_slabEdge hgen τ₂] at hle
          rcases hw with (⟨_, h2⟩ | ⟨_, h2⟩) | ⟨_, h2⟩
          · change w.re < z.re at h2; linarith [hm.1.1]
          · change P.edgeY eT₂ w.re < w.im at h2; linarith [hle, hm.2]
          · change w.im < P.edgeY eB₂ w.re at h2; linarith [hle, hm.2]
        · exact Set.disjoint_left.mp (hr₁_avoid e h1 h2)
            (Metric.ball_subset_ball hr_le_r1 hw_ball) hwe
    have hw_seed : ∃ w ∈ W_out, w ∈ P.interiorFreeSpace := by
      let w : ℂ := ⟨z.re - r / 2, z.im⟩
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Complex.dist_eq]
        have hnorm := Complex.norm_le_abs_re_add_abs_im (w - z)
        have h1 : |(w - z).re| = r / 2 := by
          rw [Complex.sub_re]; dsimp only [w]
          rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
        have h2 : |(w - z).im| = 0 := by rw [Complex.sub_im]; dsimp only [w]; simp
        linarith
      have hw_open : w ∈ P.openTrap hgen τ₁ := by
        have h1 := hr₂_sub (Metric.ball_subset_ball hr_le_r2 hw_ball)
        exact (P.mem_openTrap_iff hgen τ₁ w).mpr
          ⟨(hball_re w hw_ball).1, by dsimp only [w]; linarith, h1.1, h1.2⟩
      exact ⟨w, Or.inl (Or.inl ⟨hw_ball, by change z.re - r / 2 < z.re; linarith⟩),
        P.openTrap_subset_interiorFreeSpace hgen τ₁ hw_open⟩
    obtain ⟨w_s, hw_sW, hw_sI⟩ := hw_seed
    have hWout_sub : W_out ⊆ P.interiorFreeSpace :=
      P.subset_interiorFreeSpace_of_preconnected_disjoint hWout_conn hWout_disj hw_sW hw_sI
    have hzbd : z ∈ P.boundary := P.boundary_eq_iUnion_edgeSet ▸ Set.mem_iUnion.mpr ⟨eB₂, hz_B2⟩
    refine not_subset_freeSpace_of_open_mem_boundary P Metric.isOpen_ball
      (Metric.mem_ball_self hr_pos) hzbd fun w hw ↦ ?_
    by_cases h1 : w ∈ W_out
    · exact P.interiorFreeSpace_subset_freeSpace (hWout_sub h1)
    · have hw_re_ge : z.re ≤ w.re := by
        by_contra hlt; push Not at hlt; exact h1 (Or.inl (Or.inl ⟨hw, hlt⟩))
      have hw_im_le : w.im ≤ P.edgeY eT₂ w.re := by
        by_contra hgt; push Not at hgt; exact h1 (Or.inl (Or.inr ⟨hw, hgt⟩))
      have hw_im_ge : P.edgeY eB₂ w.re ≤ w.im := by
        by_contra hlt; push Not at hlt; exact h1 (Or.inr ⟨hw, hlt⟩)
      rcases eq_or_lt_of_le hw_re_ge with hreq | hgt_re
      · have him_eq : w.im = z.im := by
          rw [← hreq, hz_re2] at hw_im_le hw_im_ge
          rw [← P.yBotLeft_eq, hB2] at hw_im_ge
          rw [← P.yTopLeft_eq, hT2] at hw_im_le
          linarith
        have : w = z := Complex.ext hreq.symm him_eq
        rw [this]; exact boundary_subset_freeSpace P hzbd
      · rcases eq_or_lt_of_le hw_im_ge with hbe | hblt
        · exact boundary_subset_freeSpace P (P.boundary_eq_iUnion_edgeSet ▸
            Set.mem_iUnion.mpr ⟨eB₂, P.mem_edgeSet_of_slabEdge hgen
              (P.botEdge_mem_slabEdges hgen τ₂) (by linarith) (hball_re w hw).2.le hbe.symm⟩)
        · rcases eq_or_lt_of_le hw_im_le with hte | htlt
          · exact boundary_subset_freeSpace P (P.boundary_eq_iUnion_edgeSet ▸
              Set.mem_iUnion.mpr ⟨eT₂, P.mem_edgeSet_of_slabEdge hgen
                (P.topEdge_mem_slabEdges hgen τ₂) (by linarith) (hball_re w hw).2.le hte⟩)
          · exact P.interiorFreeSpace_subset_freeSpace (P.openTrap_subset_interiorFreeSpace hgen τ₂
              ((P.mem_openTrap_iff hgen τ₂ w).mpr ⟨by linarith, (hball_re w hw).2, hblt, htlt⟩))
private lemma cross_bot_top_false (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {z : ℂ} {τ₁ τ₂ : P.ActiveTrap hgen} (hsucc : τ₁.1.1.1 + 1 = τ₂.1.1.1)
    (hz₁ : z ∈ P.closedTrap hgen τ₁) (hz₂ : z ∈ P.closedTrap hgen τ₂)
    (hB1 : P.yBotRight hgen τ₁ = z.im) (hT2 : P.yTopLeft hgen τ₂ = z.im)
    (hT1_gt : z.im < P.yTopRight hgen τ₁) (hB2_lt : P.yBotLeft hgen τ₂ < z.im) : False := by
    obtain ⟨hz₁', hz₂', hx0, hz_re, hz_re2⟩ := closedTrap_succ_re P hgen hsucc hz₁ hz₂
    set s₁ := τ₁.1.1; set s₂ := τ₂.1.1
    set eB₁ := P.botEdge hgen τ₁; set eT₁ := P.topEdge hgen τ₁
    set eB₂ := P.botEdge hgen τ₂; set eT₂ := P.topEdge hgen τ₂
    have hre_end_e : ∀ e v : P.VertIdx, z = P.vert v → z ∈ P.edgeSet e →
        z.re = P.edgeXMin e ∨ z.re = P.edgeXMax e := fun _ _ hv he ↦
      re_eq_edgeXMin_or_edgeXMax P hv he
    have hz_B1 : z ∈ P.edgeSet eB₁ := P.mem_edgeSet_of_slabEdge hgen
      (P.botEdge_mem_slabEdges hgen τ₁) hz₁'.1 hz₁'.2.1
      (by rw [hz_re, ← P.yBotRight_eq]; exact hB1.symm)
    have hz_T2 : z ∈ P.edgeSet eT₂ := P.mem_edgeSet_of_slabEdge hgen
      (P.topEdge_mem_slabEdges hgen τ₂) hz₂'.1 hz₂'.2.1
      (by rw [hz_re2, ← P.yTopLeft_eq]; exact hT2.symm)
    have honly : ∀ e : P.VertIdx, z ∈ P.edgeSet e → e = eB₁ ∨ e = eT₂ := by
      intro e he
      by_cases heq : eB₁ = eT₂
      · by_cases hee : e = eB₁
        · exact Or.inl hee
        · exfalso
          obtain ⟨v, hv⟩ := P.exists_vert_of_mem_edgeSet_inter hee he hz_B1
          have hc1 := (P.edgeCrossesSlab_iff s₁ eB₁).mp
            ((P.mem_slabEdges_iff s₁ eB₁).mp (P.botEdge_mem_slabEdges hgen τ₁))
          have hc2 := (P.edgeCrossesSlab_iff s₂ eT₂).mp
            ((P.mem_slabEdges_iff s₂ eT₂).mp (P.topEdge_mem_slabEdges hgen τ₂))
          rcases hre_end_e eB₁ v hv hz_B1 with h | h
          · linarith [P.slabLeft_lt_slabRight s₁, hc1.1]
          · rw [heq] at h; linarith [P.slabLeft_lt_slabRight s₂, hc2.2]
      · rcases P.at_most_two_edges_through_point hz_B1 hz_T2 he with h | h | h
        · exact (heq h).elim
        · exact Or.inl h.symm
        · exact Or.inr h.symm
    obtain ⟨r₁, hr₁, hr₁_avoid⟩ := P.exists_ball_avoid_other_edges eB₁ eT₂ honly
    let f : ℝ → ℝ := fun x ↦ if x ≤ z.re then P.edgeY eB₁ x else P.edgeY eT₂ x
    let η : ℝ := min (r₁ / 4) (min ((P.yTopRight hgen τ₁ - z.im) / 2) ((z.im -
      P.yBotLeft hgen τ₂) / 2))
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    have hη_le_r1 : η ≤ r₁ / 4 := min_le_left _ _
    have hη_top : z.im + η < P.edgeY eT₁ z.re := by
      rw [hz_re, ← P.yTopRight_eq]
      have : η ≤ (P.yTopRight hgen τ₁ - z.im) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hη_bot : P.edgeY eB₂ z.re < z.im - η := by
      rw [hz_re2, ← P.yBotLeft_eq]
      have : η ≤ (z.im - P.yBotLeft hgen τ₂) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have ho_x : IsOpen {x : ℝ | |P.edgeY eB₁ x - z.im| < η / 2 ∧ |P.edgeY eT₂ x - z.im| < η / 2 ∧
        z.im + η < P.edgeY eT₁ x ∧ P.edgeY eB₂ x < z.im - η} :=
      (isOpen_lt (continuous_abs.comp ((P.continuous_edgeY eB₁).sub continuous_const))
          continuous_const).inter
        ((isOpen_lt (continuous_abs.comp ((P.continuous_edgeY eT₂).sub continuous_const))
            continuous_const).inter
          ((isOpen_lt continuous_const (P.continuous_edgeY eT₁)).inter
            (isOpen_lt (P.continuous_edgeY eB₂) continuous_const)))
    obtain ⟨δ₁, hδ₁, hsub_x⟩ := Metric.isOpen_iff.mp ho_x z.re
      ⟨by rw [hz_re, ← P.yBotRight_eq, hB1]; simp [hη_pos],
        by rw [hz_re2, ← P.yTopLeft_eq, hT2]; simp [hη_pos], hη_top, hη_bot⟩
    let δ : ℝ := min (min (δ₁ / 2) (r₁ / 4))
      (min (P.slabRight s₁ - P.slabLeft s₁) (P.slabRight s₂ - P.slabLeft s₂))
    have hδ_pos : 0 < δ := by
      have := P.slabLeft_lt_slabRight s₁; have := P.slabLeft_lt_slabRight s₂
      dsimp only [δ]; positivity
    have hδ_lt_δ₁ : δ < δ₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hδ_le_r1 : δ ≤ r₁ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le_s1 : δ ≤ P.slabRight s₁ - P.slabLeft s₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_s2 : δ ≤ P.slabRight s₂ - P.slabLeft s₂ :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hbox_ball : ∀ w : ℂ, |w.re - z.re| < δ → |w.im - z.im| < η → w ∈ Metric.ball z r₁ := by
      intro w h1 h2
      rw [Metric.mem_ball, Complex.dist_eq]
      have := Complex.norm_le_abs_re_add_abs_im (w - z)
      rw [Complex.sub_re, Complex.sub_im] at this; linarith
    have he_side : ∀ w : ℂ, w ∈ P.edgeSet eB₁ → w.im = f w.re := by
      intro w hw
      have hm := (P.mem_edgeSet_iff_eq_edgeY hgen eB₁ w).mp hw
      dsimp only [f]
      by_cases hle : w.re ≤ z.re
      · simp [hle, hm.2]
      · push Not at hle
        by_cases heq : eB₁ = eT₂
        · simp [not_le.mpr hle, ← heq, hm.2]
        · exfalso
          obtain ⟨v, hv⟩ := P.exists_vert_of_mem_edgeSet_inter heq hz_B1 hz_T2
          have hc1 := (P.edgeCrossesSlab_iff s₁ eB₁).mp
            ((P.mem_slabEdges_iff s₁ eB₁).mp (P.botEdge_mem_slabEdges hgen τ₁))
          rcases hre_end_e eB₁ v hv hz_B1 with h | h
          · linarith [P.slabLeft_lt_slabRight s₁, hc1.1]
          · linarith [hm.1.2]
    have he_side2 : ∀ w : ℂ, w ∈ P.edgeSet eT₂ → w.im = f w.re := by
      intro w hw
      have hm := (P.mem_edgeSet_iff_eq_edgeY hgen eT₂ w).mp hw
      dsimp only [f]
      by_cases hle : w.re ≤ z.re
      · by_cases heq : eB₁ = eT₂
        · simp [hle, heq, hm.2]
        · rcases eq_or_lt_of_le hle with hreq | hlt
          · simp only [hle, ↓reduceIte]
            rw [hm.2, hreq]
            have h1 : P.edgeY eT₂ z.re = z.im := by rw [hz_re2, ← P.yTopLeft_eq]; exact hT2
            have h2 : P.edgeY eB₁ z.re = z.im := by rw [hz_re, ← P.yBotRight_eq]; exact hB1
            rw [h1, h2]
          · exfalso
            obtain ⟨v, hv⟩ := P.exists_vert_of_mem_edgeSet_inter heq hz_B1 hz_T2
            have hc2 := (P.edgeCrossesSlab_iff s₂ eT₂).mp
              ((P.mem_slabEdges_iff s₂ eT₂).mp (P.topEdge_mem_slabEdges hgen τ₂))
            rcases hre_end_e eT₂ v hv hz_T2 with h | h
            · linarith [hm.1.1]
            · linarith [P.slabLeft_lt_slabRight s₂, hc2.2]
      · simp [hle, hm.2]
    let w₁ : ℂ := ⟨z.re - δ / 2, z.im + 3 * η / 4⟩
    let w₂ : ℂ := ⟨z.re + δ / 2, z.im - 3 * η / 4⟩
    have hw₁_x := hsub_x (show w₁.re ∈ Metric.ball z.re δ₁ from Metric.mem_ball.mpr (by
      rw [Real.dist_eq]; dsimp only [w₁]
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith))
    have hw₂_x := hsub_x (show w₂.re ∈ Metric.ball z.re δ₁ from Metric.mem_ball.mpr (by
      rw [Real.dist_eq]; dsimp only [w₂]
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith))
    refine false_of_bisecting_curve P (P.boundary_eq_iUnion_edgeSet ▸ Set.mem_iUnion.mpr ⟨eB₁,
      hz_B1⟩)
      hδ_pos hη_pos (f := f) ?_ ?_ ?_ ?_ (w₁ := w₁) (w₂ := w₂) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := hsub_x (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hx.trans hδ_lt_δ₁))
      dsimp only [f]; split_ifs
      · exact hx'.1
      · exact hx'.2.1
    · intro w h1 h2 heq
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion]
      dsimp only [f] at heq
      split_ifs at heq with hle
      · exact ⟨eB₁, P.mem_edgeSet_of_slabEdge hgen (P.botEdge_mem_slabEdges hgen τ₁)
          (by linarith [(abs_lt.mp h1).1]) (by linarith) heq⟩
      · exact ⟨eT₂, P.mem_edgeSet_of_slabEdge hgen (P.topEdge_mem_slabEdges hgen τ₂)
          (by linarith) (by linarith [(abs_lt.mp h1).2]) heq⟩
    · intro w h1 h2 hgt hbd
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hwe⟩ := hbd
      by_cases h1e : e = eB₁
      · subst h1e; linarith [he_side w hwe]
      · by_cases h2e : e = eT₂
        · subst h2e; linarith [he_side2 w hwe]
        · exact Set.disjoint_left.mp (hr₁_avoid e h1e h2e) (hbox_ball w h1 h2) hwe
    · intro w h1 h2 hlt hbd
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hwe⟩ := hbd
      by_cases h1e : e = eB₁
      · subst h1e; linarith [he_side w hwe]
      · by_cases h2e : e = eT₂
        · subst h2e; linarith [he_side2 w hwe]
        · exact Set.disjoint_left.mp (hr₁_avoid e h1e h2e) (hbox_ball w h1 h2) hwe
    · refine ⟨by dsimp only [w₁]; rw [sub_sub_cancel_left, abs_neg,
      abs_of_pos (by positivity)]; linarith,
        by dsimp only [w₁]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith, ?_⟩
      have hle1 : w₁.re ≤ z.re := by dsimp only [w₁]; linarith
      dsimp only [f]; simp only [hle1, ↓reduceIte]
      have h1 := (abs_lt.mp hw₁_x.1).2
      dsimp only [w₁] at h1 ⊢; linarith
    · exact P.openTrap_subset_interiorFreeSpace hgen τ₁ ((P.mem_openTrap_iff hgen τ₁ w₁).mpr
        ⟨by dsimp only [w₁]; linarith, by dsimp only [w₁]; linarith,
          by have h1 := (abs_lt.mp hw₁_x.1).2; dsimp only [w₁] at h1 ⊢; linarith,
          by have h2 := hw₁_x.2.2.1; dsimp only [w₁] at h2 ⊢; linarith⟩)
    · refine ⟨by dsimp only [w₂]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith,
        by dsimp only [w₂]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith,
          ?_⟩
      have hnot2 : ¬ w₂.re ≤ z.re := by dsimp only [w₂]; linarith
      dsimp only [f]; simp only [hnot2, ↓reduceIte]
      have h1 := (abs_lt.mp hw₂_x.2.1).1
      dsimp only [w₂] at h1 ⊢; linarith
    · exact P.openTrap_subset_interiorFreeSpace hgen τ₂ ((P.mem_openTrap_iff hgen τ₂ w₂).mpr
        ⟨by dsimp only [w₂]; linarith, by dsimp only [w₂]; linarith,
          by have h2 := hw₂_x.2.2.2; dsimp only [w₂] at h2 ⊢; linarith,
          by have h1 := (abs_lt.mp hw₂_x.2.1).1; dsimp only [w₂] at h1 ⊢; linarith⟩)
private lemma cross_top_bot_false (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {z : ℂ} {τ₁ τ₂ : P.ActiveTrap hgen} (hsucc : τ₁.1.1.1 + 1 = τ₂.1.1.1)
    (hz₁ : z ∈ P.closedTrap hgen τ₁) (hz₂ : z ∈ P.closedTrap hgen τ₂)
    (hB2 : P.yBotLeft hgen τ₂ = z.im) (hT1 : P.yTopRight hgen τ₁ = z.im)
    (hB1_lt : P.yBotRight hgen τ₁ < z.im) (hT2_gt : z.im < P.yTopLeft hgen τ₂) : False := by
    obtain ⟨hz₁', hz₂', hx0, hz_re, hz_re2⟩ := closedTrap_succ_re P hgen hsucc hz₁ hz₂
    set s₁ := τ₁.1.1; set s₂ := τ₂.1.1
    set eB₁ := P.botEdge hgen τ₁; set eT₁ := P.topEdge hgen τ₁
    set eB₂ := P.botEdge hgen τ₂; set eT₂ := P.topEdge hgen τ₂
    have hre_end_e : ∀ e v : P.VertIdx, z = P.vert v → z ∈ P.edgeSet e →
        z.re = P.edgeXMin e ∨ z.re = P.edgeXMax e := fun _ _ hv he ↦
      re_eq_edgeXMin_or_edgeXMax P hv he
    have hz_T1 : z ∈ P.edgeSet eT₁ := P.mem_edgeSet_of_slabEdge hgen
      (P.topEdge_mem_slabEdges hgen τ₁) hz₁'.1 hz₁'.2.1
      (by rw [hz_re, ← P.yTopRight_eq]; exact hT1.symm)
    have hz_B2 : z ∈ P.edgeSet eB₂ := P.mem_edgeSet_of_slabEdge hgen
      (P.botEdge_mem_slabEdges hgen τ₂) hz₂'.1 hz₂'.2.1
      (by rw [hz_re2, ← P.yBotLeft_eq]; exact hB2.symm)
    have honly : ∀ e : P.VertIdx, z ∈ P.edgeSet e → e = eT₁ ∨ e = eB₂ := by
      intro e he
      by_cases heq : eT₁ = eB₂
      · by_cases hee : e = eT₁
        · exact Or.inl hee
        · exfalso
          obtain ⟨v, hv⟩ := P.exists_vert_of_mem_edgeSet_inter hee he hz_T1
          have hc1 := (P.edgeCrossesSlab_iff s₁ eT₁).mp
            ((P.mem_slabEdges_iff s₁ eT₁).mp (P.topEdge_mem_slabEdges hgen τ₁))
          have hc2 := (P.edgeCrossesSlab_iff s₂ eB₂).mp
            ((P.mem_slabEdges_iff s₂ eB₂).mp (P.botEdge_mem_slabEdges hgen τ₂))
          rcases hre_end_e eT₁ v hv hz_T1 with h | h
          · linarith [P.slabLeft_lt_slabRight s₁, hc1.1]
          · rw [heq] at h; linarith [P.slabLeft_lt_slabRight s₂, hc2.2]
      · rcases P.at_most_two_edges_through_point hz_T1 hz_B2 he with h | h | h
        · exact (heq h).elim
        · exact Or.inl h.symm
        · exact Or.inr h.symm
    obtain ⟨r₁, hr₁, hr₁_avoid⟩ := P.exists_ball_avoid_other_edges eT₁ eB₂ honly
    let f : ℝ → ℝ := fun x ↦ if x ≤ z.re then P.edgeY eT₁ x else P.edgeY eB₂ x
    let η : ℝ := min (r₁ / 4) (min ((P.yTopLeft hgen τ₂ - z.im) / 2) ((z.im -
      P.yBotRight hgen τ₁) / 2))
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    have hη_le_r1 : η ≤ r₁ / 4 := min_le_left _ _
    have hη_top : z.im + η < P.edgeY eT₂ z.re := by
      rw [hz_re2, ← P.yTopLeft_eq]
      have : η ≤ (P.yTopLeft hgen τ₂ - z.im) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hη_bot : P.edgeY eB₁ z.re < z.im - η := by
      rw [hz_re, ← P.yBotRight_eq]
      have : η ≤ (z.im - P.yBotRight hgen τ₁) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have ho_x : IsOpen {x : ℝ | |P.edgeY eT₁ x - z.im| < η / 2 ∧ |P.edgeY eB₂ x - z.im| < η / 2 ∧
        z.im + η < P.edgeY eT₂ x ∧ P.edgeY eB₁ x < z.im - η} :=
      (isOpen_lt (continuous_abs.comp ((P.continuous_edgeY eT₁).sub continuous_const))
          continuous_const).inter
        ((isOpen_lt (continuous_abs.comp ((P.continuous_edgeY eB₂).sub continuous_const))
            continuous_const).inter
          ((isOpen_lt continuous_const (P.continuous_edgeY eT₂)).inter
            (isOpen_lt (P.continuous_edgeY eB₁) continuous_const)))
    obtain ⟨δ₁, hδ₁, hsub_x⟩ := Metric.isOpen_iff.mp ho_x z.re
      ⟨by rw [hz_re, ← P.yTopRight_eq, hT1]; simp [hη_pos],
        by rw [hz_re2, ← P.yBotLeft_eq, hB2]; simp [hη_pos], hη_top, hη_bot⟩
    let δ : ℝ := min (min (δ₁ / 2) (r₁ / 4))
      (min (P.slabRight s₁ - P.slabLeft s₁) (P.slabRight s₂ - P.slabLeft s₂))
    have hδ_pos : 0 < δ := by
      have := P.slabLeft_lt_slabRight s₁; have := P.slabLeft_lt_slabRight s₂
      dsimp only [δ]; positivity
    have hδ_lt_δ₁ : δ < δ₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hδ_le_r1 : δ ≤ r₁ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le_s1 : δ ≤ P.slabRight s₁ - P.slabLeft s₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_s2 : δ ≤ P.slabRight s₂ - P.slabLeft s₂ :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hbox_ball : ∀ w : ℂ, |w.re - z.re| < δ → |w.im - z.im| < η → w ∈ Metric.ball z r₁ := by
      intro w h1 h2
      rw [Metric.mem_ball, Complex.dist_eq]
      have := Complex.norm_le_abs_re_add_abs_im (w - z)
      rw [Complex.sub_re, Complex.sub_im] at this; linarith
    have he_side : ∀ w : ℂ, w ∈ P.edgeSet eT₁ → w.im = f w.re := by
      intro w hw
      have hm := (P.mem_edgeSet_iff_eq_edgeY hgen eT₁ w).mp hw
      dsimp only [f]
      by_cases hle : w.re ≤ z.re
      · simp [hle, hm.2]
      · push Not at hle
        by_cases heq : eT₁ = eB₂
        · simp [not_le.mpr hle, ← heq, hm.2]
        · exfalso
          obtain ⟨v, hv⟩ := P.exists_vert_of_mem_edgeSet_inter heq hz_T1 hz_B2
          have hc1 := (P.edgeCrossesSlab_iff s₁ eT₁).mp
            ((P.mem_slabEdges_iff s₁ eT₁).mp (P.topEdge_mem_slabEdges hgen τ₁))
          rcases hre_end_e eT₁ v hv hz_T1 with h | h
          · linarith [P.slabLeft_lt_slabRight s₁, hc1.1]
          · linarith [hm.1.2]
    have he_side2 : ∀ w : ℂ, w ∈ P.edgeSet eB₂ → w.im = f w.re := by
      intro w hw
      have hm := (P.mem_edgeSet_iff_eq_edgeY hgen eB₂ w).mp hw
      dsimp only [f]
      by_cases hle : w.re ≤ z.re
      · by_cases heq : eT₁ = eB₂
        · simp [hle, heq, hm.2]
        · rcases eq_or_lt_of_le hle with hreq | hlt
          · simp only [hle, ↓reduceIte]
            rw [hm.2, hreq]
            have h1 : P.edgeY eB₂ z.re = z.im := by rw [hz_re2, ← P.yBotLeft_eq]; exact hB2
            have h2 : P.edgeY eT₁ z.re = z.im := by rw [hz_re, ← P.yTopRight_eq]; exact hT1
            rw [h1, h2]
          · exfalso
            obtain ⟨v, hv⟩ := P.exists_vert_of_mem_edgeSet_inter heq hz_T1 hz_B2
            have hc2 := (P.edgeCrossesSlab_iff s₂ eB₂).mp
              ((P.mem_slabEdges_iff s₂ eB₂).mp (P.botEdge_mem_slabEdges hgen τ₂))
            rcases hre_end_e eB₂ v hv hz_B2 with h | h
            · linarith [hm.1.1]
            · linarith [P.slabLeft_lt_slabRight s₂, hc2.2]
      · simp [hle, hm.2]
    let w₁ : ℂ := ⟨z.re + δ / 2, z.im + 3 * η / 4⟩
    let w₂ : ℂ := ⟨z.re - δ / 2, z.im - 3 * η / 4⟩
    have hw₁_x := hsub_x (show w₁.re ∈ Metric.ball z.re δ₁ from Metric.mem_ball.mpr (by
      rw [Real.dist_eq]; dsimp only [w₁]
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith))
    have hw₂_x := hsub_x (show w₂.re ∈ Metric.ball z.re δ₁ from Metric.mem_ball.mpr (by
      rw [Real.dist_eq]; dsimp only [w₂]
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith))
    refine false_of_bisecting_curve P (P.boundary_eq_iUnion_edgeSet ▸ Set.mem_iUnion.mpr ⟨eT₁,
      hz_T1⟩)
      hδ_pos hη_pos (f := f) ?_ ?_ ?_ ?_ (w₁ := w₁) (w₂ := w₂) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := hsub_x (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hx.trans hδ_lt_δ₁))
      dsimp only [f]; split_ifs
      · exact hx'.1
      · exact hx'.2.1
    · intro w h1 h2 heq
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion]
      dsimp only [f] at heq
      split_ifs at heq with hle
      · exact ⟨eT₁, P.mem_edgeSet_of_slabEdge hgen (P.topEdge_mem_slabEdges hgen τ₁)
          (by linarith [(abs_lt.mp h1).1]) (by linarith) heq⟩
      · exact ⟨eB₂, P.mem_edgeSet_of_slabEdge hgen (P.botEdge_mem_slabEdges hgen τ₂)
          (by linarith) (by linarith [(abs_lt.mp h1).2]) heq⟩
    · intro w h1 h2 hgt hbd
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hwe⟩ := hbd
      by_cases h1e : e = eT₁
      · subst h1e; linarith [he_side w hwe]
      · by_cases h2e : e = eB₂
        · subst h2e; linarith [he_side2 w hwe]
        · exact Set.disjoint_left.mp (hr₁_avoid e h1e h2e) (hbox_ball w h1 h2) hwe
    · intro w h1 h2 hlt hbd
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hwe⟩ := hbd
      by_cases h1e : e = eT₁
      · subst h1e; linarith [he_side w hwe]
      · by_cases h2e : e = eB₂
        · subst h2e; linarith [he_side2 w hwe]
        · exact Set.disjoint_left.mp (hr₁_avoid e h1e h2e) (hbox_ball w h1 h2) hwe
    · refine ⟨by dsimp only [w₁]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith,
        by dsimp only [w₁]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith, ?_⟩
      have hnot1 : ¬ w₁.re ≤ z.re := by dsimp only [w₁]; linarith
      dsimp only [f]; simp only [hnot1, ↓reduceIte]
      have h1 := (abs_lt.mp hw₁_x.2.1).2
      dsimp only [w₁] at h1 ⊢; linarith
    · exact P.openTrap_subset_interiorFreeSpace hgen τ₂ ((P.mem_openTrap_iff hgen τ₂ w₁).mpr
        ⟨by dsimp only [w₁]; linarith, by dsimp only [w₁]; linarith,
          by have h1 := (abs_lt.mp hw₁_x.2.1).2; dsimp only [w₁] at h1 ⊢; linarith,
          by have h2 := hw₁_x.2.2.1; dsimp only [w₁] at h2 ⊢; linarith⟩)
    · refine ⟨by dsimp only [w₂]; rw [sub_sub_cancel_left, abs_neg,
      abs_of_pos (by positivity)]; linarith,
        by dsimp only [w₂]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith,
          ?_⟩
      have hle2 : w₂.re ≤ z.re := by dsimp only [w₂]; linarith
      dsimp only [f]; simp only [hle2, ↓reduceIte]
      have h1 := (abs_lt.mp hw₂_x.1).1
      dsimp only [w₂] at h1 ⊢; linarith
    · exact P.openTrap_subset_interiorFreeSpace hgen τ₁ ((P.mem_openTrap_iff hgen τ₁ w₂).mpr
        ⟨by dsimp only [w₂]; linarith, by dsimp only [w₂]; linarith,
          by have h2 := hw₂_x.2.2.2; dsimp only [w₂] at h2 ⊢; linarith,
          by have h1 := (abs_lt.mp hw₂_x.1).1; dsimp only [w₂] at h1 ⊢; linarith⟩)

/-- **Lemma 3 (`starTraps_diff_slab_adj`)**: If active trapezoids `τ₁, τ₂` in consecutive slabs
`τ₁.1.1.1 + 1 = τ₂.1.1.1` share a point `z` in their closures, then `P.trapRightAdj hgen τ₁ τ₂`. -/
theorem PolygonalDomain.starTraps_diff_slab_adj (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {z : ℂ} {τ₁ τ₂ : P.ActiveTrap hgen} (hsucc : τ₁.1.1.1 + 1 = τ₂.1.1.1)
    (hz₁ : z ∈ P.closedTrap hgen τ₁) (hz₂ : z ∈ P.closedTrap hgen τ₂) :
    P.trapRightAdj hgen τ₁ τ₂ := by
  by_contra hnot
  have hz₁' := (P.mem_closedTrap_iff hgen τ₁ z).mp hz₁
  have hz₂' := (P.mem_closedTrap_iff hgen τ₂ z).mp hz₂
  have hx0 : P.slabRight τ₁.1.1 = P.slabLeft τ₂.1.1 := P.slabRight_eq_slabLeft_succ hsucc
  have hz_re : z.re = P.slabRight τ₁.1.1 := le_antisymm hz₁'.2.1 (hx0 ▸ hz₂'.1)
  have hz_re2 : z.re = P.slabLeft τ₂.1.1 := hz_re.trans hx0
  have hb₁ : P.yBotRight hgen τ₁ ≤ z.im := by rw [P.yBotRight_eq, ← hz_re]; exact hz₁'.2.2.1
  have ht₁ : z.im ≤ P.yTopRight hgen τ₁ := by rw [P.yTopRight_eq, ← hz_re]; exact hz₁'.2.2.2
  have hb₂ : P.yBotLeft hgen τ₂ ≤ z.im := by rw [P.yBotLeft_eq, ← hz_re2]; exact hz₂'.2.2.1
  have ht₂ : z.im ≤ P.yTopLeft hgen τ₂ := by rw [P.yTopLeft_eq, ← hz_re2]; exact hz₂'.2.2.2
  have hle_min : min (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂) ≤
      max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) := by
    by_contra hlt; push Not at hlt
    exact hnot ((P.trapRightAdj_iff hgen τ₁ τ₂).mpr ⟨hsucc, hlt⟩)
  have hmax_eq : max (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) = z.im :=
    le_antisymm (max_le hb₁ hb₂) ((le_min ht₁ ht₂).trans hle_min)
  have hmin_eq : min (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂) = z.im :=
    le_antisymm (hle_min.trans (max_le hb₁ hb₂)) (le_min ht₁ ht₂)
  have hbot_eq : P.yBotRight hgen τ₁ = z.im ∨ P.yBotLeft hgen τ₂ = z.im := by
    rcases max_choice (P.yBotRight hgen τ₁) (P.yBotLeft hgen τ₂) with h | h
    · left; linarith
    · right; linarith
  have htop_eq : P.yTopRight hgen τ₁ = z.im ∨ P.yTopLeft hgen τ₂ = z.im := by
    rcases min_choice (P.yTopRight hgen τ₁) (P.yTopLeft hgen τ₂) with h | h
    · left; linarith
    · right; linarith
  rcases hbot_eq with hB1 | hB2 <;> rcases htop_eq with hT1 | hT2
  · exact wedge_left_false P hgen hsucc hz₁ hz₂ hB1 hT1
  · by_cases hT1' : P.yTopRight hgen τ₁ = z.im
    · exact wedge_left_false P hgen hsucc hz₁ hz₂ hB1 hT1'
    by_cases hB2' : P.yBotLeft hgen τ₂ = z.im
    · exact wedge_right_false P hgen hsucc hz₁ hz₂ hB2' hT2
    exact cross_bot_top_false P hgen hsucc hz₁ hz₂ hB1 hT2
      (lt_of_le_of_ne ht₁ (Ne.symm hT1')) (lt_of_le_of_ne hb₂ hB2')
  · by_cases hB1' : P.yBotRight hgen τ₁ = z.im
    · exact wedge_left_false P hgen hsucc hz₁ hz₂ hB1' hT1
    by_cases hT2' : P.yTopLeft hgen τ₂ = z.im
    · exact wedge_right_false P hgen hsucc hz₁ hz₂ hB2 hT2'
    exact cross_top_bot_false P hgen hsucc hz₁ hz₂ hB2 hT1
      (lt_of_le_of_ne hb₁ hB1') (lt_of_le_of_ne ht₂ (Ne.symm hT2'))
  · exact wedge_right_false P hgen hsucc hz₁ hz₂ hB2 hT2

end AdjacentSlabStar

end Papers.arxiv_2103_05931
