module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.AreaAlgorithm

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Characterization of Minimum-Area Inscribed Convex Polygons

Complete combinatorial characterization of the cyclic vertex-status sequences
$s \in \{U, N\}^n$ ($n \ge 5$) realized by a unique minimum-area convex polygon inscribed in
some strictly positively convex $n$-gon $C$, formalizing Subsection 2.2
(``, Theorem ``) of Ködmön and Lángi
(`arXiv:2101.03061`).

## Main declarations

* `hull_eq_of_cyclicSeq_eq`: a vertex-only inscribed polygon is determined by `cyclicSeq C Q`.
* `IsInscribedIn.noConsecUnused_of_vertexSet_subset`: no consecutive `.unused` entries.
* `IsMinAreaInscribed.vertexSet_subset_of_unique_hull`: uniqueness implies vertex-only.
* `IsMinAreaInscribed.noConsecUnused_and_noThreeConsecUsed_of_unique_hull`: forward direction.
* `exists_unique_minAreaInscribed_of_noConsecUnused_noThreeConsecUsed`: reverse direction.
* `thm_area_combin`: full equivalence `` for all $n \ge 5$.

## Source correspondence

* `arxiv_re_revised.tex`, Subsection 2.2
  (``, lines 193–227):
  - Line 195 remark: `hull_eq_of_cyclicSeq_eq`.
  - Line 197 necessity: `IsInscribedIn.noConsecUnused_of_vertexSet_subset`,
    `IsMinAreaInscribed.vertexSet_subset_of_unique_hull`,
    `IsMinAreaInscribed.noConsecUnused_and_noThreeConsecUsed_of_unique_hull`.
  - ``: `thm_area_combin`,
    `exists_unique_minAreaInscribed_of_noConsecUnused_noThreeConsecUsed`.

## Formalization notes

None.
-/

public section

open Module Set Polygon
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2101_03061

/-! ### Section 1: Cyclic-Rotation Helpers and Forward Direction -/

section ForwardDirection

private lemma finRotate_ne_self_of_two_le_comb {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    finRotate n i ≠ i := by
  have : NeZero n := ⟨by omega⟩; simpa only [finRotate_apply] using TauCeti.add_one_ne_self hn i

private lemma finRotate_val_eq_comb {n : ℕ} [NeZero n] (x : Fin n) :
    (finRotate n x).val = (x.val + 1) % n := by
  by_cases h : x.val + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [show x = Fin.last m from Fin.ext (by have := x.isLt; simp; omega), finRotate_last]; simp

private lemma val_iterate_finRotate_comb {n : ℕ} [NeZero n] (t : ℕ) (i : Fin n) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', finRotate_val_eq_comb, ih, Nat.mod_add_mod, add_assoc]

private lemma finRotate_val_add_one {n : ℕ} [NeZero n] {a : ℕ} (ha : a + 1 < n) :
    finRotate n ⟨a, by omega⟩ = ⟨a + 1, ha⟩ :=
  Fin.ext (by rw [finRotate_val_eq_comb]; dsimp; rw [Nat.mod_eq_of_lt ha])

private lemma cyclicSeq_iterate_rotate_right_comb {P : Type*} {n m : ℕ} (t : ℕ)
    (C : Polygon P n) (Q : Polygon P m) (i : Fin n) :
    cyclicSeq (Polygon.rotate^[t] C) Q i = cyclicSeq C Q ((finRotate n)^[t] i) := by
  induction t generalizing C with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, cyclicSeq_rotate_right, Function.iterate_succ_apply']

/-- If two vertex-only polygons `Q₁, Q₂` in `C` have the same cyclic sequence
`cyclicSeq C Q₁ = cyclicSeq C Q₂`, then they have the same vertex set and convex hull. -/
theorem hull_eq_of_cyclicSeq_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {n m₁ m₂ : ℕ}
    {C : Polygon E n} {Q₁ : Polygon E m₁} {Q₂ : Polygon E m₂}
    (hsub₁ : Q₁.vertexSet ⊆ C.vertexSet) (hsub₂ : Q₂.vertexSet ⊆ C.vertexSet)
    (hseq : cyclicSeq C Q₁ = cyclicSeq C Q₂) :
    Q₁.vertexSet = Q₂.vertexSet ∧ Q₁.hull ℝ = Q₂.hull ℝ := by
  have hv : Q₁.vertexSet = Q₂.vertexSet := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := hsub₁ hx
      exact cyclicSeq_apply_eq_used_iff.mp (hseq ▸ cyclicSeq_apply_eq_used_iff.mpr hx)
    · obtain ⟨i, rfl⟩ := hsub₂ hx
      exact cyclicSeq_apply_eq_used_iff.mp (hseq.symm ▸ cyclicSeq_apply_eq_used_iff.mpr hx)
  exact ⟨hv, by rw [hull_def, hull_def, hv]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

private lemma isStrictlyPosConvex_iterate_rotate_iff_comb {n : ℕ} (t : ℕ) (C : Polygon E n) :
    (Polygon.rotate^[t] C).IsStrictlyPosConvex o ↔ C.IsStrictlyPosConvex o := by
  induction t generalizing C <;> simp [Function.iterate_succ_apply, *]

private lemma isMinAreaInscribed_iterate_rotate_right_iff_comb {n m : ℕ} (t : ℕ)
    (C : Polygon E n) (Q : Polygon E m) :
    IsMinAreaInscribed o (Polygon.rotate^[t] C) Q ↔ IsMinAreaInscribed o C Q := by
  induction t generalizing C with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, isMinAreaInscribed_iff, isMinAreaInscribed_iff,
      isInscribedIn_rotate_right_iff, minInscribedArea_rotate]

/-- A vertex-only polygon inscribed in a strictly positively convex polygon `C` has no two
consecutive `.unused` entries in `cyclicSeq C Q`. -/
theorem IsInscribedIn.noConsecUnused_of_vertexSet_subset {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hQ : IsInscribedIn o Q C)
    (hsub : Q.vertexSet ⊆ C.vertexSet) : NoConsecUnused (cyclicSeq C Q) := by
  rw [noConsecUnused_iff]; intro i ⟨hi, hrot⟩
  obtain ⟨j, hj⟩ := hQ.side_contains_vertex i; obtain ⟨k, hk⟩ := hsub (Q.apply_mem_vertexSet j)
  rw [← hk, IsStrictlyPosConvex.mem_edgeSet_iff_of_eq_vertex hC] at hj
  rcases hj with rfl | hsymm
  · exact (cyclicSeq_apply_eq_unused_iff.mp hi) (hk ▸ Q.apply_mem_vertexSet j)
  · exact (cyclicSeq_apply_eq_unused_iff.mp hrot)
      (((finRotate n).symm_apply_eq.mp hsymm.symm) ▸ hk ▸ Q.apply_mem_vertexSet j)

/-- If `Q` is the unique (up to convex hull) minimum-area polygon inscribed in a strictly
positively convex `n`-gon `C` (`5 ≤ n`), then every vertex of `Q` is a vertex of `C`. -/
theorem IsMinAreaInscribed.vertexSet_subset_of_unique_hull {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinAreaInscribed o C Q)
    (huniq : ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinAreaInscribed o C Q' →
      Q'.hull ℝ = Q.hull ℝ) :
    Q.vertexSet ⊆ C.vertexSet := by
  rintro _ ⟨j, rfl⟩; by_contra hj_nv
  have hopen_of : ∀ k : Fin m, Q k ∉ C.vertexSet → ∃ i : Fin n, Q k ∈ openEdgeSet C i := by
    intro k hk_nv
    obtain ⟨i, hi_edge⟩ :=
      mem_iUnion.mp (hQ.vertexSet_subset_boundary hC hn (Q.apply_mem_vertexSet k))
    rw [edgeSet_eq_openEdgeSet_union] at hi_edge
    rcases hi_edge with hopen | (heq | heq)
    · exact ⟨i, hopen⟩
    · exact (hk_nv (heq ▸ C.apply_mem_vertexSet i)).elim
    · exact (hk_nv (heq ▸ C.apply_mem_vertexSet (finRotate n i))).elim
  obtain ⟨i, hj_open⟩ := hopen_of j hj_nv
  obtain ⟨Q₀, hQ₀_min, -, -, hQ₀_snap⟩ :=
    hQ.exists_vertexOnly_minArea_snap_choose hC hn (fun _ ↦ false)
  obtain ⟨Q₁, hQ₁_min, -, hQ₁_iff, hQ₁_snap⟩ :=
    hQ.exists_vertexOnly_minArea_snap_choose hC hn (fun _ ↦ true)
  have hv_eq : Q₀.vertexSet = Q₁.vertexSet := by
    rw [← hQ₀_min.isInscribedIn.isStrictlyPosConvex.extremePoints_hull,
      ← hQ₁_min.isInscribedIn.isStrictlyPosConvex.extremePoints_hull,
      (huniq m Q₀ hQ₀_min).trans (huniq m Q₁ hQ₁_min).symm]
  obtain ⟨j', hj'⟩ : C i ∈ Q₁.vertexSet := by
    rw [← hv_eq]
    exact (by simpa using hQ₀_snap j i hj_open : Q₀ j = C i) ▸ Q₀.apply_mem_vertexSet j
  have hne : j' ≠ j := fun h ↦ by
    subst h; have h1j : Q₁ j' = C (finRotate n i) := by simpa using hQ₁_snap j' i hj_open
    exact finRotate_ne_self_of_two_le_comb (by omega) i (hC.injective (h1j.symm.trans hj'))
  by_cases hj'_v : Q j' ∈ C.vertexSet
  · exact hne (hQ.unique_on_side_of_mem_openEdgeSet hC hn hj_open
      ((((hQ₁_iff j').mp hj'_v).trans hj') ▸ C.apply_mem_edgeSet_self ℝ i))
  · obtain ⟨i', hj'_open⟩ := hopen_of j' hj'_v
    have h1j' : Q₁ j' = C (finRotate n i') := by simpa using hQ₁_snap j' i' hj'_open
    have hi'_eq : i' = (finRotate n).symm i :=
      (finRotate n).eq_symm_apply.mpr (hC.injective (h1j'.symm.trans hj'))
    have hnext_j' := (hQ.adjacent_and_parallel_of_mem_openEdgeSet hC hn hj'_open).2.1
    rw [hi'_eq, (finRotate n).apply_symm_apply] at hnext_j'
    have hsame := hQ.unique_on_side_of_mem_openEdgeSet hC hn hj_open
      (hnext_j' ▸ C.apply_finRotate_mem_edgeSet ℝ i)
    exact hQ.no_two_consec_openEdgeSet hC hn j' i' i ⟨hj'_open, hsame ▸ hj_open⟩

/-- Forward direction of Theorem ``: if `Q` is the unique (up to convex
hull) minimum-area polygon inscribed in a strictly positively convex `n`-gon `C` (`5 ≤ n`), then
`cyclicSeq C Q` has no two consecutive `.unused` entries and no three consecutive `.used` entries.
-/
theorem IsMinAreaInscribed.noConsecUnused_and_noThreeConsecUsed_of_unique_hull {n m : ℕ}
    {C : Polygon E n} {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hQ : IsMinAreaInscribed o C Q)
    (huniq : ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinAreaInscribed o C Q' →
      Q'.hull ℝ = Q.hull ℝ) :
    NoConsecUnused (cyclicSeq C Q) ∧ NoThreeConsecUsed (cyclicSeq C Q) :=
  ⟨hQ.isInscribedIn.noConsecUnused_of_vertexSet_subset hC
      (hQ.vertexSet_subset_of_unique_hull hC hn huniq),
    hQ.noThreeConsecUsed hC hn⟩

end ForwardDirection

/-! ### Section 2: Combinatorial Tools, Rotation Transfer, and Dominance Criterion -/

section CombinatorialTools

private def unusedSet {n : ℕ} (s : Fin n → VertexStatus) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ s i = .unused)

private lemma mem_unusedSet_iff {n : ℕ} (s : Fin n → VertexStatus) (i : Fin n) :
    i ∈ unusedSet s ↔ s i = .unused := by simp [unusedSet]

private lemma notMem_unusedSet_iff {n : ℕ} (s : Fin n → VertexStatus) (i : Fin n) :
    i ∉ unusedSet s ↔ s i = .used := by simp [unusedSet]

private lemma status_eq_of_unusedSet {m : ℕ} {s t : Fin m → VertexStatus}
    (h : unusedSet s = unusedSet t) : s = t := by
  ext i; by_cases hi : s i = .unused
  · exact hi.trans ((mem_unusedSet_iff t i).mp (h ▸ (mem_unusedSet_iff s i).mpr hi)).symm
  · have hu := VertexStatus.ne_unused_iff.mp hi
    exact hu.trans ((notMem_unusedSet_iff t i).mp (h ▸ (notMem_unusedSet_iff s i).mpr hu)).symm

private lemma noThreeConsecUsed_three_absurd {n : ℕ} [NeZero n] {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) (a : ℕ) (ha : a + 2 < n)
    (hnot : ∀ (t : ℕ) (_ : t < 3), (⟨a + t, by omega⟩ : Fin n) ∉ unusedSet s) : False := by
  have h1 : finRotate n ⟨a, by omega⟩ = ⟨a + 1, by omega⟩ := finRotate_val_add_one (by omega)
  have h2 : finRotate n (finRotate n ⟨a, by omega⟩) = ⟨a + 2, ha⟩ := by
    rw [h1, finRotate_val_add_one ha]
  exact (noThreeConsecUsed_iff.mp hU) ⟨a, by omega⟩
    ⟨(notMem_unusedSet_iff s _).mp (hnot 0 (by omega)),
     h1 ▸ (notMem_unusedSet_iff s _).mp (hnot 1 (by omega)),
     h2 ▸ (notMem_unusedSet_iff s _).mp (hnot 2 (by omega))⟩

private lemma exists_mem_sdiff_of_ne_unusedSet {n : ℕ} {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) {D' : Finset (Fin n)} (hD' : IsCyclicIndep D')
    (hne : D' ≠ unusedSet s) : ∃ d ∈ unusedSet s, d ∉ D' := by
  by_contra hall; push Not at hall
  obtain ⟨u, huD', huNot⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hall, hne.symm⟩)
  have hadj : (finRotate n).symm u ∈ unusedSet s ∨ finRotate n u ∈ unusedSet s := by
    by_contra h; push Not at h
    have hbad := (noThreeConsecUsed_iff.mp hU) ((finRotate n).symm u)
    rw [(finRotate n).apply_symm_apply] at hbad
    exact hbad ⟨(notMem_unusedSet_iff s _).mp h.1, (notMem_unusedSet_iff s u).mp huNot,
      (notMem_unusedSet_iff s _).mp h.2⟩
  rcases hadj with hprev | hnext
  · exact (isCyclicIndep_iff.mp hD') ((finRotate n).symm u) (hall _ hprev)
      (by rwa [(finRotate n).apply_symm_apply])
  · exact (isCyclicIndep_iff.mp hD') u huD' (hall _ hnext)

private lemma two_le_card_unusedSet {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) : 2 ≤ (unusedSet s).card := by
  have : NeZero n := ⟨by omega⟩; by_contra hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (unusedSet s).card ≤ 1) with h0 | h1
  · exact noThreeConsecUsed_three_absurd hU 0 (by omega) fun _ _ ↦
      (Finset.card_eq_zero.mp h0) ▸ Finset.notMem_empty _
  · obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h1
    have hmem : ∀ t, 1 ≤ t → t ≤ 3 → s ((finRotate n)^[t] d) = .used := fun t ht1 ht3 ↦
      (notMem_unusedSet_iff s _).mp (hd ▸ Finset.notMem_singleton.mpr fun h ↦ by
        have hv := congrArg Fin.val h; rw [val_iterate_finRotate_comb] at hv; have := d.isLt
        by_cases hlt : d.val + t < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega)
    exact (noThreeConsecUsed_iff.mp hU) (finRotate n d)
      ⟨hmem 1 (by omega) (by omega), hmem 2 (by omega) (by omega), hmem 3 (by omega) (by omega)⟩

private lemma noConsecUnused_rotate {n : ℕ} (r : ℕ) {s : Fin n → VertexStatus}
    (hN : NoConsecUnused s) : NoConsecUnused (fun i ↦ s ((finRotate n)^[r] i)) := by
  rw [noConsecUnused_iff]; intro i ⟨h1, h2⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at h2
  exact (noConsecUnused_iff.mp hN) _ ⟨h1, h2⟩

private lemma noThreeConsecUsed_rotate {n : ℕ} (r : ℕ) {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) : NoThreeConsecUsed (fun i ↦ s ((finRotate n)^[r] i)) := by
  rw [noThreeConsecUsed_iff]; intro i ⟨h1, h2, h3⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at h2 h3
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at h3
  exact (noThreeConsecUsed_iff.mp hU) _ ⟨h1, h2, h3⟩

private lemma exists_unique_minArea_of_rotate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} (hn : 1 ≤ n) (r : ℕ) {s : Fin n → VertexStatus}
    (h : ∃ C : Polygon E n, C.IsStrictlyPosConvex o ∧ ∃ (m : ℕ) (Q : Polygon E m),
        IsMinAreaInscribed o C Q ∧ cyclicSeq C Q = (fun i ↦ s ((finRotate n)^[r] i)) ∧
        ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinAreaInscribed o C Q' → Q'.hull ℝ = Q.hull ℝ) :
    ∃ C : Polygon E n, C.IsStrictlyPosConvex o ∧ ∃ (m : ℕ) (Q : Polygon E m),
        IsMinAreaInscribed o C Q ∧ cyclicSeq C Q = s ∧
        ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinAreaInscribed o C Q' → Q'.hull ℝ = Q.hull ℝ := by
  have : NeZero n := ⟨by omega⟩; obtain ⟨C, hC, m, Q, hQ, hseq, huniq⟩ := h
  let t : ℕ := (n - r % n) % n
  refine ⟨Polygon.rotate^[t] C, (isStrictlyPosConvex_iterate_rotate_iff_comb t C).mpr hC,
    m, Q, (isMinAreaInscribed_iterate_rotate_right_iff_comb t C Q).mpr hQ, ?_, fun m' Q' hQ' ↦
    huniq m' Q' ((isMinAreaInscribed_iterate_rotate_right_iff_comb t C Q').mp hQ')⟩
  ext i; rw [cyclicSeq_iterate_rotate_right_comb, hseq]; dsimp only; congr 1; apply Fin.ext
  rw [val_iterate_finRotate_comb, val_iterate_finRotate_comb, Nat.mod_add_mod, add_assoc]
  have hrt : (t + r) % n = 0 := by
    dsimp only [t]; rw [Nat.mod_add_mod, ← Nat.add_mod_mod,
      Nat.sub_add_cancel (Nat.mod_lt r (by omega)).le, Nat.mod_self]
  rw [← Nat.add_mod_mod, hrt, add_zero, Nat.mod_eq_of_lt i.isLt]

private lemma exists_unique_minArea_of_corner_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    (hN : NoConsecUnused s) (hU : NoThreeConsecUsed s) {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {c₀ η : ℝ} (hη_nn : 0 ≤ η) (hdom : (n : ℝ) * η < c₀)
    (hge : ∀ i ∈ unusedSet s, c₀ ≤ cornerTriangleArea o C i)
    (hle : ∀ i ∉ unusedSet s, cornerTriangleArea o C i ≤ η) :
    ∃ (m : ℕ) (Q : Polygon E m), IsMinAreaInscribed o C Q ∧ cyclicSeq C Q = s ∧
      ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinAreaInscribed o C Q' → Q'.hull ℝ = Q.hull ℝ := by
  classical
  have hD : IsCyclicIndep (unusedSet s) := isCyclicIndep_iff.mpr fun i hi hrot ↦
    (noConsecUnused_iff.mp hN) i ⟨(mem_unusedSet_iff s i).mp hi, (mem_unusedSet_iff s _).mp hrot⟩
  let T := cornerTriangleArea o C
  obtain ⟨hmin, hall⟩ := IsStrictlyPosConvex.exists_unique_minArea_of_unique_optimalCyclicIndep
    hC hn hD fun D' hD' hsum ↦ by
      by_contra hne
      obtain ⟨d₀, hd₀_mem, hd₀_not⟩ := exists_mem_sdiff_of_ne_unusedSet hU hD' hne
      have hsplit : ∑ i ∈ D', T i =
          (∑ i ∈ D' ∩ unusedSet s, T i) + ∑ i ∈ D' \ unusedSet s, T i := by
        rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter D' (unusedSet s)),
          Finset.sdiff_union_inter]
      have hsub : D' ∩ unusedSet s ⊆ (unusedSet s).erase d₀ := fun i hi ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hd₀_not (h ▸ (Finset.mem_inter.mp hi).1),
          (Finset.mem_inter.mp hi).2⟩
      have h1 : ∑ i ∈ D' ∩ unusedSet s, T i ≤ (∑ i ∈ unusedSet s, T i) - c₀ := by
        linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
          (IsStrictlyPosConvex.cornerTriangleArea_pos hC i).le,
          Finset.sum_erase_add (unusedSet s) T hd₀_mem, hge d₀ hd₀_mem]
      have hcard : ((D' \ unusedSet s).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (D' \ unusedSet s)).trans_eq (Fintype.card_fin n)
      have h2 : ∑ i ∈ D' \ unusedSet s, T i ≤ (n : ℝ) * η :=
        (Finset.sum_le_sum fun i hi ↦ hle i (Finset.mem_sdiff.mp hi).2).trans
          (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hη_nn)
      linarith [sum_le_cyclicMaxIndepSum T hD]
  refine ⟨(unusedSet s)ᶜ.card, subpolygon C (unusedSet s)ᶜ, hmin, ?_,
    fun m' Q' hQ' ↦ (hall m' Q' hQ').2.1⟩
  ext i; by_cases hi : s i = .unused
  · rw [hi, cyclicSeq_apply_eq_unused_iff, vertexSet_subpolygon]
    rintro ⟨j, hj, hji⟩; cases hC.injective hji
    exact Finset.mem_compl.mp hj ((mem_unusedSet_iff s i).mpr hi)
  · rw [VertexStatus.ne_unused_iff.mp hi, cyclicSeq_apply_eq_used_iff, vertexSet_subpolygon]
    exact ⟨i, Finset.mem_compl.mpr fun hmem ↦ hi ((mem_unusedSet_iff s i).mp hmem), rfl⟩

end CombinatorialTools

/-! ### Section 3: Positively Oriented Orthonormal Frame and Polar Identities -/

section OrientedFrame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (b : OrthonormalBasis (Fin 2) ℝ E)

private noncomputable def coordPt (x y : ℝ) : E := x • b 0 + y • b 1

private lemma coordPt_sub (x₁ y₁ x₂ y₂ : ℝ) :
    coordPt b x₁ y₁ -ᵥ coordPt b x₂ y₂ = coordPt b (x₁ - x₂) (y₁ - y₂) := by
  change (x₁ • b 0 + y₁ • b 1) - (x₂ • b 0 + y₂ • b 1) = (x₁ - x₂) • b 0 + (y₁ - y₂) • b 1; module

private lemma inner_coordPt (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪coordPt b x₁ y₁, coordPt b x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  dsimp only [coordPt]; simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1,
    b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
    b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]; ring

private noncomputable def unitVec (θ : ℝ) : E := coordPt b (Real.cos θ) (Real.sin θ)

private lemma unitVec_add_two_pi (θ : ℝ) : unitVec b (θ + 2 * Real.pi) = unitVec b θ := by
  simp only [unitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma norm_unitVec (θ : ℝ) : ‖unitVec b θ‖ = 1 := by
  have : ‖unitVec b θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, unitVec, inner_coordPt]
    simpa [sq] using Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (unitVec b θ)]

private lemma inner_unitVec (α β : ℝ) : ⟪unitVec b α, unitVec b β⟫ = Real.cos (β - α) := by
  rw [unitVec, unitVec, inner_coordPt, Real.cos_sub]; ring

variable [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)} {b : OrthonormalBasis (Fin 2) ℝ E}

private lemma areaForm_coordPt (hb : b.toBasis.orientation = o) (x₁ y₁ x₂ y₂ : ℝ) :
    o.areaForm (coordPt b x₁ y₁) (coordPt b x₂ y₂) = x₁ * y₂ - y₁ * x₂ := by
  have h01 : o.areaForm (b 0) (b 1) = 1 := by
    rw [o.areaForm_to_volumeForm, o.volumeForm_robust b hb,
      show (![b 0, b 1] : Fin 2 → E) = b.toBasis from by ext i; fin_cases i <;> simp,
      b.toBasis.det_self]
  dsimp only [coordPt]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, o.areaForm_apply_self, mul_zero, zero_add, add_zero]
  rw [o.areaForm_swap (b 1) (b 0), h01]; ring

private lemma areaForm_unitVec (hb : b.toBasis.orientation = o) (α β : ℝ) :
    o.areaForm (unitVec b α) (unitVec b β) = Real.sin (β - α) := by
  rw [unitVec, unitVec, areaForm_coordPt hb, Real.sin_sub]; ring

private lemma areaForm_unitVec_right (hb : b.toBasis.orientation = o) (θ : ℝ) (P : E) :
    o.areaForm (unitVec b θ) P = ⟪unitVec b (θ + Real.pi / 2), P⟫ := by
  have hP : P = coordPt b ⟪b 0, P⟫ ⟪b 1, P⟫ := by
    simpa [coordPt, Fin.sum_univ_two] using (b.sum_repr' P).symm
  rw [hP, unitVec, unitVec, areaForm_coordPt hb, inner_coordPt, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]; ring

private lemma areaForm_tangentVec_right (hb : b.toBasis.orientation = o) (θ : ℝ) (P : E) :
    o.areaForm (unitVec b (θ + Real.pi / 2)) P = -⟪unitVec b θ, P⟫ := by
  rw [areaForm_unitVec_right hb, add_assoc, add_halves, unitVec, Real.cos_add_pi, Real.sin_add_pi,
    show coordPt b (-Real.cos θ) (-Real.sin θ) = -unitVec b θ by
      simp only [coordPt, unitVec, neg_smul]; abel, inner_neg_left]

end OrientedFrame

/-! ### Section 4: Explicit Constructions for `k = 2` (`n = 5` and `n = 6`) -/

section CaseCardTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

private lemma exists_unique_of_coordPoly (o : Orientation ℝ E (Fin 2)) {n : ℕ} (hn : 5 ≤ n)
    (xs ys : Fin n → ℝ) (s : Fin n → VertexStatus) (c₀ η : ℝ) (hN : NoConsecUnused s)
    (hU : NoThreeConsecUsed s) (hη : 0 ≤ η) (hdom : (n : ℝ) * η < c₀)
    (hconv : ∀ i k : Fin n, k ≠ i → k ≠ finRotate n i →
      0 < (xs (finRotate n i) - xs i) * (ys k - ys i) -
        (ys (finRotate n i) - ys i) * (xs k - xs i))
    (hge : ∀ i ∈ unusedSet s, c₀ ≤ (1 / 2 : ℝ) *
      ((xs i - xs ((finRotate n).symm i)) * (ys (finRotate n i) - ys i) -
        (ys i - ys ((finRotate n).symm i)) * (xs (finRotate n i) - xs i)))
    (hle : ∀ i ∉ unusedSet s, (1 / 2 : ℝ) *
      ((xs i - xs ((finRotate n).symm i)) * (ys (finRotate n i) - ys i) -
        (ys i - ys ((finRotate n).symm i)) * (xs (finRotate n i) - xs i)) ≤ η) :
    ∃ C : Polygon E n, C.IsStrictlyPosConvex o ∧ ∃ (m : ℕ) (Q : Polygon E m),
        IsMinAreaInscribed o C Q ∧ cyclicSeq C Q = s ∧
        ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinAreaInscribed o C Q' → Q'.hull ℝ = Q.hull ℝ := by
  let b := o.finOrthonormalBasis two_pos Fact.out
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation two_pos Fact.out
  let C : Polygon E n := ⟨fun i ↦ coordPt b (xs i) (ys i)⟩
  have hC : C.IsStrictlyPosConvex o := ⟨by omega, fun i k hki hkr ↦ by
    rw [mem_openEdgeHalfPlane_iff, edgeVec_def]
    change 0 < o.areaForm (coordPt b _ _ -ᵥ coordPt b _ _) (coordPt b _ _ -ᵥ coordPt b _ _)
    rw [coordPt_sub, coordPt_sub, areaForm_coordPt hb]; exact hconv i k hki hkr⟩
  have hT : ∀ i : Fin n, cornerTriangleArea o C i = (1 / 2 : ℝ) *
      ((xs i - xs ((finRotate n).symm i)) * (ys (finRotate n i) - ys i) -
        (ys i - ys ((finRotate n).symm i)) * (xs (finRotate n i) - xs i)) := fun i ↦ by
    rw [cornerTriangleArea_def]
    change (1 / 2 : ℝ) * o.areaForm (coordPt b _ _ -ᵥ coordPt b _ _)
      (coordPt b _ _ -ᵥ coordPt b _ _) = _
    rw [coordPt_sub, coordPt_sub, areaForm_coordPt hb]
  exact ⟨C, hC, exists_unique_minArea_of_corner_bounds hn hN hU hC hη hdom
    (fun i hi ↦ (hT i).symm ▸ hge i hi) (fun i hi ↦ (hT i).symm ▸ hle i hi)⟩

private lemma case_five_02 (o : Orientation ℝ E (Fin 2)) :
    ∃ C : Polygon E 5, C.IsStrictlyPosConvex o ∧ ∃ (m : ℕ) (Q : Polygon E m),
        IsMinAreaInscribed o C Q ∧ cyclicSeq C Q = ![.unused, .used, .unused, .used, .used] ∧
        ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinAreaInscribed o C Q' → Q'.hull ℝ = Q.hull ℝ := by
  have hrot : ∀ i : Fin 5, finRotate 5 i = ![1, 2, 3, 4, 0] i := fun i ↦ by fin_cases i <;> decide
  have hsymm : ∀ i : Fin 5, (finRotate 5).symm i = ![4, 0, 1, 2, 3] i := fun i ↦ by
    fin_cases i <;> decide
  refine exists_unique_of_coordPoly o le_rfl ![-1, 0, 1, 1 / 100, -1 / 100]
    ![0, -1 / 100, 0, 1, 1] _ (1 / 2) (1 / 100)
    (noConsecUnused_iff.mpr fun i ↦ by fin_cases i <;> decide)
    (noThreeConsecUsed_iff.mpr fun i ↦ by fin_cases i <;> decide) (by norm_num) (by norm_num)
    (fun i k hki hkr ↦ by rw [hrot i] at hkr ⊢; fin_cases i <;> fin_cases k <;>
      first | exact (hki rfl).elim | exact (hkr rfl).elim | norm_num)
    (fun i hi ↦ by rw [hrot, hsymm]; fin_cases i <;> simp [unusedSet] at hi <;> norm_num)
    (fun i hi ↦ by rw [hrot, hsymm]; fin_cases i <;> simp [unusedSet] at hi <;> norm_num)

private lemma case_six_03 (o : Orientation ℝ E (Fin 2)) :
    ∃ C : Polygon E 6, C.IsStrictlyPosConvex o ∧ ∃ (m : ℕ) (Q : Polygon E m),
        IsMinAreaInscribed o C Q ∧ cyclicSeq C Q = ![.unused, .used, .used, .unused, .used, .used] ∧
        ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinAreaInscribed o C Q' → Q'.hull ℝ = Q.hull ℝ := by
  have hrot : ∀ i : Fin 6, finRotate 6 i = ![1, 2, 3, 4, 5, 0] i := fun i ↦ by
    fin_cases i <;> decide
  have hsymm : ∀ i : Fin 6, (finRotate 6).symm i = ![5, 0, 1, 2, 3, 4] i := fun i ↦ by
    fin_cases i <;> decide
  refine exists_unique_of_coordPoly o (by omega) ![-1, -1 / 100, 1 / 100, 1, 1 / 100, -1 / 100]
    ![0, -1 / 10, -1 / 10, 0, 1 / 10, 1 / 10] _ (99 / 1000) (1 / 1000)
    (noConsecUnused_iff.mpr fun i ↦ by fin_cases i <;> decide)
    (noThreeConsecUsed_iff.mpr fun i ↦ by fin_cases i <;> decide) (by norm_num) (by norm_num)
    (fun i k hki hkr ↦ by rw [hrot i] at hkr ⊢; fin_cases i <;> fin_cases k <;>
      first | exact (hki rfl).elim | exact (hkr rfl).elim | norm_num)
    (fun i hi ↦ by rw [hrot, hsymm]; fin_cases i <;> simp [unusedSet] at hi <;> norm_num)
    (fun i hi ↦ by rw [hrot, hsymm]; fin_cases i <;> simp [unusedSet] at hi <;> norm_num)

private lemma exists_of_card_eq_two (o : Orientation ℝ E (Fin 2)) {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {s : Fin n → VertexStatus} (hN : NoConsecUnused s) (hU : NoThreeConsecUsed s)
    (h0 : (0 : Fin n) ∈ unusedSet s) (hk : (unusedSet s).card = 2) :
    ∃ C : Polygon E n, C.IsStrictlyPosConvex o ∧ ∃ (m : ℕ) (Q : Polygon E m),
        IsMinAreaInscribed o C Q ∧ cyclicSeq C Q = s ∧
        ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinAreaInscribed o C Q' → Q'.hull ℝ = Q.hull ℝ := by
  obtain ⟨d₁, hd₁_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h0, hk])
  obtain ⟨hd₁_ne0, hd₁_mem⟩ := Finset.mem_erase.mp (hd₁_eq ▸ Finset.mem_singleton_self d₁)
  have hD_eq : unusedSet s = {0, d₁} := by rw [← Finset.insert_erase h0, hd₁_eq]
  have hd1_lt := d₁.isLt; have hd1_pos : d₁.val ≠ 0 := Fin.val_ne_of_ne hd₁_ne0
  have h2_le : 2 ≤ d₁.val := by
    by_contra hlt; exact (noConsecUnused_iff.mp hN) 0 ⟨(mem_unusedSet_iff s 0).mp h0,
      (show finRotate n 0 = d₁ from Fin.ext (by
        rw [finRotate_val_eq_comb, Fin.val_zero, Nat.mod_eq_of_lt (by omega)]; omega)) ▸
      (mem_unusedSet_iff s d₁).mp hd₁_mem⟩
  have hle_n2 : d₁.val + 2 ≤ n := by
    by_contra hgt; exact (noConsecUnused_iff.mp hN) d₁ ⟨(mem_unusedSet_iff s d₁).mp hd₁_mem,
      (show finRotate n d₁ = 0 from Fin.ext (by
        rw [finRotate_val_eq_comb, show d₁.val + 1 = n by omega, Nat.mod_self, Fin.val_zero])) ▸
      (mem_unusedSet_iff s 0).mp h0⟩
  have hnot3 : ∀ a, a + 2 < n → (0 < a ∧ (a + 2 < d₁.val ∨ d₁.val < a)) → False := fun a ha h ↦
    noThreeConsecUsed_three_absurd hU a ha fun t ht hm ↦ by
      rw [hD_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h' <;> (have := congrArg Fin.val h'; dsimp at this; omega)
  have hle3 : d₁.val ≤ 3 := by by_contra; exact hnot3 1 (by omega) (by omega)
  have hn_le : n ≤ d₁.val + 3 := by by_contra; exact hnot3 (d₁.val + 1) (by omega) (by omega)
  rcases (by omega : n = 5 ∨ n = 6) with rfl | rfl
  · rcases (by omega : d₁.val = 2 ∨ d₁.val = 3) with h2 | h3
    · rw [status_eq_of_unusedSet (s := s) (t := ![.unused, .used, .unused, .used, .used]) (by
        rw [hD_eq, show d₁ = 2 from Fin.ext h2]; ext i; fin_cases i <;> simp [unusedSet])]
      exact case_five_02 o
    · refine exists_unique_minArea_of_rotate (by omega) 3 ?_
      rw [status_eq_of_unusedSet (s := fun i ↦ s ((finRotate 5)^[3] i))
        (t := ![.unused, .used, .unused, .used, .used]) (by
          ext i; rw [mem_unusedSet_iff, ← mem_unusedSet_iff s, hD_eq, show d₁ = 3 from Fin.ext h3,
            show (finRotate 5)^[3] i = ![3, 4, 0, 1, 2] i from Fin.ext (by
              rw [val_iterate_finRotate_comb]; fin_cases i <;> rfl)]
          fin_cases i <;> simp [unusedSet])]
      exact case_five_02 o
  · rw [status_eq_of_unusedSet (s := s) (t := ![.unused, .used, .used, .unused, .used, .used]) (by
      rw [hD_eq, show d₁ = 3 from Fin.ext (by omega)]; ext i; fin_cases i <;> simp [unusedSet])]
    exact case_six_03 o

end CaseCardTwo

/-! ### Section 5: Regular `k`-Gon Perturbation Construction for `3 ≤ k` -/

section CaseCardGeThree

private lemma cos_le_cos_of_bounds {a φ : ℝ} (ha0 : 0 ≤ a)
    (h1 : a ≤ φ) (h2 : φ ≤ 2 * Real.pi - a) : Real.cos φ ≤ Real.cos a := by
  by_cases hφ : φ ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ha0 hφ h1
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith) (by linarith)

private lemma cos_sub_cos_three (α : ℝ) :
    Real.cos α - Real.cos (3 * α) = 2 * Real.sin (2 * α) * Real.sin α := by
  rw [show 3 * α = 2 * α + α by ring, show Real.cos α = Real.cos (2 * α - α) by congr 1; ring,
    Real.cos_add, Real.cos_sub]; ring

private lemma pi_div_k_props {k : ℕ} (hk : 3 ≤ k) :
    0 < Real.pi / (k : ℝ) ∧ 3 * (Real.pi / (k : ℝ)) ≤ Real.pi ∧
      2 * Real.pi = 2 * (k : ℝ) * (Real.pi / (k : ℝ)) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  refine ⟨div_pos Real.pi_pos hk_pos, ?_, by rw [mul_assoc, mul_div_cancel₀ _ hk_pos.ne']⟩
  rw [show 3 * (Real.pi / (k : ℝ)) = Real.pi * (3 / (k : ℝ)) by ring]
  exact mul_le_of_le_one_right Real.pi_pos.le ((div_le_one hk_pos).mpr hk_real)

section RegularFrame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (b : OrthonormalBasis (Fin 2) ℝ E)

private noncomputable def regTheta (k : ℕ) (r : Fin k) : ℝ :=
  2 * Real.pi * (r.val : ℝ) / (k : ℝ)

private noncomputable def regQ (k : ℕ) (r : Fin k) : E := unitVec b (regTheta k r)

private noncomputable def regU (k : ℕ) (r : Fin k) : E :=
  unitVec b (regTheta k r + Real.pi / (k : ℝ))

private noncomputable def regT (k : ℕ) (r : Fin k) : E :=
  unitVec b (regTheta k r + Real.pi / (k : ℝ) + Real.pi / 2)

private lemma regTheta_finRotate {k : ℕ} [NeZero k] (r : Fin k) :
    regTheta k (finRotate k r) = regTheta k r + 2 * (Real.pi / (k : ℝ)) ∨
      regTheta k (finRotate k r) + 2 * Real.pi = regTheta k r + 2 * (Real.pi / (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  dsimp only [regTheta]; by_cases hr : r.val + 1 < k
  · left; rw [finRotate_val_eq_comb, Nat.mod_eq_of_lt hr, Nat.cast_add, Nat.cast_one]; ring
  · right; have hlast : r.val + 1 = k := by have := r.isLt; omega
    rw [finRotate_val_eq_comb, hlast, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, zero_add]
    have hlast' : (r.val : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hlast
    rw [show 2 * Real.pi * (r.val : ℝ) / (k : ℝ) + 2 * (Real.pi / (k : ℝ)) =
      2 * Real.pi * ((r.val : ℝ) + 1) / (k : ℝ) by ring, hlast', mul_div_cancel_right₀ _ hk_ne]

private lemma unitVec_regTheta_finRotate {k : ℕ} [NeZero k] (r : Fin k) (c : ℝ) :
    unitVec b (regTheta k (finRotate k r) + c) =
      unitVec b (regTheta k r + c + 2 * (Real.pi / (k : ℝ))) := by
  rcases regTheta_finRotate r with h1 | h2
  · rw [h1]; congr 1; ring
  · rw [show regTheta k r + c + 2 * (Real.pi / (k : ℝ)) =
      (regTheta k (finRotate k r) + c) + 2 * Real.pi by linarith, unitVec_add_two_pi]

private lemma regQ_decomp (k : ℕ) (r : Fin k) :
    regQ b k r = Real.cos (Real.pi / k) • regU b k r - Real.sin (Real.pi / k) • regT b k r := by
  set α := Real.pi / (k : ℝ); dsimp only [regQ, regU, regT, unitVec, coordPt]
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    show Real.cos (regTheta k r) = Real.cos ((regTheta k r + α) - α) by congr 1; ring,
    show Real.sin (regTheta k r) = Real.sin ((regTheta k r + α) - α) by congr 1; ring,
    Real.cos_sub, Real.sin_sub]; module

private lemma regQ_finRotate_decomp {k : ℕ} [NeZero k] (r : Fin k) :
    regQ b k (finRotate k r) =
      Real.cos (Real.pi / k) • regU b k r + Real.sin (Real.pi / k) • regT b k r := by
  set α := Real.pi / (k : ℝ)
  rw [show regQ b k (finRotate k r) = unitVec b ((regTheta k r + α) + α) by
    rw [show (regTheta k r + α) + α = regTheta k r + 0 + 2 * α by ring]
    simpa only [regQ, add_zero] using unitVec_regTheta_finRotate b r 0]
  dsimp only [regU, regT, unitVec, coordPt]
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.cos_add (regTheta k r + α), Real.sin_add (regTheta k r + α)]; module

private lemma inner_regU_regUT (k : ℕ) (r : Fin k) (u t : ℝ) :
    ⟪regU b k r, u • regU b k r + t • regT b k r⟫ = u := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, regU, regT, inner_unitVec,
    inner_unitVec, sub_self, Real.cos_zero, add_sub_cancel_left, Real.cos_pi_div_two]; ring

private lemma inner_regT_regUT (k : ℕ) (r : Fin k) (u t : ℝ) :
    ⟪regT b k r, u • regU b k r + t • regT b k r⟫ = t := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, regU, regT, inner_unitVec,
    inner_unitVec, sub_self, Real.cos_zero,
    show regTheta k r + Real.pi / k - (regTheta k r + Real.pi / k + Real.pi / 2) =
      -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]; ring

private lemma inner_regU_regQ_self (k : ℕ) (r : Fin k) :
    ⟪regU b k r, regQ b k r⟫ = Real.cos (Real.pi / k) := by
  rw [regQ_decomp, sub_eq_add_neg, ← neg_smul, inner_regU_regUT]

private lemma inner_regT_regQ_self (k : ℕ) (r : Fin k) :
    ⟪regT b k r, regQ b k r⟫ = -Real.sin (Real.pi / k) := by
  rw [regQ_decomp, sub_eq_add_neg, ← neg_smul, inner_regT_regUT]

private lemma inner_regU_regQ_next {k : ℕ} [NeZero k] (r : Fin k) :
    ⟪regU b k r, regQ b k (finRotate k r)⟫ = Real.cos (Real.pi / k) := by
  rw [regQ_finRotate_decomp, inner_regU_regUT]

private lemma inner_regT_regQ_next {k : ℕ} [NeZero k] (r : Fin k) :
    ⟪regT b k r, regQ b k (finRotate k r)⟫ = Real.sin (Real.pi / k) := by
  rw [regQ_finRotate_decomp, inner_regT_regUT]

private def regDiff (k : ℕ) (r r' : Fin k) : ℕ :=
  if r.val ≤ r'.val then r'.val - r.val else k + r'.val - r.val

private lemma regTheta_sub_cos {k : ℕ} (hk : 3 ≤ k) (r r' : Fin k) (c : ℝ) :
    Real.cos (regTheta k r' - regTheta k r - c) =
      Real.cos (2 * (regDiff k r r' : ℝ) * (Real.pi / (k : ℝ)) - c) := by
  obtain ⟨-, -, h2pi⟩ := pi_div_k_props hk
  dsimp only [regTheta, regDiff]; split_ifs with hle
  · rw [Nat.cast_sub hle]; congr 1; ring
  · rw [Nat.cast_sub (by have := r.isLt; omega), Nat.cast_add,
      show 2 * ((k : ℝ) + (r'.val : ℝ) - (r.val : ℝ)) * (Real.pi / (k : ℝ)) - c =
          (2 * Real.pi * (r'.val : ℝ) / (k : ℝ) - 2 * Real.pi * (r.val : ℝ) / (k : ℝ) - c) +
            2 * Real.pi by
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk0]; ring, Real.cos_add_two_pi]

private lemma inner_regU_regQ_le_cos_three {k : ℕ} (hk : 3 ≤ k) (r r' : Fin k)
    (hne1 : r' ≠ r) (hne2 : r' ≠ finRotate k r) :
    ⟪regU b k r, regQ b k r'⟫ ≤ Real.cos (3 * (Real.pi / (k : ℝ))) := by
  have : NeZero k := ⟨by omega⟩; obtain ⟨hα_pos, -, h2pi⟩ := pi_div_k_props hk
  rw [regU, regQ, inner_unitVec, show regTheta k r' - (regTheta k r + Real.pi / k) =
    regTheta k r' - regTheta k r - Real.pi / k by ring, regTheta_sub_cos hk r r']
  have hm : 2 ≤ regDiff k r r' ∧ regDiff k r r' < k := by
    have := r.isLt; have := r'.isLt
    have h0 : regDiff k r r' ≠ 0 := fun h ↦
      hne1 (Fin.ext (by dsimp [regDiff] at h; split_ifs at h <;> omega))
    have h1 : regDiff k r r' ≠ 1 := fun h ↦ hne2 (Fin.ext (by
      rw [finRotate_val_eq_comb]; dsimp [regDiff] at h; split_ifs at h
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show r.val + 1 = k by omega, Nat.mod_self]; omega))
    exact ⟨by omega, by dsimp [regDiff]; split_ifs <;> omega⟩
  have : (2 : ℝ) ≤ (regDiff k r r' : ℝ) := by exact_mod_cast hm.1
  have : (regDiff k r r' : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hm.2
  exact cos_le_cos_of_bounds (by linarith) (by nlinarith) (by rw [h2pi]; nlinarith)

private lemma inner_regU_regQ_le_cos {k : ℕ} (hk : 3 ≤ k) (r r' : Fin k) :
    ⟪regU b k r, regQ b k r'⟫ ≤ Real.cos (Real.pi / (k : ℝ)) := by
  have : NeZero k := ⟨by omega⟩; obtain ⟨hα_pos, h3α, -⟩ := pi_div_k_props hk
  by_cases h1 : r' = r
  · subst h1; rw [inner_regU_regQ_self]
  · by_cases h2 : r' = finRotate k r
    · subst h2; rw [inner_regU_regQ_next]
    · exact (inner_regU_regQ_le_cos_three b hk r r' h1 h2).trans
        (Real.cos_le_cos_of_nonneg_of_le_pi hα_pos.le h3α (by linarith))

private lemma inner_regU_regU_lt_one {k : ℕ} (hk : 3 ≤ k) (r r' : Fin k) (hne : r' ≠ r) :
    ⟪regU b k r, regU b k r'⟫ < 1 := by
  obtain ⟨hα_pos, h3α, h2pi⟩ := pi_div_k_props hk
  rw [regU, regU, inner_unitVec, show (regTheta k r' + Real.pi / k) - (regTheta k r + Real.pi / k) =
    regTheta k r' - regTheta k r - 0 by ring, regTheta_sub_cos hk r r' 0, sub_zero]
  have hm : 1 ≤ regDiff k r r' ∧ regDiff k r r' < k := by
    have := r.isLt; have := r'.isLt
    have h0 : regDiff k r r' ≠ 0 := fun h ↦
      hne (Fin.ext (by dsimp [regDiff] at h; split_ifs at h <;> omega))
    exact ⟨by omega, by dsimp [regDiff]; split_ifs <;> omega⟩
  have : (1 : ℝ) ≤ (regDiff k r r' : ℝ) := by exact_mod_cast hm.1
  have : (regDiff k r r' : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hm.2
  exact (cos_le_cos_of_bounds (a := 2 * (Real.pi / k)) (by linarith) (by nlinarith)
    (by rw [h2pi]; nlinarith)).trans_lt (by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith))

end RegularFrame

section SectorConstruction

private structure SectorDecomp (n k : ℕ) [NeZero n] [NeZero k] where
  e : Fin k ↪o Fin n
  nextPos : Fin k → ℕ
  sec : Fin n → Fin k
  e_zero : e 0 = 0
  nextPos_le : ∀ r, nextPos r ≤ n
  gap_two_or_three : ∀ r, nextPos r = (e r).val + 2 ∨ nextPos r = (e r).val + 3
  sec_le : ∀ i, (e (sec i)).val ≤ i.val
  sec_lt : ∀ i, i.val < nextPos (sec i)
  sec_unique : ∀ i r, (e r).val ≤ i.val → i.val < nextPos r → sec i = r
  rot_last : ∀ r i, i.val + 1 = nextPos r → finRotate n i = e (finRotate k r)

private lemma SectorDecomp.sec_e {n k : ℕ} [NeZero n] [NeZero k] (sd : SectorDecomp n k)
    (r : Fin k) : sd.sec (sd.e r) = r :=
  sd.sec_unique (sd.e r) r le_rfl (by rcases sd.gap_two_or_three r with h | h <;> omega)

private lemma exists_sectorDecomp {n : ℕ} [NeZero n] {s : Fin n → VertexStatus}
    (hN : NoConsecUnused s) (hU : NoThreeConsecUsed s) {k : ℕ} [NeZero k]
    (hk_eq : (unusedSet s).card = k) (h0 : (0 : Fin n) ∈ unusedSet s) :
    ∃ sd : SectorDecomp n k, sd.e = (unusedSet s).orderEmbOfFin hk_eq := by
  set D := unusedSet s; let e : Fin k ↪o Fin n := D.orderEmbOfFin hk_eq
  have he_mem : ∀ r : Fin k, e r ∈ D := fun r ↦ Finset.orderEmbOfFin_mem D hk_eq r
  have hmem_e : ∀ i ∈ D, ∃ r : Fin k, e r = i := fun i hi ↦ by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin D hk_eq] at hi; exact hi
  have he0 : e 0 = 0 := by
    obtain ⟨r₀, hr₀⟩ := hmem_e 0 h0
    exact le_antisymm (hr₀ ▸ e.strictMono.monotone (Fin.zero_le r₀)) (Fin.zero_le _)
  let nextPos : Fin k → ℕ := fun r ↦ if h : r.val + 1 < k then (e ⟨r.val + 1, h⟩).val else n
  have hnp_le : ∀ r, nextPos r ≤ n := fun r ↦ by
    dsimp only [nextPos]; split_ifs with h
    · exact (e ⟨r.val + 1, h⟩).isLt.le
    · exact le_rfl
  have hrot_last : ∀ r i, i.val + 1 = nextPos r → finRotate n i = e (finRotate k r) := by
    intro r i hi; dsimp only [nextPos] at hi; split_ifs at hi with hr
    · rw [finRotate_val_add_one hr]
      exact Fin.ext (by rw [finRotate_val_eq_comb, hi, Nat.mod_eq_of_lt (e ⟨r.val + 1, hr⟩).isLt])
    · rw [show finRotate k r = 0 from Fin.ext (by
        rw [finRotate_val_eq_comb, show r.val + 1 = k by have := r.isLt; omega,
          Nat.mod_self, Fin.val_zero]), he0]
      exact Fin.ext (by rw [finRotate_val_eq_comb, hi, Nat.mod_self, Fin.val_zero])
  have hgap : ∀ r, nextPos r = (e r).val + 2 ∨ nextPos r = (e r).val + 3 := fun r ↦ by
    have hlt_np : (e r).val < nextPos r := by
      dsimp only [nextPos]; split_ifs with hr
      · exact Fin.lt_def.mp (e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self _)))
      · exact (e r).isLt
    have hge2 : (e r).val + 2 ≤ nextPos r := by
      by_contra h; exact (noConsecUnused_iff.mp hN) (e r) ⟨(mem_unusedSet_iff s _).mp (he_mem r),
        hrot_last r (e r) (by omega) ▸ (mem_unusedSet_iff s _).mp (he_mem _)⟩
    have hle3 : nextPos r ≤ (e r).val + 3 := by
      by_contra hgt3; have := hnp_le r
      refine noThreeConsecUsed_three_absurd hU ((e r).val + 1) (by omega) fun t ht hxD ↦ ?_
      obtain ⟨r', hr'⟩ := hmem_e ⟨(e r).val + 1 + t, by omega⟩ hxD
      have hlt_r : r.val < r'.val := Fin.lt_def.mp <|
        e.strictMono.lt_iff_lt.mp (Fin.lt_def.mpr (by rw [hr']; dsimp; omega))
      have hr_lt : r.val + 1 < k := by have := r'.isLt; omega
      have hle_e := Fin.le_def.mp (e.strictMono.monotone (Fin.le_def.mpr (show
        (⟨r.val + 1, hr_lt⟩ : Fin k).val ≤ r'.val by dsimp; omega)))
      have hnp : nextPos r = (e ⟨r.val + 1, hr_lt⟩).val := dite_eq_left hr_lt
      rw [hr'] at hle_e; dsimp at hle_e; omega
    omega
  let secSet : Fin n → Finset (Fin k) := fun i ↦ Finset.univ.filter (fun r ↦ (e r).val ≤ i.val)
  have hsec_ne : ∀ i, (secSet i).Nonempty := fun i ↦
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [he0]; exact Nat.zero_le _⟩⟩
  let sec : Fin n → Fin k := fun i ↦ (secSet i).max' (hsec_ne i)
  have hsec_le : ∀ i, (e (sec i)).val ≤ i.val := fun i ↦
    (Finset.mem_filter.mp (Finset.max'_mem (secSet i) (hsec_ne i))).2
  refine ⟨⟨e, nextPos, sec, he0, hnp_le, hgap, hsec_le, fun i ↦ ?_, fun i r h1 h2 ↦ ?_,
    hrot_last⟩, rfl⟩
  · dsimp only [nextPos]; split_ifs with hr
    · by_contra hle
      have : (⟨(sec i).val + 1, hr⟩ : Fin k).val ≤ (sec i).val := Fin.le_def.mp
        (Finset.le_max' (secSet i) ⟨(sec i).val + 1, hr⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
      dsimp at this; omega
    · exact i.isLt
  · have hle : r ≤ sec i :=
      Finset.le_max' (secSet i) r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1⟩)
    by_contra hne
    have hlt : r.val < (sec i).val := Fin.lt_def.mp (lt_of_le_of_ne hle (Ne.symm hne))
    have hr_lt : r.val + 1 < k := by have := (sec i).isLt; omega
    have := Fin.le_def.mp (e.strictMono.monotone (Fin.le_def.mpr (show
      (⟨r.val + 1, hr_lt⟩ : Fin k).val ≤ (sec i).val by dsimp; omega)))
    have := hsec_le i; have : i.val < (e ⟨r.val + 1, hr_lt⟩).val := by
      dsimp only [nextPos] at h2; rwa [dite_eq_left hr_lt] at h2
    omega

private noncomputable def pertH (n k : ℕ) : ℝ :=
  Real.sin (Real.pi / (k : ℝ)) ^ 2 * Real.sin (2 * (Real.pi / (k : ℝ))) / (16 * (n : ℝ))

private noncomputable def pertOff {n k : ℕ} [NeZero n] [NeZero k] (sd : SectorDecomp n k)
    (r : Fin k) : ℝ :=
  if sd.nextPos r = (sd.e r).val + 2 then 0 else (1 / 2 : ℝ) * Real.sin (Real.pi / (k : ℝ))

private noncomputable def pertLam {n k : ℕ} [NeZero n] [NeZero k] (sd : SectorDecomp n k)
    (r : Fin k) : ℝ :=
  Real.sin (Real.pi / (k : ℝ)) - pertOff sd r

private noncomputable def pertPoly {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin 2) ℝ E) {n k : ℕ} [NeZero n] [NeZero k]
    (sd : SectorDecomp n k) : Polygon E n :=
  ⟨fun i ↦ let r := sd.sec i
    if i.val = (sd.e r).val then regQ b k r
    else if i.val = (sd.e r).val + 1 then
      (Real.cos (Real.pi / k) + pertH n k) • regU b k r + (-pertOff sd r) • regT b k r
    else (Real.cos (Real.pi / k) + pertH n k) • regU b k r + pertOff sd r • regT b k r⟩

section PertPolyProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (b : OrthonormalBasis (Fin 2) ℝ E)

private lemma pertH_bounds {n k : ℕ} (hn : 5 ≤ n) (hk : 3 ≤ k) :
    let α := Real.pi / (k : ℝ); let h := pertH n k
    0 < Real.sin α ∧ Real.sin α ≤ 1 ∧ 0 < Real.sin (2 * α) ∧ Real.sin (2 * α) ≤ 1 ∧
      0 < h ∧ h ≤ 1 ∧ (8 * (n : ℝ) + 12) * h < Real.sin α ^ 2 * Real.sin (2 * α) := by
  intro α h; obtain ⟨hα_pos, h3α, -⟩ := pi_div_k_props hk
  have hn_real : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
  have hs2_pos : 0 < Real.sin (2 * α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs_le := Real.sin_le_one α; have hs2_le := Real.sin_le_one (2 * α)
  refine ⟨hs_pos, hs_le, hs2_pos, hs2_le, by dsimp only [h, pertH]; positivity,
    (div_le_one (by positivity)).mpr (by nlinarith), ?_⟩
  rw [show (8 * (n : ℝ) + 12) * h =
      ((8 * (n : ℝ) + 12) / (16 * (n : ℝ))) * (Real.sin α ^ 2 * Real.sin (2 * α)) by
    dsimp only [h, pertH]; ring]
  have : (8 * (n : ℝ) + 12) / (16 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  nlinarith [mul_pos (sq_pos_of_pos hs_pos) hs2_pos]

private lemma pertLam_bounds {n k : ℕ} [NeZero n] [NeZero k] (hk : 3 ≤ k) (sd : SectorDecomp n k)
    (r : Fin k) : (1 / 2 : ℝ) * Real.sin (Real.pi / (k : ℝ)) ≤ pertLam sd r ∧
      pertLam sd r ≤ Real.sin (Real.pi / (k : ℝ)) := by
  have ⟨hs_pos, _⟩ := pertH_bounds (n := 5) le_rfl hk
  dsimp only [pertLam, pertOff]; split_ifs <;> constructor <;> linarith

private lemma pertPoly_apply_e {n k : ℕ} [NeZero n] [NeZero k] (sd : SectorDecomp n k) (r : Fin k) :
    pertPoly b sd (sd.e r) = regQ b k r := by
  change (if (sd.e r).val = (sd.e (sd.sec (sd.e r))).val then regQ b k (sd.sec (sd.e r)) else _) = _
  rw [sd.sec_e r, ite_eq_left rfl]

private lemma pertPoly_apply_off1 {n k : ℕ} [NeZero n] [NeZero k] (sd : SectorDecomp n k)
    (r : Fin k) (i : Fin n) (hsr : sd.sec i = r) (hi1 : i.val = (sd.e r).val + 1) :
    pertPoly b sd i =
      (Real.cos (Real.pi / k) + pertH n k) • regU b k r + (-pertOff sd r) • regT b k r := by
  change (if i.val = (sd.e (sd.sec i)).val then _
    else if i.val = (sd.e (sd.sec i)).val + 1 then _ else _) = _
  rw [hsr, ite_eq_right (by omega), ite_eq_left hi1]

private lemma pertPoly_apply_off2 {n k : ℕ} [NeZero n] [NeZero k] (sd : SectorDecomp n k)
    (r : Fin k) (i : Fin n) (hsr : sd.sec i = r) (hi2 : i.val = (sd.e r).val + 2) :
    pertPoly b sd i =
      (Real.cos (Real.pi / k) + pertH n k) • regU b k r + pertOff sd r • regT b k r := by
  change (if i.val = (sd.e (sd.sec i)).val then _
    else if i.val = (sd.e (sd.sec i)).val + 1 then _ else _) = _
  rw [hsr, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma pertPoly_apply_last {n k : ℕ} [NeZero n] [NeZero k] (sd : SectorDecomp n k)
    (r : Fin k) (i : Fin n) (hsr : sd.sec i = r) (hil : i.val + 1 = sd.nextPos r) :
    pertPoly b sd i =
      (Real.cos (Real.pi / k) + pertH n k) • regU b k r + pertOff sd r • regT b k r := by
  rcases sd.gap_two_or_three r with h2 | h3
  · rw [pertPoly_apply_off1 b sd r i hsr (by omega)]
    dsimp only [pertOff]; rw [ite_eq_left h2]; module
  · exact pertPoly_apply_off2 b sd r i hsr (by omega)

private lemma pertPoly_comb {n k : ℕ} [NeZero n] [NeZero k] (sd : SectorDecomp n k) (j : Fin n) :
    (j = sd.e (sd.sec j) ∧ pertPoly b sd j = regQ b k (sd.sec j)) ∨
    (j ≠ sd.e (sd.sec j) ∧ ∃ w₁ w₂ : ℝ, 1 / 4 ≤ w₁ ∧ 1 / 4 ≤ w₂ ∧ w₁ + w₂ = 1 ∧
      pertPoly b sd j = w₁ • regQ b k (sd.sec j) + w₂ • regQ b k (finRotate k (sd.sec j)) +
        pertH n k • regU b k (sd.sec j)) := by
  have := sd.sec_le j; have := sd.sec_lt j
  by_cases h0j : j.val = (sd.e (sd.sec j)).val
  · left; have hj_eq : j = sd.e (sd.sec j) := Fin.ext h0j
    exact ⟨hj_eq, by conv_lhs => rw [hj_eq]; exact pertPoly_apply_e b sd _⟩
  · right; refine ⟨fun h ↦ h0j (congrArg Fin.val h), ?_⟩
    rcases sd.gap_two_or_three (sd.sec j) with h2 | h3
    · rw [pertPoly_apply_off1 b sd (sd.sec j) j rfl (by omega)]
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      dsimp only [pertOff]; rw [ite_eq_left h2, regQ_decomp, regQ_finRotate_decomp]; module
    · rcases (by omega : j.val = (sd.e (sd.sec j)).val + 1 ∨
        j.val = (sd.e (sd.sec j)).val + 2) with h1j | h2j
      · rw [pertPoly_apply_off1 b sd (sd.sec j) j rfl h1j]
        refine ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, ?_⟩
        dsimp only [pertOff]; rw [ite_eq_right (by omega), regQ_decomp, regQ_finRotate_decomp]
        module
      · rw [pertPoly_apply_off2 b sd (sd.sec j) j rfl h2j]
        refine ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, ?_⟩
        dsimp only [pertOff]; rw [ite_eq_right (by omega), regQ_decomp, regQ_finRotate_decomp]
        module

private lemma pertPoly_norm_le {n k : ℕ} [NeZero n] [NeZero k] (hn : 5 ≤ n) (hk : 3 ≤ k)
    (sd : SectorDecomp n k) (j : Fin n) : ‖pertPoly b sd j‖ ≤ 1 + pertH n k := by
  have ⟨_, _, _, _, hh_pos, _⟩ := pertH_bounds hn hk
  rcases pertPoly_comb b sd j with ⟨-, hq_eq⟩ | ⟨-, w₁, w₂, hw₁, hw₂, hwsum, hc_eq⟩
  · rw [hq_eq, regQ, norm_unitVec]; linarith
  · rw [hc_eq]
    have h1 := norm_add_le (w₁ • regQ b k (sd.sec j) + w₂ • regQ b k (finRotate k (sd.sec j)))
      (pertH n k • regU b k (sd.sec j))
    have h2 := norm_add_le (w₁ • regQ b k (sd.sec j)) (w₂ • regQ b k (finRotate k (sd.sec j)))
    simp only [norm_smul, Real.norm_of_nonneg hh_pos.le, Real.norm_of_nonneg (by linarith : 0 ≤ w₁),
      Real.norm_of_nonneg (by linarith : 0 ≤ w₂), regU, regQ, norm_unitVec, mul_one] at h1 h2 ⊢
    linarith

private lemma pertPoly_outside_bound {n k : ℕ} [NeZero n] [NeZero k] (hn : 5 ≤ n) (hk : 3 ≤ k)
    (sd : SectorDecomp n k) (r : Fin k) (j : Fin n) (hsec_ne : sd.sec j ≠ r)
    (hj_ne : j ≠ sd.e (finRotate k r)) :
    (1 / 4 : ℝ) * (Real.cos (Real.pi / k) - Real.cos (3 * (Real.pi / k))) - pertH n k ≤
      Real.cos (Real.pi / k) - ⟪regU b k r, pertPoly b sd j⟫ := by
  have ⟨hs_pos, _, hs2_pos, _, hh_pos, _⟩ := pertH_bounds hn hk
  have : 0 ≤ Real.cos (Real.pi / k) - Real.cos (3 * (Real.pi / k)) := by
    rw [cos_sub_cos_three]; positivity
  rcases pertPoly_comb b sd j with ⟨hj_eq, hq_eq⟩ | ⟨-, w₁, w₂, hw₁, hw₂, hwsum, hc_eq⟩
  · have := inner_regU_regQ_le_cos_three b hk r (sd.sec j) hsec_ne
      (fun h ↦ hj_ne (hj_eq.trans (congrArg sd.e h)))
    rw [hq_eq]; linarith
  · rw [hc_eq, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
    have := inner_regU_regQ_le_cos b hk r (sd.sec j)
    have := inner_regU_regQ_le_cos b hk r (finRotate k (sd.sec j))
    have := (inner_regU_regU_lt_one b hk r (sd.sec j) hsec_ne).le
    have : Real.cos (Real.pi / k) = (w₁ + w₂) * Real.cos (Real.pi / k) := by rw [hwsum, one_mul]
    by_cases h1 : sd.sec j = finRotate k r
    · have := inner_regU_regQ_le_cos_three b hk r (finRotate k (sd.sec j))
        (by rw [h1]; simpa only [finRotate_apply] using TauCeti.add_one_add_one_ne_self hk r)
        (fun h ↦ hsec_ne ((finRotate k).injective h))
      nlinarith
    · have := inner_regU_regQ_le_cos_three b hk r (sd.sec j) hsec_ne h1; nlinarith

private lemma pertPoly_slope_outside {n k : ℕ} [NeZero n] [NeZero k] (hn : 5 ≤ n) (hk : 3 ≤ k)
    (sd : SectorDecomp n k) (r : Fin k) (j : Fin n) (sign : ℝ) (hsec_ne : sd.sec j ≠ r)
    (hj_ne : j ≠ sd.e (finRotate k r)) (hsign : sign = 1 ∨ sign = -1) :
    0 < pertLam sd r * (Real.cos (Real.pi / k) - ⟪regU b k r, pertPoly b sd j⟫) +
      pertH n k * (Real.sin (Real.pi / k) + sign * ⟪regT b k r, pertPoly b sd j⟫) := by
  have ⟨hs_pos, hs_le, hs2_pos, hs2_le, hh_pos, hh_le, hdom⟩ := pertH_bounds hn hk
  have hn_real : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hout := pertPoly_outside_bound b hn hk sd r j hsec_ne hj_ne; rw [cos_sub_cos_three] at hout
  have hinner : |⟪regT b k r, pertPoly b sd j⟫| ≤ 1 + pertH n k :=
    (abs_real_inner_le_norm _ _).trans
      (by rw [regT, norm_unitVec, one_mul]; exact pertPoly_norm_le b hn hk sd j)
  have ht_ge : -(1 + pertH n k) ≤ sign * ⟪regT b k r, pertPoly b sd j⟫ := by
    rcases hsign with rfl | rfl <;> linarith [(abs_le.mp hinner).1, (abs_le.mp hinner).2]
  obtain ⟨hlam1, hlam2⟩ := pertLam_bounds hk sd r
  have : 12 * pertH n k < Real.sin (Real.pi / k) ^ 2 * Real.sin (2 * (Real.pi / k)) := by nlinarith
  have : 0 ≤ (1 / 4 : ℝ) * (2 * Real.sin (2 * (Real.pi / k)) * Real.sin (Real.pi / k)) -
      pertH n k := by nlinarith
  have : (1 / 2 : ℝ) * Real.sin (Real.pi / k) *
      ((1 / 4 : ℝ) * (2 * Real.sin (2 * (Real.pi / k)) * Real.sin (Real.pi / k)) - pertH n k) ≤
      pertLam sd r * (Real.cos (Real.pi / k) - ⟪regU b k r, pertPoly b sd j⟫) := by nlinarith
  have : pertH n k * (-(1 + pertH n k)) ≤
      pertH n k * (Real.sin (Real.pi / k) + sign * ⟪regT b k r, pertPoly b sd j⟫) := by nlinarith
  nlinarith

private lemma pertPoly_edgeVec_e {n k : ℕ} [NeZero n] [NeZero k] (sd : SectorDecomp n k)
    (r : Fin k) : pertPoly b sd (finRotate n (sd.e r)) -ᵥ pertPoly b sd (sd.e r) =
      pertH n k • regU b k r + pertLam sd r • regT b k r := by
  have hlt : (sd.e r).val + 1 < n := by
    have := sd.nextPos_le r; rcases sd.gap_two_or_three r with _ | _ <;> omega
  have hval : (finRotate n (sd.e r)).val = (sd.e r).val + 1 := by
    rw [finRotate_val_eq_comb, Nat.mod_eq_of_lt hlt]
  rw [vsub_eq_sub, pertPoly_apply_e, pertPoly_apply_off1 b sd r _
    (sd.sec_unique _ r (by omega) (by rcases sd.gap_two_or_three r with _ | _ <;> omega)) hval,
    regQ_decomp]; dsimp only [pertLam]; module

private lemma pertPoly_edgeVec_last {n k : ℕ} [NeZero n] [NeZero k] (sd : SectorDecomp n k)
    (r : Fin k) (i : Fin n) (hsr : sd.sec i = r) (hil : i.val + 1 = sd.nextPos r) :
    pertPoly b sd (finRotate n i) -ᵥ pertPoly b sd i =
      (-pertH n k) • regU b k r + pertLam sd r • regT b k r := by
  rw [vsub_eq_sub, sd.rot_last r i hil, pertPoly_apply_e, pertPoly_apply_last b sd r i hsr hil,
    regQ_finRotate_decomp]; dsimp only [pertLam]; module

private lemma pertPoly_edgeVec_roof {n k : ℕ} [NeZero n] [NeZero k] (sd : SectorDecomp n k)
    (r : Fin k) (i : Fin n) (hsr : sd.sec i = r) (hi1 : i.val = (sd.e r).val + 1)
    (hgap3 : sd.nextPos r = (sd.e r).val + 3) :
    pertPoly b sd (finRotate n i) -ᵥ pertPoly b sd i =
      (0 : ℝ) • regU b k r + (2 * pertOff sd r) • regT b k r := by
  have h2 : (finRotate n i).val = (sd.e r).val + 2 := by
    rw [finRotate_val_eq_comb, hi1, Nat.mod_eq_of_lt (by have := sd.nextPos_le r; omega)]
  rw [vsub_eq_sub, pertPoly_apply_off1 b sd r i hsr hi1,
    pertPoly_apply_off2 b sd r _ (sd.sec_unique _ r (by omega) (by omega)) h2]; module

variable [Fact (finrank ℝ E = 2)] {o : Orientation ℝ E (Fin 2)} {b : OrthonormalBasis (Fin 2) ℝ E}

private lemma areaForm_regUT (hb : b.toBasis.orientation = o) (k : ℕ) (r : Fin k) (v₁ v₂ : ℝ)
    (P : E) : o.areaForm (v₁ • regU b k r + v₂ • regT b k r) P =
      v₁ * ⟪regT b k r, P⟫ - v₂ * ⟪regU b k r, P⟫ := by
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, regU, regT,
    areaForm_unitVec_right hb, areaForm_tangentVec_right hb]; ring

private lemma areaForm_regUT_regUT (hb : b.toBasis.orientation = o) (k : ℕ) (r : Fin k)
    (u₁ t₁ u₂ t₂ : ℝ) :
    o.areaForm (u₁ • regU b k r + t₁ • regT b k r) (u₂ • regU b k r + t₂ • regT b k r) =
      u₁ * t₂ - t₁ * u₂ := by
  rw [areaForm_regUT hb, inner_regU_regUT, inner_regT_regUT]

private lemma areaForm_regUT_finRotate (hb : b.toBasis.orientation = o) {k : ℕ} [NeZero k]
    (r : Fin k) (u₁ t₁ u₂ t₂ : ℝ) :
    o.areaForm (u₁ • regU b k r + t₁ • regT b k r)
        (u₂ • regU b k (finRotate k r) + t₂ • regT b k (finRotate k r)) =
      (u₁ * u₂ + t₁ * t₂) * Real.sin (2 * (Real.pi / k)) +
        (u₁ * t₂ - t₁ * u₂) * Real.cos (2 * (Real.pi / k)) := by
  set α := Real.pi / (k : ℝ)
  rw [show regU b k (finRotate k r) = unitVec b (regTheta k r + α + 2 * α) from
      unitVec_regTheta_finRotate b r α,
    show regT b k (finRotate k r) = unitVec b (regTheta k r + α + Real.pi / 2 + 2 * α) by
      simpa only [regT, add_assoc] using unitVec_regTheta_finRotate b r (α + Real.pi / 2),
    regU, regT]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    areaForm_unitVec hb]
  rw [show regTheta k r + α + 2 * α - (regTheta k r + α) = 2 * α by ring,
    show regTheta k r + α + Real.pi / 2 + 2 * α - (regTheta k r + α) = 2 * α + Real.pi / 2 by ring,
    show regTheta k r + α + 2 * α - (regTheta k r + α + Real.pi / 2) = 2 * α - Real.pi / 2 by ring,
    show regTheta k r + α + Real.pi / 2 + 2 * α - (regTheta k r + α + Real.pi / 2) = 2 * α by ring,
    Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two]; ring

private lemma pertPoly_isStrictlyPosConvex (hb : b.toBasis.orientation = o) {n k : ℕ}
    [NeZero n] [NeZero k] (hn : 5 ≤ n) (hk : 3 ≤ k) (sd : SectorDecomp n k) :
    (pertPoly b sd).IsStrictlyPosConvex o := by
  have ⟨hs_pos, _, _, _, hh_pos, _⟩ := pertH_bounds hn hk
  refine ⟨by omega, fun i j hji hjr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def]
  set r := sd.sec i; have hi_le : (sd.e r).val ≤ i.val := sd.sec_le i
  have hi_lt : i.val < sd.nextPos r := sd.sec_lt i
  by_cases hi0 : i.val = (sd.e r).val
  · have hi_eq : i = sd.e r := Fin.ext hi0
    rw [hi_eq, pertPoly_edgeVec_e, areaForm_regUT hb, pertPoly_apply_e, vsub_eq_sub,
      inner_sub_right, inner_sub_right, inner_regU_regQ_self, inner_regT_regQ_self]
    suffices 0 < pertLam sd r * (Real.cos (Real.pi / k) - ⟪regU b k r, pertPoly b sd j⟫) +
        pertH n k * (Real.sin (Real.pi / k) + 1 * ⟪regT b k r, pertPoly b sd j⟫) by linarith
    by_cases hsec_j : sd.sec j = r
    · have hjl : (sd.e r).val ≤ j.val := hsec_j ▸ sd.sec_le j
      have hju : j.val < sd.nextPos r := hsec_j ▸ sd.sec_lt j
      have : j.val ≠ (sd.e r).val := fun h ↦ hji (Fin.ext (by omega))
      have : j.val ≠ (sd.e r).val + 1 := fun h ↦ hjr (Fin.ext (by
        have hlt : (sd.e r).val + 1 < n := by
          have := sd.nextPos_le r; rcases sd.gap_two_or_three r with _ | _ <;> omega
        rw [hi_eq, finRotate_val_eq_comb, Nat.mod_eq_of_lt hlt, h]))
      have : sd.nextPos r = (sd.e r).val + 3 := by rcases sd.gap_two_or_three r with _ | _ <;> omega
      rw [pertPoly_apply_off2 b sd r j hsec_j (by omega), inner_regU_regUT, inner_regT_regUT]
      dsimp only [pertLam, pertOff]; rw [ite_eq_right (by omega)]; nlinarith
    · by_cases hje : j = sd.e (finRotate k r)
      · rw [hje, pertPoly_apply_e, inner_regU_regQ_next, inner_regT_regQ_next]; nlinarith
      · exact pertPoly_slope_outside b hn hk sd r j 1 hsec_j hje (Or.inl rfl)
  · by_cases hil : i.val + 1 = sd.nextPos r
    · have hrot_i : finRotate n i = sd.e (finRotate k r) := sd.rot_last r i hil
      have hshift : o.areaForm (pertPoly b sd (finRotate n i) -ᵥ pertPoly b sd i)
          (pertPoly b sd j -ᵥ pertPoly b sd i) = o.areaForm
          (pertPoly b sd (finRotate n i) -ᵥ pertPoly b sd i)
          (pertPoly b sd j -ᵥ pertPoly b sd (finRotate n i)) := by
        conv_lhs => rw [← vsub_add_vsub_cancel (pertPoly b sd j) (pertPoly b sd (finRotate n i))]
        rw [map_add, o.areaForm_apply_self, add_zero]
      rw [hshift, pertPoly_edgeVec_last b sd r i rfl hil, areaForm_regUT hb, hrot_i,
        pertPoly_apply_e, vsub_eq_sub, inner_sub_right, inner_sub_right, inner_regU_regQ_next,
        inner_regT_regQ_next]
      suffices 0 < pertLam sd r * (Real.cos (Real.pi / k) - ⟪regU b k r, pertPoly b sd j⟫) +
          pertH n k * (Real.sin (Real.pi / k) + (-1) * ⟪regT b k r, pertPoly b sd j⟫) by linarith
      by_cases hsec_j : sd.sec j = r
      · have hjl : (sd.e r).val ≤ j.val := hsec_j ▸ sd.sec_le j
        have hju : j.val < sd.nextPos r := hsec_j ▸ sd.sec_lt j
        have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
        by_cases hj0 : j.val = (sd.e r).val
        · rw [show j = sd.e r from Fin.ext hj0, pertPoly_apply_e,
            inner_regU_regQ_self, inner_regT_regQ_self]; nlinarith
        · have : sd.nextPos r = (sd.e r).val + 3 := by
            rcases sd.gap_two_or_three r with _ | _ <;> omega
          rw [pertPoly_apply_off1 b sd r j hsec_j (by omega), inner_regU_regUT, inner_regT_regUT]
          dsimp only [pertLam, pertOff]; rw [ite_eq_right (by omega)]; nlinarith
      · exact pertPoly_slope_outside b hn hk sd r j (-1) hsec_j (hrot_i ▸ hjr) (Or.inr rfl)
    · have hgap3 : sd.nextPos r = (sd.e r).val + 3 := by
        rcases sd.gap_two_or_three r with _ | _ <;> omega
      have hi1 : i.val = (sd.e r).val + 1 := by omega
      have hoff : pertOff sd r = (1 / 2 : ℝ) * Real.sin (Real.pi / k) := by
        dsimp only [pertOff]; exact ite_eq_right (by omega)
      rw [pertPoly_edgeVec_roof b sd r i rfl hi1 hgap3, areaForm_regUT hb,
        pertPoly_apply_off1 b sd r i rfl hi1, vsub_eq_sub, zero_mul, zero_sub, inner_sub_right,
        inner_regU_regUT]
      suffices 0 < 2 * pertOff sd r *
          (Real.cos (Real.pi / k) + pertH n k - ⟪regU b k r, pertPoly b sd j⟫) by linarith
      refine mul_pos (by rw [hoff]; positivity) ?_
      rcases pertPoly_comb b sd j with ⟨-, hq_eq⟩ | ⟨hj_ne_e, w₁, w₂, hw₁, hw₂, hwsum, hc_eq⟩
      · rw [hq_eq]; linarith [inner_regU_regQ_le_cos b hk r (sd.sec j)]
      · have hsec_ne : sd.sec j ≠ r := fun hsr ↦ by
          have hjl : (sd.e r).val ≤ j.val := hsr ▸ sd.sec_le j
          have hju : j.val < sd.nextPos r := hsr ▸ sd.sec_lt j
          have : j.val ≠ (sd.e r).val := fun h ↦ hj_ne_e (Fin.ext (by rw [hsr]; exact h))
          have : j.val ≠ (sd.e r).val + 1 := fun h ↦ hji (Fin.ext (by omega))
          have : (finRotate n i).val = (sd.e r).val + 2 := by
            rw [finRotate_val_eq_comb, hi1, Nat.mod_eq_of_lt (by have := sd.nextPos_le r; omega)]
          have : j.val ≠ (sd.e r).val + 2 := fun h ↦ hjr (Fin.ext (by omega))
          omega
        rw [hc_eq, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right]
        have := inner_regU_regQ_le_cos b hk r (sd.sec j)
        have := inner_regU_regQ_le_cos b hk r (finRotate k (sd.sec j))
        have := inner_regU_regU_lt_one b hk r (sd.sec j) hsec_ne
        have : Real.cos (Real.pi / k) = (w₁ + w₂) * Real.cos (Real.pi / k) := by rw [hwsum, one_mul]
        nlinarith

private lemma pertPoly_cornerTriangleArea_ge (hb : b.toBasis.orientation = o) {n k : ℕ}
    [NeZero n] [NeZero k] (hn : 5 ≤ n) (hk : 3 ≤ k) (sd : SectorDecomp n k) (r : Fin k) :
    (1 / 8 : ℝ) * Real.sin (Real.pi / k) ^ 2 * Real.sin (2 * (Real.pi / k)) -
        (3 / 2 : ℝ) * pertH n k ≤
      cornerTriangleArea o (pertPoly b sd) (sd.e r) := by
  have ⟨hs_pos, hs_le, hs2_pos, hs2_le, hh_pos, hh_le, _⟩ := pertH_bounds hn hk
  set r' := (finRotate k).symm r
  have hr_eq : finRotate k r' = r := (finRotate k).apply_symm_apply r
  have hprev : pertPoly b sd (sd.e r) -ᵥ pertPoly b sd ((finRotate n).symm (sd.e r)) =
      (-pertH n k) • regU b k r' + pertLam sd r' • regT b k r' := by
    have : 1 ≤ sd.nextPos r' := by rcases sd.gap_two_or_three r' with _ | _ <;> omega
    let p : Fin n := ⟨sd.nextPos r' - 1, by have := sd.nextPos_le r'; omega⟩
    have hsymm : (finRotate n).symm (sd.e r) = p := (finRotate n).symm_apply_eq.mpr
      (hr_eq ▸ (sd.rot_last r' p (by dsimp [p]; omega)).symm)
    rw [hsymm, ← pertPoly_edgeVec_last b sd r' p (sd.sec_unique p r'
      (by dsimp [p]; rcases sd.gap_two_or_three r' with _ | _ <;> omega) (by dsimp [p]; omega))
      (by dsimp [p]; omega), sd.rot_last r' p (by dsimp [p]; omega), hr_eq]
  rw [cornerTriangleArea_def, hprev, pertPoly_edgeVec_e, ← hr_eq, areaForm_regUT_finRotate hb]
  obtain ⟨hl1_ge, hl1_le⟩ := pertLam_bounds hk sd r'
  obtain ⟨hl2_ge, hl2_le⟩ := pertLam_bounds hk sd (finRotate k r')
  have := Real.cos_le_one (2 * (Real.pi / k))
  have : (1 / 4 : ℝ) * Real.sin (Real.pi / k) ^ 2 ≤
      pertLam sd r' * pertLam sd (finRotate k r') := by nlinarith
  have : pertH n k ^ 2 * Real.sin (2 * (Real.pi / k)) ≤ pertH n k := by nlinarith
  have : 0 ≤ pertH n k * (pertLam sd r' + pertLam sd (finRotate k r')) := by nlinarith
  have : pertH n k * (pertLam sd r' + pertLam sd (finRotate k r')) * Real.cos (2 * (Real.pi / k)) ≤
      2 * pertH n k := by nlinarith
  nlinarith

private lemma pertPoly_cornerTriangleArea_le (hb : b.toBasis.orientation = o) {n k : ℕ}
    [NeZero n] [NeZero k] (hn : 5 ≤ n) (hk : 3 ≤ k) (sd : SectorDecomp n k) (i : Fin n)
    (hi : ∀ r : Fin k, sd.e r ≠ i) : cornerTriangleArea o (pertPoly b sd) i ≤ pertH n k := by
  have ⟨hs_pos, hs_le, _, _, hh_pos, _⟩ := pertH_bounds hn hk
  set r := sd.sec i; have hi_le : (sd.e r).val ≤ i.val := sd.sec_le i
  have hi_lt : i.val < sd.nextPos r := sd.sec_lt i
  have hi_ne0 : i.val ≠ (sd.e r).val := fun h0i ↦ hi r (Fin.ext h0i.symm)
  have hlt : (sd.e r).val + 1 < n := by
    have := sd.nextPos_le r; rcases sd.gap_two_or_three r with _ | _ <;> omega
  rw [cornerTriangleArea_def]
  rcases (by rcases sd.gap_two_or_three r with _ | _ <;> omega :
      i.val = (sd.e r).val + 1 ∨ i.val = (sd.e r).val + 2) with hi1 | hi2
  · have hprev : (finRotate n).symm i = sd.e r := (finRotate n).symm_apply_eq.mpr
      (Fin.ext (by rw [finRotate_val_eq_comb, Nat.mod_eq_of_lt hlt]; exact hi1))
    rw [show pertPoly b sd i -ᵥ pertPoly b sd ((finRotate n).symm i) =
        pertH n k • regU b k r + pertLam sd r • regT b k r by
      rw [hprev, ← pertPoly_edgeVec_e b sd r, ← hprev, (finRotate n).apply_symm_apply]]
    rcases sd.gap_two_or_three r with h2 | h3
    · rw [pertPoly_edgeVec_last b sd r i rfl (by omega), areaForm_regUT_regUT hb]
      obtain ⟨_, hl_le⟩ := pertLam_bounds hk sd r; nlinarith
    · rw [pertPoly_edgeVec_roof b sd r i rfl hi1 h3, areaForm_regUT_regUT hb]
      dsimp only [pertOff]; rw [ite_eq_right (by omega)]; nlinarith
  · have hgap3 : sd.nextPos r = (sd.e r).val + 3 := by
      rcases sd.gap_two_or_three r with _ | _ <;> omega
    let p : Fin n := ⟨(sd.e r).val + 1, hlt⟩
    have hprev : (finRotate n).symm i = p := (finRotate n).symm_apply_eq.mpr (Fin.ext (by
      rw [finRotate_val_eq_comb]; dsimp only [p]
      rw [Nat.mod_eq_of_lt (by have := sd.nextPos_le r; omega)]; exact hi2))
    rw [pertPoly_edgeVec_last b sd r i rfl (by omega),
      show pertPoly b sd i -ᵥ pertPoly b sd ((finRotate n).symm i) =
        (0 : ℝ) • regU b k r + (2 * pertOff sd r) • regT b k r by
      rw [hprev, ← pertPoly_edgeVec_roof b sd r p
        (sd.sec_unique p r (by dsimp [p]; omega) (by dsimp [p]; omega)) rfl hgap3,
        ← hprev, (finRotate n).apply_symm_apply], areaForm_regUT_regUT hb]
    dsimp only [pertOff]; rw [ite_eq_right (by omega)]; nlinarith

end PertPolyProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

private lemma exists_of_card_ge_three (o : Orientation ℝ E (Fin 2)) {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {s : Fin n → VertexStatus} (hN : NoConsecUnused s) (hU : NoThreeConsecUsed s)
    (h0 : (0 : Fin n) ∈ unusedSet s) (hk : 3 ≤ (unusedSet s).card) :
    ∃ C : Polygon E n, C.IsStrictlyPosConvex o ∧ ∃ (m : ℕ) (Q : Polygon E m),
        IsMinAreaInscribed o C Q ∧ cyclicSeq C Q = s ∧
        ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinAreaInscribed o C Q' → Q'.hull ℝ = Q.hull ℝ := by
  have : NeZero (unusedSet s).card := ⟨by omega⟩
  obtain ⟨sd, hsd_e⟩ := exists_sectorDecomp hN hU rfl h0
  let b := o.finOrthonormalBasis two_pos Fact.out
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation two_pos Fact.out
  have hC : (pertPoly b sd).IsStrictlyPosConvex o := pertPoly_isStrictlyPosConvex hb hn hk sd
  have ⟨_, _, _, _, hh_pos, _, hdom⟩ := pertH_bounds hn hk
  refine ⟨pertPoly b sd, hC, exists_unique_minArea_of_corner_bounds hn hN hU hC
    (c₀ := (1 / 8 : ℝ) * Real.sin (Real.pi / (unusedSet s).card) ^ 2 *
      Real.sin (2 * (Real.pi / (unusedSet s).card)) - (3 / 2 : ℝ) * pertH n (unusedSet s).card)
    (η := pertH n (unusedSet s).card) hh_pos.le (by linarith) ?_ ?_⟩
  · intro i hi
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (unusedSet s) rfl] at hi
    obtain ⟨r, rfl⟩ := hi; rw [← hsd_e]; exact pertPoly_cornerTriangleArea_ge hb hn hk sd r
  · intro i hi
    refine pertPoly_cornerTriangleArea_le hb hn hk sd i fun r hr ↦ hi ?_
    rw [← hr, hsd_e]; exact Finset.orderEmbOfFin_mem (unusedSet s) rfl r

end SectorConstruction

end CaseCardGeThree

/-! ### Section 6: Main Combinatorial Characterization (``) -/

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Reverse direction of Theorem ``: every cyclic sequence
`s : Fin n → VertexStatus` (`5 ≤ n`) with `NoConsecUnused s` and `NoThreeConsecUsed s` is realized
by a unique (up to convex hull) minimum-area convex polygon inscribed in some strictly positively
convex `n`-gon `C`. -/
theorem exists_unique_minAreaInscribed_of_noConsecUnused_noThreeConsecUsed
    (o : Orientation ℝ E (Fin 2)) {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    (hN : NoConsecUnused s) (hU : NoThreeConsecUsed s) :
    ∃ C : Polygon E n, C.IsStrictlyPosConvex o ∧ ∃ (m : ℕ) (Q : Polygon E m),
        IsMinAreaInscribed o C Q ∧ cyclicSeq C Q = s ∧
        ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinAreaInscribed o C Q' → Q'.hull ℝ = Q.hull ℝ := by
  have : NeZero n := ⟨by omega⟩; have h2 := two_le_card_unusedSet hn hU
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (by omega : 0 < (unusedSet s).card)
  refine exists_unique_minArea_of_rotate (by omega) d₀.val ?_
  set s' : Fin n → VertexStatus := fun i ↦ s ((finRotate n)^[d₀.val] i)
  have hN' : NoConsecUnused s' := noConsecUnused_rotate d₀.val hN
  have hU' : NoThreeConsecUsed s' := noThreeConsecUsed_rotate d₀.val hU
  have h0' : (0 : Fin n) ∈ unusedSet s' := by
    rw [mem_unusedSet_iff]; dsimp only [s']
    rw [show (finRotate n)^[d₀.val] (0 : Fin n) = d₀ from Fin.ext (by
      rw [val_iterate_finRotate_comb, Fin.val_zero, zero_add, Nat.mod_eq_of_lt d₀.isLt])]
    exact (mem_unusedSet_iff s d₀).mp hd₀
  by_cases hk : (unusedSet s').card = 2
  · exact exists_of_card_eq_two o hn hN' hU' h0' hk
  · have : 2 ≤ (unusedSet s').card := two_le_card_unusedSet hn hU'
    exact exists_of_card_ge_three o hn hN' hU' h0' (by omega)

/-- **Theorem ``** (Ködmön–Lángi, Subsection 2.2): for `5 ≤ n`, a cyclic
sequence `s : Fin n → VertexStatus` is the cyclic sequence of the unique (up to convex hull)
minimum-area convex polygon inscribed in some strictly positively convex `n`-gon `C` if and only
if `s` contains no two consecutive `.unused` entries and no three consecutive `.used` entries. -/
theorem thm_area_combin
    (o : Orientation ℝ E (Fin 2)) {n : ℕ} (hn : 5 ≤ n) (s : Fin n → VertexStatus) :
    (∃ C : Polygon E n, C.IsStrictlyPosConvex o ∧ ∃ (m : ℕ) (Q : Polygon E m),
        IsMinAreaInscribed o C Q ∧ cyclicSeq C Q = s ∧
        ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinAreaInscribed o C Q' → Q'.hull ℝ = Q.hull ℝ) ↔
      NoConsecUnused s ∧ NoThreeConsecUsed s :=
  ⟨fun ⟨_, hC, _, _, hQ, hseq, huniq⟩ ↦ hseq ▸
      hQ.noConsecUnused_and_noThreeConsecUsed_of_unique_hull hC hn huniq,
    fun ⟨hN, hU⟩ ↦ exists_unique_minAreaInscribed_of_noConsecUnused_noThreeConsecUsed o hn hN hU⟩

end MainTheorem

end Papers.arxiv_2101_03061
