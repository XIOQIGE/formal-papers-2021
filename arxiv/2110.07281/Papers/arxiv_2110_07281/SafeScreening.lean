module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Guyard, Cédric Herzet, Clément Elvira,
   "Screen & Relax: Accelerating the resolution of Elastic-net by safe identification of the
   solution support", arXiv:2110.07281, https://arxiv.org/abs/2110.07281. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07281.Problem

/-!
# Safe Screening for Non-Negative Elastic-Net

This module formalizes the safe screening methodology for the non-negative Elastic-Net problem:
safe zero-index subsets, equivalence between the original primal problem, the zero-constrained
primal problem, and the reduced-dimension Elastic-Net subproblem on the complement, the ideal
primal-dual screening test, safe Euclidean spheres, exact support-function evaluation on safe
spheres, and the safe sphere screening rule.

## Main declarations

* `Papers.arxiv_2110_07281.IsSafeScreeningSet`,
  `Papers.arxiv_2110_07281.IsScreenedPrimalMinimizer`,
  `Papers.arxiv_2110_07281.isScreenedPrimalMinimizer_iff_eq_primalMinimizer`: safe zero-index
  sets and constrained primal equivalence.
* `Papers.arxiv_2110_07281.screenLift`,
  `Papers.arxiv_2110_07281.primalObj_screenLift`,
  `Papers.arxiv_2110_07281.screenReduced_minimizer_eq`,
  `Papers.arxiv_2110_07281.primalMinimizer_eq_screenLift`: dimension-reduced screening
  subproblem and exact solution recovery.
* `Papers.arxiv_2110_07281.ideal_screening_test_iff`: exact primal-dual characterization
  `⟪a_l, u⋆⟫ ≤ λ_l ↔ x⋆_l = 0`.
* `Papers.arxiv_2110_07281.safeSphere`,
  `Papers.arxiv_2110_07281.sSup_inner_safeSphere`,
  `Papers.arxiv_2110_07281.primalMinimizer_eq_zero_of_safeSphere_screening`,
  `Papers.arxiv_2110_07281.screenedSet`,
  `Papers.arxiv_2110_07281.isSafeScreeningSet_screenedSet`: safe spheres, attained inner-product
  supremum, and safe screening test.

## Source correspondence

Read against `arXiv:2110.07281` (`sections/screening.tex`):

* `\label{eq:subset zeros}`, `\label{eq:screened primal full 3}`:
  `Papers.arxiv_2110_07281.IsSafeScreeningSet`,
  `Papers.arxiv_2110_07281.IsScreenedPrimalMinimizer`,
  `Papers.arxiv_2110_07281.isScreenedPrimalMinimizer_iff_eq_primalMinimizer`.
* `\label{eq: reduced problem screening 1}`, `\label{eq: reduced problem screening 2}`:
  `Papers.arxiv_2110_07281.screenLift`, `Papers.arxiv_2110_07281.primalObj_screenLift`,
  `Papers.arxiv_2110_07281.screenReduced_minimizer_eq`,
  `Papers.arxiv_2110_07281.screenReduced_zero_eq`,
  `Papers.arxiv_2110_07281.primalMinimizer_eq_screenLift`.
* `\label{eq:ideal-screening-test bis}`: `Papers.arxiv_2110_07281.ideal_screening_test_iff`.
* `\label{eq:safe sphere definition}`, `\label{eq:screening-test B 2}`:
  `Papers.arxiv_2110_07281.safeSphere`, `Papers.arxiv_2110_07281.sSup_inner_safeSphere`,
  `Papers.arxiv_2110_07281.sSup_inner_colAtom_safeSphere_unit`,
  `Papers.arxiv_2110_07281.primalMinimizer_eq_zero_of_safeSphere_screening`,
  `Papers.arxiv_2110_07281.screenedSet`,
  `Papers.arxiv_2110_07281.isSafeScreeningSet_screenedSet`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix Set

namespace Papers.arxiv_2110_07281

/-! ### 1. Safe screening subsets and reduced primal problem -/

section ScreenedProblem

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A subset `I : Finset n` is a safe screening set if `x⋆(i) = 0` for all `i ∈ I`. -/
def IsSafeScreeningSet (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (I : Finset n) : Prop :=
  ∀ i ∈ I, primalMinimizer A y lam eps i = 0

/-- Definitional equation for `IsSafeScreeningSet`. -/
theorem isSafeScreeningSet_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (I : Finset n) :
    IsSafeScreeningSet A y lam eps I = ∀ i ∈ I, primalMinimizer A y lam eps i = 0 :=
  rfl

@[simp, grind =]
theorem isSafeScreeningSet_iff {A : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    {lam : EuclideanSpace ℝ n} {eps : ℝ} {I : Finset n} :
    IsSafeScreeningSet A y lam eps I ↔ ∀ i ∈ I, primalMinimizer A y lam eps i = 0 :=
  Iff.rfl

theorem isSafeScreeningSet_empty (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) :
    IsSafeScreeningSet A y lam eps ∅ := by
  simp [isSafeScreeningSet_iff]

theorem isSafeScreeningSet_union [DecidableEq n] {A : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    {lam : EuclideanSpace ℝ n} {eps : ℝ} {I₁ I₂ : Finset n}
    (h₁ : IsSafeScreeningSet A y lam eps I₁) (h₂ : IsSafeScreeningSet A y lam eps I₂) :
    IsSafeScreeningSet A y lam eps (I₁ ∪ I₂) := by
  intro i hi
  rcases Finset.mem_union.mp hi with hi₁ | hi₂
  · exact h₁ i hi₁
  · exact h₂ i hi₂

/-- Constrained minimization predicate on `{x | x_{Iᶜ} ≥ 0 ∧ x_I = 0}`. -/
def IsScreenedPrimalMinimizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (I : Finset n) (x : EuclideanSpace ℝ n) : Prop :=
  (∀ i ∉ I, 0 ≤ x i) ∧ (∀ i ∈ I, x i = 0) ∧
    ∀ z : EuclideanSpace ℝ n, (∀ i ∉ I, 0 ≤ z i) → (∀ i ∈ I, z i = 0) →
      primalObj A y lam eps x ≤ primalObj A y lam eps z

/-- Definitional equation for `IsScreenedPrimalMinimizer`. -/
theorem isScreenedPrimalMinimizer_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (I : Finset n) (x : EuclideanSpace ℝ n) :
    IsScreenedPrimalMinimizer A y lam eps I x =
      ((∀ i ∉ I, 0 ≤ x i) ∧ (∀ i ∈ I, x i = 0) ∧
        ∀ z : EuclideanSpace ℝ n, (∀ i ∉ I, 0 ≤ z i) → (∀ i ∈ I, z i = 0) →
          primalObj A y lam eps x ≤ primalObj A y lam eps z) :=
  rfl

@[simp, grind =]
theorem isScreenedPrimalMinimizer_iff {A : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    {lam : EuclideanSpace ℝ n} {eps : ℝ} {I : Finset n} {x : EuclideanSpace ℝ n} :
    IsScreenedPrimalMinimizer A y lam eps I x ↔
      (∀ i ∉ I, 0 ≤ x i) ∧ (∀ i ∈ I, x i = 0) ∧
        ∀ z : EuclideanSpace ℝ n, (∀ i ∉ I, 0 ≤ z i) → (∀ i ∈ I, z i = 0) →
          primalObj A y lam eps x ≤ primalObj A y lam eps z :=
  Iff.rfl

omit [Fintype m] [Fintype n] in
private lemma zero_le_of_compl_nonneg_of_mem_zero {I : Finset n} {z : EuclideanSpace ℝ n}
    (hc : ∀ i ∉ I, 0 ≤ z i) (hm : ∀ i ∈ I, z i = 0) :
    0 ≤ z := by
  intro i
  by_cases hi : i ∈ I
  · exact (hm i hi).ge
  · exact hc i hi

/-- When `I` is a safe screening set, solving `(P)` is equivalent to minimizing `P(x)` subject to
`x_{Iᶜ} ≥ 0` and `x_I = 0`. -/
theorem isScreenedPrimalMinimizer_iff_eq_primalMinimizer (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ}
    (heps : 0 < eps) {I : Finset n} (hI : IsSafeScreeningSet A y lam eps I)
    (x : EuclideanSpace ℝ n) :
    IsScreenedPrimalMinimizer A y lam eps I x ↔ x = primalMinimizer A y lam eps := by
  have hxOpt := isPrimalMinimizer_primalMinimizer A y hlam heps
  have hxOpt_screen : IsScreenedPrimalMinimizer A y lam eps I (primalMinimizer A y lam eps) :=
    ⟨fun i _ ↦ hxOpt.1 i, hI, fun z hc hm ↦
      hxOpt.2 z (zero_le_of_compl_nonneg_of_mem_zero hc hm)⟩
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hxOpt_screen⟩
  have hx_nonneg : 0 ≤ x := zero_le_of_compl_nonneg_of_mem_zero hx.1 hx.2.1
  have hP_le : primalObj A y lam eps x ≤ primalObj A y lam eps (primalMinimizer A y lam eps) :=
    hx.2.2 (primalMinimizer A y lam eps) (fun i _ ↦ hxOpt.1 i) hI
  rw [← eq_primalMinimizer_iff A y hlam heps, isPrimalMinimizer_iff]
  exact ⟨hx_nonneg, fun z hz ↦ hP_le.trans (hxOpt.2 z hz)⟩

variable [DecidableEq n]

/-- Zero-padded lifting of a reduced vector `xr : EuclideanSpace ℝ ↥(Iᶜ)` back to
`EuclideanSpace ℝ n` by setting coordinates in `I` to `0`. -/
def screenLift (I : Finset n) (xr : EuclideanSpace ℝ ↥(Iᶜ)) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 fun i ↦ if h : i ∈ I then 0 else xr ⟨i, Finset.mem_compl.mpr h⟩

/-- Definitional equation for `screenLift`. -/
theorem screenLift_def (I : Finset n) (xr : EuclideanSpace ℝ ↥(Iᶜ)) :
    screenLift I xr =
      WithLp.toLp 2 fun i ↦ if h : i ∈ I then 0 else xr ⟨i, Finset.mem_compl.mpr h⟩ :=
  rfl

@[simp, grind =]
theorem screenLift_apply_mem {I : Finset n} (xr : EuclideanSpace ℝ ↥(Iᶜ)) {i : n}
    (hi : i ∈ I) :
    screenLift I xr i = 0 := by
  simp [screenLift, hi]

@[simp, grind =]
theorem screenLift_apply_notMem {I : Finset n} (xr : EuclideanSpace ℝ ↥(Iᶜ)) {i : n}
    (hi : i ∉ I) :
    screenLift I xr i = xr ⟨i, Finset.mem_compl.mpr hi⟩ := by
  simp [screenLift, hi]

@[simp]
theorem restrictVec_screenLift_compl (I : Finset n) (xr : EuclideanSpace ℝ ↥(Iᶜ)) :
    restrictVec (screenLift I xr) (Iᶜ) = xr := by
  ext ⟨i, hi⟩
  simp [Finset.mem_compl.mp hi]

@[simp]
theorem restrictVec_screenLift_self (I : Finset n) (xr : EuclideanSpace ℝ ↥(Iᶜ)) :
    restrictVec (screenLift I xr) I = 0 := by
  ext ⟨i, hi⟩
  simp [hi]

theorem zero_le_screenLift_iff (I : Finset n) (xr : EuclideanSpace ℝ ↥(Iᶜ)) :
    0 ≤ screenLift I xr ↔ 0 ≤ xr := by
  refine ⟨fun h ⟨i, hi⟩ ↦ ?_, fun h i ↦ ?_⟩
  · have hi' : i ∉ I := Finset.mem_compl.mp hi
    simpa [hi'] using h i
  · by_cases hi : i ∈ I
    · simp [hi]
    · change (0 : ℝ) ≤ screenLift I xr i
      rw [screenLift_apply_notMem xr hi]
      exact h ⟨i, Finset.mem_compl.mpr hi⟩

theorem screenLift_restrictVec_compl_of_zero {I : Finset n} {x : EuclideanSpace ℝ n}
    (hx : ∀ i ∈ I, x i = 0) :
    screenLift I (restrictVec x (Iᶜ)) = x := by
  ext i
  by_cases hi : i ∈ I
  · simp [hi, hx i hi]
  · simp [hi]

/-- Exact objective identity between `primalObj` on `screenLift I xr` and the reduced
non-negative Elastic-Net objective on `Iᶜ`. -/
theorem primalObj_screenLift (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (I : Finset n) (xr : EuclideanSpace ℝ ↥(Iᶜ)) :
    primalObj A y lam eps (screenLift I xr) =
      primalObj (restrictCols A (Iᶜ)) y (restrictVec lam (Iᶜ)) eps xr := by
  rw [primalObj_eq_sum, primalObj_eq_sum]
  have hmul : ∀ j : m, (A *ᵥ (screenLift I xr).ofLp) j =
      (restrictCols A (Iᶜ) *ᵥ xr.ofLp) j := fun j ↦ by
    simp only [mulVec, dotProduct, restrictCols_apply]
    have hsplit : ∑ i : n, A j i * screenLift I xr i =
        ∑ i ∈ Iᶜ, A j i * screenLift I xr i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ Iᶜ)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ Iᶜ), A j i * screenLift I xr i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hiI : i ∈ I := by simpa using (Finset.mem_filter.mp hi).2
          simp [hiI]
      rw [hzero, add_zero]
      congr 1
      ext i
      simp
    rw [hsplit, ← Finset.sum_attach (Iᶜ) fun i ↦ A j i * screenLift I xr i]
    refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
    simp [Finset.mem_compl.mp hi]
  have hinner : ∑ i : n, lam i * screenLift I xr i =
      ∑ i : ↥(Iᶜ), restrictVec lam (Iᶜ) i * xr i := by
    have hsplit : ∑ i : n, lam i * screenLift I xr i =
        ∑ i ∈ Iᶜ, lam i * screenLift I xr i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ Iᶜ)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ Iᶜ), lam i * screenLift I xr i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hiI : i ∈ I := by simpa using (Finset.mem_filter.mp hi).2
          simp [hiI]
      rw [hzero, add_zero]
      congr 1
      ext i
      simp
    rw [hsplit, ← Finset.sum_attach (Iᶜ) fun i ↦ lam i * screenLift I xr i]
    refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
    simp [Finset.mem_compl.mp hi]
  have hnorm : ∑ i : n, (screenLift I xr i) ^ 2 = ∑ i : ↥(Iᶜ), (xr i) ^ 2 := by
    have hsplit : ∑ i : n, (screenLift I xr i) ^ 2 = ∑ i ∈ Iᶜ, (screenLift I xr i) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ Iᶜ)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ Iᶜ), (screenLift I xr i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hiI : i ∈ I := by simpa using (Finset.mem_filter.mp hi).2
          simp [hiI]
      rw [hzero, add_zero]
      congr 1
      ext i
      simp
    rw [hsplit, ← Finset.sum_attach (Iᶜ) fun i ↦ (screenLift I xr i) ^ 2]
    refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
    simp [Finset.mem_compl.mp hi]
  simp only [hmul, hinner, hnorm]

/-- Reduced-problem characterization of `x⋆_{Iᶜ}` under safe screening:
`x⋆_{Iᶜ}` is the unique minimizer of the reduced non-negative Elastic-Net subproblem on `Iᶜ`. -/
theorem screenReduced_minimizer_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {I : Finset n} (hI : IsSafeScreeningSet A y lam eps I) :
    restrictVec (primalMinimizer A y lam eps) (Iᶜ) =
      primalMinimizer (restrictCols A (Iᶜ)) y (restrictVec lam (Iᶜ)) eps := by
  have hlam_r : 0 ≤ restrictVec lam (Iᶜ) := fun ⟨i, _⟩ ↦ hlam i
  refine (eq_primalMinimizer_iff (restrictCols A (Iᶜ)) y hlam_r heps).mp ⟨?_, fun zr hzr ↦ ?_⟩
  · exact fun ⟨i, _⟩ ↦ primalMinimizer_nonneg A y lam eps i
  · have hx_eq : screenLift I (restrictVec (primalMinimizer A y lam eps) (Iᶜ)) =
        primalMinimizer A y lam eps :=
      screenLift_restrictVec_compl_of_zero hI
    rw [← primalObj_screenLift, ← primalObj_screenLift, hx_eq]
    exact (isPrimalMinimizer_primalMinimizer A y hlam heps).2 (screenLift I zr)
      ((zero_le_screenLift_iff I zr).mpr hzr)

omit [DecidableEq n] in
/-- On any safe screening set `I`, the restricted solution vector `x⋆_I` vanishes. -/
theorem screenReduced_zero_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) {I : Finset n}
    (hI : IsSafeScreeningSet A y lam eps I) :
    restrictVec (primalMinimizer A y lam eps) I = 0 := by
  ext ⟨i, hi⟩
  simp [hI i hi]

/-- Full reconstruction of `x⋆` from the reduced screening minimizer on `Iᶜ`. -/
theorem primalMinimizer_eq_screenLift (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {I : Finset n} (hI : IsSafeScreeningSet A y lam eps I) :
    primalMinimizer A y lam eps =
      screenLift I (primalMinimizer (restrictCols A (Iᶜ)) y (restrictVec lam (Iᶜ)) eps) := by
  rw [← screenReduced_minimizer_eq A y hlam heps hI, screenLift_restrictVec_compl_of_zero hI]

end ScreenedProblem

/-! ### 2. Ideal screening test and safe sphere screening rule -/

section ScreeningTest

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Ideal primal-dual screening equivalence:
`⟪a_l, u⋆⟫ ≤ λ_l ↔ x⋆_l = 0`. -/
theorem ideal_screening_test_iff (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps) (l : n) :
    inner ℝ (colAtom A l) (dualMaximizer A y lam eps) ≤ lam l ↔
      primalMinimizer A y lam eps l = 0 := by
  have hkkt := congr_fun (congrArg WithLp.ofLp (primalMinimizer_eq_posPart A y hlam heps)) l
  simp only [PiLp.smul_apply, PiLp.sub_apply, posPart_apply, smul_eq_mul,
    ← inner_colAtom_eq_transpose_mulVec] at hkkt
  rw [hkkt]
  have hinv_pos : 0 < (1 / eps) := by positivity
  constructor
  · intro hle
    have hsub : inner ℝ (colAtom A l) (dualMaximizer A y lam eps) - lam l ≤ 0 := by linarith
    rw [max_eq_right hsub, mul_zero]
  · intro hzero
    have hmax : max (inner ℝ (colAtom A l) (dualMaximizer A y lam eps) - lam l) 0 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hinv_pos.ne'
    have hle : inner ℝ (colAtom A l) (dualMaximizer A y lam eps) - lam l ≤ 0 :=
      le_max_left _ _ |>.trans hmax.le
    linarith

/-- Safe spherical region `S(c, r) = {u ∈ ℝ^m | ‖u - c‖₂ ≤ r}` in the dual space. -/
def safeSphere (c : EuclideanSpace ℝ m) (r : ℝ) : Set (EuclideanSpace ℝ m) :=
  Metric.closedBall c r

/-- Definitional equation for `safeSphere`. -/
theorem safeSphere_def (c : EuclideanSpace ℝ m) (r : ℝ) :
    safeSphere c r = Metric.closedBall c r :=
  rfl

@[simp, grind =]
theorem mem_safeSphere_iff {c u : EuclideanSpace ℝ m} {r : ℝ} :
    u ∈ safeSphere c r ↔ ‖u - c‖ ≤ r := by
  simp [safeSphere, Metric.mem_closedBall, dist_eq_norm]

/-- Cauchy-Schwarz upper bound `⟪a, u⟫ ≤ ⟪a, c⟫ + r ‖a‖₂` for any `u ∈ S(c, r)`. -/
theorem inner_le_of_mem_safeSphere {c u : EuclideanSpace ℝ m} {r : ℝ}
    (hu : u ∈ safeSphere c r) (a : EuclideanSpace ℝ m) :
    inner ℝ a u ≤ inner ℝ a c + r * ‖a‖ := by
  have hnorm : ‖u - c‖ ≤ r := mem_safeSphere_iff.mp hu
  have hcs : inner ℝ a (u - c) ≤ ‖a‖ * ‖u - c‖ := real_inner_le_norm a (u - c)
  have hmul : ‖a‖ * ‖u - c‖ ≤ r * ‖a‖ := by
    rw [mul_comm r ‖a‖]
    exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg a)
  have hadd : inner ℝ a u = inner ℝ a c + inner ℝ a (u - c) := by
    rw [← inner_add_right]
    simp
  linarith

/-- Attainment of the upper bound `⟪a, u⟫ = ⟪a, c⟫ + r ‖a‖₂` on `S(c, r)` whenever `0 ≤ r`. -/
theorem exists_mem_safeSphere_inner_eq (c : EuclideanSpace ℝ m) {r : ℝ} (hr : 0 ≤ r)
    (a : EuclideanSpace ℝ m) :
    ∃ u ∈ safeSphere c r, inner ℝ a u = inner ℝ a c + r * ‖a‖ := by
  by_cases ha : a = 0
  · refine ⟨c, mem_safeSphere_iff.mpr (by simpa using hr), ?_⟩
    simp [ha]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    refine ⟨c + (r / ‖a‖) • a, ?_, ?_⟩
    · rw [mem_safeSphere_iff, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr ha_pos.le), div_mul_cancel₀ _ ha_pos.ne']
    · rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [ha_pos.ne']

/-- Exact supremum of `u ↦ ⟪a, u⟫` over the safe sphere `S(c, r)` for `0 ≤ r`:
`sup_{u ∈ S(c, r)} ⟪a, u⟫ = ⟪a, c⟫ + r ‖a‖₂`. -/
theorem sSup_inner_safeSphere (c : EuclideanSpace ℝ m) {r : ℝ} (hr : 0 ≤ r)
    (a : EuclideanSpace ℝ m) :
    sSup ((fun u ↦ inner ℝ a u) '' safeSphere c r) = inner ℝ a c + r * ‖a‖ := by
  obtain ⟨u₀, hu₀, heq⟩ := exists_mem_safeSphere_inner_eq c hr a
  refine le_antisymm ?_ (le_csSup ?_ ⟨u₀, hu₀, heq⟩)
  · refine csSup_le ⟨inner ℝ a u₀, ⟨u₀, hu₀, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact inner_le_of_mem_safeSphere hu a
  · exact ⟨inner ℝ a c + r * ‖a‖, by rintro _ ⟨u, hu, rfl⟩; exact inner_le_of_mem_safeSphere hu a⟩

omit [Fintype n] in
/-- Unit-atom specialization of the safe sphere supremum: when `‖a_l‖₂ = 1` and `0 ≤ r`,
`sup_{u ∈ S(c, r)} ⟪a_l, u⟫ = ⟪a_l, c⟫ + r`. -/
theorem sSup_inner_colAtom_safeSphere_unit (A : Matrix m n ℝ) (l : n)
    (ha : ‖colAtom A l‖ = 1) (c : EuclideanSpace ℝ m) {r : ℝ} (hr : 0 ≤ r) :
    sSup ((fun u ↦ inner ℝ (colAtom A l) u) '' safeSphere c r) = inner ℝ (colAtom A l) c + r := by
  rw [sSup_inner_safeSphere c hr (colAtom A l), ha, mul_one]

/-- General-norm safe sphere screening test: if `u⋆ ∈ S(c, r)` and `⟪a_l, c⟫ + r ‖a_l‖₂ ≤ λ_l`,
then `x⋆_l = 0`. -/
theorem primalMinimizer_eq_zero_of_safeSphere_screening_general (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ}
    (heps : 0 < eps) {c : EuclideanSpace ℝ m} {r : ℝ}
    (hu : dualMaximizer A y lam eps ∈ safeSphere c r) {l : n}
    (htest : inner ℝ (colAtom A l) c + r * ‖colAtom A l‖ ≤ lam l) :
    primalMinimizer A y lam eps l = 0 := by
  have hle : inner ℝ (colAtom A l) (dualMaximizer A y lam eps) ≤ lam l :=
    (inner_le_of_mem_safeSphere hu (colAtom A l)).trans htest
  exact (ideal_screening_test_iff A y hlam heps l).mp hle

/-- Safe sphere screening test for normalized dictionary atoms (`‖a_l‖₂ = 1`):
if `u⋆ ∈ S(c, r)` and `⟪a_l, c⟫ + r ≤ λ_l`, then `x⋆_l = 0`. -/
theorem primalMinimizer_eq_zero_of_safeSphere_screening (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ}
    (heps : 0 < eps) {c : EuclideanSpace ℝ m} {r : ℝ}
    (hu : dualMaximizer A y lam eps ∈ safeSphere c r) {l : n} (ha : ‖colAtom A l‖ = 1)
    (htest : inner ℝ (colAtom A l) c + r ≤ lam l) :
    primalMinimizer A y lam eps l = 0 :=
  primalMinimizer_eq_zero_of_safeSphere_screening_general A y hlam heps hu
    (by simpa [ha] using htest)

/-- Index set identified by the normalized-atom safe sphere screening test:
`I(c, r) = {l | ⟪a_l, c⟫ + r ≤ λ_l}`. -/
def screenedSet (A : Matrix m n ℝ) (lam : EuclideanSpace ℝ n) (c : EuclideanSpace ℝ m)
    (r : ℝ) : Finset n :=
  Finset.univ.filter fun l ↦ inner ℝ (colAtom A l) c + r ≤ lam l

/-- Definitional equation for `screenedSet`. -/
theorem screenedSet_def (A : Matrix m n ℝ) (lam : EuclideanSpace ℝ n) (c : EuclideanSpace ℝ m)
    (r : ℝ) :
    screenedSet A lam c r = Finset.univ.filter fun l ↦ inner ℝ (colAtom A l) c + r ≤ lam l :=
  rfl

@[simp, grind =]
theorem mem_screenedSet_iff {A : Matrix m n ℝ} {lam : EuclideanSpace ℝ n}
    {c : EuclideanSpace ℝ m} {r : ℝ} {l : n} :
    l ∈ screenedSet A lam c r ↔ inner ℝ (colAtom A l) c + r ≤ lam l := by
  simp [screenedSet]

/-- Safety of `screenedSet A lam c r` when `u⋆ ∈ S(c, r)` and dictionary atoms are unit-norm. -/
theorem isSafeScreeningSet_screenedSet (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    (hunit : ∀ l : n, ‖colAtom A l‖ = 1) {c : EuclideanSpace ℝ m} {r : ℝ}
    (hu : dualMaximizer A y lam eps ∈ safeSphere c r) :
    IsSafeScreeningSet A y lam eps (screenedSet A lam c r) := by
  intro l hl
  exact primalMinimizer_eq_zero_of_safeSphere_screening A y hlam heps hu (hunit l)
    (mem_screenedSet_iff.mp hl)

end ScreeningTest

end Papers.arxiv_2110_07281
