module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sikun Xu, Ruoyi Ma, Daniel K. Molzahn,
   Hassan Hijazi, Cédric Josz, "Verifying Global Optimality of Candidate Solutions to Polynomial
   Optimization Problems using a Determinant Relaxation Hierarchy", arXiv:2101.00621,
   https://arxiv.org/abs/2101.00621. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00621.CofactorBridge

/-!
# Section III-B: Bivariate Disk Polynomial Optimization Benchmark

This module formalizes the bivariate constrained polynomial optimization benchmark in Section III-B
and Table II of Xu, Ma, Molzahn, Hijazi, and Josz, *Verifying Global Optimality of Candidate
Solutions to Polynomial Optimization Problems using a Determinant Relaxation Hierarchy*
(`arXiv:2101.00621v1`) under standard Lean axioms:

1. **Problem formulation (`bivariatePop`)**: minimizing
   `f(x_1, x_2) = 2 x_1^3 + x_1^2 + (1 / 4) x_1 x_2 + x_2^2 - (1 / 2) x_2 + 1 / 16`
   subject to the unit disk constraint `g_1(x_1, x_2) = 1 - x_1^2 - x_2^2 ≥ 0`.
2. **Closed-form order-`2` linear KKT certificate (`bivariateCertMultipliers`)**: for any boundary
   KKT point `xHat` on the arc `xHat 0 ∈ [-1, -9 / 10]`, `xHat 1 ∈ [1 / 10, 1 / 5]`,
   `xHat 0 ^ 2 + xHat 1 ^ 2 = 1`, `24 xHat_0^2 xHat_1 - 2 xHat_0^2 + 2 xHat_0 + 1 = 0`, we construct
   an explicit 6-multiplier dual bundle (`1` scalar multiplier `λ`, `4` moment `2 × 2` pair
   multipliers, and `2` active localizing `1 × 1` multipliers) and prove
   `SatisfiesLinearDetKKT bivariatePop 2 xHat (bivariateCertMultipliers xHat)` and
   `bivariatePop.IsGlobalMin xHat`.
3. **Existence of certified boundary global minimizer & interior local minimizer (`Table II`)**:
   compactness of the unit disk yields an exact boundary global minimizer certified at order
   `d = 2`, whereas the exact interior local minimizer
   `bivariateLocalMin = ((-63 + √2433) / 384, 1 / 4 - (-63 + √2433) / 3072)` (approximated by
   `(-0.036, 0.254)` in Table II) is strictly locally optimal on `ℝ^2`, non-global, and admits no
   linear determinant KKT certificate at any relaxation order `d ≥ 2`.

## Main declarations

- `Papers.«arxiv-2101.00621».bivariatePop`,
  `Papers.«arxiv-2101.00621».bivariateObjVal`,
  `Papers.«arxiv-2101.00621».bivariatePop_minOrder_le_two`,
  `Papers.«arxiv-2101.00621».bivariatePop_obj_totalDegree_le_four`.
- `Papers.«arxiv-2101.00621».bivariateCertMultipliers`,
  `Papers.«arxiv-2101.00621».satisfiesLinearDetKKT_bivariateCertMultipliers`,
  `Papers.«arxiv-2101.00621».isGlobalMin_of_bivariate_boundary_kkt`.
- `Papers.«arxiv-2101.00621».exists_certified_bivariate_globalMin`,
  `Papers.«arxiv-2101.00621».bivariateLocalMin`,
  `Papers.«arxiv-2101.00621».bivariateLocalMin_isFeasible`,
  `Papers.«arxiv-2101.00621».bivariateLocalMin_isLocalMin`,
  `Papers.«arxiv-2101.00621».bivariateLocalMin_not_isGlobalMin`,
  `Papers.«arxiv-2101.00621».not_satisfiesLinearDetKKT_bivariateLocalMin`.

## Source correspondence

- Section III-B, unnumbered display (`cdc.tex:540-542`) and Table II (`cdc.tex:577-591`):
  `bivariatePop`, `bivariateCertMultipliers`, `satisfiesLinearDetKKT_bivariateCertMultipliers`,
  `isGlobalMin_of_bivariate_boundary_kkt`, `exists_certified_bivariate_globalMin`,
  `bivariateLocalMin`, `bivariateLocalMin_isLocalMin`, `bivariateLocalMin_not_isGlobalMin`,
  `not_satisfiesLinearDetKKT_bivariateLocalMin`.

## Formalization Notes

- None in Section III-B; see `BasisAndJacobi.lean`, `Univariate.lean`, and `README.md`
  (`## Formalization Notes`) for Section II eq. (8) and Section III-A eq. (14).
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix Topology

namespace Papers.arxiv_2101_00621

/-! ### 1. Bivariate Disk POP Formulation -/

/-- The Section III-B bivariate polynomial optimization problem minimizing
`2 x_0^3 + x_0^2 + (1 / 4) x_0 x_1 + x_1^2 - (1 / 2) x_1 + 1 / 16` over the unit disk
`1 - x_0^2 - x_1^2 ≥ 0`. -/
noncomputable def bivariatePop : PolyOptProblem 2 1 where
  obj := C 2 * X 0 ^ 3 + X 0 ^ 2 + C (1 / 4) * X 0 * X 1 + X 1 ^ 2 - C (1 / 2) * X 1 + C (1 / 16)
  con := fun _ ↦ 1 - X 0 ^ 2 - X 1 ^ 2

/-- Closed-form scalar evaluation of `bivariatePop.obj` at `(x₀, x₁)`. -/
noncomputable def bivariateObjVal (x₀ x₁ : ℝ) : ℝ :=
  2 * x₀ ^ 3 + x₀ ^ 2 + (1 / 4) * x₀ * x₁ + x₁ ^ 2 - (1 / 2) * x₁ + 1 / 16

@[simp, grind =]
theorem eval_bivariatePop_obj (x : Fin 2 → ℝ) :
    eval x bivariatePop.obj = bivariateObjVal (x 0) (x 1) := by
  simp [bivariatePop, bivariateObjVal]

@[simp, grind =]
theorem eval_bivariatePop_con (i : Fin 1) (x : Fin 2 → ℝ) :
    eval x (bivariatePop.con i) = 1 - x 0 ^ 2 - x 1 ^ 2 := by
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  simp [bivariatePop]

theorem bivariatePop_isFeasible_iff {x : Fin 2 → ℝ} :
    bivariatePop.IsFeasible x ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  rw [PolyOptProblem.isFeasible_iff]
  refine ⟨fun h ↦ by have h0 := h 0; simp only [eval_bivariatePop_con] at h0; linarith,
    fun h i ↦ by simp only [eval_bivariatePop_con]; linarith⟩

private lemma bivariate_totalDegree_sub_le {σ : Type*} {p q : MvPolynomial σ ℝ} {D : ℕ}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) : (p - q).totalDegree ≤ D := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
  exact (show (-q).totalDegree ≤ q.totalDegree by
    rw [show -q = (-1 : ℝ) • q by simp]; exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) q).trans hq

/-- Half-degree ceiling of the unit disk constraint is `1`. -/
theorem polyHalfDegree_bivariatePop_con (i : Fin 1) :
    polyHalfDegree (bivariatePop.con i) = 1 := by
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  have hle : polyHalfDegree (bivariatePop.con 0) ≤ 1 := by
    rw [polyHalfDegree_le_iff]; dsimp only [bivariatePop]
    exact bivariate_totalDegree_sub_le
      (bivariate_totalDegree_sub_le (by simp) ((MvPolynomial.totalDegree_pow _ 2).trans (by simp)))
      ((MvPolynomial.totalDegree_pow _ 2).trans (by simp))
  have hge : 1 ≤ polyHalfDegree (bivariatePop.con 0) := by
    have hcoeff : (bivariatePop.con 0).coeff (Finsupp.single 0 2) = -1 := by
      dsimp only [bivariatePop]
      simp only [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
        Finsupp.add_apply, Finsupp.neg_apply, MvPolynomial.coeff_one, X_pow_eq_monomial,
        MvPolynomial.coeff_monomial]
      have h0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h ↦ by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 2 := fun h ↦ by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp [h0, h1]
    have hmem : Finsupp.single 0 2 ∈ (bivariatePop.con 0).support :=
      mem_support_iff.mpr (by rw [hcoeff]; norm_num)
    have htd : 2 ≤ (bivariatePop.con 0).totalDegree := by
      simpa using MvPolynomial.le_totalDegree hmem
    rw [polyHalfDegree_def]; omega
  omega

/-- Minimum relaxation order `d^{\mathrm{min}} ≤ 2` for `bivariatePop`. -/
theorem bivariatePop_minOrder_le_two : bivariatePop.minOrder ≤ 2 :=
  bivariatePop.minOrder_le_iff.mpr fun i ↦ by rw [polyHalfDegree_bivariatePop_con i]; omega

/-- Objective degree bound `bivariatePop.obj.totalDegree ≤ 2 * 2`. -/
theorem bivariatePop_obj_totalDegree_le_four : bivariatePop.obj.totalDegree ≤ 2 * 2 := by
  dsimp only [bivariatePop]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
  refine bivariate_totalDegree_sub_le (D := 4) ?_ ?_
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by
              rw [totalDegree_C, zero_add]
              exact (MvPolynomial.totalDegree_pow _ 3).trans (by simp))
        · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (C (1 / 4 : ℝ) * X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; simp)
        have h2 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
        omega
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; simp)

/-! ### 2. Closed-Form Order-2 Linear KKT Certificate at Boundary KKT Points -/

/-- Constant monomial multi-index `(0, 0)` of degree `≤ 2`. -/
noncomputable def bivIdx0 : BoundedDegreeIndex (Fin 2) 2 := ⟨0, by simp⟩

/-- Linear monomial multi-index `(1, 0)` of degree `≤ 2`. -/
noncomputable def bivIdxE1 : BoundedDegreeIndex (Fin 2) 2 := ⟨Finsupp.single 0 1, by simp⟩

/-- Linear monomial multi-index `(0, 1)` of degree `≤ 2`. -/
noncomputable def bivIdxE2 : BoundedDegreeIndex (Fin 2) 2 := ⟨Finsupp.single 1 1, by simp⟩

/-- Quadratic monomial multi-index `(2, 0)` of degree `≤ 2`. -/
noncomputable def bivIdxE1Sq : BoundedDegreeIndex (Fin 2) 2 := ⟨Finsupp.single 0 2, by simp⟩

/-- Quadratic monomial multi-index `(1, 1)` of degree `≤ 2`. -/
noncomputable def bivIdxE1E2 : BoundedDegreeIndex (Fin 2) 2 :=
  ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by rw [map_add]; simp⟩

/-- Constant localizing multi-index `(0, 0)` of degree `≤ 2 - k_0`. -/
noncomputable def bivLoc0 :
    BoundedDegreeIndex (Fin 2) (2 - polyHalfDegree (bivariatePop.con 0)) := ⟨0, by simp⟩

/-- Linear localizing multi-index `(1, 0)` of degree `≤ 2 - k_0`. -/
noncomputable def bivLoc1 :
    BoundedDegreeIndex (Fin 2) (2 - polyHalfDegree (bivariatePop.con 0)) :=
  ⟨Finsupp.single 0 1, by rw [polyHalfDegree_bivariatePop_con 0]; simp⟩

private lemma biv_ne_0_e1e2 : bivIdx0 ≠ bivIdxE1E2 := fun h ↦ by
  simpa [bivIdx0, bivIdxE1E2] using congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 0) h

private lemma biv_ne_e1_e1sq : bivIdxE1 ≠ bivIdxE1Sq := fun h ↦ by
  simpa [bivIdxE1, bivIdxE1Sq] using congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 0) h

private lemma biv_ne_e1_e2 : bivIdxE1 ≠ bivIdxE2 := fun h ↦ by
  simpa [bivIdxE1, bivIdxE2] using congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 0) h

private lemma biv_ne_0_e2 : bivIdx0 ≠ bivIdxE2 := fun h ↦ by
  simpa [bivIdx0, bivIdxE2] using congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 1) h

private lemma biv_pair_ne_12 :
    ({bivIdx0, bivIdxE1E2} : Finset _) ≠ {bivIdxE1, bivIdxE1Sq} := fun h ↦ by
  have hmem : bivIdx0 ∈ ({bivIdxE1, bivIdxE1Sq} : Finset _) := h ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · exact absurd (congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 0) h1)
      (by simp [bivIdx0, bivIdxE1])
  · rw [Finset.mem_singleton] at h2
    exact absurd (congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 0) h2)
      (by simp [bivIdx0, bivIdxE1Sq])

private lemma biv_pair_ne_13 :
    ({bivIdx0, bivIdxE1E2} : Finset _) ≠ {bivIdxE1, bivIdxE2} := fun h ↦ by
  have hmem : bivIdx0 ∈ ({bivIdxE1, bivIdxE2} : Finset _) := h ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · exact absurd (congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 0) h1)
      (by simp [bivIdx0, bivIdxE1])
  · rw [Finset.mem_singleton] at h2
    exact absurd (congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 1) h2)
      (by simp [bivIdx0, bivIdxE2])

private lemma biv_pair_ne_14 :
    ({bivIdx0, bivIdxE1E2} : Finset _) ≠ {bivIdx0, bivIdxE2} := fun h ↦ by
  have hmem : bivIdxE1E2 ∈ ({bivIdx0, bivIdxE2} : Finset _) := h ▸ by simp
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · exact absurd (congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 0) h1)
      (by simp [bivIdxE1E2, bivIdx0])
  · rw [Finset.mem_singleton] at h2
    exact absurd (congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 0) h2)
      (by simp [bivIdxE1E2, bivIdxE2])

private lemma biv_pair_ne_23 :
    ({bivIdxE1, bivIdxE1Sq} : Finset _) ≠ {bivIdxE1, bivIdxE2} := fun h ↦ by
  have hmem : bivIdxE1Sq ∈ ({bivIdxE1, bivIdxE2} : Finset _) := h ▸ by simp
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · exact biv_ne_e1_e1sq h1.symm
  · rw [Finset.mem_singleton] at h2
    exact absurd (congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 0) h2)
      (by simp [bivIdxE1Sq, bivIdxE2])

private lemma biv_pair_ne_24 :
    ({bivIdxE1, bivIdxE1Sq} : Finset _) ≠ {bivIdx0, bivIdxE2} := fun h ↦ by
  have hmem : bivIdxE1 ∈ ({bivIdx0, bivIdxE2} : Finset _) := h ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · exact absurd (congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 0) h1)
      (by simp [bivIdxE1, bivIdx0])
  · rw [Finset.mem_singleton] at h2
    exact absurd (congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 0) h2)
      (by simp [bivIdxE1, bivIdxE2])

private lemma biv_pair_ne_34 :
    ({bivIdxE1, bivIdxE2} : Finset _) ≠ {bivIdx0, bivIdxE2} := fun h ↦ by
  have hmem : bivIdxE1 ∈ ({bivIdx0, bivIdxE2} : Finset _) := h ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · exact absurd (congrArg (fun z : BoundedDegreeIndex (Fin 2) 2 ↦ z.1 0) h1)
      (by simp [bivIdxE1, bivIdx0])
  · rw [Finset.mem_singleton] at h2
    exact biv_ne_e1_e2 h2

private lemma biv_ne_l0_l1 : bivLoc0 ≠ bivLoc1 := fun h ↦ by
  simpa [bivLoc0, bivLoc1] using
    congrArg
      (fun z : BoundedDegreeIndex (Fin 2) (2 - polyHalfDegree (bivariatePop.con 0)) ↦ z.1 0) h

/-- Closed-form 6-multiplier order-`2` linear KKT dual bundle at a boundary KKT candidate
`xHat : Fin 2 → ℝ`. -/
noncomputable def bivariateCertMultipliers (xHat : Fin 2 → ℝ) :
    DetKKTMultipliers bivariatePop 2 where
  lamEq := eval xHat bivariatePop.obj
  lamMom I :=
    let c := (8 * xHat 1 - 1) / (8 * xHat 0 * xHat 1)
    let b₀ := -1 / xHat 0 - xHat 0 + c * xHat 1 ^ 2 - 1
    if I = {bivIdx0, bivIdxE1E2} then -1 / xHat 0
    else if I = {bivIdxE1, bivIdxE1Sq} then -1 / xHat 0 ^ 3
    else if I = {bivIdxE1, bivIdxE2} then c
    else if I = {bivIdx0, bivIdxE2} then 1 + b₀ - c * xHat 0 ^ 2
    else 0
  lamLoc _ J :=
    let c := (8 * xHat 1 - 1) / (8 * xHat 0 * xHat 1)
    let b₀ := -1 / xHat 0 - xHat 0 + c * xHat 1 ^ 2 - 1
    if J = {bivLoc0} then b₀
    else if J = {bivLoc1} then -1 / xHat 0
    else 0

private lemma biv_cert_coeff_nonneg {xHat : Fin 2 → ℝ}
    (hkkt : 24 * xHat 0 ^ 2 * xHat 1 - 2 * xHat 0 ^ 2 + 2 * xHat 0 + 1 = 0)
    (hx0 : xHat 0 ∈ Set.Icc (-1) (-9 / 10)) (hx1 : xHat 1 ∈ Set.Icc (1 / 10) (1 / 5)) :
    let c := (8 * xHat 1 - 1) / (8 * xHat 0 * xHat 1)
    let b₀ := -1 / xHat 0 - xHat 0 + c * xHat 1 ^ 2 - 1
    0 ≤ -1 / xHat 0 ∧ 0 ≤ -1 / xHat 0 ^ 3 ∧ 0 ≤ c ∧ 0 ≤ b₀ ∧ 0 ≤ 1 + b₀ - c * xHat 0 ^ 2 := by
  intro c b₀
  have hx0_neg : xHat 0 < 0 := by linarith [hx0.2]
  have hx1_pos : 0 < xHat 1 := by linarith [hx1.1]
  have h1 : 0 ≤ -1 / xHat 0 := div_nonneg_of_nonpos (by norm_num) hx0_neg.le
  have hx0_cube_nonpos : xHat 0 ^ 3 ≤ 0 := by nlinarith [sq_nonneg (xHat 0)]
  have h2 : 0 ≤ -1 / xHat 0 ^ 3 := div_nonneg_of_nonpos (by norm_num) hx0_cube_nonpos
  have hnum_nonpos : 8 * xHat 1 - 1 ≤ 0 := by
    have hsq : 0 ≤ (xHat 0 + 1) ^ 2 := sq_nonneg _
    have hx0_sq_pos : 0 < 3 * xHat 0 ^ 2 := by nlinarith [hx0.2]
    nlinarith
  have hden_neg : 8 * xHat 0 * xHat 1 < 0 := by nlinarith
  have hc_nonneg : 0 ≤ c := div_nonneg_of_nonpos hnum_nonpos hden_neg.le
  have hinv_ge_one : 1 ≤ -1 / xHat 0 := by
    rw [le_div_iff_of_neg hx0_neg]; linarith [hx0.1]
  have hb0_nonneg : 0 ≤ b₀ := by
    dsimp only [b₀]
    have hterm : 0 ≤ c * xHat 1 ^ 2 := mul_nonneg hc_nonneg (sq_nonneg _)
    linarith [hx0.2]
  have hc_le_one : c ≤ 1 := by
    dsimp only [c]
    rw [div_le_one_of_neg hden_neg]
    nlinarith [hx0.2, hx1.1, hx1.2]
  have ha4_nonneg : 0 ≤ 1 + b₀ - c * xHat 0 ^ 2 := by
    dsimp only [b₀]
    nlinarith [hx0.1, hx0.2, hx1.1, hx1.2, sq_nonneg (xHat 1)]
  exact ⟨h1, h2, hc_nonneg, hb0_nonneg, ha4_nonneg⟩

private lemma biv_cert_poly_identity {xHat : Fin 2 → ℝ}
    (hunit : xHat 0 ^ 2 + xHat 1 ^ 2 = 1)
    (hkkt : 24 * xHat 0 ^ 2 * xHat 1 - 2 * xHat 0 ^ 2 + 2 * xHat 0 + 1 = 0)
    (hx0 : xHat 0 ∈ Set.Icc (-1) (-9 / 10)) (hx1 : xHat 1 ∈ Set.Icc (1 / 10) (1 / 5)) :
    let c := (8 * xHat 1 - 1) / (8 * xHat 0 * xHat 1)
    let b₀ := -1 / xHat 0 - xHat 0 + c * xHat 1 ^ 2 - 1
    bivariatePop.obj - C (eval xHat bivariatePop.obj) =
      (-1 / xHat 0) • (C (xHat 0 * xHat 1) * 1 - C 1 * (X 0 * X 1)) ^ 2 +
      (-1 / xHat 0 ^ 3) • (C (xHat 0 ^ 2) * X 0 - C (xHat 0) * X 0 ^ 2) ^ 2 +
      c • (C (xHat 1) * X 0 - C (xHat 0) * X 1) ^ 2 +
      (1 + b₀ - c * xHat 0 ^ 2) • (C (xHat 1) * 1 - C 1 * X 1) ^ 2 +
      (b₀ • (bivariatePop.con 0 * 1 ^ 2) + (-1 / xHat 0) • (bivariatePop.con 0 * X 0 ^ 2)) := by
  intro c b₀
  have hx0_ne : xHat 0 ≠ 0 := by linarith [hx0.2]
  have hx1_ne : xHat 1 ≠ 0 := by linarith [hx1.1]
  have h_id1 :
      (-1 / xHat 0 ^ 3) * xHat 0 ^ 2 + (-1 / xHat 0) * (-1) = 0 := by field_simp; ring
  have h_id2 :
      (-1 / xHat 0) * 1 + (-1 / xHat 0) * (-1) = 0 := by field_simp; ring
  have h_id3 :
      (-1 / xHat 0 ^ 3) * (-2 * xHat 0 ^ 3) = 2 := by field_simp
  have h_id4 :
      (-1 / xHat 0) * (-2 * xHat 0 * xHat 1) + c * (-2 * xHat 0 * xHat 1) = 1 / 4 := by
    dsimp only [c]; field_simp; ring
  have h_id5 :
      (-1 / xHat 0 ^ 3) * xHat 0 ^ 4 + c * xHat 1 ^ 2 + b₀ * (-1) + (-1 / xHat 0) * 1 = 1 := by
    dsimp only [b₀]; field_simp; ring
  have h_id6 :
      c * xHat 0 ^ 2 + (1 + b₀ - c * xHat 0 ^ 2) * 1 + b₀ * (-1) = 1 := by ring
  have ha4 : 1 + b₀ - c * xHat 0 ^ 2 = 1 / (4 * xHat 1) := by
    dsimp only [b₀, c]; field_simp
    linear_combination (32 * xHat 1 - 4) * hunit - 4 * hkkt
  have h_id7 :
      (1 + b₀ - c * xHat 0 ^ 2) * (-2 * xHat 1) = -(1 / 2) := by
    rw [ha4]; field_simp; ring
  have h_pow1 : xHat 0 ^ 4 * ((-1 / xHat 0 ^ 3) * xHat 0 ^ 2) = -xHat 0 ^ 3 := by field_simp
  have h_pow2 : xHat 0 ^ 4 * (-1 / xHat 0) = -xHat 0 ^ 3 := by field_simp
  have h_pow3 : xHat 0 ^ 2 * (-1 / xHat 0) = -xHat 0 := by field_simp
  have h_pow4 : xHat 0 ^ 6 * (xHat 0)⁻¹ ^ 3 = xHat 0 ^ 3 := by field_simp
  have h_id8 :
      (-1 / xHat 0) * (xHat 0 * xHat 1) ^ 2 + (1 + b₀ - c * xHat 0 ^ 2) * xHat 1 ^ 2 + b₀ * 1 =
        1 / 16 - bivariateObjVal (xHat 0) (xHat 1) := by
    dsimp only [bivariateObjVal]
    linear_combination
      -(xHat 0 ^ 4 * h_id1) - xHat 0 ^ 2 * xHat 1 ^ 2 * h_id2 - xHat 0 ^ 3 * h_id3
      - xHat 0 * xHat 1 * h_id4 - xHat 0 ^ 2 * h_id5 - xHat 1 ^ 2 * h_id6 - xHat 1 * h_id7
      - (b₀ - xHat 0) * hunit - h_pow1 - h_pow2 + (1 - xHat 1 ^ 2) * h_pow3 - h_pow4
  have hC1 :
      (C ((-1 / xHat 0 ^ 3) * xHat 0 ^ 2 + (-1 / xHat 0) * (-1)) : MvPolynomial (Fin 2) ℝ) = 0 := by
    rw [h_id1, map_zero]
  have hC2 :
      (C ((-1 / xHat 0) * 1 + (-1 / xHat 0) * (-1)) : MvPolynomial (Fin 2) ℝ) = 0 := by
    rw [h_id2, map_zero]
  have hC3 :
      (C ((-1 / xHat 0 ^ 3) * (-2 * xHat 0 ^ 3)) : MvPolynomial (Fin 2) ℝ) = C 2 :=
    congrArg C h_id3
  have hC4 :
      (C ((-1 / xHat 0) * (-2 * xHat 0 * xHat 1) + c * (-2 * xHat 0 * xHat 1)) :
        MvPolynomial (Fin 2) ℝ) = C (1 / 4) :=
    congrArg C h_id4
  have hC5 :
      (C ((-1 / xHat 0 ^ 3) * xHat 0 ^ 4 + c * xHat 1 ^ 2 + b₀ * (-1) + (-1 / xHat 0) * 1) :
        MvPolynomial (Fin 2) ℝ) = 1 := by
    rw [h_id5, map_one]
  have hC6 :
      (C (c * xHat 0 ^ 2 + (1 + b₀ - c * xHat 0 ^ 2) * 1 + b₀ * (-1)) :
        MvPolynomial (Fin 2) ℝ) = 1 := by
    rw [h_id6, map_one]
  have hC7 :
      (C ((1 + b₀ - c * xHat 0 ^ 2) * (-2 * xHat 1)) : MvPolynomial (Fin 2) ℝ) = C (-(1 / 2)) :=
    congrArg C h_id7
  have hC8 :
      (C ((-1 / xHat 0) * (xHat 0 * xHat 1) ^ 2 + (1 + b₀ - c * xHat 0 ^ 2) * xHat 1 ^ 2 + b₀ * 1) :
        MvPolynomial (Fin 2) ℝ) = C (1 / 16 - bivariateObjVal (xHat 0) (xHat 1)) :=
    congrArg C h_id8
  simp only [map_add, map_mul, map_pow, map_neg, map_one, map_ofNat] at hC1 hC2 hC3 hC4
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat] at hC5 hC6 hC7 hC8
  rw [eval_bivariatePop_obj]
  dsimp only [bivariatePop]
  simp only [smul_eq_C_mul, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  linear_combination
    -(hC1 * X 0 ^ 4 + hC2 * X 0 ^ 2 * X 1 ^ 2 + hC3 * X 0 ^ 3 + hC4 * X 0 * X 1
      + hC5 * X 0 ^ 2 + hC6 * X 1 ^ 2 + hC7 * X 1 + hC8)

/-- **Order-2 Linear KKT Certification at Any Boundary KKT Point**: `bivariateCertMultipliers xHat`
satisfies `SatisfiesLinearDetKKT bivariatePop 2 xHat (bivariateCertMultipliers xHat)`. -/
theorem satisfiesLinearDetKKT_bivariateCertMultipliers {xHat : Fin 2 → ℝ}
    (hunit : xHat 0 ^ 2 + xHat 1 ^ 2 = 1)
    (hkkt : 24 * xHat 0 ^ 2 * xHat 1 - 2 * xHat 0 ^ 2 + 2 * xHat 0 + 1 = 0)
    (hx0 : xHat 0 ∈ Set.Icc (-1) (-9 / 10)) (hx1 : xHat 1 ∈ Set.Icc (1 / 10) (1 / 5)) :
    SatisfiesLinearDetKKT bivariatePop 2 xHat (bivariateCertMultipliers xHat) := by
  let S₀ : Finset (Finset (BoundedDegreeIndex (Fin 2) 2)) :=
    {{bivIdx0, bivIdxE1E2}, {bivIdxE1, bivIdxE1Sq}, {bivIdxE1, bivIdxE2}, {bivIdx0, bivIdxE2}}
  let S : (i : Fin 1) →
      Finset (Finset (BoundedDegreeIndex (Fin 2) (2 - polyHalfDegree (bivariatePop.con i)))) :=
    fun i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      exact {{bivLoc0}, {bivLoc1}}
  obtain ⟨hnn1, hnn2, hnn3, hnn4, hnn5⟩ := biv_cert_coeff_nonneg hkkt hx0 hx1
  refine satisfiesLinearDetKKT_of_poly_eq bivariatePop_obj_totalDegree_le_four xHat
    (bivariateCertMultipliers xHat) S₀ ?_ ?_ S ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> exact Finset.insert_nonempty _ _
  · intro I _ hnot
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    simp [bivariateCertMultipliers, h1, h2, h3, h4]
  · intro i J hJ; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl <;> exact Finset.singleton_nonempty _
  · intro i J _ hnot; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [bivariateCertMultipliers, hnot.1, hnot.2]
  · have hS₀_sum :
        (∑ I ∈ S₀, (bivariateCertMultipliers xHat).lamMom I • momCofactorPoly 2 xHat I) =
          (bivariateCertMultipliers xHat).lamMom {bivIdx0, bivIdxE1E2} •
            momCofactorPoly 2 xHat {bivIdx0, bivIdxE1E2} +
          (bivariateCertMultipliers xHat).lamMom {bivIdxE1, bivIdxE1Sq} •
            momCofactorPoly 2 xHat {bivIdxE1, bivIdxE1Sq} +
          (bivariateCertMultipliers xHat).lamMom {bivIdxE1, bivIdxE2} •
            momCofactorPoly 2 xHat {bivIdxE1, bivIdxE2} +
          (bivariateCertMultipliers xHat).lamMom {bivIdx0, bivIdxE2} •
            momCofactorPoly 2 xHat {bivIdx0, bivIdxE2} := by
      dsimp only [S₀]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair biv_pair_ne_34, ← add_assoc,
        ← add_assoc]
      · simp [biv_pair_ne_23, biv_pair_ne_24]
      · simp [biv_pair_ne_12, biv_pair_ne_13, biv_pair_ne_14]
    have hS_sum :
        (∑ i : Fin 1, ∑ J ∈ S i,
          (bivariateCertMultipliers xHat).lamLoc i J • locCofactorPoly bivariatePop 2 i xHat J) =
          (bivariateCertMultipliers xHat).lamLoc 0 {bivLoc0} •
            locCofactorPoly bivariatePop 2 0 xHat {bivLoc0} +
          (bivariateCertMultipliers xHat).lamLoc 0 {bivLoc1} •
            locCofactorPoly bivariatePop 2 0 xHat {bivLoc1} := by
      rw [Fin.sum_univ_one]
      change ∑ J ∈ ({{bivLoc0}, {bivLoc1}} : Finset _),
        (bivariateCertMultipliers xHat).lamLoc 0 J • locCofactorPoly bivariatePop 2 0 xHat J = _
      rw [Finset.sum_pair (fun h ↦ biv_ne_l0_l1 (Finset.singleton_injective h))]
    rw [hS₀_sum, hS_sum]
    have hm1 : (bivariateCertMultipliers xHat).lamMom {bivIdx0, bivIdxE1E2} = -1 / xHat 0 := by
      simp [bivariateCertMultipliers]
    have hm2 : (bivariateCertMultipliers xHat).lamMom {bivIdxE1, bivIdxE1Sq} = -1 / xHat 0 ^ 3 := by
      simp [bivariateCertMultipliers, biv_pair_ne_12.symm]
    have hm3 : (bivariateCertMultipliers xHat).lamMom {bivIdxE1, bivIdxE2} =
        (8 * xHat 1 - 1) / (8 * xHat 0 * xHat 1) := by
      simp [bivariateCertMultipliers, biv_pair_ne_13.symm, biv_pair_ne_23.symm]
    have hm4 : (bivariateCertMultipliers xHat).lamMom {bivIdx0, bivIdxE2} =
        1 + (-1 / xHat 0 - xHat 0 +
          ((8 * xHat 1 - 1) / (8 * xHat 0 * xHat 1)) * xHat 1 ^ 2 - 1) -
          ((8 * xHat 1 - 1) / (8 * xHat 0 * xHat 1)) * xHat 0 ^ 2 := by
      simp [bivariateCertMultipliers, biv_pair_ne_14.symm, biv_pair_ne_24.symm, biv_pair_ne_34.symm]
    have hl0 : (bivariateCertMultipliers xHat).lamLoc 0 {bivLoc0} =
        -1 / xHat 0 - xHat 0 + ((8 * xHat 1 - 1) / (8 * xHat 0 * xHat 1)) * xHat 1 ^ 2 - 1 := by
      simp [bivariateCertMultipliers]
    have hl1 : (bivariateCertMultipliers xHat).lamLoc 0 {bivLoc1} = -1 / xHat 0 := by
      simp [bivariateCertMultipliers, biv_ne_l0_l1.symm]
    have hk0 : polyHalfDegree (bivariatePop.con 0) ≤ 2 := by
      rw [polyHalfDegree_bivariatePop_con 0]; omega
    rw [hm1, hm2, hm3, hm4, hl0, hl1,
      momCofactorPoly_pair xHat biv_ne_0_e1e2, momCofactorPoly_pair xHat biv_ne_e1_e1sq,
      momCofactorPoly_pair xHat biv_ne_e1_e2, momCofactorPoly_pair xHat biv_ne_0_e2,
      locCofactorPoly_singleton bivariatePop hk0 xHat bivLoc0,
      locCofactorPoly_singleton bivariatePop hk0 xHat bivLoc1]
    have hv0 : monomialVec 2 xHat bivIdx0 = 1 := by simp [monomialVec_apply, bivIdx0]
    have hv1 : monomialVec 2 xHat bivIdxE1 = xHat 0 := by
      simp [monomialVec_apply, Fin.prod_univ_two, bivIdxE1]
    have hv2 : monomialVec 2 xHat bivIdxE2 = xHat 1 := by
      simp [monomialVec_apply, Fin.prod_univ_two, bivIdxE2]
    have hv1sq : monomialVec 2 xHat bivIdxE1Sq = xHat 0 ^ 2 := by
      simp [monomialVec_apply, Fin.prod_univ_two, bivIdxE1Sq]
    have hv12 : monomialVec 2 xHat bivIdxE1E2 = xHat 0 * xHat 1 := by
      simp [monomialVec_apply, Fin.prod_univ_two, bivIdxE1E2]
    have hmon0 : (monomial bivIdx0.1 (1 : ℝ)) = 1 := by simp [bivIdx0]
    have hmon1 : (monomial bivIdxE1.1 (1 : ℝ)) = X 0 := by simp [bivIdxE1, X]
    have hmon2 : (monomial bivIdxE2.1 (1 : ℝ)) = X 1 := by simp [bivIdxE2, X]
    have hmon1sq : (monomial bivIdxE1Sq.1 (1 : ℝ)) = X 0 ^ 2 := by
      simp [bivIdxE1Sq, X_pow_eq_monomial]
    have hmon12 : (monomial bivIdxE1E2.1 (1 : ℝ)) = X 0 * X 1 := by
      rw [X, X, MvPolynomial.monomial_mul_monomial]; simp [bivIdxE1E2]
    have hlmon0 : (monomial bivLoc0.1 (1 : ℝ)) = 1 := by simp [bivLoc0]
    have hlmon1 : (monomial bivLoc1.1 (1 : ℝ)) = X 0 := by simp [bivLoc1, X]
    rw [hv0, hv1, hv2, hv1sq, hv12, hmon0, hmon1, hmon2, hmon1sq, hmon12, hlmon0, hlmon1]
    exact biv_cert_poly_identity hunit hkkt hx0 hx1
  · intro I hI
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · simpa [bivariateCertMultipliers] using hnn1
    · simpa [bivariateCertMultipliers, biv_pair_ne_12.symm] using hnn2
    · simpa [bivariateCertMultipliers, biv_pair_ne_13.symm, biv_pair_ne_23.symm] using hnn3
    · simpa [bivariateCertMultipliers, biv_pair_ne_14.symm, biv_pair_ne_24.symm,
        biv_pair_ne_34.symm] using hnn5
  · intro i J hJ; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl
    · simpa [bivariateCertMultipliers] using hnn4
    · simpa [bivariateCertMultipliers, biv_ne_l0_l1.symm] using hnn1
  · intro α hα
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hα
    exfalso; rcases hα with h | h | h | h
    · have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair biv_ne_0_e1e2] at hc; omega
    · have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair biv_ne_e1_e1sq] at hc; omega
    · have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair biv_ne_e1_e2] at hc; omega
    · have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair biv_ne_0_e2] at hc; omega
  · intro i α _; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have hk0 : polyHalfDegree (bivariatePop.con 0) ≤ 2 := by
      rw [polyHalfDegree_bivariatePop_con 0]; omega
    rw [localizingDiag_candidateMomentVec_eq_eval_mul_sq bivariatePop hk0 xHat α,
      eval_bivariatePop_con]
    have hev0 : 1 - xHat 0 ^ 2 - xHat 1 ^ 2 = 0 := by linarith
    rw [hev0, zero_mul, zero_mul]

/-- Any boundary KKT point on the global minimizer arc is certified globally optimal by
`bivariateCertMultipliers`. -/
theorem isGlobalMin_of_bivariate_boundary_kkt {xHat : Fin 2 → ℝ}
    (hunit : xHat 0 ^ 2 + xHat 1 ^ 2 = 1)
    (hkkt : 24 * xHat 0 ^ 2 * xHat 1 - 2 * xHat 0 ^ 2 + 2 * xHat 0 + 1 = 0)
    (hx0 : xHat 0 ∈ Set.Icc (-1) (-9 / 10)) (hx1 : xHat 1 ∈ Set.Icc (1 / 10) (1 / 5)) :
    bivariatePop.IsGlobalMin xHat :=
  isGlobalMin_of_satisfiesLinearDetKKT
    (bivariatePop_isFeasible_iff.mpr hunit.le)
    bivariatePop_minOrder_le_two
    bivariatePop_obj_totalDegree_le_four
    (satisfiesLinearDetKKT_bivariateCertMultipliers hunit hkkt hx0 hx1)

/-! ### 3. Existence of Certified Boundary Global Minimizer & Interior Local Minimizer -/

private noncomputable def bivRefPoint : Fin 2 → ℝ := ![-992 / 1000, 125 / 1000]

private lemma bivRefPoint_isFeasible : bivariatePop.IsFeasible bivRefPoint := by
  rw [bivariatePop_isFeasible_iff]; simp [bivRefPoint]; norm_num

private lemma eval_bivariatePop_obj_bivRefPoint_lt :
    eval bivRefPoint bivariatePop.obj < -98 / 100 := by
  rw [eval_bivariatePop_obj]; simp [bivRefPoint, bivariateObjVal]; norm_num

private lemma biv_obj_lower_bound_of_ge (x₀ x₁ : ℝ) (hx₀ : -9 / 10 ≤ x₀) :
    -98 / 100 < bivariateObjVal x₀ x₁ := by
  dsimp only [bivariateObjVal]
  have hsq : 0 ≤ (x₁ + (x₀ - 2) / 8) ^ 2 := sq_nonneg _
  by_cases hnonneg : 0 ≤ x₀
  · nlinarith [sq_nonneg x₀]
  · push Not at hnonneg
    nlinarith [sq_nonneg x₀]

private noncomputable def bivCircleArc (x₀ x₁ : ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![((1 - t ^ 2) * x₀ - 2 * t * x₁) / (1 + t ^ 2),
    ((1 - t ^ 2) * x₁ + 2 * t * x₀) / (1 + t ^ 2)]

private lemma bivCircleArc_isFeasible {x₀ x₁ : ℝ} (hunit : x₀ ^ 2 + x₁ ^ 2 = 1) (t : ℝ) :
    bivariatePop.IsFeasible (bivCircleArc x₀ x₁ t) := by
  rw [bivariatePop_isFeasible_iff]; dsimp only [bivCircleArc]; simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have heq :
      (((1 - t ^ 2) * x₀ - 2 * t * x₁) / (1 + t ^ 2)) ^ 2 +
        (((1 - t ^ 2) * x₁ + 2 * t * x₀) / (1 + t ^ 2)) ^ 2 = 1 := by
    field_simp
    linear_combination (1 + t ^ 2) ^ 2 * hunit
  linarith

private lemma biv_circle_kkt_of_min {x₀ x₁ : ℝ} (hunit : x₀ ^ 2 + x₁ ^ 2 = 1)
    (hmin : ∀ t : ℝ, bivariateObjVal x₀ x₁ ≤ eval (bivCircleArc x₀ x₁ t) bivariatePop.obj) :
    24 * x₀ ^ 2 * x₁ - 2 * x₀ ^ 2 + 2 * x₀ + 1 = 0 := by
  let c₁ : ℝ := -(1 / 2) * (24 * x₀ ^ 2 * x₁ - 2 * x₀ ^ 2 + 2 * x₀ + 1)
  let c₂ : ℝ := (-12 * x₀ ^ 3 + 24 * x₀ * x₁ ^ 2) - 2 * x₀ * x₁ + x₁
  let c₃ : ℝ := (24 * x₀ ^ 2 * x₁ - 16 * x₁ ^ 3) - 2 * x₀
  let c₄ : ℝ := -24 * x₀ * x₁ ^ 2 - 2 * x₀ * x₁ + 2 * x₁
  let c₅ : ℝ := -12 * x₀ ^ 2 * x₁ - (1 / 2) * (x₀ ^ 2 - x₁ ^ 2) - x₀
  let c₆ : ℝ := -4 * x₀ ^ 3 + x₁
  have hobj0 :
      bivariateObjVal x₀ x₁ = 2 * x₀ ^ 3 + 1 + (1 / 4) * x₀ * x₁ - (1 / 2) * x₁ + 1 / 16 := by
    dsimp only [bivariateObjVal]; linear_combination hunit
  have hc1 : c₁ = -12 * x₀ ^ 2 * x₁ + (1 / 2) * (x₀ ^ 2 - x₁ ^ 2) - x₀ := by
    dsimp only [c₁]; linear_combination (1 / 2) * hunit
  have hpoly : ∀ t : ℝ,
      (1 + t ^ 2) ^ 3 * (eval (bivCircleArc x₀ x₁ t) bivariatePop.obj - bivariateObjVal x₀ x₁) =
        t * (c₁ + t * (c₂ + c₃ * t + c₄ * t ^ 2 + c₅ * t ^ 3 + c₆ * t ^ 4)) := by
    intro t
    rw [eval_bivariatePop_obj, hobj0, hc1]
    dsimp only [bivCircleArc, bivariateObjVal, c₂, c₃, c₄, c₅, c₆]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have h16 :
        16 * ((1 + t ^ 2) ^ 3 *
          ((2 * (((1 - t ^ 2) * x₀ - 2 * t * x₁) / (1 + t ^ 2)) ^ 3 +
              (((1 - t ^ 2) * x₀ - 2 * t * x₁) / (1 + t ^ 2)) ^ 2 +
              (1 / 4) * (((1 - t ^ 2) * x₀ - 2 * t * x₁) / (1 + t ^ 2)) *
                (((1 - t ^ 2) * x₁ + 2 * t * x₀) / (1 + t ^ 2)) +
              (((1 - t ^ 2) * x₁ + 2 * t * x₀) / (1 + t ^ 2)) ^ 2 -
              (1 / 2) * (((1 - t ^ 2) * x₁ + 2 * t * x₀) / (1 + t ^ 2)) + 1 / 16) -
            (2 * x₀ ^ 3 + 1 + (1 / 4) * x₀ * x₁ - (1 / 2) * x₁ + 1 / 16))) =
        16 * (t * ((-12 * x₀ ^ 2 * x₁ + (1 / 2) * (x₀ ^ 2 - x₁ ^ 2) - x₀) +
          t * ((-12 * x₀ ^ 3 + 24 * x₀ * x₁ ^ 2 - 2 * x₀ * x₁ + x₁) +
            (24 * x₀ ^ 2 * x₁ - 16 * x₁ ^ 3 - 2 * x₀) * t +
            (-24 * x₀ * x₁ ^ 2 - 2 * x₀ * x₁ + 2 * x₁) * t ^ 2 +
            (-12 * x₀ ^ 2 * x₁ - (1 / 2) * (x₀ ^ 2 - x₁ ^ 2) - x₀) * t ^ 3 +
            (-4 * x₀ ^ 3 + x₁) * t ^ 4))) := by
      field_simp
      linear_combination 128 * (1 + t ^ 2) ^ 3 * hunit
    linarith
  have hnonneg : ∀ t : ℝ,
      0 ≤ t * (c₁ + t * (c₂ + c₃ * t + c₄ * t ^ 2 + c₅ * t ^ 3 + c₆ * t ^ 4)) := fun t ↦ by
    rw [← hpoly t]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hmin t))
  have hc₁0 : c₁ = 0 := by
    by_contra hne
    let M : ℝ := |c₂| + |c₃| + |c₄| + |c₅| + |c₆| + 1
    have hM_pos : 0 < M := by
      dsimp only [M]
      linarith [abs_nonneg c₂, abs_nonneg c₃, abs_nonneg c₄, abs_nonneg c₅, abs_nonneg c₆]
    let δ : ℝ := min 1 (|c₁| / (2 * M))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (abs_pos.mpr hne) (by linarith))
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    have hδ_le_div : δ ≤ |c₁| / (2 * M) := min_le_right _ _
    let t : ℝ := if 0 < c₁ then -δ else δ
    have ht_abs : |t| = δ := by
      dsimp only [t]; split_ifs <;> simp [abs_of_pos hδ_pos]
    have hc₁t : c₁ * t = -(|c₁| * δ) := by
      dsimp only [t]; split_ifs with hpos
      · rw [abs_of_pos hpos]; ring
      · rw [abs_of_nonpos (not_lt.mp hpos)]; ring
    have hq_bound : |c₂ + c₃ * t + c₄ * t ^ 2 + c₅ * t ^ 3 + c₆ * t ^ 4| ≤ M := by
      have ht1 : |t| ≤ 1 := ht_abs ▸ hδ_le_one
      have ht2 : |t ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg t) ht1
      have ht3 : |t ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg t) ht1
      have ht4 : |t ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg t) ht1
      calc |c₂ + c₃ * t + c₄ * t ^ 2 + c₅ * t ^ 3 + c₆ * t ^ 4|
          ≤ |c₂ + c₃ * t + c₄ * t ^ 2 + c₅ * t ^ 3| + |c₆ * t ^ 4| := abs_add_le _ _
        _ ≤ |c₂ + c₃ * t + c₄ * t ^ 2| + |c₅ * t ^ 3| + |c₆ * t ^ 4| := by
            linarith [abs_add_le (c₂ + c₃ * t + c₄ * t ^ 2) (c₅ * t ^ 3)]
        _ ≤ |c₂ + c₃ * t| + |c₄ * t ^ 2| + |c₅ * t ^ 3| + |c₆ * t ^ 4| := by
            linarith [abs_add_le (c₂ + c₃ * t) (c₄ * t ^ 2)]
        _ ≤ |c₂| + |c₃ * t| + |c₄ * t ^ 2| + |c₅ * t ^ 3| + |c₆ * t ^ 4| := by
            linarith [abs_add_le c₂ (c₃ * t)]
        _ = |c₂| + |c₃| * |t| + |c₄| * |t ^ 2| + |c₅| * |t ^ 3| + |c₆| * |t ^ 4| := by
            simp only [abs_mul]
        _ ≤ |c₂| + |c₃| * 1 + |c₄| * 1 + |c₅| * 1 + |c₆| * 1 := by
            nlinarith [abs_nonneg c₃, abs_nonneg c₄, abs_nonneg c₅, abs_nonneg c₆]
        _ ≤ M := by dsimp only [M]; linarith
    have ht2_quad :
        t * (c₁ + t * (c₂ + c₃ * t + c₄ * t ^ 2 + c₅ * t ^ 3 + c₆ * t ^ 4)) < 0 := by
      have hsq_term :
          t ^ 2 * (c₂ + c₃ * t + c₄ * t ^ 2 + c₅ * t ^ 3 + c₆ * t ^ 4) ≤ δ ^ 2 * M := by
        calc t ^ 2 * (c₂ + c₃ * t + c₄ * t ^ 2 + c₅ * t ^ 3 + c₆ * t ^ 4)
            ≤ |t ^ 2 * (c₂ + c₃ * t + c₄ * t ^ 2 + c₅ * t ^ 3 + c₆ * t ^ 4)| := le_abs_self _
          _ = |t| ^ 2 * |c₂ + c₃ * t + c₄ * t ^ 2 + c₅ * t ^ 3 + c₆ * t ^ 4| := by
              rw [abs_mul, abs_pow]
          _ ≤ δ ^ 2 * M := by
              rw [ht_abs]; exact mul_le_mul_of_nonneg_left hq_bound (sq_nonneg δ)
      have hMδ : δ * M ≤ |c₁| / 2 := by
        have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * M)).mp hδ_le_div
        linarith
      have h_expand :
          t * (c₁ + t * (c₂ + c₃ * t + c₄ * t ^ 2 + c₅ * t ^ 3 + c₆ * t ^ 4)) =
            c₁ * t + t ^ 2 * (c₂ + c₃ * t + c₄ * t ^ 2 + c₅ * t ^ 3 + c₆ * t ^ 4) := by ring
      rw [h_expand, hc₁t]
      nlinarith [abs_pos.mpr hne]
    linarith [hnonneg t]
  dsimp only [c₁] at hc₁0; linarith

/-- **Existence of Exact Certified Boundary Global Minimizer (`Table II`)**: compactness of the
unit disk yields an exact global minimizer `xHat` on the boundary arc
`xHat 0 ∈ [-1, -9 / 10]`, `xHat 1 ∈ [1 / 10, 1 / 5]` that is certified globally optimal by an
order-`2` linear KKT certificate. -/
theorem exists_certified_bivariate_globalMin :
    ∃ xHat : Fin 2 → ℝ,
      xHat 0 ∈ Set.Icc (-1) (-9 / 10) ∧
      xHat 1 ∈ Set.Icc (1 / 10) (1 / 5) ∧
      xHat 0 ^ 2 + xHat 1 ^ 2 = 1 ∧
      24 * xHat 0 ^ 2 * xHat 1 - 2 * xHat 0 ^ 2 + 2 * xHat 0 + 1 = 0 ∧
      (∃ μ : DetKKTMultipliers bivariatePop 2, SatisfiesLinearDetKKT bivariatePop 2 xHat μ) ∧
      bivariatePop.IsGlobalMin xHat := by
  have hclosed : IsClosed bivariatePop.feasibleSet := by
    have hset : bivariatePop.feasibleSet = {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1} :=
      Set.ext fun _ ↦ bivariatePop_isFeasible_iff
    rw [hset]
    exact isClosed_le
      (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
  have hsub : bivariatePop.feasibleSet ⊆ Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
    intro x hx
    have hdisk : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := bivariatePop_isFeasible_iff.mp hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> rw [Real.norm_eq_abs, abs_le] <;> dsimp <;> constructor <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hcomp : IsCompact bivariatePop.feasibleSet :=
    (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset hclosed hsub
  have hcont : Continuous (fun x : Fin 2 → ℝ ↦ eval x bivariatePop.obj) := by
    have hfun : (fun x : Fin 2 → ℝ ↦ eval x bivariatePop.obj) =
        fun x ↦ bivariateObjVal (x 0) (x 1) := funext eval_bivariatePop_obj
    rw [hfun]; dsimp only [bivariateObjVal]
    fun_prop
  obtain ⟨xHat, hxHat_mem, hxHat_min⟩ :=
    hcomp.exists_isMinOn ⟨bivRefPoint, bivRefPoint_isFeasible⟩ hcont.continuousOn
  have hglob : bivariatePop.IsGlobalMin xHat := ⟨hxHat_mem, hxHat_min⟩
  have hdisk : xHat 0 ^ 2 + xHat 1 ^ 2 ≤ 1 := bivariatePop_isFeasible_iff.mp hxHat_mem
  have hval_lt : bivariateObjVal (xHat 0) (xHat 1) < -98 / 100 := by
    rw [← eval_bivariatePop_obj]
    exact (hxHat_min bivRefPoint_isFeasible).trans_lt eval_bivariatePop_obj_bivRefPoint_lt
  have hx0_lt : xHat 0 < -9 / 10 := by
    by_contra hge; push Not at hge
    linarith [biv_obj_lower_bound_of_ge (xHat 0) (xHat 1) hge]
  have hx0_ge : -1 ≤ xHat 0 := by nlinarith [sq_nonneg (xHat 1)]
  have hx0_mem : xHat 0 ∈ Set.Icc (-1) (-9 / 10) := ⟨hx0_ge, hx0_lt.le⟩
  have hunit : xHat 0 ^ 2 + xHat 1 ^ 2 = 1 := by
    by_contra hne
    have hstrict : xHat 0 ^ 2 + xHat 1 ^ 2 < 1 := lt_of_le_of_ne hdisk hne
    have hx0_gt : -1 < xHat 0 := by nlinarith [sq_nonneg (xHat 1)]
    let δ : ℝ := min ((1 - (xHat 0 ^ 2 + xHat 1 ^ 2)) / 4) ((xHat 0 + 1) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    let x' : Fin 2 → ℝ := ![xHat 0 - δ, xHat 1]
    have hx'_feas : bivariatePop.IsFeasible x' := by
      rw [bivariatePop_isFeasible_iff]; simp only [x', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hδ1 : δ ≤ (1 - (xHat 0 ^ 2 + xHat 1 ^ 2)) / 4 := min_le_left _ _
      have hδ2 : δ ≤ (xHat 0 + 1) / 2 := min_le_right _ _
      nlinarith [sq_nonneg (xHat 0), sq_nonneg (xHat 1)]
    have hle : eval xHat bivariatePop.obj ≤ eval x' bivariatePop.obj := hxHat_min hx'_feas
    rw [eval_bivariatePop_obj, eval_bivariatePop_obj] at hle
    simp only [x', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    have hδ2 : δ ≤ (xHat 0 + 1) / 2 := min_le_right _ _
    have hx1_ge : -1 / 2 ≤ xHat 1 := by nlinarith [sq_nonneg (xHat 0 + 9 / 10)]
    have hfactor :
        0 < 2 * (3 * xHat 0 ^ 2 - 3 * xHat 0 * δ + δ ^ 2) +
          (2 * xHat 0 - δ) + (1 / 4) * xHat 1 := by
      nlinarith [sq_nonneg (xHat 0 + 9 / 10)]
    have hdiff :
        bivariateObjVal (xHat 0) (xHat 1) - bivariateObjVal (xHat 0 - δ) (xHat 1) =
          δ * (2 * (3 * xHat 0 ^ 2 - 3 * xHat 0 * δ + δ ^ 2) +
            (2 * xHat 0 - δ) + (1 / 4) * xHat 1) := by
      dsimp only [bivariateObjVal]; ring
    linarith [mul_pos hδ_pos hfactor]
  have hkkt : 24 * xHat 0 ^ 2 * xHat 1 - 2 * xHat 0 ^ 2 + 2 * xHat 0 + 1 = 0 :=
    biv_circle_kkt_of_min hunit fun t ↦ by
      rw [← eval_bivariatePop_obj]
      exact hxHat_min (bivCircleArc_isFeasible hunit t)
  have hx1_mem : xHat 1 ∈ Set.Icc (1 / 10) (1 / 5) := by
    have hsq : 0 ≤ (xHat 0 + 1) ^ 2 := sq_nonneg _
    have hx0_sq_pos : 0 < 3 * xHat 0 ^ 2 := by nlinarith [hx0_lt]
    have h1_le : xHat 1 ≤ 1 / 5 := by nlinarith [hx0_lt]
    have h1_ge : 1 / 10 ≤ xHat 1 := by nlinarith [hx0_ge, hx0_lt]
    exact ⟨h1_ge, h1_le⟩
  exact ⟨xHat, hx0_mem, hx1_mem, hunit, hkkt,
    ⟨bivariateCertMultipliers xHat,
      satisfiesLinearDetKKT_bivariateCertMultipliers hunit hkkt hx0_mem hx1_mem⟩,
    hglob⟩

/-! ### 4. Exact Interior Local Minimizer (`Table II`) -/

/-- Exact analytical interior local minimizer
`((-63 + √2433) / 384, 1 / 4 - (-63 + √2433) / 3072)` of `bivariatePop`, approximated by
`(-0.036, 0.254)` in Table II (`cdc.tex:586`). -/
noncomputable def bivariateLocalMin : Fin 2 → ℝ :=
  ![(-63 + Real.sqrt 2433) / 384, 1 / 4 - (-63 + Real.sqrt 2433) / 3072]

private lemma sqrt_2433_bounds : 49 < Real.sqrt 2433 ∧ Real.sqrt 2433 < 50 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma bivariateLocalMin_coord_bounds :
    bivariateLocalMin 0 ∈ Set.Ioo (-1 / 10) 0 ∧
      bivariateLocalMin 1 ∈ Set.Ioo (1 / 4) (3 / 10) := by
  obtain ⟨hlo, hhi⟩ := sqrt_2433_bounds
  simp only [bivariateLocalMin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Set.mem_Ioo]
  constructor <;> constructor <;> linarith

private lemma bivariateLocalMin_stat :
    192 * bivariateLocalMin 0 ^ 2 + 63 * bivariateLocalMin 0 + 2 = 0 ∧
      bivariateLocalMin 1 = 1 / 4 - bivariateLocalMin 0 / 8 := by
  have hsq : Real.sqrt 2433 ^ 2 = 2433 := Real.sq_sqrt (by norm_num)
  simp only [bivariateLocalMin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨?_, by ring⟩
  linear_combination (1 / 768) * hsq

/-- `bivariateLocalMin` lies strictly in the interior of the unit disk (`x_0^2 + x_1^2 < 1`),
hence is feasible for `bivariatePop`. -/
theorem bivariateLocalMin_isFeasible : bivariatePop.IsFeasible bivariateLocalMin := by
  rw [bivariatePop_isFeasible_iff]
  obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ := bivariateLocalMin_coord_bounds
  nlinarith

/-- `bivariateLocalMin` is a local minimizer of `bivariatePop` (with positive definite Hessian
at a strictly interior critical point). -/
theorem bivariateLocalMin_isLocalMin : bivariatePop.IsLocalMin bivariateLocalMin := by
  refine ⟨bivariateLocalMin_isFeasible, ?_⟩
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
  refine Filter.eventually_of_mem
    (Metric.ball_mem_nhds bivariateLocalMin (by norm_num : (0 : ℝ) < 1 / 8)) ?_
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 8)] at hx
  have hh0 : |x 0 - bivariateLocalMin 0| < 1 / 8 := by
    simpa [Real.norm_eq_abs] using hx 0
  obtain ⟨hstat0, hstat1⟩ := bivariateLocalMin_stat
  obtain ⟨⟨h0a, _⟩, _⟩ := bivariateLocalMin_coord_bounds
  dsimp only
  rw [eval_bivariatePop_obj, eval_bivariatePop_obj]
  set x₀ := bivariateLocalMin 0
  set x₁ := bivariateLocalMin 1
  set h₀ := x 0 - x₀
  set h₁ := x 1 - x₁
  have hx_eq0 : x 0 = x₀ + h₀ := by ring
  have hx_eq1 : x 1 = x₁ + h₁ := by ring
  have hdiff :
      bivariateObjVal (x 0) (x 1) - bivariateObjVal x₀ x₁ =
        (h₁ + h₀ / 8) ^ 2 + (6 * x₀ + 63 / 64 + 2 * h₀) * h₀ ^ 2 := by
    rw [hx_eq0, hx_eq1]; dsimp only [bivariateObjVal]
    linear_combination (h₀ / 32) * hstat0 + (2 * h₁ + h₀ / 4) * hstat1
  have hpos_coeff : 0 < 6 * x₀ + 63 / 64 + 2 * h₀ := by
    obtain ⟨hh0_lo, _⟩ := abs_lt.mp hh0
    linarith
  have hnonneg : 0 ≤ (h₁ + h₀ / 8) ^ 2 + (6 * x₀ + 63 / 64 + 2 * h₀) * h₀ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hpos_coeff.le (sq_nonneg _))
  linarith

/-- `bivariateLocalMin` is not a global minimizer of `bivariatePop` (compare with the Table II
global candidate `(-0.992, 0.125)`). -/
theorem bivariateLocalMin_not_isGlobalMin : ¬ bivariatePop.IsGlobalMin bivariateLocalMin := by
  intro hglob
  obtain ⟨⟨h0a, h0b⟩, _⟩ := bivariateLocalMin_coord_bounds
  obtain ⟨_, hstat1⟩ := bivariateLocalMin_stat
  have hloc_gt : -98 / 100 < eval bivariateLocalMin bivariatePop.obj := by
    rw [eval_bivariatePop_obj, hstat1]
    dsimp only [bivariateObjVal]
    nlinarith [sq_nonneg (bivariateLocalMin 0)]
  linarith [hglob.eval_le bivRefPoint_isFeasible, eval_bivariatePop_obj_bivRefPoint_lt]

/-- For every relaxation order `d ≥ 2`, the order-`d` linear determinant KKT system is
infeasible at `bivariateLocalMin`. -/
theorem not_satisfiesLinearDetKKT_bivariateLocalMin (d : ℕ) (hd : 2 ≤ d)
    (μ : DetKKTMultipliers bivariatePop d) :
    ¬ SatisfiesLinearDetKKT bivariatePop d bivariateLocalMin μ := by
  intro hKKT
  have hd_min : bivariatePop.minOrder ≤ d := bivariatePop_minOrder_le_two.trans hd
  have hdeg : bivariatePop.obj.totalDegree ≤ 2 * d :=
    bivariatePop_obj_totalDegree_le_four.trans (by omega)
  exact bivariateLocalMin_not_isGlobalMin
    (isGlobalMin_of_satisfiesLinearDetKKT bivariateLocalMin_isFeasible hd_min hdeg hKKT)

end Papers.arxiv_2101_00621
