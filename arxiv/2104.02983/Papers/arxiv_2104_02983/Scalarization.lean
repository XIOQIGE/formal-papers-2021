module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: My A. Vu, Nam H. Nguyen, Hanh Le T. Nguyen,
   Anh N. Ta, Mong H. Nguyen, "Optimal fire allocation in a combat model of mixed NCW type",
   arXiv:2104.02983, https://arxiv.org/abs/2104.02983. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2104_02983.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Multiobjective Scalarization and Second-Order Linear Comparison

This module formalizes under standard Lean axioms the multiobjective fire-allocation
scalarization on the `2`-simplex `admissibleAllocations` and the second-order linear differential
inequality comparison theorem supporting the mixed Network Centric Warfare (NCW) combat model of
Vu, Nguyen, Nguyen, Ta, and Nguyen (`arXiv:2104.02983`).

## Main declarations

- `Papers.arxiv_2104_02983.quadCouplingCoeff`,
  `Papers.arxiv_2104_02983.quadCouplingCoeff_nonneg`: quadratic coupling parameter
  `β_R * β_N * (α_c - α_d) / N₀` and its nonnegativity.
- `Papers.arxiv_2104_02983.biobjCost`, `Papers.arxiv_2104_02983.isEfficient_biobjCost`,
  `Papers.arxiv_2104_02983.isMinOn_weightedObj_biobjCost`: bi-objective Pareto efficiency and
  weighted-sum scalarization optimality on `admissibleAllocations`.
- `Papers.arxiv_2104_02983.weightedScalarObj`,
  `Papers.arxiv_2104_02983.weightedScalarObjReduced`,
  `Papers.arxiv_2104_02983.weightedScalarObj_eq_reduced`,
  `Papers.arxiv_2104_02983.weightedScalarObj_ge_optimal`,
  `Papers.arxiv_2104_02983.weightedScalarObj_case1` through `weightedScalarObj_case5`: explicit
  weighted-sum scalarization bounds across the five strict threatening-rate orderings.
- `Papers.arxiv_2104_02983.second_order_linear_ineq_nonneg`: second-order linear differential
  inequality comparison (`u'' ≥ k^2 u` with `u(0) = u'(0) = 0` implies `u ≥ 0` and `u' ≥ 0` on
  `[0, T]`).

## Source correspondence

Anchored to `BvsARN.tex` (Section 2.2):

- ``: `admissibleAllocations` (from `Defs.lean`).
- ``: `quadCouplingCoeff`, `biobjCost`, `isEfficient_biobjCost`.
- ``, ``: `weightedScalarObj`, `weightedScalarObjReduced`,
  `weightedScalarObj_eq_reduced`, `isMinOn_weightedObj_biobjCost`, `weightedScalarObj_ge_optimal`,
  `weightedScalarObj_case1`–`weightedScalarObj_case5`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02983

/-! ### Quadratic coupling coefficient -/

/-- Quadratic coupling coefficient `β_R * β_N * (α_c - α_d) / N₀` appearing in the integrated
second-order combat equation. -/
noncomputable def quadCouplingCoeff (βR βN αc αd N₀ : ℝ) : ℝ :=
  βR * βN * (αc - αd) / N₀

/-- Definitional equality for `quadCouplingCoeff`. -/
theorem quadCouplingCoeff_def (βR βN αc αd N₀ : ℝ) :
    quadCouplingCoeff βR βN αc αd N₀ = βR * βN * (αc - αd) / N₀ := rfl

/-- Evaluation lemma for `quadCouplingCoeff`. -/
@[simp, grind =]
theorem quadCouplingCoeff_apply (βR βN αc αd N₀ : ℝ) :
    quadCouplingCoeff βR βN αc αd N₀ = βR * βN * (αc - αd) / N₀ := rfl

/-- Nonnegativity of `quadCouplingCoeff` under nonnegative attrition rates, `α_d ≤ α_c`, and
nonnegative initial supply `N₀`. -/
theorem quadCouplingCoeff_nonneg {βR βN αc αd N₀ : ℝ}
    (hβR : 0 ≤ βR) (hβN : 0 ≤ βN) (hα : αd ≤ αc) (hN₀ : 0 ≤ N₀) :
    0 ≤ quadCouplingCoeff βR βN αc αd N₀ :=
  div_nonneg (mul_nonneg (mul_nonneg hβR hβN) (sub_nonneg.mpr hα)) hN₀

/-! ### Bi-objective Pareto efficiency and weighted-sum scalarization -/

/-- Bi-objective cost map `π ↦ (a * π₀ * π₁, -(b₁ * π₀ + b₂ * π₁ + b₃ * π₂))` on `Fin 3 → ℝ`,
simultaneously minimizing the quadratic coupling term and maximizing the linear threatening-rate
combination. -/
noncomputable def biobjCost (a b₁ b₂ b₃ : ℝ) (π : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![a * π 0 * π 1, -(b₁ * π 0 + b₂ * π 1 + b₃ * π 2)]

/-- Definitional equality for `biobjCost`. -/
theorem biobjCost_def (a b₁ b₂ b₃ : ℝ) (π : Fin 3 → ℝ) :
    biobjCost a b₁ b₂ b₃ π = ![a * π 0 * π 1, -(b₁ * π 0 + b₂ * π 1 + b₃ * π 2)] := rfl

/-- First criterion evaluation for `biobjCost`. -/
@[simp, grind =]
theorem biobjCost_zero (a b₁ b₂ b₃ : ℝ) (π : Fin 3 → ℝ) :
    biobjCost a b₁ b₂ b₃ π 0 = a * π 0 * π 1 := rfl

/-- Second criterion evaluation for `biobjCost`. -/
@[simp, grind =]
theorem biobjCost_one (a b₁ b₂ b₃ : ℝ) (π : Fin 3 → ℝ) :
    biobjCost a b₁ b₂ b₃ π 1 = -(b₁ * π 0 + b₂ * π 1 + b₃ * π 2) := rfl

/-- When `0 ≤ a`, any allocation `πStar` with `πStar 0 * πStar 1 = 0` minimizes the first criterion
`a * π₀ * π₁` over `admissibleAllocations`. -/
theorem isMinOn_biobjCost_zero {a b₁ b₂ b₃ : ℝ} (ha : 0 ≤ a) {πStar : Fin 3 → ℝ}
    (hprod : πStar 0 * πStar 1 = 0) :
    IsMinOn (fun π ↦ biobjCost a b₁ b₂ b₃ π 0) admissibleAllocations πStar := by
  intro π hπ
  have hπ' := mem_admissibleAllocations_iff.mp hπ
  simp only [biobjCost_zero]
  have hzero : a * πStar 0 * πStar 1 = 0 := by
    rw [mul_assoc, hprod, mul_zero]
  rw [hzero]
  exact mul_nonneg (mul_nonneg ha (hπ'.1 0).1) (hπ'.1 1).1

/-- Any allocation `πStar` whose linear threatening-rate combination attains
`max b₁ (max b₂ b₃)` minimizes the second criterion `-(b₁ * π₀ + b₂ * π₁ + b₃ * π₂)` over
`admissibleAllocations`. -/
theorem isMinOn_biobjCost_one {a b₁ b₂ b₃ : ℝ} {πStar : Fin 3 → ℝ}
    (hlin : b₁ * πStar 0 + b₂ * πStar 1 + b₃ * πStar 2 = max b₁ (max b₂ b₃)) :
    IsMinOn (fun π ↦ biobjCost a b₁ b₂ b₃ π 1) admissibleAllocations πStar := by
  intro π hπ
  have hπ' := mem_admissibleAllocations_iff.mp hπ
  simp only [biobjCost_one, neg_le_neg_iff, hlin]
  set M : ℝ := max b₁ (max b₂ b₃)
  have hb₁ : b₁ ≤ M := le_max_left b₁ (max b₂ b₃)
  have hb₂ : b₂ ≤ M := le_max_of_le_right (le_max_left b₂ b₃)
  have hb₃ : b₃ ≤ M := le_max_of_le_right (le_max_right b₂ b₃)
  have hsum : π 0 + π 1 + π 2 = 1 := by
    simpa only [Fin.sum_univ_three] using hπ'.2
  calc
    b₁ * π 0 + b₂ * π 1 + b₃ * π 2
      ≤ M * π 0 + M * π 1 + M * π 2 := by
        gcongr
        · exact (hπ'.1 0).1
        · exact (hπ'.1 1).1
        · exact (hπ'.1 2).1
    _ = M * (π 0 + π 1 + π 2) := by ring
    _ = M := by rw [hsum, mul_one]

/-- Any feasible allocation `πStar ∈ admissibleAllocations` with `πStar 0 * πStar 1 = 0` and
`b₁ * πStar 0 + b₂ * πStar 1 + b₃ * πStar 2 = max b₁ (max b₂ b₃)` is Pareto efficient for
`biobjCost a b₁ b₂ b₃` on `admissibleAllocations` whenever `0 ≤ a`. -/
theorem isEfficient_biobjCost {a b₁ b₂ b₃ : ℝ} (ha : 0 ≤ a) {πStar : Fin 3 → ℝ}
    (hmem : πStar ∈ admissibleAllocations) (hprod : πStar 0 * πStar 1 = 0)
    (hlin : b₁ * πStar 0 + b₂ * πStar 1 + b₃ * πStar 2 = max b₁ (max b₂ b₃)) :
    Multiobjective.IsEfficient admissibleAllocations (biobjCost a b₁ b₂ b₃) πStar := by
  refine Multiobjective.isEfficient_of_forall_isMinOn hmem fun i ↦ ?_
  fin_cases i
  · exact isMinOn_biobjCost_zero ha hprod
  · exact isMinOn_biobjCost_one hlin

/-- Any allocation `πStar` with `πStar 0 * πStar 1 = 0` and
`b₁ * πStar 0 + b₂ * πStar 1 + b₃ * πStar 2 = max b₁ (max b₂ b₃)` minimizes the convex
weighted-sum scalarization `weightedObj ![lam, 1 - lam] (biobjCost a b₁ b₂ b₃)` over
`admissibleAllocations` for every weight `lam ∈ [0, 1]`. -/
theorem isMinOn_weightedObj_biobjCost {a b₁ b₂ b₃ lam : ℝ} (ha : 0 ≤ a)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {πStar : Fin 3 → ℝ}
    (hprod : πStar 0 * πStar 1 = 0)
    (hlin : b₁ * πStar 0 + b₂ * πStar 1 + b₃ * πStar 2 = max b₁ (max b₂ b₃)) :
    IsMinOn (Multiobjective.weightedObj ![lam, 1 - lam] (biobjCost a b₁ b₂ b₃))
      admissibleAllocations πStar := by
  refine Multiobjective.isMinOn_weightedObj_of_forall_isMinOn (fun i ↦ ?_) (fun i ↦ ?_)
  · fin_cases i
    · exact hlam.1
    · exact sub_nonneg.mpr hlam.2
  · fin_cases i
    · exact isMinOn_biobjCost_zero ha hprod
    · exact isMinOn_biobjCost_one hlin

/-! ### Explicit weighted-sum scalarization and case analysis -/

/-- Weighted-sum scalar objective `λ * (a * x * y) - (1 - λ) * (b₁ * x + b₂ * y + b₃ * z)` in
coordinates `(x, y, z) = (π₁, π₂, π₃)`. -/
noncomputable def weightedScalarObj (a b₁ b₂ b₃ lam x y z : ℝ) : ℝ :=
  lam * (a * x * y) - (1 - lam) * (b₁ * x + b₂ * y + b₃ * z)

/-- Definitional equality for `weightedScalarObj`. -/
theorem weightedScalarObj_def (a b₁ b₂ b₃ lam x y z : ℝ) :
    weightedScalarObj a b₁ b₂ b₃ lam x y z =
      lam * (a * x * y) - (1 - lam) * (b₁ * x + b₂ * y + b₃ * z) := rfl

/-- Evaluation lemma for `weightedScalarObj`. -/
@[simp, grind =]
theorem weightedScalarObj_apply (a b₁ b₂ b₃ lam x y z : ℝ) :
    weightedScalarObj a b₁ b₂ b₃ lam x y z =
      lam * (a * x * y) - (1 - lam) * (b₁ * x + b₂ * y + b₃ * z) := rfl

/-- Reduced weighted-sum scalar objective obtained by eliminating `x = 1 - y - z` on the unit
simplex hyperplane. -/
noncomputable def weightedScalarObjReduced (a b₁ b₂ b₃ lam y z : ℝ) : ℝ :=
  lam * (1 - y - z) * a * y - (1 - lam) * (b₁ + (b₂ - b₁) * y + (b₃ - b₁) * z)

/-- Definitional equality for `weightedScalarObjReduced`. -/
theorem weightedScalarObjReduced_def (a b₁ b₂ b₃ lam y z : ℝ) :
    weightedScalarObjReduced a b₁ b₂ b₃ lam y z =
      lam * (1 - y - z) * a * y - (1 - lam) * (b₁ + (b₂ - b₁) * y + (b₃ - b₁) * z) := rfl

/-- Evaluation lemma for `weightedScalarObjReduced`. -/
@[simp, grind =]
theorem weightedScalarObjReduced_apply (a b₁ b₂ b₃ lam y z : ℝ) :
    weightedScalarObjReduced a b₁ b₂ b₃ lam y z =
      lam * (1 - y - z) * a * y - (1 - lam) * (b₁ + (b₂ - b₁) * y + (b₃ - b₁) * z) := rfl

/-- Bridge expressing `Multiobjective.weightedObj ![lam, 1 - lam] (biobjCost a b₁ b₂ b₃) π` in
terms of `weightedScalarObj`. -/
theorem weightedObj_biobjCost_eq_weightedScalarObj (a b₁ b₂ b₃ lam : ℝ) (π : Fin 3 → ℝ) :
    Multiobjective.weightedObj ![lam, 1 - lam] (biobjCost a b₁ b₂ b₃) π =
      weightedScalarObj a b₁ b₂ b₃ lam (π 0) (π 1) (π 2) := by
  simp only [Multiobjective.weightedObj_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    biobjCost_zero, biobjCost_one, weightedScalarObj_apply]
  ring

/-- Equality between `weightedScalarObj` and `weightedScalarObjReduced` on the unit-sum plane
`x + y + z = 1`. -/
theorem weightedScalarObj_eq_reduced (a b₁ b₂ b₃ lam x y z : ℝ) (hsum : x + y + z = 1) :
    weightedScalarObj a b₁ b₂ b₃ lam x y z =
      weightedScalarObjReduced a b₁ b₂ b₃ lam y z := by
  have hx : x = 1 - y - z := by linarith
  simp only [weightedScalarObj_apply, weightedScalarObjReduced_apply, hx]
  ring

/-- Global lower bound on `weightedScalarObj` over the `2`-simplex: for `0 ≤ a` and
`lam ∈ [0, 1]`, `weightedScalarObj a b₁ b₂ b₃ lam x y z` is at least
`-(1 - lam) * max b₁ (max b₂ b₃)`. -/
theorem weightedScalarObj_ge_optimal (a b₁ b₂ b₃ lam x y z : ℝ)
    (ha : 0 ≤ a) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) :
    -(1 - lam) * max b₁ (max b₂ b₃) ≤ weightedScalarObj a b₁ b₂ b₃ lam x y z := by
  set M : ℝ := max b₁ (max b₂ b₃)
  have hb₁ : b₁ ≤ M := le_max_left b₁ (max b₂ b₃)
  have hb₂ : b₂ ≤ M := le_max_of_le_right (le_max_left b₂ b₃)
  have hb₃ : b₃ ≤ M := le_max_of_le_right (le_max_right b₂ b₃)
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hquad : 0 ≤ lam * (a * x * y) :=
    mul_nonneg hlam.1 (mul_nonneg (mul_nonneg ha hx) hy)
  have hlin : b₁ * x + b₂ * y + b₃ * z ≤ M := by
    calc
      b₁ * x + b₂ * y + b₃ * z
        ≤ M * x + M * y + M * z := by gcongr
      _ = M * (x + y + z) := by ring
      _ = M := by rw [hsum, mul_one]
  simp only [weightedScalarObj_apply]
  linarith [mul_le_mul_of_nonneg_left hlin h1lam]

/-- Global lower bound on `weightedScalarObjReduced` over the reduced `2`-simplex
`{(y, z) | 0 ≤ y ∧ 0 ≤ z ∧ y + z ≤ 1}`. -/
theorem weightedScalarObjReduced_ge_optimal (a b₁ b₂ b₃ lam y z : ℝ)
    (ha : 0 ≤ a) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hyz : y + z ≤ 1) :
    -(1 - lam) * max b₁ (max b₂ b₃) ≤ weightedScalarObjReduced a b₁ b₂ b₃ lam y z := by
  rw [← weightedScalarObj_eq_reduced a b₁ b₂ b₃ lam (1 - y - z) y z (by ring)]
  exact weightedScalarObj_ge_optimal a b₁ b₂ b₃ lam (1 - y - z) y z ha hlam
    (by linarith) hy hz (by ring)

private theorem weightedScalarObj_vertex_le_of_max_eq (a b₁ b₂ b₃ lam x y z x₀ y₀ z₀ bStar : ℝ)
    (ha : 0 ≤ a) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1)
    (hmax : max b₁ (max b₂ b₃) = bStar)
    (hval : weightedScalarObj a b₁ b₂ b₃ lam x₀ y₀ z₀ = -(1 - lam) * bStar) :
    weightedScalarObj a b₁ b₂ b₃ lam x₀ y₀ z₀ ≤ weightedScalarObj a b₁ b₂ b₃ lam x y z := by
  have hge := weightedScalarObj_ge_optimal a b₁ b₂ b₃ lam x y z ha hlam hx hy hz hsum
  rw [hmax, ← hval] at hge
  exact hge

/-- Case 1 of the weighted-sum scalarization (`b₁ < b₃ < b₂`): the pure allocation `(0, 1, 0)`
minimizes `weightedScalarObj a b₁ b₂ b₃ lam` over the `2`-simplex. -/
theorem weightedScalarObj_case1 (a b₁ b₂ b₃ lam x y z : ℝ)
    (ha : 0 ≤ a) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1)
    (hb₁₃ : b₁ < b₃) (hb₃₂ : b₃ < b₂) :
    weightedScalarObj a b₁ b₂ b₃ lam 0 1 0 ≤ weightedScalarObj a b₁ b₂ b₃ lam x y z :=
  weightedScalarObj_vertex_le_of_max_eq a b₁ b₂ b₃ lam x y z 0 1 0 b₂ ha hlam hx hy hz hsum
    (by rw [max_eq_left hb₃₂.le, max_eq_right (hb₁₃.trans hb₃₂).le])
    (by simp only [weightedScalarObj_apply]; ring)

/-- Case 2 of the weighted-sum scalarization (`b₃ < b₁ < b₂`): the pure allocation `(0, 1, 0)`
minimizes `weightedScalarObj a b₁ b₂ b₃ lam` over the `2`-simplex. -/
theorem weightedScalarObj_case2 (a b₁ b₂ b₃ lam x y z : ℝ)
    (ha : 0 ≤ a) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1)
    (hb₃₁ : b₃ < b₁) (hb₁₂ : b₁ < b₂) :
    weightedScalarObj a b₁ b₂ b₃ lam 0 1 0 ≤ weightedScalarObj a b₁ b₂ b₃ lam x y z :=
  weightedScalarObj_vertex_le_of_max_eq a b₁ b₂ b₃ lam x y z 0 1 0 b₂ ha hlam hx hy hz hsum
    (by rw [max_eq_left (hb₃₁.trans hb₁₂).le, max_eq_right hb₁₂.le])
    (by simp only [weightedScalarObj_apply]; ring)

/-- Case 3 of the weighted-sum scalarization (`b₁ < b₂ < b₃`): the pure allocation `(0, 0, 1)`
minimizes `weightedScalarObj a b₁ b₂ b₃ lam` over the `2`-simplex. -/
theorem weightedScalarObj_case3 (a b₁ b₂ b₃ lam x y z : ℝ)
    (ha : 0 ≤ a) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1)
    (hb₁₂ : b₁ < b₂) (hb₂₃ : b₂ < b₃) :
    weightedScalarObj a b₁ b₂ b₃ lam 0 0 1 ≤ weightedScalarObj a b₁ b₂ b₃ lam x y z :=
  weightedScalarObj_vertex_le_of_max_eq a b₁ b₂ b₃ lam x y z 0 0 1 b₃ ha hlam hx hy hz hsum
    (by rw [max_eq_right hb₂₃.le, max_eq_right (hb₁₂.trans hb₂₃).le])
    (by simp only [weightedScalarObj_apply]; ring)

/-- Case 4 of the weighted-sum scalarization (`b₂ < b₁ < b₃`): the pure allocation `(0, 0, 1)`
minimizes `weightedScalarObj a b₁ b₂ b₃ lam` over the `2`-simplex. -/
theorem weightedScalarObj_case4 (a b₁ b₂ b₃ lam x y z : ℝ)
    (ha : 0 ≤ a) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1)
    (hb₂₁ : b₂ < b₁) (hb₁₃ : b₁ < b₃) :
    weightedScalarObj a b₁ b₂ b₃ lam 0 0 1 ≤ weightedScalarObj a b₁ b₂ b₃ lam x y z :=
  weightedScalarObj_vertex_le_of_max_eq a b₁ b₂ b₃ lam x y z 0 0 1 b₃ ha hlam hx hy hz hsum
    (by rw [max_eq_right (hb₂₁.trans hb₁₃).le, max_eq_right hb₁₃.le])
    (by simp only [weightedScalarObj_apply]; ring)

/-- Case 5 of the weighted-sum scalarization (`b₂ < b₁` and `b₃ < b₁`): the pure allocation
`(1, 0, 0)` minimizes `weightedScalarObj a b₁ b₂ b₃ lam` over the `2`-simplex. -/
theorem weightedScalarObj_case5 (a b₁ b₂ b₃ lam x y z : ℝ)
    (ha : 0 ≤ a) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1)
    (hb₂₁ : b₂ < b₁) (hb₃₁ : b₃ < b₁) :
    weightedScalarObj a b₁ b₂ b₃ lam 1 0 0 ≤ weightedScalarObj a b₁ b₂ b₃ lam x y z :=
  weightedScalarObj_vertex_le_of_max_eq a b₁ b₂ b₃ lam x y z 1 0 0 b₁ ha hlam hx hy hz hsum
    (max_eq_left (max_le hb₂₁.le hb₃₁.le))
    (by simp only [weightedScalarObj_apply]; ring)

/-! ### Second-order linear differential inequality comparison -/

private theorem const_rate_nonneg_of_deriv_add_mul_nonneg {T q₀ : ℝ}
    {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf : ContinuousOn f (Set.Icc 0 T))
    (hdf : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Set.Ioo 0 T, 0 ≤ f' t + q₀ * f t) :
    ∀ t ∈ Set.Icc 0 T, 0 ≤ f t := by
  intro t ht
  have hsubIcc : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht.2
  have hsubIoo : Set.Ioo 0 t ⊆ Set.Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_le ht.2⟩
  have hle := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
    (f := f) (f' := f') (q := fun _ ↦ q₀)
    (hf.mono hsubIcc) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ hdf s (hsubIoo hs))
    (fun s hs ↦ hineq s (hsubIoo hs))
  simpa [hf0] using hle

/-- Second-order linear differential inequality comparison on `[0, T]`: if `k ≥ 0`,
`u(0) = u'(0) = 0`, `u` and `u'` are continuous on `[0, T]`, `u` has derivative `u'` and `u'` has
derivative `u''` on `(0, T)`, and `k^2 * u(t) ≤ u''(t)` on `(0, T)`, then both `u(t) ≥ 0` and
`u'(t) ≥ 0` hold for every `t ∈ [0, T]`. -/
theorem second_order_linear_ineq_nonneg {T k : ℝ} (hk : 0 ≤ k)
    {u u' u'' : ℝ → ℝ}
    (hu0 : u 0 = 0) (hu'0 : u' 0 = 0)
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hu' : ContinuousOn u' (Set.Icc 0 T))
    (hdu : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (u' t) t)
    (hdu' : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u' (u'' t) t)
    (hineq : ∀ t ∈ Set.Ioo 0 T, k ^ 2 * u t ≤ u'' t) :
    ∀ t ∈ Set.Icc 0 T, 0 ≤ u t ∧ 0 ≤ u' t := by
  let w : ℝ → ℝ := fun s ↦ u' s - k * u s
  let w' : ℝ → ℝ := fun s ↦ u'' s - k * u' s
  have hw_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ w t :=
    const_rate_nonneg_of_deriv_add_mul_nonneg (T := T) (q₀ := k) (f := w) (f' := w')
      (by simp [w, hu0, hu'0])
      (hu'.sub (continuousOn_const.mul hu))
      (fun s hs ↦ (hdu' s hs).sub ((hdu s hs).const_mul k))
      (fun s hs ↦ by
        have hineq_s := hineq s hs
        have hid : w' s + k * w s = u'' s - k ^ 2 * u s := by
          dsimp [w, w']
          ring
        linarith)
  have hu_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t :=
    const_rate_nonneg_of_deriv_add_mul_nonneg (T := T) (q₀ := -k) (f := u) (f' := u')
      hu0 hu hdu
      (fun s hs ↦ by
        have hws := hw_nonneg s ⟨hs.1.le, hs.2.le⟩
        have hid : u' s + (-k) * u s = w s := by
          dsimp [w]
          ring
        linarith)
  intro t ht
  have hut : 0 ≤ u t := hu_nonneg t ht
  have hwt : 0 ≤ u' t - k * u t := hw_nonneg t ht
  exact ⟨hut, by linarith [mul_nonneg hk hut]⟩

end Papers.arxiv_2104_02983
