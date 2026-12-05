module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Devon Troester, "A Multilevel
   Approach to Stochastic Trace Estimation", arXiv:2103.10516, https://arxiv.org/abs/2103.10516.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import PaperLib.Probability.MonteCarlo.Multilevel.Allocation
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Papers.arxiv_2103_10516.ChebyshevRecurrence

/-!
# Multilevel Allocations and Dynamic-Programming Chebyshev Level Selection

This module formalizes Sections 2.3 and 3 of Eric Hallman and Devon Troester, *A Multilevel
Approach to Stochastic Trace Estimation* (`arXiv:2103.10516v1`,
`main.tex`), building on
`Papers.arxiv_2103_10516.ChebyshevRecurrence` together with `PaperLib` multilevel Monte
Carlo and Rademacher Hutchinson theory:

1. **Multilevel Monte Carlo telescoping and optimal sample allocations (§2.3)**:
   telescoping expectation recall `mlmc_telescoping_expectation`, together with continuous Lagrange
   multipliers and sample allocations for target variance `ε ^ 2` (`mlmcVarTargetMu`,
   `mlmcVarTargetSample`) and fixed budget `B` (`mlmcBudgetMu`, `mlmcBudgetSample`), proving exact
   constraint attainment, closed-form cost/variance, and global Cauchy-Schwarz optimality.
2. **Chebyshev level decomposition and dynamic-programming level selection (§3)**:
   Chebyshev level matrices `chebyshevLevelMatrix` and level quadratic forms `chebyshevLevelQuad`,
   admissible level partitions `IsAdmissibleLevelSeq` and exact polynomial/quadratic-form
   decompositions, standard and symmetric matvec cost models (`chebyshevStandardCost`,
   `chebyshevSymmCost`), Rademacher base-level variance identities, attainment of `levelCost`,
   dynamic-programming recurrences (`levelCost_zero_of_nonpos`, `levelCost_eq_inf'`,
   `optimal_level_selection_recurrence`, `chebyshev_levelCost_zero`, `chebyshev_levelCost_eq_inf'`,
   `chebyshev_levelCost_standard_eq_inf'`, `chebyshev_levelCost_symm_eq_inf'`,
   `chebyshev_levelCost_recurrence`), and a concrete `3 × 3` symmetric non-diagonal witness on
   `[-1, 1]` at degree `n = 2`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Section 2.3: `Papers.arxiv_2103_10516.mlmc_telescoping_expectation`, `mlmcVarTargetMu`,
  `mlmcVarTargetSample`, `mlmcTotalVariance_mlmcVarTargetSample_eq`,
  `mlmcTotalCost_mlmcVarTargetSample_eq`, `mlmcTotalCost_mlmcVarTargetSample_le`, `mlmcBudgetMu`,
  `mlmcBudgetSample`, `mlmcTotalCost_mlmcBudgetSample_eq`, `mlmcTotalVariance_mlmcBudgetSample_eq`,
  `mlmcTotalVariance_mlmcBudgetSample_le`.
* Section 3: `Papers.arxiv_2103_10516.chebyshevLevelMatrix`, `isSymm_chebyshevLevelMatrix`,
  `chebyshevLevelQuad`, `chebyshevLevelQuad_eq_quadForm_chebyshevLevelMatrix`,
  `IsAdmissibleLevelSeq`, `aeval_chebyshevInterpPoly_eq_sum_chebyshevLevelMatrix`,
  `quadForm_chebyshevInterpPoly_eq_sum_chebyshevLevelQuad`, `chebyshevStandardCost`,
  `chebyshevSymmCost`, `variance_chebyshevLevelQuad_neg_one_zero`,
  `variance_chebyshevLevelQuad_neg_one_eq_zero`, `levelCostSet`, `levelCost`,
  `levelCostSet_nonempty`, `levelCostSet_finite`, `isLeast_levelCost`, `levelCost_zero_of_nonpos`,
  `levelCost_eq_inf'`, `optimal_level_selection_recurrence`, `chebyshev_levelCost_zero`,
  `chebyshev_levelCost_eq_inf'`, `chebyshev_levelCost_standard_eq_inf'`,
  `chebyshev_levelCost_symm_eq_inf'`, `chebyshev_levelCost_recurrence`,
  `exists_chebyshev_levelCost_three_by_three_witness`.

## Source correspondence

* `main.tex` (`arXiv:2103.10516v1`):
  - `\label{eqn:telescope}`, `\label{eqn:optSamples}`, `\label{eqn:optMu}`,
    `\label{eqn:totalCost}` (lines 111–133): `mlmc_telescoping_expectation`, `mlmcVarTargetMu`,
    `mlmcVarTargetSample`, `mlmcTotalVariance_mlmcVarTargetSample_eq`,
    `mlmcTotalCost_mlmcVarTargetSample_eq`, `mlmcTotalCost_mlmcVarTargetSample_le`,
    `mlmcBudgetMu`, `mlmcBudgetSample`, `mlmcTotalCost_mlmcBudgetSample_eq`,
    `mlmcTotalVariance_mlmcBudgetSample_le`.
  - `\label{def:qlevels}`, `\label{eqn:decomposition}`, `\label{def:bmat}` (lines 135–147,
    204–207): `chebyshevLevelMatrix`, `chebyshevLevelQuad`,
    `chebyshevLevelQuad_eq_quadForm_chebyshevLevelMatrix`, `IsAdmissibleLevelSeq`,
    `aeval_chebyshevInterpPoly_eq_sum_chebyshevLevelMatrix`,
    `quadForm_chebyshevInterpPoly_eq_sum_chebyshevLevelQuad`.
  - `\label{sec:costs}` (lines 149–151): `chebyshevStandardCost`, `chebyshevSymmCost`.
  - `\label{sec:levelSelection}`, `\label{eqn:levelCost}`, `\label{thm:levels}`,
    `\label{eqn:costrecurrence}` (lines 152–174): `variance_chebyshevLevelQuad_neg_one_zero`,
    `variance_chebyshevLevelQuad_neg_one_eq_zero`, `levelCostSet`, `levelCost`,
    `isLeast_levelCost`, `levelCost_zero_of_nonpos`, `levelCost_eq_inf'`,
    `optimal_level_selection_recurrence`, `chebyshev_levelCost_zero`,
    `chebyshev_levelCost_eq_inf'`, `chebyshev_levelCost_standard_eq_inf'`,
    `chebyshev_levelCost_symm_eq_inf'`, `chebyshev_levelCost_recurrence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_10516

open MeasureTheory Matrix ProbabilityTheory
open scoped Polynomial Matrix

/-! ### Section 1: Multilevel Monte Carlo Telescoping & Sample Allocations (§2.3) -/

section SampleAllocations

/-- Multilevel Monte Carlo telescoping expectation identity (`\label{eqn:telescope}`):
`𝔼[qHat (L - 1)] = 𝔼[qHat 0] + ∑_{ℓ = 1}^{L - 1} 𝔼[qHat ℓ - qHat (ℓ - 1)]`. -/
theorem mlmc_telescoping_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {qHat : ℕ → Ω → ℝ} {L : ℕ} (hL : 1 ≤ L) (hint : ∀ ℓ < L, Integrable (qHat ℓ) μ) :
    ∫ ω, qHat (L - 1) ω ∂μ =
      (∫ ω, qHat 0 ω ∂μ) + ∑ ℓ ∈ Finset.Ico 1 L, ∫ ω, (qHat ℓ ω - qHat (ℓ - 1) ω) ∂μ :=
  ProbabilityTheory.integral_mlmcLevelDiff_telescoping hL hint

/-- Continuous Lagrange multiplier `μ = ε⁻¹ ^ 2 * ∑_{k = 0}^{L - 1} √(V_k C_k)` for minimizing
total MLMC computational cost subject to total variance `ε ^ 2`. -/
noncomputable def mlmcVarTargetMu (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) : ℝ :=
  ε⁻¹ ^ 2 * ∑ k ∈ Finset.range L, √(V k * C k)

/-- Definitional formula for `mlmcVarTargetMu`. -/
theorem mlmcVarTargetMu_def (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) :
    mlmcVarTargetMu L ε V C = ε⁻¹ ^ 2 * ∑ k ∈ Finset.range L, √(V k * C k) := by rfl

/-- Continuous optimal sample allocation `m_k = μ √(V_k / C_k)` achieving target variance
`ε ^ 2`. -/
noncomputable def mlmcVarTargetSample (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (k : ℕ) : ℝ :=
  mlmcVarTargetMu L ε V C * √(V k / C k)

/-- Definitional formula for `mlmcVarTargetSample`. -/
theorem mlmcVarTargetSample_def (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (k : ℕ) :
    mlmcVarTargetSample L ε V C k = mlmcVarTargetMu L ε V C * √(V k / C k) := by rfl

/-- Exact bridge relating `mlmcVarTargetSample` at target variance `ε ^ 2` to
`mlmcOptimalSampleReal` at tolerance `2 * ε ^ 2`. -/
theorem mlmcVarTargetSample_eq_mlmcOptimalSampleReal (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (k : ℕ) :
    mlmcVarTargetSample L ε V C k = mlmcOptimalSampleReal L (2 * ε ^ 2) V C k := by
  rw [mlmcVarTargetSample_def, mlmcVarTargetMu_def, mlmcOptimalSampleReal_apply]
  have hcoeff : ε⁻¹ ^ 2 = 2 / (2 * ε ^ 2) := by
    by_cases hε : ε = 0
    · simp [hε]
    · field_simp [hε]
  rw [hcoeff]; ring

/-- Strict positivity of `mlmcVarTargetSample` when `1 ≤ L`, `0 < ε`, and variances and costs are
positive on `0, …, L - 1`. -/
theorem mlmcVarTargetSample_pos {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {V C : ℕ → ℝ} (hV : ∀ k < L, 0 < V k) (hC : ∀ k < L, 0 < C k) {k : ℕ} (hk : k < L) :
    0 < mlmcVarTargetSample L ε V C k := by
  rw [mlmcVarTargetSample_eq_mlmcOptimalSampleReal]
  exact mlmcOptimalSampleReal_pos hL (by positivity) hV hC hk

/-- Exact variance attainment `mlmcTotalVariance L (mlmcVarTargetSample L ε V C) V = ε ^ 2` when
`1 ≤ L`, `0 < ε`, and `V_k > 0, C_k > 0` for `0 ≤ k < L`. -/
theorem mlmcTotalVariance_mlmcVarTargetSample_eq {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {V C : ℕ → ℝ} (hV : ∀ k < L, 0 < V k) (hC : ∀ k < L, 0 < C k) :
    mlmcTotalVariance L (mlmcVarTargetSample L ε V C) V = ε ^ 2 := by
  rw [funext (mlmcVarTargetSample_eq_mlmcOptimalSampleReal L ε V C),
    mlmcTotalVariance_mlmcOptimalSampleReal_eq hL (by positivity) hV hC]
  ring

/-- Closed-form total computational cost of `mlmcVarTargetSample`:
`mlmcTotalCost L (mlmcVarTargetSample L ε V C) C = ε⁻¹ ^ 2 * (∑ k < L, √(V_k C_k)) ^ 2`. -/
theorem mlmcTotalCost_mlmcVarTargetSample_eq {L : ℕ} (ε : ℝ) {V C : ℕ → ℝ}
    (hV : ∀ k < L, 0 ≤ V k) (hC : ∀ k < L, 0 ≤ C k) :
    mlmcTotalCost L (mlmcVarTargetSample L ε V C) C =
      ε⁻¹ ^ 2 * (∑ k ∈ Finset.range L, √(V k * C k)) ^ 2 := by
  rw [funext (mlmcVarTargetSample_eq_mlmcOptimalSampleReal L ε V C),
    mlmcTotalCost_mlmcOptimalSampleReal_eq (2 * ε ^ 2) hV hC]
  congr 1
  by_cases hε : ε = 0
  · simp [hε]
  · field_simp [hε]

/-- Global computational-cost optimality of `mlmcVarTargetSample`: for any positive continuous
allocation `m` with `mlmcTotalVariance L m V ≤ ε ^ 2` (`0 < ε`), `mlmcVarTargetSample` achieves
less or equal total cost. -/
theorem mlmcTotalCost_mlmcVarTargetSample_le {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {m V C : ℕ → ℝ} (hV : ∀ k < L, 0 ≤ V k) (hC : ∀ k < L, 0 ≤ C k) (hm : ∀ k < L, 0 < m k)
    (hvar : mlmcTotalVariance L m V ≤ ε ^ 2) :
    mlmcTotalCost L (mlmcVarTargetSample L ε V C) C ≤ mlmcTotalCost L m C := by
  rw [funext (mlmcVarTargetSample_eq_mlmcOptimalSampleReal L ε V C)]
  exact mlmcTotalCost_mlmcOptimalSampleReal_le (by positivity) hV hC hm (by linarith)

/-- Continuous Lagrange multiplier `μ = B / ∑_{k = 0}^{L - 1} √(V_k C_k)` for minimizing total
MLMC variance subject to a prescribed computational budget `B`. -/
noncomputable def mlmcBudgetMu (L : ℕ) (B : ℝ) (V C : ℕ → ℝ) : ℝ :=
  B / ∑ k ∈ Finset.range L, √(V k * C k)

/-- Definitional formula for `mlmcBudgetMu`. -/
theorem mlmcBudgetMu_def (L : ℕ) (B : ℝ) (V C : ℕ → ℝ) :
    mlmcBudgetMu L B V C = B / ∑ k ∈ Finset.range L, √(V k * C k) := by rfl

/-- Continuous optimal sample allocation `m_k = μ √(V_k / C_k)` under a fixed computational budget
`B`. -/
noncomputable def mlmcBudgetSample (L : ℕ) (B : ℝ) (V C : ℕ → ℝ) (k : ℕ) : ℝ :=
  mlmcBudgetMu L B V C * √(V k / C k)

/-- Definitional formula for `mlmcBudgetSample`. -/
theorem mlmcBudgetSample_def (L : ℕ) (B : ℝ) (V C : ℕ → ℝ) (k : ℕ) :
    mlmcBudgetSample L B V C k = mlmcBudgetMu L B V C * √(V k / C k) := by rfl

private lemma sum_sqrt_mul_pos_of_pos {L : ℕ} (hL : 1 ≤ L) {V C : ℕ → ℝ}
    (hV : ∀ k < L, 0 < V k) (hC : ∀ k < L, 0 < C k) :
    0 < ∑ k ∈ Finset.range L, √(V k * C k) :=
  Finset.sum_pos (fun k hk ↦ Real.sqrt_pos.mpr
    (mul_pos (hV k (Finset.mem_range.mp hk)) (hC k (Finset.mem_range.mp hk))))
    (Finset.nonempty_range_iff.mpr (by omega))

/-- Strict positivity of `mlmcBudgetSample` when `1 ≤ L`, `0 < B`, and `V_k > 0, C_k > 0`. -/
theorem mlmcBudgetSample_pos {L : ℕ} (hL : 1 ≤ L) {B : ℝ} (hB : 0 < B)
    {V C : ℕ → ℝ} (hV : ∀ k < L, 0 < V k) (hC : ∀ k < L, 0 < C k) {k : ℕ} (hk : k < L) :
    0 < mlmcBudgetSample L B V C k := by
  rw [mlmcBudgetSample_def, mlmcBudgetMu_def]
  exact mul_pos (div_pos hB (sum_sqrt_mul_pos_of_pos hL hV hC))
    (Real.sqrt_pos.mpr (div_pos (hV k hk) (hC k hk)))

/-- Exact computational-budget attainment `mlmcTotalCost L (mlmcBudgetSample L B V C) C = B` when
`1 ≤ L` and `V_k > 0, C_k > 0` for `0 ≤ k < L`. -/
theorem mlmcTotalCost_mlmcBudgetSample_eq {L : ℕ} (hL : 1 ≤ L) (B : ℝ)
    {V C : ℕ → ℝ} (hV : ∀ k < L, 0 < V k) (hC : ∀ k < L, 0 < C k) :
    mlmcTotalCost L (mlmcBudgetSample L B V C) C = B := by
  rw [mlmcTotalCost_apply]
  have hS : ∑ k ∈ Finset.range L, √(V k * C k) ≠ 0 := (sum_sqrt_mul_pos_of_pos hL hV hC).ne'
  have hterm : ∀ k ∈ Finset.range L,
      mlmcBudgetSample L B V C k * C k = mlmcBudgetMu L B V C * √(V k * C k) := fun k hk ↦ by
    have hk' := Finset.mem_range.mp hk
    have hCk := hC k hk'; have hVk := hV k hk'
    rw [mlmcBudgetSample_def, mul_assoc]; congr 1
    calc √(V k / C k) * C k
        = √(V k / C k) * √(C k ^ 2) := by rw [Real.sqrt_sq hCk.le]
      _ = √(V k / C k * C k ^ 2) := (Real.sqrt_mul (div_nonneg hVk.le hCk.le) _).symm
      _ = √(V k * C k) := by congr 1; field_simp [hCk.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mlmcBudgetMu_def, div_mul_cancel₀ B hS]

/-- Closed-form total variance achieved by `mlmcBudgetSample` at positive budget `B > 0`:
`mlmcTotalVariance L (mlmcBudgetSample L B V C) V = B⁻¹ * (∑ k < L, √(V_k C_k)) ^ 2`. -/
theorem mlmcTotalVariance_mlmcBudgetSample_eq {L : ℕ} (hL : 1 ≤ L) {B : ℝ} (hB : 0 < B)
    {V C : ℕ → ℝ} (hV : ∀ k < L, 0 < V k) (hC : ∀ k < L, 0 < C k) :
    mlmcTotalVariance L (mlmcBudgetSample L B V C) V =
      B⁻¹ * (∑ k ∈ Finset.range L, √(V k * C k)) ^ 2 := by
  rw [mlmcTotalVariance_apply]
  set S : ℝ := ∑ k ∈ Finset.range L, √(V k * C k)
  have hS_pos : 0 < S := sum_sqrt_mul_pos_of_pos hL hV hC
  have hterm : ∀ k ∈ Finset.range L,
      V k / mlmcBudgetSample L B V C k = (S / B) * √(V k * C k) := fun k hk ↦ by
    have hk' := Finset.mem_range.mp hk
    have hVk := hV k hk'; have hCk := hC k hk'
    have hm_ne := (mlmcBudgetSample_pos hL hB hV hC hk').ne'
    have hprod : √(V k / C k) * √(V k * C k) = V k := by
      rw [← Real.sqrt_mul (div_nonneg hVk.le hCk.le),
        show V k / C k * (V k * C k) = V k ^ 2 by field_simp [hCk.ne'], Real.sqrt_sq hVk.le]
    rw [div_eq_iff hm_ne, mlmcBudgetSample_def, mlmcBudgetMu_def]
    change V k = S / B * √(V k * C k) * (B / S * √(V k / C k))
    calc V k
        = √(V k / C k) * √(V k * C k) := hprod.symm
      _ = S / B * √(V k * C k) * (B / S * √(V k / C k)) := by field_simp [hB.ne', hS_pos.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change S / B * S = B⁻¹ * S ^ 2; ring

/-- Global variance optimality of `mlmcBudgetSample`: for any positive continuous allocation `m`
with total cost `mlmcTotalCost L m C ≤ B` (`0 < B`), `mlmcBudgetSample` achieves less or equal
total variance. -/
theorem mlmcTotalVariance_mlmcBudgetSample_le {L : ℕ} (hL : 1 ≤ L) {B : ℝ} (hB : 0 < B)
    {m V C : ℕ → ℝ} (hV : ∀ k < L, 0 < V k) (hC : ∀ k < L, 0 < C k) (hm : ∀ k < L, 0 < m k)
    (hcost : mlmcTotalCost L m C ≤ B) :
    mlmcTotalVariance L (mlmcBudgetSample L B V C) V ≤ mlmcTotalVariance L m V := by
  have hV0 : ∀ k < L, 0 ≤ V k := fun k hk ↦ (hV k hk).le
  have hC0 : ∀ k < L, 0 ≤ C k := fun k hk ↦ (hC k hk).le
  rw [mlmcTotalVariance_mlmcBudgetSample_eq hL hB hV hC]
  have hcs := sq_sum_sqrt_mul_le_mlmcTotalVariance_mul_mlmcTotalCost hV0 hC0 hm
  have hvar_nonneg := mlmcTotalVariance_nonneg (fun k hk ↦ (hm k hk).le) hV0
  have hprod := hcs.trans (mul_le_mul_of_nonneg_left hcost hvar_nonneg)
  calc B⁻¹ * (∑ k ∈ Finset.range L, √(V k * C k)) ^ 2
      ≤ B⁻¹ * (mlmcTotalVariance L m V * B) :=
        mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hB.le)
    _ = mlmcTotalVariance L m V := by field_simp [hB.ne']

end SampleAllocations

/-! ### Section 2: Chebyshev Level Decomposition, Cost Models & Dynamic Programming (§3) -/

section ChebyshevLevelMatrices

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Level matrix `A_{ℓ', ℓ} = ∑_{j ∈ {0, …, n} : ℓ' < j ≤ ℓ} c_j • T_j(A)` collecting consecutive
terms in the degree-`n` matrix Chebyshev expansion. -/
noncomputable def chebyshevLevelMatrix (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) (ℓ' ℓ : ℤ) :
    Matrix d d ℝ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ ↦ ℓ' < (j : ℤ) ∧ (j : ℤ) ≤ ℓ),
    c j • Polynomial.aeval A (Polynomial.Chebyshev.T ℝ j)

/-- Definitional formula for `chebyshevLevelMatrix`. -/
theorem chebyshevLevelMatrix_def (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) (ℓ' ℓ : ℤ) :
    chebyshevLevelMatrix A n c ℓ' ℓ =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ ↦ ℓ' < (j : ℤ) ∧ (j : ℤ) ≤ ℓ),
        c j • Polynomial.aeval A (Polynomial.Chebyshev.T ℝ j) := by rfl

@[simp, grind =]
theorem chebyshevLevelMatrix_of_ge (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) {ℓ' ℓ : ℤ}
    (h : ℓ ≤ ℓ') :
    chebyshevLevelMatrix A n c ℓ' ℓ = 0 := by
  rw [chebyshevLevelMatrix_def]
  exact Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_filter.mp hj).2 (by omega)

/-- Base-level matrix `chebyshevLevelMatrix A n c (-1) 0` equals `c 0 • 1`. -/
@[simp, grind =]
theorem chebyshevLevelMatrix_neg_one_zero (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) :
    chebyshevLevelMatrix A n c (-1) 0 = c 0 • 1 := by
  have hfilter :
      (Finset.range (n + 1)).filter (fun j : ℕ ↦ (-1 : ℤ) < (j : ℤ) ∧ (j : ℤ) ≤ 0) = {0} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
  rw [chebyshevLevelMatrix_def, hfilter, Finset.sum_singleton]; simp

/-- Splitting off the `j = 0` identity term from `chebyshevLevelMatrix A n c (-1) (m : ℤ)`. -/
theorem chebyshevLevelMatrix_neg_one_natCast (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) (m : ℕ) :
    chebyshevLevelMatrix A n c (-1) (m : ℤ) =
      c 0 • 1 + chebyshevLevelMatrix A n c 0 (m : ℤ) := by
  let S₀ : Finset ℕ :=
    (Finset.range (n + 1)).filter (fun j : ℕ ↦ (0 : ℤ) < (j : ℤ) ∧ (j : ℤ) ≤ (m : ℤ))
  have h0_notMem : 0 ∉ S₀ := by simp [S₀]
  have hfilter :
      (Finset.range (n + 1)).filter (fun j : ℕ ↦ (-1 : ℤ) < (j : ℤ) ∧ (j : ℤ) ≤ (m : ℤ)) =
        insert 0 S₀ := by
    ext j; simp only [S₀, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
  rw [chebyshevLevelMatrix_def, chebyshevLevelMatrix_def, hfilter, Finset.sum_insert h0_notMem,
    Nat.cast_zero, aeval_chebyshev_T_zero]

/-- Because `c 0 • 1` is diagonal, `chebyshevLevelMatrix A n c (-1) (m : ℤ)` and
`chebyshevLevelMatrix A n c 0 (m : ℤ)` have identical off-diagonal parts for every `m : ℕ`. -/
theorem offDiagPart_chebyshevLevelMatrix_neg_one_natCast (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ)
    (m : ℕ) :
    (chebyshevLevelMatrix A n c (-1) (m : ℤ)).offDiagPart =
      (chebyshevLevelMatrix A n c 0 (m : ℤ)).offDiagPart := by
  rw [chebyshevLevelMatrix_neg_one_natCast]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- If `A` is symmetric, every `chebyshevLevelMatrix A n c ℓ' ℓ` is symmetric. -/
theorem isSymm_chebyshevLevelMatrix {A : Matrix d d ℝ} (hA : A.IsSymm) (n : ℕ) (c : ℕ → ℝ)
    (ℓ' ℓ : ℤ) :
    (chebyshevLevelMatrix A n c ℓ' ℓ).IsSymm := by
  rw [chebyshevLevelMatrix_def]
  exact Finset.sum_induction _ Matrix.IsSymm (fun _ _ ha hb ↦ ha.add hb) isSymm_zero
    fun j _ ↦ (isSymm_aeval_of_isSymm hA _).smul (c j)

/-- Predicate stating that `seq : Fin (L + 1) → ℤ` is an admissible `L`-level degree partition of
`{0, …, ℓ}`, satisfying `0 < L`, `seq 0 = -1`, `0 ≤ seq 1`, `StrictMono seq`, and
`seq (Fin.last L) = ℓ`. -/
def IsAdmissibleLevelSeq (ℓ L : ℕ) (seq : Fin (L + 1) → ℤ) : Prop :=
  ∃ h : 0 < L, seq 0 = -1 ∧ 0 ≤ seq ⟨1, Nat.succ_lt_succ h⟩ ∧
    StrictMono seq ∧ seq (Fin.last L) = (ℓ : ℤ)

/-- Definitional characterization of `IsAdmissibleLevelSeq`. -/
theorem isAdmissibleLevelSeq_def (ℓ L : ℕ) (seq : Fin (L + 1) → ℤ) :
    IsAdmissibleLevelSeq ℓ L seq ↔
      ∃ h : 0 < L, seq 0 = -1 ∧ 0 ≤ seq ⟨1, Nat.succ_lt_succ h⟩ ∧
        StrictMono seq ∧ seq (Fin.last L) = (ℓ : ℤ) := by exact Iff.rfl

@[simp, grind =]
theorem isAdmissibleLevelSeq_iff (ℓ L : ℕ) (seq : Fin (L + 1) → ℤ) :
    IsAdmissibleLevelSeq ℓ L seq ↔
      ∃ h : 0 < L, seq 0 = -1 ∧ 0 ≤ seq ⟨1, Nat.succ_lt_succ h⟩ ∧
        StrictMono seq ∧ seq (Fin.last L) = (ℓ : ℤ) := by exact Iff.rfl

private lemma biUnion_admissible_intervals_eq_range {n L : ℕ} {seq : Fin (L + 1) → ℤ}
    (hseq : IsAdmissibleLevelSeq n L seq) :
    (Finset.univ : Finset (Fin L)).biUnion
        (fun k ↦ (Finset.range (n + 1)).filter
          (fun j : ℕ ↦ seq k.castSucc < (j : ℤ) ∧ (j : ℤ) ≤ seq k.succ)) =
      Finset.range (n + 1) ∧
      (↑(Finset.univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint
        (fun k ↦ (Finset.range (n + 1)).filter
          (fun j : ℕ ↦ seq k.castSucc < (j : ℤ) ∧ (j : ℤ) ≤ seq k.succ)) := by
  rcases hseq with ⟨_, h0, _, hmono, hlast⟩
  refine ⟨Finset.Subset.antisymm ?_ ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_biUnion.mp hj with ⟨_, _, hjk⟩
    exact (Finset.mem_filter.mp hjk).1
  · intro j hj
    have hj_le : (j : ℤ) ≤ seq (Fin.last L) :=
      hlast ▸ Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    let upper : Finset (Fin (L + 1)) := Finset.univ.filter fun m ↦ (j : ℤ) ≤ seq m
    have hupper_ne : upper.Nonempty :=
      ⟨Fin.last L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_le⟩⟩
    let m₀ : Fin (L + 1) := upper.min' hupper_ne
    have hm₀_le : (j : ℤ) ≤ seq m₀ := (Finset.mem_filter.mp (Finset.min'_mem upper hupper_ne)).2
    have hm₀_ne0 : m₀ ≠ 0 := fun hm0 ↦ by rw [hm0, h0] at hm₀_le; omega
    obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hm₀_ne0
    rw [hk] at hm₀_le
    have hk_gt : seq k.castSucc < (j : ℤ) := by
      by_contra hle; push Not at hle
      have hmin := Finset.min'_le upper k.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      exact absurd (hk ▸ hmin) (not_le_of_gt k.castSucc_lt_succ)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hj, hk_gt, hm₀_le⟩⟩
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
    have h₁ := (Finset.mem_filter.mp hj₁).2; have h₂ := (Finset.mem_filter.mp hj₂).2
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hstep : k₁.succ ≤ k₂.castSucc := hlt
      have := hmono.monotone hstep; omega
    · exact hne rfl
    · have hstep : k₂.succ ≤ k₁.castSucc := hgt
      have := hmono.monotone hstep; omega

/-- Admissible level decomposition of the matrix Chebyshev polynomial: for any admissible `L`-level
partition `seq` of `{0, …, n}`, `p_n(A)` equals the sum of the level matrices `A_{ℓ_{k-1}, ℓ_k}`. -/
theorem aeval_chebyshevInterpPoly_eq_sum_chebyshevLevelMatrix
    (A : Matrix d d ℝ) {n L : ℕ} (c : ℕ → ℝ) {seq : Fin (L + 1) → ℤ}
    (hseq : IsAdmissibleLevelSeq n L seq) :
    Polynomial.aeval A (chebyshevInterpPoly n c) =
      ∑ k : Fin L, chebyshevLevelMatrix A n c (seq k.castSucc) (seq k.succ) := by
  obtain ⟨hunion, hdisj⟩ := biUnion_admissible_intervals_eq_range hseq
  rw [aeval_chebyshevInterpPoly, ← hunion, Finset.sum_biUnion hdisj]
  simp_rw [chebyshevLevelMatrix_def]

end ChebyshevLevelMatrices

section CostModelsAndDP

/-- Standard matvec cost model `C_{ℓ', ℓ} = max ℓ 0` for evaluating `Q_{ℓ', ℓ}` via the three-term
Chebyshev vector recurrence. -/
noncomputable def chebyshevStandardCost : ℤ → ℤ → ℝ :=
  fun _ ℓ ↦ max (ℓ : ℝ) 0

/-- Definitional formula for `chebyshevStandardCost`. -/
theorem chebyshevStandardCost_def (ℓ' ℓ : ℤ) :
    chebyshevStandardCost ℓ' ℓ = max (ℓ : ℝ) 0 := by rfl

/-- For nonnegative `ℓ`, `chebyshevStandardCost ℓ' ℓ = ℓ`. -/
theorem chebyshevStandardCost_of_nonneg (ℓ' : ℤ) {ℓ : ℤ} (hℓ : 0 ≤ ℓ) :
    chebyshevStandardCost ℓ' ℓ = (ℓ : ℝ) := by
  rw [chebyshevStandardCost_def]
  exact max_eq_left (by exact_mod_cast hℓ)

@[simp, grind =]
theorem chebyshevStandardCost_natCast (ℓ' : ℤ) (m : ℕ) :
    chebyshevStandardCost ℓ' (m : ℤ) = (m : ℝ) := by
  simpa using chebyshevStandardCost_of_nonneg ℓ' (Int.natCast_nonneg m)

@[simp, grind =]
theorem chebyshevStandardCost_zero (ℓ' : ℤ) : chebyshevStandardCost ℓ' 0 = 0 := by
  simp [chebyshevStandardCost_def]

theorem chebyshevStandardCost_nonneg (ℓ' ℓ : ℤ) : 0 ≤ chebyshevStandardCost ℓ' ℓ := by
  rw [chebyshevStandardCost_def]
  exact le_max_right _ _

/-- Symmetric matvec cost model `C_{ℓ', ℓ} = ⌈max ℓ 0 / 2⌉₊` exploiting symmetry of `A` to evaluate
`Q_{ℓ', ℓ}` in `⌈ℓ / 2⌉` matrix-vector products. -/
noncomputable def chebyshevSymmCost : ℤ → ℤ → ℝ :=
  fun _ ℓ ↦ (⌈max (ℓ : ℝ) 0 / 2⌉₊ : ℝ)

/-- Definitional formula for `chebyshevSymmCost`. -/
theorem chebyshevSymmCost_def (ℓ' ℓ : ℤ) :
    chebyshevSymmCost ℓ' ℓ = (⌈max (ℓ : ℝ) 0 / 2⌉₊ : ℝ) := by rfl

/-- For nonnegative `ℓ`, `chebyshevSymmCost ℓ' ℓ = ⌈(ℓ : ℝ) / 2⌉₊`. -/
theorem chebyshevSymmCost_of_nonneg (ℓ' : ℤ) {ℓ : ℤ} (hℓ : 0 ≤ ℓ) :
    chebyshevSymmCost ℓ' ℓ = (⌈(ℓ : ℝ) / 2⌉₊ : ℝ) := by
  rw [chebyshevSymmCost_def, max_eq_left (by exact_mod_cast hℓ)]

@[simp, grind =]
theorem chebyshevSymmCost_natCast (ℓ' : ℤ) (m : ℕ) :
    chebyshevSymmCost ℓ' (m : ℤ) = (((m + 1) / 2 : ℕ) : ℝ) := by
  rw [chebyshevSymmCost_of_nonneg ℓ' (Int.natCast_nonneg m), Int.cast_natCast]
  congr 1
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
    rw [hdiv, Nat.ceil_natCast]; omega
  · have hceil : ⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉₊ = k + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]; push_cast; constructor <;> linarith
    rw [hceil]; omega

@[simp, grind =]
theorem chebyshevSymmCost_zero (ℓ' : ℤ) : chebyshevSymmCost ℓ' 0 = 0 := by
  simp [chebyshevSymmCost_def]

theorem chebyshevSymmCost_nonneg (ℓ' ℓ : ℤ) : 0 ≤ chebyshevSymmCost ℓ' ℓ := by
  rw [chebyshevSymmCost_def]
  exact Nat.cast_nonneg _

/-- Set of multilevel square-root variance-cost sums
`∑_{k=1}^L √(V_{ℓ_{k-1}, ℓ_k} C_{ℓ_{k-1}, ℓ_k})` over admissible level sequences ending at `ℓ`. -/
def levelCostSet (V C : ℤ → ℤ → ℝ) (ℓ : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (L : ℕ) (seq : Fin (L + 1) → ℤ),
    IsAdmissibleLevelSeq ℓ L seq ∧
      x = ∑ k : Fin L, √(V (seq k.castSucc) (seq k.succ) * C (seq k.castSucc) (seq k.succ))}

/-- Definitional formula for `levelCostSet`. -/
theorem levelCostSet_def (V C : ℤ → ℤ → ℝ) (ℓ : ℕ) :
    levelCostSet V C ℓ =
      {x : ℝ | ∃ (L : ℕ) (seq : Fin (L + 1) → ℤ),
        IsAdmissibleLevelSeq ℓ L seq ∧
          x = ∑ k : Fin L,
            √(V (seq k.castSucc) (seq k.succ) * C (seq k.castSucc) (seq k.succ))} := by rfl

@[simp, grind =]
theorem mem_levelCostSet_iff (V C : ℤ → ℤ → ℝ) (ℓ : ℕ) (x : ℝ) :
    x ∈ levelCostSet V C ℓ ↔
      ∃ (L : ℕ) (seq : Fin (L + 1) → ℤ),
        IsAdmissibleLevelSeq ℓ L seq ∧
          x = ∑ k : Fin L,
            √(V (seq k.castSucc) (seq k.succ) * C (seq k.castSucc) (seq k.succ)) := by
  exact Iff.rfl

/-- Optimal multilevel cost root functional `𝒞_ℓ = sInf (levelCostSet V C ℓ)` over all admissible
level partitions of `{0, …, ℓ}`. -/
noncomputable def levelCost (V C : ℤ → ℤ → ℝ) (ℓ : ℕ) : ℝ :=
  sInf (levelCostSet V C ℓ)

/-- Definitional formula for `levelCost`. -/
theorem levelCost_def (V C : ℤ → ℤ → ℝ) (ℓ : ℕ) :
    levelCost V C ℓ = sInf (levelCostSet V C ℓ) := by rfl

private lemma isAdmissibleLevelSeq_single (ℓ : ℕ) :
    IsAdmissibleLevelSeq ℓ 1 ![(-1 : ℤ), (ℓ : ℤ)] := by
  refine ⟨Nat.one_pos, rfl, by simp, fun i j hij ↦ ?_, rfl⟩
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; omega
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)

/-- For every `V`, `C`, and `ℓ : ℕ`, `levelCostSet V C ℓ` is nonempty, witnessed by the single-level
partition `(-1, ℓ)`. -/
theorem levelCostSet_nonempty (V C : ℤ → ℤ → ℝ) (ℓ : ℕ) :
    (levelCostSet V C ℓ).Nonempty :=
  ⟨_, 1, ![(-1 : ℤ), (ℓ : ℤ)], isAdmissibleLevelSeq_single ℓ, rfl⟩

/-- For every `V`, `C`, and `ℓ : ℕ`, `levelCostSet V C ℓ` is finite because every strictly
increasing sequence in `{-1, …, ℓ}` has length `L + 1 ≤ ℓ + 2`. -/
theorem levelCostSet_finite (V C : ℤ → ℤ → ℝ) (ℓ : ℕ) :
    (levelCostSet V C ℓ).Finite := by
  let I : Finset ℤ := Finset.Icc (-1 : ℤ) (ℓ : ℤ)
  have hcardI : Fintype.card ↥I = ℓ + 2 := by rw [Fintype.card_coe, Int.card_Icc]; omega
  let Φ : (Σ L : Fin (ℓ + 2), (Fin (L.val + 1) → ↥I)) → ℝ := fun ⟨L, f⟩ ↦
    ∑ k : Fin L.val, √(V (f k.castSucc).1 (f k.succ).1 * C (f k.castSucc).1 (f k.succ).1)
  refine (Set.finite_range Φ).subset fun x hx ↦ ?_
  rcases hx with ⟨L, seq, ⟨_, h0, _, hmono, hlast⟩, rfl⟩
  have hmem : ∀ i : Fin (L + 1), seq i ∈ I := fun i ↦ Finset.mem_Icc.mpr
    ⟨h0 ▸ hmono.monotone (Fin.zero_le i), hlast ▸ hmono.monotone (Fin.le_last i)⟩
  let seqI : Fin (L + 1) → ↥I := fun i ↦ ⟨seq i, hmem i⟩
  have hinj : Function.Injective seqI := fun _ _ hij ↦ hmono.injective (congr_arg Subtype.val hij)
  have hL_lt : L < ℓ + 2 := by
    have hle := Fintype.card_le_of_injective seqI hinj
    rw [Fintype.card_fin, hcardI] at hle; omega
  exact ⟨⟨⟨L, hL_lt⟩, seqI⟩, rfl⟩

/-- Because `levelCostSet V C ℓ` is nonempty and finite, `levelCost V C ℓ` is its attained minimum
(`IsLeast`). -/
theorem isLeast_levelCost (V C : ℤ → ℤ → ℝ) (ℓ : ℕ) :
    IsLeast (levelCostSet V C ℓ) (levelCost V C ℓ) :=
  (levelCostSet_finite V C ℓ).isCompact.isLeast_sInf (levelCostSet_nonempty V C ℓ)

/-- `levelCost V C ℓ` is always nonnegative. -/
theorem levelCost_nonneg (V C : ℤ → ℤ → ℝ) (ℓ : ℕ) : 0 ≤ levelCost V C ℓ := by
  rcases (isLeast_levelCost V C ℓ).1 with ⟨_, _, _, hEq⟩
  rw [hEq]; exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- At degree `ℓ = 0`, the unique admissible partition is `(-1, 0)`, so
`levelCost V C 0 = √(V (-1) 0 * C (-1) 0)`. -/
theorem levelCost_zero_eq (V C : ℤ → ℤ → ℝ) :
    levelCost V C 0 = √(V (-1) 0 * C (-1) 0) := by
  have hset : levelCostSet V C 0 = {√(V (-1) 0 * C (-1) 0)} := by
    ext x; simp only [mem_levelCostSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨L, seq, ⟨hL, h0, h1, hmono, hlast⟩, rfl⟩
      have hL1 : L = 1 := by
        by_contra hne
        have hlt : (⟨1, Nat.succ_lt_succ hL⟩ : Fin (L + 1)) < Fin.last L := by change 1 < L; omega
        have := hmono hlt; omega
      subst hL1
      rw [Fin.sum_univ_one]
      change √(V (seq 0) (seq (Fin.last 1)) * C (seq 0) (seq (Fin.last 1))) = _
      rw [h0, hlast]; rfl
    · rintro rfl
      refine ⟨1, ![(-1 : ℤ), 0], isAdmissibleLevelSeq_single 0, ?_⟩
      rw [Fin.sum_univ_one]; rfl
  rw [levelCost_def, hset, csInf_singleton]

/-- Base case of the dynamic-programming level-selection theorem: when `V (-1) 0 * C (-1) 0 ≤ 0`,
`levelCost V C 0 = 0`. -/
theorem levelCost_zero_of_nonpos {V C : ℤ → ℤ → ℝ} (h0 : V (-1) 0 * C (-1) 0 ≤ 0) :
    levelCost V C 0 = 0 := by
  rw [levelCost_zero_eq, Real.sqrt_eq_zero_of_nonpos h0]

private lemma isAdmissibleLevelSeq_snoc {ℓ' ℓ L' : ℕ} {seq' : Fin (L' + 1) → ℤ}
    (hseq' : IsAdmissibleLevelSeq ℓ' L' seq') (hlt : ℓ' < ℓ) :
    IsAdmissibleLevelSeq ℓ (L' + 1) (Fin.snoc seq' (ℓ : ℤ)) := by
  rcases hseq' with ⟨hL', h0, h1, hmono, hlast⟩
  refine ⟨Nat.succ_pos L', ?_, ?_, fun i j hij ↦ ?_, Fin.snoc_last _ _⟩
  · have h0_eq : (0 : Fin (L' + 2)) = (0 : Fin (L' + 1)).castSucc := rfl
    rw [h0_eq, Fin.snoc_castSucc, h0]
  · have h1_eq : (⟨1, Nat.succ_lt_succ (Nat.succ_pos L')⟩ : Fin (L' + 2)) =
        (⟨1, Nat.succ_lt_succ hL'⟩ : Fin (L' + 1)).castSucc := rfl
    rw [h1_eq, Fin.snoc_castSucc]; exact h1
  · cases j using Fin.lastCases with
    | last =>
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hij.ne
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact (hmono.monotone (Fin.le_last i')).trans_lt (hlast ▸ Int.ofNat_lt.mpr hlt)
    | cast j' =>
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (hij.trans (Fin.castSucc_lt_last j')).ne
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- Dynamic-programming recurrence for optimal multilevel cost: when `V (-1) 0 * C (-1) 0 ≤ 0` and
`√(V (-1) m * C (-1) m) = √(V 0 m * C 0 m)` for `1 ≤ m ≤ n`, every `0 < ℓ ≤ n` satisfies
`levelCost V C ℓ = min_{0 ≤ ℓ' < ℓ} (levelCost V C ℓ' + √(V ℓ' ℓ * C ℓ' ℓ))`. -/
theorem levelCost_eq_inf' {V C : ℤ → ℤ → ℝ} {n ℓ : ℕ}
    (h0 : V (-1) 0 * C (-1) 0 ≤ 0)
    (hbase : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      √(V (-1) (m : ℤ) * C (-1) (m : ℤ)) = √(V 0 (m : ℤ) * C 0 (m : ℤ)))
    (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n) :
    levelCost V C ℓ =
      (Finset.range ℓ).inf' (Finset.nonempty_range_iff.mpr hℓ.ne')
        (fun ℓ' ↦ levelCost V C ℓ' + √(V (ℓ' : ℤ) (ℓ : ℤ) * C (ℓ' : ℤ) (ℓ : ℤ))) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro ℓ' hℓ'
    rcases (isLeast_levelCost V C ℓ').1 with ⟨L', seq', hseq', hcost'⟩
    let seq : Fin ((L' + 1) + 1) → ℤ := Fin.snoc seq' (ℓ : ℤ)
    have hadm := isAdmissibleLevelSeq_snoc hseq' (Finset.mem_range.mp hℓ')
    have hlast' : seq' (Fin.last L') = (ℓ' : ℤ) := by rcases hseq' with ⟨_, _, _, _, hl⟩; exact hl
    have hsum :
        (∑ k : Fin (L' + 1),
          √(V (seq k.castSucc) (seq k.succ) * C (seq k.castSucc) (seq k.succ))) =
          levelCost V C ℓ' + √(V (ℓ' : ℤ) (ℓ : ℤ) * C (ℓ' : ℤ) (ℓ : ℤ)) := by
      rw [Fin.sum_univ_castSucc, hcost']
      refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
      · have hc2 : (k.castSucc : Fin (L' + 1)).succ = (k.succ).castSucc := by ext; simp
        simp only [seq, hc2, Fin.snoc_castSucc]
      · have hl1 : (Fin.last L' : Fin (L' + 1)).succ = Fin.last (L' + 1) := by ext; simp
        simp only [seq, hl1, Fin.snoc_castSucc, Fin.snoc_last, hlast']
    exact (isLeast_levelCost V C ℓ).2 ⟨L' + 1, seq, hadm, hsum.symm⟩
  · rcases (isLeast_levelCost V C ℓ).1 with ⟨L, seq, ⟨hL, hs0, hs1, hmono, hslast⟩, hcost⟩
    rw [hcost]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hL) with hL1 | hL2
    · subst hL1
      rw [Fin.sum_univ_one]
      change _ ≤ √(V (seq 0) (seq (Fin.last 1)) * C (seq 0) (seq (Fin.last 1)))
      rw [hs0, hslast, hbase ℓ hℓ hℓn]
      refine (Finset.inf'_le (f := fun ℓ' ↦
        levelCost V C ℓ' + √(V (ℓ' : ℤ) (ℓ : ℤ) * C (ℓ' : ℤ) (ℓ : ℤ)))
        (Finset.mem_range.mpr hℓ)).trans ?_
      rw [levelCost_zero_of_nonpos h0, zero_add]; rfl
    · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      have hL'_pos : 0 < L' := by omega
      let z' : ℤ := seq (Fin.last L').castSucc
      have hz'_nonneg : 0 ≤ z' := by
        have h1_le : (⟨1, Nat.succ_lt_succ hL⟩ : Fin (L' + 2)) ≤ (Fin.last L').castSucc := by
          change 1 ≤ L'; omega
        exact hs1.trans (hmono.monotone h1_le)
      have hz'_lt : z' < (ℓ : ℤ) := hslast ▸ hmono (Fin.castSucc_lt_last (Fin.last L'))
      obtain ⟨ℓ', hℓ'_eq⟩ := Int.eq_ofNat_of_zero_le hz'_nonneg
      have hℓ'_lt : ℓ' < ℓ := Int.ofNat_lt.mp (hℓ'_eq ▸ hz'_lt)
      let seq' : Fin (L' + 1) → ℤ := fun i ↦ seq i.castSucc
      have hadm' : IsAdmissibleLevelSeq ℓ' L' seq' :=
        ⟨hL'_pos, hs0, hs1, fun _ _ hij ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hij), hℓ'_eq⟩
      have hle' : levelCost V C ℓ' ≤
          ∑ k : Fin L',
            √(V (seq' k.castSucc) (seq' k.succ) * C (seq' k.castSucc) (seq' k.succ)) :=
        (isLeast_levelCost V C ℓ').2 ⟨L', seq', hadm', rfl⟩
      rw [Fin.sum_univ_castSucc]
      have htail :
          (∑ x : Fin L',
              √(V (seq x.castSucc.castSucc) (seq x.castSucc.succ) *
                C (seq x.castSucc.castSucc) (seq x.castSucc.succ))) +
            √(V (seq (Fin.last L').castSucc) (seq (Fin.last L').succ) *
              C (seq (Fin.last L').castSucc) (seq (Fin.last L').succ)) =
          (∑ k : Fin L',
              √(V (seq' k.castSucc) (seq' k.succ) * C (seq' k.castSucc) (seq' k.succ))) +
            √(V (ℓ' : ℤ) (ℓ : ℤ) * C (ℓ' : ℤ) (ℓ : ℤ)) := by
        refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
        · have hsucc : (k.castSucc : Fin (L' + 1)).succ = (k.succ).castSucc := by ext; simp
          simp only [seq', hsucc]
        · have hl : (Fin.last L' : Fin (L' + 1)).succ = Fin.last (L' + 1) := by ext; simp
          rw [hl, hslast, ← hℓ'_eq]
      rw [htail]
      refine (Finset.inf'_le _ (Finset.mem_range.mpr hℓ'_lt)).trans ?_
      gcongr

/-- Combined two-branch dynamic-programming recurrence for optimal level selection
(`\label{thm:levels}`, `\label{eqn:costrecurrence}`): for every `0 ≤ ℓ ≤ n`,
`𝒞_ℓ = 0` when `ℓ = 0`, and `𝒞_ℓ = min_{0 ≤ ℓ' < ℓ} (𝒞_{ℓ'} + √(V_{ℓ', ℓ} C_{ℓ', ℓ}))`
when `ℓ > 0`. -/
theorem optimal_level_selection_recurrence {V C : ℤ → ℤ → ℝ} {n ℓ : ℕ}
    (h0 : V (-1) 0 * C (-1) 0 ≤ 0)
    (hbase : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      √(V (-1) (m : ℤ) * C (-1) (m : ℤ)) = √(V 0 (m : ℤ) * C 0 (m : ℤ)))
    (hℓn : ℓ ≤ n) :
    levelCost V C ℓ =
      if h : ℓ = 0 then 0
      else (Finset.range ℓ).inf' (Finset.nonempty_range_iff.mpr h)
        (fun ℓ' ↦ levelCost V C ℓ' + √(V (ℓ' : ℤ) (ℓ : ℤ) * C (ℓ' : ℤ) (ℓ : ℤ))) := by
  split_ifs with h
  · subst h
    exact levelCost_zero_of_nonpos h0
  · exact levelCost_eq_inf' h0 hbase (Nat.pos_of_ne_zero h) hℓn

end CostModelsAndDP

/-! ### Section 3: Rademacher Chebyshev Level Quadratic Forms & DP Specialization (§3) -/

section RademacherChebyshevLevels

variable {d Ω : Type*} [Fintype d]

private lemma quadForm_finset_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix d d ℝ)
    (z : d → Ω → ℝ) (ω : Ω) :
    quadForm (∑ k ∈ s, M k) z ω = ∑ k ∈ s, quadForm (M k) z ω := by
  have hentry : ∀ i j : d,
      (∑ k ∈ s, M k) i j * z i ω * z j ω = ∑ k ∈ s, M k i j * z i ω * z j ω := fun i j ↦ by
    rw [Matrix.sum_apply, Finset.sum_mul, Finset.sum_mul]
  simp_rw [quadForm_def, hentry]
  calc ∑ i : d, ∑ j : d, ∑ k ∈ s, M k i j * z i ω * z j ω
      = ∑ i : d, ∑ k ∈ s, ∑ j : d, M k i j * z i ω * z j ω :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k ∈ s, ∑ i : d, ∑ j : d, M k i j * z i ω * z j ω := Finset.sum_comm

private lemma quadForm_smul (a : ℝ) (M : Matrix d d ℝ) (z : d → Ω → ℝ) (ω : Ω) :
    quadForm (a • M) z ω = a * quadForm M z ω := by
  simp_rw [quadForm_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable [DecidableEq d]

/-- Chebyshev level quadratic form
`Q_{ℓ', ℓ}(ω) = ∑_{j ∈ {0, …, n} : ℓ' < j ≤ ℓ} c_j z(ω)ᵀ T_j(A) z(ω)`. -/
noncomputable def chebyshevLevelQuad (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) (ℓ' ℓ : ℤ)
    (z : d → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ ↦ ℓ' < (j : ℤ) ∧ (j : ℤ) ≤ ℓ),
    c j * quadForm (Polynomial.aeval A (Polynomial.Chebyshev.T ℝ j)) z ω

/-- Definitional formula for `chebyshevLevelQuad`. -/
theorem chebyshevLevelQuad_def (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) (ℓ' ℓ : ℤ)
    (z : d → Ω → ℝ) (ω : Ω) :
    chebyshevLevelQuad A n c ℓ' ℓ z ω =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ ↦ ℓ' < (j : ℤ) ∧ (j : ℤ) ≤ ℓ),
        c j * quadForm (Polynomial.aeval A (Polynomial.Chebyshev.T ℝ j)) z ω := by rfl

/-- `chebyshevLevelQuad A n c ℓ' ℓ z ω` equals the quadratic form of
`chebyshevLevelMatrix A n c ℓ' ℓ`. -/
theorem chebyshevLevelQuad_eq_quadForm_chebyshevLevelMatrix (A : Matrix d d ℝ) (n : ℕ)
    (c : ℕ → ℝ) (ℓ' ℓ : ℤ) (z : d → Ω → ℝ) (ω : Ω) :
    chebyshevLevelQuad A n c ℓ' ℓ z ω =
      quadForm (chebyshevLevelMatrix A n c ℓ' ℓ) z ω := by
  rw [chebyshevLevelMatrix_def, quadForm_finset_sum, chebyshevLevelQuad_def]
  exact Finset.sum_congr rfl fun j _ ↦ (quadForm_smul _ _ _ _).symm

/-- Admissible level decomposition of the Chebyshev polynomial quadratic form: for any admissible
`L`-level partition `seq` of `{0, …, n}`, `z(ω)ᵀ p_n(A) z(ω) = ∑_{k=1}^L Q_{ℓ_{k-1}, ℓ_k}(ω)`. -/
theorem quadForm_chebyshevInterpPoly_eq_sum_chebyshevLevelQuad (A : Matrix d d ℝ) {n L : ℕ}
    (c : ℕ → ℝ) {seq : Fin (L + 1) → ℤ} (hseq : IsAdmissibleLevelSeq n L seq)
    (z : d → Ω → ℝ) (ω : Ω) :
    quadForm (Polynomial.aeval A (chebyshevInterpPoly n c)) z ω =
      ∑ k : Fin L, chebyshevLevelQuad A n c (seq k.castSucc) (seq k.succ) z ω := by
  rw [aeval_chebyshevInterpPoly_eq_sum_chebyshevLevelMatrix A c hseq, quadForm_finset_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    (chebyshevLevelQuad_eq_quadForm_chebyshevLevelMatrix A n c _ _ z ω).symm

section RademacherVarianceAndDP

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- Under independent Rademacher probing coordinates `z`, the zeroth Chebyshev level `Q_{-1, 0}`
is almost surely constant (`c_0 d`) and therefore has zero variance. -/
theorem variance_chebyshevLevelQuad_neg_one_zero (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ)
    {z : d → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) :
    variance (chebyshevLevelQuad A n c (-1) 0 z) P = 0 := by
  have hfun : chebyshevLevelQuad A n c (-1) 0 z =
      hutchinsonEst (chebyshevLevelMatrix A n c (-1) 0) z := by
    funext ω; rw [chebyshevLevelQuad_eq_quadForm_chebyshevLevelMatrix, hutchinsonEst_def]
  rw [hfun, variance_hutchinsonEst_rademacher_general _ hindep hz,
    chebyshevLevelMatrix_neg_one_zero]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

/-- Under independent Rademacher probing coordinates `z`, including or omitting the deterministic
`j = 0` identity term leaves the level variance unchanged:
`Var(Q_{-1, m}) = Var(Q_{0, m})` for every `m : ℕ`. -/
theorem variance_chebyshevLevelQuad_neg_one_eq_zero (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ)
    {z : d → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) (m : ℕ) :
    variance (chebyshevLevelQuad A n c (-1) (m : ℤ) z) P =
      variance (chebyshevLevelQuad A n c 0 (m : ℤ) z) P := by
  have hL : chebyshevLevelQuad A n c (-1) (m : ℤ) z =
      hutchinsonEst (chebyshevLevelMatrix A n c (-1) (m : ℤ)) z := by
    funext ω; rw [chebyshevLevelQuad_eq_quadForm_chebyshevLevelMatrix, hutchinsonEst_def]
  have hR : chebyshevLevelQuad A n c 0 (m : ℤ) z =
      hutchinsonEst (chebyshevLevelMatrix A n c 0 (m : ℤ)) z := by
    funext ω; rw [chebyshevLevelQuad_eq_quadForm_chebyshevLevelMatrix, hutchinsonEst_def]
  rw [hL, hR, variance_hutchinsonEst_rademacher_general _ hindep hz,
    variance_hutchinsonEst_rademacher_general _ hindep hz,
    offDiagPart_chebyshevLevelMatrix_neg_one_natCast]

/-- Unconditional Rademacher base case `𝒞_0 = 0` of dynamic-programming level selection for any
cost function `C : ℤ → ℤ → ℝ`. -/
theorem chebyshev_levelCost_zero (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) (C : ℤ → ℤ → ℝ)
    {z : d → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) :
    levelCost (fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A n c ℓ' ℓ z) P) C 0 = 0 := by
  refine levelCost_zero_of_nonpos ?_
  rw [variance_chebyshevLevelQuad_neg_one_zero A n c hindep hz, zero_mul]

private lemma chebyshev_levelCost_eq_inf_of_const_left (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ)
    (C : ℤ → ℤ → ℝ) (hC : ∀ m : ℕ, C (-1) (m : ℤ) = C 0 (m : ℤ))
    {z : d → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    levelCost (fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A n c ℓ' ℓ z) P) C ℓ =
      (Finset.range ℓ).inf' (Finset.nonempty_range_iff.mpr hℓ.ne')
        (fun ℓ' ↦
          levelCost (fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A n c ℓ' ℓ z) P) C ℓ' +
            √(variance (chebyshevLevelQuad A n c (ℓ' : ℤ) (ℓ : ℤ) z) P *
              C (ℓ' : ℤ) (ℓ : ℤ))) := by
  refine levelCost_eq_inf' (n := ℓ) ?_ ?_ hℓ le_rfl
  · rw [variance_chebyshevLevelQuad_neg_one_zero A n c hindep hz, zero_mul]
  · intro m _ _
    rw [variance_chebyshevLevelQuad_neg_one_eq_zero A n c hindep hz m, hC m]

/-- Unconditional Rademacher dynamic-programming recurrence for `levelCost` under any upper-degree
cost model `C ℓ' ℓ = cost ℓ` (including both `chebyshevStandardCost` and `chebyshevSymmCost`): for
every `ℓ > 0`, `𝒞_ℓ = min_{0 ≤ ℓ' < ℓ} (𝒞_{ℓ'} + √(Var(Q_{ℓ', ℓ}) * cost ℓ))`. -/
theorem chebyshev_levelCost_eq_inf' (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) (cost : ℤ → ℝ)
    {z : d → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    levelCost (fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A n c ℓ' ℓ z) P)
        (fun _ ℓ ↦ cost ℓ) ℓ =
      (Finset.range ℓ).inf' (Finset.nonempty_range_iff.mpr hℓ.ne')
        (fun ℓ' ↦
          levelCost (fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A n c ℓ' ℓ z) P)
            (fun _ ℓ ↦ cost ℓ) ℓ' +
            √(variance (chebyshevLevelQuad A n c (ℓ' : ℤ) (ℓ : ℤ) z) P * cost (ℓ : ℤ))) :=
  chebyshev_levelCost_eq_inf_of_const_left A n c (fun _ ℓ ↦ cost ℓ) (fun _ ↦ rfl) hindep hz hℓ

/-- Specialization of `chebyshev_levelCost_eq_inf'` to the standard matvec cost model
`chebyshevStandardCost`. -/
theorem chebyshev_levelCost_standard_eq_inf' (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ)
    {z : d → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    levelCost (fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A n c ℓ' ℓ z) P)
        chebyshevStandardCost ℓ =
      (Finset.range ℓ).inf' (Finset.nonempty_range_iff.mpr hℓ.ne')
        (fun ℓ' ↦
          levelCost (fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A n c ℓ' ℓ z) P)
            chebyshevStandardCost ℓ' +
            √(variance (chebyshevLevelQuad A n c (ℓ' : ℤ) (ℓ : ℤ) z) P *
              chebyshevStandardCost (ℓ' : ℤ) (ℓ : ℤ))) :=
  chebyshev_levelCost_eq_inf_of_const_left A n c chebyshevStandardCost
    (fun m ↦ by simp only [chebyshevStandardCost_def]) hindep hz hℓ

/-- Specialization of `chebyshev_levelCost_eq_inf'` to Hallman's symmetric matvec cost model
`chebyshevSymmCost`. -/
theorem chebyshev_levelCost_symm_eq_inf' (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ)
    {z : d → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    levelCost (fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A n c ℓ' ℓ z) P)
        chebyshevSymmCost ℓ =
      (Finset.range ℓ).inf' (Finset.nonempty_range_iff.mpr hℓ.ne')
        (fun ℓ' ↦
          levelCost (fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A n c ℓ' ℓ z) P)
            chebyshevSymmCost ℓ' +
            √(variance (chebyshevLevelQuad A n c (ℓ' : ℤ) (ℓ : ℤ) z) P *
              chebyshevSymmCost (ℓ' : ℤ) (ℓ : ℤ))) :=
  chebyshev_levelCost_eq_inf_of_const_left A n c chebyshevSymmCost
    (fun m ↦ by simp only [chebyshevSymmCost_def]) hindep hz hℓ

/-- Combined two-branch unconditional Rademacher Chebyshev dynamic-programming recurrence for
every `0 ≤ ℓ ≤ n` under any upper-degree cost model `C ℓ' ℓ = cost ℓ`. -/
theorem chebyshev_levelCost_recurrence (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) (cost : ℤ → ℝ)
    {z : d → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) {ℓ : ℕ} (hℓn : ℓ ≤ n) :
    levelCost (fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A n c ℓ' ℓ z) P)
        (fun _ ℓ ↦ cost ℓ) ℓ =
      if h : ℓ = 0 then 0
      else (Finset.range ℓ).inf' (Finset.nonempty_range_iff.mpr h)
        (fun ℓ' ↦
          levelCost (fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A n c ℓ' ℓ z) P)
            (fun _ ℓ ↦ cost ℓ) ℓ' +
            √(variance (chebyshevLevelQuad A n c (ℓ' : ℤ) (ℓ : ℤ) z) P * cost (ℓ : ℤ))) := by
  refine optimal_level_selection_recurrence (n := n) ?_ ?_ hℓn
  · rw [variance_chebyshevLevelQuad_neg_one_zero A n c hindep hz, zero_mul]
  · intro m _ _
    rw [variance_chebyshevLevelQuad_neg_one_eq_zero A n c hindep hz m]

end RademacherVarianceAndDP

/-! ### Section 4: Joint Non-Vacuity Witness on a Non-Diagonal `3 × 3` Symmetric Matrix -/

private noncomputable def witnessMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then (1 / 2 : ℝ) else 0

private lemma witnessMatrix3_isSymm : witnessMatrix3.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMatrix3, Matrix.transpose_apply]

private lemma witnessMatrix3_mul_self :
    witnessMatrix3 * witnessMatrix3 = (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessMatrix3, Matrix.mul_apply] <;> norm_num

private lemma witnessMatrix3_spectrum_subset_Icc :
    spectrum ℝ witnessMatrix3 ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro μ hμ
  by_cases hsq : μ ^ 2 = 1 / 4
  · refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (μ + 1 / 2), sq_nonneg (μ - 1 / 2)]
  · exfalso
    have hne : μ ^ 2 - 1 / 4 ≠ 0 := sub_ne_zero.mpr hsq
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      (μ ^ 2 - 1 / 4)⁻¹ • (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ + witnessMatrix3)
    have hmul1 : (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ - witnessMatrix3) * B = 1 := by
      simp only [B, Algebra.algebraMap_eq_smul_one, mul_smul_comm]
      have hdiff :
          (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - witnessMatrix3) *
              (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + witnessMatrix3) =
            (μ ^ 2 - 1 / 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [sub_mul, mul_add, mul_add]
        simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul,
          witnessMatrix3_mul_self]
        rw [← sq, sub_smul]
        abel
      rw [hdiff, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hmul2 : B * (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ - witnessMatrix3) = 1 := by
      simp only [B, Algebra.algebraMap_eq_smul_one, smul_mul_assoc]
      have hdiff :
          (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + witnessMatrix3) *
              (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - witnessMatrix3) =
            (μ ^ 2 - 1 / 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [add_mul, mul_sub, mul_sub]
        simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul,
          witnessMatrix3_mul_self]
        rw [← sq, sub_smul]
        abel
      rw [hdiff, smul_smul, inv_mul_cancel₀ hne, one_smul]
    exact spectrum.mem_iff.mp hμ ⟨⟨_, B, hmul1, hmul2⟩, rfl⟩

/-- Concrete intended-domain non-vacuity witness on a non-diagonal `3 × 3` symmetric matrix `A`
with `spectrum ℝ A ⊆ [-1, 1]` at degree `n = 2` on the 3D product Rademacher space: the
level-`(0, 1)` variance equals `1 > 0`, the optimal multilevel cost at degree `2` under
`chebyshevStandardCost` equals `1`, and the two-level Chebyshev decomposition strictly beats
single-level estimation (`1 < √2`). -/
theorem exists_chebyshev_levelCost_three_by_three_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℕ → ℝ) (z : Fin 3 → Ω → ℝ),
      IsProbabilityMeasure P ∧ A.IsSymm ∧ A.offDiagPart ≠ 0 ∧
        spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1 ∧
        iIndepFun z P ∧ (∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) ∧
        variance (chebyshevLevelQuad A 2 c 0 1 z) P = 1 ∧
        levelCost (fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A 2 c ℓ' ℓ z) P)
          chebyshevStandardCost 2 = 1 ∧
        levelCost (fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A 2 c ℓ' ℓ z) P)
          chebyshevStandardCost 2 <
          √(variance (chebyshevLevelQuad A 2 c (-1) 2 z) P *
            chebyshevStandardCost (-1) 2) := by
  let P : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ TauCeti.Probability.rademacherMeasure
  let A : Matrix (Fin 3) (Fin 3) ℝ := witnessMatrix3
  let c : ℕ → ℝ := fun _ ↦ 1
  let z : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i ω ↦ ω i
  have hind : iIndepFun z P := iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 3, HasLaw (z i) TauCeti.Probability.rademacherMeasure P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hoff_ne : A.offDiagPart ≠ 0 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A, witnessMatrix3] at h01
  have hT2 : Polynomial.aeval A (Polynomial.Chebyshev.T ℝ 2) =
      (-1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Polynomial.Chebyshev.T_two, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_one]
    have htwo : (Polynomial.aeval A (2 : ℝ[X])) = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [← Polynomial.C_ofNat, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [htwo, sq, witnessMatrix3_mul_self, smul_mul_assoc, one_mul, smul_smul]
    ext i j; by_cases hij : i = j <;> simp [hij]; norm_num
  let V : ℤ → ℤ → ℝ := fun ℓ' ℓ ↦ variance (chebyshevLevelQuad A 2 c ℓ' ℓ z) P
  have hM01 : chebyshevLevelMatrix A 2 c 0 1 = A := by
    have hf : (Finset.range 3).filter (fun j : ℕ ↦ (0 : ℤ) < (j : ℤ) ∧ (j : ℤ) ≤ 1) = {1} := by
      decide
    rw [chebyshevLevelMatrix_def, hf, Finset.sum_singleton]; simp [c]
  have hV01 : V 0 1 = 1 := by
    have hq : chebyshevLevelQuad A 2 c 0 1 z = hutchinsonEst A z := by
      funext ω; rw [chebyshevLevelQuad_eq_quadForm_chebyshevLevelMatrix, hM01, hutchinsonEst_def]
    change variance (chebyshevLevelQuad A 2 c 0 1 z) P = 1
    rw [hq, variance_hutchinsonEst_rademacher witnessMatrix3_isSymm hind hlaw]
    simp [Fin.sum_univ_three, Matrix.offDiagPart_def, witnessMatrix3]; norm_num
  have hV12 : V 1 2 = 0 := by
    have hM12 : chebyshevLevelMatrix A 2 c 1 2 = (-1 / 2 : ℝ) • 1 := by
      have hf : (Finset.range 3).filter (fun j : ℕ ↦ (1 : ℤ) < (j : ℤ) ∧ (j : ℤ) ≤ 2) = {2} := by
        decide
      rw [chebyshevLevelMatrix_def, hf, Finset.sum_singleton]; simpa [c] using hT2
    have hq : chebyshevLevelQuad A 2 c 1 2 z = hutchinsonEst ((-1 / 2 : ℝ) • 1) z := by
      funext ω; rw [chebyshevLevelQuad_eq_quadForm_chebyshevLevelMatrix, hM12, hutchinsonEst_def]
    change variance (chebyshevLevelQuad A 2 c 1 2 z) P = 0
    rw [hq, variance_hutchinsonEst_rademacher_general _ hind hlaw]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  have hV02 : V 0 2 = 1 := by
    have hM02 : chebyshevLevelMatrix A 2 c 0 2 = A + (-1 / 2 : ℝ) • 1 := by
      have hf : (Finset.range 3).filter (fun j : ℕ ↦ (0 : ℤ) < (j : ℤ) ∧ (j : ℤ) ≤ 2) =
          {1, 2} := by decide
      rw [chebyshevLevelMatrix_def, hf, Finset.sum_pair (by decide)]; simp [c, hT2]
    have hoff02 : (chebyshevLevelMatrix A 2 c 0 2).offDiagPart = A.offDiagPart := by
      rw [hM02]; ext i j; by_cases hij : i = j <;> simp [hij]
    have hq02 : chebyshevLevelQuad A 2 c 0 2 z =
        hutchinsonEst (chebyshevLevelMatrix A 2 c 0 2) z := by
      funext ω; rw [chebyshevLevelQuad_eq_quadForm_chebyshevLevelMatrix, hutchinsonEst_def]
    have hq01 : chebyshevLevelQuad A 2 c 0 1 z = hutchinsonEst A z := by
      funext ω; rw [chebyshevLevelQuad_eq_quadForm_chebyshevLevelMatrix, hM01, hutchinsonEst_def]
    change variance (chebyshevLevelQuad A 2 c 0 2 z) P = 1
    rw [← hV01]
    change variance (chebyshevLevelQuad A 2 c 0 2 z) P =
      variance (chebyshevLevelQuad A 2 c 0 1 z) P
    rw [hq02, hq01, variance_hutchinsonEst_rademacher_general _ hind hlaw,
      variance_hutchinsonEst_rademacher_general _ hind hlaw, hoff02]
  have hC0 : levelCost V chebyshevStandardCost 0 = 0 :=
    chebyshev_levelCost_zero A 2 c chebyshevStandardCost hind hlaw
  have hC1 : levelCost V chebyshevStandardCost 1 = 1 := by
    rw [chebyshev_levelCost_standard_eq_inf' A 2 c hind hlaw Nat.one_pos]
    simp only [Finset.range_one, Finset.inf'_singleton]
    change levelCost V chebyshevStandardCost 0 +
      √(V 0 ((1 : ℕ) : ℤ) * chebyshevStandardCost 0 ((1 : ℕ) : ℤ)) = 1
    rw [chebyshevStandardCost_natCast, show ((1 : ℕ) : ℤ) = 1 from rfl, hC0, hV01]
    norm_num
  have hC2 : levelCost V chebyshevStandardCost 2 = 1 := by
    rw [chebyshev_levelCost_standard_eq_inf' A 2 c hind hlaw (by omega)]
    have hr2 : Finset.range 2 = insert 0 {1} := by decide
    simp_rw [hr2]
    rw [Finset.inf'_insert (Finset.singleton_nonempty 1), Finset.inf'_singleton]
    change min (levelCost V chebyshevStandardCost 0 +
        √(V 0 ((2 : ℕ) : ℤ) * chebyshevStandardCost 0 ((2 : ℕ) : ℤ)))
      (levelCost V chebyshevStandardCost 1 +
        √(V 1 ((2 : ℕ) : ℤ) * chebyshevStandardCost 1 ((2 : ℕ) : ℤ))) = 1
    rw [chebyshevStandardCost_natCast, chebyshevStandardCost_natCast,
      show ((2 : ℕ) : ℤ) = 2 from rfl, hC0, hC1, hV02, hV12]
    simp only [zero_add, zero_mul, Real.sqrt_zero, add_zero, one_mul]
    exact min_eq_right (Real.le_sqrt_of_sq_le (by norm_num))
  have hVneg12 : V (-1) 2 = 1 := by
    change variance (chebyshevLevelQuad A 2 c (-1) ((2 : ℕ) : ℤ) z) P = 1
    rw [variance_chebyshevLevelQuad_neg_one_eq_zero A 2 c hind hlaw 2]
    exact hV02
  refine ⟨Fin 3 → ℝ, inferInstance, P, A, c, z, inferInstance, witnessMatrix3_isSymm, hoff_ne,
    witnessMatrix3_spectrum_subset_Icc, hind, hlaw, hV01, hC2, ?_⟩
  rw [hC2]
  change (1 : ℝ) < √(V (-1) 2 * chebyshevStandardCost (-1) ((2 : ℕ) : ℤ))
  rw [hVneg12, chebyshevStandardCost_natCast, one_mul]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

end RademacherChebyshevLevels

end Papers.arxiv_2103_10516

end
