module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Nezhadmohammad, Mohsen Abedi,
   Mohammad Javad Emadi, Risto Wichman, "SWIPT-Enabled Multiple Access Channel: Effects of
   Decoding Cost and Non-linear EH Model", arXiv:2111.06444 (v1),
   https://arxiv.org/abs/2111.06444, DOI: https://doi.org/10.1109/TCOMM.2021.3121035. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_06444.CoopModel
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# PS-SWIPT Multiple Access Channel with User Cooperation: Problem P4 and Linear Solution

* Section III-B, Problem $\mathbf{P4}$, boundary counterexamples for Lemma 4, the linear
  power-balance eliminations, partial derivatives of the reduced weighted sum-rate objective, the
  matrix system of Theorem 5, Remark 5 degeneracy and non-uniqueness, negative-power analysis of
  equation (57), and the active-cooperation characterization of Problem $\mathbf{P4}$ from Section
  III-B of Pouria Nezhadmohammad, Mohsen Abedi, Mohammad Javad Emadi, and Risto Wichman,
  *"SWIPT-Enabled Multiple Access Channel: Effects of Decoding Cost and Non-linear EH Model"*
  (`arXiv:2111.06444v1`).

## Main declarations

* `IsCoopP4Feasible`, `IsCoopP4Optimal`, `isCoopP3Feasible_expCost_iff_isCoopP4Feasible`,
  `isCoopP3Optimal_expCost_iff_isCoopP4Optimal`, `exists_isCoopP4Optimal`: Problem $\mathbf{P4}$
  feasibility, optimality, equivalence with Problem $\mathbf{P3}$, and existence of global optima.
* `coopP3_optimal_constraints_not_eq_of_Pu_zero`,
  `coopP3_optimal_constraints_not_eq_of_single_Pu_zero`: genuine-carrier boundary counterexamples
  for Lemma 4 when $P_{u1} = P_{u2} = 0$ or when $P_{u1} > 0$ and $P_{u2} = 0$.
* `coopElimP12`, `coopElimP21`, `coopReducedObj`, `coopElim_iff`, `hasDerivAt_coopReducedObj_Pu1`,
  `hasDerivAt_coopReducedObj_Pu2`, `coopReducedObj_partial_deriv_eq_zero_iff_eq55`,
  `coopReducedObj_partial_deriv_eq_zero_iff_eq56`: eliminations, reduced objective, partial
  derivatives, and equivalence with equations (55)–(56).
* `coopDet`, `coopMatrixPu1`, `coopMatrixPu2`, `coopOptimalRhoFormula`,
  `coopMatrix_iff_linear_system`, `coopDet_eq`, `coopDet_ne_zero_iff`,
  `coopE_mul_coopD_eq_coopF_mul_coopC_of_sq_mul_eq_one`,
  `coopLinearSystem_collinear_of_sq_mul_eq_one`,
  `coopLinearSystem_infinite_solutions_of_sq_mul_eq_one`,
  `coopP4Optimal_not_unique_of_sq_mul_eq_one`: matrix system, determinant factorization, and
  Remark 5 degeneracy and non-uniqueness when $\beta^2 b c = 1$.
* `coopMatrixPu1_eq`, `coopMatrixPu2_eq`, `coopElimP12_coopMatrix_eq`,
  `coopElimP21_coopMatrix_eq`, `not_isCoopP4Feasible_coopMatrix`,
  `coopP4_optimal_characterization`: negative-power evaluation of equation (57) and exact
  active-cooperation characterization of Problem $\mathbf{P4}$.

## Source correspondence & errata

* Section III-B, Lemma 4 (`\label{t1-general}`, lines 470–478), Problem $\mathbf{P4}$ (equations
  (43)–(49), `\label{os1}`–`\label{os4}`), equations (50)–(56) (`\label{p1}`–
  `\label{p4}`, `\label{pu3}`–`\label{pu4}`), Theorem 5
  (`\label{cooperative_linear_solution}`, equations (57)–(58)), and Remark 5 (lines 514–552).
* Errata: Lemma 4 requires $P_{u1}, P_{u2} > 0$; equation (57) yields $\tilde{P}_{12} = -1/b < 0$
  and $\tilde{P}_{21} = -1/c < 0$ whenever $E D - F C \neq 0$.
-/

public noncomputable section

namespace Papers.arxiv_2111_06444

/-! ### Exponential-Cost Linear-EH Cooperative Optimization Problem -/

/-- Feasibility predicate for the cooperative optimization problem under exponential decoding
costs $\varphi(R) = \beta (2^{2 R} - 1)$ and linear energy harvesting
$\psi(P_{\mathrm{in}}) = \eta P_{\mathrm{in}}$. -/
def IsCoopP4Feasible (β η h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ P12 ∧ 0 ≤ P21 ∧ 0 ≤ Pu1 ∧ 0 ≤ Pu2 ∧
  β * c * P21 + P12 + Pu1 ≤ PU1 ∧ β * b * P12 + P21 + Pu2 ≤ PU2 ∧
  β * (b * P12 + c * P21 + b * c * P12 * P21) ≤
    η * ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N) ∧
  macRate (b * P12) + macRate (c * P21) ≤
    macRate ((1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np))

@[simp, grind =]
theorem isCoopP4Feasible_iff (β η h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ) :
    IsCoopP4Feasible β η h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ↔
      0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ P12 ∧ 0 ≤ P21 ∧ 0 ≤ Pu1 ∧ 0 ≤ Pu2 ∧
      β * c * P21 + P12 + Pu1 ≤ PU1 ∧ β * b * P12 + P21 + Pu2 ≤ PU2 ∧
      β * (b * P12 + c * P21 + b * c * P12 * P21) ≤
        η * ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N) ∧
      macRate (b * P12) + macRate (c * P21) ≤
        macRate ((1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np)) :=
  Iff.rfl

/-- Equivalence between general cooperative feasibility specialized to `expCost` and `linearEH`
and the polynomial-budget cooperative feasibility predicate `IsCoopP4Feasible`. -/
theorem isCoopP3Feasible_expCost_iff_isCoopP4Feasible
    {β η h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ}
    (hβ : 0 < β) (hη : 0 ≤ η) (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hN : 0 ≤ N) :
    IsCoopP3Feasible (expCostInv β) (expCost β) (expCost β) (linearEH η)
      h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ↔
    IsCoopP4Feasible β η h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 := by
  rw [isCoopP3Feasible_iff, isCoopP4Feasible_iff]
  constructor
  · rintro ⟨hρ0, hρ1, hP12, hP21, hPu1, hPu2, h35, h36, h37, h38⟩
    have hbP12 := mul_nonneg hb hP12; have hcP21 := mul_nonneg hc hP21
    rw [expCost_macRate (by linarith)] at h35; rw [expCost_macRate (by linarith)] at h36
    rw [macRate_add (by linarith) (by linarith), expCostInv_def,
      coopHarvestedPower_def, linearEH_def] at h37
    have hS0 := coopSignalPower_nonneg hh1 hh2 hP12 hP21 hPu1 hPu2
    have hRHS0 : 0 ≤ η * (ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N)) / β := by positivity
    have hLHS0 : 0 ≤ b * P12 + c * P21 + b * P12 * (c * P21) := by positivity
    have hmul := (le_div_iff₀ hβ).mp ((macRate_le_macRate_iff (by linarith) (by linarith)).mp h37)
    exact ⟨hρ0, hρ1, hP12, hP21, hPu1, hPu2, by linarith, by linarith, by linarith, h38⟩
  · rintro ⟨hρ0, hρ1, hP12, hP21, hPu1, hPu2, h40, h41, h42, h43⟩
    have hbP12 := mul_nonneg hb hP12; have hcP21 := mul_nonneg hc hP21
    refine ⟨hρ0, hρ1, hP12, hP21, hPu1, hPu2,
      by rw [expCost_macRate (by linarith)]; linarith,
      by rw [expCost_macRate (by linarith)]; linarith, ?_, h43⟩
    rw [macRate_add (by linarith) (by linarith), expCostInv_def,
      coopHarvestedPower_def, linearEH_def]
    have hS0 := coopSignalPower_nonneg hh1 hh2 hP12 hP21 hPu1 hPu2
    have hRHS0 : 0 ≤ η * (ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N)) / β := by positivity
    have hLHS0 : 0 ≤ b * P12 + c * P21 + b * P12 * (c * P21) := by positivity
    exact (macRate_le_macRate_iff (by linarith) (by linarith)).mpr
      ((le_div_iff₀ hβ).mpr (by linarith))

/-- Global optimality predicate for the exponential-cost linear-EH cooperative problem. -/
def IsCoopP4Optimal (β η μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ) : Prop :=
  IsCoopP4Feasible β η h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ∧
  ∀ ρ' P12' P21' Pu1' Pu2',
    IsCoopP4Feasible β η h1 h2 b c N Np PU1 PU2 ρ' P12' P21' Pu1' Pu2' →
    coopWeightedObj μ1 μ2 b c P12' P21' ≤ coopWeightedObj μ1 μ2 b c P12 P21

@[simp, grind =]
theorem isCoopP4Optimal_iff (β η μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ) :
    IsCoopP4Optimal β η μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ↔
      IsCoopP4Feasible β η h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ∧
      ∀ ρ' P12' P21' Pu1' Pu2',
        IsCoopP4Feasible β η h1 h2 b c N Np PU1 PU2 ρ' P12' P21' Pu1' Pu2' →
        coopWeightedObj μ1 μ2 b c P12' P21' ≤ coopWeightedObj μ1 μ2 b c P12 P21 := Iff.rfl

/-- Equivalence between `IsCoopP3Optimal` under `expCost` and `linearEH` and `IsCoopP4Optimal`. -/
theorem isCoopP3Optimal_expCost_iff_isCoopP4Optimal
    {β η μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ}
    (hβ : 0 < β) (hη : 0 ≤ η) (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hN : 0 ≤ N) :
    IsCoopP3Optimal (expCostInv β) (expCost β) (expCost β) (linearEH η)
      μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ↔
    IsCoopP4Optimal β η μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 := by
  simp only [isCoopP3Optimal_iff, isCoopP4Optimal_iff,
    isCoopP3Feasible_expCost_iff_isCoopP4Feasible hβ hη hh1 hh2 hb hc hN]

/-- Existence of a global optimal solution $(\rho, P_{12}, P_{21}, P_{u1}, P_{u2})$ for
`IsCoopP4Optimal`. -/
theorem exists_isCoopP4Optimal {β η μ1 μ2 h1 h2 b c N Np PU1 PU2 : ℝ}
    (hβ : 0 < β) (hη : 0 ≤ η) (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hN : 0 ≤ N) (hNp : 0 < Np) (hPU1 : 0 ≤ PU1) (hPU2 : 0 ≤ PU2) :
    ∃ ρ P12 P21 Pu1 Pu2,
      IsCoopP4Optimal β η μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 := by
  have hMonoExp : MonotoneOn (expCost β) (Set.Ici 0) :=
    (expCost_strictMono hβ).monotone.monotoneOn _
  have hMonoEH : MonotoneOn (linearEH η) (Set.Ici 0) :=
    fun _ _ _ _ hxy ↦ by rw [linearEH_def, linearEH_def]; exact mul_le_mul_of_nonneg_left hxy hη
  rcases exists_isCoopP3Optimal (μ1 := μ1) (μ2 := μ2) hh1 hh2 hb hc hN hNp
    (continuousOn_expCostInv_Ici hβ) (continuous_expCost β).continuousOn
    (continuous_expCost β).continuousOn (continuousOn_linearEH_Ici η) hMonoExp hMonoExp hMonoEH
    (by simp) (by simpa using hPU1) (by simp) (by simpa using hPU2) (by simp) (by simp) with
    ⟨ρ, P12, P21, Pu1, Pu2, hOpt⟩
  exact ⟨ρ, P12, P21, Pu1, Pu2,
    (isCoopP3Optimal_expCost_iff_isCoopP4Optimal hβ hη hh1 hh2 hb hc hN).mp hOpt⟩

/-! ### Boundary Counterexamples to Unconditional Constraint Equality -/

private lemma macRate_add_three_mul_le {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hle : (1 + u) * (1 + v) ^ 3 ≤ (1 + w) ^ 3) :
    macRate u + 3 * macRate v ≤ 3 * macRate w := by
  have hu1 : 0 < 1 + u := by linarith
  have hv1 : 0 < 1 + v := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [macRate_def, macRate_def, macRate_def, Real.logb, Real.logb, Real.logb]
  have h1 : Real.log ((1 + u) * (1 + v) ^ 3) = Real.log (1 + u) + 3 * Real.log (1 + v) := by
    rw [Real.log_mul hu1.ne' (pow_pos hv1 3).ne', Real.log_pow]; norm_num
  have h2 : Real.log ((1 + w) ^ 3) = 3 * Real.log (1 + w) := by rw [Real.log_pow]; norm_num
  have hlog := Real.log_le_log (mul_pos hu1 (pow_pos hv1 3)) hle; rw [h1, h2] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hlog2.le
  linarith [show (Real.log (1 + u) + 3 * Real.log (1 + v)) / Real.log 2 =
      Real.log (1 + u) / Real.log 2 + 3 * (Real.log (1 + v) / Real.log 2) by ring,
    show 3 * Real.log (1 + w) / Real.log 2 = 3 * (Real.log (1 + w) / Real.log 2) by ring]

/-- Genuine-carrier counterexample showing that when both cooperation powers vanish
($P_{u1} = P_{u2} = 0$), a global cooperative optimum satisfying all standing physical
assumptions can satisfy both destination constraints with strict inequality. -/
theorem coopP3_optimal_constraints_not_eq_of_Pu_zero :
    ∃ β η μ1 μ2 h1 h2 h12 h21 N N1 N2 Np PU1 PU2 b c ρ P12 P21 Pu1 Pu2 : ℝ,
      0 < β ∧ 0 < η ∧ η ≤ 1 ∧ 0 < μ1 ∧ 0 < μ2 ∧ 0 < h1 ∧ 0 < h2 ∧ 0 < h12 ∧ 0 < h21 ∧
      0 < N1 ∧ 0 < N2 ∧ N = 1000 * N1 ∧ N = 1000 * N2 ∧ 0 < Np ∧ 0 < PU1 ∧ 0 < PU2 ∧
      b = h12 ^ 2 / N2 ∧ c = h21 ^ 2 / N1 ∧ 1 - β ^ 2 * b * c ≠ 0 ∧ Pu1 = 0 ∧ Pu2 = 0 ∧
      IsCoopP3Optimal (expCostInv β) (expCost β) (expCost β) (linearEH η)
        μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ∧
      macRate (b * P12) + macRate (c * P21) <
        expCostInv β (coopHarvestedPower (linearEH η) h1 h2 N ρ P12 P21 Pu1 Pu2) ∧
      macRate (b * P12) + macRate (c * P21) <
        macRate ((1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np)) := by
  refine ⟨9, 1, 1, 1, 10, 10, 1 / 100, 1 / 100, 1, 1 / 1000, 1 / 1000, 1, 1, 1, 1 / 10, 1 / 10,
    1 / 2, 10 / 19, 10 / 19, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, rfl, ?_, ?_, ?_⟩
  · rw [isCoopP3Optimal_expCost_iff_isCoopP4Optimal (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), isCoopP4Optimal_iff]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by rw [coopSignalPower_def]; norm_num, ?_⟩, ?_⟩
    · rw [macRate_add (by norm_num) (by norm_num), coopSignalPower_def]
      exact (macRate_le_macRate_iff (by norm_num) (by norm_num)).mpr (by norm_num)
    · rintro ρ' P12' P21' Pu1' Pu2' ⟨_, _, hP12', hP21', hPu1', hPu2', h40, h41, _, _⟩
      have harg : 1 / 10 * P12' + 1 / 10 * P21' + (1 / 10 * P12') * (1 / 10 * P21') ≤
          1 / 10 * (10 / 19) + 1 / 10 * (10 / 19) +
            (1 / 10 * (10 / 19)) * (1 / 10 * (10 / 19)) := by
        nlinarith [sq_nonneg (P12' - P21'), show P12' + P21' ≤ 20 / 19 by linarith]
      simp only [coopWeightedObj_def, one_mul]
      rw [macRate_add (by linarith) (by linarith), macRate_add (by norm_num) (by norm_num)]
      exact (macRate_le_macRate_iff (by nlinarith) (by norm_num)).mpr harg
  · rw [macRate_add (by norm_num) (by norm_num), expCostInv_def, coopHarvestedPower_def,
      linearEH_def, coopSignalPower_def]
    exact (macRate_lt_macRate_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  · rw [macRate_add (by norm_num) (by norm_num), coopSignalPower_def]
    exact (macRate_lt_macRate_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Genuine-carrier counterexample showing that when one cooperation power is strictly positive
($P_{u1} > 0$) while the other vanishes ($P_{u2} = 0$), a global cooperative optimum satisfying
all standing physical assumptions can violate equality in the first user's power budget and both
destination constraints simultaneously. -/
theorem coopP3_optimal_constraints_not_eq_of_single_Pu_zero :
    ∃ β η μ1 μ2 h1 h2 h12 h21 N N1 N2 Np PU1 PU2 b c ρ P12 P21 Pu1 Pu2 : ℝ,
      0 < β ∧ 0 < η ∧ η ≤ 1 ∧ 0 < μ1 ∧ 0 < μ2 ∧ 0 < h1 ∧ 0 < h2 ∧ 0 < h12 ∧ 0 < h21 ∧
      0 < N1 ∧ 0 < N2 ∧ N = 1000 * N1 ∧ N = 1000 * N2 ∧ 0 < Np ∧ 0 < PU1 ∧ 0 < PU2 ∧
      b = h12 ^ 2 / N2 ∧ c = h21 ^ 2 / N1 ∧ 1 - β ^ 2 * b * c ≠ 0 ∧ 0 < Pu1 ∧ Pu2 = 0 ∧
      IsCoopP3Optimal (expCostInv β) (expCost β) (expCost β) (linearEH η)
        μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ∧
      expCost β (macRate (c * P21)) + P12 + Pu1 < PU1 ∧
      macRate (b * P12) + macRate (c * P21) <
        expCostInv β (coopHarvestedPower (linearEH η) h1 h2 N ρ P12 P21 Pu1 Pu2) ∧
      macRate (b * P12) + macRate (c * P21) <
        macRate ((1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np)) := by
  refine ⟨9, 1, 1, 3, 10, 10, 1 / 100, 1 / 100, 1, 1 / 1000, 1 / 1000, 1, 10, 1, 1 / 10, 1 / 10,
    1 / 2, 0, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, ?_, ?_, ?_, ?_⟩
  · rw [isCoopP3Optimal_expCost_iff_isCoopP4Optimal (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), isCoopP4Optimal_iff]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by rw [coopSignalPower_def]; norm_num, ?_⟩, ?_⟩
    · rw [macRate_add (by norm_num) (by norm_num), coopSignalPower_def]
      exact (macRate_le_macRate_iff (by norm_num) (by norm_num)).mpr (by norm_num)
    · rintro ρ' x y Pu1' Pu2' ⟨_, _, hx, hy, _, hPu2', _, h41, _, _⟩
      have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith : 1 + 1 / 10 * y ≤ (110 - 9 * x) / 100) 3)
        (by positivity : 0 ≤ 1 + 1 / 10 * x)
      have hpoly : (1 + 1 / 10 * x) * ((110 - 9 * x) / 100) ^ 3 ≤ (1 + 1 / 10 * 1) ^ 3 := by
        have hident : 10 * (110 : ℝ) ^ 3 - (10 + x) * (110 - 9 * x) ^ 3 =
            x * (1936000 - 19440 * x ^ 2) + 59400 * x ^ 2 + 729 * x ^ 4 := by ring
        have hsq : x ^ 2 ≤ (10 / 9 : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
        have hdiff : (10 + x) * (110 - 9 * x) ^ 3 ≤ 10 * (110 : ℝ) ^ 3 := by
          linarith [mul_nonneg hx (by linarith : 0 ≤ 1936000 - 19440 * x ^ 2),
            show 0 ≤ 59400 * x ^ 2 + 729 * x ^ 4 by positivity]
        linarith [show (1 + 1 / 10 * x) * ((110 - 9 * x) / 100) ^ 3 =
            (10 + x) * (110 - 9 * x) ^ 3 / 10000000 by ring]
      rw [coopWeightedObj_def, coopWeightedObj_def]
      simpa using macRate_add_three_mul_le (mul_nonneg (by norm_num) hx)
        (mul_nonneg (by norm_num) hy) (hmul.trans hpoly)
  · rw [expCost_macRate (by norm_num)]; norm_num
  · rw [macRate_add (by norm_num) (by norm_num), expCostInv_def, coopHarvestedPower_def,
      linearEH_def, coopSignalPower_def]
    exact (macRate_lt_macRate_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  · rw [macRate_add (by norm_num) (by norm_num), coopSignalPower_def]
    exact (macRate_lt_macRate_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-! ### Linear Power-Balance Eliminations and Reduced Objective Differentiation -/

/-- Effective power-offset parameter $A = P_{U1} - \beta c P_{U2}$ in the reduced objective. -/
def coopA (β c PU1 PU2 : ℝ) : ℝ := PU1 - β * c * PU2
/-- Definitional expansion of `coopA`. -/
theorem coopA_def (β c PU1 PU2 : ℝ) : coopA β c PU1 PU2 = PU1 - β * c * PU2 := by rfl

/-- Effective power-offset parameter $B = P_{U2} - \beta b P_{U1}$ in the reduced objective. -/
def coopB (β b PU1 PU2 : ℝ) : ℝ := PU2 - β * b * PU1
/-- Definitional expansion of `coopB`. -/
theorem coopB_def (β b PU1 PU2 : ℝ) : coopB β b PU1 PU2 = PU2 - β * b * PU1 := by rfl

/-- Closed-form linear elimination expression for $P_{12}$ in terms of $(P_{u1}, P_{u2})$:
$P_{12} = (P_{U1} - \beta c P_{U2} - P_{u1} + \beta c P_{u2}) / (1 - \beta^2 b c)$. -/
def coopElimP12 (β b c PU1 PU2 Pu1 Pu2 : ℝ) : ℝ :=
  (PU1 - β * c * PU2 - Pu1 + β * c * Pu2) / (1 - β ^ 2 * b * c)
/-- Definitional expansion of `coopElimP12`. -/
theorem coopElimP12_def (β b c PU1 PU2 Pu1 Pu2 : ℝ) :
    coopElimP12 β b c PU1 PU2 Pu1 Pu2 =
      (PU1 - β * c * PU2 - Pu1 + β * c * Pu2) / (1 - β ^ 2 * b * c) := by rfl

/-- Closed-form linear elimination expression for $P_{21}$ in terms of $(P_{u1}, P_{u2})$:
$P_{21} = (P_{U2} - \beta b P_{U1} - P_{u2} + \beta b P_{u1}) / (1 - \beta^2 b c)$. -/
def coopElimP21 (β b c PU1 PU2 Pu1 Pu2 : ℝ) : ℝ :=
  (PU2 - β * b * PU1 - Pu2 + β * b * Pu1) / (1 - β ^ 2 * b * c)
/-- Definitional expansion of `coopElimP21`. -/
theorem coopElimP21_def (β b c PU1 PU2 Pu1 Pu2 : ℝ) :
    coopElimP21 β b c PU1 PU2 Pu1 Pu2 =
      (PU2 - β * b * PU1 - Pu2 + β * b * Pu1) / (1 - β ^ 2 * b * c) := by rfl

/-- Reduced weighted sum-rate objective obtained by substituting the linear fresh-power
eliminations into $\mu_1 g(b P_{12}) + \mu_2 g(c P_{21})$. -/
def coopReducedObj (μ1 μ2 β b c PU1 PU2 Pu1 Pu2 : ℝ) : ℝ :=
  μ1 * macRate (b * ((coopA β c PU1 PU2 - Pu1 + β * c * Pu2) / (1 - β ^ 2 * b * c))) +
  μ2 * macRate (c * ((coopB β b PU1 PU2 - Pu2 + β * b * Pu1) / (1 - β ^ 2 * b * c)))
/-- Definitional expansion of `coopReducedObj`. -/
theorem coopReducedObj_def (μ1 μ2 β b c PU1 PU2 Pu1 Pu2 : ℝ) :
    coopReducedObj μ1 μ2 β b c PU1 PU2 Pu1 Pu2 =
      μ1 * macRate (b * ((coopA β c PU1 PU2 - Pu1 + β * c * Pu2) / (1 - β ^ 2 * b * c))) +
      μ2 * macRate (c * ((coopB β b PU1 PU2 - Pu2 + β * b * Pu1) / (1 - β ^ 2 * b * c))) := by rfl

/-- Equivalence between the coupled linear power-balance equations and the closed-form
eliminations `coopElimP12` and `coopElimP21` when $1 - \beta^2 b c \neq 0$. -/
theorem coopElim_iff {β b c PU1 PU2 P12 P21 Pu1 Pu2 : ℝ} (h : 1 - β ^ 2 * b * c ≠ 0) :
    (P12 = PU1 - Pu1 - β * c * P21 ∧ P21 = PU2 - Pu2 - β * b * P12) ↔
      (P12 = coopElimP12 β b c PU1 PU2 Pu1 Pu2 ∧ P21 = coopElimP21 β b c PU1 PU2 Pu1 Pu2) := by
  rw [coopElimP12_def, coopElimP21_def]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(eq_div_iff h).mpr (by linear_combination h1 - β * c * h2),
    (eq_div_iff h).mpr (by linear_combination h2 - β * b * h1)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have h1' := (eq_div_iff h).mp h1; have h2' := (eq_div_iff h).mp h2
  exact ⟨mul_right_cancel₀ h (by linear_combination h1' + β * c * h2'),
         mul_right_cancel₀ h (by linear_combination h2' + β * b * h1')⟩

/-- Under `coopElimP12` and `coopElimP21`, `coopWeightedObj` equals `coopReducedObj`. -/
theorem coopWeightedObj_eq_coopReducedObj (μ1 μ2 β b c PU1 PU2 Pu1 Pu2 : ℝ) :
    coopWeightedObj μ1 μ2 b c
      (coopElimP12 β b c PU1 PU2 Pu1 Pu2) (coopElimP21 β b c PU1 PU2 Pu1 Pu2) =
    coopReducedObj μ1 μ2 β b c PU1 PU2 Pu1 Pu2 := by
  rw [coopWeightedObj_def, coopElimP12_def, coopElimP21_def, coopReducedObj_def,
    coopA_def, coopB_def]

/-- Constant right-hand side $C_1 = \mu_1 b (1 - \beta^2 b c + B c) -
\mu_2 \beta b c (1 - \beta^2 b c + A b)$ of the first stationarity equation. -/
def coopC1 (μ1 μ2 β b c PU1 PU2 : ℝ) : ℝ :=
  μ1 * b * (1 - β ^ 2 * b * c + coopB β b PU1 PU2 * c) -
    μ2 * β * b * c * (1 - β ^ 2 * b * c + coopA β c PU1 PU2 * b)
/-- Definitional expansion of `coopC1`. -/
theorem coopC1_def (μ1 μ2 β b c PU1 PU2 : ℝ) :
    coopC1 μ1 μ2 β b c PU1 PU2 =
      μ1 * b * (1 - β ^ 2 * b * c + coopB β b PU1 PU2 * c) -
        μ2 * β * b * c * (1 - β ^ 2 * b * c + coopA β c PU1 PU2 * b) := by rfl

/-- Constant right-hand side $C_2 = \mu_2 c (1 - \beta^2 b c + A b) -
\mu_1 \beta b c (1 - \beta^2 b c + B c)$ of the second stationarity equation. -/
def coopC2 (μ1 μ2 β b c PU1 PU2 : ℝ) : ℝ :=
  μ2 * c * (1 - β ^ 2 * b * c + coopA β c PU1 PU2 * b) -
    μ1 * β * b * c * (1 - β ^ 2 * b * c + coopB β b PU1 PU2 * c)
/-- Definitional expansion of `coopC2`. -/
theorem coopC2_def (μ1 μ2 β b c PU1 PU2 : ℝ) :
    coopC2 μ1 μ2 β b c PU1 PU2 =
      μ2 * c * (1 - β ^ 2 * b * c + coopA β c PU1 PU2 * b) -
        μ1 * β * b * c * (1 - β ^ 2 * b * c + coopB β b PU1 PU2 * c) := by rfl

/-- Linear-system coefficient $C = \beta b^2 c (\mu_1 + \mu_2)$. -/
def coopC (μ1 μ2 β b c : ℝ) : ℝ := β * b ^ 2 * c * (μ1 + μ2)
/-- Definitional expansion of `coopC`. -/
theorem coopC_def (μ1 μ2 β b c : ℝ) : coopC μ1 μ2 β b c = β * b ^ 2 * c * (μ1 + μ2) := by rfl

/-- Linear-system coefficient $D = b c (\mu_1 + \mu_2 \beta^2 b c)$. -/
def coopD (μ1 μ2 β b c : ℝ) : ℝ := b * c * (μ1 + μ2 * β ^ 2 * b * c)
/-- Definitional expansion of `coopD`. -/
theorem coopD_def (μ1 μ2 β b c : ℝ) :
    coopD μ1 μ2 β b c = b * c * (μ1 + μ2 * β ^ 2 * b * c) := by rfl

/-- Linear-system coefficient $E = b c (\mu_2 + \mu_1 \beta^2 b c)$. -/
def coopE (μ1 μ2 β b c : ℝ) : ℝ := b * c * (μ2 + μ1 * β ^ 2 * b * c)
/-- Definitional expansion of `coopE`. -/
theorem coopE_def (μ1 μ2 β b c : ℝ) :
    coopE μ1 μ2 β b c = b * c * (μ2 + μ1 * β ^ 2 * b * c) := by rfl

/-- Linear-system coefficient $F = \beta b c^2 (\mu_1 + \mu_2)$. -/
def coopF (μ1 μ2 β b c : ℝ) : ℝ := β * b * c ^ 2 * (μ1 + μ2)
/-- Definitional expansion of `coopF`. -/
theorem coopF_def (μ1 μ2 β b c : ℝ) : coopF μ1 μ2 β b c = β * b * c ^ 2 * (μ1 + μ2) := by rfl

private lemma hasDerivAt_macRate_of_pos {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt macRate (1 / (2 * Real.log 2 * (1 + x))) x := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hlog := ((Real.hasDerivAt_log hx.ne').comp x
    ((hasDerivAt_id x).const_add 1)).const_mul (1 / (2 * Real.log 2))
  have hfn : (fun t ↦ 1 / (2 * Real.log 2) * (Real.log ∘ fun t ↦ 1 + t) t) = macRate := by
    ext t; simp only [Function.comp_apply, macRate_def, Real.logb]; ring
  rw [hfn] at hlog; convert hlog using 1; field_simp [hlog2, hx.ne']

/-- Partial derivative of `coopReducedObj` with respect to $P_{u1}$ when
$1 - \beta^2 b c \neq 0$, $1 + b P_{12} > 0$, and $1 + c P_{21} > 0$. -/
theorem hasDerivAt_coopReducedObj_Pu1 {μ1 μ2 β b c PU1 PU2 Pu1 Pu2 : ℝ}
    (hnd : 1 - β ^ 2 * b * c ≠ 0)
    (h1 : 0 < 1 + b * coopElimP12 β b c PU1 PU2 Pu1 Pu2)
    (h2 : 0 < 1 + c * coopElimP21 β b c PU1 PU2 Pu1 Pu2) :
    HasDerivAt (fun x ↦ coopReducedObj μ1 μ2 β b c PU1 PU2 x Pu2)
      ((coopD μ1 μ2 β b c * Pu2 - coopC μ1 μ2 β b c * Pu1 - coopC1 μ1 μ2 β b c PU1 PU2) /
        (2 * Real.log 2 * (1 - β ^ 2 * b * c) ^ 2 *
          (1 + b * coopElimP12 β b c PU1 PU2 Pu1 Pu2) *
          (1 + c * coopElimP21 β b c PU1 PU2 Pu1 Pu2))) Pu1 := by
  let Δ := 1 - β ^ 2 * b * c
  let X1 := 1 + b * coopElimP12 β b c PU1 PU2 Pu1 Pu2
  let X2 := 1 + c * coopElimP21 β b c PU1 PU2 Pu1 Pu2
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hu1 : HasDerivAt (fun x ↦ b * ((coopA β c PU1 PU2 - x + β * c * Pu2) / Δ))
      (b * (-1 / Δ)) Pu1 := by
    have hlin : HasDerivAt (fun x ↦ coopA β c PU1 PU2 - x + β * c * Pu2) (-1) Pu1 := by
      simpa using ((hasDerivAt_const Pu1 (coopA β c PU1 PU2)).sub
        (hasDerivAt_id Pu1)).add_const (β * c * Pu2)
    exact (hlin.div_const Δ).const_mul b
  have hu2 : HasDerivAt (fun x ↦ c * ((coopB β b PU1 PU2 - Pu2 + β * b * x) / Δ))
      (c * (β * b / Δ)) Pu1 := by
    have hlin : HasDerivAt (fun x ↦ coopB β b PU1 PU2 - Pu2 + β * b * x) (β * b) Pu1 := by
      simpa using ((hasDerivAt_id Pu1).const_mul (β * b)).const_add (coopB β b PU1 PU2 - Pu2)
    exact (hlin.div_const Δ).const_mul c
  have hsum := (((hasDerivAt_macRate_of_pos h1).comp Pu1 hu1).const_mul μ1).add
    (((hasDerivAt_macRate_of_pos h2).comp Pu1 hu2).const_mul μ2)
  change HasDerivAt (fun x ↦ coopReducedObj μ1 μ2 β b c PU1 PU2 x Pu2) _ Pu1 at hsum
  convert hsum using 1
  have hX1 : Δ * X1 = Δ + b * (coopA β c PU1 PU2 - Pu1 + β * c * Pu2) := by
    dsimp [X1, Δ]; rw [coopElimP12_def, coopA_def]; field_simp [hnd]
  have hX2 : Δ * X2 = Δ + c * (coopB β b PU1 PU2 - Pu2 + β * b * Pu1) := by
    dsimp [X2, Δ]; rw [coopElimP21_def, coopB_def]; field_simp [hnd]
  have hX1_ne : X1 ≠ 0 := h1.ne'; have hX2_ne : X2 ≠ 0 := h2.ne'
  have hden : 2 * Real.log 2 * Δ ^ 2 * X1 * X2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hlog2)
      (pow_ne_zero 2 hnd)) hX1_ne) hX2_ne
  apply mul_right_cancel₀ hden
  have hLHS := div_mul_cancel₀
    (coopD μ1 μ2 β b c * Pu2 - coopC μ1 μ2 β b c * Pu1 - coopC1 μ1 μ2 β b c PU1 PU2) hden
  have hRHS : (μ1 * (1 / (2 * Real.log 2 * X1) * (b * (-1 / Δ))) +
      μ2 * (1 / (2 * Real.log 2 * X2) * (c * (β * b / Δ)))) *
      (2 * Real.log 2 * Δ ^ 2 * X1 * X2) =
      -μ1 * b * (Δ * X2) + μ2 * β * b * c * (Δ * X1) := by field_simp [hlog2, hnd, hX1_ne, hX2_ne]
  change (coopD μ1 μ2 β b c * Pu2 - coopC μ1 μ2 β b c * Pu1 - coopC1 μ1 μ2 β b c PU1 PU2) /
      (2 * Real.log 2 * Δ ^ 2 * X1 * X2) * (2 * Real.log 2 * Δ ^ 2 * X1 * X2) =
    (μ1 * (1 / (2 * Real.log 2 * X1) * (b * (-1 / Δ))) +
      μ2 * (1 / (2 * Real.log 2 * X2) * (c * (β * b / Δ)))) *
      (2 * Real.log 2 * Δ ^ 2 * X1 * X2)
  rw [hLHS, hRHS, hX1, hX2, coopD_def, coopC_def, coopC1_def]; dsimp [Δ]; ring

/-- Partial derivative of `coopReducedObj` with respect to $P_{u2}$ when
$1 - \beta^2 b c \neq 0$, $1 + b P_{12} > 0$, and $1 + c P_{21} > 0$. -/
theorem hasDerivAt_coopReducedObj_Pu2 {μ1 μ2 β b c PU1 PU2 Pu1 Pu2 : ℝ}
    (hnd : 1 - β ^ 2 * b * c ≠ 0)
    (h1 : 0 < 1 + b * coopElimP12 β b c PU1 PU2 Pu1 Pu2)
    (h2 : 0 < 1 + c * coopElimP21 β b c PU1 PU2 Pu1 Pu2) :
    HasDerivAt (fun y ↦ coopReducedObj μ1 μ2 β b c PU1 PU2 Pu1 y)
      ((coopE μ1 μ2 β b c * Pu1 - coopF μ1 μ2 β b c * Pu2 - coopC2 μ1 μ2 β b c PU1 PU2) /
        (2 * Real.log 2 * (1 - β ^ 2 * b * c) ^ 2 *
          (1 + b * coopElimP12 β b c PU1 PU2 Pu1 Pu2) *
          (1 + c * coopElimP21 β b c PU1 PU2 Pu1 Pu2))) Pu2 := by
  have hnd' : 1 - β ^ 2 * c * b ≠ 0 := by rwa [mul_right_comm (β ^ 2) c b]
  have hP1 : coopElimP12 β c b PU2 PU1 Pu2 Pu1 = coopElimP21 β b c PU1 PU2 Pu1 Pu2 := by
    rw [coopElimP12_def, coopElimP21_def, mul_right_comm (β ^ 2) c b]
  have hP2 : coopElimP21 β c b PU2 PU1 Pu2 Pu1 = coopElimP12 β b c PU1 PU2 Pu1 Pu2 := by
    rw [coopElimP21_def, coopElimP12_def, mul_right_comm (β ^ 2) c b]
  have hd := hasDerivAt_coopReducedObj_Pu1 (μ1 := μ2) (μ2 := μ1) hnd'
    (by rwa [hP1]) (by rwa [hP2])
  have hfn : (fun y ↦ coopReducedObj μ2 μ1 β c b PU2 PU1 y Pu1) =
      fun y ↦ coopReducedObj μ1 μ2 β b c PU1 PU2 Pu1 y := by
    ext y; rw [coopReducedObj_def, coopReducedObj_def, coopA_def, coopB_def, coopA_def, coopB_def,
      mul_right_comm (β ^ 2) c b, add_comm]
  rw [hfn, hP1, hP2] at hd; convert hd using 1
  rw [coopD_def, coopC_def, coopC1_def, coopE_def, coopF_def, coopC2_def, coopA_def, coopB_def,
    coopA_def, coopB_def, mul_right_comm (β ^ 2) c b]; ring

/-- Vanishing of the partial derivative of `coopReducedObj` with respect to $P_{u1}$ is
equivalent to the linear equation $D P_{u2} - C P_{u1} = C_1$. -/
theorem coopReducedObj_partial_deriv_eq_zero_iff_eq55 {μ1 μ2 β b c PU1 PU2 Pu1 Pu2 : ℝ}
    (hnd : 1 - β ^ 2 * b * c ≠ 0) (h1 : 0 < 1 + b * coopElimP12 β b c PU1 PU2 Pu1 Pu2)
    (h2 : 0 < 1 + c * coopElimP21 β b c PU1 PU2 Pu1 Pu2) :
    deriv (fun x ↦ coopReducedObj μ1 μ2 β b c PU1 PU2 x Pu2) Pu1 = 0 ↔
      coopD μ1 μ2 β b c * Pu2 - coopC μ1 μ2 β b c * Pu1 = coopC1 μ1 μ2 β b c PU1 PU2 := by
  rw [(hasDerivAt_coopReducedObj_Pu1 hnd h1 h2).deriv]
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2); have hsq := sq_pos_of_ne_zero hnd
  rw [div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero]

/-- Vanishing of the partial derivative of `coopReducedObj` with respect to $P_{u2}$ is
equivalent to the linear equation $E P_{u1} - F P_{u2} = C_2$. -/
theorem coopReducedObj_partial_deriv_eq_zero_iff_eq56 {μ1 μ2 β b c PU1 PU2 Pu1 Pu2 : ℝ}
    (hnd : 1 - β ^ 2 * b * c ≠ 0) (h1 : 0 < 1 + b * coopElimP12 β b c PU1 PU2 Pu1 Pu2)
    (h2 : 0 < 1 + c * coopElimP21 β b c PU1 PU2 Pu1 Pu2) :
    deriv (fun y ↦ coopReducedObj μ1 μ2 β b c PU1 PU2 Pu1 y) Pu2 = 0 ↔
      coopE μ1 μ2 β b c * Pu1 - coopF μ1 μ2 β b c * Pu2 = coopC2 μ1 μ2 β b c PU1 PU2 := by
  rw [(hasDerivAt_coopReducedObj_Pu2 hnd h1 h2).deriv]
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2); have hsq := sq_pos_of_ne_zero hnd
  rw [div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero]

/-! ### Closed-Form Matrix System, Determinant Factorization, and Degeneracy -/

/-- Determinant $E D - F C$ of the $2 \times 2$ linear stationarity system. -/
def coopDet (μ1 μ2 β b c : ℝ) : ℝ :=
  coopE μ1 μ2 β b c * coopD μ1 μ2 β b c - coopF μ1 μ2 β b c * coopC μ1 μ2 β b c
/-- Definitional expansion of `coopDet`. -/
theorem coopDet_def (μ1 μ2 β b c : ℝ) :
    coopDet μ1 μ2 β b c =
      coopE μ1 μ2 β b c * coopD μ1 μ2 β b c - coopF μ1 μ2 β b c * coopC μ1 μ2 β b c := by rfl

/-- First component $\tilde{P}_{u1} = (F C_1 + D C_2) / (E D - F C)$ of the matrix formula. -/
def coopMatrixPu1 (μ1 μ2 β b c PU1 PU2 : ℝ) : ℝ :=
  (coopF μ1 μ2 β b c * coopC1 μ1 μ2 β b c PU1 PU2 +
    coopD μ1 μ2 β b c * coopC2 μ1 μ2 β b c PU1 PU2) / coopDet μ1 μ2 β b c
/-- Definitional expansion of `coopMatrixPu1`. -/
theorem coopMatrixPu1_def (μ1 μ2 β b c PU1 PU2 : ℝ) :
    coopMatrixPu1 μ1 μ2 β b c PU1 PU2 =
      (coopF μ1 μ2 β b c * coopC1 μ1 μ2 β b c PU1 PU2 +
        coopD μ1 μ2 β b c * coopC2 μ1 μ2 β b c PU1 PU2) / coopDet μ1 μ2 β b c := by rfl

/-- Second component $\tilde{P}_{u2} = (E C_1 + C C_2) / (E D - F C)$ of the matrix formula. -/
def coopMatrixPu2 (μ1 μ2 β b c PU1 PU2 : ℝ) : ℝ :=
  (coopE μ1 μ2 β b c * coopC1 μ1 μ2 β b c PU1 PU2 +
    coopC μ1 μ2 β b c * coopC2 μ1 μ2 β b c PU1 PU2) / coopDet μ1 μ2 β b c
/-- Definitional expansion of `coopMatrixPu2`. -/
theorem coopMatrixPu2_def (μ1 μ2 β b c PU1 PU2 : ℝ) :
    coopMatrixPu2 μ1 μ2 β b c PU1 PU2 =
      (coopE μ1 μ2 β b c * coopC1 μ1 μ2 β b c PU1 PU2 +
        coopC μ1 μ2 β b c * coopC2 μ1 μ2 β b c PU1 PU2) / coopDet μ1 μ2 β b c := by rfl

/-- Power-splitting factor formula
$\tilde{\rho} = \beta (b \tilde{P}_{12} + c \tilde{P}_{21} + b c \tilde{P}_{12} \tilde{P}_{21}) /
(\eta (\tilde{S} + N))$ obtained from harvested-energy saturation. -/
def coopOptimalRhoFormula (β η h1 h2 b c N P12 P21 Pu1 Pu2 : ℝ) : ℝ :=
  β * (b * P12 + c * P21 + b * c * P12 * P21) /
    (η * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N))
/-- Definitional expansion of `coopOptimalRhoFormula`. -/
theorem coopOptimalRhoFormula_def (β η h1 h2 b c N P12 P21 Pu1 Pu2 : ℝ) :
    coopOptimalRhoFormula β η h1 h2 b c N P12 P21 Pu1 Pu2 =
      β * (b * P12 + c * P21 + b * c * P12 * P21) /
        (η * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N)) := by rfl

/-- Whenever the determinant $E D - F C$ is non-zero, `coopMatrixPu1` and `coopMatrixPu2` form
the unique solution of the linear stationarity system. -/
theorem coopMatrix_iff_linear_system {μ1 μ2 β b c PU1 PU2 Pu1 Pu2 : ℝ}
    (hDet : coopDet μ1 μ2 β b c ≠ 0) :
    (coopD μ1 μ2 β b c * Pu2 - coopC μ1 μ2 β b c * Pu1 = coopC1 μ1 μ2 β b c PU1 PU2 ∧
      coopE μ1 μ2 β b c * Pu1 - coopF μ1 μ2 β b c * Pu2 = coopC2 μ1 μ2 β b c PU1 PU2) ↔
      (Pu1 = coopMatrixPu1 μ1 μ2 β b c PU1 PU2 ∧ Pu2 = coopMatrixPu2 μ1 μ2 β b c PU1 PU2) := by
  rw [coopMatrixPu1_def, coopMatrixPu2_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(eq_div_iff hDet).mpr ?_, (eq_div_iff hDet).mpr ?_⟩
    · rw [coopDet_def]; linear_combination coopF μ1 μ2 β b c * h1 + coopD μ1 μ2 β b c * h2
    · rw [coopDet_def]; linear_combination coopE μ1 μ2 β b c * h1 + coopC μ1 μ2 β b c * h2
  · rintro ⟨h1, h2⟩
    have h1' := (eq_div_iff hDet).mp h1; have h2' := (eq_div_iff hDet).mp h2
    rw [coopDet_def] at h1' h2'
    refine ⟨mul_right_cancel₀ hDet ?_, mul_right_cancel₀ hDet ?_⟩
    · rw [coopDet_def]; linear_combination coopD μ1 μ2 β b c * h2' - coopC μ1 μ2 β b c * h1'
    · rw [coopDet_def]; linear_combination coopE μ1 μ2 β b c * h1' - coopF μ1 μ2 β b c * h2'

/-- Polynomial factorization $E D - F C = b^2 c^2 \mu_1 \mu_2 (1 - \beta^2 b c)^2$ of the
stationarity determinant. -/
theorem coopDet_eq (μ1 μ2 β b c : ℝ) :
    coopDet μ1 μ2 β b c = b ^ 2 * c ^ 2 * μ1 * μ2 * (1 - β ^ 2 * b * c) ^ 2 := by
  rw [coopDet_def, coopE_def, coopD_def, coopF_def, coopC_def]; ring

/-- Characterization of when the determinant $E D - F C$ is non-zero. -/
theorem coopDet_ne_zero_iff {μ1 μ2 β b c : ℝ} :
    coopDet μ1 μ2 β b c ≠ 0 ↔ b ≠ 0 ∧ c ≠ 0 ∧ μ1 ≠ 0 ∧ μ2 ≠ 0 ∧ 1 - β ^ 2 * b * c ≠ 0 := by
  rw [coopDet_eq]; simp only [ne_eq, mul_eq_zero, sq_eq_zero_iff]; tauto

/-- Degeneracy identity: if $\beta^2 b c = 1$, then $E D = F C$ (so $E D - F C = 0$). -/
theorem coopE_mul_coopD_eq_coopF_mul_coopC_of_sq_mul_eq_one {μ1 μ2 β b c : ℝ}
    (h : β ^ 2 * b * c = 1) :
    coopE μ1 μ2 β b c * coopD μ1 μ2 β b c = coopF μ1 μ2 β b c * coopC μ1 μ2 β b c := by
  have hDet : coopDet μ1 μ2 β b c = 0 := by rw [coopDet_eq, h, sub_self]; ring
  rw [coopDet_def] at hDet; linarith

/-- Collinearity of the two linear stationarity equations when $\beta^2 b c = 1$: the second
residual $E P_{u1} - F P_{u2} - C_2$ equals $-\beta c$ times the first residual
$D P_{u2} - C P_{u1} - C_1$, so for $\beta, c \neq 0$ both equations are equivalent. -/
theorem coopLinearSystem_collinear_of_sq_mul_eq_one {μ1 μ2 β b c PU1 PU2 Pu1 Pu2 : ℝ}
    (h : β ^ 2 * b * c = 1) (hβ : β ≠ 0) (hc : c ≠ 0) :
    (coopE μ1 μ2 β b c * Pu1 - coopF μ1 μ2 β b c * Pu2 - coopC2 μ1 μ2 β b c PU1 PU2 =
      -β * c * (coopD μ1 μ2 β b c * Pu2 - coopC μ1 μ2 β b c * Pu1 -
        coopC1 μ1 μ2 β b c PU1 PU2)) ∧
    (coopE μ1 μ2 β b c * Pu1 - coopF μ1 μ2 β b c * Pu2 = coopC2 μ1 μ2 β b c PU1 PU2 ↔
      coopD μ1 μ2 β b c * Pu2 - coopC μ1 μ2 β b c * Pu1 = coopC1 μ1 μ2 β b c PU1 PU2) := by
  have h0 : 1 - β ^ 2 * b * c = 0 := by linarith
  have hD : coopD μ1 μ2 β b c = b * c * (μ1 + μ2) := by
    rw [coopD_def]; linear_combination μ2 * b * c * h
  have hE : coopE μ1 μ2 β b c = b * c * (μ1 + μ2) := by
    rw [coopE_def]; linear_combination μ1 * b * c * h
  have hC1 : coopC1 μ1 μ2 β b c PU1 PU2 = b * c * (μ1 + μ2) * (PU2 - β * b * PU1) := by
    rw [coopC1_def, h0, zero_add, coopA_def, coopB_def]; linear_combination μ2 * b * c * PU2 * h
  have hC2 : coopC2 μ1 μ2 β b c PU1 PU2 = -β * b * c ^ 2 * (μ1 + μ2) * (PU2 - β * b * PU1) := by
    rw [coopC2_def, h0, zero_add, coopA_def, coopB_def]; linear_combination -μ2 * b * c * PU1 * h
  have hrel : coopE μ1 μ2 β b c * Pu1 - coopF μ1 μ2 β b c * Pu2 - coopC2 μ1 μ2 β b c PU1 PU2 =
      -β * c * (coopD μ1 μ2 β b c * Pu2 - coopC μ1 μ2 β b c * Pu1 -
        coopC1 μ1 μ2 β b c PU1 PU2) := by
    rw [hE, coopF_def, hC2, hD, coopC_def, hC1]; linear_combination -b * c * (μ1 + μ2) * Pu1 * h
  refine ⟨hrel, ?_⟩
  rw [← sub_eq_zero, ← sub_eq_zero (a := coopD _ _ _ _ _ * Pu2 - _), hrel, mul_eq_zero]
  exact or_iff_right (mul_ne_zero (neg_ne_zero.mpr hβ) hc)

/-- When $\beta, b, c > 0$, $\beta^2 b c = 1$, and $\beta b P_{U1} \le P_{U2}$, the linear
stationarity system admits infinitely many strictly positive solutions
$(t, P_{U2} - \beta b P_{U1} + \beta b t)$ parametrized by $t > 0$. -/
theorem coopLinearSystem_infinite_solutions_of_sq_mul_eq_one {μ1 μ2 β b c PU1 PU2 : ℝ}
    (h : β ^ 2 * b * c = 1) (hβ : 0 < β) (hb : 0 < b) (hc : 0 < c) (hPU : β * b * PU1 ≤ PU2) :
    ∀ t : ℝ, 0 < t →
      let Pu1 := t
      let Pu2 := PU2 - β * b * PU1 + β * b * t
      0 < Pu1 ∧ 0 < Pu2 ∧
      coopD μ1 μ2 β b c * Pu2 - coopC μ1 μ2 β b c * Pu1 = coopC1 μ1 μ2 β b c PU1 PU2 ∧
      coopE μ1 μ2 β b c * Pu1 - coopF μ1 μ2 β b c * Pu2 = coopC2 μ1 μ2 β b c PU1 PU2 := by
  intro t ht; dsimp only
  have h0 : 1 - β ^ 2 * b * c = 0 := by linarith
  have hD : coopD μ1 μ2 β b c = b * c * (μ1 + μ2) := by
    rw [coopD_def]; linear_combination μ2 * b * c * h
  have hC1 : coopC1 μ1 μ2 β b c PU1 PU2 = b * c * (μ1 + μ2) * (PU2 - β * b * PU1) := by
    rw [coopC1_def, h0, zero_add, coopA_def, coopB_def]; linear_combination μ2 * b * c * PU2 * h
  have h1 : coopD μ1 μ2 β b c * (PU2 - β * b * PU1 + β * b * t) -
      coopC μ1 μ2 β b c * t = coopC1 μ1 μ2 β b c PU1 PU2 := by rw [hD, coopC_def, hC1]; ring
  exact ⟨ht, by nlinarith [mul_pos (mul_pos hβ hb) ht], h1,
    (coopLinearSystem_collinear_of_sq_mul_eq_one h hβ.ne' hc.ne').2.mpr h1⟩

/-- Non-uniqueness of globally optimal cooperative power allocations in the degenerate regime
$\beta^2 b c = 1$ under all standing physical assumptions. -/
theorem coopP4Optimal_not_unique_of_sq_mul_eq_one :
    ∃ β η μ1 μ2 h1 h2 h12 h21 N N1 N2 Np PU1 PU2 b c ρ
      P12 P21 Pu1 Pu2 P12' P21' Pu1' Pu2' : ℝ,
      0 < β ∧ 0 < η ∧ η ≤ 1 ∧ 0 < μ1 ∧ 0 < μ2 ∧ 0 < h1 ∧ 0 < h2 ∧ 0 < h12 ∧ 0 < h21 ∧
      0 < N1 ∧ 0 < N2 ∧ N = 1000 * N1 ∧ N = 1000 * N2 ∧ 0 < Np ∧ 0 < PU1 ∧ 0 < PU2 ∧
      b = h12 ^ 2 / N2 ∧ c = h21 ^ 2 / N1 ∧
      β ^ 2 * b * c = 1 ∧ (Pu1, Pu2, P12, P21) ≠ (Pu1', Pu2', P12', P21') ∧
      IsCoopP4Optimal β η μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 ∧
      IsCoopP4Optimal β η μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12' P21' Pu1' Pu2' := by
  have hMax : ∀ ρ'' x y u1 u2 : ℝ,
      IsCoopP4Feasible 10 1 10 10 (1 / 10) (1 / 10) 1 1 2 1 ρ'' x y u1 u2 →
      coopWeightedObj 1 1 (1 / 10) (1 / 10) x y ≤
        coopWeightedObj 1 1 (1 / 10) (1 / 10) (1 / 2) (1 / 2) := by
    rintro ρ'' x y u1 u2 ⟨_, _, hx, hy, _, hu2, _, h41, _, _⟩
    have harg : 1 / 10 * x + 1 / 10 * y + (1 / 10 * x) * (1 / 10 * y) ≤
        1 / 10 * (1 / 2) + 1 / 10 * (1 / 2) + (1 / 10 * (1 / 2)) * (1 / 10 * (1 / 2)) := by
      nlinarith [sq_nonneg (x - y), show x + y ≤ 1 by linarith]
    simp only [coopWeightedObj_def, one_mul]
    rw [macRate_add (by linarith) (by linarith), macRate_add (by norm_num) (by norm_num)]
    exact (macRate_le_macRate_iff (by nlinarith) (by norm_num)).mpr harg
  refine ⟨10, 1, 1, 1, 10, 10, 1 / 100, 1 / 100, 1, 1 / 1000, 1 / 1000, 1, 2, 1, 1 / 10, 1 / 10,
    1 / 2, 1 / 2, 1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 1, 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun h ↦ by norm_num [Prod.ext_iff] at h, ?_, ?_⟩
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by rw [coopSignalPower_def]; norm_num, ?_⟩, hMax⟩
    rw [macRate_add (by norm_num) (by norm_num), coopSignalPower_def]
    exact (macRate_le_macRate_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by rw [coopSignalPower_def]; norm_num, ?_⟩, hMax⟩
    rw [macRate_add (by norm_num) (by norm_num), coopSignalPower_def]
    exact (macRate_le_macRate_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-! ### Unconstrained Stationary-Point Simplification and Repaired Characterization -/

/-- For all non-degenerate parameters ($\mathrm{coopDet} \neq 0$), `coopMatrixPu1` evaluates
identically to $P_{U1} + 1 / b + \beta$. -/
theorem coopMatrixPu1_eq {μ1 μ2 β b c PU1 PU2 : ℝ} (hDet : coopDet μ1 μ2 β b c ≠ 0) :
    coopMatrixPu1 μ1 μ2 β b c PU1 PU2 = PU1 + 1 / b + β := by
  have hb : b ≠ 0 := (coopDet_ne_zero_iff.mp hDet).1
  rw [coopMatrixPu1_def, div_eq_iff hDet]; apply mul_right_cancel₀ hb
  calc (coopF μ1 μ2 β b c * coopC1 μ1 μ2 β b c PU1 PU2 +
        coopD μ1 μ2 β b c * coopC2 μ1 μ2 β b c PU1 PU2) * b
      = (PU1 * b + 1 + β * b) * coopDet μ1 μ2 β b c := by
        rw [coopF_def, coopD_def, coopC1_def, coopC2_def, coopA_def, coopB_def, coopDet_eq]; ring
    _ = (PU1 + 1 / b + β) * coopDet μ1 μ2 β b c * b := by field_simp [hb]

/-- For all non-degenerate parameters ($\mathrm{coopDet} \neq 0$), `coopMatrixPu2` evaluates
identically to $P_{U2} + 1 / c + \beta$. -/
theorem coopMatrixPu2_eq {μ1 μ2 β b c PU1 PU2 : ℝ} (hDet : coopDet μ1 μ2 β b c ≠ 0) :
    coopMatrixPu2 μ1 μ2 β b c PU1 PU2 = PU2 + 1 / c + β := by
  have hc : c ≠ 0 := (coopDet_ne_zero_iff.mp hDet).2.1
  rw [coopMatrixPu2_def, div_eq_iff hDet]; apply mul_right_cancel₀ hc
  calc (coopE μ1 μ2 β b c * coopC1 μ1 μ2 β b c PU1 PU2 +
        coopC μ1 μ2 β b c * coopC2 μ1 μ2 β b c PU1 PU2) * c
      = (PU2 * c + 1 + β * c) * coopDet μ1 μ2 β b c := by
        rw [coopE_def, coopC_def, coopC1_def, coopC2_def, coopA_def, coopB_def, coopDet_eq]; ring
    _ = (PU2 + 1 / c + β) * coopDet μ1 μ2 β b c * c := by field_simp [hc]

/-- Substituting `coopMatrixPu1` and `coopMatrixPu2` into `coopElimP12` yields
$\tilde{P}_{12} = -1 / b$ identically for all non-degenerate parameters. -/
theorem coopElimP12_coopMatrix_eq {μ1 μ2 β b c PU1 PU2 : ℝ} (hDet : coopDet μ1 μ2 β b c ≠ 0) :
    coopElimP12 β b c PU1 PU2
      (coopMatrixPu1 μ1 μ2 β b c PU1 PU2) (coopMatrixPu2 μ1 μ2 β b c PU1 PU2) = -1 / b := by
  rcases coopDet_ne_zero_iff.mp hDet with ⟨hb, hc, _, _, hnd⟩
  rw [coopMatrixPu1_eq hDet, coopMatrixPu2_eq hDet, coopElimP12_def, div_eq_div_iff hnd hb]
  calc (PU1 - β * c * PU2 - (PU1 + 1 / b + β) + β * c * (PU2 + 1 / c + β)) * b
      = -(1 / b * b) + β * (c * (1 / c)) * b + (-β + β ^ 2 * c) * b := by ring
    _ = -1 * (1 - β ^ 2 * b * c) := by rw [one_div_mul_cancel hb, mul_one_div_cancel hc]; ring

/-- Substituting `coopMatrixPu1` and `coopMatrixPu2` into `coopElimP21` yields
$\tilde{P}_{21} = -1 / c$ identically for all non-degenerate parameters. -/
theorem coopElimP21_coopMatrix_eq {μ1 μ2 β b c PU1 PU2 : ℝ} (hDet : coopDet μ1 μ2 β b c ≠ 0) :
    coopElimP21 β b c PU1 PU2
      (coopMatrixPu1 μ1 μ2 β b c PU1 PU2) (coopMatrixPu2 μ1 μ2 β b c PU1 PU2) = -1 / c := by
  rcases coopDet_ne_zero_iff.mp hDet with ⟨hb, hc, _, _, hnd⟩
  rw [coopMatrixPu1_eq hDet, coopMatrixPu2_eq hDet, coopElimP21_def, div_eq_div_iff hnd hc]
  calc (PU2 - β * b * PU1 - (PU2 + 1 / c + β) + β * b * (PU1 + 1 / b + β)) * c
      = -(1 / c * c) + β * (b * (1 / b)) * c + (-β + β ^ 2 * b) * c := by ring
    _ = -1 * (1 - β ^ 2 * b * c) := by rw [one_div_mul_cancel hc, mul_one_div_cancel hb]; ring

/-- For all positive parameters $b, c, \mu_1, \mu_2 > 0$ with $1 - \beta^2 b c \neq 0$, the
unconstrained matrix formula produces strictly negative fresh transmit powers
$\tilde{P}_{12} = -1 / b < 0$ and $\tilde{P}_{21} = -1 / c < 0$, and is therefore never
feasible for `IsCoopP4Feasible`. -/
theorem not_isCoopP4Feasible_coopMatrix {μ1 μ2 β η h1 h2 b c N Np PU1 PU2 ρ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hμ1 : 0 < μ1) (hμ2 : 0 < μ2) (hnd : 1 - β ^ 2 * b * c ≠ 0) :
    let Pu1 := coopMatrixPu1 μ1 μ2 β b c PU1 PU2
    let Pu2 := coopMatrixPu2 μ1 μ2 β b c PU1 PU2
    let P12 := coopElimP12 β b c PU1 PU2 Pu1 Pu2
    let P21 := coopElimP21 β b c PU1 PU2 Pu1 Pu2
    P12 < 0 ∧ P21 < 0 ∧ ¬ IsCoopP4Feasible β η h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 := by
  have hDet := coopDet_ne_zero_iff.mpr ⟨hb.ne', hc.ne', hμ1.ne', hμ2.ne', hnd⟩; dsimp only
  have hP12 : coopElimP12 β b c PU1 PU2
      (coopMatrixPu1 μ1 μ2 β b c PU1 PU2) (coopMatrixPu2 μ1 μ2 β b c PU1 PU2) < 0 := by
    rw [coopElimP12_coopMatrix_eq hDet]; exact div_neg_of_neg_of_pos (by norm_num) hb
  have hP21 : coopElimP21 β b c PU1 PU2
      (coopMatrixPu1 μ1 μ2 β b c PU1 PU2) (coopMatrixPu2 μ1 μ2 β b c PU1 PU2) < 0 := by
    rw [coopElimP21_coopMatrix_eq hDet]; exact div_neg_of_neg_of_pos (by norm_num) hc
  exact ⟨hP12, hP21, fun hFeas ↦ not_le_of_gt hP12 hFeas.2.2.1⟩

/-- Interior power-splitting property $0 < \rho < 1$ at any active-cooperation optimum of
`IsCoopP4Optimal` with non-trivial weights ($\mu_1 \ge 0$, $\mu_1 + \mu_2 > 0$). -/
theorem coopP4_optimal_rho_mem_Ioo
    {β η μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hb : 0 < b) (hc : 0 < c) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hμ1 : 0 ≤ μ1) (hμ : 0 < μ1 + μ2) (hPu1 : 0 < Pu1) (hPu2 : 0 < Pu2)
    (hOpt : IsCoopP4Optimal β η μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2) :
    0 < ρ ∧ ρ < 1 :=
  coopP3_optimal_rho_mem_Ioo hh1 hh2 hb hc hN hNp hμ1 hμ
    (continuousOn_expCostInv_Ici hβ) (continuous_expCost β).continuousOn
    (continuous_expCost β).continuousOn (continuousOn_linearEH_Ici η)
    (expCostInv_strictMonoOn_Ici hβ) (linearEH_strictMonoOn_Ici hη) (by simp) (by simp) hPu1 hPu2
    ((isCoopP3Optimal_expCost_iff_isCoopP4Optimal hβ hη.le hh1.le hh2.le hb.le hc.le hN).mpr hOpt)

/-- Active-cooperation optimality characterization for `IsCoopP4Optimal`: at any global optimal
allocation $(\rho, P_{12}, P_{21}, P_{u1}, P_{u2})$ with $\mu_1 \ge 0$, $\mu_1 + \mu_2 > 0$,
$1 - \beta^2 b c \neq 0$, and active cooperation powers $P_{u1}, P_{u2} > 0$, all four user and
destination constraints hold with equality, the fresh transmit powers satisfy
$P_{12} = \mathrm{coopElimP12}$ and $P_{21} = \mathrm{coopElimP21}$, the objective equals
`coopReducedObj`, and $\rho = \mathrm{coopOptimalRhoFormula}$. -/
theorem coopP4_optimal_characterization
    {β η μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2 : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hb : 0 < b) (hc : 0 < c) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hμ1 : 0 ≤ μ1) (hμ : 0 < μ1 + μ2)
    (hnd : 1 - β ^ 2 * b * c ≠ 0) (hPu1 : 0 < Pu1) (hPu2 : 0 < Pu2)
    (hOpt : IsCoopP4Optimal β η μ1 μ2 h1 h2 b c N Np PU1 PU2 ρ P12 P21 Pu1 Pu2) :
    β * c * P21 + P12 + Pu1 = PU1 ∧ β * b * P12 + P21 + Pu2 = PU2 ∧
    β * (b * P12 + c * P21 + b * c * P12 * P21) =
      η * ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N) ∧
    macRate (b * P12) + macRate (c * P21) =
      macRate ((1 - ρ) * coopSignalPower h1 h2 P12 P21 Pu1 Pu2 / ((1 - ρ) * N + Np)) ∧
    P12 = coopElimP12 β b c PU1 PU2 Pu1 Pu2 ∧ P21 = coopElimP21 β b c PU1 PU2 Pu1 Pu2 ∧
    coopWeightedObj μ1 μ2 b c P12 P21 = coopReducedObj μ1 μ2 β b c PU1 PU2 Pu1 Pu2 ∧
    ρ = coopOptimalRhoFormula β η h1 h2 b c N P12 P21 Pu1 Pu2 := by
  have hP3Opt := (isCoopP3Optimal_expCost_iff_isCoopP4Optimal hβ hη.le hh1.le hh2.le hb.le hc.le
    hN).mpr hOpt
  rcases coopP3_optimal_constraints_eq hh1 hh2 hb hc hN hNp hμ1 hμ
    (continuousOn_expCostInv_Ici hβ) (continuous_expCost β).continuousOn
    (continuous_expCost β).continuousOn (continuousOn_linearEH_Ici η)
    (expCostInv_strictMonoOn_Ici hβ) (linearEH_strictMonoOn_Ici hη)
    (by simp) (by simp) hPu1 hPu2 hP3Opt with ⟨h35, h36, h37, h38⟩
  rcases hOpt.1 with ⟨hρ0, _, hP12, hP21, _, _, _, _, _, _⟩
  have hbP12 := mul_nonneg hb.le hP12; have hcP21 := mul_nonneg hc.le hP21
  have h40 : β * c * P21 + P12 + Pu1 = PU1 := by
    rw [expCost_macRate (by linarith)] at h35; linarith
  have h41 : β * b * P12 + P21 + Pu2 = PU2 := by
    rw [expCost_macRate (by linarith)] at h36; linarith
  have hS_pos := coopSignalPower_pos_of_Pu_pos hh1 hh2 hP12 hP21 hPu1 hPu2
  have h42 : β * (b * P12 + c * P21 + b * c * P12 * P21) =
      η * ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N) := by
    rw [macRate_add (by linarith) (by linarith), expCostInv_def,
      coopHarvestedPower_def, linearEH_def] at h37
    have hRHS0 : 0 ≤ η * (ρ * (coopSignalPower h1 h2 P12 P21 Pu1 Pu2 + N)) / β := by positivity
    have hLHS0 : 0 ≤ b * P12 + c * P21 + b * P12 * (c * P21) := by positivity
    have hmul := (eq_div_iff hβ.ne').mp
      ((macRate_eq_macRate_iff (by linarith) (by linarith)).mp h37)
    linarith
  have hElim : P12 = coopElimP12 β b c PU1 PU2 Pu1 Pu2 ∧
      P21 = coopElimP21 β b c PU1 PU2 Pu1 Pu2 :=
    (coopElim_iff hnd).mp ⟨by linarith, by linarith⟩
  exact ⟨h40, h41, h42, h38, hElim.1, hElim.2,
    by rw [hElim.1, hElim.2, coopWeightedObj_eq_coopReducedObj],
    by rw [coopOptimalRhoFormula_def, eq_div_iff (by positivity)]; linarith⟩

end Papers.arxiv_2111_06444
