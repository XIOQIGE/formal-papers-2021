module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Zirui Zhou, Anthony
   Man-Cho So, "Optimal Non-Convex Exact Recovery in Stochastic Block Model via Projected Power
   Method", arXiv:2106.05644, https://arxiv.org/abs/2106.05644. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05644.Defs
public import Papers.arxiv_2106_05644.ContractionAndTail
public import Papers.arxiv_2106_05644.Projection
public import Papers.arxiv_2106_05644.Concentration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contraction Rate, One-Step Convergence, and Exact Recovery Theorems

This module formalizes the contraction analysis, one-step exact convergence, and finite-sample
and asymptotic exact recovery theorems from Sections 2–3 and Appendix C of `arXiv:2106.05644v1`
(Wang–Liu–Zhou–So) under standard Lean axioms:

- **Contraction rate, iteration counts, and threshold (`ppmKappa`, `ppmN1`, `ppmN2`,
  `ppmTotalIters`, `ppmThresholdN`)**: explicit contraction constant `\kappa`, two-phase iteration
  budgets `N_1 = \lceil 2 \log \log n \rceil + 1` and
  `N_2 = \lceil 2 \log n / \log \log n \rceil`, total iteration count `N_1 + N_2 + 1`, and
  explicit sample-size threshold.
- **Proposition 3 (`ppmGamma_lt_sub_div_four_mul`, `ppmProjection_contraction_of_goodEvent`,
  `prop_contra_PGM`)**: shows `\gamma < (\alpha - \beta) / (4K)` via
  `2(x - 1)/(x + 1) < \log x` and establishes local contraction of projected power iterates in
  `ppmGoodEvent` and with probability at least `1 - n^{-3} - K n^{-c_2}`.
- **Lemma 9 (`ppmProjection_eq_singleton_of_lt_sqrt_gamma_log`, `lem_one_step_conv`)**: shows
  one-step recovery `\mathcal{T}(A H) = \{H^* Q\}` whenever `\|H - H^* Q\|_F < \sqrt{\gamma \log n}`
  and proves the universal high-probability bound `1 - K n^{-c_2}`.
- **Theorems 2 and 1 (`ppmTrajectory_recovery_of_goodEvent`, `thm_2`, `thm_1`)**: establishes
  two-phase convergence to `H^* Q` in `ppmTotalIters n` iterations and stabilization for all
  subsequent steps, both explicitly (`thm_2`) and asymptotically (`thm_1`).

## Main declarations

- `Papers.arxiv_2106_05644.ppmKappa`, `Papers.arxiv_2106_05644.ppmKappa_pos`,
  `Papers.arxiv_2106_05644.ppmKappa_lt_one`
- `Papers.arxiv_2106_05644.ppmN1`, `Papers.arxiv_2106_05644.ppmN2`,
  `Papers.arxiv_2106_05644.ppmTotalIters`, `Papers.arxiv_2106_05644.ppmThresholdN`
- `Papers.arxiv_2106_05644.ppmGamma_lt_sub_div_four_mul`,
  `Papers.arxiv_2106_05644.ppmProjection_contraction_of_goodEvent`,
  `Papers.arxiv_2106_05644.prop_contra_PGM`
- `Papers.arxiv_2106_05644.ppmProjection_eq_singleton_of_lt_sqrt_gamma_log`,
  `Papers.arxiv_2106_05644.lem_one_step_conv`
- `Papers.arxiv_2106_05644.ppmTrajectory_recovery_of_goodEvent`,
  `Papers.arxiv_2106_05644.thm_2`, `Papers.arxiv_2106_05644.thm_1`

## Source correspondence

- `PPM.tex`, `\label{thm-1}`.

## Formalization Notes

None in the statements formalized in this module; in the proof of Theorem `\label{thm-2}`, the
two-case split on the sign of `\log\log n + 2\log(\theta / \phi)` makes the Phase 1 bound hold
unconditionally across all parameter regimes.
-/

public section

namespace Papers.arxiv_2106_05644

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix.Norms.Frobenius ProbabilityTheory

/-! ### Contraction Rate, Iteration Counts, and Sample-Size Threshold -/

section Constants

/-- Contraction rate constant
`\kappa = 4 \max \{ 4\varepsilon(\alpha - \beta)/(\gamma\sqrt{K}), c_1 / (\gamma\sqrt{\log n})
\}`. -/
noncomputable def ppmKappa (K n : ℕ) (α β γ c₁ ε : ℝ) : ℝ :=
  4 * max (4 * ε * (α - β) / (γ * Real.sqrt K)) (c₁ / (γ * Real.sqrt (Real.log n)))

/-- Definitional unfolding of `ppmKappa`. -/
theorem ppmKappa_def (K n : ℕ) (α β γ c₁ ε : ℝ) :
    ppmKappa K n α β γ c₁ ε =
      4 * max (4 * ε * (α - β) / (γ * Real.sqrt K)) (c₁ / (γ * Real.sqrt (Real.log n))) := by
  rfl

/-- Strict positivity of `ppmKappa` when `0 < K`, `β < α`, `0 < γ`, and `0 < ε`. -/
theorem ppmKappa_pos {K n : ℕ} (hK : 0 < K) {α β γ c₁ ε : ℝ} (hβα : β < α) (hγ : 0 < γ)
    (hε : 0 < ε) :
    0 < ppmKappa K n α β γ c₁ ε := by
  rw [ppmKappa_def]
  have h1 : 0 < 4 * ε * (α - β) / (γ * Real.sqrt K) := by
    have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
    have hsub : 0 < α - β := sub_pos.mpr hβα
    positivity
  exact mul_pos (by norm_num) (lt_of_lt_of_le h1 (le_max_left _ _))

/-- Contraction rate `ppmKappa < 1` whenever `ε < γ √K / (16 (α - β))` and
`exp(16 c₁^2 / γ^2) < n`. -/
theorem ppmKappa_lt_one {K n : ℕ} (hK : 0 < K) {α β γ c₁ ε : ℝ} (hβα : β < α) (hγ : 0 < γ)
    (hc₁ : 0 ≤ c₁) (hε : ε < γ * Real.sqrt K / (16 * (α - β)))
    (hn : Real.exp (16 * c₁ ^ 2 / γ ^ 2) < n) :
    ppmKappa K n α β γ c₁ ε < 1 := by
  have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  have hsub : 0 < α - β := sub_pos.mpr hβα
  have hlog : 16 * c₁ ^ 2 / γ ^ 2 < Real.log n := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos _) hn
    rw [Real.lt_log_iff_exp_lt hn_pos]
    exact hn
  have hlog_pos : 0 < Real.log n := lt_of_le_of_lt (by positivity) hlog
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog_pos
  have hterm1 : 4 * (4 * ε * (α - β) / (γ * Real.sqrt K)) < 1 := by
    have hε' : ε * (16 * (α - β)) < γ * Real.sqrt K := (lt_div_iff₀ (by positivity)).mp hε
    have hden : 0 < γ * Real.sqrt K := mul_pos hγ hsqrtK
    rw [show 4 * (4 * ε * (α - β) / (γ * Real.sqrt K)) =
        (ε * (16 * (α - β))) / (γ * Real.sqrt K) by ring]
    exact (div_lt_one hden).mpr hε'
  have hterm2 : 4 * (c₁ / (γ * Real.sqrt (Real.log n))) < 1 := by
    have hsq : (4 * c₁ / γ) ^ 2 < Real.log n := by
      rw [show (4 * c₁ / γ) ^ 2 = 16 * c₁ ^ 2 / γ ^ 2 by ring]
      exact hlog
    have hlt_sqrt : 4 * c₁ / γ < Real.sqrt (Real.log n) := by
      have hnonneg : 0 ≤ 4 * c₁ / γ := by positivity
      calc
        4 * c₁ / γ = Real.sqrt ((4 * c₁ / γ) ^ 2) := (Real.sqrt_sq hnonneg).symm
        _ < Real.sqrt (Real.log n) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    have hlt' : 4 * c₁ < γ * Real.sqrt (Real.log n) := by
      calc
        4 * c₁ = (4 * c₁ / γ) * γ := by field_simp [hγ.ne']
        _ < Real.sqrt (Real.log n) * γ := mul_lt_mul_of_pos_right hlt_sqrt hγ
        _ = γ * Real.sqrt (Real.log n) := mul_comm _ _
    have hden : 0 < γ * Real.sqrt (Real.log n) := mul_pos hγ hsqrt_log_pos
    rw [show 4 * (c₁ / (γ * Real.sqrt (Real.log n))) =
        (4 * c₁) / (γ * Real.sqrt (Real.log n)) by ring]
    exact (div_lt_one hden).mpr hlt'
  rw [ppmKappa_def, mul_max_of_nonneg _ _ (by norm_num)]
  exact max_lt hterm1 hterm2

/-- Phase 1 iteration count `N_1 = \lceil 2 \log\log n \rceil + 1`. -/
noncomputable def ppmN1 (n : ℕ) : ℕ :=
  Nat.ceil (2 * Real.log (Real.log n)) + 1

/-- Definitional unfolding of `ppmN1`. -/
theorem ppmN1_def (n : ℕ) :
    ppmN1 n = Nat.ceil (2 * Real.log (Real.log n)) + 1 := by
  rfl

/-- Phase 2 iteration count `N_2 = \lceil 2 \log n / \log\log n \rceil`. -/
noncomputable def ppmN2 (n : ℕ) : ℕ :=
  Nat.ceil (2 * Real.log n / Real.log (Real.log n))

/-- Definitional unfolding of `ppmN2`. -/
theorem ppmN2_def (n : ℕ) :
    ppmN2 n = Nat.ceil (2 * Real.log n / Real.log (Real.log n)) := by
  rfl

/-- Total number of projected power iterations `N_1 + N_2 + 1`. -/
noncomputable def ppmTotalIters (n : ℕ) : ℕ :=
  ppmN1 n + ppmN2 n + 1

/-- Definitional unfolding of `ppmTotalIters`. -/
theorem ppmTotalIters_def (n : ℕ) :
    ppmTotalIters n = ppmN1 n + ppmN2 n + 1 := by
  rfl

/-- Expanded formula for `ppmTotalIters n`. -/
theorem ppmTotalIters_eq (n : ℕ) :
    ppmTotalIters n =
      Nat.ceil (2 * Real.log (Real.log n)) +
        Nat.ceil (2 * Real.log n / Real.log (Real.log n)) + 2 := by
  rw [ppmTotalIters_def, ppmN1_def, ppmN2_def]
  omega

/-- Explicit sample-size threshold sufficient for two-phase exact recovery. -/
noncomputable def ppmThresholdN (K : ℕ) (α β γ c₁ : ℝ) : ℝ :=
  Real.exp (max (max (64 * c₁ ^ 2 / γ ^ 2) (γ ^ 2 / c₁ ^ 2))
    (max (4 * Real.sqrt 2 * ppmPhi K α β c₁ / Real.sqrt γ) (256 * c₁ ^ 4 / γ ^ 4)))

/-- Definitional unfolding of `ppmThresholdN`. -/
theorem ppmThresholdN_def (K : ℕ) (α β γ c₁ : ℝ) :
    ppmThresholdN K α β γ c₁ =
      Real.exp (max (max (64 * c₁ ^ 2 / γ ^ 2) (γ ^ 2 / c₁ ^ 2))
        (max (4 * Real.sqrt 2 * ppmPhi K α β c₁ / Real.sqrt γ) (256 * c₁ ^ 4 / γ ^ 4))) := by
  rfl

end Constants

/-! ### Private Matrix Permutation and Threshold Helpers -/

section Helpers

private theorem isPermutationMatrix_transpose {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q.IsPermutationMatrix) : Qᵀ.IsPermutationMatrix := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def Q).mp hQ
  rw [Matrix.transpose_permMatrix]
  exact (Matrix.isPermutationMatrix_def _).mpr ⟨σ⁻¹, rfl⟩

private theorem permMatrix_transpose_mul {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q.IsPermutationMatrix) : Qᵀ * Q = 1 := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def Q).mp hQ
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private theorem balanced_gap_self {n K : ℕ} {Hstar : Matrix (Fin n) (Fin K) ℝ}
    (hHstar : Hstar ∈ balancedClusteringMatrices n K) :
    ∀ k l : Fin K, k ≠ l → ∀ i ∈ clusterPartition Hstar k, (1 : ℝ) ≤ Hstar i k - Hstar i l := by
  obtain ⟨I, hdisj, _, _, hHI⟩ := mem_balancedClusteringMatrices_iff.mp hHstar
  intro k l hkl i hi
  rw [clusterPartition_eq_of_spec hHI k] at hi
  have hnot : i ∉ I l := fun hil ↦ (Finset.disjoint_left.mp (hdisj k l hkl)) hi hil
  rw [hHI i k, hHI i l]
  simp [hi, hnot]

private theorem two_mul_sub_div_add_lt_log {x : ℝ} (hx : 1 < x) :
    2 * (x - 1) / (x + 1) < Real.log x := by
  have hy : 0 < x - 1 := sub_pos.mpr hx
  have h := Real.lt_log_one_add_of_pos hy
  have h1 : 1 + (x - 1) = x := by ring
  have h2 : (x - 1) + 2 = x + 1 := by ring
  rwa [h1, h2] at h

private theorem beta_lt_alpha_of_thr {K : ℕ} (hK : 0 < K) {α β : ℝ} (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β) :
    β < α := by
  have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  have hsqrt_lt : Real.sqrt β < Real.sqrt α := by linarith
  exact (Real.sqrt_lt_sqrt_iff hβ.le).mp hsqrt_lt

end Helpers

/-! ### Proposition 3 -/

section PropositionContra

/-- Upper bound `ppmGamma K α β < (α - β) / (4 * K)` above the recovery threshold. -/
theorem ppmGamma_lt_sub_div_four_mul {K : ℕ} (hK : 2 ≤ K) {α β : ℝ} (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β) :
    ppmGamma K α β < (α - β) / (4 * K) := by
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide) hK
  have hK_R : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hβα : β < α := beta_lt_alpha_of_thr hK_pos hβ hthr
  have hα : 0 < α := hβ.trans hβα
  have hsqrtα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsqrtβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hdiff_pos : 0 < Real.sqrt α - Real.sqrt β := by
    have : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_R
    linarith
  have hsum_pos : 0 < Real.sqrt α + Real.sqrt β := add_pos hsqrtα hsqrtβ
  have hfrac_gt : 1 < α / β := (one_lt_div hβ).mpr hβα
  have hx_gt : 1 < Real.sqrt (α / β) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hfrac_gt
  have hlog_ineq : 2 * (Real.sqrt (α / β) - 1) / (Real.sqrt (α / β) + 1) <
      Real.log (Real.sqrt (α / β)) :=
    two_mul_sub_div_add_lt_log hx_gt
  have hlog_eq : Real.log α - Real.log β = 2 * Real.log (Real.sqrt (α / β)) := by
    rw [← Real.log_div hα.ne' hβ.ne', Real.log_sqrt (div_pos hα hβ).le]
    ring
  have hsqrt_div : Real.sqrt (α / β) = Real.sqrt α / Real.sqrt β := Real.sqrt_div hα.le β
  have hlow_eq : 2 * (2 * (Real.sqrt (α / β) - 1) / (Real.sqrt (α / β) + 1)) =
      4 * (Real.sqrt α - Real.sqrt β) / (Real.sqrt α + Real.sqrt β) := by
    rw [hsqrt_div]
    field_simp [hsqrtβ.ne']
    norm_num
  have hlog_gt : 4 * (Real.sqrt α - Real.sqrt β) / (Real.sqrt α + Real.sqrt β) <
      Real.log α - Real.log β := by
    rw [hlog_eq, ← hlow_eq]
    linarith
  have hlow_pos : 0 < 4 * (Real.sqrt α - Real.sqrt β) / (Real.sqrt α + Real.sqrt β) := by
    positivity
  have hc2 := ppmC₂_pos hK_pos hthr
  rw [ppmC₂_def] at hc2
  have hnum_pos : 0 < (Real.sqrt α - Real.sqrt β) ^ 2 / K - 1 := by linarith
  have hnum_lt : (Real.sqrt α - Real.sqrt β) ^ 2 / K - 1 <
      (Real.sqrt α - Real.sqrt β) ^ 2 / K := by linarith
  have h1 : ppmGamma K α β < ((Real.sqrt α - Real.sqrt β) ^ 2 / K) /
      (Real.log α - Real.log β) := by
    rw [ppmGamma_def]
    exact div_lt_div_of_pos_right hnum_lt (hlow_pos.trans hlog_gt)
  have h2 : ((Real.sqrt α - Real.sqrt β) ^ 2 / K) / (Real.log α - Real.log β) <
      ((Real.sqrt α - Real.sqrt β) ^ 2 / K) /
        (4 * (Real.sqrt α - Real.sqrt β) / (Real.sqrt α + Real.sqrt β)) := by
    exact div_lt_div_of_pos_left (by positivity) hlow_pos hlog_gt
  have h3 : ((Real.sqrt α - Real.sqrt β) ^ 2 / K) /
      (4 * (Real.sqrt α - Real.sqrt β) / (Real.sqrt α + Real.sqrt β)) =
      (α - β) / (4 * K) := by
    have hid : (Real.sqrt α - Real.sqrt β) * (Real.sqrt α + Real.sqrt β) = α - β := by
      calc
        (Real.sqrt α - Real.sqrt β) * (Real.sqrt α + Real.sqrt β)
            = Real.sqrt α ^ 2 - Real.sqrt β ^ 2 := by ring
        _ = α - β := by rw [Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le]
    rw [← hid]
    field_simp [hdiff_pos.ne', hsum_pos.ne', hK_R.ne']
  exact (h1.trans h2).trans_eq h3

/-- Auxiliary consequence of `ppmGamma_lt_sub_div_four_mul`:
`ppmGamma K α β * Real.sqrt K / (16 * (α - β)) < 1 / Real.sqrt K`. -/
theorem ppmGamma_mul_sqrt_div_lt {K : ℕ} (hK : 2 ≤ K) {α β : ℝ} (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β) :
    ppmGamma K α β * Real.sqrt K / (16 * (α - β)) < 1 / Real.sqrt K := by
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide) hK
  have hK_R : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hβα : β < α := beta_lt_alpha_of_thr hK_pos hβ hthr
  have hsub : 0 < α - β := sub_pos.mpr hβα
  have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_R
  have hgam := ppmGamma_lt_sub_div_four_mul hK hβ hthr
  have hdiv_sq : Real.sqrt K / (64 * K) = (1 / 64 : ℝ) * (1 / Real.sqrt K) := by
    have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK_R.le
    field_simp [hK_R.ne', hsqrtK.ne']
    linarith
  calc
    ppmGamma K α β * Real.sqrt K / (16 * (α - β))
        < ((α - β) / (4 * K)) * Real.sqrt K / (16 * (α - β)) := by
      gcongr
    _ = Real.sqrt K / (64 * K) := by
      field_simp [hsub.ne', hK_R.ne']
      ring
    _ = (1 / 64 : ℝ) * (1 / Real.sqrt K) := hdiv_sq
    _ < 1 / Real.sqrt K := by
      have hpos : 0 < 1 / Real.sqrt K := one_div_pos.mpr hsqrtK
      linarith

/-- Specialization of `ppmTheta` above the threshold: the second branch attains the minimum. -/
theorem ppmTheta_ppmGamma_eq {K : ℕ} (hK : 2 ≤ K) {α β : ℝ} (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β) :
    ppmTheta K α β (ppmGamma K α β) =
      (1 / 4 : ℝ) * (ppmGamma K α β * Real.sqrt K / (16 * (α - β))) := by
  rw [ppmTheta_def, min_eq_right (ppmGamma_mul_sqrt_div_lt hK hβ hthr).le]

/-- Deterministic local contraction (`prop:contra-PGM`) under `ppmGoodEvent`. -/
theorem ppmProjection_contraction_of_goodEvent {n K : ℕ} {p q α β ε : ℝ}
    {Hstar H V : Matrix (Fin n) (Fin K) ℝ} {Q : Matrix (Fin K) (Fin K) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hgood : ppmGoodEvent p q α β Hstar A)
    (hK : 2 ≤ K) (hβ : 0 < β) (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n)
    (hHstar : Hstar ∈ balancedClusteringMatrices n K)
    (hn_exp : Real.exp (16 * ppmC₁ α ^ 2 / ppmGamma K α β ^ 2) < n)
    (hH : H ∈ discreteFeasibleSet n K)
    (hε0 : 0 < ε)
    (hε1 : ε < min (1 / Real.sqrt K) (ppmGamma K α β * Real.sqrt K / (16 * (α - β))))
    (hQ : Q.IsPermutationMatrix)
    (hdist : ‖H - Hstar * Q‖ ≤ ε * Real.sqrt n)
    (hV : V ∈ ppmProjection (A * H)) :
    ‖V - Hstar * Q‖ ≤ ppmKappa K n α β (ppmGamma K α β) (ppmC₁ α) ε * ‖H - Hstar * Q‖ ∧
      0 < ppmKappa K n α β (ppmGamma K α β) (ppmC₁ α) ε ∧
      ppmKappa K n α β (ppmGamma K α β) (ppmC₁ α) ε < 1 := by
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide) hK
  have hβα : β < α := beta_lt_alpha_of_thr hK_pos hβ hthr
  have hα : 0 < α := hβ.trans hβα
  have hγ : 0 < ppmGamma K α β := ppmGamma_pos hK_pos hβ hthr
  have hc₁ : 0 < ppmC₁ α := ppmC₁_pos hα
  have hε_left : ε < 1 / Real.sqrt K := lt_of_lt_of_le hε1 (min_le_left _ _)
  have hε_right : ε < ppmGamma K α β * Real.sqrt K / (16 * (α - β)) :=
    lt_of_lt_of_le hε1 (min_le_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos _) hn_exp
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by
    have h1 : 1 ≤ Real.exp (16 * ppmC₁ α ^ 2 / ppmGamma K α β ^ 2) :=
      Real.one_le_exp (by positivity)
    exact lt_of_le_of_lt h1 hn_exp
  have hlog_pos : 0 < Real.log n := Real.log_pos hn_gt_one
  have hδ : 0 < ppmGamma K α β * Real.log n := mul_pos hγ hlog_pos
  obtain ⟨_, _, hspec, hgap⟩ := ppmGoodEvent_iff.mp hgood
  have hHstar_proj : Hstar ∈ ppmProjection (A * Hstar) := by
    have hsing := ppmProjection_eq_singleton_of_clusterPartition_gap hδ hHstar hgap
    rw [hsing, Set.mem_singleton_iff]
  have hQQ : Qᵀ * Q = 1 := permMatrix_transpose_mul hQ
  have hV_proj : V * Qᵀ ∈ ppmProjection (A * H * Qᵀ) := by
    refine (mem_ppmProjection_mul_perm_iff hQ).mp ?_
    rw [Matrix.mul_assoc V Qᵀ Q, Matrix.mul_assoc (A * H) Qᵀ Q, hQQ, Matrix.mul_one,
      Matrix.mul_one]
    exact hV
  have hlip := ppmProjection_lipschitz_of_clusterPartition_gap hδ hHstar hgap hHstar_proj hV_proj
  have hnorm_lhs : ‖V - Hstar * Q‖ = ‖Hstar - V * Qᵀ‖ := by
    rw [norm_sub_rev Hstar (V * Qᵀ), ← frobenius_norm_mul_perm (V * Qᵀ - Hstar) hQ,
      Matrix.sub_mul, Matrix.mul_assoc, hQQ, Matrix.mul_one]
  have hnorm_rhs : ‖A * Hstar - A * H * Qᵀ‖ = ‖A * (H - Hstar * Q)‖ := by
    rw [← frobenius_norm_mul_perm (A * Hstar - A * H * Qᵀ) hQ, Matrix.sub_mul,
      Matrix.mul_assoc (A * H) Qᵀ Q, hQQ, Matrix.mul_one, norm_sub_rev,
      Matrix.mul_assoc A Hstar Q, ← Matrix.mul_sub]
  rw [← hnorm_lhs, hnorm_rhs] at hlip
  have hpq : q ≤ p := by
    rw [hp_eq, hq_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβα.le hlog_pos.le)
      hn_pos.le
  have hcontra :=
    frobenius_norm_mul_sub_le_of_isBalanced (A := A) hHstar hH hQ hpq hε0 hε_left hdist
  have hnorm_step : ‖V - Hstar * Q‖ ≤
      2 * (4 * ε * n / Real.sqrt K * (p - q) +
        Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar)) /
          (ppmGamma K α β * Real.log n) * ‖H - Hstar * Q‖ := by
    refine hlip.trans ?_
    calc
      2 * ‖A * (H - Hstar * Q)‖ / (ppmGamma K α β * Real.log n)
          ≤ 2 * ((4 * ε * n / Real.sqrt K * (p - q) +
              Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar)) * ‖H - Hstar * Q‖) /
              (ppmGamma K α β * Real.log n) := by gcongr
      _ = 2 * (4 * ε * n / Real.sqrt K * (p - q) +
            Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar)) /
            (ppmGamma K α β * Real.log n) * ‖H - Hstar * Q‖ := by ring
  have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos)
  have hsqrt_log : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog_pos
  have hrate_bound : 2 * (4 * ε * n / Real.sqrt K * (p - q) +
      Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar)) /
        (ppmGamma K α β * Real.log n) ≤
      ppmKappa K n α β (ppmGamma K α β) (ppmC₁ α) ε := by
    have hcoeff1 : 2 * (4 * ε * n / Real.sqrt K * (p - q)) / (ppmGamma K α β * Real.log n) =
        2 * (4 * ε * (α - β) / (ppmGamma K α β * Real.sqrt K)) := by
      rw [hp_eq, hq_eq]
      field_simp [hn_pos.ne', hsqrtK.ne', hγ.ne', hlog_pos.ne']
    have hcoeff2 : 2 * (ppmC₁ α * Real.sqrt (Real.log n)) / (ppmGamma K α β * Real.log n) =
        2 * (ppmC₁ α / (ppmGamma K α β * Real.sqrt (Real.log n))) := by
      have hsq : Real.sqrt (Real.log n) * Real.sqrt (Real.log n) = Real.log n :=
        Real.mul_self_sqrt hlog_pos.le
      field_simp [hγ.ne', hlog_pos.ne', hsqrt_log.ne']
      linarith
    have hnum_le : 2 * (4 * ε * n / Real.sqrt K * (p - q) +
        Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar)) /
          (ppmGamma K α β * Real.log n) ≤
        2 * (4 * ε * (α - β) / (ppmGamma K α β * Real.sqrt K)) +
          2 * (ppmC₁ α / (ppmGamma K α β * Real.sqrt (Real.log n))) := by
      calc
        2 * (4 * ε * n / Real.sqrt K * (p - q) +
            Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar)) /
              (ppmGamma K α β * Real.log n)
            ≤ 2 * (4 * ε * n / Real.sqrt K * (p - q) +
                ppmC₁ α * Real.sqrt (Real.log n)) / (ppmGamma K α β * Real.log n) := by gcongr
        _ = 2 * (4 * ε * n / Real.sqrt K * (p - q)) / (ppmGamma K α β * Real.log n) +
              2 * (ppmC₁ α * Real.sqrt (Real.log n)) / (ppmGamma K α β * Real.log n) := by ring
        _ = 2 * (4 * ε * (α - β) / (ppmGamma K α β * Real.sqrt K)) +
              2 * (ppmC₁ α / (ppmGamma K α β * Real.sqrt (Real.log n))) := by
          rw [hcoeff1, hcoeff2]
    refine hnum_le.trans ?_
    rw [ppmKappa_def]
    have ha := le_max_left (4 * ε * (α - β) / (ppmGamma K α β * Real.sqrt K))
      (ppmC₁ α / (ppmGamma K α β * Real.sqrt (Real.log n)))
    have hb := le_max_right (4 * ε * (α - β) / (ppmGamma K α β * Real.sqrt K))
      (ppmC₁ α / (ppmGamma K α β * Real.sqrt (Real.log n)))
    linarith
  refine ⟨hnorm_step.trans (mul_le_mul_of_nonneg_right hrate_bound (norm_nonneg _)),
    ppmKappa_pos hK_pos hβα hγ hε0,
    ppmKappa_lt_one hK_pos hβα hγ hc₁.le hε_right hn_exp⟩

/-- **Proposition 3**: under `IsSymmetricSBM`, local contraction of
projected power iterates holds simultaneously for all `H ∈ discreteFeasibleSet n K`, `ε`, and `Q`
with probability at least `1 - n^{-3} - K n^{-c_2}`. -/
theorem prop_contra_PGM {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n)
    (hn_exp : Real.exp (16 * ppmC₁ α ^ 2 / ppmGamma K α β ^ 2) < n) :
    1 - (n : ℝ) ^ (-(3 : ℝ)) - (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) ≤
      P.real {ω | ∀ H ∈ discreteFeasibleSet n K, ∀ ε : ℝ, 0 < ε →
        ε < min (1 / Real.sqrt K) (ppmGamma K α β * Real.sqrt K / (16 * (α - β))) →
        ∀ Q : Matrix (Fin K) (Fin K) ℝ, Q.IsPermutationMatrix →
        ‖H - Hstar * Q‖ ≤ ε * Real.sqrt n →
        ∀ V ∈ ppmProjection (A ω * H),
          ‖V - Hstar * Q‖ ≤
            ppmKappa K n α β (ppmGamma K α β) (ppmC₁ α) ε * ‖H - Hstar * Q‖ ∧
            0 < ppmKappa K n α β (ppmGamma K α β) (ppmC₁ α) ε ∧
            ppmKappa K n α β (ppmGamma K α β) (ppmC₁ α) ε < 1} := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hprob := ppmGoodEvent_prob_ge h hβ hthr hp_eq hq_eq
  have hsub : {ω | ppmGoodEvent p q α β Hstar (A ω)} ⊆
      {ω | ∀ H ∈ discreteFeasibleSet n K, ∀ ε : ℝ, 0 < ε →
        ε < min (1 / Real.sqrt K) (ppmGamma K α β * Real.sqrt K / (16 * (α - β))) →
        ∀ Q : Matrix (Fin K) (Fin K) ℝ, Q.IsPermutationMatrix →
        ‖H - Hstar * Q‖ ≤ ε * Real.sqrt n →
        ∀ V ∈ ppmProjection (A ω * H),
          ‖V - Hstar * Q‖ ≤
            ppmKappa K n α β (ppmGamma K α β) (ppmC₁ α) ε * ‖H - Hstar * Q‖ ∧
            0 < ppmKappa K n α β (ppmGamma K α β) (ppmC₁ α) ε ∧
            ppmKappa K n α β (ppmGamma K α β) (ppmC₁ α) ε < 1} :=
    fun _ hω _ hH _ hε0 hε1 _ hQ hdist _ hV ↦
      ppmProjection_contraction_of_goodEvent hω h.two_le_K hβ hthr hp_eq hq_eq h.Hstar_mem
        hn_exp hH hε0 hε1 hQ hdist hV
  exact hprob.trans (measureReal_mono hsub (measure_ne_top P _))

end PropositionContra

/-! ### Lemma 9 -/

section OneStepConvergence

/-- Deterministic one-step exact recovery (`lem:one-step-conv`): if `A` has `{0, 1}` entries
and `H*` satisfies the block-gap condition with margin `γ log n`, then every `H ∈ ℋ` with
`‖H - H* Q‖_F < √(γ log n)` satisfies `ppmProjection (A H) = {H* Q}`. -/
theorem ppmProjection_eq_singleton_of_lt_sqrt_gamma_log {n K : ℕ} {γ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {Hstar H : Matrix (Fin n) (Fin K) ℝ}
    {Q : Matrix (Fin K) (Fin K) ℝ}
    (hA01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hHstar : Hstar ∈ balancedClusteringMatrices n K)
    (hgap : ∀ k l : Fin K, k ≠ l → ∀ i ∈ clusterPartition Hstar k,
      γ * Real.log n ≤ (A * Hstar) i k - (A * Hstar) i l)
    (hH : H ∈ discreteFeasibleSet n K)
    (hQ : Q.IsPermutationMatrix)
    (hdist : ‖H - Hstar * Q‖ < Real.sqrt (γ * Real.log n)) :
    ppmProjection (A * H) = {Hstar * Q} := by
  have hsqrt_pos : 0 < Real.sqrt (γ * Real.log n) := (norm_nonneg _).trans_lt hdist
  have hγlog_pos : 0 < γ * Real.log n := Real.sqrt_pos.mp hsqrt_pos
  have hQQ : Qᵀ * Q = 1 := permMatrix_transpose_mul hQ
  have hQ_tr : Qᵀ.IsPermutationMatrix := isPermutationMatrix_transpose hQ
  set H' : Matrix (Fin n) (Fin K) ℝ := H * Qᵀ
  have hH'_disc : H' ∈ discreteFeasibleSet n K := mul_perm_mem_discreteFeasibleSet hH hQ_tr
  have hH'_bal : H' ∈ balancedClusteringMatrices n K :=
    (discreteFeasibleSet_eq_balancedClusteringMatrices n K) ▸ hH'_disc
  obtain ⟨I₀, hIdisj₀, hIunion₀, hIcard₀, hHI₀⟩ := mem_balancedClusteringMatrices_iff.mp hHstar
  obtain ⟨J₀, hJdisj₀, hJunion₀, hJcard₀, hHJ₀⟩ := mem_balancedClusteringMatrices_iff.mp hH'_bal
  let I : Fin K → Finset (Fin n) := clusterPartition Hstar
  let J : Fin K → Finset (Fin n) := clusterPartition H'
  have hI_eq : ∀ k, I k = I₀ k := fun k ↦ clusterPartition_eq_of_spec hHI₀ k
  have hJ_eq : ∀ k, J k = J₀ k := fun k ↦ clusterPartition_eq_of_spec hHJ₀ k
  let S : Fin K → Finset (Fin n) := fun k ↦ I k \ J k
  let S' : Fin K → Finset (Fin n) := fun k ↦ J k \ I k
  have hS_card : ∀ k, (S k).card = (S' k).card := fun k ↦ by
    have h1 : (I k \ J k).card + (I k ∩ J k).card = (I k).card :=
      Finset.card_sdiff_add_card_inter (I k) (J k)
    have h2 : (J k \ I k).card + (J k ∩ I k).card = (J k).card :=
      Finset.card_sdiff_add_card_inter (J k) (I k)
    have hcard_eq : (I k).card = (J k).card := by
      rw [hI_eq k, hJ_eq k, hIcard₀ k, hJcard₀ k]
    rw [Finset.inter_comm] at h2
    dsimp [S, S']
    omega
  have hdiff_entry : ∀ i k, H' i k - Hstar i k =
      (if i ∈ S' k then (1 : ℝ) else 0) - (if i ∈ S k then 1 else 0) := fun i k ↦ by
    rw [hHJ₀ i k, hHI₀ i k, ← hJ_eq k, ← hI_eq k]
    simp only [S, S', Finset.mem_sdiff]
    by_cases hiI : i ∈ I k <;> by_cases hiJ : i ∈ J k <;> simp [hiI, hiJ]
  have hnorm_H'_eq : ‖H' - Hstar‖ = ‖H - Hstar * Q‖ := by
    rw [← frobenius_norm_mul_perm (H' - Hstar) hQ, Matrix.sub_mul]
    simp only [H', Matrix.mul_assoc, hQQ, Matrix.mul_one]
  have hcol_sq : ∀ k, 2 * ((S k).card : ℝ) ≤ ‖H' - Hstar‖ ^ 2 := fun k ↦ by
    have hsum_k : ∑ i : Fin n, (H' i k - Hstar i k) ^ 2 = 2 * ((S k).card : ℝ) := by
      have hterm : ∀ i : Fin n, (H' i k - Hstar i k) ^ 2 =
          (if i ∈ S' k then (1 : ℝ) else 0) + (if i ∈ S k then 1 else 0) := fun i ↦ by
        rw [hdiff_entry i k]
        simp only [S, S', Finset.mem_sdiff]
        by_cases hiI : i ∈ I k <;> by_cases hiJ : i ∈ J k <;> simp [hiI, hiJ]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one, hS_card k]
      ring
    have hnorm_sq : ‖H' - Hstar‖ ^ 2 = ∑ r : Fin K, ∑ i : Fin n, (H' i r - Hstar i r) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.sub_apply, sq]
    rw [← hsum_k, hnorm_sq]
    exact Finset.single_le_sum (f := fun r ↦ ∑ i : Fin n, (H' i r - Hstar i r) ^ 2)
      (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hS_lt : ∀ k : Fin K, 2 * ((S k).card : ℝ) < γ * Real.log n := fun k ↦ by
    have hsq_lt : ‖H - Hstar * Q‖ ^ 2 < γ * Real.log n := by
      have hlt := pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt hγlog_pos.le] at hlt
    exact (hcol_sq k).trans_lt (hnorm_H'_eq ▸ hsq_lt)
  let M : ℕ := Finset.univ.sup fun k : Fin K ↦ (S k).card
  have hM_le : ∀ k : Fin K, (S k).card ≤ M := fun k ↦
    Finset.le_sup (f := fun k : Fin K ↦ (S k).card) (Finset.mem_univ k)
  have hM_lt : 2 * (M : ℝ) < γ * Real.log n := by
    rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · have hM0 : M = 0 := by
        simp [M]
      rw [hM0]
      simpa using hγlog_pos
    · have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin K))
        hne (fun k : Fin K ↦ (S k).card)
      change M = (S k₀).card at hk₀
      rw [hk₀]
      exact hS_lt k₀
  let δ : ℝ := γ * Real.log n - 2 * (M : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hM_lt
  have hA_bounds : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1 := fun i j ↦ by
    rcases hA01 i j with h0 | h1
    · simp [h0]
    · simp [h1]
  have hgap' : ∀ k l : Fin K, k ≠ l → ∀ i ∈ clusterPartition Hstar k,
      δ ≤ (A * H') i k - (A * H') i l := by
    intro k l hkl i hi
    have hbase := hgap k l hkl i hi
    have hcol_diff : ∀ r : Fin K, (A * H') i r - (A * Hstar) i r =
        ∑ j ∈ S' r, A i j - ∑ j ∈ S r, A i j := fun r ↦ by
      calc
        (A * H') i r - (A * Hstar) i r
            = ∑ j : Fin n, A i j * (H' j r - Hstar j r) := by
          simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, mul_sub]
        _ = ∑ j : Fin n, (A i j * (if j ∈ S' r then (1 : ℝ) else 0) -
              A i j * (if j ∈ S r then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hdiff_entry j r]
          ring
        _ = ∑ j ∈ S' r, A i j - ∑ j ∈ S r, A i j := by
          simp [Finset.sum_sub_distrib, mul_ite, Finset.sum_ite_mem]
    have hS_upper : ∀ r : Fin K, ∑ j ∈ S r, A i j ≤ (M : ℝ) := fun r ↦ by
      calc
        ∑ j ∈ S r, A i j ≤ ∑ _j ∈ S r, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ (hA_bounds i j).2
        _ = ((S r).card : ℝ) := by simp
        _ ≤ (M : ℝ) := by exact_mod_cast hM_le r
    have hS'_upper : ∀ r : Fin K, ∑ j ∈ S' r, A i j ≤ (M : ℝ) := fun r ↦ by
      calc
        ∑ j ∈ S' r, A i j ≤ ∑ _j ∈ S' r, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ (hA_bounds i j).2
        _ = ((S' r).card : ℝ) := by simp
        _ = ((S r).card : ℝ) := by rw [hS_card r]
        _ ≤ (M : ℝ) := by exact_mod_cast hM_le r
    have hS'_nn : ∀ r : Fin K, 0 ≤ ∑ j ∈ S' r, A i j := fun r ↦
      Finset.sum_nonneg fun j _ ↦ (hA_bounds i j).1
    have hS_nn : ∀ r : Fin K, 0 ≤ ∑ j ∈ S r, A i j := fun r ↦
      Finset.sum_nonneg fun j _ ↦ (hA_bounds i j).1
    have hk_eq := hcol_diff k
    have hl_eq := hcol_diff l
    linarith [hS_upper k, hS'_upper l, hS'_nn k, hS_nn l]
  have hsing : ppmProjection (A * H') = {Hstar} :=
    ppmProjection_eq_singleton_of_clusterPartition_gap hδ hHstar hgap'
  ext V
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hV
    have hVQ : (V * Qᵀ) * Q ∈ ppmProjection ((A * H') * Q) := by
      simpa [H', Matrix.mul_assoc, hQQ, Matrix.mul_one] using hV
    have hmem : V * Qᵀ ∈ ppmProjection (A * H') := (mem_ppmProjection_mul_perm_iff hQ).mp hVQ
    rw [hsing, Set.mem_singleton_iff] at hmem
    calc
      V = (V * Qᵀ) * Q := by rw [Matrix.mul_assoc, hQQ, Matrix.mul_one]
      _ = Hstar * Q := by rw [hmem]
  · rintro rfl
    have hmem : Hstar ∈ ppmProjection (A * H') := by rw [hsing, Set.mem_singleton_iff]
    have hmemQ : Hstar * Q ∈ ppmProjection ((A * H') * Q) :=
      (mem_ppmProjection_mul_perm_iff hQ).mpr hmem
    simpa [H', Matrix.mul_assoc, hQQ, Matrix.mul_one] using hmemQ

/-- **Lemma 9**: under `IsSymmetricSBM`, the universal one-step
convergence event holds with probability at least `1 - K n^{-c_2}`. -/
theorem lem_one_step_conv {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n) :
    1 - (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) ≤
      P.real {ω | ∀ H ∈ discreteFeasibleSet n K,
        ∀ Q : Matrix (Fin K) (Fin K) ℝ, Q.IsPermutationMatrix →
        ‖H - Hstar * Q‖ < Real.sqrt (ppmGamma K α β * Real.log n) →
        ppmProjection (A ω * H) = {Hstar * Q}} := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  let E01 : Set Ω := {ω | ∀ i j : Fin n, A ω i j = 0 ∨ A ω i j = 1}
  let Egap : Set Ω :=
    {ω | ∀ k l : Fin K, k ≠ l → ∀ i ∈ clusterPartition Hstar k,
      ppmGamma K α β * Real.log n ≤ (A ω * Hstar) i k - (A ω * Hstar) i l}
  have hE01_meas : MeasurableSet E01 := by
    have heq : E01 = ⋂ (i : Fin n) (j : Fin n), ({ω | A ω i j = 0} ∪ {ω | A ω i j = 1}) := by
      ext ω; simp [E01]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    exact (measurableSet_eq_fun (h.measurable_entry i j) measurable_const).union
      (measurableSet_eq_fun (h.measurable_entry i j) measurable_const)
  have hmeas_entry : ∀ i k, Measurable fun ω ↦ (A ω * Hstar) i k := fun i k ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ (h.measurable_entry i j).mul measurable_const
  have hEgap_meas : MeasurableSet Egap := by
    have heq : Egap = ⋂ (k : Fin K) (l : {l : Fin K // k ≠ l})
        (i : {i : Fin n // i ∈ clusterPartition Hstar k}),
        {ω | ppmGamma K α β * Real.log n ≤ (A ω * Hstar) i.1 k - (A ω * Hstar) i.1 l.1} := by
      ext ω; simp [Egap]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦
      MeasurableSet.iInter fun i ↦ ?_
    exact measurableSet_le measurable_const ((hmeas_entry i.1 k).sub (hmeas_entry i.1 l.1))
  have hE01_compl : P.real E01ᶜ = 0 := by
    have hae : ∀ᵐ ω ∂P, ∀ i j : Fin n, A ω i j = 0 ∨ A ω i j = 1 := by
      have hae_prod : ∀ u ∈ (Finset.univ : Finset (Fin n × Fin n)),
          ∀ᵐ ω ∂P, A ω u.1 u.2 = 0 ∨ A ω u.1 u.2 = 1 := fun u _ ↦ h.ae_zero_or_one u.1 u.2
      filter_upwards [(Filter.eventually_all_finset _).mpr hae_prod] with ω hω i j
      exact hω (i, j) (Finset.mem_univ _)
    rw [measureReal_eq_zero_iff]
    exact ae_iff.1 hae
  have hEgap_compl_eq : Egapᶜ = {ω | ∃ k l : Fin K, k ≠ l ∧
      ∃ i ∈ clusterPartition Hstar k,
        (A ω * Hstar) i k - (A ω * Hstar) i l < ppmGamma K α β * Real.log n} := by
    ext ω; simp [Egap]
  have hEgap_compl : P.real Egapᶜ ≤ (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) := by
    rw [hEgap_compl_eq]
    exact block_gap_tail_le h hβ hthr hp_eq hq_eq
  have hfail : P.real (E01 ∩ Egap)ᶜ ≤ (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) := by
    rw [Set.compl_inter]
    calc
      P.real (E01ᶜ ∪ Egapᶜ) ≤ P.real E01ᶜ + P.real Egapᶜ := measureReal_union_le _ _
      _ ≤ 0 + (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) := add_le_add hE01_compl.le hEgap_compl
      _ = (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) := zero_add _
  have hgood_prob : 1 - (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) ≤ P.real (E01 ∩ Egap) := by
    rw [measureReal_compl (hE01_meas.inter hEgap_meas), probReal_univ] at hfail
    linarith
  have hsub : E01 ∩ Egap ⊆
      {ω | ∀ H ∈ discreteFeasibleSet n K,
        ∀ Q : Matrix (Fin K) (Fin K) ℝ, Q.IsPermutationMatrix →
        ‖H - Hstar * Q‖ < Real.sqrt (ppmGamma K α β * Real.log n) →
        ppmProjection (A ω * H) = {Hstar * Q}} := by
    rintro ω ⟨h01, hgap⟩ H hH Q hQ hdist
    exact ppmProjection_eq_singleton_of_lt_sqrt_gamma_log h01 h.Hstar_mem hgap hH hQ hdist
  exact hgood_prob.trans (measureReal_mono hsub (measure_ne_top P _))

end OneStepConvergence

/-! ### Theorems 2 and 1 -/

section RecoveryTheorems

private theorem eight_le_max_threshold_terms {x : ℝ} (hx : 0 < x) :
    (8 : ℝ) ≤ max (64 * x) (1 / x) := by
  by_cases h : (8 : ℝ) ≤ 64 * x
  · exact h.trans (le_max_left _ _)
  · push Not at h
    have hlt : 1 / x > 8 := by
      have h1 : x < 1 / 8 := by linarith
      exact (lt_div_iff₀ hx).mpr (by linarith)
    exact hlt.le.trans (le_max_right _ _)

private theorem two_lt_log_of_eight_lt {y : ℝ} (hy : 8 < y) :
    (2 : ℝ) < Real.log y := by
  have h2 : (2 : ℝ) < Real.log 8 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.log_pow]
    have hlog2 := Real.log_two_gt_d9
    norm_num at hlog2 ⊢
    linarith
  exact h2.trans (Real.log_lt_log (by norm_num) hy)

private theorem phase1_rpow_bound {K n : ℕ} (hK : 0 < K) {α β : ℝ} (hβα : β < α)
    (hγ : 0 < ppmGamma K α β) (hc₁ : 0 < ppmC₁ α)
    (hθ : ppmTheta K α β (ppmGamma K α β) =
      (1 / 4 : ℝ) * (ppmGamma K α β * Real.sqrt K / (16 * (α - β))))
    (hlog_2 : (ppmGamma K α β) ^ 2 / (ppmC₁ α) ^ 2 < Real.log n)
    (hlog_8 : 8 < Real.log n) :
    (1 / 2 : ℝ) ^ (ppmN1 n - 1) ≤
      ppmPhi K α β (ppmC₁ α) /
        (ppmTheta K α β (ppmGamma K α β) * Real.sqrt (Real.log n)) := by
  set γ := ppmGamma K α β
  set c₁ := ppmC₁ α
  set θ := ppmTheta K α β γ
  set φ := ppmPhi K α β c₁
  have hsub : 0 < α - β := sub_pos.mpr hβα
  have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  have hφ_pos : 0 < φ := by dsimp [φ]; rw [ppmPhi_def]; positivity
  have hθ_pos : 0 < θ := by
    rw [show θ = (1 / 4 : ℝ) * (γ * Real.sqrt K / (16 * (α - β))) from hθ]
    positivity
  have hlog_pos : 0 < Real.log n := lt_trans (by norm_num) hlog_8
  have hlog2_pos : 0 < Real.log (Real.log n) := by
    have h := two_lt_log_of_eight_lt hlog_8
    linarith
  have hsqrt_log : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog_pos
  have hratio : θ / φ = γ / (4 * c₁) := by
    rw [show θ = (1 / 4 : ℝ) * (γ * Real.sqrt K / (16 * (α - β))) from hθ,
      show φ = ppmPhi K α β c₁ from rfl, ppmPhi_def]
    field_simp [hsub.ne', hc₁.ne', hsqrtK.ne']
  have hA_le : Real.log (Real.log n) + 2 * Real.log (θ / φ) ≤ 2 * Real.log (Real.log n) := by
    have hsq_lt : (θ / φ) ^ 2 < Real.log n := by
      rw [hratio]
      have h1 : (γ / (4 * c₁)) ^ 2 = (1 / 16 : ℝ) * (γ ^ 2 / c₁ ^ 2) := by ring
      have h2 : (1 / 16 : ℝ) * (γ ^ 2 / c₁ ^ 2) < γ ^ 2 / c₁ ^ 2 := by
        have hpos : 0 < γ ^ 2 / c₁ ^ 2 := by positivity
        linarith
      exact (h1 ▸ h2).trans hlog_2
    have hlog_sq : 2 * Real.log (θ / φ) < Real.log (Real.log n) := by
      have hsq_pos : 0 < (θ / φ) ^ 2 := by positivity
      rw [show (2 : ℝ) * Real.log (θ / φ) = Real.log ((θ / φ) ^ 2) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log hsq_pos hsq_lt
    linarith
  set A : ℝ := Real.log (Real.log n) + 2 * Real.log (θ / φ)
  have hexp_eq : Real.exp (-A / 2) = φ / (θ * Real.sqrt (Real.log n)) := by
    have hhalf : -A / 2 = Real.log (Real.log n) * -(1 / 2 : ℝ) - Real.log (θ / φ) := by
      dsimp [A]; ring
    rw [hhalf, Real.exp_sub, Real.exp_mul, Real.exp_log hlog_pos,
      Real.exp_log (div_pos hθ_pos hφ_pos), Real.rpow_neg hlog_pos.le,
      ← Real.sqrt_eq_rpow]
    field_simp [hθ_pos.ne', hφ_pos.ne', hsqrt_log.ne']
  rw [← hexp_eq, ppmN1_def, Nat.add_sub_cancel]
  have hceil_ge : 2 * Real.log (Real.log n) ≤ (Nat.ceil (2 * Real.log (Real.log n)) : ℝ) :=
    Nat.le_ceil _
  have hceil_nn : 0 ≤ (Nat.ceil (2 * Real.log (Real.log n)) : ℝ) := Nat.cast_nonneg _
  rw [← Real.rpow_natCast (1 / 2 : ℝ)]
  by_cases hA_sign : 0 ≤ A
  · have htwo_log2 : 1 ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv_le : A / (2 * Real.log 2) ≤ (Nat.ceil (2 * Real.log (Real.log n)) : ℝ) := by
      have h1 : A / (2 * Real.log 2) ≤ A := div_le_self hA_sign htwo_log2
      exact h1.trans (hA_le.trans hceil_ge)
    have hpow_le : (1 / 2 : ℝ) ^ (Nat.ceil (2 * Real.log (Real.log n)) : ℝ) ≤
        (1 / 2 : ℝ) ^ (A / (2 * Real.log 2)) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hdiv_le
    refine hpow_le.trans_eq ?_
    rw [Real.rpow_def_of_pos (by norm_num), Real.log_div one_ne_zero two_ne_zero, Real.log_one,
      zero_sub]
    congr 1
    have hlog2_ne : Real.log 2 ≠ 0 := by linarith [Real.log_two_gt_d9]
    field_simp [hlog2_ne]
  · push Not at hA_sign
    have hpow_le_one : (1 / 2 : ℝ) ^ (Nat.ceil (2 * Real.log (Real.log n)) : ℝ) ≤ 1 := by
      calc
        (1 / 2 : ℝ) ^ (Nat.ceil (2 * Real.log (Real.log n)) : ℝ)
            ≤ (1 / 2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hceil_nn
        _ = 1 := Real.rpow_zero _
    have hone_le_exp : 1 ≤ Real.exp (-A / 2) := Real.one_le_exp (by linarith)
    exact hpow_le_one.trans hone_le_exp

private theorem phase2_rpow_bound {n : ℕ} {γ c₁ : ℝ} (hγ : 0 < γ) (hc₁ : 0 < c₁)
    (hlog_8 : 8 < Real.log n)
    (hlog_256 : 256 * c₁ ^ 4 / γ ^ 4 < Real.log n)
    (hρ_pos : 0 < 4 * c₁ / (γ * Real.sqrt (Real.log n)))
    (hρ_lt_one : 4 * c₁ / (γ * Real.sqrt (Real.log n)) < 1) :
    (4 * c₁ / (γ * Real.sqrt (Real.log n))) ^ (ppmN2 n) ≤ 1 / Real.sqrt n := by
  set ρ : ℝ := 4 * c₁ / (γ * Real.sqrt (Real.log n))
  have hlog_pos : 0 < Real.log n := lt_trans (by norm_num) hlog_8
  have hlog2_pos : 0 < Real.log (Real.log n) := by
    have h := two_lt_log_of_eight_lt hlog_8
    linarith
  have hsqrt_log : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := by
      have : (n : ℝ) ≤ 0 := hle
      exact_mod_cast le_antisymm this (Nat.cast_nonneg n)
    rw [hn0, Nat.cast_zero, Real.log_zero] at hlog_pos
    exact lt_irrefl 0 hlog_pos
  have hfour_c_pos : 0 < 4 * c₁ / γ := by positivity
  have hpow4 : (4 * c₁ / γ) ^ 4 < Real.log n := by
    rw [show (4 * c₁ / γ) ^ 4 = 256 * c₁ ^ 4 / γ ^ 4 by ring]
    exact hlog_256
  have h4log : 4 * Real.log (4 * c₁ / γ) < Real.log (Real.log n) := by
    rw [show (4 : ℝ) * Real.log (4 * c₁ / γ) = Real.log ((4 * c₁ / γ) ^ 4) by
      rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by positivity) hpow4
  set B : ℝ := Real.log (Real.log n) - 2 * Real.log (4 * c₁ / γ)
  have hB_gt : (1 / 2 : ℝ) * Real.log (Real.log n) < B := by
    dsimp [B]
    linarith
  have hB_pos : 0 < B := lt_trans (mul_pos (by norm_num) hlog2_pos) hB_gt
  have hexp_le : Real.log n / B ≤ (ppmN2 n : ℝ) := by
    have h1 : Real.log n / B < Real.log n / ((1 / 2 : ℝ) * Real.log (Real.log n)) :=
      div_lt_div_of_pos_left hlog_pos (mul_pos (by norm_num) hlog2_pos) hB_gt
    have h2 : Real.log n / ((1 / 2 : ℝ) * Real.log (Real.log n)) =
        2 * Real.log n / Real.log (Real.log n) := by ring
    rw [h2] at h1
    rw [ppmN2_def]
    exact h1.le.trans (Nat.le_ceil _)
  have hpow_le : ρ ^ (ppmN2 n : ℝ) ≤ ρ ^ (Real.log n / B) :=
    Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt_one.le hexp_le
  have hlog_ρ : Real.log ρ = -(1 / 2 : ℝ) * B := by
    dsimp [ρ, B]
    rw [show 4 * c₁ / (γ * Real.sqrt (Real.log n)) =
        (4 * c₁ / γ) / Real.sqrt (Real.log n) by ring,
      Real.log_div hfour_c_pos.ne' hsqrt_log.ne', Real.log_sqrt hlog_pos.le]
    ring
  have hexp_eval : ρ ^ (Real.log n / B) = 1 / Real.sqrt n := by
    rw [Real.rpow_def_of_pos hρ_pos, hlog_ρ,
      show -(1 / 2 : ℝ) * B * (Real.log n / B) = Real.log n * -(1 / 2 : ℝ) by
        field_simp [hB_pos.ne'],
      Real.exp_mul, Real.exp_log hn_pos, Real.rpow_neg hn_pos.le,
      ← Real.sqrt_eq_rpow, one_div]
  rw [← Real.rpow_natCast ρ]
  exact hpow_le.trans_eq hexp_eval

/-- Deterministic two-phase exact recovery under `ppmGoodEvent` above `ppmThresholdN`. -/
theorem ppmTrajectory_recovery_of_goodEvent {n K : ℕ} {p q α β : ℝ}
    {Hstar H₀ : Matrix (Fin n) (Fin K) ℝ} {Q : Matrix (Fin K) (Fin K) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {H : ℕ → Matrix (Fin n) (Fin K) ℝ}
    (hgood : ppmGoodEvent p q α β Hstar A)
    (hK : 2 ≤ K) (hβ : 0 < β) (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n)
    (hHstar : Hstar ∈ balancedClusteringMatrices n K)
    (hn_thr : ppmThresholdN K α β (ppmGamma K α β) (ppmC₁ α) < n)
    (hQ : Q.IsPermutationMatrix)
    (hdist : ‖H₀ - Hstar * Q‖ ≤ ppmTheta K α β (ppmGamma K α β) * Real.sqrt n)
    (htraj : IsPpmTrajectory A H₀ H) :
    H (ppmTotalIters n) = Hstar * Q ∧ ∀ k ≥ ppmTotalIters n, H k = Hstar * Q := by
  set γ := ppmGamma K α β
  set c₁ := ppmC₁ α
  set θ := ppmTheta K α β γ
  set φ := ppmPhi K α β c₁
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide) hK
  have hβα : β < α := beta_lt_alpha_of_thr hK_pos hβ hthr
  have hα : 0 < α := hβ.trans hβα
  have hsub : 0 < α - β := sub_pos.mpr hβα
  have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos)
  have hγ_pos : 0 < γ := ppmGamma_pos hK_pos hβ hthr
  have hc₁_pos : 0 < c₁ := ppmC₁_pos hα
  have hθ_eq : θ = (1 / 4 : ℝ) * (γ * Real.sqrt K / (16 * (α - β))) :=
    ppmTheta_ppmGamma_eq hK hβ hthr
  have hθ_pos : 0 < θ := by
    rw [hθ_eq]
    positivity
  have hφ_pos : 0 < φ := by dsimp [φ]; rw [ppmPhi_def]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos _) hn_thr
  have hlog_thr : max (max (64 * c₁ ^ 2 / γ ^ 2) (γ ^ 2 / c₁ ^ 2))
      (max (4 * Real.sqrt 2 * φ / Real.sqrt γ) (256 * c₁ ^ 4 / γ ^ 4)) < Real.log n := by
    rw [ppmThresholdN_def] at hn_thr
    exact (Real.lt_log_iff_exp_lt hn_pos).mpr hn_thr
  have hlog_64 : 64 * c₁ ^ 2 / γ ^ 2 < Real.log n :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hlog_thr
  have hlog_2 : γ ^ 2 / c₁ ^ 2 < Real.log n :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hlog_thr
  have hlog_phi : 4 * Real.sqrt 2 * φ / Real.sqrt γ < Real.log n :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlog_thr
  have hlog_256 : 256 * c₁ ^ 4 / γ ^ 4 < Real.log n :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlog_thr
  have hlog_8 : 8 < Real.log n := by
    have h8 : (8 : ℝ) ≤ max (64 * (c₁ ^ 2 / γ ^ 2)) (1 / (c₁ ^ 2 / γ ^ 2)) :=
      eight_le_max_threshold_terms (by positivity)
    rw [show 64 * (c₁ ^ 2 / γ ^ 2) = 64 * c₁ ^ 2 / γ ^ 2 by ring,
      show 1 / (c₁ ^ 2 / γ ^ 2) = γ ^ 2 / c₁ ^ 2 by field_simp [hc₁_pos.ne', hγ_pos.ne']] at h8
    exact lt_of_le_of_lt (h8.trans (le_max_left _ _)) hlog_thr
  have hlog_pos : 0 < Real.log n := lt_trans (by norm_num) hlog_8
  have hsqrt_log : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog_pos
  have hn_exp16 : Real.exp (16 * c₁ ^ 2 / γ ^ 2) < n := by
    have h16 : 16 * c₁ ^ 2 / γ ^ 2 < Real.log n := by
      have hpos : 0 < 64 * c₁ ^ 2 / γ ^ 2 := by positivity
      have heq16 : 16 * c₁ ^ 2 / γ ^ 2 = (1 / 4 : ℝ) * (64 * c₁ ^ 2 / γ ^ 2) := by ring
      linarith
    exact (Real.lt_log_iff_exp_lt hn_pos).mp h16
  obtain ⟨hH0_eq, hH1_proj, hH_step⟩ := isPpmTrajectory_iff.mp htraj
  have hQQ : Qᵀ * Q = 1 := permMatrix_transpose_mul hQ
  have hH1_disc : H 1 ∈ discreteFeasibleSet n K := (mem_ppmProjection_iff.mp hH1_proj).1
  have hH1_dist : ‖H 1 - Hstar * Q‖ ≤ 2 * θ * Real.sqrt n := by
    have hHstar_proj : Hstar ∈ ppmProjection Hstar := by
      rw [ppmProjection_eq_singleton_of_clusterPartition_gap one_pos hHstar
        (balanced_gap_self hHstar), Set.mem_singleton_iff]
    have hH1_Q_proj : H 1 * Qᵀ ∈ ppmProjection (H 0 * Qᵀ) := by
      refine (mem_ppmProjection_mul_perm_iff hQ).mp ?_
      rw [Matrix.mul_assoc (H 1) Qᵀ Q, Matrix.mul_assoc (H 0) Qᵀ Q, hQQ, Matrix.mul_one,
        Matrix.mul_one]
      exact hH1_proj
    have hlip := ppmProjection_lipschitz_of_clusterPartition_gap one_pos hHstar
      (balanced_gap_self hHstar) hHstar_proj hH1_Q_proj
    have hnorm1 : ‖H 1 - Hstar * Q‖ = ‖Hstar - H 1 * Qᵀ‖ := by
      rw [norm_sub_rev Hstar (H 1 * Qᵀ), ← frobenius_norm_mul_perm (H 1 * Qᵀ - Hstar) hQ,
        Matrix.sub_mul, Matrix.mul_assoc, hQQ, Matrix.mul_one]
    have hnorm0 : ‖Hstar - H 0 * Qᵀ‖ = ‖H₀ - Hstar * Q‖ := by
      rw [← hH0_eq, norm_sub_rev Hstar (H 0 * Qᵀ),
        ← frobenius_norm_mul_perm (H 0 * Qᵀ - Hstar) hQ, Matrix.sub_mul, Matrix.mul_assoc,
        hQQ, Matrix.mul_one]
    rw [← hnorm1, hnorm0, div_one] at hlip
    linarith
  have hc_lt_half : 4 * c₁ / (γ * Real.sqrt (Real.log n)) < 1 / 2 := by
    have hsq : (8 * c₁ / γ) ^ 2 < Real.log n := by
      rw [show (8 * c₁ / γ) ^ 2 = 64 * c₁ ^ 2 / γ ^ 2 by ring]
      exact hlog_64
    have hlt : 8 * c₁ / γ < Real.sqrt (Real.log n) := by
      calc
        8 * c₁ / γ = Real.sqrt ((8 * c₁ / γ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt (Real.log n) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    have hmul : 8 * c₁ < γ * Real.sqrt (Real.log n) := by
      calc
        8 * c₁ = (8 * c₁ / γ) * γ := by field_simp [hγ_pos.ne']
        _ < Real.sqrt (Real.log n) * γ := mul_lt_mul_of_pos_right hlt hγ_pos
        _ = γ * Real.sqrt (Real.log n) := mul_comm _ _
    have hden : 0 < 2 * (γ * Real.sqrt (Real.log n)) := by positivity
    rw [div_lt_div_iff₀ (mul_pos hγ_pos hsqrt_log) (by norm_num)]
    linarith
  have h2θ_lt : 2 * θ < min (1 / Real.sqrt K) (γ * Real.sqrt K / (16 * (α - β))) := by
    have h_min : min (1 / Real.sqrt K) (γ * Real.sqrt K / (16 * (α - β))) =
        γ * Real.sqrt K / (16 * (α - β)) :=
      min_eq_right (ppmGamma_mul_sqrt_div_lt hK hβ hthr).le
    rw [h_min, hθ_eq]
    have hpos : 0 < γ * Real.sqrt K / (16 * (α - β)) := by positivity
    linarith
  have hκ1 : ppmKappa K n α β γ c₁ (2 * θ) = 1 / 2 := by
    rw [ppmKappa_def]
    have hterm1 : 4 * (2 * θ) * (α - β) / (γ * Real.sqrt K) = 1 / 8 := by
      rw [hθ_eq]
      field_simp [hγ_pos.ne', hsqrtK.ne', hsub.ne']
      ring
    have hterm2 : c₁ / (γ * Real.sqrt (Real.log n)) ≤ 1 / 8 := by
      rw [show c₁ / (γ * Real.sqrt (Real.log n)) =
          (1 / 4 : ℝ) * (4 * c₁ / (γ * Real.sqrt (Real.log n))) by ring]
      linarith
    rw [hterm1, max_eq_left hterm2]
    norm_num
  have hphase1 : ∀ j : ℕ, H (j + 1) ∈ discreteFeasibleSet n K ∧
      ‖H (j + 1) - Hstar * Q‖ ≤ (1 / 2 : ℝ) ^ j * (2 * θ * Real.sqrt n) := by
    intro j
    induction j with
    | zero => exact ⟨hH1_disc, by simpa using hH1_dist⟩
    | succ j ih =>
      rcases ih with ⟨hj_disc, hj_dist⟩
      have hpow_le_one : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hj_ball : ‖H (j + 1) - Hstar * Q‖ ≤ (2 * θ) * Real.sqrt n := by
        refine hj_dist.trans ?_
        have hnonneg : 0 ≤ 2 * θ * Real.sqrt n := by positivity
        calc
          (1 / 2 : ℝ) ^ j * (2 * θ * Real.sqrt n) ≤ 1 * (2 * θ * Real.sqrt n) :=
            mul_le_mul_of_nonneg_right hpow_le_one hnonneg
          _ = (2 * θ) * Real.sqrt n := one_mul _
      have hnext_proj : H (j + 1 + 1) ∈ ppmProjection (A * H (j + 1)) := hH_step (j + 1) (by omega)
      have hnext_disc : H (j + 1 + 1) ∈ discreteFeasibleSet n K :=
        (mem_ppmProjection_iff.mp hnext_proj).1
      obtain ⟨hcontra, _, _⟩ := ppmProjection_contraction_of_goodEvent hgood hK hβ hthr hp_eq
        hq_eq hHstar hn_exp16 hj_disc (by positivity) h2θ_lt hQ hj_ball hnext_proj
      rw [hκ1] at hcontra
      refine ⟨hnext_disc, hcontra.trans ?_⟩
      calc
        (1 / 2 : ℝ) * ‖H (j + 1) - Hstar * Q‖
            ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * (2 * θ * Real.sqrt n)) := by gcongr
        _ = (1 / 2 : ℝ) ^ (j + 1) * (2 * θ * Real.sqrt n) := by rw [pow_succ']; ring
  have hN1_ge : 1 ≤ ppmN1 n := by rw [ppmN1_def]; omega
  obtain ⟨hN1_disc, hN1_pow⟩ := hphase1 (ppmN1 n - 1)
  rw [Nat.sub_add_cancel hN1_ge] at hN1_disc hN1_pow
  have hN1_dist : ‖H (ppmN1 n) - Hstar * Q‖ ≤ 2 * φ * Real.sqrt (n / Real.log n) := by
    refine hN1_pow.trans ?_
    have hrpow := phase1_rpow_bound hK_pos hβα hγ_pos hc₁_pos hθ_eq hlog_2 hlog_8
    calc
      (1 / 2 : ℝ) ^ (ppmN1 n - 1) * (2 * θ * Real.sqrt n)
          ≤ (φ / (θ * Real.sqrt (Real.log n))) * (2 * θ * Real.sqrt n) :=
        mul_le_mul_of_nonneg_right hrpow (by positivity)
      _ = 2 * φ * (Real.sqrt n / Real.sqrt (Real.log n)) := by
        field_simp [hθ_pos.ne', hsqrt_log.ne']
      _ = 2 * φ * Real.sqrt (n / Real.log n) := by rw [Real.sqrt_div (Nat.cast_nonneg n)]
  set ε₂ : ℝ := 2 * φ / Real.sqrt (Real.log n)
  set ρ : ℝ := 4 * c₁ / (γ * Real.sqrt (Real.log n))
  have hε₂_pos : 0 < ε₂ := by positivity
  have hε₂_lt : ε₂ < min (1 / Real.sqrt K) (γ * Real.sqrt K / (16 * (α - β))) := by
    have h_min : min (1 / Real.sqrt K) (γ * Real.sqrt K / (16 * (α - β))) =
        γ * Real.sqrt K / (16 * (α - β)) :=
      min_eq_right (ppmGamma_mul_sqrt_div_lt hK hβ hthr).le
    rw [h_min]
    have h1 : ε₂ = (1 / 2 : ℝ) * (4 * c₁ / (γ * Real.sqrt (Real.log n))) *
        (γ * Real.sqrt K / (16 * (α - β))) := by
      dsimp [ε₂, φ]
      rw [ppmPhi_def]
      field_simp [hγ_pos.ne', hsub.ne', hsqrt_log.ne']
      ring
    rw [h1]
    have hpos : 0 < γ * Real.sqrt K / (16 * (α - β)) := by positivity
    nlinarith
  have hκ2 : ppmKappa K n α β γ c₁ ε₂ = ρ := by
    rw [ppmKappa_def]
    have hterm1 : 4 * ε₂ * (α - β) / (γ * Real.sqrt K) =
        (1 / 2 : ℝ) * (c₁ / (γ * Real.sqrt (Real.log n))) := by
      dsimp [ε₂, φ]
      rw [ppmPhi_def]
      field_simp [hγ_pos.ne', hsqrtK.ne', hsub.ne', hsqrt_log.ne']
      ring
    have hterm2_nn : 0 ≤ c₁ / (γ * Real.sqrt (Real.log n)) := by positivity
    rw [hterm1, max_eq_right (by linarith)]
    dsimp [ρ]
    ring
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_one : ρ < 1 := lt_trans hc_lt_half (by norm_num)
  have hε₂_sqrt_n : ε₂ * Real.sqrt n = 2 * φ * Real.sqrt (n / Real.log n) := by
    dsimp [ε₂]
    rw [Real.sqrt_div (Nat.cast_nonneg n)]
    ring
  have hphase2 : ∀ j : ℕ, H (ppmN1 n + j) ∈ discreteFeasibleSet n K ∧
      ‖H (ppmN1 n + j) - Hstar * Q‖ ≤ ρ ^ j * (2 * φ * Real.sqrt (n / Real.log n)) := by
    intro j
    induction j with
    | zero => exact ⟨hN1_disc, by simpa using hN1_dist⟩
    | succ j ih =>
      rcases ih with ⟨hj_disc, hj_dist⟩
      have hpow_le_one : ρ ^ j ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt_one.le
      have hj_ball : ‖H (ppmN1 n + j) - Hstar * Q‖ ≤ ε₂ * Real.sqrt n := by
        rw [hε₂_sqrt_n]
        calc
          ‖H (ppmN1 n + j) - Hstar * Q‖
              ≤ ρ ^ j * (2 * φ * Real.sqrt (n / Real.log n)) := hj_dist
          _ ≤ 1 * (2 * φ * Real.sqrt (n / Real.log n)) :=
            mul_le_mul_of_nonneg_right hpow_le_one (by positivity)
          _ = 2 * φ * Real.sqrt (n / Real.log n) := one_mul _
      have hnext_proj : H (ppmN1 n + j + 1) ∈ ppmProjection (A * H (ppmN1 n + j)) :=
        hH_step (ppmN1 n + j) (by omega)
      have hnext_disc : H (ppmN1 n + j + 1) ∈ discreteFeasibleSet n K :=
        (mem_ppmProjection_iff.mp hnext_proj).1
      obtain ⟨hcontra, _, _⟩ := ppmProjection_contraction_of_goodEvent hgood hK hβ hthr hp_eq
        hq_eq hHstar hn_exp16 hj_disc hε₂_pos hε₂_lt hQ hj_ball hnext_proj
      rw [hκ2] at hcontra
      refine ⟨hnext_disc, hcontra.trans ?_⟩
      calc
        ρ * ‖H (ppmN1 n + j) - Hstar * Q‖
            ≤ ρ * (ρ ^ j * (2 * φ * Real.sqrt (n / Real.log n))) := by gcongr
        _ = ρ ^ (j + 1) * (2 * φ * Real.sqrt (n / Real.log n)) := by rw [pow_succ']; ring
  obtain ⟨hN12_disc, hN12_pow⟩ := hphase2 (ppmN2 n)
  have hN12_lt : ‖H (ppmN1 n + ppmN2 n) - Hstar * Q‖ < Real.sqrt (γ * Real.log n) := by
    have hle1 : ‖H (ppmN1 n + ppmN2 n) - Hstar * Q‖ ≤ 2 * φ / Real.sqrt (Real.log n) := by
      refine hN12_pow.trans ?_
      have hrpow2 := phase2_rpow_bound hγ_pos hc₁_pos hlog_8 hlog_256 hρ_pos hρ_lt_one
      calc
        ρ ^ ppmN2 n * (2 * φ * Real.sqrt (n / Real.log n))
            ≤ (1 / Real.sqrt n) * (2 * φ * Real.sqrt (n / Real.log n)) :=
          mul_le_mul_of_nonneg_right hrpow2 (by positivity)
        _ = 2 * φ / Real.sqrt (Real.log n) := by
          rw [Real.sqrt_div (Nat.cast_nonneg n)]
          have hsqrtn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
          field_simp [hsqrtn.ne', hsqrt_log.ne']
    have hlt2 : 2 * φ / Real.sqrt (Real.log n) < Real.sqrt (γ * Real.log n) := by
      have hsqrt2 : 1 < Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have h2φ : 2 * φ / Real.sqrt γ < Real.log n := by
        have hlt : 2 * φ / Real.sqrt γ < 4 * Real.sqrt 2 * φ / Real.sqrt γ := by
          have hpos : 0 < φ / Real.sqrt γ := by positivity
          calc
            2 * φ / Real.sqrt γ = 2 * (φ / Real.sqrt γ) := by ring
            _ < 4 * Real.sqrt 2 * (φ / Real.sqrt γ) := by nlinarith
            _ = 4 * Real.sqrt 2 * φ / Real.sqrt γ := by ring
        exact hlt.trans hlog_phi
      have hsqrtγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
      have hmul : 2 * φ < Real.sqrt (γ * Real.log n) * Real.sqrt (Real.log n) := by
        have h1 : 2 * φ < Real.sqrt γ * Real.log n := by
          rw [mul_comm (Real.sqrt γ) (Real.log n)]
          exact (div_lt_iff₀ hsqrtγ).mp h2φ
        have h2 : Real.sqrt γ * Real.log n =
            Real.sqrt (γ * Real.log n) * Real.sqrt (Real.log n) := by
          rw [Real.sqrt_mul hγ_pos.le, mul_assoc, Real.mul_self_sqrt hlog_pos.le]
        exact h2 ▸ h1
      exact (div_lt_iff₀ hsqrt_log).mpr hmul
    exact hle1.trans_lt hlt2
  obtain ⟨_, hA01, _, hgap⟩ := ppmGoodEvent_iff.mp hgood
  have htot_eq : H (ppmTotalIters n) = Hstar * Q := by
    have hstep : H (ppmN1 n + ppmN2 n + 1) ∈ ppmProjection (A * H (ppmN1 n + ppmN2 n)) :=
      hH_step (ppmN1 n + ppmN2 n) (by omega)
    have hsing := ppmProjection_eq_singleton_of_lt_sqrt_gamma_log hA01 hHstar hgap hN12_disc hQ
      hN12_lt
    rw [ppmTotalIters_def]
    rw [hsing, Set.mem_singleton_iff] at hstep
    exact hstep
  refine ⟨htot_eq, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using htot_eq
  | succ d ih =>
    have hstep : H (ppmTotalIters n + d + 1) ∈ ppmProjection (A * H (ppmTotalIters n + d)) :=
      hH_step (ppmTotalIters n + d) (by rw [ppmTotalIters_def]; omega)
    rw [ih (by omega)] at hstep
    have hHQ_disc : Hstar * Q ∈ discreteFeasibleSet n K :=
      mul_perm_mem_discreteFeasibleSet
        ((discreteFeasibleSet_eq_balancedClusteringMatrices n K).symm ▸ hHstar) hQ
    have hdist0 : ‖Hstar * Q - Hstar * Q‖ < Real.sqrt (γ * Real.log n) := by
      rw [sub_self, norm_zero]
      exact Real.sqrt_pos.mpr (mul_pos hγ_pos hlog_pos)
    have hsing := ppmProjection_eq_singleton_of_lt_sqrt_gamma_log hA01 hHstar hgap hHQ_disc hQ
      hdist0
    rw [hsing, Set.mem_singleton_iff] at hstep
    simpa [Nat.add_assoc] using hstep

/-- **Theorem 2**: explicit finite-sample exact recovery guarantee for
Algorithm 1 in the symmetric SBM above the information-theoretic threshold. -/
theorem thm_2 {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n)
    (hn_thr : ppmThresholdN K α β (ppmGamma K α β) (ppmC₁ α) < n) :
    1 - (n : ℝ) ^ (-(3 : ℝ)) - (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) ≤
      P.real {ω | ∀ H₀ : Matrix (Fin n) (Fin K) ℝ, ∀ Q : Matrix (Fin K) (Fin K) ℝ,
        ∀ H : ℕ → Matrix (Fin n) (Fin K) ℝ,
          H₀ ∈ clusteringMatrices n K → Q.IsPermutationMatrix →
          ‖H₀ - Hstar * Q‖ ≤ ppmTheta K α β (ppmGamma K α β) * Real.sqrt n →
          IsPpmTrajectory (A ω) H₀ H →
          H (ppmTotalIters n) = Hstar * Q ∧ ∀ k ≥ ppmTotalIters n, H k = Hstar * Q} := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hprob := ppmGoodEvent_prob_ge h hβ hthr hp_eq hq_eq
  have hsub : {ω | ppmGoodEvent p q α β Hstar (A ω)} ⊆
      {ω | ∀ H₀ : Matrix (Fin n) (Fin K) ℝ, ∀ Q : Matrix (Fin K) (Fin K) ℝ,
        ∀ H : ℕ → Matrix (Fin n) (Fin K) ℝ,
          H₀ ∈ clusteringMatrices n K → Q.IsPermutationMatrix →
          ‖H₀ - Hstar * Q‖ ≤ ppmTheta K α β (ppmGamma K α β) * Real.sqrt n →
          IsPpmTrajectory (A ω) H₀ H →
          H (ppmTotalIters n) = Hstar * Q ∧ ∀ k ≥ ppmTotalIters n, H k = Hstar * Q} :=
    fun _ hω _ _ _ _ hQ hdist htraj ↦
      ppmTrajectory_recovery_of_goodEvent hω h.two_le_K hβ hthr hp_eq hq_eq h.Hstar_mem
        hn_thr hQ hdist htraj
  exact hprob.trans (measureReal_mono hsub (measure_ne_top P _))

/-- **Theorem 1**: asymptotic exact recovery at the information-theoretic
threshold `\sqrt{\alpha} - \sqrt{\beta} > \sqrt{K}` within `ppmTotalIters n` iterations with
probability at least `1 - n^{-c}`. -/
theorem thm_1.{u} (K : ℕ) (hK : 2 ≤ K) {α β : ℝ} (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β) :
    ∃ γ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ N₀ : ℝ,
      ∀ {n : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℝ}
        {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ},
        IsSymmetricSBM P p q Hstar A →
        p = α * Real.log n / n →
        q = β * Real.log n / n →
        N₀ < (n : ℝ) →
        1 - (n : ℝ) ^ (-c) ≤
          P.real {ω | ∀ H₀ : Matrix (Fin n) (Fin K) ℝ, ∀ Q : Matrix (Fin K) (Fin K) ℝ,
            ∀ H : ℕ → Matrix (Fin n) (Fin K) ℝ,
              H₀ ∈ clusteringMatrices n K → Q.IsPermutationMatrix →
              ‖H₀ - Hstar * Q‖ ≤ ppmTheta K α β γ * Real.sqrt n →
              IsPpmTrajectory (A ω) H₀ H →
              H (ppmTotalIters n) = Hstar * Q ∧ ∀ k ≥ ppmTotalIters n, H k = Hstar * Q} := by
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide) hK
  set γ : ℝ := ppmGamma K α β
  set c₂ : ℝ := ppmC₂ K α β
  set c : ℝ := min (3 : ℝ) c₂ / 2
  have hγ_pos : 0 < γ := ppmGamma_pos hK_pos hβ hthr
  have hc₂_pos : 0 < c₂ := ppmC₂_pos hK_pos hthr
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set N₀ : ℝ := max (ppmThresholdN K α β γ (ppmC₁ α)) ((1 + (K : ℝ)) ^ (1 / c))
  refine ⟨γ, hγ_pos, c, hc_pos, N₀, ?_⟩
  intro n Ω _ P p q Hstar A h hp_eq hq_eq hn_gt
  have hn_thr : ppmThresholdN K α β γ (ppmC₁ α) < n :=
    lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hn_pow : (1 + (K : ℝ)) ^ (1 / c) < n :=
    lt_of_le_of_lt (le_max_right _ _) hn_gt
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (1 + (K : ℝ)) ^ (1 / c) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by positivity)
    exact lt_of_le_of_lt h1 hn_pow
  have hn_c : 1 + (K : ℝ) < (n : ℝ) ^ c := by
    have h1 : ((1 + (K : ℝ)) ^ (1 / c)) ^ c = 1 + (K : ℝ) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc_pos.ne', Real.rpow_one]
    rw [← h1]
    exact Real.rpow_lt_rpow (by positivity) hn_pow hc_pos
  have hc_le_3 : 2 * c ≤ 3 := by dsimp [c]; linarith [min_le_left (3 : ℝ) c₂]
  have hc_le_c₂ : 2 * c ≤ c₂ := by dsimp [c]; linarith [min_le_right (3 : ℝ) c₂]
  have h3_le : (n : ℝ) ^ (-(3 : ℝ)) ≤ (n : ℝ) ^ (-(2 * c)) :=
    Real.rpow_le_rpow_of_exponent_le hn_gt_one.le (by linarith)
  have hc₂_le : (n : ℝ) ^ (-c₂) ≤ (n : ℝ) ^ (-(2 * c)) :=
    Real.rpow_le_rpow_of_exponent_le hn_gt_one.le (by linarith)
  have hsplit : (n : ℝ) ^ (-(2 * c)) = (n : ℝ) ^ (-c) * (n : ℝ) ^ (-c) := by
    rw [← Real.rpow_add (lt_trans zero_lt_one hn_gt_one)]
    congr 1
    ring
  have hinv_c : (1 + (K : ℝ)) * (n : ℝ) ^ (-c) ≤ 1 := by
    have hnc_pos : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos (lt_trans zero_lt_one hn_gt_one) c
    rw [Real.rpow_neg (lt_trans zero_lt_one hn_gt_one).le, mul_inv_le_iff₀ hnc_pos, one_mul]
    exact hn_c.le
  have herr_le : (n : ℝ) ^ (-(3 : ℝ)) + (K : ℝ) * (n : ℝ) ^ (-c₂) ≤ (n : ℝ) ^ (-c) := by
    calc
      (n : ℝ) ^ (-(3 : ℝ)) + (K : ℝ) * (n : ℝ) ^ (-c₂)
          ≤ (n : ℝ) ^ (-(2 * c)) + (K : ℝ) * (n : ℝ) ^ (-(2 * c)) := by gcongr
      _ = ((1 + (K : ℝ)) * (n : ℝ) ^ (-c)) * (n : ℝ) ^ (-c) := by rw [hsplit]; ring
      _ ≤ 1 * (n : ℝ) ^ (-c) := mul_le_mul_of_nonneg_right hinv_c (Real.rpow_nonneg
          (lt_trans zero_lt_one hn_gt_one).le _)
      _ = (n : ℝ) ^ (-c) := one_mul _
  have h2 := thm_2 h hβ hthr hp_eq hq_eq hn_thr
  linarith

end RecoveryTheorems

end Papers.arxiv_2106_05644
