module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.FastDecayComparison
public import Papers.arxiv_2108_11872.FastDecayExpSpectrum
public import Papers.arxiv_2108_11872.FastDecayPolyComparison
public import Papers.arxiv_2108_11872.SlowDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Informal Summary Theorem and Precision-Boundary Counterexamples

Formalization of the main summary comparison theorem (`thm:Informal`) comparing fixed-stepsize
gradient descent against uniform-grid ridge regression across slow power-law, fast power-law, and
exponential empirical covariance eigenvalue decays, together with concrete diagonal Gaussian
counterexamples documenting the sharpness of its hypotheses.

## Main declarations

- `Papers.arxiv_2108_11872.exists_uniformGrid_coords_of_not_mem`,
  `Papers.arxiv_2108_11872.exists_gd_frac_of_not_nat`,
  `Papers.arxiv_2108_11872.two_div_k_lt_lamMin`: Section 2 grid coordinate decomposition,
  gradient-descent fractional-part decomposition, and `2 / k < λ_min` sample-size reduction.
- `Papers.arxiv_2108_11872.informal_slow_decay_upper`,
  `Papers.arxiv_2108_11872.informal_slow_decay_lower`,
  `Papers.arxiv_2108_11872.informal_slow_decay`: slow power-law upper, lower, and combined
  rank-threshold relative sub-optimality bounds (`thm:Informal`, Slow Power Law Decay).
- `Papers.arxiv_2108_11872.informal_fast_decay_exp`,
  `Papers.arxiv_2108_11872.informal_fast_decay_poly`: fast exponential and power-law relative
  sub-optimality lower bounds (`thm:Informal`, Fast Power Law or Exponential Decay).

## Source correspondence

- Main summary theorem (`thm:Informal`): Section 2 (`GradientDescentVsRidge.tex`) and
  Appendix B (`Proof_GDvsRR.tex`, Section `sec:ProofInformal`).

## Formalization Notes

- For `thm:Informal` (Slow Power Law Decay), the lower bound prefactor depends on the
  fractional part `κ = (η λ_★)⁻¹ - ⌊(η λ_★)⁻¹⌋` through `min (1 - κ) κ ^ 2`, which cannot be
  absorbed into a constant independent of `d, n, σ, k` (see
  `Papers.arxiv_2108_11872.informal_slow_decay_uniform_lower_counterexample` in
  `Papers/arxiv_2108_11872/SlowDecayCounterexample.lean`).
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2108_11872

/-! ### Section 2 Grid, Fractional-Part, and Step-Count Helpers -/

section GridAndIterationHelpers

/-- Decomposition of an off-grid optimal penalty `lamStar ∉ Γ` in `[lamMin, 1]` into an
interior grid index `j ≤ k - 2` and fractional offset `eps ∈ (0, 1)` with
`lamStar = lamMin + (j + eps) * δ`. -/
theorem exists_uniformGrid_coords_of_not_mem
    {lamMin lamStar δ : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hlamMin_lt1 : lamMin < 1)
    (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hlamMin_le : lamMin ≤ lamStar) (hlamStar_le : lamStar ≤ 1)
    (hnot_mem : lamStar ∉ (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ) :
    ∃ j ≤ k - 2, ∃ eps : ℝ,
      0 < eps ∧ eps < 1 ∧ lamStar = lamMin + ((j : ℝ) + eps) * δ := by
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact div_pos (sub_pos.mpr hlamMin_lt1) hk1_pos
  set x : ℝ := (lamStar - lamMin) / δ
  have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hlamMin_le) hδ_pos.le
  have hx_le : x ≤ (k : ℝ) - 1 := by
    dsimp [x]
    rw [div_le_iff₀ hδ_pos]
    have hmul : ((k : ℝ) - 1) * δ = 1 - lamMin := by rw [hδ_def]; field_simp
    linarith
  have hx_ne : x ≠ (k : ℝ) - 1 := by
    intro hxeq
    apply hnot_mem
    refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hcast, ← hxeq]
    dsimp [x]
    field_simp
    ring
  have hx_lt : x < (k : ℝ) - 1 := lt_of_le_of_ne hx_le hx_ne
  set j : ℕ := Nat.floor x
  have hj_le : (j : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt_j1 : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
  have hj_lt_k1 : j < k - 1 := by
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    exact Nat.cast_lt.mp (by rw [hcast]; exact hj_le.trans_lt hx_lt)
  set eps : ℝ := x - (j : ℝ)
  have heps_pos : 0 < eps := by
    refine lt_of_le_of_ne (sub_nonneg.mpr hj_le) fun h0 => hnot_mem ?_
    have hxj : x = (j : ℝ) := by dsimp [eps] at h0; linarith
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← hxj]
    dsimp [x]
    field_simp
    ring
  refine ⟨j, by omega, eps, heps_pos, by dsimp [eps]; linarith, ?_⟩
  have hje : (j : ℝ) + eps = x := by dsimp [eps]; ring
  rw [hje]
  dsimp [x]
  field_simp
  ring

/-- Fractional-part decomposition of `(η * lamStar)⁻¹` into an integer part `ℓ : ℕ` and
`κ ∈ (0, 1)` when `η = (k * lamMin)⁻¹`, `0 < lamMin ≤ lamStar / 2`, and
`(η * lamStar)⁻¹ ∉ {0, ..., k - 1}`. -/
theorem exists_gd_frac_of_not_nat
    {lamMin lamStar η : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hlamMin0 : 0 < lamMin) (hlamMin_half : lamMin ≤ lamStar / 2)
    (hη_def : η = (k * lamMin)⁻¹)
    (hnot_nat : ∀ m : ℕ, m < k → (η * lamStar)⁻¹ ≠ (m : ℝ)) :
    ∃ ℓ : ℕ, ∃ κ : ℝ,
      0 < κ ∧ κ < 1 ∧ (η * lamStar)⁻¹ = (ℓ : ℝ) + κ := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlamStar0 : 0 < lamStar := by linarith
  set x : ℝ := (η * lamStar)⁻¹
  have hx_eq : x = (k : ℝ) * lamMin / lamStar := by
    dsimp [x]
    rw [hη_def]
    field_simp
  have hx0 : 0 ≤ x := by rw [hx_eq]; positivity
  have hx_lt : x < (k : ℝ) := by
    rw [hx_eq, div_lt_iff₀ hlamStar0]
    exact mul_lt_mul_of_pos_left (by linarith) hk_pos
  set ℓ : ℕ := Nat.floor x
  have hℓ_le : (ℓ : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt_ℓ1 : x < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hℓ_lt : ℓ < k := Nat.cast_lt.mp (hℓ_le.trans_lt hx_lt)
  set κ : ℝ := x - (ℓ : ℝ)
  have hκ_pos : 0 < κ := by
    refine lt_of_le_of_ne (sub_nonneg.mpr hℓ_le) fun h0 => hnot_nat ℓ hℓ_lt ?_
    dsimp [κ] at h0
    linarith
  exact ⟨ℓ, κ, hκ_pos, by dsimp [κ]; linarith, by dsimp [κ]; ring⟩

private lemma int_floor_eq_of_nat_add {x κ : ℝ} {ℓ : ℕ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hx : x = (ℓ : ℝ) + κ) :
    ⌊x⌋ = (ℓ : ℤ) ∧ x - (⌊x⌋ : ℝ) = κ := by
  have hfl : ⌊x⌋ = (ℓ : ℤ) := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · exact_mod_cast (by linarith : (ℓ : ℝ) ≤ x)
    · exact_mod_cast (by linarith : x < (ℓ : ℝ) + 1)
  refine ⟨hfl, ?_⟩
  rw [hfl]
  push_cast
  linarith

/-- Derivation of `2 ≤ k` and `2 / k < lamMin` from the informal sample-size condition
`3 * lamStar⁻¹ * max 1 (lamMin⁻¹ * Real.log (1 + 1 / lamStar)) ≤ k` when
`0 < lamMin ≤ lamStar ≤ 1`. -/
theorem two_div_k_lt_lamMin {lamMin lamStar : ℝ} {k : ℕ}
    (hlamMin0 : 0 < lamMin) (hlamMin_le : lamMin ≤ lamStar) (hlamStar_le : lamStar ≤ 1)
    (hk_ge : 3 * lamStar⁻¹ * max 1 (lamMin⁻¹ * Real.log (1 + 1 / lamStar)) ≤ (k : ℝ)) :
    2 ≤ k ∧ 2 / (k : ℝ) < lamMin := by
  have hlamStar0 : 0 < lamStar := hlamMin0.trans_le hlamMin_le
  have hinv_ge : 1 ≤ lamStar⁻¹ := (one_le_inv₀ hlamStar0).mpr hlamStar_le
  have hmax_ge : 1 ≤ max 1 (lamMin⁻¹ * Real.log (1 + 1 / lamStar)) := le_max_left _ _
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by
    have h1 : (3 : ℝ) ≤ 3 * lamStar⁻¹ * max 1 (lamMin⁻¹ * Real.log (1 + 1 / lamStar)) := by
      have hmul : (1 : ℝ) ≤ lamStar⁻¹ * max 1 (lamMin⁻¹ * Real.log (1 + 1 / lamStar)) :=
        one_le_mul_of_one_le_of_one_le hinv_ge hmax_ge
      linarith
    exact h1.trans hk_ge
  have hk2 : 2 ≤ k := by
    have : (3 : ℕ) ≤ k := by exact_mod_cast hk_ge3
    omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have h2_le_arg : (2 : ℝ) ≤ 1 + 1 / lamStar := by
    have : 1 ≤ 1 / lamStar := (one_le_div hlamStar0).mpr hlamStar_le
    linarith
  have hlog_gt : (2 / 3 : ℝ) < Real.log (1 + 1 / lamStar) := by
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hlog2.trans_le (Real.log_le_log zero_lt_two h2_le_arg)
  have h2_lt_k_lamMin : 2 < (k : ℝ) * lamMin := by
    have h1 : 2 / lamMin < 3 * (lamMin⁻¹ * Real.log (1 + 1 / lamStar)) := by
      rw [show 3 * (lamMin⁻¹ * Real.log (1 + 1 / lamStar)) =
        (3 * Real.log (1 + 1 / lamStar)) / lamMin by ring]
      exact div_lt_div_of_pos_right (by linarith) hlamMin0
    have h2 : 3 * (lamMin⁻¹ * Real.log (1 + 1 / lamStar)) ≤
        3 * lamStar⁻¹ * max 1 (lamMin⁻¹ * Real.log (1 + 1 / lamStar)) := by
      have hnn : 0 ≤ lamMin⁻¹ * Real.log (1 + 1 / lamStar) := by positivity
      calc 3 * (lamMin⁻¹ * Real.log (1 + 1 / lamStar))
          ≤ 3 * lamStar⁻¹ * (lamMin⁻¹ * Real.log (1 + 1 / lamStar)) := by
              rw [mul_assoc 3 lamStar⁻¹]
              exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hnn hinv_ge) zero_le_three
        _ ≤ 3 * lamStar⁻¹ * max 1 (lamMin⁻¹ * Real.log (1 + 1 / lamStar)) := by
              gcongr
              exact le_max_right _ _
    have h3 : 2 / lamMin < (k : ℝ) := h1.trans_le (h2.trans hk_ge)
    exact (div_lt_iff₀ hlamMin0).mp h3
  exact ⟨hk2, (div_lt_iff₀' hk_pos).mpr h2_lt_k_lamMin⟩

private lemma lamMin_le_half_optLam {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {lamMin σMin : ℝ} (hσMin0 : 0 < σMin) (hσMin_le : σMin ≤ M.σ / Real.sqrt 2)
    (hlamMin_def : lamMin = σMin ^ 2 * d / n) (hψ : M.ψ = 1) :
    0 < lamMin ∧ lamMin ≤ M.optLam / 2 ∧
      M.optLam ^ 4 / lamMin ^ 2 = ((d : ℝ) / n) ^ 2 * (M.σ ^ 2 / σMin) ^ 4 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlamMin0 : 0 < lamMin := by rw [hlamMin_def]; positivity
  have hσ_sq : σMin ^ 2 ≤ M.σ ^ 2 / 2 := by
    have hsq : σMin ^ 2 ≤ (M.σ / Real.sqrt 2) ^ 2 := by gcongr
    rwa [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hopt_eq : M.optLam = M.σ ^ 2 * d / n := by
    rw [LinearRegressionModel.optLam_def, hψ, one_mul]
  have hhalf : lamMin ≤ M.optLam / 2 := by
    rw [hlamMin_def, hopt_eq]
    calc σMin ^ 2 * d / n ≤ (M.σ ^ 2 / 2) * d / n := by gcongr
      _ = M.σ ^ 2 * d / n / 2 := by ring
  have hratio : M.optLam ^ 4 / lamMin ^ 2 = ((d : ℝ) / n) ^ 2 * (M.σ ^ 2 / σMin) ^ 4 := by
    rw [hopt_eq, hlamMin_def]
    have hσne : M.σ ≠ 0 := M.hσ.ne'
    have hσMin_ne : σMin ≠ 0 := hσMin0.ne'
    have hdne : (d : ℝ) ≠ 0 := hd0.ne'
    have hnne : (n : ℝ) ≠ 0 := hn0.ne'
    field_simp
  exact ⟨hlamMin0, hhalf, hratio⟩

end GridAndIterationHelpers

/-! ### Slow Power-Law Decay (`thm:Informal`) -/

section InformalSlowDecay

/-- Upper bound part of Theorem `thm:Informal` for slow power-law eigenvalue decay
$s_i = i^{-\alpha}$ with $\alpha \in (0, 1)$ (`Proof_GDvsRR.tex:23-44, 72-75`). -/
theorem informal_slow_decay_upper
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω)
    {lamMin σMin α δ η : ℝ} {k : ℕ} {Γ : Finset ℝ}
    (hσMin0 : 0 < σMin) (hσMin_le : σMin ≤ M.σ / Real.sqrt 2)
    (hlamMin_def : lamMin = σMin ^ 2 * d / n) (hψ : M.ψ = 1)
    (hoptLam_le : M.optLam ≤ 1)
    (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ)) (hη_def : η = (k * lamMin)⁻¹)
    (hΓ : Γ = (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ)
    (hk_ge : 3 * M.optLam⁻¹ * max 1 (lamMin⁻¹ * Real.log (1 + 1 / M.optLam)) ≤ (k : ℝ))
    (hnot_mem : M.optLam ∉ Γ)
    (hα0 : 0 < α) (hα1 : α < 1)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hr_ge : max (slowDecayUpperRankThreshold α M.optLam k lamMin)
      (2 ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹))) ≤ M.sampleCov.rank) :
    M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ≤
      (9216 / scaledDist δ M.optLam Γ ^ 2) * ((d : ℝ) / n) ^ 2 * (M.σ ^ 2 / σMin) ^ 4 := by
  have hlam0 : 0 < M.optLam := M.optLam_pos
  obtain ⟨hlamMin0, hlamMin_half, hratio_eq⟩ :=
    lamMin_le_half_optLam M hσMin0 hσMin_le hlamMin_def hψ
  have hlamMin_le : lamMin ≤ M.optLam := hlamMin_half.trans (by linarith)
  have hlamMin_lt1 : lamMin < 1 := by linarith
  have h1mlam_sq : (1 / 4 : ℝ) ≤ (1 - lamMin) ^ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - lamMin := by linarith
    nlinarith
  obtain ⟨hk2, hlamMin_gt⟩ := two_div_k_lt_lamMin hlamMin0 hlamMin_le hoptLam_le hk_ge
  have hnot_mem' :
      M.optLam ∉ (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ := hΓ ▸ hnot_mem
  obtain ⟨j, hj, eps, heps0, heps1, hopt_eq⟩ :=
    exists_uniformGrid_coords_of_not_mem hk2 hlamMin_lt1 hδ_def hlamMin_le hoptLam_le hnot_mem'
  have hr_up : slowDecayUpperRankThreshold α M.optLam k lamMin ≤ M.sampleCov.rank :=
    (le_max_left _ _).trans hr_ge
  have hr_tail : (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank :=
    (le_max_right _ _).trans hr_ge
  have hup := relSuboptimality_slow_decay_upper M hk2 hlamMin_gt hlamMin_le
    hoptLam_le hδ_def hη_def hα0 hα1 hr_tail heig hj heps0 heps1 hopt_eq hψ
  have hdist : scaledDist δ M.optLam Γ = min (1 - eps) eps := by
    rw [hΓ, hδ_def]
    exact scaledDist_uniformGrid hk2 hlamMin_lt1 hj heps0.le heps1.le (hδ_def ▸ hopt_eq)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_lamMin : 2 < (k : ℝ) * lamMin := (div_lt_iff₀' hk_pos).mp hlamMin_gt
  have hJ_ge1 : 1 ≤ slowDecayTailJ α M.optLam k lamMin := by
    rw [slowDecayTailJ_apply]
    have htail_nn : 0 ≤ if (1 / 3 : ℝ) < α then M.optLam ^ (3 - α⁻¹) / (3 * α - 1)
        else if α = 1 / 3 then 3 * Real.log (k * lamMin / M.optLam)
        else ((k * lamMin / M.optLam ^ 2) ^ (α⁻¹ - 3)) / (1 - 3 * α) := by
      split_ifs with h1 h2
      · have : 0 < 3 * α - 1 := by linarith
        positivity
      · exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hlam0).mpr (by linarith)))
      · have : 0 < 1 - 3 * α := by linarith [lt_of_le_of_ne (not_lt.mp h1) h2]
        positivity
    linarith
  have hterm_nn : 0 ≤ M.optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α M.optLam k lamMin := by
    positivity
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hrpow_le :
      (lamMin * k / M.optLam ^ 2) ^ 2 *
          (M.optLam ^ (-(α⁻¹ - 1)) + slowDecayTailJ α M.optLam k lamMin) ≤
        (M.sampleCov.rank : ℝ) ^ (1 - α) := by
    rw [slowDecayUpperRankThreshold_apply] at hr_up
    have hr := Real.rpow_le_rpow (by positivity) hr_up h1m.le
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hterm_nn,
      show 2 / (1 - α) * (1 - α) = (2 : ℕ) by field_simp; ring,
      show 1 / (1 - α) * (1 - α) = 1 by field_simp,
      Real.rpow_natCast, Real.rpow_one] at hr
    exact hr
  have hr_pos : 0 < M.sampleCov.rank := by
    have hpow : 1 < (2 : ℝ) ^ (1 / (1 - α)) :=
      Real.one_lt_rpow (by norm_num) (one_div_pos.mpr h1m)
    have htail1 : 1 < 1 + M.optLam ^ (-α⁻¹) :=
      lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hlam0 _)
    exact Nat.cast_pos.mp (lt_trans zero_lt_one (by nlinarith : (1 : ℝ) < M.sampleCov.rank))
  have hrem_le : slowDecayRemainderA k M.sampleCov.rank α M.optLam lamMin ≤
      M.optLam ^ 4 / lamMin ^ 2 := by
    rw [slowDecayRemainderA_apply]
    have hdiv := div_le_div_of_nonneg_right hrpow_le
      (by positivity : 0 ≤ (M.sampleCov.rank : ℝ) ^ (1 - α) * (lamMin / M.optLam ^ 2) ^ 2)
    have hrne : (M.sampleCov.rank : ℝ) ^ (1 - α) ≠ 0 := by positivity
    have hlam_ne : lamMin ≠ 0 := hlamMin0.ne'
    have hopt_ne : M.optLam ≠ 0 := hlam0.ne'
    refine hdiv.trans_eq' ?_ |>.trans_eq ?_
    · field_simp
    · field_simp
  have heps_pos : 0 < min (1 - eps) eps ^ 2 :=
    sq_pos_of_pos (lt_min (sub_pos.mpr heps1) heps0)
  have h1mlam_pos : 0 < 1 - lamMin := sub_pos.mpr hlamMin_lt1
  have hpre_le : 2304 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2) ≤
      9216 / scaledDist δ M.optLam Γ ^ 2 := by
    rw [hdist, div_le_div_iff₀ (by positivity) heps_pos]
    calc 2304 * min (1 - eps) eps ^ 2
        = 9216 * min (1 - eps) eps ^ 2 * (1 / 4 : ℝ) := by ring
      _ ≤ 9216 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2 :=
          mul_le_mul_of_nonneg_left h1mlam_sq (by positivity)
      _ = 9216 * (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2) := by ring
  calc M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k)
      ≤ (1152 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
          (M.optLam ^ 4 / lamMin ^ 2 + M.optLam ^ 4 / lamMin ^ 2) := by
          refine hup.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          linarith
    _ = (2304 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) * (M.optLam ^ 4 / lamMin ^ 2) := by
          ring
    _ ≤ (9216 / scaledDist δ M.optLam Γ ^ 2) * (M.optLam ^ 4 / lamMin ^ 2) :=
          mul_le_mul_of_nonneg_right hpre_le (by positivity)
    _ = (9216 / scaledDist δ M.optLam Γ ^ 2) * ((d : ℝ) / n) ^ 2 * (M.σ ^ 2 / σMin) ^ 4 := by
          rw [hratio_eq, mul_assoc]

/-- Lower bound part of Theorem `thm:Informal` for slow power-law eigenvalue decay
$s_i = i^{-\alpha}$ with $\alpha \in (0, 1)$ (`Proof_GDvsRR.tex:45-75`). -/
theorem informal_slow_decay_lower
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω)
    {lamMin σMin α δ η : ℝ} {k : ℕ} {Γ : Finset ℝ}
    (hσMin0 : 0 < σMin) (hσMin_le : σMin ≤ M.σ / Real.sqrt 2)
    (hlamMin_def : lamMin = σMin ^ 2 * d / n) (hψ : M.ψ = 1)
    (hoptLam_le : M.optLam ≤ 1)
    (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ)) (hη_def : η = (k * lamMin)⁻¹)
    (hΓ : Γ = (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ)
    (hk_ge : 3 * M.optLam⁻¹ * max 1 (lamMin⁻¹ * Real.log (1 + 1 / M.optLam)) ≤ (k : ℝ))
    (hnot_mem : M.optLam ∉ Γ)
    (hnot_nat : ∀ m : ℕ, m < k → (η * M.optLam)⁻¹ ≠ (m : ℝ))
    (hα0 : 0 < α) (hα1 : α < 1)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hr_ge : max (slowDecayLowerRankThreshold α M.optLam k lamMin
        ((η * M.optLam)⁻¹ - ⌊(η * M.optLam)⁻¹⌋))
      (2 ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹))) ≤ M.sampleCov.rank) :
    (min (1 - ((η * M.optLam)⁻¹ - ⌊(η * M.optLam)⁻¹⌋))
        ((η * M.optLam)⁻¹ - ⌊(η * M.optLam)⁻¹⌋) ^ 2 /
        (1024 * scaledDist δ M.optLam Γ ^ 2)) *
        ((d : ℝ) / n) ^ 2 * (M.σ ^ 2 / σMin) ^ 4 ≤
      M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) := by
  have hlam0 : 0 < M.optLam := M.optLam_pos
  obtain ⟨hlamMin0, hlamMin_half, hratio_eq⟩ :=
    lamMin_le_half_optLam M hσMin0 hσMin_le hlamMin_def hψ
  have hlamMin_le : lamMin ≤ M.optLam := hlamMin_half.trans (by linarith)
  have hlamMin_lt1 : lamMin < 1 := by linarith
  obtain ⟨hk2, hlamMin_gt⟩ := two_div_k_lt_lamMin hlamMin0 hlamMin_le hoptLam_le hk_ge
  have hnot_mem' :
      M.optLam ∉ (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ := hΓ ▸ hnot_mem
  obtain ⟨j, hj, eps, heps0, heps1, hopt_eq⟩ :=
    exists_uniformGrid_coords_of_not_mem hk2 hlamMin_lt1 hδ_def hlamMin_le hoptLam_le hnot_mem'
  obtain ⟨ℓ, κ, hκ0, hκ1, hdiv⟩ :=
    exists_gd_frac_of_not_nat hk2 hlamMin0 hlamMin_half hη_def hnot_nat
  obtain ⟨_, hκ_eq⟩ := int_floor_eq_of_nat_add hκ0.le hκ1 hdiv
  rw [hκ_eq] at hr_ge ⊢
  have hr_lo : slowDecayLowerRankThreshold α M.optLam k lamMin κ ≤ M.sampleCov.rank :=
    (le_max_left _ _).trans hr_ge
  have hr_tail : (2 : ℝ) ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹)) ≤ M.sampleCov.rank :=
    (le_max_right _ _).trans hr_ge
  have hlo := relSuboptimality_slow_decay_lower M hk2 hlamMin_gt hlamMin_le hoptLam_le hδ_def
    hη_def hα0 hα1 hr_tail heig hj heps0 heps1 hopt_eq hκ0 hκ1 hdiv hψ
  have hdist : scaledDist δ M.optLam Γ = min (1 - eps) eps := by
    rw [hΓ, hδ_def]
    exact scaledDist_uniformGrid hk2 hlamMin_lt1 hj heps0.le heps1.le (hδ_def ▸ hopt_eq)
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hr_pos : 0 < M.sampleCov.rank := by
    have hpow : 1 < (2 : ℝ) ^ (1 / (1 - α)) :=
      Real.one_lt_rpow (by norm_num) (one_div_pos.mpr h1m)
    have htail1 : 1 < 1 + M.optLam ^ (-α⁻¹) :=
      lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hlam0 _)
    exact Nat.cast_pos.mp (lt_trans zero_lt_one (by nlinarith : (1 : ℝ) < M.sampleCov.rank))
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [slowDecayLowerRankThreshold_apply] at hr_lo
  have hrpow := Real.rpow_le_rpow (by positivity) hr_lo h1m.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    one_div_mul_cancel h1m.ne', Real.rpow_one, ← Real.rpow_mul (by positivity),
    show α⁻¹ * (1 - α) = α⁻¹ - 1 by field_simp] at hrpow
  have h4 : 4 * (4 * (k : ℝ) * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) ≤
      (1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α) := by
    have hmul := mul_le_mul_of_nonneg_left hrpow h1m.le
    rwa [← mul_assoc, mul_div_cancel₀ _ h1m.ne'] at hmul
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 * (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) /
      ((1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α)) := by
    have hle : 2 * (4 * (k : ℝ) * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) /
        ((1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have heps_pos : 0 < min (1 - eps) eps ^ 2 :=
    sq_pos_of_pos (lt_min (sub_pos.mpr heps1) heps0)
  have h1mlam_pos : 0 < 1 - lamMin := sub_pos.mpr hlamMin_lt1
  have h1mlam_sq : (1 - lamMin) ^ 2 ≤ 1 := by nlinarith
  have hpre_le : min (1 - κ) κ ^ 2 / (1024 * scaledDist δ M.optLam Γ ^ 2) ≤
      (min (1 - κ) κ ^ 2 / (512 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
        (1 - 2 * (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) /
          ((1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α))) := by
    rw [hdist]
    have hleft : min (1 - κ) κ ^ 2 / (1024 * min (1 - eps) eps ^ 2) =
        (min (1 - κ) κ ^ 2 / (512 * min (1 - eps) eps ^ 2 * 1)) * (1 / 2 : ℝ) := by ring
    have hdiv : min (1 - κ) κ ^ 2 / (512 * min (1 - eps) eps ^ 2 * 1) ≤
        min (1 - κ) κ ^ 2 / (512 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left h1mlam_sq (by positivity)
    rw [hleft]
    exact mul_le_mul hdiv hhalf (by norm_num) (by positivity)
  calc (min (1 - κ) κ ^ 2 / (1024 * scaledDist δ M.optLam Γ ^ 2)) *
          ((d : ℝ) / n) ^ 2 * (M.σ ^ 2 / σMin) ^ 4
      = (min (1 - κ) κ ^ 2 / (1024 * scaledDist δ M.optLam Γ ^ 2)) *
          (M.optLam ^ 4 / lamMin ^ 2) := by rw [hratio_eq, mul_assoc]
    _ ≤ (min (1 - κ) κ ^ 2 / (512 * min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) *
          (1 - 2 * (4 * k * lamMin / (M.optLam ^ 2 * κ)) ^ (α⁻¹ - 1) /
            ((1 - α) * (M.sampleCov.rank : ℝ) ^ (1 - α))) *
          (M.optLam ^ 4 / lamMin ^ 2) :=
          mul_le_mul_of_nonneg_right hpre_le (by positivity)
    _ ≤ M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) := hlo

/-- Combined Theorem `thm:Informal` (Slow Power Law Decay): there exists an explicit rank
threshold `r₀ > 1` depending only on `α, lamStar, k, lamMin` (`slowDecayRankThreshold`) such
that every linear model matching these parameters with `r₀ ≤ M.sampleCov.rank` simultaneously
satisfies both the `1024`-denominator lower bound and the `9216`-numerator upper bound. -/
theorem informal_slow_decay
    {α lamStar lamMin δ η : ℝ} {k : ℕ} {Γ : Finset ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hlamMin0 : 0 < lamMin) (hlamMin_half : lamMin ≤ lamStar / 2)
    (hlamStar_le : lamStar ≤ 1)
    (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ)) (hη_def : η = (k * lamMin)⁻¹)
    (hΓ : Γ = (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ)
    (hk_ge : 3 * lamStar⁻¹ * max 1 (lamMin⁻¹ * Real.log (1 + 1 / lamStar)) ≤ (k : ℝ))
    (hnot_mem : lamStar ∉ Γ)
    (hnot_nat : ∀ m : ℕ, m < k → (η * lamStar)⁻¹ ≠ (m : ℝ)) :
    ∃ r₀ : ℝ, 1 < r₀ ∧ ∀ {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
      (M : LinearRegressionModel n d Ω) {σMin : ℝ},
      0 < σMin → σMin ≤ M.σ / Real.sqrt 2 → lamMin = σMin ^ 2 * d / n →
      M.ψ = 1 → M.optLam = lamStar →
      (∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α)) →
      r₀ ≤ M.sampleCov.rank →
      (min (1 - ((η * M.optLam)⁻¹ - ⌊(η * M.optLam)⁻¹⌋))
          ((η * M.optLam)⁻¹ - ⌊(η * M.optLam)⁻¹⌋) ^ 2 /
          (1024 * scaledDist δ M.optLam Γ ^ 2)) *
          ((d : ℝ) / n) ^ 2 * (M.σ ^ 2 / σMin) ^ 4 ≤
        M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ∧
      M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ≤
        (9216 / scaledDist δ M.optLam Γ ^ 2) *
          ((d : ℝ) / n) ^ 2 * (M.σ ^ 2 / σMin) ^ 4 := by
  have hlamStar0 : 0 < lamStar := by linarith
  refine ⟨slowDecayRankThreshold α lamStar k lamMin
      ((η * lamStar)⁻¹ - ⌊(η * lamStar)⁻¹⌋),
    one_lt_slowDecayRankThreshold hα0 hα1 hlamStar0, ?_⟩
  intro n d _ _ Ω _ M σMin hσMin0 hσMin_le hlamMin_def hψ hopt_eq heig hr_ge
  rw [← hopt_eq] at hk_ge hnot_mem hnot_nat hr_ge
  rw [slowDecayRankThreshold_apply] at hr_ge
  have hr_up : max (slowDecayUpperRankThreshold α M.optLam k lamMin)
      (2 ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹))) ≤ M.sampleCov.rank :=
    (le_max_left _ _).trans hr_ge
  have hr_lo : max (slowDecayLowerRankThreshold α M.optLam k lamMin
        ((η * M.optLam)⁻¹ - ⌊(η * M.optLam)⁻¹⌋))
      (2 ^ (1 / (1 - α)) * (1 + M.optLam ^ (-α⁻¹))) ≤ M.sampleCov.rank :=
    max_le ((le_max_right _ _).trans hr_ge)
      ((le_max_right _ _).trans ((le_max_left _ _).trans hr_ge))
  exact ⟨informal_slow_decay_lower M hσMin0 hσMin_le hlamMin_def hψ (hopt_eq.symm ▸ hlamStar_le)
      hδ_def hη_def hΓ hk_ge hnot_mem hnot_nat hα0 hα1 heig hr_lo,
    informal_slow_decay_upper M hσMin0 hσMin_le hlamMin_def hψ (hopt_eq.symm ▸ hlamStar_le)
      hδ_def hη_def hΓ hk_ge hnot_mem hα0 hα1 heig hr_up⟩

end InformalSlowDecay

/-! ### Fast Exponential and Power-Law Decay (`thm:Informal`) -/

section InformalFastDecay

/-- Fast exponential-decay lower bound of Theorem `thm:Informal`: when
$s_i = \exp(-\rho (i - 1))$ with $s_r \le \lambda_{\star}$, $\rho > 0$,
$\lambda_{\star} < (2 C_{\rho})^{-1}$, and $k$ satisfies the exponential-decay step condition,
$\mathcal{S}(\mathcal{C}^{\mathrm{GD}}(\eta, k), \mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min},
k)) \ge \frac{C_{\rho}}{\mathrm{Dist}_{\delta}(\lambda_{\star}, \Gamma)^2}
\left(\frac{d}{n}\right)^2 (k \sigma^2)^2$. -/
theorem informal_fast_decay_exp
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω)
    {lamMin σMin ρ δ η : ℝ} {k : ℕ} {Γ : Finset ℝ}
    (hσMin0 : 0 < σMin) (hσMin_le : σMin ≤ M.σ / Real.sqrt 2)
    (hlamMin_def : lamMin = σMin ^ 2 * d / n) (hψ : M.ψ = 1)
    (hρ : 0 < ρ) (hr_pos : 0 < M.sampleCov.rank)
    (hsr : M.posEigenvalues ⟨M.sampleCov.rank - 1, Nat.sub_lt hr_pos one_pos⟩ ≤ M.optLam)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ)))
    (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ)) (hη_def : η = (k * lamMin)⁻¹)
    (hΓ : Γ = (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ)
    (hnot_mem : M.optLam ∉ Γ)
    (hlam : M.optLam < (2 * expDecayC ρ)⁻¹)
    (hk_ge : (1 / lamMin) * max (64 * Real.log (1 + 1 / M.optLam))
      ((8 * Real.exp 1 / M.optLam) *
        ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ))))) ≤ (k : ℝ)) :
    (expComparisonConst ρ / scaledDist δ M.optLam Γ ^ 2) *
        ((d : ℝ) / n) ^ 2 * (k * M.σ ^ 2) ^ 2 ≤
      M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) := by
  have hlam0 : 0 < M.optLam := M.optLam_pos
  obtain ⟨hlamMin0, hlamMin_half, _⟩ :=
    lamMin_le_half_optLam M hσMin0 hσMin_le hlamMin_def hψ
  have hC_gt2 : 2 < expDecayC ρ := two_lt_expDecayC ρ
  have hlam_fourth : M.optLam < 1 / 4 := by
    have h4 : (4 : ℝ) < 2 * expDecayC ρ := by linarith
    have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < 4) h4
    rw [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num] at hinv
    exact hlam.trans hinv
  have hlamMin_le : lamMin ≤ M.optLam := hlamMin_half.trans (by linarith)
  have hlam_le1 : M.optLam ≤ 1 := by linarith
  have hlamMin_lt1 : lamMin < 1 := by linarith
  have hk_64 : (1 / lamMin) * (64 * Real.log (1 + 1 / M.optLam)) ≤ (k : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hk_ge
  have hk_gt256 : (256 : ℝ) < k := by
    have h5 : 5 < 1 + 1 / M.optLam := by
      have : 4 < 1 / M.optLam := (lt_div_iff₀ hlam0).mpr (by linarith)
      linarith
    have hlog1 : 1 < Real.log (1 + 1 / M.optLam) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr ((by linarith [Real.exp_one_lt_d9] :
        Real.exp 1 < 5).trans h5)
    have h4inv : 4 < 1 / lamMin := (lt_div_iff₀ hlamMin0).mpr (by linarith)
    nlinarith
  have hk2 : 2 ≤ k := by
    have : 256 ≤ k := Nat.le_of_lt (Nat.cast_lt.mp hk_gt256)
    omega
  have hnot_mem' :
      M.optLam ∉ (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ := hΓ ▸ hnot_mem
  obtain ⟨j, hj, eps, heps0, heps1, hopt_eq⟩ :=
    exists_uniformGrid_coords_of_not_mem hk2 hlamMin_lt1 hδ_def hlamMin_le hlam_le1 hnot_mem'
  have hrank : 1 + ρ⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank := by
    rw [heig ⟨M.sampleCov.rank - 1, Nat.sub_lt hr_pos one_pos⟩] at hsr
    have hlog_le : Real.log (Real.exp (-ρ * ((M.sampleCov.rank - 1 : ℕ) : ℝ))) ≤
        Real.log M.optLam := Real.log_le_log (Real.exp_pos _) hsr
    rw [Real.log_exp] at hlog_le
    have hcast : ((M.sampleCov.rank - 1 : ℕ) : ℝ) = (M.sampleCov.rank : ℝ) - 1 := by
      rw [Nat.cast_sub hr_pos, Nat.cast_one]
    rw [hcast] at hlog_le
    have hlog_inv : Real.log (1 / M.optLam) ≤ ρ * ((M.sampleCov.rank : ℝ) - 1) := by
      rw [one_div, Real.log_inv]; linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_inv (inv_pos.mpr hρ).le
    rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at hmul
    linarith
  have hcomp := relSuboptimality_exp_decay_lower M hk2 hlamMin0 hδ_def hη_def hρ hrank heig hj
    heps0.le heps1.le hopt_eq hlam hk_ge hψ
  have hdist : scaledDist δ M.optLam Γ = min (1 - eps) eps := by
    rw [hΓ, hδ_def]
    exact scaledDist_uniformGrid hk2 hlamMin_lt1 hj heps0.le heps1.le (hδ_def ▸ hopt_eq)
  have h1mlam_pos : 0 < 1 - lamMin := sub_pos.mpr hlamMin_lt1
  have h1mlam_sq_le : (1 - lamMin) ^ 2 ≤ 1 := by nlinarith
  have hopt_eq_dn : M.optLam = M.σ ^ 2 * d / n := by
    rw [LinearRegressionModel.optLam_def, hψ, one_mul]
  have hprod_le : ((d : ℝ) / n) ^ 2 * (k * M.σ ^ 2) ^ 2 ≤
      (M.optLam * k / (1 - lamMin)) ^ 2 := by
    have hsq_eq : ((d : ℝ) / n) ^ 2 * (k * M.σ ^ 2) ^ 2 = (M.optLam * k) ^ 2 := by
      rw [hopt_eq_dn]; ring
    rw [hsq_eq, div_pow]
    exact le_div_iff₀ (sq_pos_of_pos h1mlam_pos) |>.mpr
      (mul_le_of_le_one_right (sq_nonneg _) h1mlam_sq_le)
  have hC_pos : 0 < expComparisonConst ρ := expComparisonConst_pos ρ
  have heps_pos : 0 < min (1 - eps) eps ^ 2 :=
    sq_pos_of_pos (lt_min (sub_pos.mpr heps1) heps0)
  rw [← hdist] at heps_pos hcomp
  calc (expComparisonConst ρ / scaledDist δ M.optLam Γ ^ 2) *
          ((d : ℝ) / n) ^ 2 * (k * M.σ ^ 2) ^ 2
      = (expComparisonConst ρ / scaledDist δ M.optLam Γ ^ 2) *
          (((d : ℝ) / n) ^ 2 * (k * M.σ ^ 2) ^ 2) := by ring
    _ ≤ (expComparisonConst ρ / scaledDist δ M.optLam Γ ^ 2) *
          (M.optLam * k / (1 - lamMin)) ^ 2 :=
          mul_le_mul_of_nonneg_left hprod_le (div_pos hC_pos heps_pos).le
    _ ≤ M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) := hcomp

/-- Fast power-law decay lower bound of Theorem `thm:Informal`: when
$s_i = i^{-\alpha}$ with $\alpha > 1$ and $s_r \le \lambda_{\star}$, under the
polynomial-decay $\lambda_{\star}$ and $k$ hypotheses,
$\mathcal{S}(\mathcal{C}^{\mathrm{GD}}(\eta, k), \mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min},
k)) \ge \frac{C_{\alpha}}{\mathrm{Dist}_{\delta}(\lambda_{\star}, \Gamma)^2}
\left(\frac{d}{n}\right)^2 (k \sigma^2)^2$. -/
theorem informal_fast_decay_poly
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω)
    {lamMin σMin α δ η : ℝ} {k : ℕ} {Γ : Finset ℝ}
    (hσMin0 : 0 < σMin) (hσMin_le : σMin ≤ M.σ / Real.sqrt 2)
    (hlamMin_def : lamMin = σMin ^ 2 * d / n) (hψ : M.ψ = 1)
    (hα : 1 < α) (hr_pos : 0 < M.sampleCov.rank)
    (hsr : M.posEigenvalues ⟨M.sampleCov.rank - 1, Nat.sub_lt hr_pos one_pos⟩ ≤ M.optLam)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ)) (hη_def : η = (k * lamMin)⁻¹)
    (hΓ : Γ = (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ)
    (hnot_mem : M.optLam ∉ Γ)
    (hlam : M.optLam < (2 : ℝ) ^ (-(1 + 2 * α)) *
      (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1)))
    (hk_ge : (1 / lamMin) * max (64 * Real.log (1 + 1 / M.optLam))
      (((17 * (2 : ℝ) ^ α) / M.optLam ^ (1 - α⁻¹)) *
        ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ≤ (k : ℝ)) :
    (polyComparisonConst α / scaledDist δ M.optLam Γ ^ 2) *
        ((d : ℝ) / n) ^ 2 * (k * M.σ ^ 2) ^ 2 ≤
      M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hlam0 : 0 < M.optLam := M.optLam_pos
  obtain ⟨hlamMin0, hlamMin_half, _⟩ :=
    lamMin_le_half_optLam M hσMin0 hσMin_le hlamMin_def hψ
  have hlam_fourth : M.optLam < 1 / 4 := by
    have h2pow : (2 : ℝ) ^ (-(1 + 2 * α)) ≤ 1 / 8 := by
      rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℝ)) by
        rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg zero_le_two,
          Real.rpow_natCast]; norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hc64 := c64_pos
    have hbr_gt1 : 1 < 1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ :=
      lt_add_of_pos_right 1 (by positivity)
    have hbr_le1 : (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^
        (-α / (α + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbr_gt1.le
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα0.le) (by linarith))
    have hprod : (2 : ℝ) ^ (-(1 + 2 * α)) *
        (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1)) ≤
        (1 / 8 : ℝ) * 1 := mul_le_mul h2pow hbr_le1 (by positivity) (by norm_num)
    linarith
  have hlamMin_le : lamMin ≤ M.optLam := hlamMin_half.trans (by linarith)
  have hlam_le1 : M.optLam ≤ 1 := by linarith
  have hlamMin_lt1 : lamMin < 1 := by linarith
  have hk_64 : (1 / lamMin) * (64 * Real.log (1 + 1 / M.optLam)) ≤ (k : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hk_ge
  have hk_gt256 : (256 : ℝ) < k := by
    have h5 : 5 < 1 + 1 / M.optLam := by
      have : 4 < 1 / M.optLam := (lt_div_iff₀ hlam0).mpr (by linarith)
      linarith
    have hlog1 : 1 < Real.log (1 + 1 / M.optLam) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr ((by linarith [Real.exp_one_lt_d9] :
        Real.exp 1 < 5).trans h5)
    have h4inv : 4 < 1 / lamMin := (lt_div_iff₀ hlamMin0).mpr (by linarith)
    nlinarith
  have hk2 : 2 ≤ k := by
    have : 256 ≤ k := Nat.le_of_lt (Nat.cast_lt.mp hk_gt256)
    omega
  have hnot_mem' :
      M.optLam ∉ (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ := hΓ ▸ hnot_mem
  obtain ⟨j, hj, eps, heps0, heps1, hopt_eq⟩ :=
    exists_uniformGrid_coords_of_not_mem hk2 hlamMin_lt1 hδ_def hlamMin_le hlam_le1 hnot_mem'
  have hrank : M.optLam ^ (-α⁻¹) ≤ M.sampleCov.rank := by
    rw [heig ⟨M.sampleCov.rank - 1, Nat.sub_lt hr_pos one_pos⟩] at hsr
    have hcast : ((M.sampleCov.rank - 1 : ℕ) : ℝ) + 1 = (M.sampleCov.rank : ℝ) := by
      rw [Nat.cast_sub hr_pos, Nat.cast_one, sub_add_cancel]
    rw [hcast] at hsr
    have hr_real_pos : (0 : ℝ) < M.sampleCov.rank := Nat.cast_pos.mpr hr_pos
    have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr_real_pos (-α)) hsr
      (neg_nonpos.mpr (inv_pos.mpr hα0).le)
    rwa [← Real.rpow_mul hr_real_pos.le, neg_mul_neg, mul_inv_cancel₀ hα0.ne',
      Real.rpow_one] at hpow
  have hcomp := relSuboptimality_poly_decay_lower M hk2 hlamMin0 hδ_def hη_def hα hrank heig hj
    heps0.le heps1.le hopt_eq hlam hk_ge hψ
  have hdist : scaledDist δ M.optLam Γ = min (1 - eps) eps := by
    rw [hΓ, hδ_def]
    exact scaledDist_uniformGrid hk2 hlamMin_lt1 hj heps0.le heps1.le (hδ_def ▸ hopt_eq)
  have h1mlam_pos : 0 < 1 - lamMin := sub_pos.mpr hlamMin_lt1
  have h1mlam_sq_le : (1 - lamMin) ^ 2 ≤ 1 := by nlinarith
  have hopt_eq_dn : M.optLam = M.σ ^ 2 * d / n := by
    rw [LinearRegressionModel.optLam_def, hψ, one_mul]
  have hprod_le : ((d : ℝ) / n) ^ 2 * (k * M.σ ^ 2) ^ 2 ≤
      (M.optLam * k / (1 - lamMin)) ^ 2 := by
    have hsq_eq : ((d : ℝ) / n) ^ 2 * (k * M.σ ^ 2) ^ 2 = (M.optLam * k) ^ 2 := by
      rw [hopt_eq_dn]; ring
    rw [hsq_eq, div_pow]
    exact le_div_iff₀ (sq_pos_of_pos h1mlam_pos) |>.mpr
      (mul_le_of_le_one_right (sq_nonneg _) h1mlam_sq_le)
  have hC_pos : 0 < polyComparisonConst α := polyComparisonConst_pos hα
  have heps_pos : 0 < min (1 - eps) eps ^ 2 :=
    sq_pos_of_pos (lt_min (sub_pos.mpr heps1) heps0)
  rw [← hdist] at heps_pos hcomp
  calc (polyComparisonConst α / scaledDist δ M.optLam Γ ^ 2) *
          ((d : ℝ) / n) ^ 2 * (k * M.σ ^ 2) ^ 2
      = (polyComparisonConst α / scaledDist δ M.optLam Γ ^ 2) *
          (((d : ℝ) / n) ^ 2 * (k * M.σ ^ 2) ^ 2) := by ring
    _ ≤ (polyComparisonConst α / scaledDist δ M.optLam Γ ^ 2) *
          (M.optLam * k / (1 - lamMin)) ^ 2 :=
          mul_le_mul_of_nonneg_left hprod_le (div_pos hC_pos heps_pos).le
    _ ≤ M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) := hcomp

end InformalFastDecay

end Papers.arxiv_2108_11872
