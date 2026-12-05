module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudeep Salgia, Qing Zhao, Lang Tong, "As
   Easy as ABC: Adaptive Binning Coincidence Test for Uniformity Testing", arXiv:2110.06325,
   https://arxiv.org/abs/2110.06325. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06325.DiscreteDefs
public import Papers.arxiv_2110_06325.ContinuousDefs
public import Papers.arxiv_2110_06325.LowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples and Repairs for Audited Source Discrepancies

Formal counterexamples on genuine carriers and sharp mathematical repairs for the four audited
compiled-source discrepancies in `arXiv:2110.06325v1`:

1. `continuous_distributions.tex:53` & `\label{thm:abc_samp_complexity}`: including
   `m₀(ε, δ) = sctMinSupport ε δ` in the lower bound `c₀ ≥ max{28212, m₀(ε, δ), 2L}` forces
   `c₀ ≥ 16 (log(1123 / (δ ε²)))²`, breaking both the `O(γ⁻⁶ log(1/γ + 1/δ))` bound under `H₁`
   as `ε → 0⁺` and the `O(ε⁻⁶ log(1/ε + 1/δ))` bound under `H₀` as `δ → 0⁺`.
2. `appendix.tex:42` (`\label{eqn:bounds_for_W_bar}`) & `appendix.tex:97`: the lower bound using
   `l(θ)` fails at `θ = -0.4, u = 0.1`, and the real-part upper-bound argument
   `1 + u e^{-u cos ψ} (e^θ - 1)` inside `log` becomes strictly negative at
   `θ = -0.4, u = 4, ψ = π / 2`.
3. `appendix.tex:176`: `n / m + n³ / (2 m²) ≤ n³ / m²` fails whenever `√m ≤ n < √(2 m)`,
   including the SCT epoch-1 instance `(m = 10000, δ = 0.99)`.
4. `appendix.tex:479-480`: `∫₀^Δ f_{±1}(x) dx` equals `Δ ± L Δ² / 4`, not `Δ ± L Δ² / 2`.

## Main declarations

- `Papers.arxiv_2110_06325.erratum_abc_m0_lower_bound`,
  `Papers.arxiv_2110_06325.erratum_abc_breaks_h1_bound`,
  `Papers.arxiv_2110_06325.erratum_abc_breaks_h0_bound`,
  `Papers.arxiv_2110_06325.erratum_abc_repair_epoch1_bound`: growth of `sctMinSupport` and
  resulting ABC sample-complexity lower bounds vs. the `c₀ ≥ max{28212, 2L}` repair.
- `Papers.arxiv_2110_06325.erratum_bounds_for_W_bar_counterexample`,
  `Papers.arxiv_2110_06325.erratum_bounds_for_W_bar_linear_lower`,
  `Papers.arxiv_2110_06325.erratum_real_log_arg_neg`,
  `Papers.arxiv_2110_06325.erratum_real_log_arg_repair`: MGF derivative and contour-log
  counterexamples and repairs.
- `Papers.arxiv_2110_06325.erratum_sample_ratio_ineq_counterexample`,
  `Papers.arxiv_2110_06325.erratum_sample_ratio_ineq_repair`: sample-ratio counterexamples
  and exact threshold characterization `2 m ≤ n²`.
- `Papers.arxiv_2110_06325.erratum_bumpDensity_integral_repair`,
  `Papers.arxiv_2110_06325.erratum_bumpDensity_integral_discrepancy`: exact bump-density
  half-interval integrals `Δ ± L Δ² / 4`.

## Source correspondence

- `continuous_distributions.tex` (line 53, `\label{thm:abc_samp_complexity}`) and `appendix.tex`
  (lines 42, 97, 176, 479--480) of `arXiv:2110.06325v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2110_06325

/-! ### Erratum 1: `m₀(ε, δ)` in the ABC Constant `c₀` -/

private lemma sctMinSupport_set_nonempty {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    {l : ℕ | 0 < l ∧
      1123 * (l : ℝ) ^ (1 / 4 : ℝ) *
        Real.exp (-0.25 * Real.sqrt (l : ℝ)) ≤ δ * ε ^ 2}.Nonempty := by
  have hde : 0 < δ * ε ^ 2 := by positivity
  let M : ℝ := max 1 (431232 / (δ * ε ^ 2))
  let l : ℕ := Nat.ceil (M ^ 2) + 1
  have hM1 : 1 ≤ M := le_max_left _ _
  have hl_ge_M2 : M ^ 2 ≤ l := le_trans (Nat.le_ceil _) (by norm_cast; omega)
  have hl_ge1 : (1 : ℝ) ≤ l := le_trans (by nlinarith) hl_ge_M2
  have hsqrt : M ≤ Real.sqrt l := Real.le_sqrt_of_sq_le hl_ge_M2
  have hsqrt_pos : 0 < Real.sqrt l := by linarith
  have hexp_lb : (0.25 * Real.sqrt l) ^ 3 / 6 ≤ Real.exp (0.25 * Real.sqrt l) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 0.25 * Real.sqrt l) 4
    have h4 : ∑ i ∈ Finset.range 4, (0.25 * Real.sqrt l) ^ i / (i.factorial : ℝ) =
        1 + 0.25 * Real.sqrt l + (0.25 * Real.sqrt l) ^ 2 / 2 +
          (0.25 * Real.sqrt l) ^ 3 / 6 := by simp [Finset.sum_range_succ, Nat.factorial]
    rw [h4] at hsum; nlinarith [sq_nonneg (0.25 * Real.sqrt l)]
  have hexp_inv : Real.exp (-0.25 * Real.sqrt l) ≤ 384 / ((l : ℝ) * Real.sqrt l) := by
    have hsq : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt (by linarith)
    have hcube : (0.25 * Real.sqrt l) ^ 3 / 6 = (l : ℝ) * Real.sqrt l / 384 := by
      calc (0.25 * Real.sqrt l) ^ 3 / 6 = (Real.sqrt l * Real.sqrt l) * Real.sqrt l / 384 := by ring
        _ = (l : ℝ) * Real.sqrt l / 384 := by rw [hsq]
    rw [show (-0.25 : ℝ) * Real.sqrt l = -(0.25 * Real.sqrt l) by ring, Real.exp_neg]
    exact (inv_anti₀ (by positivity : 0 < (l : ℝ) * Real.sqrt l / 384)
      (by linarith)).trans_eq (by ring)
  have hrpow : (l : ℝ) ^ (1 / 4 : ℝ) ≤ l :=
    (Real.rpow_le_rpow_of_exponent_le hl_ge1 (by norm_num)).trans_eq (Real.rpow_one _)
  have h1 := mul_le_mul (by linarith : 1123 * (l : ℝ) ^ (1 / 4 : ℝ) ≤ 1123 * l) hexp_inv
    (Real.exp_nonneg _) (by positivity)
  have h2 : 1123 * (l : ℝ) * (384 / ((l : ℝ) * Real.sqrt l)) = 431232 / Real.sqrt l := by
    field_simp; ring
  have h3 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 431232) (by linarith) hsqrt
  have h4 : 431232 / M ≤ δ * ε ^ 2 := by
    have hM2 : 431232 / (δ * ε ^ 2) ≤ M := le_max_right _ _
    rw [div_le_iff₀ (by linarith)]; rw [div_le_iff₀ hde] at hM2; linarith
  exact ⟨l, Nat.succ_pos _, by linarith⟩

/-- Lower bound `16 * (log (1123 / (δ * ε ^ 2))) ^ 2 ≤ sctMinSupport ε δ` whenever `δ * ε ^ 2 ≤ 1`.
In particular, setting `c₀ ≥ m₀(ε, δ)` forces `√c₀ = Ω(log(1 / (δ ε²)))` in the ABC test. -/
theorem erratum_abc_m0_lower_bound {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδε : δ * ε ^ 2 ≤ 1) :
    16 * (Real.log (1123 / (δ * ε ^ 2))) ^ 2 ≤ (sctMinSupport ε δ : ℝ) := by
  have hmem := Nat.sInf_mem (sctMinSupport_set_nonempty hε hδ)
  rw [← sctMinSupport_def] at hmem
  rcases hmem with ⟨hm_pos, hm_le⟩
  set m : ℕ := sctMinSupport ε δ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hrpow : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
  have hexp_pos : 0 < Real.exp (-0.25 * Real.sqrt m) := Real.exp_pos _
  have h1 : 1123 * Real.exp (-0.25 * Real.sqrt m) ≤ δ * ε ^ 2 := by
    have hmul : 1123 * Real.exp (-0.25 * Real.sqrt m) ≤
        1123 * (m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt m) := by nlinarith
    exact hmul.trans hm_le
  have hde_pos : 0 < δ * ε ^ 2 := by positivity
  have hexp_lb : 1123 / (δ * ε ^ 2) ≤ Real.exp (0.25 * Real.sqrt m) := by
    rw [show (-0.25 : ℝ) * Real.sqrt m = -(0.25 * Real.sqrt m) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
    exact (div_le_iff₀ hde_pos).mpr (by linarith)
  have hlog_le : Real.log (1123 / (δ * ε ^ 2)) ≤ 0.25 * Real.sqrt m := by
    calc Real.log (1123 / (δ * ε ^ 2)) ≤ Real.log (Real.exp (0.25 * Real.sqrt m)) :=
          Real.log_le_log (by positivity) hexp_lb
      _ = 0.25 * Real.sqrt m := Real.log_exp _
  have hlog_nn : 0 ≤ Real.log (1123 / (δ * ε ^ 2)) :=
    Real.log_nonneg ((one_le_div hde_pos).mpr (by linarith))
  have hsq : (Real.log (1123 / (δ * ε ^ 2))) ^ 2 ≤ (0.25 * Real.sqrt m) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_le 2
  rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
  linarith

private lemma abcEpochSamples_mono_of_pos {c₀ δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    abcEpochSamples c₀ δ k₁ ≤ abcEpochSamples c₀ δ k₂ := by
  rw [abcEpochSamples_def, abcEpochSamples_def]
  refine Nat.ceil_mono ?_
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk1
  · simp only [CharP.cast_eq_zero]
    have hlog_nn : 0 ≤ Real.log ((k₂ : ℝ) + 2 / δ) := by
      have h2δ : 2 ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by linarith)
      exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k₂])
    have hzero : Real.sqrt c₀ * (0 : ℝ) ^ 3 * Real.log (0 + 2 / δ) = 0 := by ring
    rw [hzero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 3)) hlog_nn
  · have harg1 : 1 ≤ (k₁ : ℝ) + 2 / δ := by
      have : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk1
      have : 0 < 2 / δ := by positivity
      linarith
    have hlog_le := Real.log_le_log (by linarith) (by gcongr : (k₁ : ℝ) + 2 / δ ≤ k₂ + 2 / δ)
    have hlog_nn := Real.log_nonneg harg1
    gcongr

private lemma integral_abcSampleCount_ge_epoch1 (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν]
    {c₀ ε δ : ℝ} (hε : 0 < ε) (hε576 : ε ^ 2 ≤ 576) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (abcEpochSamples c₀ δ 1 : ℝ) ≤ ∫ ω, (abcSampleCount c₀ ε δ ω : ℝ) ∂ν := by
  have hκ : 1 ≤ abcMaxEpoch ε := by
    rw [abcMaxEpoch_def, Nat.one_le_floor_iff]
    exact (one_le_div (sq_pos_of_pos hε)).mpr hε576
  have hpw_lb : ∀ ω : ℕ → ℝ,
      (abcEpochSamples c₀ δ 1 : ℝ) ≤ (abcSampleCount c₀ ε δ ω : ℝ) := fun ω ↦ by
    rw [abcSampleCount_def]
    split_ifs with hstop
    · have h1 : 1 ≤ abcStopEpoch c₀ ε δ ω := by
        rw [abcStopEpoch_def] at hstop ⊢
        exact one_le_firstRejectEpoch_of_le hstop
      exact_mod_cast abcEpochSamples_mono_of_pos hδ hδ1 h1
    · exact_mod_cast abcEpochSamples_mono_of_pos hδ hδ1 hκ
  have hpw_ub : ∀ ω : ℕ → ℝ,
      ‖(abcSampleCount c₀ ε δ ω : ℝ)‖ ≤ (abcEpochSamples c₀ δ (abcMaxEpoch ε) : ℝ) := fun ω ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), abcSampleCount_def]
    split_ifs with hstop
    · exact_mod_cast abcEpochSamples_mono_of_pos hδ hδ1 hstop
    · exact le_rfl
  have hint : Integrable (fun ω ↦ (abcSampleCount c₀ ε δ ω : ℝ)) ν :=
    Integrable.of_bound
      ((measurable_from_top.comp (measurable_abcSampleCount c₀ ε δ)).aestronglyMeasurable)
      (abcEpochSamples c₀ δ (abcMaxEpoch ε) : ℝ) (ae_of_all _ hpw_ub)
  calc (abcEpochSamples c₀ δ 1 : ℝ)
      = ∫ _ω, (abcEpochSamples c₀ δ 1 : ℝ) ∂ν := by
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    _ ≤ ∫ ω, (abcSampleCount c₀ ε δ ω : ℝ) ∂ν :=
        integral_mono (integrable_const _) hint hpw_lb

private lemma isUnitIntervalLipDensity_two_mul :
    IsUnitIntervalLipDensity 2 (fun x : ℝ ↦ 2 * x) := by
  rw [isUnitIntervalLipDensity_iff]
  refine ⟨lipschitzOnWith_iff_dist_le_mul.mpr fun x _ y _ ↦ ?_,
    fun x hx ↦ by linarith [hx.1], ?_⟩
  · rw [Real.dist_eq, Real.dist_eq, show 2 * x - 2 * y = 2 * (x - y) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  · rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := fun x ↦ by
      simpa using hasDerivAt_pow 2 x
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)

private lemma tvDist_two_mul_uniform :
    tvDist (densityMeasureOnUnit (fun x : ℝ ↦ 2 * x)) continuousUniformMeasure = 1 / 2 := by
  rw [tvDist_densityMeasureOnUnit_uniform isUnitIntervalLipDensity_two_mul,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ |2 * x - 1|) volume 0 (1 / 2) :=
    (by fun_prop : Continuous fun x : ℝ ↦ |2 * x - 1|).intervalIntegrable 0 (1 / 2)
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ |2 * x - 1|) volume (1 / 2) 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ |2 * x - 1|).intervalIntegrable (1 / 2) 1
  have hleft : ∫ x in (0 : ℝ)..(1 / 2), |2 * x - 1| = 1 / 4 := by
    have hcongr : ∫ x in (0 : ℝ)..(1 / 2), |2 * x - 1| = ∫ x in (0 : ℝ)..(1 / 2), (1 - 2 * x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le (by norm_num)] at hx
        rw [abs_of_nonpos (by linarith [hx.2])]; ring
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * x) x := fun x ↦ by
      simpa using (hasDerivAt_id' x).fun_sub (hasDerivAt_pow 2 x)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2))]
    norm_num
  have hright : ∫ x in (1 / 2 : ℝ)..1, |2 * x - 1| = 1 / 4 := by
    have hcongr : ∫ x in (1 / 2 : ℝ)..1, |2 * x - 1| = ∫ x in (1 / 2 : ℝ)..1, (2 * x - 1) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le (by norm_num)] at hx
        exact abs_of_nonneg (by linarith [hx.1])
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 - t) (2 * x - 1) x := fun x ↦ by
      simpa using (hasDerivAt_pow 2 x).fun_sub (hasDerivAt_id' x)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (Continuous.intervalIntegrable (by fun_prop) (1 / 2) 1)]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hleft, hright]
  norm_num

/-- Alternative-hypothesis (`H₁`) sample-complexity counterexample for the ABC test when
`c₀ ≥ max{28212, m₀(ε, δ), 2L}`: with `L = 2`, `f(x) = 2x` (`γ = 1/2`), and `δ = 1/2`, the
expected sample count exceeds `C · γ⁻⁶ log(1/γ + 1/δ)` for any `C > 0` as `ε → 0⁺`. -/
theorem erratum_abc_breaks_h1_bound (C : ℝ) (hC : 0 < C) :
    let f : ℝ → ℝ := fun x ↦ 2 * x
    let μ : Measure ℝ := densityMeasureOnUnit f
    IsUnitIntervalLipDensity 2 f ∧
      tvDist μ continuousUniformMeasure = 1 / 2 ∧
      ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 4),
        μ ∈ continuousAltSet 2 ε ∧
        ∀ c₀ : ℝ,
          max 28212 (max (sctMinSupport ε (1 / 2) : ℝ) (2 * (2 : ℝ))) ≤ c₀ →
          C * (1 / 2 : ℝ) ^ (-6 : ℝ) * Real.log ((1 / 2 : ℝ)⁻¹ + (1 / 2 : ℝ)⁻¹) <
            ∫ ω, (abcSampleCount c₀ ε (1 / 2) ω : ℝ) ∂(continuousStreamMeasure μ) := by
  dsimp only
  have hf := isUnitIntervalLipDensity_two_mul
  have htv := tvDist_two_mul_uniform
  have _ : IsProbabilityMeasure (densityMeasureOnUnit (fun x : ℝ ↦ 2 * x)) :=
    isProbabilityMeasure_densityMeasureOnUnit hf
  refine ⟨hf, htv, ?_⟩
  let B : ℝ := C * (1 / 2 : ℝ) ^ (-6 : ℝ) * Real.log ((1 / 2 : ℝ)⁻¹ + (1 / 2 : ℝ)⁻¹)
  have hB_pos : 0 < B := by
    have hlog4 : 0 < Real.log ((1 / 2 : ℝ)⁻¹ + (1 / 2 : ℝ)⁻¹) := Real.log_pos (by norm_num)
    positivity
  let M : ℝ := B + 1
  let ε : ℝ := Real.exp (-M) / 8
  have hM1 : 1 ≤ M := by linarith
  have hexp_lt1 : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε_quarter : ε < 1 / 4 := by dsimp [ε]; linarith
  have hmem : densityMeasureOnUnit (fun x : ℝ ↦ 2 * x) ∈ continuousAltSet 2 ε := by
    rw [mem_continuousAltSet_iff]
    exact ⟨⟨fun x ↦ 2 * x, hf, rfl⟩, by rw [htv]; linarith⟩
  refine ⟨ε, ⟨hε0, hε_quarter⟩, hmem, fun c₀ hc₀ ↦ ?_⟩
  have hm0_le : (sctMinSupport ε (1 / 2) : ℝ) ≤ c₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hc₀)
  have hde : (1 / 2 : ℝ) * ε ^ 2 ≤ 1 := by nlinarith
  have hm0_lb := erratum_abc_m0_lower_bound hε0 (by norm_num : (0 : ℝ) < 1 / 2) hde
  have hlog_lb : 2 * M ≤ Real.log (1123 / ((1 / 2 : ℝ) * ε ^ 2)) := by
    have hε_sq : ε ^ 2 = Real.exp (-2 * M) / 64 := by
      dsimp [ε]; rw [div_pow, ← Real.exp_nat_mul]; norm_num
    have hratio : Real.exp (2 * M) ≤ 1123 / ((1 / 2 : ℝ) * ε ^ 2) := by
      rw [hε_sq, show 1123 / ((1 / 2 : ℝ) * (Real.exp (-2 * M) / 64)) =
        143744 * Real.exp (2 * M) by
          rw [show (-2 * M) = -(2 * M) by ring, Real.exp_neg]; field_simp; norm_num]
      linarith [Real.exp_pos (2 * M)]
    calc 2 * M = Real.log (Real.exp (2 * M)) := (Real.log_exp _).symm
      _ ≤ Real.log (1123 / ((1 / 2 : ℝ) * ε ^ 2)) := Real.log_le_log (Real.exp_pos _) hratio
  have hsqrt_lb : 8 * M ≤ Real.sqrt c₀ := by
    have hsq : (8 * M) ^ 2 ≤ c₀ := by nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  have hlog5 : 1 ≤ Real.log ((1 : ℝ) + 2 / (1 / 2 : ℝ)) := by
    have h5 : Real.exp 1 ≤ (1 : ℝ) + 2 / (1 / 2 : ℝ) :=
      Real.exp_one_lt_three.le.trans (by norm_num)
    simpa using Real.log_le_log (Real.exp_pos 1) h5
  have hn1_lb : 8 * M ≤ (abcEpochSamples c₀ (1 / 2) 1 : ℝ) := by
    rw [abcEpochSamples_def]
    simp only [Nat.cast_one, one_pow, mul_one]
    have hprod : 8 * M ≤ Real.sqrt c₀ * Real.log ((1 : ℝ) + 2 / (1 / 2 : ℝ)) := by nlinarith
    exact hprod.trans (Nat.le_ceil _)
  have hB_lt : B < 8 * M := by dsimp [M]; linarith
  have hint_lb := integral_abcSampleCount_ge_epoch1
    (continuousStreamMeasure (densityMeasureOnUnit (fun x : ℝ ↦ 2 * x)))
    (c₀ := c₀) hε0 (by nlinarith) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  exact lt_of_lt_of_le (lt_of_lt_of_le hB_lt hn1_lb) hint_lb

/-- Null-hypothesis (`H₀`) sample-complexity counterexample for the ABC test when
`c₀ ≥ max{28212, m₀(ε, δ), 2L}`: with `L = 2` and `ε = 1/2`, the expected sample count under
the uniform null grows at least as `Ω((log(1/δ))²)` and exceeds `C · ε⁻⁶ log(1/ε + 1/δ)` for
any `C > 0` as `δ → 0⁺`. -/
theorem erratum_abc_breaks_h0_bound (C : ℝ) (hC : 0 < C) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ c₀ : ℝ,
        max 28212 (max (sctMinSupport (1 / 2) δ : ℝ) (2 * (2 : ℝ))) ≤ c₀ →
        C * (1 / 2 : ℝ) ^ (-6 : ℝ) * Real.log (2 + 1 / δ) <
          ∫ ω, (abcSampleCount c₀ (1 / 2) δ ω : ℝ) ∂
            (continuousStreamMeasure continuousUniformMeasure) := by
  let M : ℝ := 32 * C + 2
  let δ : ℝ := Real.exp (-M)
  have hM2 : 2 ≤ M := by dsimp [M]; linarith
  have hMC : 32 * C + 1 ≤ M := by dsimp [M]; linarith
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ_half : δ < 1 / 2 := by
    have hexp2 : (2 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hle : Real.exp 2 ≤ Real.exp M := Real.exp_le_exp.mpr hM2
    rw [show δ = (Real.exp M)⁻¹ from Real.exp_neg M, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  refine ⟨δ, ⟨hδ0, hδ_half⟩, fun c₀ hc₀ ↦ ?_⟩
  have hm0_le : (sctMinSupport (1 / 2) δ : ℝ) ≤ c₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hc₀)
  have hde : δ * (1 / 2 : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hm0_lb := erratum_abc_m0_lower_bound (by norm_num : (0 : ℝ) < 1 / 2) hδ0 hde
  have hinv_δ : 1 / δ = Real.exp M := by
    dsimp [δ]; rw [one_div, Real.exp_neg, inv_inv]
  have hlog1 : M ≤ Real.log (1123 / (δ * (1 / 2 : ℝ) ^ 2)) := by
    have hratio : Real.exp M ≤ 1123 / (δ * (1 / 2 : ℝ) ^ 2) := by
      rw [show 1123 / (δ * (1 / 2 : ℝ) ^ 2) = 4492 * (1 / δ) by ring, hinv_δ]
      linarith [Real.exp_pos M]
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log (1123 / (δ * (1 / 2 : ℝ) ^ 2)) := Real.log_le_log (Real.exp_pos M) hratio
  have hsqrt_lb : 4 * M ≤ Real.sqrt c₀ := by
    have hsq : (4 * M) ^ 2 ≤ c₀ := by nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  have hlog2 : M ≤ Real.log ((1 : ℝ) + 2 / δ) := by
    have hle : Real.exp M ≤ (1 : ℝ) + 2 / δ := by
      rw [show 2 / δ = 2 * (1 / δ) by ring, hinv_δ]
      linarith [Real.exp_pos M]
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log ((1 : ℝ) + 2 / δ) := Real.log_le_log (Real.exp_pos M) hle
  have hn1_lb : 4 * M ^ 2 ≤ (abcEpochSamples c₀ δ 1 : ℝ) := by
    rw [abcEpochSamples_def]
    simp only [Nat.cast_one, one_pow, mul_one]
    have hprod : 4 * M ^ 2 ≤ Real.sqrt c₀ * Real.log ((1 : ℝ) + 2 / δ) := by
      have hmul := mul_le_mul hsqrt_lb hlog2 (by linarith) (by positivity)
      linarith
    exact hprod.trans (Nat.le_ceil _)
  have hrhs_ub : C * (1 / 2 : ℝ) ^ (-6 : ℝ) * Real.log (2 + 1 / δ) ≤ 128 * C * M := by
    have hrpow : (1 / 2 : ℝ) ^ (-6 : ℝ) = 64 := by
      rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    have h2e : 2 + 1 / δ ≤ Real.exp (M + 1) := by
      have h2exp : (2 : ℝ) ≤ Real.exp M := (Real.exp_one_gt_two.le).trans
        (Real.exp_le_exp.mpr (by linarith))
      have h2e1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
      rw [hinv_δ, Real.exp_add M 1]
      nlinarith [Real.exp_pos M]
    have hlog_ub : Real.log (2 + 1 / δ) ≤ 2 * M := by
      have h1 : Real.log (2 + 1 / δ) ≤ M + 1 :=
        (Real.log_le_log (by positivity) h2e).trans_eq (Real.log_exp _)
      linarith
    rw [hrpow]
    nlinarith
  have hlt : 128 * C * M < 4 * M ^ 2 := by nlinarith
  have hint_lb := integral_abcSampleCount_ge_epoch1
    (continuousStreamMeasure continuousUniformMeasure)
    (c₀ := c₀) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hδ0 (by linarith)
  linarith

/-- Sharp repair for the ABC constant choice: omitting `m₀(ε, δ)` and setting
`c₀ = max{28212, 2L}` keeps the epoch-1 sample count `abcEpochSamples c₀ δ 1` at `O_L(log(1/δ))`,
independent of `ε`. -/
theorem erratum_abc_repair_epoch1_bound {L : ℝ≥0} {δ : ℝ} (hδ0 : 0 < δ) :
    let c₀ : ℝ := max 28212 (2 * (L : ℝ))
    (abcEpochSamples c₀ δ 1 : ℝ) ≤
      1 + Real.sqrt (max 28212 (2 * (L : ℝ))) * Real.log (1 + 2 / δ) := by
  dsimp only
  rw [abcEpochSamples_def]
  simp only [Nat.cast_one, one_pow, mul_one]
  have hlog_nn : 0 ≤ Real.log ((1 : ℝ) + 2 / δ) := by
    have : 0 < 2 / δ := by positivity
    exact Real.log_nonneg (by linarith)
  have hceil := (Nat.ceil_lt_add_one
    (a := Real.sqrt (max 28212 (2 * (L : ℝ))) * Real.log ((1 : ℝ) + 2 / δ))
    (mul_nonneg (Real.sqrt_nonneg _) hlog_nn)).le
  linarith

/-! ### Erratum 2: `appendix.tex:42` (`eqn:bounds_for_W_bar`) and `appendix.tex:97` -/

/-- Counterexample to the cubic MGF lower bound: at `θ = -0.4` and `u = 0.1`, the rational
derivative term is strictly smaller than the cubic polynomial using
`l(θ) = (6 e^{3θ} - 9 e^θ + 3) / 6`. -/
theorem erratum_bounds_for_W_bar_counterexample :
    let θ : ℝ := -0.4
    let u : ℝ := 0.1
    let l : ℝ := (6 * Real.exp (3 * θ) - 9 * Real.exp θ + 3) / 6
    u * (Real.exp θ - 1 + Real.exp u) / (u * (Real.exp θ - 1) + Real.exp u) <
      u * Real.exp θ + u ^ 2 * (1 - Real.exp (2 * θ)) + l * u ^ 3 := by
  dsimp only
  set b : ℝ := Real.exp (0.1 : ℝ)
  have hb_eq : Real.exp (1 / 10 : ℝ) = b := by dsimp [b]; norm_num
  have hb_err := Real.exp_bound (x := (1 / 10 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 5, (1 / 10 : ℝ) ^ m / (m.factorial : ℝ) =
      1 + 0.1 + 0.1 ^ 2 / 2 + 0.1 ^ 3 / 6 + 0.1 ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [hsum, hb_eq] at hb_err
  norm_num [Nat.factorial] at hb_err
  have hb_lo : (1.1051707 : ℝ) ≤ b := by linarith [(abs_le.mp hb_err).1]
  have hb_hi : b ≤ (1.1051711 : ℝ) := by linarith [(abs_le.mp hb_err).2]
  have hb_nn : 0 ≤ b := (Real.exp_pos _).le
  have ha_eq : Real.exp (0.4 : ℝ) = b ^ 4 := by
    dsimp [b]; rw [← Real.exp_nat_mul]; norm_num
  have he1 : Real.exp (-0.4 : ℝ) = (b ^ 4)⁻¹ := by
    rw [show (-0.4 : ℝ) = -(0.4 : ℝ) by norm_num, Real.exp_neg, ha_eq]
  have he2 : Real.exp (2 * (-0.4 : ℝ)) = (b ^ 4)⁻¹ ^ 2 := by
    rw [show 2 * (-0.4 : ℝ) = (2 : ℕ) * (-0.4 : ℝ) by norm_num, Real.exp_nat_mul, he1]
  have he3 : Real.exp (3 * (-0.4 : ℝ)) = (b ^ 4)⁻¹ ^ 3 := by
    rw [show 3 * (-0.4 : ℝ) = (3 : ℕ) * (-0.4 : ℝ) by norm_num, Real.exp_nat_mul, he1]
  have ha_lo : (1.1051707 : ℝ) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by norm_num) hb_lo 4
  have ha_hi : b ^ 4 ≤ (1.1051711 : ℝ) ^ 4 := pow_le_pow_left₀ hb_nn hb_hi 4
  have he1_lo : (1.1051711 ^ 4 : ℝ)⁻¹ ≤ (b ^ 4)⁻¹ := inv_anti₀ (by positivity) ha_hi
  have he1_hi : (b ^ 4)⁻¹ ≤ (1.1051707 ^ 4 : ℝ)⁻¹ := inv_anti₀ (by positivity) ha_lo
  have he2_hi : (b ^ 4)⁻¹ ^ 2 ≤ ((1.1051707 ^ 4 : ℝ)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (by positivity) he1_hi 2
  have he3_lo : ((1.1051711 ^ 4 : ℝ)⁻¹) ^ 3 ≤ (b ^ 4)⁻¹ ^ 3 :=
    pow_le_pow_left₀ (by positivity) he1_lo 3
  have hden_lb : (0.1 : ℝ) * ((1.1051711 ^ 4 : ℝ)⁻¹ - 1) + 1.1051707 ≤
      (0.1 : ℝ) * ((b ^ 4)⁻¹ - 1) + b := by linarith
  have hnum_ub : (0.1 : ℝ) * ((b ^ 4)⁻¹ - 1 + b) ≤
      (0.1 : ℝ) * ((1.1051707 ^ 4 : ℝ)⁻¹ - 1 + 1.1051711) := by linarith
  have hlhs_ub : (0.1 : ℝ) * ((b ^ 4)⁻¹ - 1 + b) / ((0.1 : ℝ) * ((b ^ 4)⁻¹ - 1) + b) ≤
      (0.1 : ℝ) * ((1.1051707 ^ 4 : ℝ)⁻¹ - 1 + 1.1051711) /
        ((0.1 : ℝ) * ((1.1051711 ^ 4 : ℝ)⁻¹ - 1) + 1.1051707) :=
    div_le_div₀ (by norm_num) hnum_ub (by norm_num) hden_lb
  have hrhs_lb : (0.1 : ℝ) * (1.1051711 ^ 4 : ℝ)⁻¹ +
        (0.1 : ℝ) ^ 2 * (1 - ((1.1051707 ^ 4 : ℝ)⁻¹) ^ 2) +
        (6 * ((1.1051711 ^ 4 : ℝ)⁻¹) ^ 3 - 9 * (1.1051707 ^ 4 : ℝ)⁻¹ + 3) / 6 * (0.1 : ℝ) ^ 3 ≤
      (0.1 : ℝ) * (b ^ 4)⁻¹ + (0.1 : ℝ) ^ 2 * (1 - (b ^ 4)⁻¹ ^ 2) +
        (6 * (b ^ 4)⁻¹ ^ 3 - 9 * (b ^ 4)⁻¹ + 3) / 6 * (0.1 : ℝ) ^ 3 := by linarith
  have hgap : (0.1 : ℝ) * ((1.1051707 ^ 4 : ℝ)⁻¹ - 1 + 1.1051711) /
        ((0.1 : ℝ) * ((1.1051711 ^ 4 : ℝ)⁻¹ - 1) + 1.1051707) <
      (0.1 : ℝ) * (1.1051711 ^ 4 : ℝ)⁻¹ +
        (0.1 : ℝ) ^ 2 * (1 - ((1.1051707 ^ 4 : ℝ)⁻¹) ^ 2) +
        (6 * ((1.1051711 ^ 4 : ℝ)⁻¹) ^ 3 - 9 * (1.1051707 ^ 4 : ℝ)⁻¹ + 3) / 6 * (0.1 : ℝ) ^ 3 := by
    norm_num
  rw [he1, he2, he3]
  linarith

/-- Sharp linear lower bound on the rational MGF derivative term for all `θ ≤ 0` and `u ≥ 0`:
the expression is always bounded below by `u * Real.exp θ`. -/
theorem erratum_bounds_for_W_bar_linear_lower {θ u : ℝ} (hθ : θ ≤ 0) (hu : 0 ≤ u) :
    u * Real.exp θ ≤
      u * (Real.exp θ - 1 + Real.exp u) / (u * (Real.exp θ - 1) + Real.exp u) := by
  have hden_ge1 : 1 ≤ u * (Real.exp θ - 1) + Real.exp u := by
    have hexp_u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hmul : 0 ≤ u * Real.exp θ := mul_nonneg hu (Real.exp_pos θ).le
    linarith
  rw [le_div_iff₀ (by linarith)]
  have hdiff : u * (Real.exp θ - 1 + Real.exp u) -
      u * Real.exp θ * (u * (Real.exp θ - 1) + Real.exp u) =
      u * (1 - Real.exp θ) * (Real.exp u - 1 + u * Real.exp θ) := by ring
  have h1 : 0 ≤ 1 - Real.exp θ := sub_nonneg.mpr (Real.exp_le_one_iff.mpr hθ)
  have h2 : 0 ≤ Real.exp u - 1 + u * Real.exp θ := by
    linarith [Real.add_one_le_exp u, mul_nonneg hu (Real.exp_pos θ).le]
  have hprod : 0 ≤ u * (1 - Real.exp θ) * (Real.exp u - 1 + u * Real.exp θ) :=
    mul_nonneg (mul_nonneg hu h1) h2
  linarith

/-- Counterexample showing that `1 + u e^{-u cos ψ} (e^θ - 1)` inside `Real.log` becomes strictly
negative at `θ = -0.4`, `u = 4`, and `ψ = π / 2`. -/
theorem erratum_real_log_arg_neg :
    let θ : ℝ := -0.4
    let u : ℝ := 4
    let ψ : ℝ := Real.pi / 2
    1 + u * Real.exp (-u * Real.cos ψ) * (Real.exp θ - 1) < 0 := by
  dsimp only
  rw [Real.cos_pi_div_two, mul_zero, Real.exp_zero, mul_one]
  have hexp04 : (1.4 : ℝ) ≤ Real.exp 0.4 := by linarith [Real.add_one_le_exp (0.4 : ℝ)]
  have hexp_neg04 : Real.exp (-0.4 : ℝ) ≤ 5 / 7 := by
    rw [show (-0.4 : ℝ) = -(0.4 : ℝ) by norm_num, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hexp04).trans_eq (by norm_num)
  linarith

/-- Sharp positivity repair for the contour logarithm argument: replacing `(Real.exp θ - 1)` by
`|Real.exp θ - 1|` keeps `1 + u e^{-u cos ψ} |e^θ - 1| ≥ 1` for all `u ≥ 0`, `θ`, and `ψ`. -/
theorem erratum_real_log_arg_repair {θ u ψ : ℝ} (hu : 0 ≤ u) :
    1 ≤ 1 + u * Real.exp (-u * Real.cos ψ) * |Real.exp θ - 1| := by
  have hnn : 0 ≤ u * Real.exp (-u * Real.cos ψ) * |Real.exp θ - 1| := by positivity
  linarith

/-! ### Erratum 3: Sample-Ratio Inequality (`appendix.tex:176`) -/

/-- Counterexample to the sample-ratio inequality `n / m + n³ / (2 m²) ≤ n³ / m²` when
`√m ≤ n < √(2 m)`, shown at `(n = 11, m = 100)` and at the SCT epoch-1 parameters
`(m = 10000, δ = 0.99)`. -/
theorem erratum_sample_ratio_ineq_counterexample :
    (Real.sqrt (100 : ℝ) ≤ (11 : ℝ) ∧
      ((11 : ℝ) ^ 3 / (100 : ℝ) ^ 2 <
        (11 : ℝ) / (100 : ℝ) + (11 : ℝ) ^ 3 / (2 * (100 : ℝ) ^ 2))) ∧
    (let n₁ := sctEpochSamples 10000 0.99 1
     Real.sqrt (10000 : ℝ) ≤ (n₁ : ℝ) ∧
       (n₁ : ℝ) ^ 3 / (10000 : ℝ) ^ 2 <
         (n₁ : ℝ) / (10000 : ℝ) + (n₁ : ℝ) ^ 3 / (2 * (10000 : ℝ) ^ 2)) := by
  refine ⟨⟨?_, by norm_num⟩, ?_⟩
  · rw [Real.sqrt_le_iff]; norm_num
  · dsimp only
    set n₁ : ℕ := sctEpochSamples 10000 0.99 1
    have harg_gt3 : (3 : ℝ) < (1 : ℝ) + 2 / 0.99 := by norm_num
    have hlog_gt1 : (1 : ℝ) < Real.log ((1 : ℝ) + 2 / 0.99) :=
      ((Real.lt_log_iff_exp_lt (by positivity)).mpr Real.exp_one_lt_three).trans
        (Real.log_lt_log (by norm_num) harg_gt3)
    have hlog_lt : Real.log ((1 : ℝ) + 2 / 0.99) ≤ 1.8 := by
      have hexp18 : (1 : ℝ) + 2 / 0.99 ≤ Real.exp 1.8 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.8) 3
        have h3 : ∑ i ∈ Finset.range 3, (1.8 : ℝ) ^ i / (i.factorial : ℝ) =
            1 + 1.8 + 1.8 ^ 2 / 2 := by simp [Finset.sum_range_succ, Nat.factorial]
        rw [h3] at hsum
        linarith
      exact (Real.log_le_log (by norm_num) hexp18).trans_eq (Real.log_exp _)
    have hsqrt_lb : Real.sqrt 10000 ≤ Real.sqrt (10000 * Real.log ((1 : ℝ) + 2 / 0.99)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hn1_lb : Real.sqrt 10000 ≤ (n₁ : ℝ) := by
      dsimp [n₁]; rw [sctEpochSamples_def]
      simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
      exact hsqrt_lb.trans (Nat.le_ceil _)
    have hn1_ub : (n₁ : ℝ) ≤ 135 := by
      have hprod_ub : Real.sqrt (10000 * Real.log ((1 : ℝ) + 2 / 0.99)) ≤ 135 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by nlinarith⟩
      have hceil_le : n₁ ≤ 135 := by
        dsimp [n₁]; rw [sctEpochSamples_def]
        simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
        exact Nat.ceil_le.mpr (by exact_mod_cast hprod_ub)
      exact_mod_cast hceil_le
    have hn1_ge100 : (100 : ℝ) ≤ (n₁ : ℝ) := by
      have h100 : (100 : ℝ) ≤ Real.sqrt 10000 := by
        rw [Real.le_sqrt' (by norm_num)]; norm_num
      linarith
    refine ⟨hn1_lb, ?_⟩
    have hgap : 0 < (n₁ : ℝ) * (2 * 10000 - (n₁ : ℝ) ^ 2) := by nlinarith
    have hident : (n₁ : ℝ) / 10000 + (n₁ : ℝ) ^ 3 / (2 * 10000 ^ 2) - (n₁ : ℝ) ^ 3 / 10000 ^ 2 =
        (n₁ : ℝ) * (2 * 10000 - (n₁ : ℝ) ^ 2) / (2 * 10000 ^ 2) := by ring
    linarith [div_pos hgap (by norm_num : (0 : ℝ) < 2 * 10000 ^ 2)]

/-- Sharp characterization and repair of the sample-ratio inequality:
`n / m + n³ / (2 m²) ≤ n³ / m²` holds iff `2 m ≤ n²`, while `√m ≤ n` implies
`n / m + n³ / (2 m²) ≤ (3 / 2) * (n³ / m²)`. -/
theorem erratum_sample_ratio_ineq_repair {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n) :
    ((n : ℝ) / m + (n : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) ≤ (n : ℝ) ^ 3 / (m : ℝ) ^ 2 ↔
      2 * (m : ℝ) ≤ (n : ℝ) ^ 2) ∧
    (Real.sqrt (m : ℝ) ≤ (n : ℝ) →
      (n : ℝ) / m + (n : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) ≤
        (3 / 2 : ℝ) * ((n : ℝ) ^ 3 / (m : ℝ) ^ 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨?_, fun hsqrt ↦ ?_⟩
  · have hdiff : (n : ℝ) ^ 3 / (m : ℝ) ^ 2 - ((n : ℝ) / m + (n : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) =
        (n : ℝ) * ((n : ℝ) ^ 2 - 2 * m) / (2 * (m : ℝ) ^ 2) := by field_simp; ring
    constructor
    · intro hle
      have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 2 * m) / (2 * (m : ℝ) ^ 2) := by linarith
      have hmul : 0 ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 2 * m) :=
        (div_nonneg_iff.mp hnn).elim (fun h ↦ h.1)
          (fun h ↦ by linarith [show (0 : ℝ) < 2 * (m : ℝ) ^ 2 by positivity])
      nlinarith
    · intro h2m
      have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 2 * m) / (2 * (m : ℝ) ^ 2) :=
        div_nonneg (mul_nonneg hn_pos.le (sub_nonneg.mpr h2m)) (by positivity)
      linarith
  · have hmn : (m : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      rwa [Real.sq_sqrt hm_pos.le] at h1
    have hdiff : (3 / 2 : ℝ) * ((n : ℝ) ^ 3 / (m : ℝ) ^ 2) -
        ((n : ℝ) / m + (n : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) =
        (n : ℝ) * ((n : ℝ) ^ 2 - m) / (m : ℝ) ^ 2 := by field_simp; ring
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) ^ 2 - m) / (m : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg hn_pos.le (sub_nonneg.mpr hmn)) (by positivity)
    linarith

/-! ### Erratum 4: Normalization of `bumpDensity` (`appendix.tex:479-480`) -/

/-- Exact evaluation and sharp repair of the bump-density half-interval integral: for all `L > 0`
and `Δ > 0`, `∫ x in 0..Δ, bumpDensity L Δ (±1) x = Δ ± L Δ² / 4`, which strictly differs from
`Δ ± L Δ² / 2`. -/
theorem erratum_bumpDensity_integral_repair {L Δ : ℝ} (hL : 0 < L) (hΔ : 0 < Δ) :
    ∫ x in (0 : ℝ)..Δ, bumpDensity L Δ 1 x = Δ + L * Δ ^ 2 / 4 ∧
      ∫ x in (0 : ℝ)..Δ, bumpDensity L Δ 1 x ≠ Δ + L * Δ ^ 2 / 2 ∧
      ∫ x in (0 : ℝ)..Δ, bumpDensity L Δ (-1) x = Δ - L * Δ ^ 2 / 4 ∧
      ∫ x in (0 : ℝ)..Δ, bumpDensity L Δ (-1) x ≠ Δ - L * Δ ^ 2 / 2 := by
  have h1 := integral_bumpDensity_one (L := L) hΔ
  have h2 := integral_bumpDensity_neg_one (L := L) hΔ
  have hpos : 0 < L * Δ ^ 2 := by positivity
  refine ⟨h1, ?_, h2, ?_⟩ <;> intro heq <;> linarith

/-- Explicit bump-density integral discrepancy witness at `L = 1` and `Δ = 0.5`. -/
theorem erratum_bumpDensity_integral_discrepancy :
    let L : ℝ := 1
    let Δ : ℝ := 0.5
    ∫ x in (0 : ℝ)..Δ, bumpDensity L Δ 1 x = Δ + L * Δ ^ 2 / 4 ∧
      ∫ x in (0 : ℝ)..Δ, bumpDensity L Δ 1 x ≠ Δ + L * Δ ^ 2 / 2 ∧
      ∫ x in (0 : ℝ)..Δ, bumpDensity L Δ (-1) x = Δ - L * Δ ^ 2 / 4 ∧
      ∫ x in (0 : ℝ)..Δ, bumpDensity L Δ (-1) x ≠ Δ - L * Δ ^ 2 / 2 :=
  erratum_bumpDensity_integral_repair (by norm_num) (by norm_num)

end Papers.arxiv_2110_06325
