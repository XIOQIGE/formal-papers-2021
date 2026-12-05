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
public import Papers.arxiv_2110_06325.CoincidenceMGF
public import Papers.arxiv_2110_06325.CalculusBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sequential Coincidence Test (SCT) Sample Complexity

Proof of Theorem 1 (`\label{thm:sct_samp_complexity}`) for the Sequential Coincidence Test
(Algorithm 1) on finite discrete distributions over `Fin m` from S. Salgia, Q. Zhao, and L. Tong,
"As Easy as ABC: Adaptive Binning Coincidence Test for Uniformity Testing" (`arXiv:2110.06325v1`).

## Main declarations

- `Papers.arxiv_2110_06325.sct_epoch_false_alarm_le`: epoch-wise null (`H₀`) rejection tail
  bound via the saddle-point MGF bound and clamped quadratic optimization.
- `Papers.arxiv_2110_06325.sct_epoch_miss_detection_le`: epoch-wise alternative (`H₁`)
  miss-detection tail bound for `k ≥ 108 / γ²`.
- `Papers.arxiv_2110_06325.sct_false_alarm_le`,
  `Papers.arxiv_2110_06325.sct_miss_detection_le`: total Type I and Type II error probability
  bounds (`≤ δ`).
- `Papers.arxiv_2110_06325.sct_expected_samples_h0`,
  `Papers.arxiv_2110_06325.sct_expected_samples_h1`: expected sample-complexity bounds under
  `H₀` (`O(√m ε⁻² √log(1/ε + 1/δ))`) and `H₁` (`O(√m γ⁻² √log(1/γ + 1/δ))`).
- `Papers.arxiv_2110_06325.sct_sample_complexity_explicit`,
  `Papers.arxiv_2110_06325.sct_sample_complexity`: Theorem 1 (`\label{thm:sct_samp_complexity}`).

## Source correspondence

- `discrete_distributions.tex` (`\label{thm:sct_samp_complexity}`, `\label{alg:SCT}`) and
  `appendix.tex` (lines 146--359) of `arXiv:2110.06325v1`.
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2110_06325

/-! ### Private Elementary Numerical and Tail-Sum Helpers -/

private lemma exp_point_four_lt : Real.exp 0.4 < 1.5 := by
  have h := Real.exp_lt_two_add_div_two_sub (x := (0.4 : ℝ)) (by norm_num) (by norm_num)
  linarith [show ((2 + (0.4 : ℝ)) / (2 - 0.4) = 1.5) by norm_num]

private lemma exp_one_twelfth_le : Real.exp (1 / 12 : ℝ) ≤ 12 / 11 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := (1 / 12 : ℝ)) (by norm_num) (by norm_num)
  linarith [show (1 : ℝ) / (1 - 1 / 12) = 12 / 11 by norm_num]

private lemma log_add_two_div_gt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ}
    (hk : 1 ≤ k) : (1 : ℝ) < Real.log ((k : ℝ) + 2 / δ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2δ : 2 < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hlog3 : (1 : ℝ) < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
  exact hlog3.trans (Real.log_lt_log (by norm_num) (by linarith))

private lemma sqrt_pi_div_two_le : Real.sqrt (Real.pi / 2) ≤ 1.26 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  linarith [Real.pi_lt_d2]

private lemma log_div_add_two_div_le {x δ : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (112 / x ^ 2 + 2 / δ) ≤ 14.5 * Real.log (1 / x + 1 / δ) := by
  have hx_inv : (1 / 2 : ℝ) ≤ 1 / x := one_div_le_one_div_of_le hx0 hx2
  have hδ_inv : 1 < 1 / δ := one_lt_one_div hδ0 hδ1
  have hsum_ge : (1.5 : ℝ) ≤ 1 / x + 1 / δ := by linarith
  have hlog_lb : (0.4 : ℝ) < Real.log (1 / x + 1 / δ) :=
    ((Real.lt_log_iff_exp_lt (by norm_num)).mpr exp_point_four_lt).trans_le
      (Real.log_le_log (by norm_num) hsum_ge)
  have h1 : 2 / δ ≤ 112 / δ ^ 2 := by
    rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
    nlinarith
  have harg_le : 112 / x ^ 2 + 2 / δ ≤ 112 * (1 / x + 1 / δ) ^ 2 := by
    have h2 : 112 / x ^ 2 + 112 / δ ^ 2 = 112 * ((1 / x) ^ 2 + (1 / δ) ^ 2) := by ring
    have h3 : (1 / x) ^ 2 + (1 / δ) ^ 2 ≤ (1 / x + 1 / δ) ^ 2 := by
      have hx_nn : 0 ≤ 1 / x := by positivity
      have hδ_nn : 0 ≤ 1 / δ := by positivity
      nlinarith
    linarith
  have hexp5 : (112 : ℝ) < Real.exp 5 := by
    have h1' : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ h1' (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hlog112 : Real.log 112 < 5 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp5
  have hlog_ub : Real.log (112 / x ^ 2 + 2 / δ) ≤
      Real.log 112 + 2 * Real.log (1 / x + 1 / δ) := by
    calc Real.log (112 / x ^ 2 + 2 / δ)
        ≤ Real.log (112 * (1 / x + 1 / δ) ^ 2) :=
          Real.log_le_log (by positivity) harg_le
      _ = Real.log 112 + Real.log ((1 / x + 1 / δ) ^ 2) :=
          Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 112 + 2 * Real.log (1 / x + 1 / δ) := by rw [Real.log_pow]; norm_num
  linarith

private lemma log_inv_add_inv_nonneg {x δ : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 ≤ Real.log (1 / x + 1 / δ) := by
  have hx_inv : (1 / 2 : ℝ) ≤ 1 / x := one_div_le_one_div_of_le hx0 hx2
  have hδ_inv : 1 < 1 / δ := one_lt_one_div hδ0 hδ1
  exact Real.log_nonneg (by linarith)

private lemma sqrt_log_inv_add_ge {x δ : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (0.63 : ℝ) ≤ Real.sqrt (Real.log (1 / x + 1 / δ)) := by
  have hx_inv : (1 / 2 : ℝ) ≤ 1 / x := one_div_le_one_div_of_le hx0 hx2
  have hδ_inv : 1 < 1 / δ := one_lt_one_div hδ0 hδ1
  have hlog_lb : (0.4 : ℝ) < Real.log (1 / x + 1 / δ) :=
    ((Real.lt_log_iff_exp_lt (by norm_num)).mpr exp_point_four_lt).trans_le
      (Real.log_le_log (by norm_num) (by linarith))
  rw [Real.le_sqrt' (by norm_num)]
  linarith

private lemma sum_rpow_neg_two_pt_three_le (N : ℕ) {a : ℝ} (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) + a) ^ (-2.3 : ℝ) ≤ 1 / (1.3 * a ^ (1.3 : ℝ)) := by
  let F : ℝ → ℝ := fun x ↦ -(x ^ (-1.3 : ℝ)) / 1.3
  have hF_deriv : ∀ x : ℝ, 0 < x → HasDerivAt F (x ^ (-2.3 : ℝ)) x := fun x hx ↦ by
    have hpow := Real.hasDerivAt_rpow_const (p := (-1.3 : ℝ)) (Or.inl hx.ne')
    refine ((hpow.neg).div_const 1.3).congr_deriv ?_
    norm_num
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) + a) ^ (-2.3 : ℝ) ≤ F ((k : ℝ) + a) - F ((k : ℝ) - 1 + a) := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun x ↦ x ^ (-2.3 : ℝ))
      (show (k : ℝ) - 1 + a < (k : ℝ) + a by linarith)
      (fun t ht ↦ (hF_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht ↦ hF_deriv t (by linarith [ht.1]))
    rw [show (k : ℝ) + a - ((k : ℝ) - 1 + a) = 1 by ring, div_one] at hslope
    have hc_pos : 0 < c := by linarith [hc.1]
    exact (Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by norm_num)).trans_eq hslope
  by_cases hN : N < 1
  · have hN0 : N = 0 := by omega
    subst hN0
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have ha_pos : 0 < a := by linarith
    positivity
  · push Not at hN
    rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from rfl, Finset.sum_Ico_eq_sum_range]
    let G : ℕ → ℝ := fun j ↦ F ((j : ℝ) + a)
    have hle : ∑ j ∈ Finset.range (N + 1 - 1), ((↑(1 + j) : ℝ) + a) ^ (-2.3 : ℝ) ≤
        ∑ j ∈ Finset.range (N + 1 - 1), (G (j + 1) - G j) :=
      Finset.sum_le_sum fun j _ ↦ (hstep (1 + j) (by omega)).trans_eq (by
        dsimp [G]; push_cast; ring_nf)
    have htel := Finset.sum_range_sub G (N + 1 - 1)
    have hGN_nonpos : G (N + 1 - 1) ≤ 0 := by
      dsimp [G, F]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    have hG0 : -G 0 = 1 / (1.3 * a ^ (1.3 : ℝ)) := by
      dsimp [G, F]
      rw [Nat.cast_zero, zero_add, show (-1.3 : ℝ) = -(1.3 : ℝ) by norm_num,
        Real.rpow_neg (by linarith)]
      field_simp
    linarith

private lemma measureReal_biUnion_finset_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  have h1 : μ (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ (f i) := measure_biUnion_finset_le s f
  have htop : ∑ i ∈ s, μ (f i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ (f i)
  calc μ.real (⋃ i ∈ s, f i)
      = (μ (⋃ i ∈ s, f i)).toReal := Measure.real_def _ _
    _ ≤ (∑ i ∈ s, μ (f i)).toReal := ENNReal.toReal_mono htop h1
    _ = ∑ i ∈ s, μ.real (f i) := by
        rw [ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (f i)]
        rfl

private lemma probReal_eq_true_ge_of_false_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {b : Ω → Bool} (hb : MeasurableSet {ω | b ω = false})
    {δ : ℝ} (hle : μ.real {ω | b ω = false} ≤ δ) :
    1 - δ ≤ μ.real {ω | b ω = true} := by
  have hcompl : {ω | b ω = true} = {ω | b ω = false}ᶜ := by
    ext ω; cases h : b ω <;> simp [h]
  rw [hcompl, Measure.real_def, prob_compl_eq_one_sub hb,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    ← Measure.real_def]
  linarith

private lemma measurableSet_sctDecision_false {m : ℕ} [NeZero m] (ε δ : ℝ) :
    MeasurableSet {ω : ℕ → Fin m | sctDecision m ε δ ω = false} := by
  have heq : {ω : ℕ → Fin m | sctDecision m ε δ ω = false} =
      {ω : ℕ → Fin m | sctStopEpoch m ε δ ω ≤ sctMaxEpoch ε}ᶜ := by
    ext ω; simp [sctDecision_def]
  rw [heq]
  exact (measurableSet_le (measurable_sctStopEpoch ε δ) measurable_const).compl

private lemma stream_markov_mgf_le {m : ℕ} (p : PMF (Fin m)) (n : ℕ) (θ cu τ : ℝ)
    (E : Set (Fin n → Fin m))
    (hE : ∀ S ∈ E, 0 ≤ θ * ((coincidenceCount S : ℝ) - cu + τ)) :
    (discreteStreamMeasure p).real {ω | samplePrefix ω n ∈ E} ≤
      Real.exp (θ * ((n : ℝ) - cu + τ)) *
        ∫ S : Fin n → Fin m, Real.exp (θ * ((coincidenceCount S : ℝ) - n))
          ∂(discreteSampleMeasure p n) := by
  have hpush : (discreteStreamMeasure p).real {ω | samplePrefix ω n ∈ E} =
      (discreteSampleMeasure p n).real E := by
    have hpre : {ω : ℕ → Fin m | samplePrefix ω n ∈ E} = (fun ω ↦ samplePrefix ω n) ⁻¹' E := rfl
    rw [Measure.real_def, hpre, ← Measure.map_apply (measurable_samplePrefix n)
      MeasurableSet.of_discrete, discreteStreamMeasure_map_samplePrefix, ← Measure.real_def]
  have hle_int : (discreteSampleMeasure p n).real E ≤
      ∫ S, Real.exp (θ * ((coincidenceCount S : ℝ) - cu + τ)) ∂(discreteSampleMeasure p n) := by
    calc (discreteSampleMeasure p n).real E
        = ∫ S, E.indicator (1 : (Fin n → Fin m) → ℝ) S ∂(discreteSampleMeasure p n) :=
            (integral_indicator_one MeasurableSet.of_discrete).symm
      _ ≤ ∫ S, Real.exp (θ * ((coincidenceCount S : ℝ) - cu + τ))
            ∂(discreteSampleMeasure p n) := by
            refine integral_mono Integrable.of_finite Integrable.of_finite fun S ↦ ?_
            by_cases hS : S ∈ E
            · rw [indicator_of_mem hS, Pi.one_apply]
              exact Real.one_le_exp (hE S hS)
            · rw [indicator_of_notMem hS]
              exact (Real.exp_pos _).le
  refine hpush.trans_le (hle_int.trans_eq ?_)
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1; ring

private lemma sct_h0_quad_le {k : ℕ} (hk1 : 1 ≤ k) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {L τ : ℝ} (hL1 : 1 < L) (hnm : (n : ℝ) / m ≤ 0.015)
    (hn_lb : (k : ℝ) * Real.sqrt ((m : ℝ) * L) ≤ n)
    (hn_ub : (n : ℝ) ≤ 1.035 * (k : ℝ) * Real.sqrt ((m : ℝ) * L))
    (hτ_eq : τ = 7 * (n : ℝ) * Real.sqrt (L / m)) :
    ∃ θ ∈ Set.Icc (-0.4 : ℝ) 0,
      2.6 * ((n : ℝ) ^ 2 / m) * θ ^ 2 + (τ - 2 * ((n : ℝ) / m)) * θ ≤ -2.3 * L := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hL_nn : 0 ≤ L := by linarith
  have hmL_nn : 0 ≤ (m : ℝ) * L := mul_nonneg hm_pos.le hL_nn
  have hτ_lb : 7 * (k : ℝ) * L ≤ τ := by
    have hmul := mul_le_mul_of_nonneg_right hn_lb
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (Real.sqrt_nonneg (L / m)))
    have hsq : Real.sqrt ((m : ℝ) * L) * Real.sqrt (L / m) = L := by
      rw [← Real.sqrt_mul hmL_nn, show (m : ℝ) * L * (L / m) = L ^ 2 by field_simp,
        Real.sqrt_sq hL_nn]
    calc 7 * (k : ℝ) * L
        = (k : ℝ) * (Real.sqrt ((m : ℝ) * L) * Real.sqrt (L / m)) * 7 := by rw [hsq]; ring
      _ = (k : ℝ) * Real.sqrt ((m : ℝ) * L) * (7 * Real.sqrt (L / m)) := by ring
      _ ≤ (n : ℝ) * (7 * Real.sqrt (L / m)) := hmul
      _ = τ := by rw [hτ_eq]; ring
  have hτ_ge7 : 7 ≤ τ := by
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h7L : 7 ≤ 7 * L := by linarith
    have hkl : 7 * L ≤ 7 * (k : ℝ) * L := by
      calc 7 * L = (7 * 1) * L := by ring
        _ ≤ (7 * (k : ℝ)) * L := mul_le_mul_of_nonneg_right (by linarith) hL_nn
        _ = 7 * (k : ℝ) * L := by ring
    linarith
  have hτ_ub : τ ≤ 7 * ((n : ℝ) ^ 2 / m) / k := by
    have hsqrt_le : Real.sqrt (L / m) ≤ (n : ℝ) / (k * m) := by
      have h1 : Real.sqrt (L / m) = Real.sqrt ((m : ℝ) * L) / m := by
        rw [show L / m = ((m : ℝ) * L) / (m : ℝ) ^ 2 by field_simp,
          Real.sqrt_div hmL_nn, Real.sqrt_sq hm_pos.le]
      rw [h1, div_le_div_iff₀ hm_pos (mul_pos hk_pos hm_pos)]
      have h2 := mul_le_mul_of_nonneg_right hn_lb hm_pos.le
      linarith [show (k : ℝ) * Real.sqrt ((m : ℝ) * L) * m = Real.sqrt ((m : ℝ) * L) * (k * m) by
        ring]
    calc τ = 7 * (n : ℝ) * Real.sqrt (L / m) := hτ_eq
      _ ≤ 7 * (n : ℝ) * ((n : ℝ) / (k * m)) := by gcongr
      _ = 7 * ((n : ℝ) ^ 2 / m) / k := by ring
  let A : ℝ := (n : ℝ) ^ 2 / m
  let B : ℝ := τ - 2 * ((n : ℝ) / m)
  have hA_pos : 0 < A := div_pos (sq_pos_of_pos hn_pos) hm_pos
  have hB_ge : 0.99 * τ ≤ B := by dsimp [B]; linarith
  have hB_nn : 0 ≤ B := by linarith
  obtain ⟨θ, hθ, hq1, hq2⟩ := quad_neg_min_le hA_pos hB_nn
  refine ⟨θ, hθ, ?_⟩
  by_cases hbr : B ≤ 2.08 * A
  · refine (hq1 hbr).trans ?_
    have hB_sq : (0.99 * τ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by linarith) hB_ge 2
    have hτ_sq : (7 : ℝ) ^ 2 * (n : ℝ) ^ 2 * (L / m) = τ ^ 2 := by
      rw [hτ_eq, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hL_nn hm_pos.le)]
    have hmul : (0.99 ^ 2 * 49) * L * A = (0.99 * τ) ^ 2 := by
      calc (0.99 ^ 2 * 49) * L * A
          = 0.99 ^ 2 * ((7 : ℝ) ^ 2 * (n : ℝ) ^ 2 * (L / m)) := by dsimp [A]; ring
        _ = 0.99 ^ 2 * τ ^ 2 := by rw [hτ_sq]
        _ = (0.99 * τ) ^ 2 := by ring
    have h1 : -B ^ 2 / (10.4 * A) ≤ -(0.99 ^ 2 * 49 / 10.4) * L := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · push Not at hbr
    have hB_le_τ : B ≤ τ := by dsimp [B]; linarith [div_nonneg hn_pos.le hm_pos.le]
    have hk_le3 : k ≤ 3 := by
      have h1 : 2.08 * A ≤ 7 * A / k := hbr.le.trans (hB_le_τ.trans hτ_ub)
      have h3 : (2.08 * (k : ℝ)) * A ≤ 7 * A := by
        calc (2.08 * (k : ℝ)) * A = (k : ℝ) * (2.08 * A) := by ring
          _ ≤ (k : ℝ) * (7 * A / k) := mul_le_mul_of_nonneg_left h1 hk_pos.le
          _ = 7 * A := by field_simp
      have h2 : 2.08 * (k : ℝ) ≤ 7 := le_of_mul_le_mul_right h3 hA_pos
      have h4 : (k : ℝ) < (4 : ℕ) := by push_cast; linarith
      exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp h4)
    have hA_ub : A ≤ 1.072 * (k : ℝ) ^ 2 * L := by
      have hsq : (n : ℝ) ^ 2 ≤ (1.035 * (k : ℝ)) ^ 2 * ((m : ℝ) * L) := by
        calc (n : ℝ) ^ 2
            ≤ (1.035 * (k : ℝ) * Real.sqrt ((m : ℝ) * L)) ^ 2 :=
              pow_le_pow_left₀ hn_pos.le hn_ub 2
          _ = (1.035 * (k : ℝ)) ^ 2 * (Real.sqrt ((m : ℝ) * L)) ^ 2 := by ring
          _ = (1.035 * (k : ℝ)) ^ 2 * ((m : ℝ) * L) := by rw [Real.sq_sqrt hmL_nn]
      have hsq' : (n : ℝ) ^ 2 ≤ (1.072 * (k : ℝ) ^ 2 * L) * m := by
        have hkl_nn : 0 ≤ (k : ℝ) ^ 2 * L * m :=
          mul_nonneg (mul_nonneg (sq_nonneg _) hL_nn) hm_pos.le
        calc (n : ℝ) ^ 2
            ≤ (1.035 * (k : ℝ)) ^ 2 * ((m : ℝ) * L) := hsq
          _ = 1.071225 * ((k : ℝ) ^ 2 * L * m) := by ring
          _ ≤ 1.072 * ((k : ℝ) ^ 2 * L * m) := by linarith
          _ = (1.072 * (k : ℝ) ^ 2 * L) * m := by ring
      dsimp [A]
      rw [div_le_iff₀ hm_pos]
      exact hsq'
    have hB_lb : 6.93 * (k : ℝ) * L ≤ B := by linarith
    refine (hq2 hbr.le).trans ?_
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · push_cast at hA_ub hB_lb; linarith
    · push_cast at hA_ub hB_lb; linarith
    · push_cast at hA_ub hB_lb; linarith

private lemma sct_h1_quad_le {k : ℕ} (hk1 : 1 ≤ k) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {L τ γ : ℝ} (hL1 : 1 < L) (hγ_pos : 0 < γ) (hγ_le2 : γ ≤ 2)
    (hk_alt : (108 : ℝ) / γ ^ 2 ≤ k) (hnm : (n : ℝ) / m ≤ 0.015)
    (hn_lb : (k : ℝ) * Real.sqrt ((m : ℝ) * L) ≤ n)
    (hτ_eq : τ = 7 * (n : ℝ) * Real.sqrt (L / m)) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 0.05,
      1.5 * ((n : ℝ) ^ 2 / m) * θ ^ 2 -
        (0.12 * ((n : ℝ) ^ 2 / m) * γ ^ 2 - τ - 0.01 * ((n : ℝ) / m)) * θ ≤ -2.5 * L := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hL_nn : 0 ≤ L := by linarith
  have hmL_nn : 0 ≤ (m : ℝ) * L := mul_nonneg hm_pos.le hL_nn
  have hk_ge27 : (27 : ℝ) ≤ k := by
    have h4 : (27 : ℝ) ≤ 108 / γ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hγ_pos)]
      calc (27 : ℝ) * γ ^ 2 ≤ 27 * 2 ^ 2 := by gcongr
        _ = 108 := by norm_num
    linarith
  have hτ_lb : 7 * (k : ℝ) * L ≤ τ := by
    have hmul := mul_le_mul_of_nonneg_right hn_lb
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (Real.sqrt_nonneg (L / m)))
    have hsq : Real.sqrt ((m : ℝ) * L) * Real.sqrt (L / m) = L := by
      rw [← Real.sqrt_mul hmL_nn, show (m : ℝ) * L * (L / m) = L ^ 2 by field_simp,
        Real.sqrt_sq hL_nn]
    calc 7 * (k : ℝ) * L
        = (k : ℝ) * (Real.sqrt ((m : ℝ) * L) * Real.sqrt (L / m)) * 7 := by rw [hsq]; ring
      _ = (k : ℝ) * Real.sqrt ((m : ℝ) * L) * (7 * Real.sqrt (L / m)) := by ring
      _ ≤ (n : ℝ) * (7 * Real.sqrt (L / m)) := hmul
      _ = τ := by rw [hτ_eq]; ring
  have hτ_ge189 : 189 ≤ τ := by
    have h1 : (189 : ℝ) ≤ 7 * (k : ℝ) * L := by
      calc (189 : ℝ) = (7 * 27) * 1 := by norm_num
        _ ≤ (7 * (k : ℝ)) * L :=
            mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
        _ = 7 * (k : ℝ) * L := by ring
    linarith
  let A : ℝ := (n : ℝ) ^ 2 / m
  have hτ_ub_A : τ ≤ 7 * A / k := by
    have hsqrt_le : Real.sqrt (L / m) ≤ (n : ℝ) / (k * m) := by
      have h1 : Real.sqrt (L / m) = Real.sqrt ((m : ℝ) * L) / m := by
        rw [show L / m = ((m : ℝ) * L) / (m : ℝ) ^ 2 by field_simp,
          Real.sqrt_div hmL_nn, Real.sqrt_sq hm_pos.le]
      rw [h1, div_le_div_iff₀ hm_pos (mul_pos hk_pos hm_pos)]
      have h2 := mul_le_mul_of_nonneg_right hn_lb hm_pos.le
      linarith [show (k : ℝ) * Real.sqrt ((m : ℝ) * L) * m = Real.sqrt ((m : ℝ) * L) * (k * m) by
        ring]
    calc τ = 7 * (n : ℝ) * Real.sqrt (L / m) := hτ_eq
      _ ≤ 7 * (n : ℝ) * ((n : ℝ) / (k * m)) := by gcongr
      _ = 7 * A / k := by dsimp [A]; ring
  let B : ℝ := 0.12 * A * γ ^ 2 - τ - 0.01 * ((n : ℝ) / m)
  have hA_pos : 0 < A := div_pos (sq_pos_of_pos hn_pos) hm_pos
  have hAγ_ge : (108 / 7 : ℝ) * τ ≤ A * γ ^ 2 := by
    have hkγ : 108 ≤ (k : ℝ) * γ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hγ_pos)).mp hk_alt
    have hτk : (k : ℝ) * τ ≤ 7 * A := by
      calc (k : ℝ) * τ ≤ (k : ℝ) * (7 * A / k) := mul_le_mul_of_nonneg_left hτ_ub_A hk_pos.le
        _ = 7 * A := by field_simp
    calc (108 / 7 : ℝ) * τ = (108 * τ) / 7 := by ring
      _ ≤ ((k : ℝ) * γ ^ 2 * τ) / 7 := by gcongr
      _ = ((k : ℝ) * τ) * γ ^ 2 / 7 := by ring
      _ ≤ (7 * A) * γ ^ 2 / 7 := by gcongr
      _ = A * γ ^ 2 := by ring
  have hB_ge : 0.85 * τ ≤ B := by
    dsimp [B]
    have hnm_small : 0.01 * ((n : ℝ) / m) ≤ 0.001 * τ := by linarith
    linarith
  have hB_nn : 0 ≤ B := by linarith
  obtain ⟨θ, hθ, hq1, hq2⟩ := quad_pos_min_le hA_pos hB_nn
  refine ⟨θ, hθ, ?_⟩
  by_cases hbr : B ≤ 0.15 * A
  · refine (hq1 hbr).trans ?_
    have hB_sq : (0.85 * τ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by linarith) hB_ge 2
    have hτ_sq : (7 : ℝ) ^ 2 * (n : ℝ) ^ 2 * (L / m) = τ ^ 2 := by
      rw [hτ_eq, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hL_nn hm_pos.le)]
    have hmul : (0.85 ^ 2 * 49) * L * A = (0.85 * τ) ^ 2 := by
      calc (0.85 ^ 2 * 49) * L * A
          = 0.85 ^ 2 * ((7 : ℝ) ^ 2 * (n : ℝ) ^ 2 * (L / m)) := by dsimp [A]; ring
        _ = 0.85 ^ 2 * τ ^ 2 := by rw [hτ_sq]
        _ = (0.85 * τ) ^ 2 := by ring
    have h1 : -B ^ 2 / (6 * A) ≤ -(0.85 ^ 2 * 49 / 6) * L := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · push Not at hbr
    refine (hq2 hbr.le).trans ?_
    have hA_lb : 729 * L ≤ A := by
      have h1 : (k : ℝ) ^ 2 * ((m : ℝ) * L) ≤ (n : ℝ) ^ 2 := by
        calc (k : ℝ) ^ 2 * ((m : ℝ) * L)
            = ((k : ℝ) * Real.sqrt ((m : ℝ) * L)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hmL_nn]
          _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀
                (mul_nonneg hk_pos.le (Real.sqrt_nonneg _)) hn_lb 2
      have hk729 : (729 : ℝ) ≤ (k : ℝ) ^ 2 := by
        calc (729 : ℝ) = 27 ^ 2 := by norm_num
          _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hk_ge27 2
      have h2 : 729 * ((m : ℝ) * L) ≤ (n : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_right hk729 hmL_nn).trans h1
      dsimp [A]; rw [le_div_iff₀ hm_pos]; linarith
    linarith

/-! ### Epoch-wise Null (`H₀`) and Alternative (`H₁`) Tail Bounds -/

/-- Epoch-wise false-alarm tail bound under the null uniform distribution `H₀`. -/
theorem sct_epoch_false_alarm_le {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m k : ℕ} [NeZero m] (hm : sctMinSupport ε δ < m)
    (hmε : 80 * (m : ℝ) ^ (-1 / 8 : ℝ) ≤ ε) (hk1 : 1 ≤ k) (hkκ : k ≤ sctMaxEpoch ε) :
    (discreteStreamMeasure (PMF.uniformFintype (Fin m))).real {ω | sctRejectsAt m δ k ω} ≤
      Real.exp (1 / (12 * (sctEpochSamples m δ k : ℝ))) *
        (2 * ((k : ℝ) + 2 / δ) ^ (-2.3 : ℝ) +
          Real.sqrt (Real.pi * (sctEpochSamples m δ k : ℝ) / 2) *
            Real.exp (-0.25 * (sctEpochSamples m δ k : ℝ))) := by
  obtain ⟨hm1000, hn1, hnm, _⟩ := sctEpochSamples_div_le_of_params hε hδ0 hδ1 hm hmε hk1 hkκ
  obtain ⟨hn_lb, hn_ub, _⟩ := sctEpochSamples_bounds hm1000 hδ0 hδ1 hk1
  set u := PMF.uniformFintype (Fin m)
  set n := sctEpochSamples m δ k
  set cu := expectedUniformCoincidence m n
  set τ := sctThreshold m δ k
  set L := Real.log ((k : ℝ) + 2 / δ)
  have hL1 : 1 < L := log_add_two_div_gt_one hδ0 hδ1 hk1
  have harg_pos : 0 < (k : ℝ) + 2 / δ := by positivity
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hquad_le⟩ := sct_h0_quad_le hk1 (by omega) hn1 hL1 hnm hn_lb hn_ub
    (sctThreshold_def m δ k)
  have hpush : {ω : ℕ → Fin m | sctRejectsAt m δ k ω} =
      {ω : ℕ → Fin m |
        samplePrefix ω n ∈ {S : Fin n → Fin m | τ < cu - (coincidenceCount S : ℝ)}} := by
    ext ω; simp only [mem_ofPred_eq]; rw [sctRejectsAt_def]
  have hmarkov := stream_markov_mgf_le u n θ cu τ
    {S : Fin n → Fin m | τ < cu - (coincidenceCount S : ℝ)} fun S hS ↦
    mul_nonneg_of_nonpos_of_nonpos hθ1
      (by have hlt : τ < cu - (coincidenceCount S : ℝ) := hS; linarith)
  have hθ_abs : |θ| ≤ 0.4 := abs_le.mpr ⟨hθ0, by linarith⟩
  have hreg : ∀ j : Fin m, (n : ℝ) * Real.exp (-θ) * (u j).toReal ≤ 0.1 := fun j ↦ by
    have huj : (u j).toReal = (m : ℝ)⁻¹ := by
      simp [u, PMF.uniformFintype_apply, ENNReal.toReal_inv]
    have hexp_le : Real.exp (-θ) ≤ 1.5 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_point_four_lt.le
    rw [huj, show (n : ℝ) * Real.exp (-θ) * (m : ℝ)⁻¹ = ((n : ℝ) / m) * Real.exp (-θ) by ring]
    have hprod := mul_le_mul hnm hexp_le (Real.exp_pos _).le (by norm_num)
    linarith
  have hmgf := integral_exp_coincidenceCount_sub_le u hn1 hθ_abs (Or.inr hreg)
  have hexp1 : mgfPeakSum u n θ - (n : ℝ) + θ * ((n : ℝ) - cu + τ) ≤ -2.3 * L := by
    have hcu_eq : cu = (n : ℝ) * (1 - (m : ℝ)⁻¹) ^ (n - 1) := expectedUniformCoincidence_eq m n
    have hb0 := h0_exponent_bound_pmf (m := m) (n := n) (θ := θ) hn1 hθ0 hθ1 hnm
    rw [← mgfPeakSum_def u n θ, ← hcu_eq] at hb0
    have hq' : 2.6 * ((n : ℝ) ^ 2 / m) * θ ^ 2 + (τ - 2 * ((n : ℝ) / m)) * θ ≤ -2.3 * L :=
      hquad_le
    have hrew : 2.6 * (n : ℝ) ^ 2 * θ ^ 2 / m + 2 * (-θ) * ((n : ℝ) / m) + θ * τ =
        2.6 * ((n : ℝ) ^ 2 / m) * θ ^ 2 + (τ - 2 * ((n : ℝ) / m)) * θ := by ring
    linarith
  have hexp2 : -0.5 * (n : ℝ) + θ * ((n : ℝ) - cu + τ) ≤ -0.25 * (n : ℝ) := by
    have hcu_le : cu ≤ (n : ℝ) := (expectedUniformCoincidence_le_sub m n).1
    have hτ_nn : 0 ≤ τ := by
      rw [show τ = sctThreshold m δ k from rfl, sctThreshold_def]; positivity
    have hθ_nonpos : θ * ((n : ℝ) - cu + τ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ1 (by linarith)
    linarith
  have hrpow_eq : Real.exp (-2.3 * L) = ((k : ℝ) + 2 / δ) ^ (-2.3 : ℝ) := by
    rw [Real.rpow_def_of_pos harg_pos]; congr 1; ring
  rw [hpush]
  calc (discreteStreamMeasure u).real {ω | samplePrefix ω n ∈ _}
      ≤ Real.exp (θ * ((n : ℝ) - cu + τ)) *
          (Real.exp (1 / (12 * (n : ℝ))) *
            (2 * Real.exp (mgfPeakSum u n θ - (n : ℝ)) +
              Real.sqrt (Real.pi * n / 2) * Real.exp (-0.5 * n))) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
    _ = Real.exp (1 / (12 * (n : ℝ))) *
          (2 * Real.exp (mgfPeakSum u n θ - (n : ℝ) + θ * ((n : ℝ) - cu + τ)) +
            Real.sqrt (Real.pi * n / 2) * Real.exp (-0.5 * n + θ * ((n : ℝ) - cu + τ))) := by
        rw [Real.exp_add (mgfPeakSum u n θ - n), Real.exp_add (-0.5 * n)]; ring
    _ ≤ Real.exp (1 / (12 * (n : ℝ))) *
          (2 * ((k : ℝ) + 2 / δ) ^ (-2.3 : ℝ) +
            Real.sqrt (Real.pi * n / 2) * Real.exp (-0.25 * n)) := by
        rw [← hrpow_eq]; gcongr

/-- Epoch-wise miss-detection tail bound under any alternative `p ∈ discreteAltSet m ε` once
`108 / γ² ≤ k`. -/
theorem sct_epoch_miss_detection_le {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ} [NeZero m] (hm : sctMinSupport ε δ < m)
    (hmε : 80 * (m : ℝ) ^ (-1 / 8 : ℝ) ≤ ε) {p : PMF (Fin m)} (hp : p ∈ discreteAltSet m ε)
    {k : ℕ} (hk1 : 1 ≤ k) (hkκ : k ≤ sctMaxEpoch ε)
    (hk_alt : (108 : ℝ) /
      (tvDist p.toMeasure (PMF.uniformFintype (Fin m)).toMeasure) ^ 2 ≤ k) :
    (discreteStreamMeasure p).real {ω | ¬ sctRejectsAt m δ k ω} ≤
      Real.exp (1 / (12 * (sctEpochSamples m δ k : ℝ))) *
        (2 * ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ) +
          Real.sqrt (Real.pi * (sctEpochSamples m δ k : ℝ) / 2) *
            Real.exp (-0.25 * (sctEpochSamples m δ k : ℝ))) := by
  obtain ⟨hm1000, hn1, hnm, _⟩ := sctEpochSamples_div_le_of_params hε hδ0 hδ1 hm hmε hk1 hkκ
  obtain ⟨hn_lb, _, _⟩ := sctEpochSamples_bounds hm1000 hδ0 hδ1 hk1
  set u := PMF.uniformFintype (Fin m)
  set γ := tvDist p.toMeasure u.toMeasure
  set n := sctEpochSamples m δ k
  set cu := expectedUniformCoincidence m n
  set τ := sctThreshold m δ k
  set L := Real.log ((k : ℝ) + 2 / δ)
  have hε_lt_γ : ε < γ := mem_discreteAltSet_iff.mp hp
  have hγ_pos : 0 < γ := lt_trans hε hε_lt_γ
  have hγ_le2 : γ ≤ 2 := tvDist_pmf_le_two p u
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL1 : 1 < L := log_add_two_div_gt_one hδ0 hδ1 hk1
  have harg_pos : 0 < (k : ℝ) + 2 / δ := by positivity
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hquad_le⟩ := sct_h1_quad_le hk1 (by omega) hn1 hL1 hγ_pos hγ_le2 hk_alt
    hnm hn_lb (sctThreshold_def m δ k)
  have hpush : {ω : ℕ → Fin m | ¬ sctRejectsAt m δ k ω} =
      {ω : ℕ → Fin m |
        samplePrefix ω n ∈ {S : Fin n → Fin m | cu - (coincidenceCount S : ℝ) ≤ τ}} := by
    ext ω; simp only [mem_ofPred_eq]; rw [sctRejectsAt_def]; exact not_lt
  have hmarkov := stream_markov_mgf_le p n θ cu τ
    {S : Fin n → Fin m | cu - (coincidenceCount S : ℝ) ≤ τ} fun S hS ↦
    mul_nonneg hθ0 (by have hle : cu - (coincidenceCount S : ℝ) ≤ τ := hS; linarith)
  have hθ_abs : |θ| ≤ 0.4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmgf := integral_exp_coincidenceCount_sub_le p hn1 hθ_abs (Or.inl hθ0)
  have hexp1 : mgfPeakSum p n θ - (n : ℝ) + θ * ((n : ℝ) - cu + τ) ≤ -2.5 * L := by
    have hcu_eq : cu = (n : ℝ) * (1 - (m : ℝ)⁻¹) ^ (n - 1) := expectedUniformCoincidence_eq m n
    have hb1 := h1_exponent_bound p (θ := θ) hn1 hθ0 hθ1 hnm
    have hγ_sum : ∑ j : Fin m, |(p j).toReal - (m : ℝ)⁻¹| = γ :=
      (tvDist_pmf_uniform_eq_sum p).symm
    rw [← mgfPeakSum_def p n θ, ← hcu_eq, hγ_sum] at hb1
    have hq' : 1.5 * ((n : ℝ) ^ 2 / m) * θ ^ 2 -
        (0.12 * ((n : ℝ) ^ 2 / m) * γ ^ 2 - τ - 0.01 * ((n : ℝ) / m)) * θ ≤ -2.5 * L := hquad_le
    have hrew : -0.12 * θ * (n : ℝ) ^ 2 * γ ^ 2 / m + 1.5 * θ ^ 2 * (n : ℝ) ^ 2 / m +
        0.01 * θ * ((n : ℝ) / m) + θ * τ =
        1.5 * ((n : ℝ) ^ 2 / m) * θ ^ 2 -
          (0.12 * ((n : ℝ) ^ 2 / m) * γ ^ 2 - τ - 0.01 * ((n : ℝ) / m)) * θ := by ring
    linarith
  have hexp2 : -0.5 * (n : ℝ) + θ * ((n : ℝ) - cu + τ) ≤ -0.25 * (n : ℝ) := by
    have hcu_sub : (n : ℝ) - cu ≤ 0.015 * (n : ℝ) := by
      have h1 := (expectedUniformCoincidence_le_sub m n).2
      have h2 : (n : ℝ) ^ 2 / m = (n : ℝ) * ((n : ℝ) / m) := by ring
      have h3 : (n : ℝ) * ((n : ℝ) / m) ≤ (n : ℝ) * 0.015 :=
        mul_le_mul_of_nonneg_left hnm hn_pos.le
      linarith
    have hτ_le_n : τ ≤ 0.105 * (n : ℝ) := by
      have hsqrt_le : Real.sqrt (L / m) ≤ (n : ℝ) / m := by
        have h1 : Real.sqrt (L / m) = Real.sqrt ((m : ℝ) * L) / m := by
          rw [show L / m = ((m : ℝ) * L) / (m : ℝ) ^ 2 by field_simp,
            Real.sqrt_div (by positivity), Real.sqrt_sq hm_pos.le]
        rw [h1, div_le_div_iff₀ hm_pos hm_pos]
        have h2 : Real.sqrt ((m : ℝ) * L) ≤ (k : ℝ) * Real.sqrt ((m : ℝ) * L) :=
          le_mul_of_one_le_left (Real.sqrt_nonneg _) (by exact_mod_cast hk1)
        nlinarith [hm_pos]
      calc τ = 7 * (n : ℝ) * Real.sqrt (L / m) := sctThreshold_def m δ k
        _ ≤ 7 * (n : ℝ) * ((n : ℝ) / m) := by gcongr
        _ ≤ 7 * (n : ℝ) * 0.015 := by gcongr
        _ = 0.105 * (n : ℝ) := by ring
    have hsum_nn : 0 ≤ (n : ℝ) - cu + τ := by
      have h1 : 0 ≤ (n : ℝ) - cu := sub_nonneg.mpr (expectedUniformCoincidence_le_sub m n).1
      have h2 : 0 ≤ τ := by rw [show τ = sctThreshold m δ k from rfl, sctThreshold_def]; positivity
      linarith
    have hprod : θ * ((n : ℝ) - cu + τ) ≤ 0.05 * (0.12 * (n : ℝ)) :=
      mul_le_mul hθ1 (by linarith) hsum_nn (by norm_num)
    linarith
  have hrpow_eq : Real.exp (-2.5 * L) = ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ) := by
    rw [Real.rpow_def_of_pos harg_pos]; congr 1; ring
  rw [hpush]
  calc (discreteStreamMeasure p).real {ω | samplePrefix ω n ∈ _}
      ≤ Real.exp (θ * ((n : ℝ) - cu + τ)) *
          (Real.exp (1 / (12 * (n : ℝ))) *
            (2 * Real.exp (mgfPeakSum p n θ - (n : ℝ)) +
              Real.sqrt (Real.pi * n / 2) * Real.exp (-0.5 * n))) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
    _ = Real.exp (1 / (12 * (n : ℝ))) *
          (2 * Real.exp (mgfPeakSum p n θ - (n : ℝ) + θ * ((n : ℝ) - cu + τ)) +
            Real.sqrt (Real.pi * n / 2) * Real.exp (-0.5 * n + θ * ((n : ℝ) - cu + τ))) := by
        rw [Real.exp_add (mgfPeakSum p n θ - n), Real.exp_add (-0.5 * n)]; ring
    _ ≤ Real.exp (1 / (12 * (n : ℝ))) *
          (2 * ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ) +
            Real.sqrt (Real.pi * n / 2) * Real.exp (-0.25 * n)) := by
        rw [← hrpow_eq]; gcongr

/-! ### Total Error Probabilities (`≤ δ`) -/

/-- Type I (false-alarm) probability bound: under the uniform distribution `H₀`, SCT falsely
rejects with probability at most `δ`. -/
theorem sct_false_alarm_le {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ} [NeZero m] (hm : sctMinSupport ε δ < m)
    (hmε : 80 * (m : ℝ) ^ (-1 / 8 : ℝ) ≤ ε) :
    (discreteStreamMeasure (PMF.uniformFintype (Fin m))).real
      {ω | sctDecision m ε δ ω = true} ≤ δ := by
  set u := PMF.uniformFintype (Fin m)
  set κ := sctMaxEpoch ε
  by_cases hκ : κ = 0
  · have hemp : {ω : ℕ → Fin m | sctDecision m ε δ ω = true} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, sctDecision_eq_true_iff, Finset.mem_Icc, mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro k hk1 _
      have hkκ' : k ≤ κ := hk1.2
      omega
    rw [hemp, measureReal_empty]
    exact hδ0.le
  · have hκ1 : 1 ≤ κ := Nat.pos_of_ne_zero hκ
    have hunion : {ω : ℕ → Fin m | sctDecision m ε δ ω = true} =
        ⋃ k ∈ Finset.Icc 1 κ, {ω | sctRejectsAt m δ k ω} := by
      ext ω; simp [sctDecision_eq_true_iff, κ]
    rw [hunion]
    have hsub := measureReal_biUnion_finset_le (discreteStreamMeasure u) (Finset.Icc 1 κ)
      (fun k ↦ {ω | sctRejectsAt m δ k ω})
    have hterm : ∀ k ∈ Finset.Icc 1 κ,
        (discreteStreamMeasure u).real {ω | sctRejectsAt m δ k ω} ≤
          (12 / 11 : ℝ) * (2 * ((k : ℝ) + 2 / δ) ^ (-2.3 : ℝ) +
            1.26 * ((m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ)))) :=
      fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        obtain ⟨hm1000, hn1, _, _⟩ := sctEpochSamples_div_le_of_params hε hδ0 hδ1 hm hmε hk.1 hk.2
        obtain ⟨_, _, hsqrt_m⟩ := sctEpochSamples_bounds hm1000 hδ0 hδ1 hk.1
        have hfa := sct_epoch_false_alarm_le hε hδ0 hδ1 hm hmε hk.1 hk.2
        have hexp_pre : Real.exp (1 / (12 * (sctEpochSamples m δ k : ℝ))) ≤ 12 / 11 := by
          have hle : 1 / (12 * (sctEpochSamples m δ k : ℝ)) ≤ 1 / 12 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num)
              (by linarith [show (1 : ℝ) ≤ sctEpochSamples m δ k by exact_mod_cast hn1])
          exact (Real.exp_le_exp.mpr hle).trans exp_one_twelfth_le
        have hsqrt_le : Real.sqrt (Real.pi * (sctEpochSamples m δ k : ℝ) / 2) *
            Real.exp (-0.25 * (sctEpochSamples m δ k : ℝ)) ≤
            1.26 * ((m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ))) := by
          have hanti : (sctEpochSamples m δ k : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-0.25 * (sctEpochSamples m δ k : ℝ)) ≤
              (Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ)) := by
            have hm8 : 8 ≤ Real.sqrt (m : ℝ) := by
              rw [Real.le_sqrt' (by norm_num)]
              exact_mod_cast (by omega : 64 ≤ m)
            exact rpow_exp_neg_quarter_antitone (p := (1 / 2 : ℝ)) (by norm_num)
              hm8 (hm8.trans hsqrt_m) hsqrt_m
          have hr1 : Real.sqrt (sctEpochSamples m δ k : ℝ) =
              (sctEpochSamples m δ k : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
          have hr2 : (Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num
          have hpi2 : Real.sqrt (Real.pi * (sctEpochSamples m δ k : ℝ) / 2) =
              Real.sqrt (Real.pi / 2) * Real.sqrt (sctEpochSamples m δ k : ℝ) := by
            rw [show Real.pi * (sctEpochSamples m δ k : ℝ) / 2 =
              (Real.pi / 2) * (sctEpochSamples m δ k : ℝ) by ring,
              Real.sqrt_mul (by positivity)]
          rw [hpi2, mul_assoc, hr1]
          calc Real.sqrt (Real.pi / 2) *
                ((sctEpochSamples m δ k : ℝ) ^ (1 / 2 : ℝ) *
                  Real.exp (-0.25 * (sctEpochSamples m δ k : ℝ)))
              ≤ 1.26 * ((Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ) *
                  Real.exp (-0.25 * Real.sqrt (m : ℝ))) :=
                mul_le_mul sqrt_pi_div_two_le hanti (by positivity) (by norm_num)
            _ = 1.26 * ((m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ))) := by
                rw [hr2]
        refine hfa.trans (mul_le_mul hexp_pre (add_le_add le_rfl hsqrt_le) (by positivity)
          (by norm_num))
    have hsum_le : ∑ k ∈ Finset.Icc 1 κ,
        (discreteStreamMeasure u).real {ω | sctRejectsAt m δ k ω} ≤
        (12 / 11 : ℝ) * (2 * ∑ k ∈ Finset.Icc 1 κ, ((k : ℝ) + 2 / δ) ^ (-2.3 : ℝ) +
          (κ : ℝ) * (1.26 * ((m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ))))) := by
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Nat.card_Icc, show κ + 1 - 1 = κ by omega, nsmul_eq_mul]
    have ha2 : 2 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hpow_sum : ∑ k ∈ Finset.Icc 1 κ, ((k : ℝ) + 2 / δ) ^ (-2.3 : ℝ) ≤ δ / 2.6 := by
      refine (sum_rpow_neg_two_pt_three_le κ ha2).trans ?_
      have hpow03 : (1 : ℝ) ≤ (2 / δ) ^ (0.3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hpow13 : 2 / δ ≤ (2 / δ) ^ (1.3 : ℝ) := by
        calc 2 / δ = (2 / δ) ^ (1 : ℝ) * 1 := by rw [Real.rpow_one, mul_one]
          _ ≤ (2 / δ) ^ (1 : ℝ) * (2 / δ) ^ (0.3 : ℝ) := by gcongr
          _ = (2 / δ) ^ (1.3 : ℝ) := by
              rw [← Real.rpow_add (by positivity)]; norm_num
      calc 1 / (1.3 * (2 / δ) ^ (1.3 : ℝ))
          ≤ 1 / (1.3 * (2 / δ)) := by gcongr
        _ = δ / 2.6 := by field_simp; ring
    obtain ⟨_, _, _, hm_spec⟩ := sctEpochSamples_div_le_of_params hε hδ0 hδ1 hm hmε le_rfl hκ1
    have hκ_ub : (κ : ℝ) ≤ 112 / ε ^ 2 := by
      dsimp only [κ]; rw [sctMaxEpoch_def]; exact Nat.floor_le (by positivity)
    have hexp_sum : (κ : ℝ) *
        (1.26 * ((m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ)))) ≤
        1.26 * (112 / 1123) * δ := by
      have hm_le : (m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ)) ≤
          δ * ε ^ 2 / 1123 := by linarith
      calc (κ : ℝ) * (1.26 * ((m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ))))
          ≤ (112 / ε ^ 2) * (1.26 * (δ * ε ^ 2 / 1123)) :=
            mul_le_mul hκ_ub (mul_le_mul_of_nonneg_left hm_le (by norm_num))
              (by positivity) (by positivity)
        _ = 1.26 * (112 / 1123) * δ := by field_simp
    calc (discreteStreamMeasure u).real (⋃ k ∈ Finset.Icc 1 κ, {ω | sctRejectsAt m δ k ω})
        ≤ ∑ k ∈ Finset.Icc 1 κ, (discreteStreamMeasure u).real {ω | sctRejectsAt m δ k ω} := hsub
      _ ≤ (12 / 11 : ℝ) * (2 * (δ / 2.6) + 1.26 * (112 / 1123) * δ) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left
            (add_le_add (by linarith) hexp_sum) (by norm_num))
      _ = ((12 / 11 : ℝ) * (2 / 2.6 + 1.26 * (112 / 1123))) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by norm_num) hδ0.le
      _ = δ := one_mul δ

/-- Type II (miss-detection) probability bound: for any alternative `p ∈ discreteAltSet m ε`,
SCT fails to reject with probability at most `δ`. -/
theorem sct_miss_detection_le {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ} [NeZero m] (hm : sctMinSupport ε δ < m)
    (hmε : 80 * (m : ℝ) ^ (-1 / 8 : ℝ) ≤ ε) {p : PMF (Fin m)} (hp : p ∈ discreteAltSet m ε) :
    (discreteStreamMeasure p).real {ω | sctDecision m ε δ ω = false} ≤ δ := by
  set u := PMF.uniformFintype (Fin m)
  set γ := tvDist p.toMeasure u.toMeasure
  set κ := sctMaxEpoch ε
  have hε_lt_γ : ε < γ := mem_discreteAltSet_iff.mp hp
  have hγ_le2 : γ ≤ 2 := tvDist_pmf_le_two p u
  have hγ_pos : 0 < γ := lt_trans hε hε_lt_γ
  have hκ_alt : (108 : ℝ) / γ ^ 2 ≤ κ := by
    have h4 : (1 : ℝ) ≤ 4 / γ ^ 2 := (one_le_div (sq_pos_of_pos hγ_pos)).mpr (by nlinarith)
    have h112 : 112 / γ ^ 2 < 112 / ε ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos hε) (by nlinarith)
    have hfl : 112 / ε ^ 2 - 1 < (κ : ℝ) := by
      dsimp only [κ]; rw [sctMaxEpoch_def]; exact Nat.sub_one_lt_floor _
    linarith [show 108 / γ ^ 2 + 4 / γ ^ 2 = 112 / γ ^ 2 by ring]
  have hκ_ge27 : (27 : ℝ) ≤ κ := by
    have h27 : (27 : ℝ) ≤ 108 / γ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hγ_pos)]; nlinarith
    linarith
  have hκ1 : 1 ≤ κ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (κ : ℝ))
  have hsub : {ω : ℕ → Fin m | sctDecision m ε δ ω = false} ⊆
      {ω : ℕ → Fin m | ¬ sctRejectsAt m δ κ ω} := by
    intro ω hfalse hrej
    have hle : sctStopEpoch m ε δ ω ≤ κ := sctStopEpoch_le_of_rejectsAt hκ1 le_rfl hrej
    have htrue : sctDecision m ε δ ω = true := sctDecision_eq_true_iff_stopEpoch_le.mpr hle
    simp [htrue] at hfalse
  have hmono : (discreteStreamMeasure p).real {ω | sctDecision m ε δ ω = false} ≤
      (discreteStreamMeasure p).real {ω | ¬ sctRejectsAt m δ κ ω} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hmd := sct_epoch_miss_detection_le hε hδ0 hδ1 hm hmε hp hκ1 le_rfl hκ_alt
  obtain ⟨hm1000, hn1, _, hm_spec⟩ := sctEpochSamples_div_le_of_params hε hδ0 hδ1 hm hmε hκ1 le_rfl
  obtain ⟨_, _, hsqrt_m⟩ := sctEpochSamples_bounds hm1000 hδ0 hδ1 hκ1
  have hexp_pre : Real.exp (1 / (12 * (sctEpochSamples m δ κ : ℝ))) ≤ 12 / 11 := by
    have hle : 1 / (12 * (sctEpochSamples m δ κ : ℝ)) ≤ 1 / 12 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by linarith [show (1 : ℝ) ≤ sctEpochSamples m δ κ by exact_mod_cast hn1])
    exact (Real.exp_le_exp.mpr hle).trans exp_one_twelfth_le
  have hpow_le : ((κ : ℝ) + 2 / δ) ^ (-2.5 : ℝ) ≤ δ / 4 := by
    have ha2 : 2 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hle1 : ((κ : ℝ) + 2 / δ) ^ (-2.5 : ℝ) ≤ (2 / δ) ^ (-2.5 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have hle2 : (2 / δ) ^ (-2.5 : ℝ) ≤ (2 / δ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have heq : (2 / δ) ^ (-2 : ℝ) = δ ^ 2 / 4 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
      field_simp; ring
    have hδsq : δ ^ 2 ≤ δ := by nlinarith
    linarith
  have hsqrt_le : Real.sqrt (Real.pi * (sctEpochSamples m δ κ : ℝ) / 2) *
      Real.exp (-0.25 * (sctEpochSamples m δ κ : ℝ)) ≤
      1.26 * (4 / 1123 * δ) := by
    have hanti : (sctEpochSamples m δ κ : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-0.25 * (sctEpochSamples m δ κ : ℝ)) ≤
        (Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ)) := by
      have hm8 : 8 ≤ Real.sqrt (m : ℝ) := by
        rw [Real.le_sqrt' (by norm_num)]
        exact_mod_cast (by omega : 64 ≤ m)
      exact rpow_exp_neg_quarter_antitone (p := (1 / 2 : ℝ)) (by norm_num)
        hm8 (hm8.trans hsqrt_m) hsqrt_m
    have hr1 : Real.sqrt (sctEpochSamples m δ κ : ℝ) =
        (sctEpochSamples m δ κ : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hr2 : (Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num
    have hpi2 : Real.sqrt (Real.pi * (sctEpochSamples m δ κ : ℝ) / 2) =
        Real.sqrt (Real.pi / 2) * Real.sqrt (sctEpochSamples m δ κ : ℝ) := by
      rw [show Real.pi * (sctEpochSamples m δ κ : ℝ) / 2 =
        (Real.pi / 2) * (sctEpochSamples m δ κ : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
    have hm_le : (m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ)) ≤ 4 / 1123 * δ := by
      have hε2 : ε ^ 2 ≤ 4 := by nlinarith
      have hδε : δ * ε ^ 2 ≤ 4 * δ := by nlinarith
      linarith
    rw [hpi2, mul_assoc, hr1]
    calc Real.sqrt (Real.pi / 2) *
          ((sctEpochSamples m δ κ : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-0.25 * (sctEpochSamples m δ κ : ℝ)))
        ≤ 1.26 * ((Real.sqrt (m : ℝ)) ^ (1 / 2 : ℝ) *
            Real.exp (-0.25 * Real.sqrt (m : ℝ))) :=
          mul_le_mul sqrt_pi_div_two_le hanti (by positivity) (by norm_num)
      _ = 1.26 * ((m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ))) := by rw [hr2]
      _ ≤ 1.26 * (4 / 1123 * δ) := mul_le_mul_of_nonneg_left hm_le (by norm_num)
  calc (discreteStreamMeasure p).real {ω | sctDecision m ε δ ω = false}
      ≤ (discreteStreamMeasure p).real {ω | ¬ sctRejectsAt m δ κ ω} := hmono
    _ ≤ (12 / 11 : ℝ) * (2 * (δ / 4) + 1.26 * (4 / 1123 * δ)) :=
        hmd.trans (mul_le_mul hexp_pre (add_le_add (by linarith) hsqrt_le) (by positivity)
          (by norm_num))
    _ = ((12 / 11 : ℝ) * (1 / 2 + 1.26 * (4 / 1123))) * δ := by ring
    _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by norm_num) hδ0.le
    _ = δ := one_mul δ

/-! ### Expected Sample Complexity under `H₀` and `H₁` -/

/-- Expected sample complexity under `H₀`: `E_u[Γ] ≤ 464 (√m / ε²) √log(1/ε + 1/δ)`. -/
theorem sct_expected_samples_h0 {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {m : ℕ} [NeZero m] (hm : sctMinSupport ε δ < m)
    (hmε : 80 * (m : ℝ) ^ (-1 / 8 : ℝ) ≤ ε) :
    ∫ ω, (sctSampleCount m ε δ ω : ℝ) ∂(discreteStreamMeasure (PMF.uniformFintype (Fin m))) ≤
      464 * (Real.sqrt (m : ℝ) / ε ^ 2) * Real.sqrt (Real.log (1 / ε + 1 / δ)) := by
  set u := PMF.uniformFintype (Fin m)
  set κ := sctMaxEpoch ε
  have hκ1 : 1 ≤ κ := by
    dsimp only [κ]
    rw [sctMaxEpoch_def, Nat.one_le_floor_iff, le_div_iff₀ (sq_pos_of_pos hε)]
    nlinarith
  have hκ_ub : (κ : ℝ) ≤ 112 / ε ^ 2 := by
    dsimp only [κ]; rw [sctMaxEpoch_def]; exact Nat.floor_le (by positivity)
  have hpt : ∀ ω : ℕ → Fin m, (sctSampleCount m ε δ ω : ℝ) ≤ (sctEpochSamples m δ κ : ℝ) := by
    intro ω
    rw [sctSampleCount_def]
    split_ifs with hstop
    · exact Nat.cast_le.mpr (sctEpochSamples_mono hδ0 hstop)
    · exact le_rfl
  have hint : Integrable (fun ω : ℕ → Fin m ↦ (sctSampleCount m ε δ ω : ℝ))
      (discreteStreamMeasure u) := by
    have hmeas : Measurable (fun ω : ℕ → Fin m ↦ (sctSampleCount m ε δ ω : ℝ)) :=
      measurable_from_top.comp (measurable_sctSampleCount ε δ)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (sctEpochSamples m δ κ : ℝ)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hpt ω
  have hint_le : ∫ ω, (sctSampleCount m ε δ ω : ℝ) ∂(discreteStreamMeasure u) ≤
      (sctEpochSamples m δ κ : ℝ) := by
    calc ∫ ω, (sctSampleCount m ε δ ω : ℝ) ∂(discreteStreamMeasure u)
        ≤ ∫ _ω : ℕ → Fin m, (sctEpochSamples m δ κ : ℝ) ∂(discreteStreamMeasure u) :=
          integral_mono hint (integrable_const _) hpt
      _ = (sctEpochSamples m δ κ : ℝ) := by
          rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  obtain ⟨hm1000, _, _, _⟩ := sctEpochSamples_div_le_of_params hε hδ0 hδ1 hm hmε hκ1 le_rfl
  obtain ⟨_, hn_ub, _⟩ := sctEpochSamples_bounds hm1000 hδ0 hδ1 hκ1
  have hlog_le : Real.log ((κ : ℝ) + 2 / δ) ≤ 14.5 * Real.log (1 / ε + 1 / δ) := by
    have h1 := Real.log_le_log (by positivity)
      (by linarith : (κ : ℝ) + 2 / δ ≤ 112 / ε ^ 2 + 2 / δ)
    exact h1.trans (log_div_add_two_div_le hε hε2 hδ0 hδ1)
  have hsqrt_le : Real.sqrt ((m : ℝ) * Real.log ((κ : ℝ) + 2 / δ)) ≤
      4 * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (1 / ε + 1 / δ)) := by
    have hlog_nn : 0 ≤ Real.log (1 / ε + 1 / δ) := log_inv_add_inv_nonneg hε hε2 hδ0 hδ1
    calc Real.sqrt ((m : ℝ) * Real.log ((κ : ℝ) + 2 / δ))
        ≤ Real.sqrt ((m : ℝ) * (16 * Real.log (1 / ε + 1 / δ))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg m))
      _ = Real.sqrt (m : ℝ) * (Real.sqrt 16 * Real.sqrt (Real.log (1 / ε + 1 / δ))) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_mul (by norm_num)]
      _ = 4 * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (1 / ε + 1 / δ)) := by
          rw [show Real.sqrt 16 = 4 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          ring
  calc ∫ ω, (sctSampleCount m ε δ ω : ℝ) ∂(discreteStreamMeasure u)
      ≤ (sctEpochSamples m δ κ : ℝ) := hint_le
    _ ≤ 1.035 * (κ : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((κ : ℝ) + 2 / δ)) := hn_ub
    _ ≤ 1.035 * (112 / ε ^ 2) * (4 * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (1 / ε + 1 / δ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hκ_ub (by norm_num)) hsqrt_le (Real.sqrt_nonneg _)
          (by positivity)
    _ ≤ 464 * (Real.sqrt (m : ℝ) / ε ^ 2) * Real.sqrt (Real.log (1 / ε + 1 / δ)) := by
        have hnn : 0 ≤ Real.sqrt (m : ℝ) / ε ^ 2 * Real.sqrt (Real.log (1 / ε + 1 / δ)) :=
          by positivity
        linarith [show 1.035 * (112 / ε ^ 2) *
          (4 * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (1 / ε + 1 / δ))) =
          463.68 * (Real.sqrt (m : ℝ) / ε ^ 2 * Real.sqrt (Real.log (1 / ε + 1 / δ))) by ring,
          show 464 * (Real.sqrt (m : ℝ) / ε ^ 2) * Real.sqrt (Real.log (1 / ε + 1 / δ)) =
          464 * (Real.sqrt (m : ℝ) / ε ^ 2 * Real.sqrt (Real.log (1 / ε + 1 / δ))) by ring]

/-- Adaptive expected sample complexity under any alternative `p ∈ discreteAltSet m ε`:
`E_p[Γ] ≤ 600 (√m / γ²) √log(1/γ + 1/δ)`. -/
theorem sct_expected_samples_h1 {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ} [NeZero m] (hm : sctMinSupport ε δ < m)
    (hmε : 80 * (m : ℝ) ^ (-1 / 8 : ℝ) ≤ ε) {p : PMF (Fin m)} (hp : p ∈ discreteAltSet m ε) :
    ∫ ω, (sctSampleCount m ε δ ω : ℝ) ∂(discreteStreamMeasure p) ≤
      600 * (Real.sqrt (m : ℝ) /
        (tvDist p.toMeasure (PMF.uniformFintype (Fin m)).toMeasure) ^ 2) *
        Real.sqrt (Real.log
          (1 / tvDist p.toMeasure (PMF.uniformFintype (Fin m)).toMeasure + 1 / δ)) := by
  set u := PMF.uniformFintype (Fin m)
  set γ := tvDist p.toMeasure u.toMeasure
  set κ := sctMaxEpoch ε
  set k₀ := Nat.ceil (108 / γ ^ 2)
  set n : ℕ → ℕ := fun k ↦ sctEpochSamples m δ k
  have hε_lt_γ : ε < γ := mem_discreteAltSet_iff.mp hp
  have hγ_le2 : γ ≤ 2 := tvDist_pmf_le_two p u
  have hγ_pos : 0 < γ := lt_trans hε hε_lt_γ
  have hk₀_alt : (108 : ℝ) / γ ^ 2 ≤ k₀ := Nat.le_ceil _
  have hk₀_ge27 : 27 ≤ k₀ := by
    have h27 : (27 : ℝ) ≤ 108 / γ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hγ_pos)]; nlinarith
    exact_mod_cast (h27.trans hk₀_alt)
  have hk₀_pos : 1 ≤ k₀ := by omega
  have hk₀_ub : (k₀ : ℝ) ≤ 112 / γ ^ 2 := by
    have h1 : (k₀ : ℝ) < 108 / γ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h4 : (1 : ℝ) ≤ 4 / γ ^ 2 := (one_le_div (sq_pos_of_pos hγ_pos)).mpr (by nlinarith)
    linarith [show 108 / γ ^ 2 + 4 / γ ^ 2 = 112 / γ ^ 2 by ring]
  have hk₀_le_κ : k₀ ≤ κ := by
    dsimp only [κ]
    rw [sctMaxEpoch_def]
    refine Nat.le_floor ?_
    have h112 : 112 / γ ^ 2 < 112 / ε ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos hε) (by nlinarith)
    exact hk₀_ub.trans h112.le
  have hκ_pos : 1 ≤ κ := hk₀_pos.trans hk₀_le_κ
  obtain ⟨hm1000, _, _, hm_spec⟩ :=
    sctEpochSamples_div_le_of_params hε hδ0 hδ1 hm hmε hκ_pos le_rfl
  have hn_diff_nn : ∀ k : ℕ, 0 ≤ (n (k + 1) : ℝ) - n k := fun k ↦
    sub_nonneg.mpr (Nat.cast_le.mpr (sctEpochSamples_mono hδ0 (Nat.le_succ k)))
  let ind : ℕ → (ℕ → Fin m) → ℝ := fun k ω ↦
    {ω' : ℕ → Fin m | ¬ sctRejectsAt m δ k ω'}.indicator (1 : (ℕ → Fin m) → ℝ) ω
  have hind_nn : ∀ k ω, 0 ≤ ind k ω := fun k ω ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hpt_tele : ∀ ω : ℕ → Fin m,
      (sctSampleCount m ε δ ω : ℝ) ≤
        (n k₀ : ℝ) + ∑ k ∈ Finset.Ico k₀ κ, ((n (k + 1) : ℝ) - n k) * ind k ω := fun ω ↦ by
    set K := sctStopEpoch m ε δ ω
    have hterm_nn : ∀ k ∈ Finset.Ico k₀ κ,
        0 ≤ ((n (k + 1) : ℝ) - n k) * ind k ω :=
      fun k _ ↦ mul_nonneg (hn_diff_nn k) (hind_nn k ω)
    by_cases hK_le : K ≤ k₀
    · have hsc_le : (sctSampleCount m ε δ ω : ℝ) ≤ n k₀ := by
        rw [sctSampleCount_def]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hK_le.trans hk₀_le_κ) h)]
        exact Nat.cast_le.mpr (sctEpochSamples_mono hδ0 hK_le)
      linarith [Finset.sum_nonneg hterm_nn]
    · push Not at hK_le
      by_cases hK_κ : K ≤ κ
      · have hsc_eq : (sctSampleCount m ε δ ω : ℝ) = n K := by
          rw [sctSampleCount_def, ite_eq_left_iff.mpr (fun h ↦ absurd hK_κ h)]
        have hIco_sub : Finset.Ico k₀ K ⊆ Finset.Ico k₀ κ := Finset.Ico_subset_Ico_right hK_κ
        have hsum_sub : ∑ k ∈ Finset.Ico k₀ K, ((n (k + 1) : ℝ) - n k) ≤
            ∑ k ∈ Finset.Ico k₀ κ, ((n (k + 1) : ℝ) - n k) * ind k ω := by
          refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans_le
            (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun k _ _ ↦ hterm_nn k (by assumption))
          rw [Finset.mem_Ico] at hk
          have hnot : ¬ sctRejectsAt m δ k ω := fun hrej ↦ by
            have := sctStopEpoch_le_of_rejectsAt (hk₀_pos.trans hk.1) (hk.2.le.trans hK_κ) hrej
            omega
          dsimp only [ind]
          rw [indicator_of_mem (show ω ∈ {ω' | ¬ sctRejectsAt m δ k ω'} from hnot), Pi.one_apply,
            mul_one]
        have htel : ∑ k ∈ Finset.Ico k₀ K, ((n (k + 1) : ℝ) - n k) = (n K : ℝ) - n k₀ := by
          rw [Finset.sum_Ico_eq_sum_range]
          have hcon : ∑ i ∈ Finset.range (K - k₀), ((n (k₀ + i + 1) : ℝ) - n (k₀ + i)) =
              (n (k₀ + (K - k₀)) : ℝ) - n k₀ :=
            Finset.sum_range_sub (fun i ↦ (n (k₀ + i) : ℝ)) (K - k₀)
          rw [Nat.add_sub_of_le hK_le.le] at hcon
          simpa [add_assoc] using hcon
        linarith
      · have hsc_eq : (sctSampleCount m ε δ ω : ℝ) = n κ := by
          rw [sctSampleCount_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hK_κ)]
        have hsum_eq : ∑ k ∈ Finset.Ico k₀ κ, ((n (k + 1) : ℝ) - n k) * ind k ω =
            (n κ : ℝ) - n k₀ := by
          have h1 : ∑ k ∈ Finset.Ico k₀ κ, ((n (k + 1) : ℝ) - n k) * ind k ω =
              ∑ k ∈ Finset.Ico k₀ κ, ((n (k + 1) : ℝ) - n k) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_Ico] at hk
            have hnot : ¬ sctRejectsAt m δ k ω := fun hrej ↦ by
              have := sctStopEpoch_le_of_rejectsAt (hk₀_pos.trans hk.1) hk.2.le hrej
              omega
            dsimp only [ind]
            rw [indicator_of_mem (show ω ∈ {ω' | ¬ sctRejectsAt m δ k ω'} from hnot), Pi.one_apply,
              mul_one]
          rw [h1, Finset.sum_Ico_eq_sum_range]
          have hcon : ∑ i ∈ Finset.range (κ - k₀), ((n (k₀ + i + 1) : ℝ) - n (k₀ + i)) =
              (n (k₀ + (κ - k₀)) : ℝ) - n k₀ :=
            Finset.sum_range_sub (fun i ↦ (n (k₀ + i) : ℝ)) (κ - k₀)
          rw [Nat.add_sub_of_le hk₀_le_κ] at hcon
          simpa [add_assoc] using hcon
        linarith
  have hint_sc : Integrable (fun ω : ℕ → Fin m ↦ (sctSampleCount m ε δ ω : ℝ))
      (discreteStreamMeasure p) := by
    have hmeas : Measurable (fun ω : ℕ → Fin m ↦ (sctSampleCount m ε δ ω : ℝ)) :=
      measurable_from_top.comp (measurable_sctSampleCount ε δ)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (n κ : ℝ) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), sctSampleCount_def]
    split_ifs with hstop
    · exact Nat.cast_le.mpr (sctEpochSamples_mono hδ0 hstop)
    · exact le_rfl
  have hint_ind : ∀ k : ℕ, Integrable
      (fun ω : ℕ → Fin m ↦ ((n (k + 1) : ℝ) - n k) * ind k ω) (discreteStreamMeasure p) :=
    fun k ↦ ((integrable_const (1 : ℝ)).indicator (measurable_sctRejectsAt δ k).compl).const_mul _
  have hint_sum : ∀ s : Finset ℕ, Integrable
      (fun ω : ℕ → Fin m ↦ ∑ k ∈ s, ((n (k + 1) : ℝ) - n k) * ind k ω)
      (discreteStreamMeasure p) := fun s ↦ by
    induction s using Finset.induction with
    | empty =>
        simp only [Finset.sum_empty]
        exact integrable_zero _ _ _
    | @insert a s ha ih =>
        have hadd : (fun ω : ℕ → Fin m ↦ ∑ k ∈ insert a s, ((n (k + 1) : ℝ) - n k) * ind k ω) =
            (fun ω ↦ ((n (a + 1) : ℝ) - n a) * ind a ω) +
              (fun ω ↦ ∑ k ∈ s, ((n (k + 1) : ℝ) - n k) * ind k ω) := by
          ext ω; exact Finset.sum_insert ha
        rw [hadd]
        exact (hint_ind a).add ih
  have hint_sum_eq : ∀ s : Finset ℕ,
      ∫ ω, (∑ k ∈ s, ((n (k + 1) : ℝ) - n k) * ind k ω) ∂(discreteStreamMeasure p) =
        ∑ k ∈ s, ∫ ω, ((n (k + 1) : ℝ) - n k) * ind k ω ∂(discreteStreamMeasure p) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [integral_add (hint_ind a) (hint_sum s), ih]
  have hint_sum_fun : Integrable (fun ω : ℕ → Fin m ↦ (n k₀ : ℝ) +
      ∑ k ∈ Finset.Ico k₀ κ, ((n (k + 1) : ℝ) - n k) * ind k ω) (discreteStreamMeasure p) :=
    (integrable_const _).add (hint_sum _)
  have hint_tele : ∫ ω, (sctSampleCount m ε δ ω : ℝ) ∂(discreteStreamMeasure p) ≤
      (n k₀ : ℝ) + ∑ k ∈ Finset.Ico k₀ κ, ((n (k + 1) : ℝ) - n k) *
        (discreteStreamMeasure p).real {ω | ¬ sctRejectsAt m δ k ω} := by
    refine (integral_mono hint_sc hint_sum_fun hpt_tele).trans_eq ?_
    rw [integral_add (integrable_const _) (hint_sum _),
      integral_const, smul_eq_mul, probReal_univ, one_mul, hint_sum_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    exact integral_indicator_one (measurable_sctRejectsAt δ k).compl
  have hsum_Icc : ∑ k ∈ Finset.Ico k₀ κ, ((n (k + 1) : ℝ) - n k) *
      (discreteStreamMeasure p).real {ω | ¬ sctRejectsAt m δ k ω} ≤
      3 * ∑ k ∈ Finset.Icc k₀ κ, (n k : ℝ) *
        (discreteStreamMeasure p).real {ω | ¬ sctRejectsAt m δ k ω} := by
    have hstep1 : ∑ k ∈ Finset.Ico k₀ κ, ((n (k + 1) : ℝ) - n k) *
        (discreteStreamMeasure p).real {ω | ¬ sctRejectsAt m δ k ω} ≤
        ∑ k ∈ Finset.Ico k₀ κ, 3 * ((n k : ℝ) *
          (discreteStreamMeasure p).real {ω | ¬ sctRejectsAt m δ k ω}) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have h3 : (n (k + 1) : ℝ) - n k ≤ 3 * (n k : ℝ) := by
        have h3' : (n (k + 1) : ℝ) ≤ 3 * (n k : ℝ) := by
          exact_mod_cast sctEpochSamples_succ_le_three_mul hδ0 hδ1 (hk₀_pos.trans hk.1)
        linarith [show (0 : ℝ) ≤ n k by positivity]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 measureReal_nonneg
    have hsub : Finset.Ico k₀ κ ⊆ Finset.Icc k₀ κ := Finset.Ico_subset_Icc_self
    refine hstep1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by positivity
  have htail_bound : ∑ k ∈ Finset.Icc k₀ κ, (n k : ℝ) *
      (discreteStreamMeasure p).real {ω | ¬ sctRejectsAt m δ k ω} ≤
      (12 / 11 : ℝ) * (2 * (1.035 * Real.sqrt (m : ℝ) * (2 * 1.4)) +
        1.26 * (9 * (4 / 1123 * Real.sqrt (m : ℝ)))) := by
    have hterm : ∀ k ∈ Finset.Icc k₀ κ, (n k : ℝ) *
        (discreteStreamMeasure p).real {ω | ¬ sctRejectsAt m δ k ω} ≤
        (12 / 11 : ℝ) * (2 * (1.035 * Real.sqrt (m : ℝ) *
            (Real.sqrt (Real.log ((k : ℝ) + 2 / δ)) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ))) +
          1.26 * ((n k : ℝ) ^ (1.5 : ℝ) * Real.exp (-0.25 * (n k : ℝ)))) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have hk1' : 1 ≤ k := hk₀_pos.trans hk.1
      have hk_alt' : (108 : ℝ) / γ ^ 2 ≤ k :=
        hk₀_alt.trans (by exact_mod_cast hk.1)
      have hmd := sct_epoch_miss_detection_le hε hδ0 hδ1 hm hmε hp hk1' hk.2 hk_alt'
      obtain ⟨_, hn_ub', _⟩ := sctEpochSamples_bounds hm1000 hδ0 hδ1 hk1'
      have hn_pos' : 1 ≤ n k := sctEpochSamples_pos (by omega) hδ0 hδ1 hk1'
      have hexp_pre : Real.exp (1 / (12 * (n k : ℝ))) ≤ 12 / 11 := by
        have hle : 1 / (12 * (n k : ℝ)) ≤ 1 / 12 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (by linarith [show (1 : ℝ) ≤ n k by exact_mod_cast hn_pos'])
        exact (Real.exp_le_exp.mpr hle).trans exp_one_twelfth_le
      have hpow_term : (n k : ℝ) * ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ) ≤
          1.035 * Real.sqrt (m : ℝ) *
            (Real.sqrt (Real.log ((k : ℝ) + 2 / δ)) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ)) := by
        have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2 / δ) :=
          (by norm_num : (0 : ℝ) ≤ 1).trans (log_add_two_div_gt_one hδ0 hδ1 hk1').le
        have harg_pos : 0 < (k : ℝ) + 2 / δ := by positivity
        have hk_le_arg : (k : ℝ) ≤ (k : ℝ) + 2 / δ := by linarith [show 0 < 2 / δ by positivity]
        have hn_split : (n k : ℝ) ≤ 1.035 * Real.sqrt (m : ℝ) *
            Real.sqrt (Real.log ((k : ℝ) + 2 / δ)) * ((k : ℝ) + 2 / δ) := by
          calc (n k : ℝ) ≤ 1.035 * (k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)) :=
                hn_ub'
            _ = 1.035 * Real.sqrt (m : ℝ) * Real.sqrt (Real.log ((k : ℝ) + 2 / δ)) * (k : ℝ) := by
                rw [Real.sqrt_mul (Nat.cast_nonneg m)]; ring
            _ ≤ 1.035 * Real.sqrt (m : ℝ) * Real.sqrt (Real.log ((k : ℝ) + 2 / δ)) *
                  ((k : ℝ) + 2 / δ) := by gcongr
        have hrpow_id : ((k : ℝ) + 2 / δ) * ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ) =
            1 / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ) := by
          calc ((k : ℝ) + 2 / δ) * ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ)
              = ((k : ℝ) + 2 / δ) ^ (1 : ℝ) * ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ) := by
                rw [Real.rpow_one]
            _ = ((k : ℝ) + 2 / δ) ^ (1 + (-2.5 : ℝ)) := (Real.rpow_add harg_pos _ _).symm
            _ = ((k : ℝ) + 2 / δ) ^ (-(1.5 : ℝ)) := by norm_num
            _ = 1 / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ) := by
                rw [Real.rpow_neg harg_pos.le, one_div]
        calc (n k : ℝ) * ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ)
            ≤ (1.035 * Real.sqrt (m : ℝ) * Real.sqrt (Real.log ((k : ℝ) + 2 / δ)) *
                ((k : ℝ) + 2 / δ)) * ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ) := by gcongr
          _ = 1.035 * Real.sqrt (m : ℝ) * Real.sqrt (Real.log ((k : ℝ) + 2 / δ)) *
                (((k : ℝ) + 2 / δ) * ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ)) := by ring
          _ = 1.035 * Real.sqrt (m : ℝ) *
                (Real.sqrt (Real.log ((k : ℝ) + 2 / δ)) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ)) := by
              rw [hrpow_id]; ring
      have hexp_term : (n k : ℝ) * (Real.sqrt (Real.pi * (n k : ℝ) / 2) *
            Real.exp (-0.25 * (n k : ℝ))) ≤
          1.26 * ((n k : ℝ) ^ (1.5 : ℝ) * Real.exp (-0.25 * (n k : ℝ))) := by
        have hpi2 : Real.sqrt (Real.pi * (n k : ℝ) / 2) =
            Real.sqrt (Real.pi / 2) * Real.sqrt (n k : ℝ) := by
          rw [show Real.pi * (n k : ℝ) / 2 = (Real.pi / 2) * (n k : ℝ) by ring,
            Real.sqrt_mul (by positivity)]
        have hr15 : (n k : ℝ) * Real.sqrt (n k : ℝ) = (n k : ℝ) ^ (1.5 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg _) (by norm_num)]
          norm_num
        rw [hpi2]
        calc (n k : ℝ) * (Real.sqrt (Real.pi / 2) * Real.sqrt (n k : ℝ) *
              Real.exp (-0.25 * (n k : ℝ)))
            = Real.sqrt (Real.pi / 2) * (((n k : ℝ) * Real.sqrt (n k : ℝ)) *
                Real.exp (-0.25 * (n k : ℝ))) := by ring
          _ = Real.sqrt (Real.pi / 2) * ((n k : ℝ) ^ (1.5 : ℝ) *
                Real.exp (-0.25 * (n k : ℝ))) := by rw [hr15]
          _ ≤ 1.26 * ((n k : ℝ) ^ (1.5 : ℝ) * Real.exp (-0.25 * (n k : ℝ))) :=
              mul_le_mul_of_nonneg_right sqrt_pi_div_two_le (by positivity)
      calc (n k : ℝ) * (discreteStreamMeasure p).real {ω | ¬ sctRejectsAt m δ k ω}
          ≤ (n k : ℝ) * (Real.exp (1 / (12 * (n k : ℝ))) *
              (2 * ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ) +
                Real.sqrt (Real.pi * (n k : ℝ) / 2) * Real.exp (-0.25 * (n k : ℝ)))) :=
            mul_le_mul_of_nonneg_left hmd (Nat.cast_nonneg _)
        _ ≤ (12 / 11 : ℝ) * (2 * ((n k : ℝ) * ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ)) +
              (n k : ℝ) *
                (Real.sqrt (Real.pi * (n k : ℝ) / 2) * Real.exp (-0.25 * (n k : ℝ)))) := by
            have heq : (n k : ℝ) * (Real.exp (1 / (12 * (n k : ℝ))) *
                (2 * ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ) +
                  Real.sqrt (Real.pi * (n k : ℝ) / 2) * Real.exp (-0.25 * (n k : ℝ)))) =
                Real.exp (1 / (12 * (n k : ℝ))) *
                  (2 * ((n k : ℝ) * ((k : ℝ) + 2 / δ) ^ (-2.5 : ℝ)) +
                    (n k : ℝ) * (Real.sqrt (Real.pi * (n k : ℝ) / 2) *
                      Real.exp (-0.25 * (n k : ℝ)))) := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right hexp_pre (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (by linarith) hexp_term) (by norm_num)
    have hpow_sum : ∑ k ∈ Finset.Icc k₀ κ,
        Real.sqrt (Real.log ((k : ℝ) + 2 / δ)) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ) ≤ 2 * 1.4 := by
      have ha2 : 2 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
      have h1 := sum_sqrt_log_div_pow_le ha2 hk₀_pos κ
      set X := (k₀ : ℝ) - 1 + 2 / δ
      have hX28 : 28 ≤ X := by
        have hk27 : (27 : ℝ) ≤ k₀ := by exact_mod_cast hk₀_ge27
        dsimp [X]; linarith
      have hlog_X : Real.log X ≤ Real.sqrt X := real_log_le_sqrt (by linarith)
      have hsqrt_X5 : 5 ≤ Real.sqrt X := by
        rw [Real.le_sqrt' (by norm_num)]; linarith
      have hfrac : (Real.log X + 2) / Real.sqrt X ≤ 1.4 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc ∑ k ∈ Finset.Icc k₀ κ,
            Real.sqrt (Real.log ((k : ℝ) + 2 / δ)) / ((k : ℝ) + 2 / δ) ^ (1.5 : ℝ)
          ≤ 2 * ((Real.log X + 2) / Real.sqrt X) := by rw [← mul_div_assoc]; exact h1
        _ ≤ 2 * 1.4 := by linarith
    have hexp_sum : ∑ k ∈ Finset.Icc k₀ κ, (n k : ℝ) ^ (1.5 : ℝ) * Real.exp (-0.25 * (n k : ℝ)) ≤
        9 * (4 / 1123 * Real.sqrt (m : ℝ)) := by
      have hstrict : ∀ k, k₀ ≤ k → n k + 1 ≤ n (k + 1) := fun k hk ↦
        sctEpochSamples_strictMono_succ (by omega) hδ0 hδ1 (hk₀_pos.trans hk)
      have hsum1 := sum_comp_le_sum_Icc_of_strictMono (f := n)
        (g := fun j : ℕ ↦ (j : ℝ) ^ (1.5 : ℝ) * Real.exp (-0.25 * (j : ℝ)))
        (k₀ := k₀) (N := κ) hstrict (fun j ↦ by positivity)
      obtain ⟨_, _, hsqrt_m0⟩ := sctEpochSamples_bounds hm1000 hδ0 hδ1 hk₀_pos
      have hn0_ge16 : 16 ≤ n k₀ := by
        have hm16 : (16 : ℝ) ≤ Real.sqrt (m : ℝ) := by
          rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 256 ≤ m)
        exact_mod_cast (hm16.trans hsqrt_m0)
      have hsum2 := sum_rpow_exp_neg_quarter_le (p := (1.5 : ℝ)) (by norm_num) (by norm_num)
        hn0_ge16 (n κ)
      have hm8 : 8 ≤ Real.sqrt (m : ℝ) := by
        rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 64 ≤ m)
      have hanti : (n k₀ : ℝ) ^ (1.5 : ℝ) * Real.exp (-0.25 * (n k₀ : ℝ)) ≤
          (Real.sqrt (m : ℝ)) ^ (1.5 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ)) :=
        rpow_exp_neg_quarter_antitone (p := (1.5 : ℝ)) (by norm_num) hm8 (hm8.trans hsqrt_m0)
          hsqrt_m0
      have hr_id :
          (Real.sqrt (m : ℝ)) ^ (1.5 : ℝ) = Real.sqrt (m : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg m),
          ← Real.rpow_add (by exact_mod_cast (by omega : 0 < m))]
        congr 1; norm_num
      have hm_le : (m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ)) ≤ 4 / 1123 := by
        have hε2 : ε ^ 2 ≤ 4 := by nlinarith
        have hδε : δ * ε ^ 2 ≤ 4 := by nlinarith
        linarith
      calc ∑ k ∈ Finset.Icc k₀ κ, (n k : ℝ) ^ (1.5 : ℝ) * Real.exp (-0.25 * (n k : ℝ))
          ≤ ∑ j ∈ Finset.Icc (n k₀) (n κ), (j : ℝ) ^ (1.5 : ℝ) * Real.exp (-0.25 * (j : ℝ)) :=
            hsum1
        _ ≤ 9 * (n k₀ : ℝ) ^ (1.5 : ℝ) * Real.exp (-0.25 * (n k₀ : ℝ)) := hsum2
        _ = 9 * ((n k₀ : ℝ) ^ (1.5 : ℝ) * Real.exp (-0.25 * (n k₀ : ℝ))) := by ring
        _ ≤ 9 * ((Real.sqrt (m : ℝ)) ^ (1.5 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hanti (by norm_num)
        _ = 9 * (((m : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (m : ℝ))) *
              Real.sqrt (m : ℝ)) := by rw [hr_id]; ring
        _ ≤ 9 * (4 / 1123 * Real.sqrt (m : ℝ)) := by gcongr
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    gcongr
  obtain ⟨_, hn0_ub, _⟩ := sctEpochSamples_bounds hm1000 hδ0 hδ1 hk₀_pos
  have hlog_k0 : Real.log ((k₀ : ℝ) + 2 / δ) ≤ 14.5 * Real.log (1 / γ + 1 / δ) := by
    have h1 := Real.log_le_log (by positivity)
      (by linarith : (k₀ : ℝ) + 2 / δ ≤ 112 / γ ^ 2 + 2 / δ)
    exact h1.trans (log_div_add_two_div_le hγ_pos hγ_le2 hδ0 hδ1)
  have hsqrt_k0 : Real.sqrt ((m : ℝ) * Real.log ((k₀ : ℝ) + 2 / δ)) ≤
      4 * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (1 / γ + 1 / δ)) := by
    have hlog_nn : 0 ≤ Real.log (1 / γ + 1 / δ) := log_inv_add_inv_nonneg hγ_pos hγ_le2 hδ0 hδ1
    calc Real.sqrt ((m : ℝ) * Real.log ((k₀ : ℝ) + 2 / δ))
        ≤ Real.sqrt ((m : ℝ) * (16 * Real.log (1 / γ + 1 / δ))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg m))
      _ = Real.sqrt (m : ℝ) * (Real.sqrt 16 * Real.sqrt (Real.log (1 / γ + 1 / δ))) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_mul (by norm_num)]
      _ = 4 * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (1 / γ + 1 / δ)) := by
          rw [show Real.sqrt 16 = 4 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          ring
  set T : ℝ := (Real.sqrt (m : ℝ) / γ ^ 2) * Real.sqrt (Real.log (1 / γ + 1 / δ))
  have hn0_le_T : (n k₀ : ℝ) ≤ 463.68 * T := by
    calc (n k₀ : ℝ)
        ≤ 1.035 * (k₀ : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k₀ : ℝ) + 2 / δ)) := hn0_ub
      _ ≤ 1.035 * (112 / γ ^ 2) * (4 * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (1 / γ + 1 / δ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk₀_ub (by norm_num)) hsqrt_k0
            (Real.sqrt_nonneg _) (by positivity)
      _ = 463.68 * T := by dsimp [T]; ring
  have hsqrtm_le_T : Real.sqrt (m : ℝ) ≤ (4 / 0.63 : ℝ) * T := by
    have h1 : (1 : ℝ) ≤ 4 / γ ^ 2 := (one_le_div (sq_pos_of_pos hγ_pos)).mpr (by nlinarith)
    have h2 : (1 : ℝ) ≤ Real.sqrt (Real.log (1 / γ + 1 / δ)) / 0.63 :=
      (one_le_div (by norm_num)).mpr (sqrt_log_inv_add_ge hγ_pos hγ_le2 hδ0 hδ1)
    have h3 : (1 : ℝ) ≤ (4 / γ ^ 2) * (Real.sqrt (Real.log (1 / γ + 1 / δ)) / 0.63) :=
      one_le_mul_of_one_le_of_one_le h1 h2
    calc Real.sqrt (m : ℝ)
        = Real.sqrt (m : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (m : ℝ) *
            ((4 / γ ^ 2) * (Real.sqrt (Real.log (1 / γ + 1 / δ)) / 0.63)) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = (4 / 0.63 : ℝ) * T := by dsimp [T]; ring
  have hT_nn : 0 ≤ T := by dsimp [T]; positivity
  calc ∫ ω, (sctSampleCount m ε δ ω : ℝ) ∂(discreteStreamMeasure p)
      ≤ (n k₀ : ℝ) + 3 * ((12 / 11 : ℝ) * (2 * (1.035 * Real.sqrt (m : ℝ) * (2 * 1.4)) +
          1.26 * (9 * (4 / 1123 * Real.sqrt (m : ℝ))))) :=
        hint_tele.trans (add_le_add le_rfl (hsum_Icc.trans (mul_le_mul_of_nonneg_left htail_bound
          (by norm_num))))
    _ ≤ 463.68 * T + 3 * ((12 / 11 : ℝ) * (2 * (1.035 * (2 * 1.4)) +
          1.26 * (9 * (4 / 1123)))) * ((4 / 0.63 : ℝ) * T) := by
        have hrew : 3 * ((12 / 11 : ℝ) * (2 * (1.035 * Real.sqrt (m : ℝ) * (2 * 1.4)) +
            1.26 * (9 * (4 / 1123 * Real.sqrt (m : ℝ))))) =
            3 * ((12 / 11 : ℝ) * (2 * (1.035 * (2 * 1.4)) + 1.26 * (9 * (4 / 1123)))) *
              Real.sqrt (m : ℝ) := by ring
        rw [hrew]
        gcongr
    _ ≤ 600 * T := by linarith
    _ = 600 * (Real.sqrt (m : ℝ) / γ ^ 2) * Real.sqrt (Real.log (1 / γ + 1 / δ)) := by
        dsimp [T]; ring

/-! ### Theorem 1 (`\label{thm:sct_samp_complexity}`) -/

/-- Explicit-constant version of Theorem 1 (`\label{thm:sct_samp_complexity}`) with
`c₁ = 80`, `C₀ = 464`, and `C₁ = 600`. -/
theorem sct_sample_complexity_explicit {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {m : ℕ} [NeZero m] (hm : sctMinSupport ε δ < m)
    (hmε : 80 * (m : ℝ) ^ (-1 / 8 : ℝ) ≤ ε) :
    (1 - δ ≤ (discreteStreamMeasure (PMF.uniformFintype (Fin m))).real
        {ω | sctDecision m ε δ ω = false}) ∧
      (∫ ω, (sctSampleCount m ε δ ω : ℝ) ∂(discreteStreamMeasure (PMF.uniformFintype (Fin m))) ≤
        464 * (Real.sqrt (m : ℝ) / ε ^ 2) * Real.sqrt (Real.log (1 / ε + 1 / δ))) ∧
      (∀ p ∈ discreteAltSet m ε,
        (1 - δ ≤ (discreteStreamMeasure p).real {ω | sctDecision m ε δ ω = true}) ∧
        (∫ ω, (sctSampleCount m ε δ ω : ℝ) ∂(discreteStreamMeasure p) ≤
          600 * (Real.sqrt (m : ℝ) /
            (tvDist p.toMeasure (PMF.uniformFintype (Fin m)).toMeasure) ^ 2) *
            Real.sqrt (Real.log
              (1 / tvDist p.toMeasure (PMF.uniformFintype (Fin m)).toMeasure + 1 / δ)))) := by
  refine ⟨?_, sct_expected_samples_h0 hε hε2 hδ0 hδ1 hm hmε, fun p hp ↦ ⟨?_,
    sct_expected_samples_h1 hε hδ0 hδ1 hm hmε hp⟩⟩
  · have hcompl : {ω : ℕ → Fin m | sctDecision m ε δ ω = false} =
        {ω : ℕ → Fin m | sctDecision m ε δ ω = true}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff]
      cases sctDecision m ε δ ω <;> simp
    have hmeas : MeasurableSet {ω : ℕ → Fin m | sctDecision m ε δ ω = true} := by
      have heq : {ω : ℕ → Fin m | sctDecision m ε δ ω = true} =
          {ω : ℕ → Fin m | sctStopEpoch m ε δ ω ≤ sctMaxEpoch ε} := by
        ext ω; simp [sctDecision_def]
      rw [heq]
      exact measurableSet_le (measurable_sctStopEpoch ε δ) measurable_const
    rw [hcompl, Measure.real_def, prob_compl_eq_one_sub hmeas,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← Measure.real_def]
    linarith [sct_false_alarm_le hε hδ0 hδ1 hm hmε]
  · exact probReal_eq_true_ge_of_false_le (discreteStreamMeasure p)
      (measurableSet_sctDecision_false ε δ) (sct_miss_detection_le hε hδ0 hδ1 hm hmε hp)

/-- **Theorem 1 (`\label{thm:sct_samp_complexity}`):** for `m > m₀(ε, δ)` and
`ε = Ω(m^{-1/8})`, SCT achieves correct-detection probability at least `1 - δ` under both `H₀`
and `H₁`, with adaptive expected sample complexity `O(√m γ⁻² √log(1/γ + 1/δ))` under any
`p ∈ discreteAltSet m ε` at `ℓ₁`-distance `γ` and `O(√m ε⁻² √log(1/ε + 1/δ))` under `H₀`. -/
theorem sct_sample_complexity :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 2 → 0 < δ → δ < 1 →
        ∀ {m : ℕ} [NeZero m], sctMinSupport ε δ < m → c₁ * (m : ℝ) ^ (-1 / 8 : ℝ) ≤ ε →
          (1 - δ ≤ (discreteStreamMeasure (PMF.uniformFintype (Fin m))).real
              {ω | sctDecision m ε δ ω = false}) ∧
            (∫ ω, (sctSampleCount m ε δ ω : ℝ)
                ∂(discreteStreamMeasure (PMF.uniformFintype (Fin m))) ≤
              C₀ * (Real.sqrt (m : ℝ) / ε ^ 2) * Real.sqrt (Real.log (1 / ε + 1 / δ))) ∧
            (∀ p ∈ discreteAltSet m ε,
              (1 - δ ≤ (discreteStreamMeasure p).real {ω | sctDecision m ε δ ω = true}) ∧
              (∫ ω, (sctSampleCount m ε δ ω : ℝ) ∂(discreteStreamMeasure p) ≤
                C₁ * (Real.sqrt (m : ℝ) /
                  (tvDist p.toMeasure (PMF.uniformFintype (Fin m)).toMeasure) ^ 2) *
                  Real.sqrt (Real.log (1 /
                    tvDist p.toMeasure (PMF.uniformFintype (Fin m)).toMeasure + 1 / δ)))) :=
  ⟨80, by norm_num, 464, by norm_num, 600, by norm_num,
    fun {ε δ} hε hε2 hδ0 hδ1 {m} _ hm hmε ↦
      sct_sample_complexity_explicit hε hε2 hδ0 hδ1 hm hmε⟩

end Papers.arxiv_2110_06325
