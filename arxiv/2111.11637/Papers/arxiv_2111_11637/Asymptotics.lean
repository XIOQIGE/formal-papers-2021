module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru-Han Chen, Longguang Li, Jian Zhang,
   Wenyi Zhang, Jing Zhou, "On the Capacity of MISO Optical Intensity Channels With Per-Antenna
   Intensity Constraints", arXiv:2111.11637, https://arxiv.org/abs/2111.11637, DOI:
   https://doi.org/10.1109/tit.2022.3150856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11637.UpperBounds
public import Papers.arxiv_2111_11637.LowerBounds
public import Papers.arxiv_2111_11637.DualityBounds

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Low- and High-SNR Asymptotic Capacity Expressions (`thm:lowsnr`, `thm:highsnr`)

This module formalizes the asymptotic capacity theorems of Section V-C (`thm:lowsnr`,
`thm:highsnr`) and Appendix D (`app:proofs-asymp`) of:
Ru-Han Chen, Longguang Li, Jian Zhang, Wenyi Zhang, and Jing Zhou,
*On the Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*
(`arXiv:2111.11637v2`).

## Main declarations

* `toReal_channelMutualInfo_sisoAwgnKernel_ge_lowSNR`: elementary chi-square divergence bound for
  unit-support AWGN inputs, proving
  `I(S; S + σ Z) ≥ (1 / 2) log(1 + Var(S) / σ²) - 6 / σ⁴` for `σ ≥ 2`.
* `ecCapacity_lowSNR_tendsto`, `bcCapacity_lowSNR_tendsto`: low-SNR capacity slopes (Theorem 9)
  `lim_{σ → ∞} σ² C_E(h, α, σ) = V_max^E(h, α) / 2` and
  `lim_{σ → ∞} σ² C_B(h, α, σ) = V_max^B(h, α) / 2`.
* `disproof_raw_thm_lowsnr_bc`: counterexample showing the unguarded literal
  `rawOptThresholdB` formula yields a zero slope strictly below the true BC-OIC low-SNR slope.
* `ecCapacity_highSNR_tendsto`, `bcCapacity_highSNR_tendsto`: high-SNR asymptotic capacities
  (Theorem 10) `lim_{σ → 0⁺} (C_{E,B}(h, α, σ) - log(1 / σ)) = -(1 / 2) log(2 π e) + γ_{E,B}`.

## Source correspondence

* Section V-C (Theorems 9 and 10) of `revised_version_black.tex` (`arXiv:2111.11637v2`)
* Appendix D (`app:proofs-asymp`) of `revised_version_black.tex`

See `README.md#formalization-notes` for the discrepancy in Theorem 9
inherited from `rawOptThresholdB` in Theorem 6 (`eq:opt-beta`).
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Low-SNR Chi-Square Divergence Bound and Capacity Slopes (`thm:lowsnr`) -/

private lemma real_exp_le_one_add_add_two_mul_sq {x : ℝ} (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hexp_inv : Real.exp x * (1 - x) ≤ 1 := by
    have hneg := Real.add_one_le_exp (-x)
    rw [Real.exp_neg] at hneg
    calc Real.exp x * (1 - x)
        ≤ Real.exp x * (Real.exp x)⁻¹ :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos x).ne'
  have hrhs : 1 ≤ (1 + x + 2 * x ^ 2) * (1 - x) := by
    have hdiff : (1 + x + 2 * x ^ 2) * (1 - x) - 1 = x ^ 2 * (1 - 2 * x) := by ring
    have hnn : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    linarith
  exact le_of_mul_le_mul_right (hexp_inv.trans hrhs) h1x

private lemma variance_le_one_of_isUnitSupportLaw {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) :
    Var[id; ν] ≤ 1 := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hmean_nonneg : 0 ≤ ∫ s, s ∂ν :=
    integral_nonneg_of_ae (hν.ae_mem_Icc.mono fun s hs ↦ hs.1)
  have hsq_le : ∫ s, s ^ 2 ∂ν ≤ 1 := by
    refine (integral_mono_ae hν.memLp_id_two.integrable_sq (integrable_const (1 : ℝ))
      (hν.ae_mem_Icc.mono fun s hs ↦ by
        change s ^ 2 ≤ 1; nlinarith [hs.1, hs.2])).trans_eq (by simp)
  rw [variance_eq_sub hν.memLp_id_two]
  simp only [Pi.pow_apply, id_eq]
  linarith [sq_nonneg (∫ s, s ∂ν)]

private lemma integral_id_mem_Icc_of_isUnitSupportLaw {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) :
    (∫ s, s ∂ν) ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine ⟨integral_nonneg_of_ae (hν.ae_mem_Icc.mono fun s hs ↦ hs.1), ?_⟩
  exact (integral_mono_ae (hν.memLp_id_two.integrable one_le_two) (integrable_const (1 : ℝ))
    (hν.ae_mem_Icc.mono fun s hs ↦ hs.2)).trans_eq (by simp)

private lemma gaussianPDFReal_pair_div_eq (s u m t V y : ℝ) (ht : 0 < t) (hV : 0 ≤ V) :
    let v : ℝ := V + t
    let w : ℝ := t * v / (t + 2 * V)
    let m₀ : ℝ := (v * (s + u) - t * m) / (t + 2 * V)
    let pre : ℝ := v / Real.sqrt (t * (t + 2 * V))
    let A : ℝ := (2 * (s - m) * (u - m) * v - V * ((s - m) ^ 2 + (u - m) ^ 2)) /
      (2 * t * (t + 2 * V))
    gaussianPDFReal s t.toNNReal y * gaussianPDFReal u t.toNNReal y /
        gaussianPDFReal m v.toNNReal y =
      pre * Real.exp A * gaussianPDFReal m₀ w.toNNReal y := by
  intro v w m₀ pre A
  have hv_pos : 0 < v := by positivity
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hden_pos : 0 < t + 2 * V := by positivity
  rw [gaussianPDFReal_toNNReal_of_pos ht, gaussianPDFReal_toNNReal_of_pos ht,
    gaussianPDFReal_toNNReal_of_pos hv_pos, gaussianPDFReal_toNNReal_of_pos hw_pos]
  have hpre : (Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.sqrt (2 * Real.pi * t))⁻¹ /
      (Real.sqrt (2 * Real.pi * v))⁻¹ = pre * (Real.sqrt (2 * Real.pi * w))⁻¹ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [pre, w]
    rw [show 2 * Real.pi * (t * v / (t + 2 * V)) = (2 * Real.pi * t * v) / (t + 2 * V) by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity) t,
      Real.sqrt_mul (by positivity) v, Real.sqrt_mul (by positivity) (t + 2 * V),
      Real.sqrt_mul (by positivity) v, Real.sqrt_mul (by positivity) t]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      (Real.sqrt_pos.mpr ht).ne', (Real.sqrt_pos.mpr hv_pos).ne',
      (Real.sqrt_pos.mpr hden_pos).ne']
    rw [Real.sq_sqrt hv_pos.le]
  have hexp : -(y - s) ^ 2 / (2 * t) + -(y - u) ^ 2 / (2 * t) - -(y - m) ^ 2 / (2 * v) =
      A - (y - m₀) ^ 2 / (2 * w) := by
    dsimp only [A, m₀, w, v]
    field_simp [ht.ne', hv_pos.ne', hden_pos.ne']
    ring
  calc (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(y - s) ^ 2 / (2 * t)) *
        ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(y - u) ^ 2 / (2 * t))) /
        ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(y - m) ^ 2 / (2 * v)))
      = ((Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.sqrt (2 * Real.pi * t))⁻¹ /
          (Real.sqrt (2 * Real.pi * v))⁻¹) *
          Real.exp (-(y - s) ^ 2 / (2 * t) + -(y - u) ^ 2 / (2 * t) -
            -(y - m) ^ 2 / (2 * v)) := by
          rw [Real.exp_sub, Real.exp_add]; ring
    _ = (pre * (Real.sqrt (2 * Real.pi * w))⁻¹) * Real.exp (A - (y - m₀) ^ 2 / (2 * w)) := by
          rw [hpre, hexp]
    _ = pre * Real.exp A * ((Real.sqrt (2 * Real.pi * w))⁻¹ *
          Real.exp (-(y - m₀) ^ 2 / (2 * w))) := by
          rw [Real.exp_sub, div_eq_mul_inv, neg_div, Real.exp_neg]; ring

private lemma lintegral_gaussianPDFReal_pair_div (s u m t V : ℝ) (ht : 0 < t) (hV : 0 ≤ V) :
    let v : ℝ := V + t
    let pre : ℝ := v / Real.sqrt (t * (t + 2 * V))
    let A : ℝ := (2 * (s - m) * (u - m) * v - V * ((s - m) ^ 2 + (u - m) ^ 2)) /
      (2 * t * (t + 2 * V))
    ∫⁻ y, ENNReal.ofReal (gaussianPDFReal s t.toNNReal y * gaussianPDFReal u t.toNNReal y /
        gaussianPDFReal m v.toNNReal y) = ENNReal.ofReal (pre * Real.exp A) := by
  intro v pre A
  let w : ℝ := t * v / (t + 2 * V)
  let m₀ : ℝ := (v * (s + u) - t * m) / (t + 2 * V)
  have hw_pos : 0 < w := by dsimp [w, v]; positivity
  have hw_ne : w.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hw_pos).ne'
  have hpre_nn : 0 ≤ pre * Real.exp A := by dsimp [pre]; positivity
  have hint : Integrable (fun y ↦ pre * Real.exp A * gaussianPDFReal m₀ w.toNNReal y) :=
    (integrable_gaussianPDFReal m₀ w.toNNReal).const_mul _
  have heq : ∀ y, gaussianPDFReal s t.toNNReal y * gaussianPDFReal u t.toNNReal y /
      gaussianPDFReal m v.toNNReal y =
      pre * Real.exp A * gaussianPDFReal m₀ w.toNNReal y := fun y ↦
    gaussianPDFReal_pair_div_eq s u m t V y ht hV
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun y ↦ mul_nonneg hpre_nn (gaussianPDFReal_nonneg _ _ _)),
    integral_const_mul, integral_gaussianPDFReal_eq_one m₀ hw_ne, mul_one]

private lemma integrable_gaussianSmoothedPDF_mul_log_div (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) {t V : ℝ} (ht : 0 < t) (hV : 0 ≤ V) (m : ℝ) :
    Integrable (fun y ↦ gaussianSmoothedPDF P t y *
      Real.log (gaussianSmoothedPDF P t y / gaussianPDFReal m (V + t).toNNReal y)) volume := by
  let v := V + t
  have hv_pos : 0 < v := by positivity
  let q := gaussianSmoothedPDF P t
  let r := gaussianPDFReal m v.toNNReal
  have h1 : Integrable (fun y ↦ q y * Real.log (q y)) volume :=
    integrable_gaussianSmoothedNegentropy P hP2 ht
  have hq_int : Integrable q volume := integrable_gaussianSmoothedPDF P ht
  have hq_sq : Integrable (fun y ↦ y ^ 2 * q y) volume :=
    integrable_sq_mul_gaussianSmoothedPDF P hP2 ht
  have hq_id : Integrable (fun y ↦ y * q y) volume := by
    refine ((hq_int.add hq_sq).mono'
      (aestronglyMeasurable_id.mul hq_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_))
    rw [norm_mul, Real.norm_of_nonneg (gaussianSmoothedPDF_pos P ht y).le, Real.norm_eq_abs]
    have hy : |y| ≤ 1 + y ^ 2 := by
      rcases le_or_gt |y| 1 with h | h
      · linarith [sq_nonneg y]
      · nlinarith [sq_abs y]
    calc |y| * q y ≤ (1 + y ^ 2) * q y :=
          mul_le_mul_of_nonneg_right hy (gaussianSmoothedPDF_pos P ht y).le
      _ = q y + y ^ 2 * q y := by ring
  have hsub_sq : Integrable (fun y ↦ (y - m) ^ 2 * q y) volume := by
    have hfun : (fun y ↦ (y - m) ^ 2 * q y) =
        fun y ↦ (y ^ 2 * q y - (2 * m) * (y * q y)) + m ^ 2 * q y := funext fun y ↦ by ring
    rw [hfun]; exact (hq_sq.sub (hq_id.const_mul (2 * m))).add (hq_int.const_mul (m ^ 2))
  have h2 : Integrable (fun y ↦ q y * Real.log (r y)) volume := by
    have hfun : (fun y ↦ q y * Real.log (r y)) = fun y ↦
        Real.log ((Real.sqrt (2 * Real.pi * v))⁻¹) * q y -
          (2 * v)⁻¹ * ((y - m) ^ 2 * q y) := by
      ext y; dsimp only [r]
      rw [gaussianPDFReal_toNNReal_of_pos hv_pos,
        Real.log_mul (inv_ne_zero (by positivity)) (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hfun]
    exact (hq_int.const_mul _).sub (hsub_sq.const_mul _)
  have hlog_eq : (fun y ↦ q y * Real.log (q y / r y)) =
      fun y ↦ q y * Real.log (q y) - q y * Real.log (r y) := by
    ext y
    rw [Real.log_div (gaussianSmoothedPDF_pos P ht y).ne'
      (gaussianPDFReal_pos m v.toNNReal y (Real.toNNReal_pos.mpr hv_pos).ne').ne']
    ring
  rw [hlog_eq]; exact h1.sub h2

private lemma klDiv_conv_gaussianReal_le_sq_inv_four {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {σ : ℝ} (hσ : 2 ≤ σ) :
    let m := ∫ s, s ∂ν
    let V := Var[id; ν]
    (klDiv (ν ∗ gaussianReal 0 (σ ^ 2).toNNReal)
      (gaussianReal m (V + σ ^ 2).toNNReal)).toReal ≤ 6 / σ ^ 4 := by
  intro m V
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hσ_pos : 0 < σ := by linarith
  let t : ℝ := σ ^ 2
  have ht : 4 ≤ t := by dsimp [t]; nlinarith
  have ht_pos : 0 < t := by positivity
  have hV_nn : 0 ≤ V := variance_nonneg id ν
  have hV_le : V ≤ 1 := variance_le_one_of_isUnitSupportLaw hν
  have hm_mem := integral_id_mem_Icc_of_isUnitSupportLaw hν
  let v : ℝ := V + t
  have hv_pos : 0 < v := by positivity
  have hv_ne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  let q := gaussianSmoothedPDF ν t
  let r := gaussianPDFReal m v.toNNReal
  have hconv_wd : ν ∗ gaussianReal 0 t.toNNReal =
      volume.withDensity fun y ↦ ENNReal.ofReal (q y) :=
    conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ht_pos
  have hr_wd : gaussianReal m v.toNNReal = volume.withDensity fun y ↦ ENNReal.ofReal (r y) := by
    rw [gaussianReal_of_var_ne_zero m hv_ne]; rfl
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_gaussianSmoothedPDF ν ht_pos y).continuousAt
  have hr_cont : Continuous r :=
    (TauCeti.Probability.contDiff_gaussianPDFReal (n := 1) m v.toNNReal).continuous
  have hprob_q : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (q y)) := by
    rw [← hconv_wd]; infer_instance
  have hprob_r : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (r y)) := by
    rw [← hr_wd]; infer_instance
  have hlog_int : Integrable (fun y ↦ q y * Real.log (q y / r y)) volume :=
    integrable_gaussianSmoothedPDF_mul_log_div ν hν.memLp_id_two ht_pos hV_nn m
  rw [hconv_wd, hr_wd, toReal_klDiv_withDensity_eq_densityKLDiv hq_cont.measurable
    hr_cont.measurable (fun y ↦ (gaussianSmoothedPDF_pos ν ht_pos y).le)
    (fun y ↦ gaussianPDFReal_pos m v.toNNReal y hv_ne) hlog_int, densityKLDiv_def]
  let pre : ℝ := v / Real.sqrt (t * (t + 2 * V))
  let A : ℝ → ℝ → ℝ := fun s u ↦
    (2 * (s - m) * (u - m) * v - V * ((s - m) ^ 2 + (u - m) ^ 2)) / (2 * t * (t + 2 * V))
  have hA_cont : Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2) := by
    dsimp [A]; fun_prop
  have hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, |A s u| ≤ 3 / (2 * t) := by
    intro s hs u hu
    have hsm : |s - m| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hs.2, hm_mem.1],
      by linarith [hs.1, hm_mem.2]⟩
    have hum : |u - m| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hu.2, hm_mem.1],
      by linarith [hu.1, hm_mem.2]⟩
    have hsm2 : (s - m) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hsm]
    have hum2 : (u - m) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hum]
    have hden_ge : 2 * t ^ 2 ≤ 2 * t * (t + 2 * V) := by nlinarith
    have hnum_le : |2 * (s - m) * (u - m) * v - V * ((s - m) ^ 2 + (u - m) ^ 2)| ≤ 3 * t := by
      calc |2 * (s - m) * (u - m) * v - V * ((s - m) ^ 2 + (u - m) ^ 2)|
          ≤ |2 * (s - m) * (u - m) * v| + |V * ((s - m) ^ 2 + (u - m) ^ 2)| := abs_sub _ _
        _ = 2 * |s - m| * |u - m| * v + V * ((s - m) ^ 2 + (u - m) ^ 2) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul V _,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg hv_pos.le, abs_of_nonneg hV_nn,
              abs_of_nonneg (by positivity : 0 ≤ (s - m) ^ 2 + (u - m) ^ 2)]
        _ ≤ 2 * 1 * 1 * (1 + t) + 1 * (1 + 1) := by
            have hm1 : 2 * |s - m| * |u - m| ≤ 2 * 1 * 1 := by
              nlinarith [abs_nonneg (s - m), abs_nonneg (u - m)]
            nlinarith
        _ = 2 * t + 4 := by ring
        _ ≤ 3 * t := by linarith
    dsimp only [A]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * t * (t + 2 * V))]
    calc |2 * (s - m) * (u - m) * v - V * ((s - m) ^ 2 + (u - m) ^ 2)| / (2 * t * (t + 2 * V))
        ≤ (3 * t) / (2 * t ^ 2) := div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 3 / (2 * t) := by field_simp [ht_pos.ne']
  have hpre_bound : pre ≤ 1 + 1 / (2 * t ^ 2) := by
    have hsq : pre ^ 2 ≤ (1 + 1 / (2 * t ^ 2)) ^ 2 := by
      have hden_pos : 0 < t * (t + 2 * V) := by positivity
      have hpre_sq : pre ^ 2 = 1 + V ^ 2 / (t * (t + 2 * V)) := by
        dsimp [pre]
        rw [div_pow, Real.sq_sqrt hden_pos.le]
        field_simp [hden_pos.ne']
        dsimp [v]; ring
      have hV2 : V ^ 2 / (t * (t + 2 * V)) ≤ 1 / t ^ 2 :=
        div_le_div₀ (by norm_num) (by nlinarith) (by positivity) (by nlinarith)
      rw [hpre_sq]
      have hexp : (1 + 1 / (2 * t ^ 2)) ^ 2 = 1 + 1 / t ^ 2 + 1 / (4 * t ^ 4) := by ring
      linarith [show (0 : ℝ) ≤ 1 / (4 * t ^ 4) by positivity]
    nlinarith [show 0 ≤ pre by dsimp [pre]; positivity,
      show 0 ≤ 1 + 1 / (2 * t ^ 2) by positivity]
  let C : ℝ → ℝ → ℝ := fun s u ↦ pre * Real.exp (A s u)
  have hC_meas : Measurable (fun p : ℝ × ℝ ↦ C p.1 p.2) :=
    continuous_const.measurable.mul (Real.continuous_exp.comp hA_cont).measurable
  have hC_int : Integrable (fun p : ℝ × ℝ ↦ C p.1 p.2) (ν.prod ν) := by
    refine Integrable.of_bound hC_meas.aestronglyMeasurable
      (pre * Real.exp (3 / (2 * t))) ?_
    have hprod_ae : ∀ᵐ p ∂(ν.prod ν), p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
        (hν.ae_mem_Icc.mono fun s hs ↦ hν.ae_mem_Icc.mono fun u hu ↦ ⟨hs, hu⟩)
    filter_upwards [hprod_ae] with p ⟨hp1, hp2⟩
    rw [Real.norm_of_nonneg (by dsimp [C, pre]; positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hA_bound p.1 hp1 p.2 hp2)))
      (by dsimp [pre]; positivity)
  have hC_bound : ∫ p : ℝ × ℝ, C p.1 p.2 ∂(ν.prod ν) ≤ 1 + 6 / σ ^ 4 := by
    have hprod_ae : ∀ᵐ p ∂(ν.prod ν), p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
        (hν.ae_mem_Icc.mono fun s hs ↦ hν.ae_mem_Icc.mono fun u hu ↦ ⟨hs, hu⟩)
    have hint_poly : Integrable (fun p : ℝ × ℝ ↦
        pre * (1 + A p.1 p.2 + 9 / (2 * t ^ 2))) (ν.prod ν) := by
      have hid1 : Integrable (fun p : ℝ × ℝ ↦ p.1 - m) (ν.prod ν) :=
        ((hν.memLp_id_two.integrable one_le_two).sub (integrable_const m)).comp_fst ν
      have hid2 : Integrable (fun p : ℝ × ℝ ↦ p.2 - m) (ν.prod ν) :=
        ((hν.memLp_id_two.integrable one_le_two).sub (integrable_const m)).comp_snd ν
      have hmul : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) * (p.2 - m)) (ν.prod ν) :=
        ((hν.memLp_id_two.integrable one_le_two).sub (integrable_const m)).mul_prod
          ((hν.memLp_id_two.integrable one_le_two).sub (integrable_const m))
      have hsq1 : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) ^ 2) (ν.prod ν) :=
        (integrable_sub_sq_of_memLp_two hν.memLp_id_two m).comp_fst ν
      have hsq2 : Integrable (fun p : ℝ × ℝ ↦ (p.2 - m) ^ 2) (ν.prod ν) :=
        (integrable_sub_sq_of_memLp_two hν.memLp_id_two m).comp_snd ν
      have hA_int : Integrable (fun p : ℝ × ℝ ↦ A p.1 p.2) (ν.prod ν) := by
        have hrew : (fun p : ℝ × ℝ ↦ A p.1 p.2) = fun p ↦
            ((2 * v) / (2 * t * (t + 2 * V))) * ((p.1 - m) * (p.2 - m)) -
              (V / (2 * t * (t + 2 * V))) * ((p.1 - m) ^ 2 + (p.2 - m) ^ 2) := by
          ext p; dsimp only [A]; ring
        rw [hrew]; exact (hmul.const_mul _).sub ((hsq1.add hsq2).const_mul _)
      exact ((integrable_const _).add hA_int).add (integrable_const _) |>.const_mul pre
    have hmono : ∫ p : ℝ × ℝ, C p.1 p.2 ∂(ν.prod ν) ≤
        ∫ p : ℝ × ℝ, pre * (1 + A p.1 p.2 + 9 / (2 * t ^ 2)) ∂(ν.prod ν) := by
      refine integral_mono_ae hC_int hint_poly ?_
      filter_upwards [hprod_ae] with p ⟨hp1, hp2⟩
      have hAb := hA_bound p.1 hp1 p.2 hp2
      have hAle : A p.1 p.2 ≤ 1 / 2 := (le_abs_self _).trans (hAb.trans (by
        rw [div_le_iff₀ (by positivity)]; linarith))
      have hA2 : 2 * (A p.1 p.2) ^ 2 ≤ 9 / (2 * t ^ 2) := by
        have h1 : (A p.1 p.2) ^ 2 ≤ (3 / (2 * t)) ^ 2 := by
          rw [← sq_abs (A p.1 p.2)]; exact pow_le_pow_left₀ (abs_nonneg _) hAb 2
        have h2 : 2 * (3 / (2 * t)) ^ 2 = 9 / (2 * t ^ 2) := by ring
        linarith
      exact mul_le_mul_of_nonneg_left
        ((real_exp_le_one_add_add_two_mul_sq hAle).trans (by linarith))
        (by dsimp [pre]; positivity)
    have hA_nonpos : ∫ p : ℝ × ℝ, A p.1 p.2 ∂(ν.prod ν) ≤ 0 := by
      have hmul : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) * (p.2 - m)) (ν.prod ν) :=
        ((hν.memLp_id_two.integrable one_le_two).sub (integrable_const m)).mul_prod
          ((hν.memLp_id_two.integrable one_le_two).sub (integrable_const m))
      have hsq1 : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) ^ 2) (ν.prod ν) :=
        (integrable_sub_sq_of_memLp_two hν.memLp_id_two m).comp_fst ν
      have hsq2 : Integrable (fun p : ℝ × ℝ ↦ (p.2 - m) ^ 2) (ν.prod ν) :=
        (integrable_sub_sq_of_memLp_two hν.memLp_id_two m).comp_snd ν
      have hrew : (fun p : ℝ × ℝ ↦ A p.1 p.2) = fun p ↦
          ((2 * v) / (2 * t * (t + 2 * V))) * ((p.1 - m) * (p.2 - m)) -
            (V / (2 * t * (t + 2 * V))) * ((p.1 - m) ^ 2 + (p.2 - m) ^ 2) := by
        ext p; dsimp only [A]; ring
      have hsub_int : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) ^ 2 + (p.2 - m) ^ 2) (ν.prod ν) :=
        hsq1.add hsq2
      have hadd : ∫ p : ℝ × ℝ, (p.1 - m) ^ 2 + (p.2 - m) ^ 2 ∂(ν.prod ν) =
          (∫ p : ℝ × ℝ, (p.1 - m) ^ 2 ∂(ν.prod ν)) +
            ∫ p : ℝ × ℝ, (p.2 - m) ^ 2 ∂(ν.prod ν) :=
        integral_add hsq1 hsq2
      have hprod_eq : ∫ p : ℝ × ℝ, (p.1 - m) * (p.2 - m) ∂(ν.prod ν) =
          (∫ s, (s - m) ∂ν) * ∫ u, (u - m) ∂ν :=
        integral_prod_mul (f := fun s ↦ s - m) (g := fun u ↦ u - m)
      rw [hrew, integral_sub (hmul.const_mul _) (hsub_int.const_mul _),
        integral_const_mul, integral_const_mul, hprod_eq, hadd]
      have hm0 : ∫ s, (s - m) ∂ν = 0 := by
        have hid : Integrable (fun s : ℝ ↦ s) ν := hν.memLp_id_two.integrable one_le_two
        rw [show (∫ s, (s - m) ∂ν) = (∫ s, s ∂ν) - ∫ _, m ∂ν from
            integral_sub hid (integrable_const m),
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
      have hsq1_nn : 0 ≤ ∫ p : ℝ × ℝ, (p.1 - m) ^ 2 ∂(ν.prod ν) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hsq2_nn : 0 ≤ ∫ p : ℝ × ℝ, (p.2 - m) ^ 2 ∂(ν.prod ν) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      rw [hm0, mul_zero, mul_zero, zero_sub]
      exact neg_nonpos.mpr
        (mul_nonneg (div_nonneg hV_nn (by positivity)) (add_nonneg hsq1_nn hsq2_nn))
    have hA_int : Integrable (fun p : ℝ × ℝ ↦ A p.1 p.2) (ν.prod ν) := by
      have hmul : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) * (p.2 - m)) (ν.prod ν) :=
        ((hν.memLp_id_two.integrable one_le_two).sub (integrable_const m)).mul_prod
          ((hν.memLp_id_two.integrable one_le_two).sub (integrable_const m))
      have hsq1 : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) ^ 2) (ν.prod ν) :=
        (integrable_sub_sq_of_memLp_two hν.memLp_id_two m).comp_fst ν
      have hsq2 : Integrable (fun p : ℝ × ℝ ↦ (p.2 - m) ^ 2) (ν.prod ν) :=
        (integrable_sub_sq_of_memLp_two hν.memLp_id_two m).comp_snd ν
      have hrew : (fun p : ℝ × ℝ ↦ A p.1 p.2) = fun p ↦
          ((2 * v) / (2 * t * (t + 2 * V))) * ((p.1 - m) * (p.2 - m)) -
            (V / (2 * t * (t + 2 * V))) * ((p.1 - m) ^ 2 + (p.2 - m) ^ 2) := by
        ext p; dsimp only [A]; ring
      rw [hrew]; exact (hmul.const_mul _).sub ((hsq1.add hsq2).const_mul _)
    have hlin_int : ∫ p : ℝ × ℝ, pre * (1 + A p.1 p.2 + 9 / (2 * t ^ 2)) ∂(ν.prod ν) ≤
        pre * (1 + 9 / (2 * t ^ 2)) := by
      have h1 : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (ν.prod ν) := integrable_const _
      have h9 : Integrable (fun _ : ℝ × ℝ ↦ 9 / (2 * t ^ 2)) (ν.prod ν) := integrable_const _
      have hsum1 : ∫ p : ℝ × ℝ, (1 + A p.1 p.2) + 9 / (2 * t ^ 2) ∂(ν.prod ν) =
          (∫ p : ℝ × ℝ, 1 + A p.1 p.2 ∂(ν.prod ν)) +
            ∫ _ : ℝ × ℝ, 9 / (2 * t ^ 2) ∂(ν.prod ν) :=
        integral_add (h1.add hA_int) h9
      have hsum2 : ∫ p : ℝ × ℝ, 1 + A p.1 p.2 ∂(ν.prod ν) =
          (∫ _ : ℝ × ℝ, (1 : ℝ) ∂(ν.prod ν)) + ∫ p : ℝ × ℝ, A p.1 p.2 ∂(ν.prod ν) :=
        integral_add h1 hA_int
      rw [integral_const_mul, hsum1, hsum2, integral_const, integral_const,
        probReal_univ, smul_eq_mul, mul_one, smul_eq_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp [pre]; positivity)
    have hfinal : pre * (1 + 9 / (2 * t ^ 2)) ≤ 1 + 6 / σ ^ 4 := by
      have h1 : pre * (1 + 9 / (2 * t ^ 2)) ≤ (1 + 1 / (2 * t ^ 2)) * (1 + 9 / (2 * t ^ 2)) :=
        mul_le_mul_of_nonneg_right hpre_bound (by positivity)
      have h2 : (1 + 1 / (2 * t ^ 2)) * (1 + 9 / (2 * t ^ 2)) =
          1 + 5 / t ^ 2 + 9 / (4 * t ^ 4) := by ring
      have h3 : 9 / (4 * t ^ 4) ≤ 1 / t ^ 2 := by
        have ht2_ge : 16 ≤ t ^ 2 := by nlinarith
        have ht4 : t ^ 4 = t ^ 2 * t ^ 2 := by ring
        rw [div_le_div_iff₀ (by positivity) (by positivity), ht4]
        nlinarith
      have ht2 : t ^ 2 = σ ^ 4 := by dsimp [t]; ring
      have h6 : (1 + 5 / t ^ 2 + 1 / t ^ 2 : ℝ) = 1 + 6 / σ ^ 4 := by
        rw [← ht2]; ring
      linarith
    exact (hmono.trans hlin_int).trans hfinal
  have htonelli : ∫⁻ y, ENNReal.ofReal (q y ^ 2 / r y) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (C p.1 p.2) ∂(ν.prod ν) := by
    have hf_meas : Measurable (Function.uncurry fun y : ℝ ↦ fun p : ℝ × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal p.1 t.toNNReal y * gaussianPDFReal p.2 t.toNNReal y /
          r y)) := by
      have hc : Continuous (fun q : ℝ × (ℝ × ℝ) ↦
          gaussianPDFReal q.2.1 t.toNNReal q.1 * gaussianPDFReal q.2.2 t.toNNReal q.1 /
            r q.1) := by
        have hg : ∀ (idx : ℝ × (ℝ × ℝ) → ℝ), Continuous idx →
            Continuous fun q : ℝ × (ℝ × ℝ) ↦ gaussianPDFReal (idx q) t.toNNReal q.1 := by
          intro idx hidx
          simp_rw [gaussianPDFReal_toNNReal_of_pos ht_pos]
          exact continuous_const.mul (Real.continuous_exp.comp
            (((continuous_fst.sub hidx).pow 2).neg.div_const (2 * t)))
        exact ((hg (fun q ↦ q.2.1) (continuous_fst.comp continuous_snd)).mul
          (hg (fun q ↦ q.2.2) (continuous_snd.comp continuous_snd))).div
          (hr_cont.comp continuous_fst) fun q ↦
            (gaussianPDFReal_pos m v.toNNReal q.1 hv_ne).ne'
      exact hc.measurable.ennreal_ofReal
    have hy_eq : ∀ y : ℝ, ENNReal.ofReal (q y ^ 2 / r y) = ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (gaussianPDFReal p.1 t.toNNReal y * gaussianPDFReal p.2 t.toNNReal y /
          r y) ∂(ν.prod ν) := fun y ↦ by
      have hr_pos := gaussianPDFReal_pos m v.toNNReal y hv_ne
      have hint_g := integrable_gaussianPDFReal_left ν ht_pos y
      have hmul_int : Integrable (fun p : ℝ × ℝ ↦
          gaussianPDFReal p.1 t.toNNReal y * gaussianPDFReal p.2 t.toNNReal y / r y)
          (ν.prod ν) := (hint_g.mul_prod hint_g).div_const (r y)
      have hq2_eq : q y ^ 2 / r y = ∫ p : ℝ × ℝ,
          gaussianPDFReal p.1 t.toNNReal y * gaussianPDFReal p.2 t.toNNReal y / r y
          ∂(ν.prod ν) := by
        rw [integral_div, integral_prod_mul (f := fun s ↦ gaussianPDFReal s t.toNNReal y)
          (g := fun u ↦ gaussianPDFReal u t.toNNReal y), ← gaussianSmoothedPDF_def, sq]
      rw [hq2_eq, ofReal_integral_eq_lintegral_ofReal hmul_int (ae_of_all _ fun p ↦ by
        exact div_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
          (gaussianPDFReal_nonneg _ _ _)) hr_pos.le)]
    simp_rw [hy_eq]
    rw [lintegral_lintegral_swap hf_meas.aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    exact lintegral_gaussianPDFReal_pair_div p.1 p.2 m t V ht_pos hV_nn
  have hq2_int : Integrable (fun y ↦ q y ^ 2 / r y) volume := by
    have hcont_qr : Continuous (fun y ↦ q y ^ 2 / r y) := by
      refine (hq_cont.pow 2).div hr_cont fun y ↦ ?_
      exact (gaussianPDFReal_pos m v.toNNReal y hv_ne).ne'
    have hfin_lint : ∫⁻ y, ‖q y ^ 2 / r y‖ₑ < ⊤ := by
      have heq_norm : ∀ y : ℝ, (‖q y ^ 2 / r y‖ₑ : ℝ≥0∞) = ENNReal.ofReal (q y ^ 2 / r y) :=
        fun y ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (div_nonneg (sq_nonneg _)
            (gaussianPDFReal_nonneg _ _ _))]
      simp_rw [heq_norm, htonelli]
      rw [← ofReal_integral_eq_lintegral_ofReal hC_int
        (ae_of_all _ fun p ↦ by dsimp [C, pre]; positivity)]
      exact ENNReal.ofReal_lt_top
    exact ⟨hcont_qr.aestronglyMeasurable, hfin_lint⟩
  have hq2_val : ∫ y, q y ^ 2 / r y = ∫ p : ℝ × ℝ, C p.1 p.2 ∂(ν.prod ν) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hq2_int (ae_of_all _ fun y ↦
      div_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _))
    have h2 := ofReal_integral_eq_lintegral_ofReal hC_int (ae_of_all _ fun p ↦ by
      dsimp [C, pre]; positivity)
    have hto := congrArg ENNReal.toReal (h1.trans (htonelli.trans h2.symm))
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
        div_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _)),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by dsimp [C, pre]; positivity)] at hto
  have hle_pt : ∀ y : ℝ, q y * Real.log (q y / r y) ≤ q y ^ 2 / r y - q y := fun y ↦ by
    have hqy := gaussianSmoothedPDF_pos ν ht_pos y
    have hry := gaussianPDFReal_pos m v.toNNReal y hv_ne
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqy hry)
    calc q y * Real.log (q y / r y)
        ≤ q y * (q y / r y - 1) := mul_le_mul_of_nonneg_left hlog hqy.le
      _ = q y ^ 2 / r y - q y := by ring
  have hint_rhs : Integrable (fun y ↦ q y ^ 2 / r y - q y) volume :=
    hq2_int.sub (integrable_gaussianSmoothedPDF ν ht_pos)
  calc ∫ y, q y * Real.log (q y / r y)
      ≤ ∫ y, (q y ^ 2 / r y - q y) := integral_mono hlog_int hint_rhs hle_pt
    _ = (∫ y, q y ^ 2 / r y) - ∫ y, q y :=
        integral_sub hq2_int (integrable_gaussianSmoothedPDF ν ht_pos)
    _ = (∫ p : ℝ × ℝ, C p.1 p.2 ∂(ν.prod ν)) - 1 := by
        rw [hq2_val, integral_gaussianSmoothedPDF_eq_one ν ht_pos]
    _ ≤ 6 / σ ^ 4 := by linarith

/-- Low-SNR mutual information lower bound for any unit-support input law (`thm:lowsnr`):
`I(S; S + σ Z) ≥ (1 / 2) log(1 + Var(S) / σ²) - 6 / σ⁴` for all `σ ≥ 2`. -/
theorem toReal_channelMutualInfo_sisoAwgnKernel_ge_lowSNR {ν : Measure ℝ}
    (hν : IsUnitSupportLaw ν) {σ : ℝ} (hσ : 2 ≤ σ) :
    2⁻¹ * Real.log (1 + Var[id; ν] / σ ^ 2) - 6 / σ ^ 4 ≤
      (channelMutualInfo ν (sisoAwgnKernel σ)).toReal := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hσ_pos : 0 < σ := by linarith
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ_pos
  have hdecomp := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv hν.memLp_id_two hσ2_pos
  have hmi := toReal_channelMutualInfo_sisoAwgnKernel_eq hν.memLp_id_two hσ_pos
  have hlog_eq : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; ν] + σ ^ 2)) -
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) =
      2⁻¹ * Real.log (1 + Var[id; ν] / σ ^ 2) := by
    have hV : 0 ≤ Var[id; ν] := variance_nonneg id ν
    rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    congr 2; field_simp [hσ2_pos.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']
    ring
  have hkl := klDiv_conv_gaussianReal_le_sq_inv_four hν hσ
  linarith

private lemma tendsto_sq_mul_half_log_one_add_div (V : ℝ) :
    Tendsto (fun σ : ℝ ↦ σ ^ 2 * (2⁻¹ * Real.log (1 + V / σ ^ 2))) atTop (𝓝 (V / 2)) := by
  have hder : HasDerivAt (fun t : ℝ ↦ Real.log (1 + V * t)) V 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + V * t) V 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul V).const_add 1
    simpa [one_div] using hlin.log (by norm_num)
  have hlim_t : Tendsto (fun t : ℝ ↦ Real.log (1 + V * t) / t) (𝓝[≠] 0) (𝓝 V) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hder
    refine hs.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    simp [slope_def_field]
  have hinv_sq : Tendsto (fun σ : ℝ ↦ (σ ^ 2)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero))
      (eventually_gt_atTop (0 : ℝ) |>.mono fun σ hσ ↦ (inv_pos.mpr (sq_pos_of_pos hσ)).ne')
  have hlim_σ := (hlim_t.comp hinv_sq).const_mul (2⁻¹ : ℝ)
  have heq : (fun σ : ℝ ↦ 2⁻¹ * (Real.log (1 + V * (σ ^ 2)⁻¹) / (σ ^ 2)⁻¹)) =
      fun σ ↦ σ ^ 2 * (2⁻¹ * Real.log (1 + V / σ ^ 2)) := by
    ext σ; simp [div_eq_mul_inv]; ring
  dsimp only [Function.comp_def] at hlim_σ
  rw [heq, show (2⁻¹ * V : ℝ) = V / 2 by ring] at hlim_σ
  exact hlim_σ

/-- Low-SNR capacity slope for the EC-OIC (`thm:lowsnr`, `revised_version_black.tex:1082-1086`):
`lim_{σ → ∞} σ² C_E(h, α, σ) = V_max^E(h, α) / 2`. -/
theorem ecCapacity_lowSNR_tendsto {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) :
    Tendsto (fun σ : ℝ ↦ σ ^ 2 * ecCapacity h α σ) atTop (𝓝 (maxVarE h α / 2)) := by
  let ν : Measure ℝ := maxConvexMeasure h α
  have hν_unit : IsUnitSupportLaw ν := isUnitSupportLaw_maxConvexMeasure hh hα
  have hν_var : Var[id; ν] = maxVarE h α := variance_maxConvexMeasure hh hα
  have hν_dec : IsDecomposable h α ν :=
    ((thm_main hh hα hν_unit (integral_id_maxConvexMeasure hh hα)).out 4 1).mp (prop_mcd hh hα)
  have hlo : Tendsto (fun σ : ℝ ↦ σ ^ 2 * (2⁻¹ * Real.log (1 + maxVarE h α / σ ^ 2)) -
      6 / σ ^ 2) atTop (𝓝 (maxVarE h α / 2)) := by
    have h6 : Tendsto (fun σ : ℝ ↦ 6 / σ ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).const_mul (6 : ℝ)
    simpa using (tendsto_sq_mul_half_log_one_add_div (maxVarE h α)).sub h6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo
    (tendsto_sq_mul_half_log_one_add_div (maxVarE h α)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with σ hσ
    have hσ_pos : 0 < σ := by linarith
    have hcap_ge : (channelMutualInfo ν (sisoAwgnKernel σ)).toReal ≤ ecCapacity h α σ := by
      obtain ⟨μ, hμ, hmap⟩ := isDecomposable_iff.mp hν_dec
      have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
      rw [← hmap, ← channelMutualInfo_misoAwgnKernel_eq h σ μ, ecCapacity_def]
      exact le_csSup (bddAbove_ecCapacity hh α hσ_pos) ⟨μ, hμ, rfl⟩
    have hlow := toReal_channelMutualInfo_sisoAwgnKernel_ge_lowSNR hν_unit hσ
    rw [hν_var] at hlow
    have hmul := mul_le_mul_of_nonneg_left (hlow.trans hcap_ge) (sq_nonneg σ)
    have h6_eq : σ ^ 2 * (6 / σ ^ 4) = 6 / σ ^ 2 := by field_simp [hσ_pos.ne']
    linarith [show σ ^ 2 * (2⁻¹ * Real.log (1 + maxVarE h α / σ ^ 2) - 6 / σ ^ 4) =
      σ ^ 2 * (2⁻¹ * Real.log (1 + maxVarE h α / σ ^ 2)) - σ ^ 2 * (6 / σ ^ 4) by ring]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    exact mul_le_mul_of_nonneg_left (ecCapacity_le_maxVarE hh hα hσ) (sq_nonneg σ)

/-- Low-SNR capacity slope for the BC-OIC (`thm:lowsnr`, `revised_version_black.tex:1082-1086`):
`lim_{σ → ∞} σ² C_B(h, α, σ) = V_max^B(h, α) / 2`. -/
theorem bcCapacity_lowSNR_tendsto {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) :
    Tendsto (fun σ : ℝ ↦ σ ^ 2 * bcCapacity h α σ) atTop
      (𝓝 (maxVarB hh.pos_dim h α / 2)) := by
  have hn := hh.pos_dim
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hwit : ∃ a : Fin n → ℝ, IsOrderedIntensity a ∧ (∀ i, a i ≤ α i) ∧
      maxVarE h a = maxVarB hn h α := by
    rw [maxVarB_def]
    split_ifs with hhalf
    · refine ⟨fun _ ↦ 1 / 2, isOrderedIntensity_iff.mpr ⟨isIntensityVector_iff.mpr fun _ ↦
        ⟨by norm_num, by norm_num⟩, fun _ _ _ ↦ le_rfl⟩, fun i ↦ ?_, ?_⟩
      · exact hhalf.trans (hα.antitone (show i ≤ last from by change (i : ℕ) ≤ n - 1; omega))
      · rw [maxVarE_def]
        calc ∑ i : Fin n, ∑ j : Fin n, h i * h j * (min (1 / 2 : ℝ) (1 / 2) - (1 / 2) * (1 / 2))
            = (∑ i : Fin n, h i) * (∑ j : Fin n, h j) * (1 / 4) := by
              rw [Finset.sum_mul_sum, Finset.sum_mul]; simp_rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by norm_num
          _ = 1 / 4 := by rw [hh.sum_eq_one, one_mul, one_mul]
    · let βstar : ℝ := optThresholdB hn h α
      have hβ_mem := optThresholdB_mem_Icc hh hα
      have hβ0 : 0 ≤ βstar := (hα.isIntensityVector.mem_Icc last).1.trans hβ_mem.1
      refine ⟨fun i ↦ min βstar (α i), isOrderedIntensity_iff.mpr ⟨isIntensityVector_iff.mpr
        fun i ↦ ⟨le_min hβ0 (hα.isIntensityVector.mem_Icc i).1,
          (min_le_right _ _).trans (hα.isIntensityVector.mem_Icc i).2⟩,
        fun i j hij ↦ min_le_min le_rfl (hα.antitone hij)⟩, fun i ↦ min_le_right _ _, ?_⟩
      exact (branchVarB_eq_maxVarE_min hh hα βstar).symm
  obtain ⟨a, ha_ord, ha_le, hvar_eq⟩ := hwit
  let ν : Measure ℝ := maxConvexMeasure h a
  have hν_unit : IsUnitSupportLaw ν := isUnitSupportLaw_maxConvexMeasure hh ha_ord
  have hν_var : Var[id; ν] = maxVarB hn h α := (variance_maxConvexMeasure hh ha_ord).trans hvar_eq
  have hν_dec : IsDecomposable h a ν :=
    ((thm_main hh ha_ord hν_unit (integral_id_maxConvexMeasure hh ha_ord)).out 4 1).mp
      (prop_mcd hh ha_ord)
  have hlo : Tendsto (fun σ : ℝ ↦ σ ^ 2 * (2⁻¹ * Real.log (1 + maxVarB hn h α / σ ^ 2)) -
      6 / σ ^ 2) atTop (𝓝 (maxVarB hn h α / 2)) := by
    have h6 : Tendsto (fun σ : ℝ ↦ 6 / σ ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).const_mul (6 : ℝ)
    simpa using (tendsto_sq_mul_half_log_one_add_div (maxVarB hn h α)).sub h6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo
    (tendsto_sq_mul_half_log_one_add_div (maxVarB hn h α)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with σ hσ
    have hσ_pos : 0 < σ := by linarith
    have hcap_ge : (channelMutualInfo ν (sisoAwgnKernel σ)).toReal ≤ bcCapacity h α σ := by
      obtain ⟨μ, hμ, hmap⟩ := isDecomposable_iff.mp hν_dec
      have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
      rw [← hmap, ← channelMutualInfo_misoAwgnKernel_eq h σ μ, bcCapacity_def]
      exact le_csSup (bddAbove_bcCapacity hh α hσ_pos) ⟨μ, isBoundedCostLaw_iff.mpr
        ⟨inferInstance, hμ.ae_mem_Icc, fun k ↦ (hμ.integral_eq k).le.trans (ha_le k)⟩, rfl⟩
    have hlow := toReal_channelMutualInfo_sisoAwgnKernel_ge_lowSNR hν_unit hσ
    rw [hν_var] at hlow
    have hmul := mul_le_mul_of_nonneg_left (hlow.trans hcap_ge) (sq_nonneg σ)
    have h6_eq : σ ^ 2 * (6 / σ ^ 4) = 6 / σ ^ 2 := by field_simp [hσ_pos.ne']
    linarith [show σ ^ 2 * (2⁻¹ * Real.log (1 + maxVarB hn h α / σ ^ 2) - 6 / σ ^ 4) =
      σ ^ 2 * (2⁻¹ * Real.log (1 + maxVarB hn h α / σ ^ 2)) - σ ^ 2 * (6 / σ ^ 4) by ring]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    exact mul_le_mul_of_nonneg_left (bcCapacity_le_maxVarB hh hα hσ) (sq_nonneg σ)

/-- Disproof of the unguarded literal `rawOptThresholdB` formula in Theorem 9
(`revised_version_black.tex`, `README.md#formalization-notes`): under all standing hypotheses
(`2 ≤ n`,
`IsGainVector h`, `IsStrictOrderedIntensity α`, `α_{n-1} < 1/2`), for `n = 2`,
`h = ![1 / 2, 1 / 2]`, `α = ![1 / 4, 1 / 8]`, `rawOptThresholdB` evaluates to `0`, giving
predicted low-SNR slope `branchVarB h α (rawOptThresholdB ...) / 2 = 0`, whereas the true limit
`maxVarB / 2` is strictly positive. -/
theorem disproof_raw_thm_lowsnr_bc :
    ∃ (n : ℕ) (hn : 2 ≤ n) (h α : Fin n → ℝ),
      IsGainVector h ∧ IsStrictOrderedIntensity α ∧ α ⟨n - 1, by omega⟩ < 1 / 2 ∧
      ¬ Tendsto (fun σ : ℝ ↦ σ ^ 2 * bcCapacity h α σ) atTop
        (𝓝 (branchVarB h α (rawOptThresholdB (by omega) h α) / 2)) := by
  let h : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let α : Fin 2 → ℝ := ![1 / 4, 1 / 8]
  have hh : IsGainVector h := isGainVector_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [h], by
    simp [h, Fin.sum_univ_two]; norm_num⟩
  have hα_strict : IsStrictOrderedIntensity α := isStrictOrderedIntensity_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> constructor <;> norm_num [α], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num [α]⟩
  have hα_ord := hα_strict.isOrderedIntensity
  have hraw : rawOptThresholdB (by omega) h α = 0 := by
    rw [rawOptThresholdB_def, show {β : ℝ | α ⟨2 - 1, by omega⟩ < β ∧ β ≤ α ⟨0, by omega⟩ ∧
        partialGainSum h (thresholdCard α β) * (1 - 2 * β) -
          2 * (1 - partialGainSum h (thresholdCard α β)) *
            residualMean h α (thresholdCard α β) ≤ 0} = ∅ from by
      ext β; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hlo hhi
      have hk1 : thresholdCard α β = 1 := by
        rw [thresholdCard_def, show (Finset.univ.filter fun k : Fin 2 ↦ β ≤ α k) = {0} from by
          ext k; fin_cases k <;> [simpa [α] using hhi; simpa [α] using hlo], Finset.card_singleton]
      have hH1 : partialGainSum h 1 = 1 / 2 := by simp [partialGainSum_def, h]
      have hR1 : residualMean h α 1 = 1 / 8 := by
        simp [residualMean_def, Fin.sum_univ_two, partialGainSum_def, h, α]; norm_num
      rw [hk1, hH1, hR1]
      linarith [show β ≤ 1 / 4 by simpa [α] using hhi], Real.sInf_empty]
  have hvar0 : branchVarB h α 0 = 0 := by
    have hk2 : thresholdCard α 0 = 2 := by
      rw [thresholdCard_def, show (Finset.univ.filter fun k : Fin 2 ↦ (0 : ℝ) ≤ α k) =
        Finset.univ from by ext k; fin_cases k <;> norm_num [α], Finset.card_univ, Fintype.card_fin]
    rw [branchVarB_def, hk2, partialGainSum_n hh]
    simp only [one_pow, mul_zero, sub_self, zero_mul, add_zero, zero_add]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Nat.not_le.mpr i.isLt]
  have hmax_pos : 0 < maxVarB (by omega) h α := by
    have hE_pos : 0 < maxVarE h α := by
      rw [maxVarE_def, Fin.sum_univ_two]
      simp [h, α]
      norm_num
    have hα0 : α ⟨0, by omega⟩ ∈ Set.Icc (0 : ℝ) (α ⟨0, by omega⟩) :=
      ⟨(hα_strict.pos _).le, le_rfl⟩
    have hle : maxVarE h (fun i ↦ min (α ⟨0, by omega⟩) (α i)) ≤ maxVarB (by omega) h α :=
      maxVarE_min_le_maxVarB hh hα_ord hα0
    have heq : (fun i : Fin 2 ↦ min (α ⟨0, by omega⟩) (α i)) = α := funext fun i ↦
      min_eq_right (hα_ord.antitone (Nat.zero_le _))
    rw [heq] at hle
    exact hE_pos.trans_le hle
  refine ⟨2, le_rfl, h, α, hh, hα_strict, by norm_num [α], fun htend ↦ ?_⟩
  have heq := tendsto_nhds_unique (bcCapacity_lowSNR_tendsto hh hα_ord) htend
  rw [hraw, hvar0] at heq
  linarith

/-! ### High-SNR Asymptotic Capacity Expressions (`thm:highsnr`, `app:proofs-asymp`) -/

private lemma continuous_sum_univ_asymp {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

private lemma dualNormConst_tendsto_zero {n : ℕ} (h lam : Fin n → ℝ) :
    Tendsto (fun δ : ℝ ↦ dualNormConst h lam δ) (𝓝[>] 0) (𝓝 (dualNormConst h lam 0)) := by
  let f : ℝ → ℝ := fun y ↦ Real.exp
    (-((if hn : 0 < n then lam ⟨0, hn⟩ else 0) * y) -
      ∑ i : Fin n, if 1 ≤ (i : ℕ) then lam i * max (y - partialGainSum h i) 0 else 0)
  have hf_cont : Continuous f := by
    dsimp only [f]
    refine Real.continuous_exp.comp (Continuous.sub (Continuous.neg ?_)
      (continuous_sum_univ_asymp fun i ↦ ?_))
    · split_ifs <;> fun_prop
    · split_ifs <;> fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.continuousOn : ContinuousOn f (Set.Icc 1 2))
  have hM_nn : 0 ≤ M := (norm_nonneg (f 1)).trans (hM 1 ⟨le_rfl, by norm_num⟩)
  have hM_lim : Tendsto (fun δ : ℝ ↦ M * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul M).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := dualNormConst h lam 0)).sub hM_lim)
    (by simpa using (tendsto_const_nhds (x := dualNormConst h lam 0)).add hM_lim)
    ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with δ ⟨hδ0, hδ1⟩
    simp only [dualNormConst_def, add_zero]
    change (∫ y in (0 : ℝ)..1, f y) - M * δ ≤ ∫ y in (0 : ℝ)..(1 + δ), f y
    have hsplit : ∫ y in (0 : ℝ)..(1 + δ), f y =
        (∫ y in (0 : ℝ)..1, f y) + ∫ y in (1 : ℝ)..(1 + δ), f y :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 1) (hf_cont.intervalIntegrable 1 (1 + δ))).symm
    have hnn : 0 ≤ ∫ y in (1 : ℝ)..(1 + δ), f y :=
      intervalIntegral.integral_nonneg (by linarith) fun y _ ↦ (Real.exp_pos _).le
    rw [hsplit]; linarith [mul_nonneg hM_nn hδ0.le]
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with δ ⟨hδ0, hδ1⟩
    simp only [dualNormConst_def, add_zero]
    change ∫ y in (0 : ℝ)..(1 + δ), f y ≤ (∫ y in (0 : ℝ)..1, f y) + M * δ
    have hsplit : ∫ y in (0 : ℝ)..(1 + δ), f y =
        (∫ y in (0 : ℝ)..1, f y) + ∫ y in (1 : ℝ)..(1 + δ), f y :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 1) (hf_cont.intervalIntegrable 1 (1 + δ))).symm
    have htail : ∫ y in (1 : ℝ)..(1 + δ), f y ≤ M * δ := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := 1) (b := 1 + δ)
        (C := M) fun y hy ↦ by
          rw [Set.uIoc_of_le (by linarith)] at hy
          exact hM y ⟨hy.1.le, hy.2.trans (by linarith)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
        fun _ _ ↦ (Real.exp_pos _).le), add_sub_cancel_left, abs_of_nonneg hδ0.le] at hb
      exact hb
    rw [hsplit]; linarith

private lemma tendsto_duality_nonneg_sub_log {n : ℕ} (h α lam : Fin n → ℝ) :
    Tendsto (fun σ : ℝ ↦
      Real.log (1 + dualNormConst h lam (Real.sqrt σ) /
          (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
        ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i) +
        ∑ i : Fin n, lam i * σ / Real.sqrt (2 * Real.pi) *
          (1 - Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2))) -
        Real.log (1 / σ)) (𝓝[>] 0)
      (𝓝 (-2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + dualProfileObj h α lam)) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ Real.sqrt_pos.mpr hσ)
  have hP_lim : Tendsto (fun σ : ℝ ↦ dualNormConst h lam (Real.sqrt σ)) (𝓝[>] 0)
      (𝓝 (dualNormConst h lam 0)) := (dualNormConst_tendsto_zero h lam).comp hsqrt
  have hc_pos : 0 < Real.sqrt (2 * Real.pi * Real.exp 1) := by positivity
  have hZ_pos : 0 < dualNormConst h lam 0 := dualNormConst_zero_pos h lam
  have harg : Tendsto (fun σ : ℝ ↦
      σ + dualNormConst h lam (Real.sqrt σ) / Real.sqrt (2 * Real.pi * Real.exp 1)) (𝓝[>] 0)
      (𝓝 (dualNormConst h lam 0 / Real.sqrt (2 * Real.pi * Real.exp 1))) := by
    have h0 := ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).add
      (hP_lim.div_const (Real.sqrt (2 * Real.pi * Real.exp 1)))
    simpa using h0
  have hlog_lim : Tendsto (fun σ : ℝ ↦
      Real.log (σ + dualNormConst h lam (Real.sqrt σ) / Real.sqrt (2 * Real.pi * Real.exp 1)))
      (𝓝[>] 0) (𝓝 (Real.log (dualNormConst h lam 0) -
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1))) := by
    have hl := (Real.continuousAt_log (div_pos hZ_pos hc_pos).ne').tendsto.comp harg
    rw [Real.log_div hZ_pos.ne' hc_pos.ne', Real.log_sqrt (by positivity)] at hl
    simpa [Function.comp_def, div_eq_inv_mul] using hl
  have herr_lim : Tendsto (fun σ : ℝ ↦ ∑ i : Fin n, lam i * σ / Real.sqrt (2 * Real.pi) *
      (1 - Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
    let B : ℝ := ∑ i : Fin n, |lam i| / Real.sqrt (2 * Real.pi)
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ by positivity
    refine squeeze_zero_norm' (a := fun σ : ℝ ↦ B * σ) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum_le : ∑ i : Fin n, |lam i * σ / Real.sqrt (2 * Real.pi) *
          (1 - Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2)))| ≤
          ∑ i : Fin n, |lam i| / Real.sqrt (2 * Real.pi) * σ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have he1 : |1 - Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2))| ≤ 1 := by
          have hexp_pos : 0 < Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2)) := Real.exp_pos _
          have hexp_le : Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
              (by positivity))
          rw [abs_of_nonneg (sub_nonneg.mpr hexp_le)]; linarith
        rw [abs_mul, abs_div, abs_mul, abs_of_pos hσ,
          abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
        calc |lam i| * σ / Real.sqrt (2 * Real.pi) *
              |1 - Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2))|
            ≤ |lam i| * σ / Real.sqrt (2 * Real.pi) * 1 :=
              mul_le_mul_of_nonneg_left he1 (by positivity)
          _ = |lam i| / Real.sqrt (2 * Real.pi) * σ := by ring
      rwa [← Finset.sum_mul] at hsum_le
    · have hc : Tendsto (fun σ : ℝ ↦ B * σ) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_const_mul B).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      exact hc
  have htot := (hlog_lim.add (tendsto_const_nhds
    (x := ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i)))).add herr_lim
  rw [add_zero] at htot
  have hlim_eq : Real.log (dualNormConst h lam 0) - 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) +
      ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i) =
      -2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + dualProfileObj h α lam := by
    rw [dualProfileObj_def]; ring
  rw [hlim_eq] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  have hP := dualNormConst_pos h lam (Real.sqrt_pos.mpr hσ)
  have hlog_sub : Real.log (1 + dualNormConst h lam (Real.sqrt σ) /
      (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) - Real.log (1 / σ) =
      Real.log (σ + dualNormConst h lam (Real.sqrt σ) / Real.sqrt (2 * Real.pi * Real.exp 1)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp [hσ.ne', hc_pos.ne']
  linarith

private lemma tendsto_duality_nonpos_sub_log {n : ℕ} (hn : 0 < n) (h α lam : Fin n → ℝ) :
    Tendsto (fun σ : ℝ ↦
      Real.log (1 + dualNormConst h lam (Real.sqrt σ) /
          (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
        ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i) +
        (∑ i : Fin n, if 1 ≤ (i : ℕ) then
          lam i * σ / Real.sqrt (2 * Real.pi) *
            (1 - Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2)))
        else 0) +
        lam ⟨0, hn⟩ * σ * (gaussianPDFReal 0 1 (1 / σ) -
          gaussianPDFReal 0 1 (Real.sqrt σ / σ)) -
        lam ⟨0, hn⟩ * (gaussianQ (1 / σ) + gaussianQ (Real.sqrt σ / σ)) -
        Real.log (1 / σ)) (𝓝[>] 0)
      (𝓝 (-2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + dualProfileObj h α lam)) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ Real.sqrt_pos.mpr hσ)
  have hP_lim : Tendsto (fun σ : ℝ ↦ dualNormConst h lam (Real.sqrt σ)) (𝓝[>] 0)
      (𝓝 (dualNormConst h lam 0)) := (dualNormConst_tendsto_zero h lam).comp hsqrt
  have hc_pos : 0 < Real.sqrt (2 * Real.pi * Real.exp 1) := by positivity
  have hZ_pos : 0 < dualNormConst h lam 0 := dualNormConst_zero_pos h lam
  have harg : Tendsto (fun σ : ℝ ↦
      σ + dualNormConst h lam (Real.sqrt σ) / Real.sqrt (2 * Real.pi * Real.exp 1)) (𝓝[>] 0)
      (𝓝 (dualNormConst h lam 0 / Real.sqrt (2 * Real.pi * Real.exp 1))) := by
    have h0 := ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).add
      (hP_lim.div_const (Real.sqrt (2 * Real.pi * Real.exp 1)))
    simpa using h0
  have hlog_lim : Tendsto (fun σ : ℝ ↦
      Real.log (σ + dualNormConst h lam (Real.sqrt σ) / Real.sqrt (2 * Real.pi * Real.exp 1)))
      (𝓝[>] 0) (𝓝 (Real.log (dualNormConst h lam 0) -
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1))) := by
    have hl := (Real.continuousAt_log (div_pos hZ_pos hc_pos).ne').tendsto.comp harg
    rw [Real.log_div hZ_pos.ne' hc_pos.ne', Real.log_sqrt (by positivity)] at hl
    simpa [Function.comp_def, div_eq_inv_mul] using hl
  have herr_sum : Tendsto (fun σ : ℝ ↦ ∑ i : Fin n, if 1 ≤ (i : ℕ) then
      lam i * σ / Real.sqrt (2 * Real.pi) *
        (1 - Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2))) else 0) (𝓝[>] 0) (𝓝 0) := by
    let B : ℝ := ∑ i : Fin n, |lam i| / Real.sqrt (2 * Real.pi)
    refine squeeze_zero_norm' (a := fun σ : ℝ ↦ B * σ) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum_le : (∑ i : Fin n, |if 1 ≤ (i : ℕ) then lam i * σ / Real.sqrt (2 * Real.pi) *
          (1 - Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2))) else 0|) ≤
          ∑ i : Fin n, |lam i| / Real.sqrt (2 * Real.pi) * σ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs
        · have he1 : |1 - Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2))| ≤ 1 := by
            have hexp_pos : 0 < Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2)) := Real.exp_pos _
            have hexp_le : Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
            rw [abs_of_nonneg (sub_nonneg.mpr hexp_le)]; linarith
          rw [abs_mul, abs_div, abs_mul, abs_of_pos hσ,
            abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
          calc |lam i| * σ / Real.sqrt (2 * Real.pi) *
                |1 - Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2))|
              ≤ |lam i| * σ / Real.sqrt (2 * Real.pi) * 1 :=
                mul_le_mul_of_nonneg_left he1 (by positivity)
            _ = |lam i| / Real.sqrt (2 * Real.pi) * σ := by ring
        · rw [abs_zero]; positivity
      rwa [← Finset.sum_mul] at hsum_le
    · simpa using ((continuous_const_mul B).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have herr_pdf : Tendsto (fun σ : ℝ ↦ lam ⟨0, hn⟩ * σ *
      (gaussianPDFReal 0 1 (1 / σ) - gaussianPDFReal 0 1 (Real.sqrt σ / σ))) (𝓝[>] 0) (𝓝 0) := by
    let B : ℝ := |lam ⟨0, hn⟩| * (2 / Real.sqrt (2 * Real.pi))
    refine squeeze_zero_norm' (a := fun σ : ℝ ↦ B * σ) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
      have hpdf_le : ∀ x : ℝ, |gaussianPDFReal 0 1 x| ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun x ↦ by
        rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
          TauCeti.Probability.gaussianPDFReal_zero_one]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (by positivity)))
      have hdiff_le : |gaussianPDFReal 0 1 (1 / σ) - gaussianPDFReal 0 1 (Real.sqrt σ / σ)| ≤
          2 / Real.sqrt (2 * Real.pi) :=
        calc |gaussianPDFReal 0 1 (1 / σ) - gaussianPDFReal 0 1 (Real.sqrt σ / σ)|
            ≤ |gaussianPDFReal 0 1 (1 / σ)| + |gaussianPDFReal 0 1 (Real.sqrt σ / σ)| :=
              abs_sub _ _
          _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ + (Real.sqrt (2 * Real.pi))⁻¹ :=
              add_le_add (hpdf_le _) (hpdf_le _)
          _ = 2 / Real.sqrt (2 * Real.pi) := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hσ]
      calc |lam ⟨0, hn⟩| * σ * |gaussianPDFReal 0 1 (1 / σ) -
            gaussianPDFReal 0 1 (Real.sqrt σ / σ)|
          ≤ |lam ⟨0, hn⟩| * σ * (2 / Real.sqrt (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ = B * σ := by dsimp [B]; ring
    · simpa using ((continuous_const_mul B).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hQ1 : Tendsto (fun σ : ℝ ↦ gaussianQ (1 / σ)) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun σ : ℝ ↦ 1 / σ) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    exact tendsto_gaussianQ_atTop.comp hinv
  have hQ2 : Tendsto (fun σ : ℝ ↦ gaussianQ (Real.sqrt σ / σ)) (𝓝[>] 0) (𝓝 0) := by
    refine ((tendsto_gaussianQ_atTop.comp tendsto_inv_nhdsGT_zero).comp hsqrt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    dsimp only [Function.comp_def]
    congr 1; field_simp [(Real.sqrt_pos.mpr hσ).ne']
    exact (Real.sq_sqrt hσ.le).symm
  have herr_Q : Tendsto (fun σ : ℝ ↦
      lam ⟨0, hn⟩ * (gaussianQ (1 / σ) + gaussianQ (Real.sqrt σ / σ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hQ1.add hQ2).const_mul (lam ⟨0, hn⟩)
  have htot := (((hlog_lim.add (tendsto_const_nhds
    (x := ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i)))).add
      herr_sum).add herr_pdf).sub herr_Q
  simp only [add_zero, sub_zero] at htot
  have hlim_eq : Real.log (dualNormConst h lam 0) - 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) +
      ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i) =
      -2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + dualProfileObj h α lam := by
    rw [dualProfileObj_def]; ring
  rw [hlim_eq] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  have hP := dualNormConst_pos h lam (Real.sqrt_pos.mpr hσ)
  have hlog_sub : Real.log (1 + dualNormConst h lam (Real.sqrt σ) /
      (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) - Real.log (1 / σ) =
      Real.log (σ + dualNormConst h lam (Real.sqrt σ) / Real.sqrt (2 * Real.pi * Real.exp 1)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp [hσ.ne', hc_pos.ne']
  linarith

private lemma integrable_mul_dualBasis_of_unitSupport {n : ℕ} (h : Fin n → ℝ)
    {p : ℝ → ℝ} (hp_prob : IsProbabilityDensity p)
    (hp_supp : ∀ s ∉ Set.Icc (0 : ℝ) 1, p s = 0) (i : Fin n) :
    Integrable (fun s ↦ p s * dualBasis h i s) volume := by
  refine ((hp_prob.integrable.const_mul (1 + |partialGainSum h i|)).mono'
    (hp_prob.integrable.aestronglyMeasurable.mul
      (Continuous.measurable (by
        rw [show dualBasis h i = fun s ↦ if (i : ℕ) = 0 then s else
          max (s - partialGainSum h i) 0 from funext (dualBasis_def h i)]
        split_ifs <;> fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun s ↦ ?_))
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · have hbas : |dualBasis h i s| ≤ 1 + |partialGainSum h i| := by
      rw [dualBasis_eq_posPart h i hs.1, abs_of_nonneg (le_max_right _ _)]
      refine max_le ((le_abs_self _).trans ((abs_sub s _).trans ?_)) (by positivity)
      rw [abs_of_nonneg hs.1]; linarith [hs.2]
    rw [norm_mul, Real.norm_of_nonneg (hp_prob.nonneg s)]
    calc p s * |dualBasis h i s| ≤ p s * (1 + |partialGainSum h i|) :=
          mul_le_mul_of_nonneg_left hbas (hp_prob.nonneg s)
      _ = (1 + |partialGainSum h i|) * p s := mul_comm _ _
  · rw [hp_supp s hs, zero_mul, norm_zero]; positivity

private lemma shannonDiffEntropy_le_dualProfileObj {n : ℕ} (hn0 : 0 < n) {h α lam : Fin n → ℝ}
    {p : ℝ → ℝ} (hp_prob : IsProbabilityDensity p)
    (hp_supp : ∀ s ∉ Set.Icc (0 : ℝ) 1, p s = 0)
    (hp_log : Integrable (fun s ↦ p s * Real.log (p s)) volume)
    (hint_basis : ∀ i : Fin n, Integrable (fun s ↦ p s * dualBasis h i s) volume)
    (hsum_le : ∑ i : Fin n, lam i * ∫ s, p s * dualBasis h i s ≤
      ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i)) :
    shannonDiffEntropy p ≤ dualProfileObj h α lam := by
  have hpt : ∀ s : ℝ,
      p s * dualExponent h lam s - p s * Real.log (dualNormConst h lam 0) -
        p s * Real.log (p s) ≤ maxEntropyPDF h lam s - p s := fun s ↦ by
    rcases (hp_prob.nonneg s).eq_or_lt with hp0 | hps
    · rw [← hp0]; simp [maxEntropyPDF_nonneg h lam s]
    · have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
        by_contra hnot; linarith [hp_supp s hnot]
      have hqs : 0 < maxEntropyPDF h lam s := by
        simp only [maxEntropyPDF_def, hs, ↓reduceIte]
        exact div_pos (Real.exp_pos _) (dualNormConst_zero_pos h lam)
      have hlog_q : Real.log (maxEntropyPDF h lam s) =
          dualExponent h lam s - Real.log (dualNormConst h lam 0) := by
        simp only [maxEntropyPDF_def, hs, ↓reduceIte]
        rw [Real.log_div (Real.exp_pos _).ne' (dualNormConst_zero_pos h lam).ne', Real.log_exp]
      have hlog_le := Real.log_le_sub_one_of_pos (div_pos hqs hps)
      have hm := mul_le_mul_of_nonneg_left hlog_le hps.le
      rw [Real.log_div hqs.ne' hps.ne', hlog_q] at hm
      calc p s * dualExponent h lam s - p s * Real.log (dualNormConst h lam 0) -
            p s * Real.log (p s)
          = p s * (dualExponent h lam s - Real.log (dualNormConst h lam 0) -
              Real.log (p s)) := by ring
        _ ≤ p s * (maxEntropyPDF h lam s / p s - 1) := hm
        _ = maxEntropyPDF h lam s - p s := by field_simp [hps.ne']
  have hint_exp : Integrable (fun s ↦ p s * dualExponent h lam s) volume := by
    have hrew : (fun s ↦ p s * dualExponent h lam s) =
        fun s ↦ -∑ i : Fin n, lam i * (p s * dualBasis h i s) := by
      ext s; rw [dualExponent_eq_neg_sum hn0, mul_neg, Finset.mul_sum, neg_inj]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew]
    exact (integrable_finsetSum _ fun i _ ↦ (hint_basis i).const_mul (lam i)).neg
  have hint_sub : Integrable (fun s ↦ p s * dualExponent h lam s -
      p s * Real.log (dualNormConst h lam 0)) volume :=
    hint_exp.sub (hp_prob.integrable.mul_const _)
  have hint_lhs : Integrable (fun s ↦ p s * dualExponent h lam s -
      p s * Real.log (dualNormConst h lam 0) - p s * Real.log (p s)) volume :=
    hint_sub.sub hp_log
  have hint_rhs : Integrable (fun s ↦ maxEntropyPDF h lam s - p s) volume :=
    (isProbabilityDensity_maxEntropyPDF h lam).integrable.sub hp_prob.integrable
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_sub (isProbabilityDensity_maxEntropyPDF h lam).integrable hp_prob.integrable,
    (isProbabilityDensity_maxEntropyPDF h lam).integral_eq_one, hp_prob.integral_eq_one,
    sub_self, integral_sub hint_sub hp_log,
    integral_sub hint_exp (hp_prob.integrable.mul_const _)] at hint_le
  have hlogZ_int : ∫ s, p s * Real.log (dualNormConst h lam 0) =
      Real.log (dualNormConst h lam 0) := by
    rw [integral_mul_const, hp_prob.integral_eq_one, one_mul]
  have hexp_int : ∫ s, p s * dualExponent h lam s =
      -∑ i : Fin n, lam i * ∫ s, p s * dualBasis h i s := by
    have hrew : (fun s ↦ p s * dualExponent h lam s) =
        fun s ↦ -∑ i : Fin n, lam i * (p s * dualBasis h i s) := by
      ext s; rw [dualExponent_eq_neg_sum hn0, mul_neg, Finset.mul_sum, neg_inj]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew, integral_neg, integral_finsetSum _ fun i _ ↦ (hint_basis i).const_mul (lam i)]
    simp_rw [integral_const_mul]
  rw [hlogZ_int, hexp_int] at hint_le
  rw [dualProfileObj_def, shannonDiffEntropy_def]
  linarith

private lemma ec_dualProfileObj_lowerBound {n : ℕ} (hn : 2 ≤ n) {h α : Fin n → ℝ}
    (hh : IsGainVector h) (hα : IsStrictOrderedIntensity α) :
    ∃ C : ℝ, ∀ lam : Fin n → ℝ, (∀ i : Fin n, 0 < (i : ℕ) → 0 ≤ lam i) →
      C ≤ dualProfileObj h α lam := by
  have hn0 : 0 < n := by omega
  rcases (hα.le_one ⟨0, hn0⟩).eq_or_lt with hα0 | hα0
  · let h0 : ℝ := h ⟨0, hn0⟩
    let r : ℝ := 1 - h0
    have hr_pos : 0 < r := by
      have hpos1 := one_sub_partialGainSum_pos hh (show 1 < n by omega)
      have hpgs1 : partialGainSum h 1 = h ⟨0, hn0⟩ := by
        rw [partialGainSum_succ_of_lt h (by omega), partialGainSum_zero, zero_add]
      rwa [hpgs1] at hpos1
    have h1_eq : h0 + r = 1 := by dsimp [r]; ring
    have h0_le_1 : h0 ≤ 1 := by linarith [hr_pos]
    let h' : Fin (n - 1) → ℝ := fun j ↦ h ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ / r
    let α' : Fin (n - 1) → ℝ := fun j ↦ α ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩
    have hh' : IsGainVector h' := by
      have hsplit : ∑ i : Fin n, h i = h ⟨0, hn0⟩ + ∑ j : Fin (n - 1),
          h ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [Fin.sum_univ_succ]; rfl
      have hsum : ∑ j : Fin (n - 1), h ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ = r := by
        linarith [hh.sum_eq_one]
      refine isGainVector_iff.mpr ⟨fun j ↦ div_pos (hh.pos _) hr_pos, ?_⟩
      dsimp only [h']; rw [← Finset.sum_div, hsum, div_self hr_pos.ne']
    have hα' : IsStrictOrderedIntensity α' := isStrictOrderedIntensity_iff.mpr
      ⟨fun j ↦ ⟨hα.pos _, hα.le_one _⟩, fun i j hij ↦
        hα.strictAnti (show (⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin n) <
          ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ from Nat.succ_lt_succ hij)⟩
    have hα'_0 : α' ⟨0, by omega⟩ < 1 := by
      dsimp only [α']; rw [← hα0]
      exact hα.strictAnti (show (⟨0, hn0⟩ : Fin n) < ⟨1, by omega⟩ from Nat.zero_lt_one)
    obtain ⟨μStar, _, hμ'_unit, hμ'_mean, hμ'_stop, _⟩ :=
      exists_maxEntropyMeasure_ec hh' hα' hα'_0
    have hμ'_prob : IsProbabilityMeasure (maxEntropyMeasure h' μStar) :=
      hμ'_unit.isProbabilityMeasure
    let p : ℝ → ℝ := fun s ↦
      if s ∈ Set.Icc h0 1 then maxEntropyPDF h' μStar ((s - h0) / r) / r else 0
    have hp_pull : ∀ g : ℝ → ℝ,
        ∫ s, p s * g s = ∫ t, maxEntropyPDF h' μStar t * g (h0 + r * t) := fun g ↦ by
      let F : ℝ → ℝ := fun s ↦ maxEntropyPDF h' μStar ((s - h0) / r) * g s
      have hrew_lhs : (fun s ↦ p s * g s) = (Set.Icc h0 1).indicator fun s ↦ F s / r := by
        ext s; dsimp only [p, F]; rw [Set.indicator_apply]; split_ifs with hs <;> ring
      have hrew_rhs : (fun t ↦ maxEntropyPDF h' μStar t * g (h0 + r * t)) =
          (Set.Icc (0 : ℝ) 1).indicator fun t ↦ maxEntropyPDF h' μStar t * g (h0 + r * t) := by
        ext t; rw [Set.indicator_apply]; split_ifs with ht
        · rfl
        · simp [maxEntropyPDF_def, ht]
      have hcomp1 := intervalIntegral.integral_comp_mul_left
        (fun u ↦ F (h0 + u)) (a := 0) (b := 1) hr_pos.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at hcomp1
      have hcomp2 := intervalIntegral.integral_comp_add_left F h0 (a := 0) (b := r)
      simp only [add_zero] at hcomp2
      rw [h1_eq] at hcomp2
      have hF_eval : ∀ t : ℝ, F (h0 + r * t) = maxEntropyPDF h' μStar t * g (h0 + r * t) :=
        fun t ↦ by
          dsimp only [F]
          rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hr_pos.ne']
      rw [hrew_lhs, integral_indicator measurableSet_Icc,
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le h0_le_1, intervalIntegral.integral_div,
        div_eq_inv_mul, ← hcomp2, ← hcomp1, hrew_rhs, integral_indicator measurableSet_Icc,
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral.integral_congr fun t _ ↦ hF_eval t
    have hp_prob : IsProbabilityDensity p := by
      have hrew : p = (Set.Icc h0 1).indicator (fun s ↦
          (Real.exp (dualExponent h' μStar ((s - h0) / r)) / dualNormConst h' μStar 0) / r) := by
        ext s; dsimp only [p]; rw [Set.indicator_apply]; split_ifs with hs
        · have ht : (s - h0) / r ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (sub_nonneg.mpr hs.1) hr_pos.le,
              (div_le_one hr_pos).mpr (by linarith [hs.2])⟩
          simp only [maxEntropyPDF_def, ht, ↓reduceIte]
        · rfl
      refine ⟨fun s ↦ by
        dsimp only [p]; split_ifs
        · exact div_nonneg (maxEntropyPDF_nonneg h' μStar _) hr_pos.le
        · exact le_rfl, ?_, ?_⟩
      · rw [hrew]; refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
        exact (((Real.continuous_exp.comp ((continuous_dualExponent h' μStar).comp
          ((continuous_id.sub continuous_const).div_const r))).div_const _).div_const
          r).continuousOn.integrableOn_Icc
      · have h1 := hp_pull (fun _ ↦ 1)
        simp only [mul_one] at h1
        exact h1.trans (isProbabilityDensity_maxEntropyPDF h' μStar).integral_eq_one
    have hp_supp : ∀ s ∉ Set.Icc (0 : ℝ) 1, p s = 0 := fun s hs ↦ by
      dsimp only [p]; split_ifs with hs0
      · exact absurd ⟨(hh.pos _).le.trans hs0.1, hs0.2⟩ hs
      · rfl
    have hp_log : Integrable (fun s ↦ p s * Real.log (p s)) volume := by
      let g : ℝ → ℝ := fun s ↦
        (Real.exp (dualExponent h' μStar ((s - h0) / r)) / dualNormConst h' μStar 0) / r
      have hg_cont : Continuous g :=
        ((Real.continuous_exp.comp ((continuous_dualExponent h' μStar).comp
          ((continuous_id.sub continuous_const).div_const r))).div_const _).div_const r
      have hrew : (fun s ↦ p s * Real.log (p s)) =
          (Set.Icc h0 1).indicator fun s ↦ g s * Real.log (g s) := by
        ext s; dsimp only [p, g]; rw [Set.indicator_apply]; split_ifs with hs
        · have ht : (s - h0) / r ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (sub_nonneg.mpr hs.1) hr_pos.le,
              (div_le_one hr_pos).mpr (by linarith [hs.2])⟩
          simp only [maxEntropyPDF_def, ht, ↓reduceIte]
        · simp
      rw [hrew]; exact (integrable_indicator_iff measurableSet_Icc).mpr
        (Real.continuous_mul_log.comp hg_cont).continuousOn.integrableOn_Icc
    let C : ∀ {m : ℕ}, (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ :=
      fun g β i ↦ (1 - partialGainSum g i) * residualMean g β i
    have hPGS : ∀ k : ℕ, partialGainSum h (k + 1) = h0 + r * partialGainSum h' k := fun k ↦ by
      have hsplit : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i = f ⟨0, hn0⟩ + ∑ j : Fin (n - 1),
          f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := fun f ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [Fin.sum_univ_succ]; rfl
      rw [partialGainSum_def, hsplit, partialGainSum_def, Finset.mul_sum]
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_lt_add_iff_right]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [h']; split_ifs <;> [exact (mul_div_cancel₀ _ hr_pos.ne').symm;
        exact (mul_zero r).symm]
    have hC0 : C h α ⟨0, hn0⟩ = h0 + r * C h' α' ⟨0, by omega⟩ := by
      have hsplit : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i = f ⟨0, hn0⟩ + ∑ j : Fin (n - 1),
          f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := fun f ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [Fin.sum_univ_succ]; rfl
      dsimp only [C]
      rw [residualMean_mul hh α 0, residualMean_mul hh' α' 0, hsplit, Finset.mul_sum]
      simp only [Nat.zero_le, ↓reduceIte, hα0, mul_one]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [h', α']; field_simp [hr_pos.ne']
    have hCj : ∀ j : Fin (n - 1), C h α ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ =
        r * C h' α' j := fun j ↦ by
      have hsplit : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i = f ⟨0, hn0⟩ + ∑ j : Fin (n - 1),
          f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := fun f ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [Fin.sum_univ_succ]; rfl
      dsimp only [C]
      rw [residualMean_mul hh α (j.1 + 1), residualMean_mul hh' α' j.1, hsplit, Finset.mul_sum]
      have hnot : ¬ ((j : ℕ) + 1 ≤ 0) := Nat.not_succ_le_zero _
      simp only [ite_eq_right hnot, zero_add, Nat.add_le_add_iff_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [h', α']; split_ifs <;> [field_simp [hr_pos.ne']; exact (mul_zero r).symm]
    have hbas_bound : ∀ i : Fin n,
        (if (i : ℕ) = 0 then ∫ s, p s * dualBasis h i s = C h α i
         else ∫ s, p s * dualBasis h i s ≤ C h α i) := fun i ↦ by
      have hmeas_eq : ∀ f : ℝ → ℝ,
          ∫ t, maxEntropyPDF h' μStar t * f t = ∫ t, f t ∂(maxEntropyMeasure h' μStar) :=
        fun f ↦ by
          rw [maxEntropyMeasure_def, integral_withDensity_eq_integral_toReal_smul
            (measurable_maxEntropyPDF h' μStar).ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (maxEntropyPDF_nonneg h' μStar t)]
      rw [hp_pull, hmeas_eq]
      by_cases hi0 : (i : ℕ) = 0
      · simp only [hi0, ↓reduceIte]
        have hi_eq : i = ⟨0, hn0⟩ := Fin.ext hi0
        rw [hi_eq, hC0]
        have hdb : (fun t : ℝ ↦ dualBasis h ⟨0, hn0⟩ (h0 + r * t)) = fun t ↦ h0 + r * t := by
          ext t; simp [dualBasis_def]
        rw [hdb, integral_add (f := fun _ ↦ h0) (g := fun t ↦ r * t)
            (integrable_const h0) (hμ'_unit.integrable_id.const_mul r),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hμ'_mean]
        dsimp only [C]
        rw [partialGainSum_zero, sub_zero, one_mul, residualMean_zero hh' α']
      · simp only [hi0, ↓reduceIte]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        have hm_lt : m < n - 1 := by have := i.isLt; omega
        have hi_eq : (i : ℕ) = m + 1 := hm
        have hdb : (fun t : ℝ ↦ dualBasis h i (h0 + r * t)) =ᵐ[maxEntropyMeasure h' μStar]
            fun t ↦ r * max (t - partialGainSum h' m) 0 := by
          filter_upwards [hμ'_unit.ae_mem_Icc] with t ht
          have h0_nn : 0 ≤ h0 + r * t := add_nonneg (hh.pos _).le (mul_nonneg hr_pos.le ht.1)
          rw [dualBasis_eq_posPart h i h0_nn, show partialGainSum h i = partialGainSum h (m + 1) by
              congr 1, hPGS m,
            show h0 + r * t - (h0 + r * partialGainSum h' m) =
              r * (t - partialGainSum h' m) by ring]
          conv_lhs => rw [show (0 : ℝ) = r * 0 by ring, ← mul_max_of_nonneg _ _ hr_pos.le]
        rw [integral_congr_ae hdb, integral_const_mul,
          ← stopLossIntegral_eq_integral_posPart hμ'_unit (partialGainSum_le_one hh' m),
          show i = ⟨m + 1, by omega⟩ from Fin.ext hi_eq, hCj ⟨m, hm_lt⟩]
        refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [partialGainSum_zero, stopLossIntegral_zero hμ'_unit, hμ'_mean]
          dsimp only [C]
          rw [partialGainSum_zero, sub_zero, one_mul, residualMean_zero hh' α']
        · exact hμ'_stop m hm0 hm_lt
    refine ⟨shannonDiffEntropy p, fun lam hlam ↦ ?_⟩
    refine shannonDiffEntropy_le_dualProfileObj hn0 hp_prob hp_supp hp_log
      (integrable_mul_dualBasis_of_unitSupport h hp_prob hp_supp) ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hb := hbas_bound i
    by_cases hi0 : (i : ℕ) = 0
    · simp only [hi0, ↓reduceIte] at hb; dsimp only [C] at hb; rw [hb]
    · simp only [hi0, ↓reduceIte] at hb; dsimp only [C] at hb
      exact mul_le_mul_of_nonneg_left hb (hlam i (Nat.pos_of_ne_zero hi0))
  · obtain ⟨lamStar, _, hμ_unit, hμ_mean, hμ_stop, hμ_ent⟩ :=
      exists_maxEntropyMeasure_ec hh hα hα0
    refine ⟨gammaE h α, fun lam hlam ↦ ?_⟩
    rw [← hμ_ent]
    refine shannonDiffEntropy_le_dualProfileObj hn0 (isProbabilityDensity_maxEntropyPDF h lamStar)
      (fun s hs ↦ by simp [maxEntropyPDF_def, hs]) (integrable_mul_log_maxEntropyPDF h lamStar)
      (integrable_mul_dualBasis_of_unitSupport h (isProbabilityDensity_maxEntropyPDF h lamStar)
        (fun s hs ↦ by simp [maxEntropyPDF_def, hs])) ?_
    have hmeas_eq : ∀ f : ℝ → ℝ,
        ∫ t, maxEntropyPDF h lamStar t * f t = ∫ t, f t ∂(maxEntropyMeasure h lamStar) :=
      fun f ↦ by
        rw [maxEntropyMeasure_def, integral_withDensity_eq_integral_toReal_smul
          (measurable_maxEntropyPDF h lamStar).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (maxEntropyPDF_nonneg h lamStar t)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hmeas_eq]
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = ⟨0, hn0⟩ := Fin.ext hi0
      rw [hi_eq]
      have hdb : dualBasis h ⟨0, hn0⟩ = id := funext fun s ↦ by simp [dualBasis_def]
      rw [hdb, show (∫ t : ℝ, id t ∂maxEntropyMeasure h lamStar) =
          ∫ t, t ∂maxEntropyMeasure h lamStar from rfl, hμ_mean,
        Fin.val_mk, partialGainSum_zero, sub_zero, one_mul, residualMean_zero hh α]
    · have hpos_i : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero hi0
      have hdb : (fun t ↦ dualBasis h i t) =ᵐ[maxEntropyMeasure h lamStar]
          fun t ↦ max (t - partialGainSum h i) 0 :=
        hμ_unit.ae_mem_Icc.mono fun t ht ↦ dualBasis_eq_posPart h i ht.1
      rw [integral_congr_ae hdb,
        ← stopLossIntegral_eq_integral_posPart hμ_unit (partialGainSum_le_one hh i)]
      exact mul_le_mul_of_nonneg_left (hμ_stop i.1 hpos_i i.isLt) (hlam i hpos_i)

private lemma bc_dualProfileObj_lowerBound {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsStrictOrderedIntensity α) :
    ∀ lam : Fin n → ℝ, (∀ i : Fin n, 0 ≤ lam i) → gammaB h α ≤ dualProfileObj h α lam := by
  have hn0 : 0 < n := hh.pos_dim
  obtain ⟨lamStar, _, hμ_unit, hμ_stop, hμ_ent⟩ := exists_maxEntropyMeasure_bc hh hα
  intro lam hlam
  rw [← hμ_ent]
  refine shannonDiffEntropy_le_dualProfileObj hn0 (isProbabilityDensity_maxEntropyPDF h lamStar)
    (fun s hs ↦ by simp [maxEntropyPDF_def, hs]) (integrable_mul_log_maxEntropyPDF h lamStar)
    (integrable_mul_dualBasis_of_unitSupport h (isProbabilityDensity_maxEntropyPDF h lamStar)
      (fun s hs ↦ by simp [maxEntropyPDF_def, hs])) ?_
  have hmeas_eq : ∀ f : ℝ → ℝ,
      ∫ t, maxEntropyPDF h lamStar t * f t = ∫ t, f t ∂(maxEntropyMeasure h lamStar) :=
    fun f ↦ by
      rw [maxEntropyMeasure_def, integral_withDensity_eq_integral_toReal_smul
        (measurable_maxEntropyPDF h lamStar).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (maxEntropyPDF_nonneg h lamStar t)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hmeas_eq]
  have hdb : (fun t ↦ dualBasis h i t) =ᵐ[maxEntropyMeasure h lamStar]
      fun t ↦ max (t - partialGainSum h i) 0 :=
    hμ_unit.ae_mem_Icc.mono fun t ht ↦ dualBasis_eq_posPart h i ht.1
  rw [integral_congr_ae hdb,
    ← stopLossIntegral_eq_integral_posPart hμ_unit (partialGainSum_le_one hh i)]
  exact mul_le_mul_of_nonneg_left (hμ_stop i.1 i.isLt) (hlam i)

/-- High-SNR asymptotic capacity for the EC-OIC (`thm:highsnr`,
`revised_version_black.tex:1099-1103`):
`lim_{σ → 0⁺} (C_E(h, α, σ) - log(1 / σ)) = -(1 / 2) log(2 π e) + γ_E(h, α)`. -/
theorem ecCapacity_highSNR_tendsto {n : ℕ} (hn : 2 ≤ n) {h α : Fin n → ℝ}
    (hh : IsGainVector h) (hα : IsStrictOrderedIntensity α) :
    Tendsto (fun σ : ℝ ↦ ecCapacity h α σ - Real.log (1 / σ)) (𝓝[>] 0)
      (𝓝 (-2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + gammaE h α)) := by
  have hn0 : 0 < n := by omega
  let L : ℝ := -2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + gammaE h α
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlow_tend : Tendsto (fun σ : ℝ ↦ 2⁻¹ * Real.log (1 + Real.exp (2 * gammaE h α) /
      (2 * Real.pi * Real.exp 1 * σ ^ 2)) - Real.log (1 / σ)) (𝓝[>] 0) (𝓝 L) := by
    have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    have hcont : ContinuousAt (fun σ : ℝ ↦ 2⁻¹ * Real.log (σ ^ 2 +
        Real.exp (2 * gammaE h α) / (2 * Real.pi * Real.exp 1))) 0 := by
      fun_prop (disch := positivity)
    have hlim : Tendsto (fun σ : ℝ ↦ 2⁻¹ * Real.log (σ ^ 2 +
        Real.exp (2 * gammaE h α) / (2 * Real.pi * Real.exp 1))) (𝓝[>] 0) (𝓝 L) := by
      have hval : 2⁻¹ * Real.log ((0 : ℝ) ^ 2 +
          Real.exp (2 * gammaE h α) / (2 * Real.pi * Real.exp 1)) = L := by
        rw [zero_pow two_ne_zero, zero_add, Real.log_div (Real.exp_pos _).ne' h2pe.ne',
          Real.log_exp]
        dsimp only [L]; ring
      simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    have hlog_inv : Real.log (1 / σ) = 2⁻¹ * Real.log (1 / σ ^ 2) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; ring
    rw [hlog_inv, ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    congr 2; field_simp [hσ2.ne', h2pe.ne']
  let S_E : Set ℝ := {dualEntropyObj h α ν₀ lam |
    (ν₀ : ℝ) (lam : Fin n → ℝ) (_ : ∀ i : Fin n, 0 < i.val → 0 ≤ lam i)}
  have hne : S_E.Nonempty := ⟨dualEntropyObj h α 0 0, 0, 0, fun _ _ ↦ le_rfl, rfl⟩
  obtain ⟨C, hC⟩ := ec_dualProfileObj_lowerBound hn hh hα
  have hbdd : BddBelow S_E := ⟨C, by
    rintro _ ⟨ν₀, lam, hlam, rfl⟩
    exact (hC lam hlam).trans (dualProfileObj_le_dualEntropyObj hh α ν₀ lam)⟩
  obtain ⟨y, hy_mem, hy_lt⟩ := exists_lt_of_csInf_lt hne
    (show sInf S_E < gammaE h α + ε / 2 by rw [← gammaE_def]; linarith)
  obtain ⟨ν₀, lam, hlam, rfl⟩ := hy_mem
  have hlam_lt : dualProfileObj h α lam < gammaE h α + ε / 2 :=
    (dualProfileObj_le_dualEntropyObj hh α ν₀ lam).trans_lt hy_lt
  have hup_tend : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      ecCapacity h α σ - Real.log (1 / σ) < L + ε := by
    have hlim_lam : Tendsto (fun σ : ℝ ↦ (if 0 ≤ lam ⟨0, hn0⟩ then
        Real.log (1 + dualNormConst h lam (Real.sqrt σ) /
            (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
          ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i) +
          ∑ i : Fin n, lam i * σ / Real.sqrt (2 * Real.pi) *
            (1 - Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2)))
      else
        Real.log (1 + dualNormConst h lam (Real.sqrt σ) /
            (Real.sqrt (2 * Real.pi * Real.exp 1) * σ)) +
          ∑ i : Fin n, lam i * ((1 - partialGainSum h i) * residualMean h α i) +
          (∑ i : Fin n, if 1 ≤ (i : ℕ) then
            lam i * σ / Real.sqrt (2 * Real.pi) *
              (1 - Real.exp (-(1 + Real.sqrt σ) ^ 2 / (2 * σ ^ 2))) else 0) +
          lam ⟨0, hn0⟩ * σ * (gaussianPDFReal 0 1 (1 / σ) -
            gaussianPDFReal 0 1 (Real.sqrt σ / σ)) -
          lam ⟨0, hn0⟩ * (gaussianQ (1 / σ) + gaussianQ (Real.sqrt σ / σ))) -
        Real.log (1 / σ)) (𝓝[>] 0)
        (𝓝 (-2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + dualProfileObj h α lam)) := by
      split_ifs
      · exact tendsto_duality_nonneg_sub_log h α lam
      · exact tendsto_duality_nonpos_sub_log hn0 h α lam
    have hlt_lim : -2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + dualProfileObj h α lam < L + ε := by
      dsimp only [L]; linarith
    filter_upwards [self_mem_nhdsWithin, hlim_lam (Iio_mem_nhds hlt_lim)] with σ (hσ : 0 < σ) hσ_lt
    simp only [Set.mem_preimage, Set.mem_Iio] at hσ_lt
    split_ifs at hσ_lt with h0
    · have hlam_all : ∀ i : Fin n, 0 ≤ lam i := fun i ↦ by
        rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hip
        · rwa [show i = ⟨0, hn0⟩ from Fin.ext hi0]
        · exact hlam i hip
      linarith [ecCapacity_le_duality_nonneg hh hα.isOrderedIntensity hlam_all hσ
        (Real.sqrt_pos.mpr hσ)]
    · linarith [ecCapacity_le_duality_nonpos hh hα.isOrderedIntensity (not_le.mp h0).le hlam hσ
        (Real.sqrt_pos.mpr hσ)]
  have hlo_ev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), L - ε < ecCapacity h α σ - Real.log (1 / σ) := by
    filter_upwards [self_mem_nhdsWithin,
      hlow_tend (Ioi_mem_nhds (by linarith : L - ε < L))] with σ (hσ : 0 < σ) hσ_gt
    have hcap_lb := ecCapacity_ge_lowerBound hn hh hα hσ
    linarith [Set.mem_Ioi.mp hσ_gt]
  filter_upwards [hup_tend, hlo_ev] with σ hup hlo
  dsimp only [L] at hup hlo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- High-SNR asymptotic capacity for the BC-OIC (`thm:highsnr`,
`revised_version_black.tex:1099-1103`):
`lim_{σ → 0⁺} (C_B(h, α, σ) - log(1 / σ)) = -(1 / 2) log(2 π e) + γ_B(h, α)`. -/
theorem bcCapacity_highSNR_tendsto {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsStrictOrderedIntensity α) :
    Tendsto (fun σ : ℝ ↦ bcCapacity h α σ - Real.log (1 / σ)) (𝓝[>] 0)
      (𝓝 (-2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + gammaB h α)) := by
  let L : ℝ := -2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + gammaB h α
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlow_tend : Tendsto (fun σ : ℝ ↦ 2⁻¹ * Real.log (1 + Real.exp (2 * gammaB h α) /
      (2 * Real.pi * Real.exp 1 * σ ^ 2)) - Real.log (1 / σ)) (𝓝[>] 0) (𝓝 L) := by
    have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    have hcont : ContinuousAt (fun σ : ℝ ↦ 2⁻¹ * Real.log (σ ^ 2 +
        Real.exp (2 * gammaB h α) / (2 * Real.pi * Real.exp 1))) 0 := by
      fun_prop (disch := positivity)
    have hlim : Tendsto (fun σ : ℝ ↦ 2⁻¹ * Real.log (σ ^ 2 +
        Real.exp (2 * gammaB h α) / (2 * Real.pi * Real.exp 1))) (𝓝[>] 0) (𝓝 L) := by
      have hval : 2⁻¹ * Real.log ((0 : ℝ) ^ 2 +
          Real.exp (2 * gammaB h α) / (2 * Real.pi * Real.exp 1)) = L := by
        rw [zero_pow two_ne_zero, zero_add, Real.log_div (Real.exp_pos _).ne' h2pe.ne',
          Real.log_exp]
        dsimp only [L]; ring
      simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    have hlog_inv : Real.log (1 / σ) = 2⁻¹ * Real.log (1 / σ ^ 2) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; ring
    rw [hlog_inv, ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    congr 2; field_simp [hσ2.ne', h2pe.ne']
  let S_B : Set ℝ := {dualEntropyObj h α ν₀ lam |
    (ν₀ : ℝ) (lam : Fin n → ℝ) (_ : ∀ i : Fin n, 0 ≤ lam i)}
  have hne : S_B.Nonempty := ⟨dualEntropyObj h α 0 0, 0, 0, fun _ ↦ le_rfl, rfl⟩
  have hbdd : BddBelow S_B := ⟨gammaB h α, by
    rintro _ ⟨ν₀, lam, hlam, rfl⟩
    exact (bc_dualProfileObj_lowerBound hh hα lam hlam).trans
      (dualProfileObj_le_dualEntropyObj hh α ν₀ lam)⟩
  obtain ⟨y, hy_mem, hy_lt⟩ := exists_lt_of_csInf_lt hne
    (show sInf S_B < gammaB h α + ε / 2 by rw [← gammaB_def]; linarith)
  obtain ⟨ν₀, lam, hlam, rfl⟩ := hy_mem
  have hlam_lt : dualProfileObj h α lam < gammaB h α + ε / 2 :=
    (dualProfileObj_le_dualEntropyObj hh α ν₀ lam).trans_lt hy_lt
  have hup_tend : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      bcCapacity h α σ - Real.log (1 / σ) < L + ε := by
    have hlim_lam := tendsto_duality_nonneg_sub_log h α lam
    have hlt_lim : -2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + dualProfileObj h α lam < L + ε := by
      dsimp only [L]; linarith
    filter_upwards [self_mem_nhdsWithin, hlim_lam (Iio_mem_nhds hlt_lim)] with σ (hσ : 0 < σ) hσ_lt
    have hcap_ub := bcCapacity_le_duality hh hα.isOrderedIntensity hlam hσ (Real.sqrt_pos.mpr hσ)
    linarith [Set.mem_Iio.mp hσ_lt]
  have hlo_ev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), L - ε < bcCapacity h α σ - Real.log (1 / σ) := by
    filter_upwards [self_mem_nhdsWithin,
      hlow_tend (Ioi_mem_nhds (by linarith : L - ε < L))] with σ (hσ : 0 < σ) hσ_gt
    have hcap_lb := bcCapacity_ge_lowerBound hh hα hσ
    linarith [Set.mem_Ioi.mp hσ_gt]
  filter_upwards [hup_tend, hlo_ev] with σ hup hlo
  dsimp only [L] at hup hlo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2111_11637

end
