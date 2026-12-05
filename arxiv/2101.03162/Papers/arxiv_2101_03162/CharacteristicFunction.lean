module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imène Trigui, Edouard Komi Agbogla,
   Mustapha Benjillali, Wessam Ajib, Wei-Ping Zhu, "Bit Error Rate Analysis for Reconfigurable
   Intelligent Surfaces with Phase Errors", arXiv:2101.03162 (v1),
   https://arxiv.org/abs/2101.03162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2101_03162.ElementPDF
public import Papers.arxiv_2101_03162.SystemModel
public import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Characteristic Functions of Single-Element and Combined RIS Gains

This module formalizes the exact characteristic functions (CHFs) of the single-element effective
channel gain $z_i = h_i g_i \cos(\theta_i^{\mathcal{E}})$, the combined amplitude
$\sum_{i=1}^N z_i$, and the square-root instantaneous SNR $x = \sqrt{\gamma}$ from Section 3
(Eqs. (7) and (15)) of Trigui, Agbogla, Benjillali, Ajib, and Zhu, *Bit Error Rate Analysis for
Reconfigurable Intelligent Surfaces with Phase Errors* (`arXiv:2101.03162v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2101.03162».elementGainCHF`,
  `Papers.«arxiv-2101.03162».charFun_elementGain_eq_elementGainCHF`,
  `Papers.«arxiv-2101.03162».charFun_channel_elementGain`,
  `Papers.«arxiv-2101.03162».charFun_oneBit_elementGain`,
  `Papers.«arxiv-2101.03162».charFun_oneBit_channel_elementGain`,
  `Papers.«arxiv-2101.03162».elementGainCHF_zero`,
  `Papers.«arxiv-2101.03162».norm_elementGainCHF_le`,
  `Papers.«arxiv-2101.03162».norm_elementGainCHF_le_one`,
  `Papers.«arxiv-2101.03162».im_elementGainCHF_pos`,
  `Papers.«arxiv-2101.03162».elementGainCHF_ne_zero`,
  `Papers.«arxiv-2101.03162».tendsto_elementGainCHF_nhdsGT_two` — single-element CHF (repaired
  Eq. (15)), 1-bit exponential specialization, decay and positivity properties, and $L \to 2^+$
  limit.
* `Papers.«arxiv-2101.03162».literalEq15ElementGainCHF`,
  `Papers.«arxiv-2101.03162».literalEq15ElementGainCHF_eq_star`,
  `Papers.«arxiv-2101.03162».literalEq15_ne_elementGainCHF` — erratum analysis for Eq. (15).
* `Papers.«arxiv-2101.03162».combinedAmplitude_charFun_eq_prod`,
  `Papers.«arxiv-2101.03162».sqrtSNR_charFun_eq_prod`,
  `Papers.«arxiv-2101.03162».sqrtSNR_charFun_eq_pow_elementGainCHF`,
  `Papers.«arxiv-2101.03162».sqrtSNR_charFun_oneBit_eq_pow`,
  `Papers.«arxiv-2101.03162».norm_sqrtSNR_charFun_le` — product factorization of the $\sqrt{\gamma}$
  CHF (Eq. (7)) and $O(|t|^{-1})$ decay.

## Source correspondence

Formalizes Section 3 (Eqs. (7) and (15)) of `RIS_TWCL.tex`
(`arXiv:2101.03162v1`).

## Formalization notes

* **Sign discrepancy in Eq. (15)**: `RIS_TWCL.tex` writes `(j t + 2)` and
  `(j t + 2 \sqrt{\dots})` in the denominators of $\phi_{z_i}(t)$; evaluating
  $\int_0^\infty \mathrm{e}^{-a z + \mathrm{i} t z}\,\mathrm{d}z = (a - \mathrm{i} t)^{-1}$ yields
  `2 - I * t`, whereas the printed expression equals `star (elementGainCHF L t)` and differs
  strictly for all `2 < L` and `t > 0` (`literalEq15ElementGainCHF_eq_star`,
  `literalEq15_ne_elementGainCHF`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2101_03162

/-! ### Internal helpers -/

private lemma ae_mem_Ioo_pi_div_two :
    ∀ᵐ ψ ∂volume, ψ ∈ Ι 0 (Real.pi / 2) → ψ ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [uIoc_of_le Real.pi_div_two_pos.le]
  have hdiff : (Set.Ioc (0 : ℝ) (Real.pi / 2) \ Set.Ioo (0 : ℝ) (Real.pi / 2)) ⊆ {Real.pi / 2} :=
    fun ψ hψ ↦ le_antisymm hψ.1.2 (not_lt.mp fun h ↦ hψ.2 ⟨hψ.1.1, h⟩)
  filter_upwards [compl_mem_ae_iff.mpr (measure_mono_null hdiff (measure_singleton _))]
    with ψ hψ hmem
  by_contra hnot
  exact hψ ⟨hmem, hnot⟩

private noncomputable def elemRate (L ψ : ℝ) : ℝ :=
  2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)

@[fun_prop]
private lemma measurable_elemRate (L : ℝ) : Measurable (elemRate L) := by
  unfold elemRate
  fun_prop

private lemma elemRate_cast (L ψ : ℝ) :
    (elemRate L ψ : ℂ) =
      2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) := by
  simp only [elemRate]
  push_cast
  rfl

private lemma two_le_elemRate (L ψ : ℝ) : 2 ≤ elemRate L ψ := by
  have h1 : 1 ≤ Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  dsimp only [elemRate]
  linarith

private lemma norm_sub_I_mul (a t : ℝ) :
    ‖(a - I * t : ℂ)‖ = Real.sqrt (a ^ 2 + t ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
    sub_im, mul_im, one_mul, zero_add, zero_sub]
  ring

private lemma im_inv_sub_I_mul (a t : ℝ) :
    ((a - I * t : ℂ)⁻¹).im = t / (a ^ 2 + t ^ 2) := by
  rw [Complex.inv_def, Complex.normSq_apply]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    mul_zero, sub_zero, one_mul, zero_add, sub_self, zero_sub, neg_neg, mul_neg, neg_mul]
  ring

private lemma norm_inv_sub_I_mul_le {a t : ℝ} (ha : 2 ≤ a) :
    ‖(a - I * t : ℂ)⁻¹‖ ≤ (Real.sqrt (4 + t ^ 2))⁻¹ := by
  rw [norm_inv, norm_sub_I_mul]
  refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
  nlinarith [ha]

private lemma norm_inv_sub_I_mul_le_half {a t : ℝ} (ha : 2 ≤ a) :
    ‖(a - I * t : ℂ)⁻¹‖ ≤ 1 / 2 := by
  have hsqrt4 : (Real.sqrt 4)⁻¹ = 1 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  have h1 : (Real.sqrt (4 + t ^ 2))⁻¹ ≤ (Real.sqrt 4)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg t]))
  exact (norm_inv_sub_I_mul_le ha).trans (h1.trans_eq hsqrt4)

private lemma intervalIntegrable_elemCHF (L t : ℝ) :
    IntervalIntegrable
      (fun ψ : ℝ ↦
        (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) - I * t : ℂ)⁻¹)
      volume 0 (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le]
  refine IntegrableOn.of_bound measure_Ioc_lt_top (by fun_prop : Measurable _).aestronglyMeasurable
    (1 / 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ψ _
  rw [← elemRate_cast L ψ]
  exact norm_inv_sub_I_mul_le_half (two_le_elemRate L ψ)

private lemma integrableOn_cexp_mul_Ioi {c : ℂ} (hc : c.re < 0) :
    IntegrableOn (fun z : ℝ ↦ Complex.exp (c * z)) (Set.Ioi 0) := by
  have hreal : IntegrableOn (fun z : ℝ ↦ Real.exp (c.re * z)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi hc 0
  refine hreal.mono' (by fun_prop : Measurable fun z : ℝ ↦ Complex.exp (c * z)).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

private lemma integral_Ioi_cexp_mul {c : ℂ} (hc : c.re < 0) :
    ∫ z in Set.Ioi (0 : ℝ), Complex.exp (c * z) = (-c)⁻¹ := by
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  have hlim : Tendsto (fun R : ℝ ↦ ∫ z in (0 : ℝ)..R, Complex.exp (c * z)) atTop
      (𝓝 (∫ z in Set.Ioi (0 : ℝ), Complex.exp (c * z))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_cexp_mul_Ioi hc) tendsto_id
  have hval : ∀ R : ℝ, (∫ z in (0 : ℝ)..R, Complex.exp (c * z)) =
      (Complex.exp (c * R) - 1) / c := fun R ↦ by
    rw [_root_.integral_exp_mul_complex hc0]
    simp
  have hexp0 : Tendsto (fun R : ℝ ↦ Complex.exp (c * R)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun R : ℝ ↦ ‖Complex.exp (c * R)‖) = fun R : ℝ ↦ Real.exp (c.re * R) := by
      ext R
      simp [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hnorm]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)
  have hlim2 : Tendsto (fun R : ℝ ↦ (Complex.exp (c * R) - 1) / c) atTop (𝓝 ((0 - 1) / c)) :=
    (hexp0.sub tendsto_const_nhds).div_const c
  have heq : (∫ z in Set.Ioi (0 : ℝ), Complex.exp (c * z)) = (0 - 1) / c :=
    tendsto_nhds_unique hlim (hlim2.congr fun R ↦ (hval R).symm)
  rw [heq, zero_sub, neg_div, div_eq_mul_inv, one_mul, neg_inv]

/-! ### Single-element characteristic function (Eq. (15) and Remark 1) -/

/-- Repaired exact characteristic function of a single-element RIS gain
$z_i = h_i g_i \cos(\theta_i^{\mathcal{E}})$ for $L > 2$. -/
def elementGainCHF (L t : ℝ) : ℂ :=
  (L : ℂ) / (2 - I * t) - (2 * L / Real.pi : ℂ) *
    ∫ ψ in (0 : ℝ)..(Real.pi / 2),
      (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) - I * t : ℂ)⁻¹

/-- Defining equation for `elementGainCHF`. -/
theorem elementGainCHF_def (L t : ℝ) :
    elementGainCHF L t =
      (L : ℂ) / (2 - I * t) - (2 * L / Real.pi : ℂ) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) - I * t : ℂ)⁻¹ :=
  (rfl)

/-- Conjugation symmetry `elementGainCHF L (-t) = star (elementGainCHF L t)`. -/
theorem elementGainCHF_neg (L t : ℝ) : elementGainCHF L (-t) = star (elementGainCHF L t) := by
  have hint :
      (starRingEnd ℂ) (∫ ψ in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) - I * t : ℂ)⁻¹) =
      ∫ ψ in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) -
          I * ((-t : ℝ) : ℂ))⁻¹ := by
    have hc := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (intervalIntegrable_elemCHF L t)
    change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ ψ in (0 : ℝ)..(Real.pi / 2), _) = _
    rw [← hc]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    change Complex.conjCLE _ = _
    rw [Complex.conjCLE_apply]
    simp only [map_inv₀, map_sub, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg]
    ring_nf
  have hpi_conj : (starRingEnd ℂ) (2 * L / Real.pi : ℂ) = (2 * L / Real.pi : ℂ) := by
    rw [show (2 * L / Real.pi : ℂ) = ((2 * L / Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.conj_ofReal]
  rw [elementGainCHF_def, elementGainCHF_def, Complex.star_def, map_sub, map_div₀, map_mul,
    Complex.conj_ofReal, hpi_conj, hint]
  simp only [ofReal_neg, mul_neg, sub_neg_eq_add, map_sub, map_ofNat, map_mul, conj_I,
    conj_ofReal, neg_mul]

/-- Single-element characteristic function identity: for `2 < L` and independent
`h, g ~ Weibull(2, 1)`, `θ ~ Uniform(-π/L, π/L)`, the characteristic function of
`ω ↦ h ω * g ω * Real.cos (θ ω)` equals `elementGainCHF L t`. -/
theorem charFun_elementGain_eq_elementGainCHF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h g θ : Ω → ℝ} {L : ℝ} (hL : 2 < L) (hind : ProbabilityTheory.iIndepFun ![h, g, θ] P)
    (hh : ProbabilityTheory.HasLaw h (TauCeti.Probability.weibullMeasure 2 1) P)
    (hg : ProbabilityTheory.HasLaw g (TauCeti.Probability.weibullMeasure 2 1) P)
    (hθ : ProbabilityTheory.HasLaw θ
      (TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)) P)
    (t : ℝ) :
    MeasureTheory.charFun (P.map (fun ω ↦ h ω * g ω * Real.cos (θ ω))) t =
      elementGainCHF L t := by
  have hpdf := proposition1_hasPDF_elementGain hL hind hh hg hθ
  rw [MeasureTheory.charFun_apply_real, hpdf.2,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_elementGainPDF L).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun z : ℝ ↦ (ENNReal.ofReal (elementGainPDF L z)).toReal •
      Complex.exp (t * z * I)) =
      fun z : ℝ ↦ (elementGainPDF L z : ℂ) * Complex.exp (I * t * z) := by
    ext z
    rw [ENNReal.toReal_ofReal (elementGainPDF_nonneg hL z), Complex.real_smul]
    ring_nf
  have hzero : ∀ z ∉ Set.Ioi (0 : ℝ),
      (elementGainPDF L z : ℂ) * Complex.exp (I * t * z) = 0 := fun z hz ↦ by
    rw [elementGainPDF_of_nonpos (not_lt.mp hz), ofReal_zero, zero_mul]
  rw [hcongr, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hsplit : Set.EqOn
      (fun z : ℝ ↦ (elementGainPDF L z : ℂ) * Complex.exp (I * t * z))
      (fun z : ℝ ↦ (L : ℂ) * Complex.exp ((-2 + I * t) * z) - (2 * L / Real.pi : ℂ) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((-elemRate L ψ + I * t) * z))
      (Set.Ioi 0) := by
    intro z hz
    dsimp only
    rw [elementGainPDF_of_pos hz]
    push_cast
    rw [sub_mul, mul_assoc, ← Complex.exp_add]
    have hexp1 : (-2 * (z : ℂ) + I * t * z) = (-2 + I * t) * z := by ring
    rw [hexp1]
    congr 1
    rw [mul_assoc]
    congr 1
    have hint_real : IntervalIntegrable
        (fun ψ : ℝ ↦ Real.exp (-2 * z *
          Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)))
        volume 0 (Real.pi / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le]
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        (by fun_prop : Measurable _).aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ψ _
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Ioi.mp hz]) (Real.sqrt_nonneg _)
    have hofReal : ((∫ ψ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-2 * z *
          Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)) : ℝ) : ℂ) =
        ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          (Real.exp (-2 * z *
            Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.intervalIntegral_comp_comm hint_real).symm
    rw [hofReal, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp only [elemRate]
    push_cast
    ring
  let F : ℝ → ℝ → ℂ := fun ψ z ↦ Complex.exp ((-elemRate L ψ + I * t) * z)
  have hgauss_int : IntegrableOn (fun z : ℝ ↦ Real.exp (-2 * z)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have hfin_Ioc : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (Real.pi / 2))) := ⟨by simp⟩
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc 0 (Real.pi / 2))).prod (volume.restrict (Set.Ioi 0))) := by
    refine Integrable.mono' (Integrable.comp_snd hgauss_int _)
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ F p.1 p.2).aestronglyMeasurable ?_
    have hae_snd : ∀ᵐ p : ℝ × ℝ
        ∂((volume.restrict (Set.Ioc 0 (Real.pi / 2))).prod (volume.restrict (Set.Ioi 0))),
        p.2 ∈ Set.Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae_snd] with p hp
    dsimp only [Function.uncurry, F]
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hre : ((-elemRate L p.1 + I * t) * p.2).re = -elemRate L p.1 * p.2 := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre]
    nlinarith [two_le_elemRate L p.1, Set.mem_Ioi.mp hp]
  have hF_int' : Integrable (Function.uncurry F)
      ((volume.restrict (Ι 0 (Real.pi / 2))).prod (volume.restrict (Set.Ioi 0))) := by
    rwa [uIoc_of_le Real.pi_div_two_pos.le]
  have hswap : ∫ z in Set.Ioi 0, ∫ ψ in (0 : ℝ)..(Real.pi / 2), F ψ z =
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), ∫ z in Set.Ioi 0, F ψ z :=
    (intervalIntegral_integral_swap hF_int').symm
  have hint1 : IntegrableOn (fun z : ℝ ↦ (L : ℂ) * Complex.exp ((-2 + I * t) * z))
      (Set.Ioi 0) :=
    (integrableOn_cexp_mul_Ioi (by simp : ((-2 + I * t : ℂ).re < 0))).const_mul (L : ℂ)
  have hint2 : IntegrableOn (fun z : ℝ ↦ (2 * L / Real.pi : ℂ) *
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), F ψ z) (Set.Ioi 0) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
    exact hF_int.integral_prod_right.const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_sub hint1 hint2,
    integral_const_mul, integral_const_mul, hswap]
  have h1 : ∫ z in Set.Ioi (0 : ℝ), Complex.exp ((-2 + I * t) * z) = (2 - I * t)⁻¹ := by
    rw [integral_Ioi_cexp_mul (by simp)]
    ring_nf
  have h2 : ∀ ψ : ℝ, (∫ z in Set.Ioi (0 : ℝ), F ψ z) = (elemRate L ψ - I * t : ℂ)⁻¹ := fun ψ ↦ by
    have hre : (-elemRate L ψ + I * t : ℂ).re < 0 := by
      simp only [add_re, neg_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
        sub_zero, add_zero]
      linarith [two_le_elemRate L ψ]
    rw [show (fun z ↦ F ψ z) = fun z : ℝ ↦ Complex.exp ((-elemRate L ψ + I * t) * z) from rfl,
      integral_Ioi_cexp_mul hre]
    ring_nf
  rw [h1]
  simp_rw [h2]
  rw [elementGainCHF_def, div_eq_mul_inv]
  congr 2
  refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
  rw [elemRate_cast]

/-- Channel-typeclass specialization of `charFun_elementGain_eq_elementGainCHF`. -/
theorem charFun_channel_elementGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (hL : 2 < L) (i : Fin N) (t : ℝ)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    MeasureTheory.charFun
        (P.map (fun ω ↦ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i)) t =
      elementGainCHF L t := by
  have hind := iIndepFun_h_g_theta_element (P := P) (h := h) (g := g) (θ := θ) i
  have hfun : (fun ω ↦ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i) =
      fun ω ↦ h i ω * g i ω * Real.cos (θ i ω) :=
    funext fun ω ↦ elementGain_def (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i
  rw [hfun]
  exact charFun_elementGain_eq_elementGainCHF hL hind
    (rayleighUnitMeasure_def ▸ ch.law_h i)
    (rayleighUnitMeasure_def ▸ ch.law_g i)
    (phaseErrorMeasure_def L ▸ ch.law_theta i) t

/-- Single-element characteristic function for 1-bit quantization (`L = 2`): exponential law
with rate `2` gives `2 / (2 - I * t)`. -/
theorem charFun_oneBit_elementGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h g θ : Ω → ℝ} {L : ℝ} (hL : L = 2) (hind : ProbabilityTheory.iIndepFun ![h, g, θ] P)
    (hh : ProbabilityTheory.HasLaw h (TauCeti.Probability.weibullMeasure 2 1) P)
    (hg : ProbabilityTheory.HasLaw g (TauCeti.Probability.weibullMeasure 2 1) P)
    (hθ : ProbabilityTheory.HasLaw θ
      (TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)) P)
    (t : ℝ) :
    MeasureTheory.charFun (P.map (fun ω ↦ h ω * g ω * Real.cos (θ ω))) t =
      (2 : ℂ) / (2 - I * t) := by
  rw [(remark1_oneBit_hasLaw_expMeasure hL hind hh hg hθ).map_eq,
    TauCeti.Probability.charFun_expMeasure two_pos t]
  norm_num

/-- Channel-typeclass specialization of `charFun_oneBit_elementGain`. -/
theorem charFun_oneBit_channel_elementGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {h g θ : Fin N → Ω → ℝ} (i : Fin N) (t : ℝ)
    [ch : IsRISPhaseErrorChannel P 2 h g θ] :
    MeasureTheory.charFun
        (P.map (fun ω ↦ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i)) t =
      (2 : ℂ) / (2 - I * t) := by
  rw [(remark1_oneBit_channel_hasLaw_expMeasure i).map_eq,
    TauCeti.Probability.charFun_expMeasure two_pos t]
  norm_num

private lemma isProbabilityMeasure_map_canonicalElementGain {L : ℝ} (hL : 2 < L) :
    IsProbabilityMeasure
      ((canonicalRISMeasure 1 L).map (fun ω ↦
        elementGain (fun j ↦ canonicalChannelH 1 j ω) (fun j ↦ canonicalChannelG 1 j ω)
          (fun j ↦ canonicalPhaseErr 1 j ω) 0)) := by
  have hLpos : 0 < L := by linarith
  have _hP := instIsProbabilityMeasureCanonicalRISMeasure 1 hLpos
  let _ch := isRISPhaseErrorChannel_canonical 1 hLpos
  have hpdf := proposition1_hasPDF_channel_elementGain (P := canonicalRISMeasure 1 L) hL (0 : Fin 1)
  exact ⟨by rw [Measure.map_apply_of_aemeasurable hpdf.1.aemeasurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Value of `elementGainCHF` at the origin `t = 0`. -/
theorem elementGainCHF_zero {L : ℝ} (hL : 2 < L) : elementGainCHF L 0 = 1 := by
  have hLpos : 0 < L := by linarith
  have _hP := instIsProbabilityMeasureCanonicalRISMeasure 1 hLpos
  let _ch := isRISPhaseErrorChannel_canonical 1 hLpos
  have hmap := isProbabilityMeasure_map_canonicalElementGain hL
  rw [← charFun_channel_elementGain (P := canonicalRISMeasure 1 L) hL (0 : Fin 1) 0,
    MeasureTheory.charFun_zero]
  simp

/-- Uniform $O(|t|^{-1})$ magnitude bound for `elementGainCHF`:
`‖elementGainCHF L t‖ ≤ 2 * L / √(4 + t ^ 2)`. -/
theorem norm_elementGainCHF_le {L : ℝ} (hL : 2 < L) (t : ℝ) :
    ‖elementGainCHF L t‖ ≤ 2 * L / Real.sqrt (4 + t ^ 2) := by
  have hLpos : 0 < L := by linarith
  have h1 : ‖(L : ℂ) / (2 - I * t)‖ = L / Real.sqrt (4 + t ^ 2) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hLpos.le,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, norm_sub_I_mul 2 t]
    norm_num
  have hint_norm :
      ‖∫ ψ in (0 : ℝ)..(Real.pi / 2),
          (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) - I * t : ℂ)⁻¹‖ ≤
        (Real.pi / 2) * (Real.sqrt (4 + t ^ 2))⁻¹ := by
    refine (intervalIntegral.norm_integral_le_integral_norm Real.pi_div_two_pos.le).trans ?_
    calc ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          ‖(2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) -
            I * t : ℂ)⁻¹‖
        ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (4 + t ^ 2))⁻¹ := by
          refine intervalIntegral.integral_mono_ae Real.pi_div_two_pos.le
            (intervalIntegrable_elemCHF L t).norm intervalIntegrable_const ?_
          refine Filter.Eventually.of_forall fun ψ ↦ ?_
          dsimp only
          rw [← elemRate_cast L ψ]
          exact norm_inv_sub_I_mul_le (two_le_elemRate L ψ)
      _ = (Real.pi / 2) * (Real.sqrt (4 + t ^ 2))⁻¹ := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
  have h2 : ‖(2 * L / Real.pi : ℂ) * ∫ ψ in (0 : ℝ)..(Real.pi / 2),
      (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) - I * t : ℂ)⁻¹‖ ≤
      L / Real.sqrt (4 + t ^ 2) := by
    rw [norm_mul, show (2 * L / Real.pi : ℂ) = ((2 * L / Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (2 * L / Real.pi) * ‖∫ ψ in (0 : ℝ)..(Real.pi / 2), _‖
        ≤ (2 * L / Real.pi) * ((Real.pi / 2) * (Real.sqrt (4 + t ^ 2))⁻¹) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = L / Real.sqrt (4 + t ^ 2) := by
          field_simp [Real.pi_ne_zero]
  rw [elementGainCHF_def]
  calc ‖(L : ℂ) / (2 - I * t) - _‖
      ≤ ‖(L : ℂ) / (2 - I * t)‖ + ‖(2 * L / Real.pi : ℂ) * _‖ := norm_sub_le _ _
    _ ≤ L / Real.sqrt (4 + t ^ 2) + L / Real.sqrt (4 + t ^ 2) := add_le_add h1.le h2
    _ = 2 * L / Real.sqrt (4 + t ^ 2) := by ring

/-- Unit magnitude bound `‖elementGainCHF L t‖ ≤ 1` for `2 < L`. -/
theorem norm_elementGainCHF_le_one {L : ℝ} (hL : 2 < L) (t : ℝ) :
    ‖elementGainCHF L t‖ ≤ 1 := by
  have hLpos : 0 < L := by linarith
  have _hP := instIsProbabilityMeasureCanonicalRISMeasure 1 hLpos
  let _ch := isRISPhaseErrorChannel_canonical 1 hLpos
  have hmap := isProbabilityMeasure_map_canonicalElementGain hL
  rw [← charFun_channel_elementGain (P := canonicalRISMeasure 1 L) hL (0 : Fin 1) t]
  exact MeasureTheory.norm_charFun_le_one t

/-- For `2 < L` and `t > 0`, the imaginary part of `elementGainCHF L t` is strictly positive. -/
theorem im_elementGainCHF_pos {L : ℝ} (hL : 2 < L) {t : ℝ} (ht : 0 < t) :
    0 < (elementGainCHF L t).im := by
  have hLpos : 0 < L := by linarith
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos hLpos
  have hpiL2 : Real.pi / L < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL
  have htan : 0 < Real.tan (Real.pi / L) := Real.tan_pos_of_pos_of_lt_pi_div_two hpiL hpiL2
  have him_int :
      ((2 * L / Real.pi : ℂ) * ∫ ψ in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) - I * t : ℂ)⁻¹).im =
      (2 * L / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), t / ((elemRate L ψ) ^ 2 + t ^ 2) := by
    have hconst : ((2 * L / Real.pi : ℂ) * ∫ ψ in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) - I * t : ℂ)⁻¹) =
        ((2 * L / Real.pi : ℝ) • ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) -
            I * t : ℂ)⁻¹) := by
      rw [Complex.real_smul]; push_cast; rfl
    rw [hconst, Complex.smul_im, smul_eq_mul]
    congr 1
    have hc := Complex.imCLM.intervalIntegral_comp_comm (intervalIntegrable_elemCHF L t)
    rw [Complex.imCLM_apply] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    rw [Complex.imCLM_apply, ← elemRate_cast L ψ]
    exact im_inv_sub_I_mul (elemRate L ψ) t
  have him_lead : ((L : ℂ) / (2 - I * t)).im =
      (2 * L / Real.pi) * ∫ _ in (0 : ℝ)..(Real.pi / 2), t / (4 + t ^ 2) := by
    rw [div_eq_mul_inv, show (L : ℂ) * (2 - I * t)⁻¹ = (L : ℝ) • (2 - I * t : ℂ)⁻¹ by
      rw [Complex.real_smul], Complex.smul_im, smul_eq_mul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, im_inv_sub_I_mul 2 t]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num
    field_simp [Real.pi_ne_zero]
  let a0 : ℝ := 4 * (1 + (Real.tan (Real.pi / L)) ^ 2)
  let c : ℝ := t / (4 + t ^ 2) - t / (a0 + t ^ 2)
  have hc_pos : 0 < c := by
    dsimp only [c, a0]
    rw [sub_pos]
    refine div_lt_div_of_pos_left ht (by positivity) ?_
    linarith [sq_pos_of_pos htan]
  have hint_im : IntervalIntegrable (fun ψ : ℝ ↦ t / ((elemRate L ψ) ^ 2 + t ^ 2))
      volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (by fun_prop : Measurable _).aestronglyMeasurable (t / (4 + t ^ 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ψ _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine div_le_div_of_nonneg_left ht.le (by positivity) ?_
    nlinarith [two_le_elemRate L ψ]
  have hdiff_le :
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), (t / (4 + t ^ 2) - t / ((elemRate L ψ) ^ 2 + t ^ 2)) ≥
      ∫ _ in (0 : ℝ)..(Real.pi / 2), c := by
    rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      ((intervalIntegrable_const.sub hint_im).1.mono_set Ioo_subset_Ioc_self)
      measurableSet_Ioo fun ψ hIoo ↦ ?_
    have hsin_pos : 0 < Real.sin ψ :=
      Real.sin_pos_of_pos_of_lt_pi hIoo.1 (by linarith [hIoo.2, Real.pi_pos])
    have hsin_sq : (Real.sin ψ) ^ 2 ≤ 1 := Real.sin_sq_le_one ψ
    have ha_ge : a0 ≤ (elemRate L ψ) ^ 2 := by
      have hdiv : (Real.tan (Real.pi / L)) ^ 2 ≤ (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hsin_pos)).mpr
          (mul_le_of_le_one_right (sq_nonneg _) hsin_sq)
      calc a0 = 4 * (1 + (Real.tan (Real.pi / L)) ^ 2) := rfl
        _ ≤ 4 * (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) := by linarith
        _ = (elemRate L ψ) ^ 2 := by
            dsimp only [elemRate]
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            norm_num
    have hdiv_le : t / ((elemRate L ψ) ^ 2 + t ^ 2) ≤ t / (a0 + t ^ 2) :=
      div_le_div_of_nonneg_left ht.le (by dsimp only [a0]; positivity) (by linarith)
    dsimp only [c]
    linarith
  have hpi_c : 0 < (Real.pi / 2) * c := mul_pos Real.pi_div_two_pos hc_pos
  have hsub_int : ∫ ψ in (0 : ℝ)..(Real.pi / 2),
      (t / (4 + t ^ 2) - t / ((elemRate L ψ) ^ 2 + t ^ 2)) =
      (∫ _ in (0 : ℝ)..(Real.pi / 2), t / (4 + t ^ 2)) -
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), t / ((elemRate L ψ) ^ 2 + t ^ 2) :=
    intervalIntegral.integral_sub intervalIntegrable_const hint_im
  rw [elementGainCHF_def, Complex.sub_im, him_lead, him_int, ← mul_sub, ← hsub_int]
  refine mul_pos (by positivity) ?_
  calc 0 < (Real.pi / 2) * c := hpi_c
    _ = ∫ _ in (0 : ℝ)..(Real.pi / 2), c := by simp [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ∫ ψ in (0 : ℝ)..(Real.pi / 2), (t / (4 + t ^ 2) - t / ((elemRate L ψ) ^ 2 + t ^ 2)) :=
        hdiff_le

/-- For `2 < L`, `elementGainCHF L t ≠ 0` for all `t : ℝ`. -/
theorem elementGainCHF_ne_zero {L : ℝ} (hL : 2 < L) (t : ℝ) : elementGainCHF L t ≠ 0 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · intro h0
    have him := im_elementGainCHF_pos hL (neg_pos.mpr ht)
    rw [elementGainCHF_neg, h0, star_zero, Complex.zero_im] at him
    exact him.false
  · rw [elementGainCHF_zero hL]
    exact one_ne_zero
  · intro h0
    have him := im_elementGainCHF_pos hL ht
    rw [h0, Complex.zero_im] at him
    exact him.false

/-- Right-hand limit `elementGainCHF L t → 2 / (2 - I * t)` as `L → 2+`. -/
theorem tendsto_elementGainCHF_nhdsGT_two (t : ℝ) :
    Tendsto (fun L ↦ elementGainCHF L t) (𝓝[>] 2) (𝓝 ((2 : ℂ) / (2 - I * t))) := by
  have hpi_tend : Tendsto (fun L : ℝ ↦ Real.pi / L) (𝓝[>] 2) (𝓝[<] (Real.pi / 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_const.div continuousAt_id two_ne_zero).tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with L hL
          exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL)
  have htan_tend : Tendsto (fun L : ℝ ↦ Real.tan (Real.pi / L)) (𝓝[>] 2) atTop := by
    have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
      simpa [Real.sin_pi_div_two] using
        (ContinuousAt.tendsto (x := Real.pi / 2) Real.continuous_sin.continuousAt).mono_left
          nhdsWithin_le_nhds
    have hcos_gt : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.cos ?_ ?_
      · simpa [Real.cos_pi_div_two] using
          (ContinuousAt.tendsto (x := Real.pi / 2) Real.continuous_cos.continuousAt).mono_left
            nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT
          (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 2)] with x hx
        exact Real.cos_pos_of_mem_Ioo hx
    have htan_eq : Real.tan = fun x ↦ Real.sin x * (Real.cos x)⁻¹ := by
      ext x
      rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
    rw [htan_eq]
    exact (hsin.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hcos_gt)).comp hpi_tend
  have hint_lim : Tendsto
      (fun L : ℝ ↦ ∫ ψ in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) - I * t : ℂ)⁻¹)
      (𝓝[>] 2) (𝓝 0) := by
    rw [show (0 : ℂ) = ∫ _ in (0 : ℝ)..(Real.pi / 2), (0 : ℂ) from by simp]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (1 / 2 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun L ↦
        (by fun_prop : Measurable fun ψ : ℝ ↦
          (2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) -
            I * t : ℂ)⁻¹).aestronglyMeasurable
    · refine Eventually.of_forall fun L ↦ Eventually.of_forall fun ψ _ ↦ ?_
      rw [← elemRate_cast L ψ]
      exact norm_inv_sub_I_mul_le_half (two_le_elemRate L ψ)
    · filter_upwards [ae_mem_Ioo_pi_div_two] with ψ hψ hmem
      have hsin : 0 < Real.sin ψ :=
        Real.sin_pos_of_pos_of_lt_pi (hψ hmem).1 (by linarith [(hψ hmem).2, Real.pi_pos])
      have hrate_top : Tendsto (fun L : ℝ ↦ elemRate L ψ) (𝓝[>] 2) atTop :=
        (Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop
          (((tendsto_pow_atTop two_ne_zero).comp htan_tend).atTop_div_const
            (sq_pos_of_pos hsin)))).const_mul_atTop two_pos
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun L ↦ ?_)
        (tendsto_inv_atTop_zero.comp hrate_top)
      rw [← elemRate_cast L ψ, norm_inv, norm_sub_I_mul]
      refine inv_anti₀ (by linarith [two_le_elemRate L ψ]) ?_
      exact (Real.sqrt_sq (by linarith [two_le_elemRate L ψ] : 0 ≤ elemRate L ψ)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg t)))
  have h1 : Tendsto (fun L : ℝ ↦ (L : ℂ) / (2 - I * t)) (𝓝[>] 2) (𝓝 ((2 : ℂ) / (2 - I * t))) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).div_const _)
  have h2 : Tendsto (fun L : ℝ ↦ (2 * L / Real.pi : ℂ)) (𝓝[>] 2)
      (𝓝 ((2 * (2 : ℂ) / Real.pi))) := by
    have hcont : Continuous (fun L : ℝ ↦ (2 * L / Real.pi : ℂ)) := by fun_prop
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmain := h1.sub (h2.mul hint_lim)
  simpa only [mul_zero, sub_zero, elementGainCHF_def] using hmain

/-- Literal single-element CHF formula in Eq. (15) with the `+ I * t` denominator sign error. -/
def literalEq15ElementGainCHF (L t : ℝ) : ℂ :=
  (L : ℂ) / (I * t + 2) - (2 * L / Real.pi : ℂ) *
    ∫ ψ in (0 : ℝ)..(Real.pi / 2),
      (I * t + 2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) : ℂ)⁻¹

/-- Defining equation for `literalEq15ElementGainCHF`. -/
theorem literalEq15ElementGainCHF_def (L t : ℝ) :
    literalEq15ElementGainCHF L t =
      (L : ℂ) / (I * t + 2) - (2 * L / Real.pi : ℂ) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          (I * t + 2 * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) : ℂ)⁻¹ :=
  (rfl)

/-- The literal Eq. (15) expression equals the complex conjugate of `elementGainCHF L t`. -/
theorem literalEq15ElementGainCHF_eq_star (L t : ℝ) :
    literalEq15ElementGainCHF L t = star (elementGainCHF L t) := by
  rw [← elementGainCHF_neg L t, literalEq15ElementGainCHF_def, elementGainCHF_def]
  congr 1
  · simp [sub_neg_eq_add, add_comm]
  · congr 1
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    simp [sub_neg_eq_add, add_comm]

/-- For `2 < L` and `t > 0`, literal Eq. (15) strictly differs from `elementGainCHF L t`. -/
theorem literalEq15_ne_elementGainCHF {L : ℝ} (hL : 2 < L) {t : ℝ} (ht : 0 < t) :
    literalEq15ElementGainCHF L t ≠ elementGainCHF L t := by
  rw [literalEq15ElementGainCHF_eq_star]
  intro heq
  have him := congrArg Complex.im heq
  rw [Complex.star_def, Complex.conj_im] at him
  linarith [im_elementGainCHF_pos hL ht]

/-! ### Combined amplitude and square-root SNR characteristic function (Eq. (7)) -/

/-- Product factorization of the characteristic function of `combinedAmplitude` across RIS
elements. -/
theorem combinedAmplitude_charFun_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (t : ℝ)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    MeasureTheory.charFun
        (P.map (fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω))) t =
      ∏ i : Fin N, MeasureTheory.charFun
        (P.map (fun ω ↦ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i)) t := by
  let Z : Fin N → Ω → ℝ := fun i ω ↦ h i ω * g i ω * Real.cos (θ i ω)
  have hZ_ae : ∀ i : Fin N, AEMeasurable (Z i) P := fun i ↦
    ((ch.law_h i).aemeasurable.mul (ch.law_g i).aemeasurable).mul
      (Real.continuous_cos.measurable.comp_aemeasurable (ch.law_theta i).aemeasurable)
  have hA_ae : AEMeasurable (fun ω ↦ ∑ i : Fin N, Z i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hZ_ae i
  have hsum : (fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) =
      fun ω ↦ ∑ i : Fin N, Z i ω := by
    ext ω
    simp [combinedAmplitude_def, elementGain_def, Z]
  rw [hsum, MeasureTheory.charFun_apply_real,
    MeasureTheory.integral_map hA_ae (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (t * x * I)).aestronglyMeasurable]
  have hexp_prod : (fun ω ↦ Complex.exp ((t : ℂ) * (∑ i : Fin N, Z i ω : ℝ) * I)) =
      fun ω ↦ ∏ i : Fin N, Complex.exp ((t : ℂ) * (Z i ω : ℝ) * I) := by
    ext ω
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hexp_prod, (iIndepFun_elementGain (P := P) (h := h) (g := g) (θ := θ)).integral_fun_prod_comp
    hZ_ae fun _ ↦ (by fun_prop : Continuous fun z : ℝ ↦
      Complex.exp ((t : ℂ) * z * I)).aestronglyMeasurable]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hZi : (fun ω ↦ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i) = Z i :=
    funext fun ω ↦ elementGain_def (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i
  rw [hZi, MeasureTheory.charFun_apply_real,
    MeasureTheory.integral_map (hZ_ae i) (by fun_prop : Continuous fun z : ℝ ↦
      Complex.exp (t * z * I)).aestronglyMeasurable]

/-- Product factorization of the characteristic function of `sqrtSNR` for `0 ≤ ρ` and `2 ≤ L`. -/
theorem sqrtSNR_charFun_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 2 ≤ L) {h g θ : Fin N → Ω → ℝ}
    [ch : IsRISPhaseErrorChannel P L h g θ] (t : ℝ) :
    MeasureTheory.charFun
        (P.map (fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω))) t =
      ∏ i : Fin N, MeasureTheory.charFun
        (P.map (fun ω ↦ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i))
        (Real.sqrt ρ * t) := by
  have hA_ae : AEMeasurable
      (fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) P := by
    simp_rw [combinedAmplitude_def, elementGain_def]
    refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact ((ch.law_h i).aemeasurable.mul (ch.law_g i).aemeasurable).mul
      (Real.continuous_cos.measurable.comp_aemeasurable (ch.law_theta i).aemeasurable)
  rw [Measure.map_congr (ae_sqrtSNR_eq hρ hL),
    MeasureTheory.charFun_map_mul_comp hA_ae (Real.sqrt ρ) t,
    combinedAmplitude_charFun_eq_prod]

/-- Closed-form `N`-th power expression for `sqrtSNR` characteristic function when `2 < L`. -/
theorem sqrtSNR_charFun_eq_pow_elementGainCHF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 2 < L) {h g θ : Fin N → Ω → ℝ}
    [ch : IsRISPhaseErrorChannel P L h g θ] (t : ℝ) :
    MeasureTheory.charFun
        (P.map (fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω))) t =
      (elementGainCHF L (Real.sqrt ρ * t)) ^ N := by
  rw [sqrtSNR_charFun_eq_prod hρ hL.le t]
  simp [charFun_channel_elementGain hL]

/-- Closed-form `N`-th power expression for `sqrtSNR` characteristic function under 1-bit
quantization (`L = 2`). -/
theorem sqrtSNR_charFun_oneBit_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {h g θ : Fin N → Ω → ℝ}
    [ch : IsRISPhaseErrorChannel P 2 h g θ] (t : ℝ) :
    MeasureTheory.charFun
        (P.map (fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω))) t =
      ((2 : ℂ) / (2 - I * (Real.sqrt ρ * t))) ^ N := by
  rw [sqrtSNR_charFun_eq_prod hρ le_rfl t]
  simp [charFun_oneBit_channel_elementGain, ← div_pow]

/-- Uniform $O(|t|^{-1})$ decay bound on the `sqrtSNR` characteristic function for `1 ≤ N`,
`0 ≤ ρ`, and `2 ≤ L`. -/
theorem norm_sqrtSNR_charFun_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 2 ≤ L) {h g θ : Fin N → Ω → ℝ}
    [ch : IsRISPhaseErrorChannel P L h g θ] (t : ℝ) :
    ‖MeasureTheory.charFun
        (P.map (fun ω ↦ sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω))) t‖ ≤
      2 * L / Real.sqrt (4 + ρ * t ^ 2) := by
  have hsq : (Real.sqrt ρ * t) ^ 2 = ρ * t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hρ]
  have hpow_le : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z‖ ≤ 2 * L / Real.sqrt (4 + ρ * t ^ 2) →
      ‖z ^ N‖ ≤ 2 * L / Real.sqrt (4 + ρ * t ^ 2) := fun z hz1 hz2 ↦ by
    have hNm : N = 1 + (N - 1) := by omega
    rw [norm_pow]
    calc ‖z‖ ^ N = ‖z‖ ^ (1 + (N - 1)) := by rw [← hNm]
      _ = ‖z‖ * ‖z‖ ^ (N - 1) := by rw [pow_add, pow_one]
      _ ≤ ‖z‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz1) (norm_nonneg z)
      _ = ‖z‖ := mul_one _
      _ ≤ 2 * L / Real.sqrt (4 + ρ * t ^ 2) := hz2
  rcases eq_or_lt_of_le hL with rfl | hLgt
  · rw [sqrtSNR_charFun_oneBit_eq_pow hρ t]
    have hnorm : ‖(2 : ℂ) / (2 - I * (Real.sqrt ρ * t))‖ = 2 / Real.sqrt (4 + ρ * t ^ 2) := by
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
        show (Real.sqrt ρ : ℂ) * (t : ℂ) = ((Real.sqrt ρ * t : ℝ) : ℂ) from by push_cast; rfl,
        norm_sub_I_mul 2 (Real.sqrt ρ * t)]
      norm_num [hsq]
    have h1 : ‖(2 : ℂ) / (2 - I * (Real.sqrt ρ * t))‖ ≤ 1 := by
      rw [hnorm]
      refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq zero_le_two).symm]
      exact Real.sqrt_le_sqrt (by linarith [mul_nonneg hρ (sq_nonneg t)])
    have h2 : ‖(2 : ℂ) / (2 - I * (Real.sqrt ρ * t))‖ ≤ 2 * 2 / Real.sqrt (4 + ρ * t ^ 2) := by
      rw [hnorm]
      exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    exact hpow_le _ h1 h2
  · rw [sqrtSNR_charFun_eq_pow_elementGainCHF hρ hLgt t]
    exact hpow_le _ (norm_elementGainCHF_le_one hLgt _)
      (by simpa only [hsq] using norm_elementGainCHF_le hLgt (Real.sqrt ρ * t))

end Papers.arxiv_2101_03162
