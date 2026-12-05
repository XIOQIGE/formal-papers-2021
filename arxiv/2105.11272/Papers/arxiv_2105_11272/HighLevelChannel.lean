module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingxi Yin, Bingli Jiao, Dongsheng Zheng, and Yuli Yang, "A Practical Consideration on Convex
Mutual Information", arXiv:2105.11272 (v1), https://arxiv.org/abs/2105.11272. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.InformationTheory.FisherInformation.ComplexIMMSE
public import Papers.arxiv_2105_11272.BPSKSlope

import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# High-Level Conditional QPSK Channel, Multilevel Chain Rule, and BPSK Combination

This module formalizes the high-level conditional QPSK AWGN channel `qpskHighChannel`, its LLR
ratio representation (Eq. ``), its mutual information reduction to
`bpskMutualInfo (A ^ 2 / σ ^ 2)`, the multilevel coding chain rule for the full QPSK channel
`qpskChannel` ($I(V^L, V^H; Y) = I(V^L; Y) + I(V^H; Y \mid V^L)$), the exact reduction
$\mathcal{I}^L(\gamma) + \mathcal{I}^H(\gamma) = 2\,\mathcal{I}^H(\gamma / 2)$ showing total QPSK
capacity equals twice the half-SNR BPSK mutual information, the zero right-hand SNR slope
$\lim_{\gamma \to 0^+} \mathcal{I}^L(\gamma) / \gamma = 0$ contrasting with the positive linear
slope $1 / \ln 2$ of $\mathcal{I}^H(\gamma)$, and the bridge connecting `qpskPoint` to
`InformationTheory.qpskConstellation`.

## Main declarations

- `Papers.arxiv_2105_11272.qpskHighLLR_eq_log_condPDF_div`: exact identity expressing
  `Papers.arxiv_2105_11272.qpskHighLLR` as the log ratio of the high-level conditional Gaussian
  densities.
- `Papers.arxiv_2105_11272.channelMutualInfo_qpskHighChannel_ne_top`,
  `Papers.arxiv_2105_11272.qpskHighChannel_channelMutualInfo_eq`: finiteness and exact bit-valued
  evaluation of the high-level conditional QPSK mutual information as
  `bpskMutualInfo (A ^ 2 / σ ^ 2)`.
- `Papers.arxiv_2105_11272.channelMutualInfo_qpskChannel_ne_top`,
  `Papers.arxiv_2105_11272.qpskChannel_channelMutualInfo_eq`: finiteness and multilevel coding
  chain rule $I(V^L, V^H; Y) = \mathcal{I}^L(A^2 / \sigma^2) + \mathcal{I}^H(A^2 / \sigma^2)$ for
  the full QPSK AWGN channel.
- `Papers.arxiv_2105_11272.qpskLowMutualInfo_add_bpskMutualInfo_eq`,
  `Papers.arxiv_2105_11272.qpskChannel_channelMutualInfo_eq_two_bpsk`: exact combination identity
  $\mathcal{I}^L(\gamma) + \mathcal{I}^H(\gamma) = 2\,\mathcal{I}^H(\gamma / 2)$ and reduction of
  total QPSK mutual information to two parallel half-SNR BPSK channels.
- `Papers.arxiv_2105_11272.tendsto_qpskLowMutualInfo_div_nhdsWithin_zero`: zero right-hand slope
  $\lim_{\gamma \to 0^+} \mathcal{I}^L(\gamma) / \gamma = 0$ of the low-level QPSK mutual
  information, contrasting with
  `Papers.arxiv_2105_11272.tendsto_bpskMutualInfo_div_nhdsWithin_zero`.
- `Papers.arxiv_2105_11272.qpskPoint_eq_mul_qpskConstellation`: scaling identity relating
  `Papers.arxiv_2105_11272.qpskPoint A k` to `InformationTheory.qpskConstellation k`.

## Source correspondence

Formalizes the high-level conditional channel, multilevel chain rule, half-SNR BPSK reduction, and
low-SNR slope contrast in Section I (Fig. 1a–1c), Section II-A (line 212), and Section II-B
(Eq. ``) of `arXiv:2105.11272v1` (`convex-09.tex`),
together with a canonical constellation bridge:

- High-level soft-decision LLR ratio (Section II-B, Eq. ``):
  `qpskHighLLR_eq_log_condPDF_div`.
- High-level conditional QPSK mutual information $\mathcal{I}^H(\gamma)$ (Section I, Fig. 1c &
  Section II-A): `channelMutualInfo_qpskHighChannel_ne_top`,
  `qpskHighChannel_channelMutualInfo_eq`.
- Full QPSK channel multilevel chain rule and reduction to twice the half-SNR BPSK mutual
  information (Section I, Fig. 1a–1c & Section II-A): `channelMutualInfo_qpskChannel_ne_top`,
  `qpskChannel_channelMutualInfo_eq`, `qpskLowMutualInfo_add_bpskMutualInfo_eq`,
  `qpskChannel_channelMutualInfo_eq_two_bpsk`.
- Zero right-hand slope of $\mathcal{I}^L(\gamma)$ at $\gamma = 0^+$ contrasting with the positive
  linear slope of $\mathcal{I}^H(\gamma)$ (Section I & Section II-A, line 212):
  `tendsto_qpskLowMutualInfo_div_nhdsWithin_zero`.
- Canonical QPSK constellation scaling bridge: `qpskPoint_eq_mul_qpskConstellation`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_11272

open Filter InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder ENNReal NNReal Topology

/-! ### High-Level LLR / Conditional Density Bridge -/

/-- Exact identity linking `Papers.arxiv_2105_11272.qpskHighLLR` (Eq. ``) directly to
the log ratio of `Papers.arxiv_2105_11272.complexGaussian1DPDFReal`. -/
theorem qpskHighLLR_eq_log_condPDF_div (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (y : ℂ) :
    qpskHighLLR A σ y =
      let vHat := decide (qpskLowLLR A σ y ≤ 0)
      Real.log (complexGaussian1DPDFReal (qpskMap A vHat false) σ y /
        complexGaussian1DPDFReal (qpskMap A vHat true) σ y) := by
  have hc : (1 / (Real.pi * σ ^ 2)) ≠ 0 := by have hpi := Real.pi_ne_zero; positivity
  rw [qpskHighLLR_eq_conditional]; dsimp only
  rw [complexGaussian1DPDFReal_def, complexGaussian1DPDFReal_def, mul_div_mul_left _ _ hc]

/-! ### Shared Density, Radon–Nikodym, and LLR Integrability Helpers -/

private lemma withDensity_ac_withDensity_ofReal (f : ℂ → ℝ≥0∞) {q : ℂ → ℝ}
    (hq_meas : Measurable q) (hq_pos : ∀ y : ℂ, 0 < q y) :
    volume.withDensity f ≪ volume.withDensity (fun y ↦ ENNReal.ofReal (q y)) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_; rw [withDensity_apply _ hs] at h0
  have hae := (lintegral_eq_zero_iff hq_meas.ennreal_ofReal).1 h0
  have hnull : volume.restrict s = 0 := by
    rw [← Measure.measure_univ_eq_zero]; by_contra hne
    have : NeZero (volume.restrict s) := ⟨fun h ↦ hne (by simp [h])⟩
    obtain ⟨y, hy⟩ := hae.exists; exact (ENNReal.ofReal_pos.mpr (hq_pos y)).ne' hy
  rw [withDensity_apply _ hs, hnull, lintegral_zero_measure]

private lemma rnDeriv_withDensity_ofReal {p q : ℂ → ℝ} (hp_meas : Measurable p)
    (hq_meas : Measurable q) (hq_pos : ∀ y : ℂ, 0 < q y) :
    (volume.withDensity (fun y ↦ ENNReal.ofReal (p y))).rnDeriv
        (volume.withDensity (fun y ↦ ENNReal.ofReal (q y))) =ᵐ[
          volume.withDensity (fun y ↦ ENNReal.ofReal (q y))]
      fun y ↦ ENNReal.ofReal (p y / q y) := by
  let μ := volume.withDensity (fun y ↦ ENNReal.ofReal (p y))
  have : SigmaFinite μ :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hrn1 := Measure.rnDeriv_withDensity_right μ volume hq_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.mpr (hq_pos y)).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  refine withDensity_absolutelyContinuous volume (fun y ↦ ENNReal.ofReal (q y)) ?_
  filter_upwards [hrn1, Measure.rnDeriv_withDensity volume hp_meas.ennreal_ofReal] with y hy1 hy2
  rw [hy1, hy2, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (hq_pos y).le),
    ENNReal.ofReal_inv_of_pos (hq_pos y)]

private lemma klDiv_withDensity_of_le {p q : ℂ → ℝ} (hp_meas : Measurable p)
    (hp_nonneg : ∀ y : ℂ, 0 ≤ p y) (hq_meas : Measurable q) (hq_pos : ∀ y : ℂ, 0 < q y)
    (hp1 : (volume.withDensity (fun y ↦ ENNReal.ofReal (p y))) Set.univ = 1)
    (hq1 : (volume.withDensity (fun y ↦ ENNReal.ofReal (q y))) Set.univ = 1)
    {C : ℝ} (hC : 1 ≤ C) (hle : ∀ y : ℂ, p y ≤ C * q y) :
    let μ := volume.withDensity (fun y ↦ ENNReal.ofReal (p y))
    let ν := volume.withDensity (fun y ↦ ENNReal.ofReal (q y))
    klDiv μ ν ≠ ⊤ ∧ (klDiv μ ν).toReal = ∫ y : ℂ, p y * Real.log (p y / q y) := by
  dsimp only
  let μ := volume.withDensity (fun y ↦ ENNReal.ofReal (p y))
  let ν := volume.withDensity (fun y ↦ ENNReal.ofReal (q y))
  have hac : μ ≪ ν := withDensity_ac_withDensity_ofReal _ hq_meas hq_pos
  have : IsFiniteMeasure μ := ⟨by rw [show μ Set.univ = 1 from hp1]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure ν := ⟨by rw [show ν Set.univ = 1 from hq1]; exact ENNReal.one_lt_top⟩
  refine ⟨klDiv_ne_top hac ?_, ?_⟩
  · rw [← integrable_klFun_rnDeriv_iff hac]
    have hF : Measurable (fun y ↦ klFun (p y / q y)) := (show Measurable klFun by
      rw [show klFun = fun x ↦ x * Real.log x + 1 - x from funext klFun_apply]; fun_prop).comp
      (hp_meas.div hq_meas)
    refine (Integrable.of_bound hF.aestronglyMeasurable (C * Real.log C + 1)
      (ae_of_all _ fun y ↦ ?_)).congr ?_
    · have hx0 : 0 ≤ p y / q y := div_nonneg (hp_nonneg y) (hq_pos y).le
      have hxC : p y / q y ≤ C := (div_le_iff₀ (hq_pos y)).mpr (hle y)
      rw [Real.norm_of_nonneg (klFun_nonneg hx0), klFun_apply]
      have hlogC : 0 ≤ C * Real.log C := mul_nonneg (by linarith) (Real.log_nonneg hC)
      rcases le_total (p y / q y) 1 with hx1 | hx1
      · linarith [mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)]
      · linarith [mul_le_mul hxC (Real.log_le_log (by linarith) hxC)
          (Real.log_nonneg hx1) (by linarith)]
    · filter_upwards [rnDeriv_withDensity_ofReal hp_meas hq_meas hq_pos] with y hy
      rw [hy, ENNReal.toReal_ofReal (div_nonneg (hp_nonneg y) (hq_pos y).le)]
  · have hllr : llr μ ν =ᵐ[μ] fun y ↦ Real.log (p y / q y) := by
      filter_upwards [hac.ae_le (rnDeriv_withDensity_ofReal hp_meas hq_meas hq_pos)] with y hy
      rw [llr_def]; dsimp only; rw [hy,
        ENNReal.toReal_ofReal (div_nonneg (hp_nonneg y) (hq_pos y).le)]
    rw [toReal_klDiv_of_measure_eq hac (by rw [show μ Set.univ = 1 from hp1, hq1]),
      integral_congr_ae hllr, integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hp_nonneg y), smul_eq_mul]

private lemma uniform_bool_singleton (b : Bool) :
    (PMF.uniformFintype Bool).toMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]

private lemma uniform_bool_prod_singleton (v : Bool × Bool) :
    (PMF.uniformFintype (Bool × Bool)).toMeasure {v} = (4 : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
    PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool]; norm_num

private lemma toReal_channelMutualInfo_bool {κ : Kernel Bool ℂ} [IsMarkovKernel κ]
    (h0 : klDiv (κ false) (κ ∘ₘ (PMF.uniformFintype Bool).toMeasure) ≠ ⊤)
    (h1 : klDiv (κ true) (κ ∘ₘ (PMF.uniformFintype Bool).toMeasure) ≠ ⊤) :
    (InformationTheory.channelMutualInfo (PMF.uniformFintype Bool).toMeasure κ).toReal =
      (1 / 2 : ℝ) * ((klDiv (κ false) (κ ∘ₘ (PMF.uniformFintype Bool).toMeasure)).toReal +
        (klDiv (κ true) (κ ∘ₘ (PMF.uniformFintype Bool).toMeasure)).toReal) := by
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_fintype, Fintype.sum_bool]
  simp_rw [uniform_bool_singleton]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top h1 (by simp)) (ENNReal.mul_ne_top h0 (by simp)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring

private lemma integrable_density_mul_log_ratio {f g h : ℂ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hf_nonneg : ∀ y, 0 ≤ f y) (hfg : ∀ y, f y ≤ 2 * g y) (hg_pos : ∀ y, 0 < g y)
    (hh_pos : ∀ y, 0 < h y) (hgh : ∀ y, g y ≤ 2 * h y) (hh_int : Integrable h) :
    Integrable (fun y : ℂ ↦ f y * Real.log (g y / h y)) := by
  refine (hh_int.const_mul 4).mono'
    (hf_meas.mul (Measurable.log (hg_meas.div hh_meas))).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  have hu0 : 0 < g y / h y := div_pos (hg_pos y) (hh_pos y)
  have hu2 : g y / h y ≤ 2 := (div_le_iff₀ (hh_pos y)).mpr (hgh y)
  have habs : |(g y / h y) * Real.log (g y / h y)| ≤ 2 := by
    rcases le_total (g y / h y) 1 with hu1 | hu1
    · have hle : Real.log (g y / h y)⁻¹ ≤ (g y / h y)⁻¹ :=
        (Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)).trans (by linarith)
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu0.le (Real.log_nonpos hu0.le hu1)),
        ← mul_neg, ← Real.log_inv]
      exact (mul_le_mul_of_nonneg_left hle hu0.le).trans (by rw [mul_inv_cancel₀ hu0.ne']; norm_num)
    · rw [abs_of_nonneg (mul_nonneg hu0.le (Real.log_nonneg hu1))]
      nlinarith [Real.log_le_sub_one_of_pos hu0, Real.log_nonneg hu1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg y)]
  calc f y * |Real.log (g y / h y)| ≤ (2 * g y) * |Real.log (g y / h y)| :=
        mul_le_mul_of_nonneg_right (hfg y) (abs_nonneg _)
    _ = 2 * h y * |(g y / h y) * Real.log (g y / h y)| := by
        rw [abs_mul, abs_of_pos hu0]; field_simp [(hh_pos y).ne']
    _ ≤ 4 * h y := by nlinarith [hh_pos y]

/-! ### High-Level Conditional QPSK Mutual Information -/

private lemma complexGaussian1D_sq_eq_withDensity_ofReal (m : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    complexGaussian1D m (σ ^ 2) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (complexGaussian1DPDFReal m σ y)) := by
  rw [complexGaussian1D_sq_eq_withDensity m hσ]; congr 1
  exact funext (complexGaussian1DPDF_def m σ)

private lemma qpskHighChannel_comp_uniform (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (vL : Bool) :
    (qpskHighChannel A σ hσ vL) ∘ₘ (PMF.uniformFintype Bool).toMeasure =
      volume.withDensity (fun y ↦ ENNReal.ofReal (qpskLowCondPDFReal A σ vL y)) := by
  rw [← qpskLowChannel_apply_eq_lintegral_qpskChannel A hσ vL, qpskLowChannel_apply]; rfl

private lemma klDiv_qpskHighChannel_spec (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (vL vH : Bool) :
    klDiv (qpskHighChannel A σ hσ vL vH)
        ((qpskHighChannel A σ hσ vL) ∘ₘ (PMF.uniformFintype Bool).toMeasure) ≠ ⊤ ∧
      (klDiv (qpskHighChannel A σ hσ vL vH)
        ((qpskHighChannel A σ hσ vL) ∘ₘ (PMF.uniformFintype Bool).toMeasure)).toReal =
        ∫ y : ℂ, complexGaussian1DPDFReal (qpskMap A vL vH) σ y *
          Real.log (complexGaussian1DPDFReal (qpskMap A vL vH) σ y /
            qpskLowCondPDFReal A σ vL y) := by
  rw [qpskHighChannel_apply, complexGaussian1D_sq_eq_withDensity_ofReal _ hσ,
    qpskHighChannel_comp_uniform A hσ vL]
  refine klDiv_withDensity_of_le (measurable_complexGaussian1DPDFReal _ σ)
    (complexGaussian1DPDFReal_nonneg _ σ) (measurable_qpskLowCondPDFReal A σ vL)
    (qpskLowCondPDFReal_pos A hσ.ne' vL)
    (by rw [← complexGaussian1D_sq_eq_withDensity_ofReal _ hσ, measure_univ])
    (by change qpskLowCondMeasure A σ vL Set.univ = 1
        rw [← qpskLowChannel_apply A σ hσ vL, measure_univ])
    (by norm_num : (1 : ℝ) ≤ 2) (fun y ↦ ?_)
  rw [qpskLowCondPDFReal_def]; cases vH <;>
    linarith [complexGaussian1DPDFReal_nonneg (qpskMap A vL false) σ y,
      complexGaussian1DPDFReal_nonneg (qpskMap A vL true) σ y]

/-- Finiteness of `InformationTheory.channelMutualInfo` for
`Papers.arxiv_2105_11272.qpskHighChannel` under uniform binary input when $\sigma > 0$. -/
theorem channelMutualInfo_qpskHighChannel_ne_top (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (vL : Bool) :
    InformationTheory.channelMutualInfo (PMF.uniformFintype Bool).toMeasure
        (qpskHighChannel A σ hσ vL) ≠ ⊤ := by
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_fintype, Fintype.sum_bool]
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (klDiv_qpskHighChannel_spec A hσ vL true).1 (measure_ne_top _ _),
     ENNReal.mul_ne_top (klDiv_qpskHighChannel_spec A hσ vL false).1 (measure_ne_top _ _)⟩

private def qpskHighCoord (vL vH : Bool) (W : ℂ) : ℝ :=
  match vL, vH with
  | false, false => W.re | false, true => -W.re | true, false => W.im | true, true => -W.im

@[fun_prop]
private lemma measurable_qpskHighCoord (vL vH : Bool) : Measurable (qpskHighCoord vL vH) := by
  cases vL <;> cases vH <;> unfold qpskHighCoord <;> fun_prop

private lemma map_qpskHighCoord_complexGaussian1D (vL vH : Bool) :
    (complexGaussian1D 0 1).map (qpskHighCoord vL vH) = gaussianReal 0 (1 / 2 : ℝ≥0) := by
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  have hreim : (complexGaussian1D 0 1).map (fun W : ℂ ↦ (W.re, W.im)) = μ₀.prod μ₀ := by
    have hv : (2⁻¹ : ℝ).toNNReal = (1 / 2 : ℝ≥0) := by ext; norm_num
    have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
    simpa [μ₀, hv, h1] using map_re_im_complexGaussian1D_sq 0 zero_le_one
  have hre : (complexGaussian1D 0 1).map (fun W : ℂ ↦ W.re) = μ₀ := by
    rw [show (fun W : ℂ ↦ W.re) = Prod.fst ∘ (fun W : ℂ ↦ (W.re, W.im)) from rfl,
      ← Measure.map_map measurable_fst (by fun_prop), hreim, Measure.map_fst_prod,
      (measure_univ : μ₀ Set.univ = 1), one_smul]
  have him : (complexGaussian1D 0 1).map (fun W : ℂ ↦ W.im) = μ₀ := by
    rw [show (fun W : ℂ ↦ W.im) = Prod.snd ∘ (fun W : ℂ ↦ (W.re, W.im)) from rfl,
      ← Measure.map_map measurable_snd (by fun_prop), hreim, Measure.map_snd_prod,
      (measure_univ : μ₀ Set.univ = 1), one_smul]
  have hneg : μ₀.map Neg.neg = μ₀ := by
    simpa [μ₀] using gaussianReal_map_neg (μ := 0) (v := (1 / 2 : ℝ≥0))
  cases vL <;> cases vH
  · exact hre
  · rw [show qpskHighCoord false true = Neg.neg ∘ _ from rfl,
      ← Measure.map_map measurable_neg (by fun_prop), hre, hneg]
  · exact him
  · rw [show qpskHighCoord true true = Neg.neg ∘ _ from rfl,
      ← Measure.map_map measurable_neg (by fun_prop), him, hneg]

private lemma qpskHigh_exponent_eq {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (vL vH : Bool) (W : ℂ) :
    -(‖(σ : ℂ) * W + qpskMap A vL vH - qpskMap A vL (!vH)‖ ^ 2 - ‖(σ : ℂ) * W‖ ^ 2) / σ ^ 2 =
      -(4 * Real.sqrt (A ^ 2 / σ ^ 2) * qpskHighCoord vL vH W + 4 * (A ^ 2 / σ ^ 2)) := by
  rw [Real.sqrt_div (sq_nonneg A), Real.sqrt_sq hA.le, Real.sqrt_sq hσ.le]
  cases vL <;> cases vH <;> simp only [Bool.not_false, Bool.not_true, qpskHighCoord,
    qpskMap_false_false, qpskMap_false_true, qpskMap_true_false, qpskMap_true_true,
    Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] <;> field_simp [hσ.ne'] <;> ring

private lemma integrable_point_mul_log_pointLow (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (vL vH : Bool) :
    Integrable (fun y : ℂ ↦ complexGaussian1DPDFReal (qpskMap A vL vH) σ y *
      Real.log (complexGaussian1DPDFReal (qpskMap A vL vH) σ y / qpskLowCondPDFReal A σ vL y)) :=
  integrable_density_mul_log_ratio (measurable_complexGaussian1DPDFReal _ σ)
    (measurable_complexGaussian1DPDFReal _ σ) (measurable_qpskLowCondPDFReal A σ vL)
    (complexGaussian1DPDFReal_nonneg _ σ)
    (fun y ↦ by linarith [complexGaussian1DPDFReal_nonneg (qpskMap A vL vH) σ y])
    (complexGaussian1DPDFReal_pos _ hσ.ne') (qpskLowCondPDFReal_pos A hσ.ne' vL)
    (fun y ↦ by rw [qpskLowCondPDFReal_def]; cases vH <;>
      linarith [complexGaussian1DPDFReal_nonneg (qpskMap A vL false) σ y,
        complexGaussian1DPDFReal_nonneg (qpskMap A vL true) σ y])
    (integrable_qpskLowCondPDFReal A hσ vL)

private lemma klDiv_qpskHighChannel_eq {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (vL vH : Bool) :
    (klDiv (qpskHighChannel A σ hσ vL vH)
        ((qpskHighChannel A σ hσ vL) ∘ₘ (PMF.uniformFintype Bool).toMeasure)).toReal =
      Real.log 2 * bpskMutualInfo (A ^ 2 / σ ^ 2) := by
  let q := qpskMap A vL vH; let q' := qpskMap A vL (!vH)
  let H : ℂ → ℝ := fun y ↦ Real.log (1 + Real.exp (-(‖y - q'‖ ^ 2 - ‖y - q‖ ^ 2) / σ ^ 2))
  have hpt : (fun y : ℂ ↦ complexGaussian1DPDFReal q σ y *
        Real.log (complexGaussian1DPDFReal q σ y / qpskLowCondPDFReal A σ vL y)) =
      fun y : ℂ ↦ complexGaussian1DPDFReal q σ y * Real.log 2 -
        complexGaussian1DPDFReal q σ y * H y := by
    ext y; have hc : 1 / (Real.pi * σ ^ 2) ≠ 0 := by have hpi := Real.pi_ne_zero; positivity
    have hsum : complexGaussian1DPDFReal (qpskMap A vL false) σ y +
        complexGaussian1DPDFReal (qpskMap A vL true) σ y =
          complexGaussian1DPDFReal q σ y + complexGaussian1DPDFReal q' σ y := by
      cases vH <;> simp only [q, q', Bool.not_false, Bool.not_true]; rw [add_comm]
    have hdiv : complexGaussian1DPDFReal q' σ y / complexGaussian1DPDFReal q σ y =
        Real.exp (-(‖y - q'‖ ^ 2 - ‖y - q‖ ^ 2) / σ ^ 2) := by
      rw [complexGaussian1DPDFReal_def, complexGaussian1DPDFReal_def, mul_div_mul_left _ _ hc,
        ← Real.exp_sub]; congr 1; ring
    have hd : 0 < 1 + Real.exp (-(‖y - q'‖ ^ 2 - ‖y - q‖ ^ 2) / σ ^ 2) := by positivity
    rw [show complexGaussian1DPDFReal q σ y / qpskLowCondPDFReal A σ vL y =
        2 / (1 + Real.exp (-(‖y - q'‖ ^ 2 - ‖y - q‖ ^ 2) / σ ^ 2)) by
      rw [← hdiv, qpskLowCondPDFReal_def, hsum]
      field_simp [(complexGaussian1DPDFReal_pos q hσ.ne' y).ne',
        (qpskLowCondPDFReal_pos A hσ.ne' vL y).ne', hd.ne'],
      Real.log_div two_ne_zero hd.ne']; dsimp only [H]; ring
  have hint_H : Integrable (fun y : ℂ ↦ complexGaussian1DPDFReal q σ y * H y) := by
    rw [show (fun y : ℂ ↦ complexGaussian1DPDFReal q σ y * H y) = fun y : ℂ ↦
        complexGaussian1DPDFReal q σ y * Real.log 2 - complexGaussian1DPDFReal q σ y *
          Real.log (complexGaussian1DPDFReal q σ y / qpskLowCondPDFReal A σ vL y) from
      funext fun y ↦ by rw [congrFun hpt y]; ring]
    exact ((integrable_complexGaussian1DPDFReal q hσ).mul_const (Real.log 2)).sub
      (integrable_point_mul_log_pointLow A hσ vL vH)
  have hm1 : Measurable H :=
    Measurable.log (measurable_const.add (Real.continuous_exp.measurable.comp (by fun_prop)))
  have hm2 : Measurable (fun z : ℝ ↦ Real.log (1 + Real.exp
      (-(4 * Real.sqrt (A ^ 2 / σ ^ 2) * z + 4 * (A ^ 2 / σ ^ 2))))) :=
    Measurable.log (measurable_const.add (Real.continuous_exp.measurable.comp (by fun_prop)))
  have hshift : ∫ y : ℂ, complexGaussian1DPDFReal q σ y * H y =
      ∫ z : ℝ, Real.log (1 + Real.exp (-(4 * Real.sqrt (A ^ 2 / σ ^ 2) * z + 4 * (A ^ 2 / σ ^ 2))))
        ∂gaussianReal 0 (1 / 2 : ℝ≥0) := by
    rw [integral_complexGaussian1DPDFReal_mul_shift q hσ hm1,
      show (fun W : ℂ ↦ H ((σ : ℂ) * W + q)) = fun W : ℂ ↦ Real.log (1 + Real.exp
        (-(4 * Real.sqrt (A ^ 2 / σ ^ 2) * qpskHighCoord vL vH W + 4 * (A ^ 2 / σ ^ 2)))) from
        funext fun W ↦ by dsimp [H, q, q']; rw [add_sub_cancel_right, qpskHigh_exponent_eq hA hσ],
      ← map_qpskHighCoord_complexGaussian1D vL vH,
      integral_map (measurable_qpskHighCoord vL vH).aemeasurable hm2.aestronglyMeasurable]
  rw [(klDiv_qpskHighChannel_spec A hσ vL vH).2, hpt,
    integral_sub ((integrable_complexGaussian1DPDFReal q hσ).mul_const (Real.log 2)) hint_H,
    integral_mul_const, integral_complexGaussian1DPDFReal_eq_one q hσ, one_mul, hshift,
    bpskMutualInfo_def]
  simp_rw [Real.logb, integral_div]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp [hlog2]

/-- Exact evaluation of the high-level conditional QPSK mutual information (in bits) as
`Papers.arxiv_2105_11272.bpskMutualInfo (A ^ 2 / σ ^ 2)` for $A, \sigma > 0$. -/
theorem qpskHighChannel_channelMutualInfo_eq {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ)
    (vL : Bool) :
    (InformationTheory.channelMutualInfo (PMF.uniformFintype Bool).toMeasure
        (qpskHighChannel A σ hσ vL)).toReal / Real.log 2 =
      bpskMutualInfo (A ^ 2 / σ ^ 2) := by
  rw [toReal_channelMutualInfo_bool (klDiv_qpskHighChannel_spec A hσ vL false).1
      (klDiv_qpskHighChannel_spec A hσ vL true).1,
    klDiv_qpskHighChannel_eq hA hσ vL false, klDiv_qpskHighChannel_eq hA hσ vL true]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp [hlog2]; ring

/-! ### Full QPSK Channel Mutual Information and Multilevel Chain Rule -/

private lemma qpskChannel_comp_uniform (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (qpskChannel A σ hσ) ∘ₘ (PMF.uniformFintype (Bool × Bool)).toMeasure =
      volume.withDensity (fun y ↦ ENNReal.ofReal (qpskLowMixPDFReal A σ y)) := by
  rw [← qpskLowChannel_comp_uniform A hσ]
  have h4 : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inl (by norm_num))]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_fintype, lintegral_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun vL _ ↦ ?_
  simp_rw [uniform_bool_prod_singleton, uniform_bool_singleton, h4, ← mul_assoc]
  rw [← Finset.sum_mul]; congr 1
  rw [qpskLowChannel_apply_eq_lintegral_qpskChannel A hσ vL,
    Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_fintype]
  refine Finset.sum_congr rfl fun vH _ ↦ ?_
  rw [uniform_bool_singleton, qpskChannel_apply, qpskHighChannel_apply]

private lemma klDiv_qpskChannel_spec (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (v : Bool × Bool) :
    klDiv (qpskChannel A σ hσ v)
        ((qpskChannel A σ hσ) ∘ₘ (PMF.uniformFintype (Bool × Bool)).toMeasure) ≠ ⊤ ∧
      (klDiv (qpskChannel A σ hσ v)
        ((qpskChannel A σ hσ) ∘ₘ (PMF.uniformFintype (Bool × Bool)).toMeasure)).toReal =
        ∫ y : ℂ, complexGaussian1DPDFReal (qpskMap A v.1 v.2) σ y *
          Real.log (complexGaussian1DPDFReal (qpskMap A v.1 v.2) σ y /
            qpskLowMixPDFReal A σ y) := by
  rw [qpskChannel_apply, complexGaussian1D_sq_eq_withDensity_ofReal _ hσ,
    qpskChannel_comp_uniform A hσ]
  refine klDiv_withDensity_of_le (measurable_complexGaussian1DPDFReal _ σ)
    (complexGaussian1DPDFReal_nonneg _ σ) (measurable_qpskLowMixPDFReal A σ)
    (qpskLowMixPDFReal_pos A hσ.ne')
    (by rw [← complexGaussian1D_sq_eq_withDensity_ofReal _ hσ, measure_univ])
    (by rw [← qpskChannel_comp_uniform A hσ, measure_univ]) (by norm_num : (1 : ℝ) ≤ 4)
    (fun y ↦ ?_)
  rw [qpskLowMixPDFReal_def, qpskLowCondPDFReal_def, qpskLowCondPDFReal_def]
  rcases v with ⟨vL, vH⟩; cases vL <;> cases vH <;>
    linarith [complexGaussian1DPDFReal_nonneg (qpskMap A false false) σ y,
      complexGaussian1DPDFReal_nonneg (qpskMap A false true) σ y,
      complexGaussian1DPDFReal_nonneg (qpskMap A true false) σ y,
      complexGaussian1DPDFReal_nonneg (qpskMap A true true) σ y]

/-- Finiteness of `InformationTheory.channelMutualInfo` for `Papers.arxiv_2105_11272.qpskChannel`
under uniform `(Bool × Bool)` input when $\sigma > 0$. -/
theorem channelMutualInfo_qpskChannel_ne_top (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    InformationTheory.channelMutualInfo (PMF.uniformFintype (Bool × Bool)).toMeasure
        (qpskChannel A σ hσ) ≠ ⊤ := by
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_fintype]
  exact ne_of_lt (ENNReal.sum_lt_top.mpr fun v _ ↦
    ENNReal.mul_lt_top (klDiv_qpskChannel_spec A hσ v).1.lt_top (measure_ne_top _ _).lt_top)

private lemma integrable_point_mul_log_lowMix (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (vL vH : Bool) :
    Integrable (fun y : ℂ ↦ complexGaussian1DPDFReal (qpskMap A vL vH) σ y *
      Real.log (qpskLowCondPDFReal A σ vL y / qpskLowMixPDFReal A σ y)) :=
  integrable_density_mul_log_ratio (measurable_complexGaussian1DPDFReal _ σ)
    (measurable_qpskLowCondPDFReal A σ vL) (measurable_qpskLowMixPDFReal A σ)
    (complexGaussian1DPDFReal_nonneg _ σ)
    (fun y ↦ by rw [qpskLowCondPDFReal_def]; cases vH <;>
      linarith [complexGaussian1DPDFReal_nonneg (qpskMap A vL false) σ y,
        complexGaussian1DPDFReal_nonneg (qpskMap A vL true) σ y])
    (qpskLowCondPDFReal_pos A hσ.ne' vL) (qpskLowMixPDFReal_pos A hσ.ne')
    (fun y ↦ by rw [qpskLowMixPDFReal_def]; cases vL <;>
      linarith [qpskLowCondPDFReal_nonneg A σ false y, qpskLowCondPDFReal_nonneg A σ true y])
    (integrable_qpskLowMixPDFReal A hσ)

private lemma klDiv_qpskChannel_eq_add {A σ : ℝ} (hσ : 0 < σ) (vL vH : Bool) :
    (klDiv (qpskChannel A σ hσ (vL, vH))
        ((qpskChannel A σ hσ) ∘ₘ (PMF.uniformFintype (Bool × Bool)).toMeasure)).toReal =
      (klDiv (qpskHighChannel A σ hσ vL vH)
        ((qpskHighChannel A σ hσ vL) ∘ₘ (PMF.uniformFintype Bool).toMeasure)).toReal +
        ∫ y : ℂ, complexGaussian1DPDFReal (qpskMap A vL vH) σ y *
          Real.log (qpskLowCondPDFReal A σ vL y / qpskLowMixPDFReal A σ y) := by
  let q := qpskMap A vL vH
  rw [(klDiv_qpskChannel_spec A hσ (vL, vH)).2, (klDiv_qpskHighChannel_spec A hσ vL vH).2]
  have hpt : (fun y : ℂ ↦ complexGaussian1DPDFReal q σ y *
        Real.log (complexGaussian1DPDFReal q σ y / qpskLowMixPDFReal A σ y)) =
      fun y : ℂ ↦ complexGaussian1DPDFReal q σ y *
          Real.log (complexGaussian1DPDFReal q σ y / qpskLowCondPDFReal A σ vL y) +
        complexGaussian1DPDFReal q σ y *
          Real.log (qpskLowCondPDFReal A σ vL y / qpskLowMixPDFReal A σ y) := funext fun y ↦ by
    have hp := complexGaussian1DPDFReal_pos q hσ.ne' y
    have hpL := qpskLowCondPDFReal_pos A hσ.ne' vL y; have hpM := qpskLowMixPDFReal_pos A hσ.ne' y
    rw [show complexGaussian1DPDFReal q σ y / qpskLowMixPDFReal A σ y =
        (complexGaussian1DPDFReal q σ y / qpskLowCondPDFReal A σ vL y) *
          (qpskLowCondPDFReal A σ vL y / qpskLowMixPDFReal A σ y) by field_simp [hpL.ne', hpM.ne'],
      Real.log_mul (div_pos hp hpL).ne' (div_pos hpL hpM).ne']; ring
  rw [hpt, integral_add (integrable_point_mul_log_pointLow A hσ vL vH)
    (integrable_point_mul_log_lowMix A hσ vL vH)]

private lemma klDiv_qpskLowChannel_spec (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (d : Bool) :
    klDiv (qpskLowChannel A σ hσ d)
        ((qpskLowChannel A σ hσ) ∘ₘ (PMF.uniformFintype Bool).toMeasure) ≠ ⊤ ∧
      (klDiv (qpskLowChannel A σ hσ d)
        ((qpskLowChannel A σ hσ) ∘ₘ (PMF.uniformFintype Bool).toMeasure)).toReal =
        ∫ y : ℂ, qpskLowCondPDFReal A σ d y *
          Real.log (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y) := by
  rw [qpskLowChannel_apply, show qpskLowCondMeasure A σ d =
      volume.withDensity (fun y ↦ ENNReal.ofReal (qpskLowCondPDFReal A σ d y)) from rfl,
    qpskLowChannel_comp_uniform A hσ]
  refine klDiv_withDensity_of_le (measurable_qpskLowCondPDFReal A σ d)
    (qpskLowCondPDFReal_nonneg A σ d) (measurable_qpskLowMixPDFReal A σ)
    (qpskLowMixPDFReal_pos A hσ.ne')
    (by change qpskLowCondMeasure A σ d Set.univ = 1
        rw [← qpskLowChannel_apply A σ hσ d, measure_univ])
    (by rw [← qpskChannel_comp_uniform A hσ, measure_univ]) (by norm_num : (1 : ℝ) ≤ 2)
    (fun y ↦ ?_)
  rw [qpskLowMixPDFReal_def]; cases d <;>
    linarith [qpskLowCondPDFReal_nonneg A σ false y, qpskLowCondPDFReal_nonneg A σ true y]

private lemma sum_high_klDiv_qpskChannel {A σ : ℝ} (hσ : 0 < σ) (vL : Bool) :
    (1 / 2 : ℝ) * ((∫ y : ℂ, complexGaussian1DPDFReal (qpskMap A vL false) σ y *
          Real.log (qpskLowCondPDFReal A σ vL y / qpskLowMixPDFReal A σ y)) +
        ∫ y : ℂ, complexGaussian1DPDFReal (qpskMap A vL true) σ y *
          Real.log (qpskLowCondPDFReal A σ vL y / qpskLowMixPDFReal A σ y)) =
      (klDiv (qpskLowChannel A σ hσ vL)
        ((qpskLowChannel A σ hσ) ∘ₘ (PMF.uniformFintype Bool).toMeasure)).toReal := by
  rw [← integral_add (integrable_point_mul_log_lowMix A hσ vL false)
      (integrable_point_mul_log_lowMix A hσ vL true), ← integral_const_mul,
    (klDiv_qpskLowChannel_spec A hσ vL).2]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only; rw [qpskLowCondPDFReal_def]; ring

private lemma toReal_channelMutualInfo_qpskChannel_eq_add {A σ : ℝ} (hσ : 0 < σ) :
    (InformationTheory.channelMutualInfo (PMF.uniformFintype (Bool × Bool)).toMeasure
        (qpskChannel A σ hσ)).toReal =
      (InformationTheory.channelMutualInfo (PMF.uniformFintype Bool).toMeasure
        (qpskLowChannel A σ hσ)).toReal + (1 / 2 : ℝ) *
        ((InformationTheory.channelMutualInfo (PMF.uniformFintype Bool).toMeasure
            (qpskHighChannel A σ hσ false)).toReal +
          (InformationTheory.channelMutualInfo (PMF.uniformFintype Bool).toMeasure
            (qpskHighChannel A σ hσ true)).toReal) := by
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_fintype, ENNReal.toReal_sum (fun v _ ↦
    ENNReal.mul_ne_top (klDiv_qpskChannel_spec A hσ v).1 (measure_ne_top _ _))]
  simp_rw [uniform_bool_prod_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [toReal_channelMutualInfo_bool (klDiv_qpskLowChannel_spec A hσ false).1
      (klDiv_qpskLowChannel_spec A hσ true).1,
    toReal_channelMutualInfo_bool (klDiv_qpskHighChannel_spec A hσ false false).1
      (klDiv_qpskHighChannel_spec A hσ false true).1,
    toReal_channelMutualInfo_bool (klDiv_qpskHighChannel_spec A hσ true false).1
      (klDiv_qpskHighChannel_spec A hσ true true).1,
    klDiv_qpskChannel_eq_add hσ true true, klDiv_qpskChannel_eq_add hσ true false,
    klDiv_qpskChannel_eq_add hσ false true, klDiv_qpskChannel_eq_add hσ false false,
    ← sum_high_klDiv_qpskChannel hσ true, ← sum_high_klDiv_qpskChannel hσ false]; ring

/-- Multilevel coding chain rule for the full QPSK channel (`qpskChannel`):
$I(V^L, V^H; Y) = \mathcal{I}^L(A^2 / \sigma^2) + \mathcal{I}^H(A^2 / \sigma^2)$ in bits. -/
theorem qpskChannel_channelMutualInfo_eq {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    (InformationTheory.channelMutualInfo (PMF.uniformFintype (Bool × Bool)).toMeasure
        (qpskChannel A σ hσ)).toReal / Real.log 2 =
      qpskLowMutualInfo (A ^ 2 / σ ^ 2) + bpskMutualInfo (A ^ 2 / σ ^ 2) := by
  rw [toReal_channelMutualInfo_qpskChannel_eq_add hσ, add_div, mul_div_assoc, add_div,
    ← qpskLowChannelMutualInfo_eq_channelMutualInfo A hσ, qpskLowChannelMutualInfo_eq hA hσ,
    qpskHighChannel_channelMutualInfo_eq hA hσ false,
    qpskHighChannel_channelMutualInfo_eq hA hσ true]; ring

/-! ### Exact Reduction to Twice the Half-SNR BPSK Mutual Information -/

/-- Exact multilevel algebraic combination identity
$\mathcal{I}^L(\gamma) + \mathcal{I}^H(\gamma) = 2\,\mathcal{I}^H(\gamma / 2)$
for $\gamma \ge 0$. -/
theorem qpskLowMutualInfo_add_bpskMutualInfo_eq {γ : ℝ} (hγ : 0 ≤ γ) :
    qpskLowMutualInfo γ + bpskMutualInfo γ = 2 * bpskMutualInfo (γ / 2) := by
  rw [qpskLowMutualInfo_eq_bpskLogCoshExp hγ, bpskMutualInfo_eq_sub γ,
    bpskMutualInfo_eq_sub (γ / 2)]
  ring

/-- Exact QPSK mutual information reduction to two parallel half-SNR BPSK AWGN channels:
$I(V^L, V^H; Y) = 2\,\mathcal{I}^H((A^2 / \sigma^2) / 2)$ in bits for $A, \sigma > 0$. -/
theorem qpskChannel_channelMutualInfo_eq_two_bpsk {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    (InformationTheory.channelMutualInfo (PMF.uniformFintype (Bool × Bool)).toMeasure
        (qpskChannel A σ hσ)).toReal / Real.log 2 =
      2 * bpskMutualInfo ((A ^ 2 / σ ^ 2) / 2) := by
  rw [qpskChannel_channelMutualInfo_eq hA hσ,
    qpskLowMutualInfo_add_bpskMutualInfo_eq (div_nonneg (sq_nonneg A) (sq_nonneg σ))]

/-! ### Zero-SNR Slope Comparison and Canonical QPSK Constellation Bridge -/

/-- Zero right-hand slope of the low-level QPSK mutual information at zero SNR:
$\lim_{\gamma \to 0^+} \frac{\mathcal{I}^L(\gamma)}{\gamma} = 0$, contrasting with the strictly
positive linear slope $1 / \ln 2$ of the high-level conditional BPSK channel
(`Papers.arxiv_2105_11272.tendsto_bpskMutualInfo_div_nhdsWithin_zero`). -/
theorem tendsto_qpskLowMutualInfo_div_nhdsWithin_zero :
    Filter.Tendsto (fun γ : ℝ ↦ qpskLowMutualInfo γ / γ) (𝓝[>] 0) (𝓝 0) := by
  have hhi : Filter.Tendsto (fun γ : ℝ ↦ (3 / (2 * Real.log 2)) * γ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun γ : ℝ ↦ (3 / (2 * Real.log 2)) * γ) := by fun_prop
    have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    exact div_nonneg (qpskLowMutualInfo_nonneg hγ.le) hγ.le
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    have hdiv := div_le_div_of_nonneg_right (qpskLowMutualInfo_le_sq hγ.le) hγ.le
    rwa [show ((3 / (2 * Real.log 2)) * γ ^ 2) / γ = (3 / (2 * Real.log 2)) * γ by
      field_simp [hγ.ne']] at hdiv

/-- Scaling bridge connecting `Papers.arxiv_2105_11272.qpskPoint A` to the canonical
unit-circle QPSK constellation `InformationTheory.qpskConstellation`. -/
theorem qpskPoint_eq_mul_qpskConstellation (A : ℝ) (k : Fin 4) :
    qpskPoint A k = (A : ℂ) * InformationTheory.qpskConstellation k := by
  rw [InformationTheory.qpskConstellation_def]
  fin_cases k <;> simp [mul_comm]

end Papers.arxiv_2105_11272
