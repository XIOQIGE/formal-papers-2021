module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Yunqi Zhang, Hang Li, Songtao Lu,
   Naofal Al-Dhahir, Sha Zhang, Shiyin Li, "Robust Beamforming Design for Covert
   Communications", arXiv:2103.16786 (v1), https://arxiv.org/abs/2103.16786. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_16786.SystemModel

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Willie's Optimal Likelihood-Ratio Detector and Detection Error Probabilities

Formalization of Section IV-C (`Robust_covert.tex:982-1028`, Ideal Detection Performance of
Willie) of Ma et al. (`arXiv:2103.16786v1`): equivalence of Willie's Neyman-Pearson likelihood
ratio test to an energy threshold test, exponential cumulative distribution functions of
received signal power under $\mathcal{H}_0$ and $\mathcal{H}_1$, exact closed-form false alarm
and missed detection probabilities, and covertness guarantees.

## Main declarations

- `willieOptimalThreshold`: Willie's optimal energy detection threshold
  $\phi^* = \frac{\lambda_0 \lambda_1}{\lambda_1 - \lambda_0} \ln\frac{\lambda_1}{\lambda_0}$.
- `willieLikelihoodRatio_gt_one_iff`: equivalence between $p_1(y_w) / p_0(y_w) > 1$ and
  $|y_w|^2 > \phi^*$.
- `willieMeasure_real_energy_le_eq`: exponential CDF
  $\Pr(|y_w|^2 \le t) = 1 - \exp(-t / \lambda)$ under $\mathcal{CN}(0, \lambda)$.
- `willieFalseAlarmProb`, `willieMissedDetectionProb`: exact closed-form false alarm
  $(\lambda_1/\lambda_0)^{-\lambda_1/(\lambda_1-\lambda_0)}$ and missed detection
  $1 - (\lambda_1/\lambda_0)^{-\lambda_0/(\lambda_1-\lambda_0)}$ probabilities.
- `willieMinDetectionErrorProb`, `willieMinDetectionErrorProb_le_detectionErrorProb`,
  `willieMinDetectionErrorProb_eq_one_sub_totalVarDist`,
  `willieMinDetectionErrorProb_ge_one_sub_of_klDiv_le`: Willie's minimum detection error
  probability $\xi^*$, Neyman-Pearson optimality, exact identity $\xi^* = 1 - V_T(p_0, p_1)$, and
  covertness lower bound.

## Source correspondence

- `Robust_covert.tex`, Section II (`Robust_covert.tex:442-461`), Section IV-C
  (`Robust_covert.tex:982-1028`).

## Formalization Notes

None in this module (Section IV-C tacitly works in the $\lambda_1 > \lambda_0$ detection
regime); see `README.md#formalization-notes` for Section III-B, Lemma 1, and Lemma 2.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2103_16786

open MeasureTheory ProbabilityTheory InformationTheory Real Set

section LikelihoodRatioThreshold

/-- Willie's optimal energy detection threshold
$\phi^* = \frac{\lambda_0 \lambda_1}{\lambda_1 - \lambda_0} \ln\frac{\lambda_1}{\lambda_0}$
(`Robust_covert.tex:1007`). -/
@[expose] noncomputable def willieOptimalThreshold (lam0 lam1 : ℝ) : ℝ :=
  (lam0 * lam1 / (lam1 - lam0)) * Real.log (lam1 / lam0)

/-- Definitional expansion of `willieOptimalThreshold`. -/
lemma willieOptimalThreshold_def (lam0 lam1 : ℝ) :
    willieOptimalThreshold lam0 lam1 =
      (lam0 * lam1 / (lam1 - lam0)) * Real.log (lam1 / lam0) :=
  rfl

/-- `willieOptimalThreshold` is strictly positive whenever $0 < \lambda_0 < \lambda_1$. -/
theorem willieOptimalThreshold_pos {lam0 lam1 : ℝ} (h0 : 0 < lam0) (hlt : lam0 < lam1) :
    0 < willieOptimalThreshold lam0 lam1 := by
  rw [willieOptimalThreshold_def]
  have hdiff : 0 < lam1 - lam0 := sub_pos.mpr hlt
  have hratio : 1 < lam1 / lam0 := (one_lt_div h0).mpr hlt
  exact mul_pos (div_pos (mul_pos h0 (lt_trans h0 hlt)) hdiff) (Real.log_pos hratio)

/-- Likelihood ratio identity
$\frac{p_1(y_w)}{p_0(y_w)} = \frac{\lambda_0}{\lambda_1}
\exp\left(|y_w|^2 \frac{\lambda_1 - \lambda_0}{\lambda_0 \lambda_1}\right)$
(`Robust_covert.tex:997-1007`). -/
theorem williePdf_ratio_eq {lam0 lam1 : ℝ} (h0 : 0 < lam0) (h1 : 0 < lam1) (y : ℂ) :
    williePdf lam1 y / williePdf lam0 y =
      (lam0 / lam1) * Real.exp (Complex.normSq y * ((lam1 - lam0) / (lam0 * lam1))) := by
  rw [williePdf_def, williePdf_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp : Real.exp (-Complex.normSq y / lam1) / Real.exp (-Complex.normSq y / lam0) =
      Real.exp (Complex.normSq y * ((lam1 - lam0) / (lam0 * lam1))) := by
    rw [← Real.exp_sub]
    congr 1
    field_simp [h0.ne', h1.ne']
    ring
  calc ((1 / (Real.pi * lam1)) * Real.exp (-Complex.normSq y / lam1)) /
        ((1 / (Real.pi * lam0)) * Real.exp (-Complex.normSq y / lam0))
      = ((1 / (Real.pi * lam1)) / (1 / (Real.pi * lam0))) *
          (Real.exp (-Complex.normSq y / lam1) / Real.exp (-Complex.normSq y / lam0)) := by
        ring
    _ = (lam0 / lam1) * Real.exp (Complex.normSq y * ((lam1 - lam0) / (lam0 * lam1))) := by
        rw [hexp]
        congr 1
        field_simp [hpi, h0.ne', h1.ne']

/-- Equivalence of Willie's likelihood ratio test $\frac{p_1(y_w)}{p_0(y_w)} > 1$ to the energy
threshold test $|y_w|^2 > \phi^*$ for $0 < \lambda_0 < \lambda_1$ (`Robust_covert.tex:997-1007`).
-/
theorem willieLikelihoodRatio_gt_one_iff {lam0 lam1 : ℝ} (h0 : 0 < lam0) (hlt : lam0 < lam1)
    (y : ℂ) :
    1 < williePdf lam1 y / williePdf lam0 y ↔
      willieOptimalThreshold lam0 lam1 < Complex.normSq y := by
  have h1 : 0 < lam1 := lt_trans h0 hlt
  have hdiff : 0 < lam1 - lam0 := sub_pos.mpr hlt
  have hprod : 0 < lam0 * lam1 := mul_pos h0 h1
  have hcoeff : 0 < (lam1 - lam0) / (lam0 * lam1) := div_pos hdiff hprod
  rw [williePdf_ratio_eq h0 h1 y, willieOptimalThreshold_def]
  rw [← div_lt_iff₀' (div_pos h0 h1), one_div, inv_div]
  have hratio : 0 < lam1 / lam0 := div_pos h1 h0
  rw [← Real.log_lt_iff_lt_exp hratio]
  calc Real.log (lam1 / lam0) < Complex.normSq y * ((lam1 - lam0) / (lam0 * lam1))
      ↔ Real.log (lam1 / lam0) / ((lam1 - lam0) / (lam0 * lam1)) < Complex.normSq y :=
        (div_lt_iff₀ hcoeff).symm
    _ ↔ (lam0 * lam1 / (lam1 - lam0)) * Real.log (lam1 / lam0) < Complex.normSq y := by
        field_simp [hdiff.ne', hprod.ne']

/-- Strict reverse equivalence: $\frac{p_1(y_w)}{p_0(y_w)} < 1 \iff |y_w|^2 < \phi^*$ for
$0 < \lambda_0 < \lambda_1$ (`Robust_covert.tex:997-1007`). -/
theorem willieLikelihoodRatio_lt_one_iff {lam0 lam1 : ℝ} (h0 : 0 < lam0) (hlt : lam0 < lam1)
    (y : ℂ) :
    williePdf lam1 y / williePdf lam0 y < 1 ↔
      Complex.normSq y < willieOptimalThreshold lam0 lam1 := by
  have h1 : 0 < lam1 := lt_trans h0 hlt
  have hdiff : 0 < lam1 - lam0 := sub_pos.mpr hlt
  have hprod : 0 < lam0 * lam1 := mul_pos h0 h1
  have hcoeff : 0 < (lam1 - lam0) / (lam0 * lam1) := div_pos hdiff hprod
  rw [williePdf_ratio_eq h0 h1 y, willieOptimalThreshold_def]
  rw [← lt_div_iff₀' (div_pos h0 h1), one_div, inv_div]
  have hratio : 0 < lam1 / lam0 := div_pos h1 h0
  rw [← Real.lt_log_iff_exp_lt hratio]
  calc Complex.normSq y * ((lam1 - lam0) / (lam0 * lam1)) < Real.log (lam1 / lam0)
      ↔ Complex.normSq y < Real.log (lam1 / lam0) / ((lam1 - lam0) / (lam0 * lam1)) :=
        (lt_div_iff₀ hcoeff).symm
    _ ↔ Complex.normSq y < (lam0 * lam1 / (lam1 - lam0)) * Real.log (lam1 / lam0) := by
        field_simp [hdiff.ne', hprod.ne']

end LikelihoodRatioThreshold

section ExponentialEnergyCDF

private lemma radial_gaussian_disk_integral {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ p : ℝ × ℝ in {p | p.1 ^ 2 + p.2 ^ 2 ≤ t},
      (1 / (Real.pi * lam)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / lam) =
        1 - Real.exp (-t / lam) := by
  let S : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ t}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  let f : ℝ × ℝ → ℝ :=
    S.indicator fun p ↦ (1 / (Real.pi * lam)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / lam)
  rw [← integral_indicator hS_meas]
  change ∫ p : ℝ × ℝ, f p = 1 - Real.exp (-t / lam)
  rw [← integral_comp_polarCoord_symm]
  have h_eq : EqOn (fun p : ℝ × ℝ ↦ p.1 • f (polarCoord.symm p))
      (fun p : ℝ × ℝ ↦
        (Ioc (0 : ℝ) (Real.sqrt t)).indicator
          (fun r ↦ (2 * Real.pi)⁻¹ * ((2 * r / lam) * Real.exp (-r ^ 2 / lam))) p.1)
      polarCoord.target := by
    intro p hp
    have hr_pos : 0 < p.1 := hp.1
    simp only [polarCoord_symm_apply, f, S, smul_eq_mul, indicator, mem_ofPred_eq, mem_Ioc]
    have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = p.1 ^ 2 := mul_one _
    rw [htrig]
    have hle_iff : p.1 ^ 2 ≤ t ↔ p.1 ≤ Real.sqrt t := by
      rw [← Real.sqrt_le_sqrt_iff ht, Real.sqrt_sq hr_pos.le]
    by_cases hle : p.1 ≤ Real.sqrt t
    · have hle' : p.1 ^ 2 ≤ t := hle_iff.mpr hle
      simp only [hle', ↓reduceIte, hr_pos, hle, and_self]
      field_simp [Real.pi_ne_zero, hlam.ne']
    · have hle' : ¬ p.1 ^ 2 ≤ t := fun h ↦ hle (hle_iff.mp h)
      simp [hle', hle]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet h_eq]
  rw [polarCoord_target, Measure.volume_eq_prod]
  let fr : ℝ → ℝ := (Ioc (0 : ℝ) (Real.sqrt t)).indicator
    fun r ↦ (2 * Real.pi)⁻¹ * ((2 * r / lam) * Real.exp (-r ^ 2 / lam))
  have hmul_one :
      (∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        fr p.1 ∂(volume : Measure ℝ).prod volume) =
      ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        fr p.1 * (1 : ℝ) ∂(volume : Measure ℝ).prod volume := by
    simp only [mul_one]
  rw [hmul_one, setIntegral_prod_mul (f := fr) (g := fun _ : ℝ ↦ (1 : ℝ))]
  have htheta : ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
      univ_inter, smul_eq_mul, mul_one]
    rw [volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  have hr_int : ∫ r in Ioi (0 : ℝ), fr r = (2 * Real.pi)⁻¹ * (1 - Real.exp (-t / lam)) := by
    dsimp [fr]
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le (Real.sqrt_nonneg t),
      intervalIntegral.integral_const_mul]
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) (Real.sqrt t),
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2 / lam))
          ((2 * r / lam) * Real.exp (-r ^ 2 / lam)) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / lam) (-2 * r / lam) r := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_pow 2 r).neg.div_const lam)
      convert ((Real.hasDerivAt_exp (-r ^ 2 / lam)).comp r h1).neg using 1
      · ext x; simp
      · ring
    have hcont : Continuous fun r : ℝ ↦ (2 * r / lam) * Real.exp (-r ^ 2 / lam) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, Real.sq_sqrt ht]
    ring
  rw [hr_int, htheta]
  field_simp [Real.pi_ne_zero]

private lemma integrable_williePdf_pair {lam : ℝ} (hlam : 0 < lam) :
    Integrable
      (fun p : ℝ × ℝ ↦ (1 / (Real.pi * lam)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / lam)) := by
  let v : ℝ≥0 := Real.toNNReal (lam / 2)
  have hv_coe : (v : ℝ) = lam / 2 := Real.coe_toNNReal _ (half_pos hlam).le
  have hpdf : Integrable (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 v p.1 * gaussianPDFReal 0 v p.2) :=
    (integrable_gaussianPDFReal 0 v).mul_prod (integrable_gaussianPDFReal 0 v)
  refine hpdf.congr (ae_of_all _ fun p ↦ ?_)
  simp only [gaussianPDFReal_def, hv_coe, sub_zero]
  have hsqrt : Real.sqrt (2 * Real.pi * (lam / 2)) ^ 2 = Real.pi * lam := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  calc (Real.sqrt (2 * Real.pi * (lam / 2)))⁻¹ * Real.exp (-p.1 ^ 2 / (2 * (lam / 2))) *
        ((Real.sqrt (2 * Real.pi * (lam / 2)))⁻¹ * Real.exp (-p.2 ^ 2 / (2 * (lam / 2))))
      = (Real.sqrt (2 * Real.pi * (lam / 2)) ^ 2)⁻¹ *
          (Real.exp (-p.1 ^ 2 / (2 * (lam / 2))) * Real.exp (-p.2 ^ 2 / (2 * (lam / 2)))) := by
        ring
    _ = (1 / (Real.pi * lam)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / lam) := by
        rw [hsqrt, one_div, ← Real.exp_add]
        congr 2
        field_simp [hlam.ne']
        ring

private lemma willieMeasure_real_eq_integral {lam : ℝ} (hlam : 0 < lam)
    {A : Set (Fin 2 → ℝ)} (hA : MeasurableSet A) :
    (willieMeasure lam).real A =
      ∫ p : ℝ × ℝ in MeasurableEquiv.finTwoArrow.symm ⁻¹' A,
        (1 / (Real.pi * lam)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / lam) := by
  let v : ℝ≥0 := Real.toNNReal (lam / 2)
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (half_pos hlam)).ne'
  have hv_coe : (v : ℝ) = lam / 2 := Real.coe_toNNReal _ (half_pos hlam).le
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e (willieMeasure lam)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
    rw [willieMeasure_def]
    exact measurePreserving_finTwoArrow (gaussianReal 0 v)
  let S : Set (ℝ × ℝ) := e.symm ⁻¹' A
  have hS : MeasurableSet S := e.symm.measurable hA
  have hpre : e ⁻¹' S = A := by
    ext y
    simp [S]
  rw [← hpre, hmp.measureReal_preimage hS.nullMeasurableSet]
  let pdfNN : ℝ → ℝ≥0 := fun x ↦ Real.toNNReal (gaussianPDFReal 0 v x)
  have hpdfNN_coe : ∀ x : ℝ, (pdfNN x : ℝ) = gaussianPDFReal 0 v x := fun x ↦
    Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _)
  have hwith : gaussianReal 0 v = volume.withDensity fun x ↦ (pdfNN x : ℝ≥0∞) := by
    rw [gaussianReal_of_var_ne_zero (0 : ℝ) hv]
    rfl
  have hind : Integrable (S.indicator fun _ : ℝ × ℝ ↦ (1 : ℝ))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hS
  rw [← integral_indicator_one hS]
  change ∫ p : ℝ × ℝ, S.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) p ∂
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) =
    ∫ p : ℝ × ℝ in S, (1 / (Real.pi * lam)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / lam)
  rw [integral_prod _ hind]
  have hinner_eq : ∀ x : ℝ,
      ∫ y : ℝ, S.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (x, y) ∂gaussianReal 0 v =
        ∫ y : ℝ, gaussianPDFReal 0 v y * S.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (x, y) := by
    intro x
    rw [hwith, integral_withDensity_eq_integral_smul (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, hpdfNN_coe y, smul_eq_mul]
  simp_rw [hinner_eq]
  rw [hwith, integral_withDensity_eq_integral_smul (by fun_prop)]
  have houter_eq :
      (∫ x : ℝ, pdfNN x •
        ∫ y : ℝ, gaussianPDFReal 0 v y * S.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (x, y)) =
      ∫ x : ℝ, ∫ y : ℝ,
        (gaussianPDFReal 0 v x * gaussianPDFReal 0 v y) *
          S.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (x, y) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, hpdfNN_coe x, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    ring
  rw [houter_eq]
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      (gaussianPDFReal 0 v p.1 * gaussianPDFReal 0 v p.2) *
        S.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) p) := by
    have hpdf : Integrable (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 v p.1 * gaussianPDFReal 0 v p.2) :=
      (integrable_gaussianPDFReal 0 v).mul_prod (integrable_gaussianPDFReal 0 v)
    have hbdd : ∀ p : ℝ × ℝ,
        ‖(gaussianPDFReal 0 v p.1 * gaussianPDFReal 0 v p.2) *
          S.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) p‖ ≤
        gaussianPDFReal 0 v p.1 * gaussianPDFReal 0 v p.2 := fun p ↦ by
      have hnn : 0 ≤ gaussianPDFReal 0 v p.1 * gaussianPDFReal 0 v p.2 :=
        mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
      by_cases hp : p ∈ S
      · simp [hp, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      · simpa [hp] using hnn
    exact hpdf.mono' ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
      gaussianPDFReal 0 v p.1 * gaussianPDFReal 0 v p.2).mul
      (measurable_const.indicator hS)).aestronglyMeasurable (ae_of_all _ hbdd)
  rw [← integral_prod _ hprod_int]
  have hcongr_ind : (fun p : ℝ × ℝ ↦
      (gaussianPDFReal 0 v p.1 * gaussianPDFReal 0 v p.2) *
        S.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) p) =
      S.indicator (fun p : ℝ × ℝ ↦
        (1 / (Real.pi * lam)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / lam)) := by
    ext p
    by_cases hp : p ∈ S
    · simp only [hp, indicator_of_mem, mul_one, gaussianPDFReal_def, hv_coe, sub_zero]
      have hsqrt : Real.sqrt (2 * Real.pi * (lam / 2)) ^ 2 = Real.pi * lam := by
        rw [Real.sq_sqrt (by positivity)]
        ring
      calc (Real.sqrt (2 * Real.pi * (lam / 2)))⁻¹ * Real.exp (-p.1 ^ 2 / (2 * (lam / 2))) *
            ((Real.sqrt (2 * Real.pi * (lam / 2)))⁻¹ * Real.exp (-p.2 ^ 2 / (2 * (lam / 2))))
          = (Real.sqrt (2 * Real.pi * (lam / 2)) ^ 2)⁻¹ *
              (Real.exp (-p.1 ^ 2 / (2 * (lam / 2))) * Real.exp (-p.2 ^ 2 / (2 * (lam / 2)))) := by
            ring
        _ = (1 / (Real.pi * lam)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / lam) := by
            rw [hsqrt, one_div, ← Real.exp_add]
            congr 2
            field_simp [hlam.ne']
            ring
    · simp [hp]
  rw [hcongr_ind, integral_indicator hS, ← Measure.volume_eq_prod]

/-- Exponential cumulative distribution function of received signal energy $|y_w|^2$ under
$\mathcal{CN}(0, \lambda)$: $\Pr(|y_w|^2 \le t) = 1 - \exp(-t / \lambda)$ for $t \ge 0$
(`Robust_covert.tex:1011-1016`). -/
theorem willieMeasure_real_energy_le_eq {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    (willieMeasure lam).real {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ t} =
      1 - Real.exp (-t / lam) := by
  have hA : MeasurableSet {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ t} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [willieMeasure_real_eq_integral hlam hA]
  have hpre :
      MeasurableEquiv.finTwoArrow.symm ⁻¹' {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ t} =
        {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ t} := by
    ext p
    simp [MeasurableEquiv.finTwoArrow]
  rw [hpre]
  exact radial_gaussian_disk_integral hlam ht

/-- Complementary tail probability $\Pr(t < |y_w|^2) = \exp(-t / \lambda)$ under
$\mathcal{CN}(0, \lambda)$ for $t \ge 0$ (`Robust_covert.tex:1011-1016`). -/
theorem willieMeasure_real_energy_gt_eq {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    (willieMeasure lam).real {y : Fin 2 → ℝ | t < y 0 ^ 2 + y 1 ^ 2} =
      Real.exp (-t / lam) := by
  let A : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 ≤ t}
  have hA : MeasurableSet A :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hcompl : Aᶜ = {y : Fin 2 → ℝ | t < y 0 ^ 2 + y 1 ^ 2} := by
    ext y; simp [A, not_le]
  have hunion : (willieMeasure lam).real A + (willieMeasure lam).real Aᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self, probReal_univ]
  rw [← hcompl]
  linarith [willieMeasure_real_energy_le_eq hlam ht]

end ExponentialEnergyCDF

section FalseAlarmMissedDetectionAndCovertness

/-- Willie's closed-form false alarm probability under optimal energy detection:
$P(\mathcal{D}_1 \mid \mathcal{H}_0) =
(\lambda_1 / \lambda_0)^{-\frac{\lambda_1}{\lambda_1 - \lambda_0}}$
(`Robust_covert.tex:1020`). -/
@[expose] noncomputable def willieFalseAlarmProb (lam0 lam1 : ℝ) : ℝ :=
  (lam1 / lam0) ^ (-(lam1 / (lam1 - lam0)))

/-- Definitional expansion of `willieFalseAlarmProb`. -/
lemma willieFalseAlarmProb_def (lam0 lam1 : ℝ) :
    willieFalseAlarmProb lam0 lam1 =
      (lam1 / lam0) ^ (-(lam1 / (lam1 - lam0))) :=
  rfl

/-- Willie's closed-form missed detection probability under optimal energy detection:
$P(\mathcal{D}_0 \mid \mathcal{H}_1) =
1 - (\lambda_1 / \lambda_0)^{-\frac{\lambda_0}{\lambda_1 - \lambda_0}}$
(`Robust_covert.tex:1021`). -/
@[expose] noncomputable def willieMissedDetectionProb (lam0 lam1 : ℝ) : ℝ :=
  1 - (lam1 / lam0) ^ (-(lam0 / (lam1 - lam0)))

/-- Definitional expansion of `willieMissedDetectionProb`. -/
lemma willieMissedDetectionProb_def (lam0 lam1 : ℝ) :
    willieMissedDetectionProb lam0 lam1 =
      1 - (lam1 / lam0) ^ (-(lam0 / (lam1 - lam0))) :=
  rfl

/-- Willie's minimum detection error probability
$\xi^* = P(\mathcal{D}_1 \mid \mathcal{H}_0) + P(\mathcal{D}_0 \mid \mathcal{H}_1)$
under optimal likelihood-ratio detection. -/
@[expose] noncomputable def willieMinDetectionErrorProb (lam0 lam1 : ℝ) : ℝ :=
  willieFalseAlarmProb lam0 lam1 + willieMissedDetectionProb lam0 lam1

/-- Definitional expansion of `willieMinDetectionErrorProb`. -/
lemma willieMinDetectionErrorProb_def (lam0 lam1 : ℝ) :
    willieMinDetectionErrorProb lam0 lam1 =
      willieFalseAlarmProb lam0 lam1 + willieMissedDetectionProb lam0 lam1 :=
  rfl

/-- Exact false alarm probability formula (`Robust_covert.tex:1020`):
for $0 < \lambda_0 < \lambda_1$,
$\Pr(|y_w|^2 > \phi^* \mid \mathcal{H}_0) =
(\lambda_1/\lambda_0)^{-\frac{\lambda_1}{\lambda_1-\lambda_0}}$. -/
theorem willieMeasure_falseAlarm_eq {lam0 lam1 : ℝ} (h0 : 0 < lam0) (hlt : lam0 < lam1) :
    (willieMeasure lam0).real
        {y : Fin 2 → ℝ | willieOptimalThreshold lam0 lam1 < y 0 ^ 2 + y 1 ^ 2} =
      willieFalseAlarmProb lam0 lam1 := by
  have h1 : 0 < lam1 := lt_trans h0 hlt
  have hdiff : 0 < lam1 - lam0 := sub_pos.mpr hlt
  have hratio : 0 < lam1 / lam0 := div_pos h1 h0
  rw [willieMeasure_real_energy_gt_eq h0 (willieOptimalThreshold_pos h0 hlt).le,
    willieOptimalThreshold_def, willieFalseAlarmProb_def, Real.rpow_def_of_pos hratio]
  congr 1
  field_simp [h0.ne', hdiff.ne']

/-- Exact missed detection probability formula (`Robust_covert.tex:1021`):
for $0 < \lambda_0 < \lambda_1$,
$\Pr(|y_w|^2 \le \phi^* \mid \mathcal{H}_1) =
1 - (\lambda_1/\lambda_0)^{-\frac{\lambda_0}{\lambda_1-\lambda_0}}$. -/
theorem willieMeasure_missedDetection_eq {lam0 lam1 : ℝ} (h0 : 0 < lam0) (hlt : lam0 < lam1) :
    (willieMeasure lam1).real
        {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ willieOptimalThreshold lam0 lam1} =
      willieMissedDetectionProb lam0 lam1 := by
  have h1 : 0 < lam1 := lt_trans h0 hlt
  have hdiff : 0 < lam1 - lam0 := sub_pos.mpr hlt
  have hratio : 0 < lam1 / lam0 := div_pos h1 h0
  rw [willieMeasure_real_energy_le_eq h1 (willieOptimalThreshold_pos h0 hlt).le,
    willieOptimalThreshold_def, willieMissedDetectionProb_def, Real.rpow_def_of_pos hratio]
  congr 2
  field_simp [h1.ne', hdiff.ne']

/-- Equality between `willieMinDetectionErrorProb` and `detectionErrorProb` for Willie's optimal
energy threshold region $D_1^* = \{y \mid \phi^* < y_0^2 + y_1^2\}$. -/
theorem willieMinDetectionErrorProb_eq_detectionErrorProb {lam0 lam1 : ℝ}
    (h0 : 0 < lam0) (hlt : lam0 < lam1) :
    willieMinDetectionErrorProb lam0 lam1 =
      detectionErrorProb (willieMeasure lam0) (willieMeasure lam1)
        {y : Fin 2 → ℝ | willieOptimalThreshold lam0 lam1 < y 0 ^ 2 + y 1 ^ 2} := by
  rw [willieMinDetectionErrorProb_def, detectionErrorProb_def,
    willieMeasure_falseAlarm_eq h0 hlt, ← willieMeasure_missedDetection_eq h0 hlt]
  congr 2
  ext y
  simp [not_lt]

/-- Covertness guarantee for Willie's ideal detector under $D(p_0 \| p_1) \le 2\varepsilon^2$:
whenever $0 < \lambda_0 < \lambda_1$ and
$\ln(\lambda_1/\lambda_0) + \lambda_0/\lambda_1 - 1 \le 2\varepsilon^2$,
Willie's minimum detection error probability satisfies $\xi^* \ge 1 - \varepsilon$. -/
theorem willieMinDetectionErrorProb_ge_one_sub_of_klDiv_le {lam0 lam1 ε : ℝ}
    (h0 : 0 < lam0) (hlt : lam0 < lam1) (hε : 0 ≤ ε)
    (hkl : klDivReal lam0 lam1 ≤ 2 * ε ^ 2) :
    1 - ε ≤ willieMinDetectionErrorProb lam0 lam1 := by
  have h1 : 0 < lam1 := lt_trans h0 hlt
  let D₁ : Set (Fin 2 → ℝ) := {y | willieOptimalThreshold lam0 lam1 < y 0 ^ 2 + y 1 ^ 2}
  have hD : MeasurableSet D₁ :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  rw [willieMinDetectionErrorProb_eq_detectionErrorProb h0 hlt]
  apply covertness_of_klDiv_le (willieMeasure lam0) (willieMeasure lam1)
    (klDiv_willieMeasure_ne_top h0 h1) hε _ hD
  rwa [toReal_klDiv_willieMeasure_eq h0 h1]

/-- Covertness guarantee for Willie's ideal detector under $D(p_1 \| p_0) \le 2\varepsilon^2$:
whenever $0 < \lambda_0 < \lambda_1$ and
$\ln(\lambda_0/\lambda_1) + \lambda_1/\lambda_0 - 1 \le 2\varepsilon^2$,
Willie's minimum detection error probability satisfies $\xi^* \ge 1 - \varepsilon$. -/
theorem willieMinDetectionErrorProb_ge_one_sub_of_klDiv_symm_le {lam0 lam1 ε : ℝ}
    (h0 : 0 < lam0) (hlt : lam0 < lam1) (hε : 0 ≤ ε)
    (hkl : klDivReal lam1 lam0 ≤ 2 * ε ^ 2) :
    1 - ε ≤ willieMinDetectionErrorProb lam0 lam1 := by
  have h1 : 0 < lam1 := lt_trans h0 hlt
  let D₁ : Set (Fin 2 → ℝ) := {y | willieOptimalThreshold lam0 lam1 < y 0 ^ 2 + y 1 ^ 2}
  have hD : MeasurableSet D₁ :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  rw [willieMinDetectionErrorProb_eq_detectionErrorProb h0 hlt]
  apply covertness_of_klDiv_symm_le (willieMeasure lam0) (willieMeasure lam1)
    (klDiv_willieMeasure_ne_top h1 h0) hε _ hD
  rwa [toReal_klDiv_willieMeasure_eq h1 h0]

private lemma willieMeasure_real_sub_eq_integral {lam0 lam1 : ℝ} (h0 : 0 < lam0) (h1 : 0 < lam1)
    {D₁ : Set (Fin 2 → ℝ)} (hD : MeasurableSet D₁) :
    (willieMeasure lam1).real D₁ - (willieMeasure lam0).real D₁ =
      ∫ p : ℝ × ℝ, (MeasurableEquiv.finTwoArrow.symm ⁻¹' D₁).indicator
        (fun q ↦ (1 / (Real.pi * lam1)) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / lam1) -
          (1 / (Real.pi * lam0)) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / lam0)) p := by
  let S : Set (ℝ × ℝ) := MeasurableEquiv.finTwoArrow.symm ⁻¹' D₁
  have hS : MeasurableSet S := MeasurableEquiv.finTwoArrow.symm.measurable hD
  let p0 : ℝ × ℝ → ℝ := fun q ↦ (1 / (Real.pi * lam0)) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / lam0)
  let p1 : ℝ × ℝ → ℝ := fun q ↦ (1 / (Real.pi * lam1)) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / lam1)
  have hint0 : Integrable (S.indicator p0) := (integrable_williePdf_pair h0).indicator hS
  have hint1 : Integrable (S.indicator p1) := (integrable_williePdf_pair h1).indicator hS
  rw [willieMeasure_real_eq_integral h1 hD, willieMeasure_real_eq_integral h0 hD,
    ← integral_indicator hS, ← integral_indicator hS, ← integral_sub hint1 hint0]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  change S.indicator p1 q - S.indicator p0 q = S.indicator (fun q ↦ p1 q - p0 q) q
  by_cases hq : q ∈ S
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Set.indicator_of_mem hq]
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, Set.indicator_of_notMem hq,
      sub_zero]

private lemma willieMeasure_real_sub_le_optimal {lam0 lam1 : ℝ} (h0 : 0 < lam0) (hlt : lam0 < lam1)
    {D₁ : Set (Fin 2 → ℝ)} (hD : MeasurableSet D₁) :
    (willieMeasure lam1).real D₁ - (willieMeasure lam0).real D₁ ≤
      (willieMeasure lam1).real
          {y : Fin 2 → ℝ | willieOptimalThreshold lam0 lam1 < y 0 ^ 2 + y 1 ^ 2} -
        (willieMeasure lam0).real
          {y : Fin 2 → ℝ | willieOptimalThreshold lam0 lam1 < y 0 ^ 2 + y 1 ^ 2} := by
  have h1 : 0 < lam1 := lt_trans h0 hlt
  let Dstar : Set (Fin 2 → ℝ) := {y | willieOptimalThreshold lam0 lam1 < y 0 ^ 2 + y 1 ^ 2}
  have hDstar : MeasurableSet Dstar :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  rw [willieMeasure_real_sub_eq_integral h0 h1 hD, willieMeasure_real_sub_eq_integral h0 h1 hDstar]
  let S : Set (ℝ × ℝ) := MeasurableEquiv.finTwoArrow.symm ⁻¹' D₁
  let Sstar : Set (ℝ × ℝ) := MeasurableEquiv.finTwoArrow.symm ⁻¹' Dstar
  have hS : MeasurableSet S := MeasurableEquiv.finTwoArrow.symm.measurable hD
  have hSstar : MeasurableSet Sstar := MeasurableEquiv.finTwoArrow.symm.measurable hDstar
  let diff : ℝ × ℝ → ℝ := fun q ↦
    (1 / (Real.pi * lam1)) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / lam1) -
      (1 / (Real.pi * lam0)) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / lam0)
  have hint_S : Integrable (S.indicator diff) :=
    ((integrable_williePdf_pair h1).sub (integrable_williePdf_pair h0)).indicator hS
  have hint_Sstar : Integrable (Sstar.indicator diff) :=
    ((integrable_williePdf_pair h1).sub (integrable_williePdf_pair h0)).indicator hSstar
  refine integral_mono hint_S hint_Sstar fun q ↦ ?_
  change S.indicator diff q ≤ Sstar.indicator diff q
  let y : ℂ := ⟨q.1, q.2⟩
  have hnorm : Complex.normSq y = q.1 ^ 2 + q.2 ^ 2 := by
    simp [y, Complex.normSq_apply, sq]
  have hp0 : (1 / (Real.pi * lam0)) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / lam0) =
      williePdf lam0 y := by
    rw [williePdf_def, hnorm]
  have hp1 : (1 / (Real.pi * lam1)) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / lam1) =
      williePdf lam1 y := by
    rw [williePdf_def, hnorm]
  have hp0_pos : 0 < williePdf lam0 y := williePdf_pos h0 y
  have hdiff_eq : diff q = williePdf lam1 y - williePdf lam0 y := by
    dsimp [diff]; rw [hp0, hp1]
  have hmem_iff : q ∈ Sstar ↔ willieOptimalThreshold lam0 lam1 < Complex.normSq y := by
    simp [Sstar, Dstar, MeasurableEquiv.finTwoArrow, hnorm]
  by_cases hqstar : q ∈ Sstar
  · have hratio : 1 < williePdf lam1 y / williePdf lam0 y :=
      (willieLikelihoodRatio_gt_one_iff h0 hlt y).mpr (hmem_iff.mp hqstar)
    have hdiff_pos : 0 ≤ diff q := by
      rw [hdiff_eq]
      have : williePdf lam0 y < williePdf lam1 y := (one_lt_div hp0_pos).mp hratio
      linarith
    rw [Set.indicator_of_mem hqstar]
    by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]; exact hdiff_pos
  · have hnot : ¬ (1 < williePdf lam1 y / williePdf lam0 y) :=
      mt (willieLikelihoodRatio_gt_one_iff h0 hlt y).mp (mt hmem_iff.mpr hqstar)
    have hdiff_nonpos : diff q ≤ 0 := by
      rw [hdiff_eq]
      have hle1 : williePdf lam1 y / williePdf lam0 y ≤ 1 := not_lt.mp hnot
      have : williePdf lam1 y ≤ williePdf lam0 y := (div_le_one hp0_pos).mp hle1
      linarith
    rw [Set.indicator_of_notMem hqstar]
    by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq]; exact hdiff_nonpos
    · rw [Set.indicator_of_notMem hq]

/-- **Neyman-Pearson optimality of Willie's energy threshold detector**
(`Robust_covert.tex:997-1008`): for $0 < \lambda_0 < \lambda_1$, the minimum detection error
probability $\xi^*$ achieved by the likelihood-ratio / energy threshold rule $|y_w|^2 > \phi^*$
is at most the detection error probability $\xi$ of every measurable decision region $D_1$. -/
theorem willieMinDetectionErrorProb_le_detectionErrorProb {lam0 lam1 : ℝ}
    (h0 : 0 < lam0) (hlt : lam0 < lam1) {D₁ : Set (Fin 2 → ℝ)} (hD : MeasurableSet D₁) :
    willieMinDetectionErrorProb lam0 lam1 ≤
      detectionErrorProb (willieMeasure lam0) (willieMeasure lam1) D₁ := by
  let Dstar : Set (Fin 2 → ℝ) := {y | willieOptimalThreshold lam0 lam1 < y 0 ^ 2 + y 1 ^ 2}
  have hDstar : MeasurableSet Dstar :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  rw [willieMinDetectionErrorProb_eq_detectionErrorProb h0 hlt,
    detectionErrorProb_eq_one_sub (willieMeasure lam0) (willieMeasure lam1) hDstar,
    detectionErrorProb_eq_one_sub (willieMeasure lam0) (willieMeasure lam1) hD]
  linarith [willieMeasure_real_sub_le_optimal h0 hlt hD]

/-- **Exact total-variation identity** (`Robust_covert.tex:456-459, 997-1023`): for
$0 < \lambda_0 < \lambda_1$, Willie's minimum detection error probability achieved by the optimal
likelihood-ratio / energy threshold detector equals $1 - V_T(p_0, p_1)$. -/
theorem willieMinDetectionErrorProb_eq_one_sub_totalVarDist {lam0 lam1 : ℝ}
    (h0 : 0 < lam0) (hlt : lam0 < lam1) :
    willieMinDetectionErrorProb lam0 lam1 =
      1 - totalVarDist (willieMeasure lam0) (willieMeasure lam1) := by
  let μ := willieMeasure lam0
  let ν := willieMeasure lam1
  let Dstar : Set (Fin 2 → ℝ) := {y | willieOptimalThreshold lam0 lam1 < y 0 ^ 2 + y 1 ^ 2}
  have hDstar : MeasurableSet Dstar :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hge : 1 - totalVarDist μ ν ≤ willieMinDetectionErrorProb lam0 lam1 := by
    rw [willieMinDetectionErrorProb_eq_detectionErrorProb h0 hlt]
    exact one_sub_totalVarDist_le_detectionErrorProb μ ν hDstar
  have hle : willieMinDetectionErrorProb lam0 lam1 ≤ 1 - totalVarDist μ ν := by
    let c : ℝ := ν.real Dstar - μ.real Dstar
    have hc_nn : 0 ≤ c := by
      have h0_sub := willieMeasure_real_sub_le_optimal h0 hlt MeasurableSet.empty
      simpa [c] using h0_sub
    have hmeas_le : ∀ A : Set (Fin 2 → ℝ), MeasurableSet A →
        ν A ≤ μ A + ENNReal.ofReal c := by
      intro A hA
      have hsub := willieMeasure_real_sub_le_optimal h0 hlt hA
      have hreal : ν.real A ≤ μ.real A + c := by dsimp [c]; linarith
      calc ν A = ENNReal.ofReal (ν.real A) :=
            (ENNReal.ofReal_toReal (measure_ne_top ν A)).symm
        _ ≤ ENNReal.ofReal (μ.real A + c) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (μ.real A) + ENNReal.ofReal c :=
          ENNReal.ofReal_add measureReal_nonneg hc_nn
        _ = μ A + ENNReal.ofReal c := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ A)]
    have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal c := by
      rw [etvDist_comm]
      exact (etvDist_le_two_mul_iff (μ := ν) (ν := μ) (by simp)).mpr hmeas_le
    have htv_le : tvDist μ ν ≤ 2 * c := by
      rw [← ofReal_tvDist μ ν, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)] at hetv
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hetv
    have htot_le : totalVarDist μ ν ≤ c := by
      rw [totalVarDist_def]
      linarith
    rw [willieMinDetectionErrorProb_eq_detectionErrorProb h0 hlt,
      detectionErrorProb_eq_one_sub μ ν hDstar]
    change 1 - c ≤ 1 - totalVarDist μ ν
    linarith
  exact le_antisymm hle hge

/-- Intended-domain joint non-vacuity witness on $N = 3$ antennas: concrete channels
$\mathbf{h}_b, \mathbf{h}_c, \mathbf{h}_w \in \mathbb{C}^3$ and beamformers
$\mathbf{w}_{c,0}, \mathbf{w}_{c,1}, \mathbf{w}_b \in \mathbb{C}^3$ achieving positive covert
rate $R_b > 0$ at Bob, exact QoS equality $R_{c,1} = R_{c,0}$ at Carol, power budget
$\|\mathbf{w}_{c,1}\|^2 + \|\mathbf{w}_b\|^2 \le P_{\mathrm{total}}$, and $\varepsilon$-covertness
$D(p_0 \| p_1) \le 2\varepsilon^2$ with $\xi^* \ge 1 - \varepsilon$. -/
theorem exists_joint_covert_beamforming_witness :
    ∃ (hb hc hw wc0 wc1 wb : Fin 3 → ℂ) (σbSq σcSq σwSq Ptotal ε : ℝ),
      0 < σbSq ∧ 0 < σcSq ∧ 0 < σwSq ∧ 0 < Ptotal ∧ 0 < ε ∧
      vecNormSq wc0 ≤ Ptotal ∧
      vecNormSq wc1 + vecNormSq wb ≤ Ptotal ∧
      rateCarolH1 hc wc1 wb σcSq = rateCarolH0 hc wc0 σcSq ∧
      0 < rateBob hb wc1 wb σbSq ∧
      willieVarH0 hw wc0 σwSq < willieVarH1 hw wc1 wb σwSq ∧
      klDivReal (willieVarH0 hw wc0 σwSq) (willieVarH1 hw wc1 wb σwSq) ≤ 2 * ε ^ 2 ∧
      1 - ε ≤ willieMinDetectionErrorProb
        (willieVarH0 hw wc0 σwSq) (willieVarH1 hw wc1 wb σwSq) := by
  let hb : Fin 3 → ℂ := ![1, 0, 0]
  let hc : Fin 3 → ℂ := ![0, 1, 0]
  let hw : Fin 3 → ℂ := ![1 / 2, 0, 1]
  let wc0 : Fin 3 → ℂ := ![0, 1, 0]
  let wc1 : Fin 3 → ℂ := ![0, 1, 0]
  let wb : Fin 3 → ℂ := ![1, 0, 0]
  have hv0 : willieVarH0 hw wc0 1 = 1 := by
    norm_num [willieVarH0_def, channelGain_def, channelInner_apply, Fin.sum_univ_three, hw, wc0]
  have hv1 : willieVarH1 hw wc1 wb 1 = 5 / 4 := by
    norm_num [willieVarH1_def, channelGain_def, channelInner_apply, Fin.sum_univ_three,
      hw, wc1, wb]
  refine ⟨hb, hc, hw, wc0, wc1, wb, 1, 1, 1, 4, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [vecNormSq_def, Fin.sum_univ_three, wc0]
  · norm_num [vecNormSq_def, Fin.sum_univ_three, wc1, wb]
  · norm_num [rateCarolH1_def, rateCarolH0_def, channelGain_def, channelInner_apply,
      Fin.sum_univ_three, hc, wc0, wc1, wb]
  · rw [rateBob_def]
    apply Real.logb_pos (by norm_num)
    norm_num [channelGain_def, channelInner_apply, Fin.sum_univ_three, hb, wc1, wb]
  · linarith
  · rw [hv0, hv1, klDivReal_def]
    have hlog : Real.log ((5 / 4 : ℝ) / 1) ≤ (5 / 4 : ℝ) / 1 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  · rw [hv0, hv1]
    apply willieMinDetectionErrorProb_ge_one_sub_of_klDiv_le
      (by norm_num) (by norm_num) (by norm_num)
    rw [klDivReal_def]
    have hlog : Real.log ((5 / 4 : ℝ) / 1) ≤ (5 / 4 : ℝ) / 1 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith

end FalseAlarmMissedDetectionAndCovertness

end Papers.arxiv_2103_16786
