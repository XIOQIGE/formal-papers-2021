module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olof Zetterqvist, Rebecka Jörnsten, Johan
   Jonasson, "Robust Neural Network Classification via Double Regularization", arXiv:2112.08102
   (v1), https://arxiv.org/abs/2112.08102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2112_08102.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2112_08102.MultivariateGaussian
import Papers.arxiv_2112_08102.OneDimLogistic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# One-Dimensional `N(30, 1)` Gaussian Counterexample Analysis (`q = 1/50`)

Establishes all standing and symmetry hypotheses of Proposition 4 (`\label{prop:uniqueness}`,
`main.tex:385-387`) for the clean Gaussian model `X₁* ~ N(30, 1)`, `X₀* ~ N(-30, 1)`, equal
priors `p₁* = p₀* = 1/2`, and label-independent mislabelling `q = 1/50 < 1/2`, identifies the
unique clean logistic MLE `ŝ* = 30`, and proves that for every `b ∈ (0, 1)` (both `(0, 17/20]`
and `[17/20, 1)`), `drfitSymmOneDimExp` strictly exceeds its value at `s = 30`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2112_08102.ceμ₁s`, `Papers.arxiv_2112_08102.ceμ₀s`,
  `Papers.arxiv_2112_08102.ceμ₁`, `Papers.arxiv_2112_08102.ceμ₀`,
  `Papers.arxiv_2112_08102.ceμX` (with definitional API lemmas `ceμ₁s_def`, `ceμ₀s_def`,
  `ceμ₁_def`, `ceμ₀_def`, `ceμX_def`)
- `Papers.arxiv_2112_08102.ce_isSymmetricUniquenessSetting`
- `Papers.arxiv_2112_08102.ce_clean_mle_eq_30`
- `Papers.arxiv_2112_08102.gaussian30_drfitSymmOneDimExp_part1`
- `Papers.arxiv_2112_08102.gaussian30_drfitSymmOneDimExp_part2`

## Source correspondence

- Section 4, Proposition 4 (`\label{prop:uniqueness}`,
  `main.tex:385-387`) and the Gaussian example list
  (`main.tex:478`): explicit `N(30, 1)` model and bounds.

## Formalization Notes

- Shows `drfitSymmOneDimExp` exceeds its value at `s = 30` for all `b ∈ (0, 1)`, refuting
  `Proposition 4` (`\label{prop:uniqueness}`, `main.tex:385-387`); see
  `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_08102

section OneDimGaussianSetup

/-- Clean positive-class measure `N(30, 1)` realized via `withDensity`. -/
noncomputable def ceμ₁s : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 30 1 x))

/-- Clean negative-class measure `N(-30, 1)` realized via reflected density. -/
noncomputable def ceμ₀s : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 30 1 (-x)))

/-- Noisy positive-class measure `(49/50) N(30, 1) + (1/50) N(-30, 1)`. -/
noncomputable def ceμ₁ : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal
    ((1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 x + (1 / 50 : ℝ) * gaussianPDFReal 30 1 (-x)))

/-- Noisy negative-class measure `(49/50) N(-30, 1) + (1/50) N(30, 1)`. -/
noncomputable def ceμ₀ : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal
    ((1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 (-x) + (1 / 50 : ℝ) * gaussianPDFReal 30 1 (- -x)))

/-- Marginal covariate mixture `(1/2) N(30, 1) + (1/2) N(-30, 1)`. -/
noncomputable def ceμX : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • ceμ₁s + ENNReal.ofReal (1 / 2) • ceμ₀s

/-- Definitional expansion of `ceμ₁s`. -/
theorem ceμ₁s_def :
    ceμ₁s = volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 30 1 x)) := by rfl

/-- Definitional expansion of `ceμ₀s`. -/
theorem ceμ₀s_def :
    ceμ₀s = volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 30 1 (-x))) := by rfl

/-- Definitional expansion of `ceμ₁`. -/
theorem ceμ₁_def :
    ceμ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal
      ((1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 x +
        (1 / 50 : ℝ) * gaussianPDFReal 30 1 (-x))) := by rfl

/-- Definitional expansion of `ceμ₀`. -/
theorem ceμ₀_def :
    ceμ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal
      ((1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 (-x) +
        (1 / 50 : ℝ) * gaussianPDFReal 30 1 (- -x))) := by rfl

/-- Definitional expansion of `ceμX`. -/
theorem ceμX_def : ceμX = ENNReal.ofReal (1 / 2) • ceμ₁s + ENNReal.ofReal (1 / 2) • ceμ₀s := by
  rfl

private lemma gaussianPDFReal_30_1_neg (x : ℝ) :
    gaussianPDFReal 30 1 (-x) = gaussianPDFReal (-30) 1 x := by
  simp only [gaussianPDFReal_def]
  congr 2
  ring_nf

private lemma ceμ₁s_eq : ceμ₁s = gaussianReal 30 1 := by
  simpa [ceμ₁s_def, gaussianPDF_def] using (gaussianReal_of_var_ne_zero 30 one_ne_zero).symm

private lemma ceμ₀s_eq : ceμ₀s = gaussianReal (-30) 1 := by
  have h : (fun x ↦ ENNReal.ofReal (gaussianPDFReal 30 1 (-x))) = gaussianPDF (-30) 1 := by
    ext x
    rw [gaussianPDFReal_30_1_neg, gaussianPDF_def]
  rw [ceμ₀s_def, h, ← gaussianReal_of_var_ne_zero (-30) one_ne_zero]

/-- Explicit decomposition `ceμ₁ = (49/50) • N(30, 1) + (1/50) • N(-30, 1)`. -/
theorem ceμ₁_eq :
    ceμ₁ = ENNReal.ofReal (49 / 50) • gaussianReal 30 1 +
      ENNReal.ofReal (1 / 50) • gaussianReal (-30) 1 := by
  have hc1 : (1 - (1 / 50 : ℝ)) = 49 / 50 := by norm_num
  have hcongr : (fun x ↦ ENNReal.ofReal
      ((1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 x + (1 / 50 : ℝ) * gaussianPDFReal 30 1 (-x))) =
      (ENNReal.ofReal (49 / 50) • gaussianPDF 30 1) +
        (ENNReal.ofReal (1 / 50) • gaussianPDF (-30) 1) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hc1, ENNReal.ofReal_add (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _)),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      gaussianPDF_def, gaussianPDFReal_30_1_neg, gaussianPDF_def]
  have hmeas₁ : Measurable (ENNReal.ofReal (49 / 50) • gaussianPDF 30 1) :=
    (measurable_gaussianPDF 30 1).const_mul (ENNReal.ofReal (49 / 50))
  rw [ceμ₁_def, hcongr, withDensity_add_left hmeas₁,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← gaussianReal_of_var_ne_zero 30 one_ne_zero,
    ← gaussianReal_of_var_ne_zero (-30) one_ne_zero]

/-- Explicit decomposition `ceμ₀ = (1/50) • N(30, 1) + (49/50) • N(-30, 1)`. -/
theorem ceμ₀_eq :
    ceμ₀ = ENNReal.ofReal (1 / 50) • gaussianReal 30 1 +
      ENNReal.ofReal (49 / 50) • gaussianReal (-30) 1 := by
  have hc1 : (1 - (1 / 50 : ℝ)) = 49 / 50 := by norm_num
  have hcongr : (fun x ↦ ENNReal.ofReal
      ((1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 (-x) +
        (1 / 50 : ℝ) * gaussianPDFReal 30 1 (- -x))) =
      (ENNReal.ofReal (1 / 50) • gaussianPDF 30 1) +
        (ENNReal.ofReal (49 / 50) • gaussianPDF (-30) 1) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_neg]
    rw [hc1, add_comm, ENNReal.ofReal_add (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _)),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      gaussianPDF_def, gaussianPDFReal_30_1_neg, gaussianPDF_def]
  have hmeas₁ : Measurable (ENNReal.ofReal (1 / 50) • gaussianPDF 30 1) :=
    (measurable_gaussianPDF 30 1).const_mul (ENNReal.ofReal (1 / 50))
  rw [ceμ₀_def, hcongr, withDensity_add_left hmeas₁,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← gaussianReal_of_var_ne_zero 30 one_ne_zero,
    ← gaussianReal_of_var_ne_zero (-30) one_ne_zero]

/-- `ceμ₁` is a probability measure. -/
theorem ceμ₁_isProb : IsProbabilityMeasure ceμ₁ := by
  rw [ceμ₁_eq]
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- `ceμ₀` is a probability measure. -/
theorem ceμ₀_isProb : IsProbabilityMeasure ceμ₀ := by
  rw [ceμ₀_eq]
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma ceμ₀_eq_map_neg : ceμ₀ = ceμ₁.map Neg.neg := by
  rw [ceμ₀_eq, ceμ₁_eq, Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable,
    gaussianReal_map_neg, gaussianReal_map_neg, neg_neg, add_comm]

private lemma integrable_id_gaussianReal (m : ℝ) : Integrable id (gaussianReal m 1) :=
  (memLp_id_gaussianReal (μ := m) (v := 1) 1).integrable le_rfl

/-- Strict density asymmetry `gaussianPDFReal 30 1 (-x) < gaussianPDFReal 30 1 x` for `x > 0`. -/
theorem gaussianPDFReal_30_1_asym {x : ℝ} (hx : 0 < x) :
    gaussianPDFReal 30 1 (-x) < gaussianPDFReal 30 1 x := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
  exact div_lt_div_of_pos_right (by nlinarith) (by norm_num)

private lemma gaussianReal_30_1_Iio_pos : 0 < gaussianReal 30 1 (Set.Iio 0) := by
  refine pos_iff_ne_zero.mpr fun h ↦ ?_
  have hv := (gaussianReal_absolutelyContinuous' 30 one_ne_zero) h
  simp [Real.volume_Iio] at hv

private lemma gaussianReal_neg30_1_Ioi_pos : 0 < gaussianReal (-30) 1 (Set.Ioi 0) := by
  refine pos_iff_ne_zero.mpr fun h ↦ ?_
  have hv := (gaussianReal_absolutelyContinuous' (-30) one_ne_zero) h
  simp [Real.volume_Ioi] at hv

/-- All standing and symmetry assumptions of `IsSymmetricUniquenessSetting` hold for the
`N(30, 1)` Gaussian model with `q = 1/50`. -/
theorem ce_isSymmetricUniquenessSetting :
    IsSymmetricUniquenessSetting (1 / 50) (gaussianPDFReal 30 1)
      (fun x ↦ gaussianPDFReal 30 1 (-x))
      (fun x ↦ (1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 x +
        (1 / 50 : ℝ) * gaussianPDFReal 30 1 (-x))
      (fun x ↦ (1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 (-x) +
        (1 / 50 : ℝ) * gaussianPDFReal 30 1 (- -x))
      ceμ₁s ceμ₀s ceμ₁ ceμ₀ ceμX := by
  have hli := label_independent_mislabelling_satisfies_iii_iv
    (p₁s := 1 / 2) (p₀s := 1 / 2) (q₁ := 1 / 50) (q₀ := 1 / 50)
    (f₁s := gaussianPDFReal 30 1) (f₀s := fun x ↦ gaussianPDFReal 30 1 (-x))
    (μ₁s := ceμ₁s) (μ₀s := ceμ₀s) (μX := ceμX)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun x ↦ gaussianPDFReal_nonneg 30 1 x) (fun x ↦ gaussianPDFReal_nonneg 30 1 (-x))
    (measurable_gaussianPDFReal 30 1).aestronglyMeasurable
    ceμ₁s_def ceμ₀s_def
    (ceμ₁s_eq ▸ inferInstance) (ceμ₀s_eq ▸ inferInstance)
    (ceμ₁s_eq ▸ integrable_id_gaussianReal 30) (ceμ₀s_eq ▸ integrable_id_gaussianReal (-30))
    ceμX_def
    (by rw [ceμ₁s_eq, integral_id_gaussianReal]; norm_num)
    (by rw [ceμ₀s_eq, integral_id_gaussianReal]; norm_num)
    (ceμ₁s_eq ▸ gaussianReal_30_1_Iio_pos) (ceμ₀s_eq ▸ gaussianReal_neg30_1_Ioi_pos)
  have hset : IsContaminatedBinarySetting (1 / 2) (1 / 2) (1 / 2) (1 / 2)
      (gaussianPDFReal 30 1) (fun x ↦ gaussianPDFReal 30 1 (-x))
      (fun x ↦ (1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 x +
        (1 / 50 : ℝ) * gaussianPDFReal 30 1 (-x))
      (fun x ↦ (1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 (-x) +
        (1 / 50 : ℝ) * gaussianPDFReal 30 1 (- -x))
      ceμ₁s ceμ₀s ceμ₁ ceμ₀ ceμX := by
    convert hli.1 using 1
    · norm_num
    · norm_num
    · ext x; ring_nf
    · ext x; simp only [neg_neg]; ring_nf
    · rw [ceμ₁_def]; congr 1; ext x; ring_nf
    · rw [ceμ₀_def]; congr 1; ext x; simp only [neg_neg]; ring_nf
  rw [isSymmetricUniquenessSetting_def]
  exact ⟨hset, by norm_num, by norm_num, fun _ ↦ rfl, fun _ hx ↦ gaussianPDFReal_30_1_asym hx,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ŝ* = 30` is the unique global maximizer of the clean population logistic log-likelihood
for the `N(30, 1)` Gaussian model. -/
theorem ce_clean_mle_eq_30 :
    IsMaxOn (logisticPopLogLik ((1 / 2) * ∫ x, x ∂ceμ₁s - (1 / 2) * ∫ x, x ∂ceμ₀s) ceμX)
        Set.univ 30 ∧
      ∀ s : ℝ, IsMaxOn
        (logisticPopLogLik ((1 / 2) * ∫ x, x ∂ceμ₁s - (1 / 2) * ∫ x, x ∂ceμ₀s) ceμX)
        Set.univ s → s = 30 := by
  have hset := ce_isSymmetricUniquenessSetting
  rw [isSymmetricUniquenessSetting_def] at hset
  obtain ⟨hprobX, hintX, hsuppX, _, _⟩ := clean_slope_bounds_of_isContaminatedBinarySetting hset.1
  have hslope : (1 / 2 : ℝ) * ∫ x, x ∂ceμ₁s - (1 / 2) * ∫ x, x ∂ceμ₀s = 30 := by
    rw [ceμ₁s_eq, ceμ₀s_eq, integral_id_gaussianReal, integral_id_gaussianReal]
    norm_num
  rw [hslope]
  have hint_t30 : Integrable (fun x ↦ x * Real.tanh (30 * x)) (gaussianReal 30 1) :=
    integrable_mul_tanh (integrable_id_gaussianReal 30) 30
  have h30_zero : ∫ x, x * (1 - Real.tanh (30 * x)) ∂(gaussianReal 30 1) = 0 := by
    have hmap : (gaussianReal 30 1).map (fun x : ℝ ↦ 30 * x) =
        gaussianReal 900 (900 : ℝ≥0) := by
      rw [gaussianReal_map_const_mul]
      refine congrArg₂ gaussianReal (by norm_num) ?_
      ext; norm_num
    have hmul : ∫ x, 30 * (x * (1 - Real.tanh (30 * x))) ∂(gaussianReal 30 1) = 0 := by
      have hid : ∫ w, w * (1 - Real.tanh w) ∂(gaussianReal 900 (900 : ℝ≥0)) = 0 := by
        have h900 := integral_mul_exp_neg_div_exp_add_exp_neg_gaussianReal (a := 900) (by norm_num)
        have hnn : (900 : ℝ).toNNReal = (900 : ℝ≥0) := by ext; norm_num
        rw [hnn] at h900
        rw [show (fun w : ℝ ↦ w * (1 - Real.tanh w)) =
            fun w ↦ 2 * (w * (Real.exp (-w) / (Real.exp w + Real.exp (-w)))) by
          ext w; rw [Real.tanh_eq]; field_simp; ring, integral_const_mul, h900, mul_zero]
      have hae_w : AEStronglyMeasurable (fun w : ℝ ↦ w * (1 - Real.tanh w))
          (gaussianReal 900 (900 : ℝ≥0)) :=
        (continuous_id.mul (continuous_const.sub continuous_tanh)).aestronglyMeasurable
      rw [← hid, ← hmap, integral_map (by fun_prop) (by rwa [hmap])]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      ring
    rw [integral_const_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have htanh_30 : ∫ x, x * Real.tanh (30 * x) ∂(gaussianReal 30 1) = 30 := by
    have hs := integral_sub (integrable_id_gaussianReal 30) hint_t30
    have heq : (fun x : ℝ ↦ id x - x * Real.tanh (30 * x)) =
        fun x ↦ x * (1 - Real.tanh (30 * x)) := funext fun x ↦ by dsimp; ring
    rw [heq, h30_zero] at hs
    simp only [id_eq, integral_id_gaussianReal] at hs
    linarith
  have hneg_t30 : ∫ x, x * Real.tanh (30 * x) ∂(gaussianReal (-30) 1) = 30 := by
    have hae_neg : AEStronglyMeasurable (fun x : ℝ ↦ x * Real.tanh (30 * x))
        ((gaussianReal 30 1).map Neg.neg) :=
      (continuous_id.mul (continuous_tanh.comp (continuous_const.mul
        continuous_id))).aestronglyMeasurable
    rw [← gaussianReal_map_neg, integral_map measurable_neg.aemeasurable hae_neg]
    convert htanh_30 using 2 with x
    simp [Real.tanh_neg]
  have hμX_t30 : ∫ x, x * Real.tanh (30 * x) ∂ceμX = 30 := by
    rw [ceμX_def, ceμ₁s_eq, ceμ₀s_eq, integral_add_measure
      (hint_t30.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_mul_tanh (integrable_id_gaussianReal (-30)) 30).smul_measure
        ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
      smul_eq_mul, htanh_30, hneg_t30]
    ring
  have hmax : IsMaxOn (logisticPopLogLik 30 ceμX) Set.univ 30 :=
    (isMaxOn_logisticPopLogLik_iff hintX hsuppX 30 30).mpr hμX_t30
  refine ⟨hmax, fun s hs ↦ ?_⟩
  rw [isMaxOn_logisticPopLogLik_iff hintX hsuppX] at hs
  exact (strictMono_integral_mul_tanh hintX hsuppX).injective (hs.trans hμX_t30.symm)

/-- Expansion of `drfitSymmOneDimExp ceμ₁ b s` in terms of `gaussianReal 30 1`. -/
theorem drfitSymmOneDimExp_ceμ₁_eq {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    drfitSymmOneDimExp ceμ₁ b s =
      (49 / 50 : ℝ) * ∫ x, (Real.sigmoid (2 * s * x)) ^ b ∂(gaussianReal 30 1) +
        (1 / 50 : ℝ) * ∫ x, (Real.sigmoid (-2 * s * x)) ^ b ∂(gaussianReal 30 1) := by
  have hint_s : ∀ t : ℝ,
      Integrable (fun x ↦ (Real.sigmoid (2 * t * x)) ^ b) (gaussianReal 30 1) := by
    intro t
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((_root_.continuous_sigmoid.comp (by fun_prop)).rpow_const
        fun _ ↦ Or.inr hb).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)]
      exact Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hb
  have hint_neg : Integrable (fun x ↦ (Real.sigmoid (2 * s * x)) ^ b) (gaussianReal (-30) 1) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((_root_.continuous_sigmoid.comp (by fun_prop)).rpow_const
        fun _ ↦ Or.inr hb).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)]
      exact Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hb
  have hae_map : AEStronglyMeasurable (fun x : ℝ ↦ (Real.sigmoid (2 * s * x)) ^ b)
      ((gaussianReal 30 1).map Neg.neg) :=
    ((_root_.continuous_sigmoid.comp (by fun_prop)).rpow_const
      fun _ ↦ Or.inr hb).aestronglyMeasurable
  rw [drfitSymmOneDimExp_def, ceμ₁_eq,
    integral_add_measure ((hint_s s).smul_measure ENNReal.ofReal_ne_top)
      (hint_neg.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, smul_eq_mul, ← gaussianReal_map_neg,
    integral_map measurable_neg.aemeasurable hae_map]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  ring_nf

/-- Equivalence between `drfitOneDimLogObj` and `log ∘ drfitSymmOneDimExp` for `ceμ₁, ceμ₀`. -/
theorem drfitOneDimLogObj_ce_eq {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    drfitOneDimLogObj (1 / 2) (1 / 2) ceμ₁ ceμ₀ b s = Real.log (drfitSymmOneDimExp ceμ₁ b s) := by
  have hae : AEStronglyMeasurable (fun x : ℝ ↦ (Real.sigmoid (-2 * s * x)) ^ b)
      (ceμ₁.map Neg.neg) :=
    ((_root_.continuous_sigmoid.comp (by fun_prop)).rpow_const
      fun _ ↦ Or.inr hb).aestronglyMeasurable
  have hint : ∫ x, (Real.sigmoid (-2 * s * x)) ^ b ∂ceμ₀ = drfitSymmOneDimExp ceμ₁ b s := by
    rw [ceμ₀_eq_map_neg, integral_map measurable_neg.aemeasurable hae, drfitSymmOneDimExp_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring_nf
  rw [drfitOneDimLogObj_def, hint, ← drfitSymmOneDimExp_def]
  ring

/-- Strict positivity of `drfitSymmOneDimExp ceμ₁ b s` for `b ≥ 0`. -/
theorem drfitSymmOneDimExp_ceμ₁_pos {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    0 < drfitSymmOneDimExp ceμ₁ b s := by
  have := ceμ₁_isProb
  rw [drfitSymmOneDimExp_def]
  have hint : Integrable (fun x ↦ (Real.sigmoid (2 * s * x)) ^ b) ceμ₁ :=
    (integrable_const (1 : ℝ)).mono'
      (((_root_.continuous_sigmoid.comp (by fun_prop)).rpow_const
        fun _ ↦ Or.inr hb).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)]
        exact Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hb)
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.sigmoid_nonneg _) _) ?_
  intro hz
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (Real.sigmoid_nonneg _) _)
    hint).mp hz.symm
  obtain ⟨x, hx⟩ := hae.exists
  exact (Real.rpow_pos_of_pos (Real.sigmoid_pos _) _).ne' hx

end OneDimGaussianSetup

section PartOneBounds

private lemma rpow_neg_sub_le_mul_sub {u v b : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hb : 0 ≤ b) :
    (1 + u) ^ (-b) - (1 + v) ^ (-b) ≤ b * (v - u) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  let f : ℝ → ℝ := fun t ↦ (1 + t) ^ (-b)
  have hcont : ContinuousOn f (Set.Icc u v) := fun t ht ↦
    (((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by linarith [ht.1] : 1 + t ≠ 0))).continuousWithinAt)
  have hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt f (-b * (1 + t) ^ (-b - 1)) t := fun t ht ↦ by
    have h1 := ((hasDerivAt_id t).const_add 1).rpow_const (p := -b)
      (Or.inl (by linarith [ht.1] : 1 + t ≠ 0))
    refine h1.congr_deriv ?_
    dsimp only [id_eq]; ring
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hderiv
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
  have hc1 : 1 ≤ 1 + c := by linarith [hc.1]
  have hpow : (1 + c) ^ (-b - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith)
  have hsub : f u - f v = b * (1 + c) ^ (-b - 1) * (v - u) := by linarith
  rw [show (1 + u) ^ (-b) - (1 + v) ^ (-b) = f u - f v from rfl, hsub]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb hpow) (sub_nonneg.mpr huv)

private lemma sigmoid_two_mul_rpow_eq (u b : ℝ) :
    (Real.sigmoid u) ^ b = (1 + Real.exp (-u)) ^ (-b) := by
  rw [Real.sigmoid_def, Real.rpow_neg (by positivity), Real.rpow_def_of_pos (by positivity),
    Real.log_inv, neg_mul, Real.exp_neg, ← Real.rpow_def_of_pos (by positivity)]

private lemma gaussianReal_30_1_Iio_zero_le :
    (gaussianReal 30 1).real (Set.Iio 0) ≤ Real.exp (-450) := by
  have hint : Integrable (fun x ↦ Real.exp (-30 * x)) (gaussianReal 30 1) :=
    integrable_exp_mul_gaussianReal (-30)
  have hmgf : ∫ x, Real.exp (-30 * x) ∂(gaussianReal 30 1) = Real.exp (-450) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 30) (v := 1)) (-30)
    rw [mgf] at h
    exact (integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only)).trans
      (h.trans (congrArg Real.exp (by norm_num)))
  have hmeas : (gaussianReal 30 1).real (Set.Iio 0) =
      ∫ _ in Set.Iio (0 : ℝ), (1 : ℝ) ∂(gaussianReal 30 1) := by
    simp [Measure.real]
  rw [hmeas, ← hmgf]
  refine (setIntegral_mono_on integrableOn_const hint.integrableOn measurableSet_Iio
    fun x hx ↦ ?_).trans (setIntegral_le_integral hint (Eventually.of_forall fun _ ↦
      (Real.exp_pos _).le))
  exact Real.one_le_exp (by linarith [hx.out])

private lemma gaussianReal_30_1_exp_neg3_le :
    ∫ x in Set.Ici (0 : ℝ), Real.exp (-3 * x) ∂(gaussianReal 30 1) ≤ Real.exp (-85.5) := by
  have hint : Integrable (fun x ↦ Real.exp (-3 * x)) (gaussianReal 30 1) :=
    integrable_exp_mul_gaussianReal (-3)
  have hmgf : ∫ x, Real.exp (-3 * x) ∂(gaussianReal 30 1) = Real.exp (-85.5) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 30) (v := 1)) (-3)
    rw [mgf] at h
    exact (integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only)).trans
      (h.trans (congrArg Real.exp (by norm_num)))
  rw [← hmgf]
  exact setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma gaussianReal_30_1_Icc_28_29_ge :
    (1 / 3 : ℝ) * Real.exp (-2) ≤ (gaussianReal 30 1).real (Set.Icc 28 29) := by
  rw [Measure.real, gaussianReal_apply_eq_integral 30 one_ne_zero (Set.Icc 28 29),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      gaussianPDFReal_nonneg _ _ _)]
  have hpi : √(2 * π * (1 : ℝ≥0)) < 3 := by
    have h2pi : 2 * π * (1 : ℝ≥0) < 9 := by
      norm_num
      linarith [Real.pi_lt_four]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num at h2pi ⊢; exact h2pi)
  have hconst : (1 / 3 : ℝ) * Real.exp (-2) ≤ (√(2 * π * (1 : ℝ≥0)))⁻¹ * Real.exp (-2) :=
    mul_le_mul_of_nonneg_right (by rw [one_div]; exact inv_anti₀ (by positivity) hpi.le)
      (Real.exp_pos _).le
  refine hconst.trans ?_
  have hint_const : ∫ _ in Set.Icc (28 : ℝ) 29, (√(2 * π * (1 : ℝ≥0)))⁻¹ * Real.exp (-2) =
      (√(2 * π * (1 : ℝ≥0)))⁻¹ * Real.exp (-2) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (28 : ℝ) ≤ 29), smul_eq_mul]
    norm_num
  rw [← hint_const]
  refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (integrable_gaussianPDFReal 30 1).integrableOn measurableSet_Icc fun x hx ↦ ?_
  rw [gaussianPDFReal_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : (x - 30) ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
  norm_num
  linarith

private lemma part1_integrable_sigmoid (s b : ℝ) (hb : 0 ≤ b) :
    Integrable (fun x ↦ (Real.sigmoid (s * x)) ^ b) (gaussianReal 30 1) :=
  (integrable_const (1 : ℝ)).mono'
    (((_root_.continuous_sigmoid.comp (by fun_prop)).rpow_const
      fun _ ↦ Or.inr hb).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)]
      exact Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hb)

private lemma two_rpow_neg_17_20_lt : (2 : ℝ) ^ (-(17 / 20 : ℝ)) < 5 / 9 := by
  rw [Real.rpow_neg zero_le_two]
  have hpow : (9 / 5 : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (17 : ℕ) := by norm_num
  have h1 : ((9 / 5 : ℝ) ^ (20 : ℝ)) < ((2 : ℝ) ^ (17 / 20 : ℝ)) ^ (20 : ℝ) := by
    rw [← Real.rpow_mul zero_le_two, show (17 / 20 : ℝ) * 20 = 17 by norm_num]
    simpa [Real.rpow_natCast] using hpow
  have hbase : (9 / 5 : ℝ) < (2 : ℝ) ^ (17 / 20 : ℝ) :=
    (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 20)).mp h1
  simpa [inv_div] using inv_strictAnti₀ (by positivity : (0 : ℝ) < 9 / 5) hbase

private lemma part1_numerical_margin :
    (49 / 50 : ℝ) * Real.exp (-85.5) + (1 / 50 : ℝ) * Real.exp (-450) <
      (1 / 50 : ℝ) * ((1 / 3 : ℝ) * Real.exp (-2)) *
        ((Real.log 2 / 4 : ℝ) * Real.exp (-(1479 / 20 : ℝ))) := by
  have hexp_ord : Real.exp (-450 : ℝ) ≤ Real.exp (-85.5) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hleft : (49 / 50 : ℝ) * Real.exp (-85.5) + (1 / 50 : ℝ) * Real.exp (-450) ≤
      Real.exp (-85.5) := by linarith
  have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hexp9 : (7000 : ℝ) < Real.exp (9 : ℝ) := by
    have h9 : (2.7 : ℝ) ^ (9 : ℕ) < (Real.exp 1) ^ (9 : ℕ) :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h9
    norm_num at h9
    linarith
  have hexp_diff : (7000 : ℝ) < Real.exp (-(1479 / 20 : ℝ) - 2 + 85.5) :=
    lt_of_lt_of_le hexp9 (Real.exp_le_exp.mpr (by norm_num))
  have hrhs_fac : (1 / 50 : ℝ) * ((1 / 3 : ℝ) * Real.exp (-2)) *
      ((Real.log 2 / 4 : ℝ) * Real.exp (-(1479 / 20 : ℝ))) =
      ((Real.log 2 / 600 : ℝ) * Real.exp (-(1479 / 20 : ℝ) - 2 + 85.5)) * Real.exp (-85.5) := by
    rw [show (1 / 50 : ℝ) * ((1 / 3 : ℝ) * Real.exp (-2)) *
        ((Real.log 2 / 4 : ℝ) * Real.exp (-(1479 / 20 : ℝ))) =
        (Real.log 2 / 600 : ℝ) * (Real.exp (-2) * Real.exp (-(1479 / 20 : ℝ))) by ring,
      ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hrhs_fac]
  refine lt_of_le_of_lt hleft ?_
  have hcoef : (1 : ℝ) < (Real.log 2 / 600 : ℝ) * Real.exp (-(1479 / 20 : ℝ) - 2 + 85.5) := by
    nlinarith
  nlinarith [Real.exp_pos (-85.5 : ℝ)]

/-- **Part 1 of the Gaussian counterexample**: for every `b ∈ (0, 17/20]`,
`drfitSymmOneDimExp ceμ₁ b (3/2) > drfitSymmOneDimExp ceμ₁ b 30`. -/
theorem gaussian30_drfitSymmOneDimExp_part1 {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 17 / 20) :
    drfitSymmOneDimExp ceμ₁ b 30 < drfitSymmOneDimExp ceμ₁ b (3 / 2) := by
  let Z := gaussianReal 30 1
  let Δp : ℝ → ℝ := fun x ↦ (Real.sigmoid (3 * x)) ^ b - (Real.sigmoid (60 * x)) ^ b
  let Δq : ℝ → ℝ := fun x ↦ (Real.sigmoid (-3 * x)) ^ b - (Real.sigmoid (-60 * x)) ^ b
  have hint_p : Integrable Δp Z :=
    (part1_integrable_sigmoid 3 b hb0.le).sub (part1_integrable_sigmoid 60 b hb0.le)
  have hint_q : Integrable Δq Z :=
    (part1_integrable_sigmoid (-3) b hb0.le).sub (part1_integrable_sigmoid (-60) b hb0.le)
  have hdiff_eq : drfitSymmOneDimExp ceμ₁ b (3 / 2) - drfitSymmOneDimExp ceμ₁ b 30 =
      (49 / 50 : ℝ) * ∫ x, Δp x ∂Z + (1 / 50 : ℝ) * ∫ x, Δq x ∂Z := by
    rw [drfitSymmOneDimExp_ceμ₁_eq hb0.le (3 / 2), drfitSymmOneDimExp_ceμ₁_eq hb0.le 30]
    simp only [show 2 * (3 / 2 : ℝ) = 3 by norm_num, show 2 * (30 : ℝ) = 60 by norm_num,
      show -2 * (3 / 2 : ℝ) = -3 by norm_num, show -2 * (30 : ℝ) = -60 by norm_num]
    rw [integral_sub (part1_integrable_sigmoid 3 b hb0.le) (part1_integrable_sigmoid 60 b hb0.le),
      integral_sub (part1_integrable_sigmoid (-3) b hb0.le)
        (part1_integrable_sigmoid (-60) b hb0.le)]
    ring
  have hΔp_neg : ∀ x ∈ Set.Iio (0 : ℝ), 0 ≤ Δp x := fun x hx ↦ by
    have hx' : x < 0 := hx
    exact sub_nonneg.mpr (Real.rpow_le_rpow (Real.sigmoid_nonneg _)
      (Real.sigmoid_le (by linarith)) hb0.le)
  have hΔp_pos : ∀ x ∈ Set.Ici (0 : ℝ), -b * Real.exp (-3 * x) ≤ Δp x := fun x hx ↦ by
    have hx' : 0 ≤ x := hx
    simp only [Δp, sigmoid_two_mul_rpow_eq, show -(3 * x) = -3 * x by ring,
      show -(60 * x) = -60 * x by ring]
    have hle : Real.exp (-60 * x) ≤ Real.exp (-3 * x) := Real.exp_le_exp.mpr (by linarith)
    have hbound := rpow_neg_sub_le_mul_sub (Real.exp_pos _).le hle hb0.le
    have hdiff : Real.exp (-3 * x) - Real.exp (-60 * x) ≤ Real.exp (-3 * x) := by
      linarith [Real.exp_pos (-60 * x)]
    have hbmul : b * (Real.exp (-3 * x) - Real.exp (-60 * x)) ≤ b * Real.exp (-3 * x) :=
      mul_le_mul_of_nonneg_left hdiff hb0.le
    linarith
  have hΔq_neg : ∀ x ∈ Set.Iio (0 : ℝ), -b ≤ Δq x := fun x hx ↦ by
    have hx' : x < 0 := hx
    simp only [Δq, sigmoid_two_mul_rpow_eq, show -(-3 * x) = 3 * x by ring,
      show -(-60 * x) = 60 * x by ring]
    have hle : Real.exp (60 * x) ≤ Real.exp (3 * x) := Real.exp_le_exp.mpr (by linarith)
    have hbound := rpow_neg_sub_le_mul_sub (Real.exp_pos _).le hle hb0.le
    have hdiff : Real.exp (3 * x) - Real.exp (60 * x) ≤ 1 := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : 3 * x ≤ 0), Real.exp_pos (60 * x)]
    have hbmul : b * (Real.exp (3 * x) - Real.exp (60 * x)) ≤ b := by
      simpa using mul_le_mul_of_nonneg_left hdiff hb0.le
    linarith
  have hΔq_pos_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ Δq x := fun x hx ↦ by
    have hx' : 0 ≤ x := hx
    exact sub_nonneg.mpr (Real.rpow_le_rpow (Real.sigmoid_nonneg _)
      (Real.sigmoid_le (by linarith)) hb0.le)
  have hΔq_Icc : ∀ x ∈ Set.Icc (28 : ℝ) 29,
      b * (Real.log 2 / 4) * Real.exp (-(1479 / 20 : ℝ)) ≤ Δq x := fun x hx ↦ by
    simp only [Δq, sigmoid_two_mul_rpow_eq, show -(-3 * x) = 3 * x by ring,
      show -(-60 * x) = 60 * x by ring]
    have hexp_ge4 : (4 : ℝ) ≤ Real.exp (57 * x) := by
      have h16 : (4 : ℝ) ≤ Real.exp 4 := by
        have h := Real.add_one_le_exp (4 : ℝ); linarith
      exact h16.trans (Real.exp_le_exp.mpr (by linarith [hx.1]))
    have h3pos : (1 : ℝ) ≤ Real.exp (3 * x) := Real.one_le_exp (by linarith [hx.1])
    have hratio : 2 * (1 + Real.exp (3 * x)) ≤ 1 + Real.exp (60 * x) := by
      have hmul : 4 * Real.exp (3 * x) ≤ Real.exp (60 * x) := by
        rw [show (60 * x : ℝ) = 57 * x + 3 * x by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hexp_ge4 (Real.exp_pos _).le
      linarith
    have h60_le : (1 + Real.exp (60 * x)) ^ (-b) ≤
        (2 : ℝ) ^ (-b) * (1 + Real.exp (3 * x)) ^ (-b) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hratio (by linarith : -b ≤ 0)
      rwa [Real.mul_rpow (by norm_num) (by positivity)] at h1
    have hstep1 : (1 + Real.exp (3 * x)) ^ (-b) - (1 + Real.exp (60 * x)) ^ (-b) ≥
        (1 + Real.exp (3 * x)) ^ (-b) * (1 - (2 : ℝ) ^ (-b)) := by linarith
    have h2b_lb : (2 : ℝ) ^ (-b) ≥ (2 : ℝ) ^ (-(17 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h1m2 : b * Real.log 2 * (2 : ℝ) ^ (-(17 / 20 : ℝ)) ≤ 1 - (2 : ℝ) ^ (-b) := by
      have hdef : (2 : ℝ) ^ (-b) = Real.exp (-(b * Real.log 2)) := by
        rw [Real.rpow_def_of_pos zero_lt_two]; ring_nf
      have hadd := Real.add_one_le_exp (b * Real.log 2)
      have hm :
          1 - Real.exp (-(b * Real.log 2)) ≥ b * Real.log 2 * Real.exp (-(b * Real.log 2)) := by
        have hm2 := mul_le_mul_of_nonneg_right hadd (Real.exp_pos (-(b * Real.log 2))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm2
        linarith
      have hb_log_pos : 0 ≤ b * Real.log 2 := mul_nonneg hb0.le (Real.log_nonneg one_le_two)
      nlinarith [hm, hdef, h2b_lb]
    have h3x_ub : 1 + Real.exp (3 * x) ≤ 2 * Real.exp 87 := by
      have h3 : Real.exp (3 * x) ≤ Real.exp 87 := Real.exp_le_exp.mpr (by linarith [hx.2])
      have h1_87 : (1 : ℝ) ≤ Real.exp 87 := Real.one_le_exp (by norm_num)
      linarith
    have hterm1 : (2 : ℝ) ^ (-(17 / 20 : ℝ)) * Real.exp (-(1479 / 20 : ℝ)) ≤
        (1 + Real.exp (3 * x)) ^ (-b) := by
      have hA : (2 * Real.exp 87) ^ (-(17 / 20 : ℝ)) ≤ (2 * Real.exp 87) ^ (-b) :=
        Real.rpow_le_rpow_of_exponent_le
          (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 87)]) (by linarith)
      have hB : (2 * Real.exp 87) ^ (-b) ≤ (1 + Real.exp (3 * x)) ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h3x_ub (by linarith)
      have hC : (2 * Real.exp 87) ^ (-(17 / 20 : ℝ)) =
          (2 : ℝ) ^ (-(17 / 20 : ℝ)) * Real.exp (-(1479 / 20 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2; norm_num
      linarith
    have h2_quarter : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(17 / 20 : ℝ)) * (2 : ℝ) ^ (-(17 / 20 : ℝ)) := by
      rw [← Real.rpow_add zero_lt_two]
      have hq : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
      rw [hq]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have hnonneg1 : 0 ≤ b * Real.log 2 * (2 : ℝ) ^ (-(17 / 20 : ℝ)) :=
      mul_nonneg (mul_nonneg hb0.le (Real.log_nonneg one_le_two)) (Real.rpow_nonneg zero_le_two _)
    calc
      b * (Real.log 2 / 4) * Real.exp (-(1479 / 20 : ℝ))
        = (b * Real.log 2 * (1 / 4 : ℝ)) * Real.exp (-(1479 / 20 : ℝ)) := by ring
      _ ≤ (b * Real.log 2 * ((2 : ℝ) ^ (-(17 / 20 : ℝ)) * (2 : ℝ) ^ (-(17 / 20 : ℝ)))) *
          Real.exp (-(1479 / 20 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2_quarter (mul_nonneg hb0.le (Real.log_nonneg one_le_two)))
          (Real.exp_pos _).le
      _ = ((2 : ℝ) ^ (-(17 / 20 : ℝ)) * Real.exp (-(1479 / 20 : ℝ))) *
          (b * Real.log 2 * (2 : ℝ) ^ (-(17 / 20 : ℝ))) := by ring
      _ ≤ (1 + Real.exp (3 * x)) ^ (-b) * (1 - (2 : ℝ) ^ (-b)) := by
        exact mul_le_mul hterm1 h1m2 hnonneg1 (Real.rpow_nonneg (by positivity) _)
      _ ≤ (1 + Real.exp (3 * x)) ^ (-b) - (1 + Real.exp (60 * x)) ^ (-b) := hstep1
  have hp_split : ∫ x, Δp x ∂Z =
      (∫ x in Set.Iio (0 : ℝ), Δp x ∂Z) + ∫ x in Set.Ici (0 : ℝ), Δp x ∂Z := by
    rw [← setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici
      hint_p.integrableOn hint_p.integrableOn, Iio_union_Ici, Measure.restrict_univ]
  have hq_split : ∫ x, Δq x ∂Z =
      (∫ x in Set.Iio (0 : ℝ), Δq x ∂Z) + ∫ x in Set.Ici (0 : ℝ), Δq x ∂Z := by
    rw [← setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici
      hint_q.integrableOn hint_q.integrableOn, Iio_union_Ici, Measure.restrict_univ]
  have hp_lo : 0 ≤ ∫ x in Set.Iio (0 : ℝ), Δp x ∂Z :=
    setIntegral_nonneg measurableSet_Iio hΔp_neg
  have hp_hi : -b * Real.exp (-85.5) ≤ ∫ x in Set.Ici (0 : ℝ), Δp x ∂Z := by
    have hint_e : IntegrableOn (fun x ↦ -b * Real.exp (-3 * x)) (Set.Ici 0) Z :=
      ((integrable_exp_mul_gaussianReal (-3) (μ := 30) (v := 1)).const_mul (-b)).integrableOn
    have hle := setIntegral_mono_on hint_e hint_p.integrableOn measurableSet_Ici hΔp_pos
    rw [integral_const_mul] at hle
    have hmul : -b * Real.exp (-85.5) ≤ -b * ∫ x in Set.Ici (0 : ℝ), Real.exp (-3 * x) ∂Z := by
      nlinarith [gaussianReal_30_1_exp_neg3_le]
    exact hmul.trans hle
  have hq_lo : -b * Real.exp (-450) ≤ ∫ x in Set.Iio (0 : ℝ), Δq x ∂Z := by
    have hle := setIntegral_mono_on integrableOn_const hint_q.integrableOn measurableSet_Iio hΔq_neg
    simp only [setIntegral_const, smul_eq_mul] at hle
    have hmul : -b * Real.exp (-450) ≤ Z.real (Set.Iio 0) * (-b) := by
      nlinarith [gaussianReal_30_1_Iio_zero_le]
    exact hmul.trans hle
  have hq_hi : ((1 / 3 : ℝ) * Real.exp (-2)) * (b * (Real.log 2 / 4) * Real.exp (-(1479 / 20))) ≤
      ∫ x in Set.Ici (0 : ℝ), Δq x ∂Z := by
    have h1 := setIntegral_mono_set hint_q.integrableOn
      ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall hΔq_pos_nn))
      (MeasureTheory.ae_subset.mpr (by
        rw [Set.sdiff_eq_empty.mpr
          (fun x (hx : x ∈ Set.Icc (28 : ℝ) 29) ↦ show (0 : ℝ) ≤ x by linarith [hx.1]),
          measure_empty]))
    have h2 := setIntegral_mono_on integrableOn_const hint_q.integrableOn measurableSet_Icc hΔq_Icc
    simp only [setIntegral_const, smul_eq_mul] at h2
    have hmul : ((1 / 3 : ℝ) * Real.exp (-2)) * (b * (Real.log 2 / 4) * Real.exp (-(1479 / 20))) ≤
        Z.real (Set.Icc 28 29) * (b * (Real.log 2 / 4) * Real.exp (-(1479 / 20))) := by
      refine mul_le_mul_of_nonneg_right gaussianReal_30_1_Icc_28_29_ge ?_
      exact mul_nonneg (mul_nonneg hb0.le (div_nonneg (Real.log_nonneg one_le_two) (by norm_num)))
        (Real.exp_pos _).le
    exact hmul.trans (h2.trans h1)
  have hcomb : 0 < drfitSymmOneDimExp ceμ₁ b (3 / 2) - drfitSymmOneDimExp ceμ₁ b 30 := by
    rw [hdiff_eq, hp_split, hq_split]
    have hlow : b * ((1 / 50 : ℝ) * ((1 / 3 : ℝ) * Real.exp (-2)) *
        ((Real.log 2 / 4 : ℝ) * Real.exp (-(1479 / 20))) -
        ((49 / 50 : ℝ) * Real.exp (-85.5) + (1 / 50 : ℝ) * Real.exp (-450))) ≤
        (49 / 50 : ℝ) * ((∫ x in Set.Iio (0 : ℝ), Δp x ∂Z) +
          ∫ x in Set.Ici (0 : ℝ), Δp x ∂Z) +
        (1 / 50 : ℝ) * ((∫ x in Set.Iio (0 : ℝ), Δq x ∂Z) +
          ∫ x in Set.Ici (0 : ℝ), Δq x ∂Z) := by
      linarith
    have hmarg : 0 < b * ((1 / 50 : ℝ) * ((1 / 3 : ℝ) * Real.exp (-2)) *
        ((Real.log 2 / 4 : ℝ) * Real.exp (-(1479 / 20))) -
        ((49 / 50 : ℝ) * Real.exp (-85.5) + (1 / 50 : ℝ) * Real.exp (-450))) :=
      mul_pos hb0 (sub_pos.mpr part1_numerical_margin)
    exact lt_of_lt_of_le hmarg hlow
  exact sub_pos.mp hcomb

end PartOneBounds

section PartTwoBounds

private noncomputable def ceEInf : ℝ :=
  ∫ x, (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x ∂ceμ₁

private lemma drfitSymmOneDimExp_antitoneOn (s : ℝ) :
    AntitoneOn (fun b ↦ drfitSymmOneDimExp ceμ₁ b s) (Set.Ici 0) := by
  intro b₁ hb₁ b₂ hb₂ hb₁₂
  have := ceμ₁_isProb
  simp only [drfitSymmOneDimExp_def]
  have hint : ∀ b ≥ (0 : ℝ), Integrable (fun x ↦ (Real.sigmoid (2 * s * x)) ^ b) ceμ₁ :=
    fun b hb ↦ (integrable_const (1 : ℝ)).mono'
      (((_root_.continuous_sigmoid.comp (by fun_prop)).rpow_const
        fun _ ↦ Or.inr hb).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)]
        exact Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hb)
  refine integral_mono (hint b₂ hb₂) (hint b₁ hb₁) fun x ↦ ?_
  exact Real.rpow_le_rpow_of_exponent_ge (Real.sigmoid_pos _) (Real.sigmoid_lt_one _).le hb₁₂

private lemma ceμ₁_singleton_zero : ceμ₁ {0} = 0 := by
  rw [ceμ₁_eq, add_apply, smul_apply, smul_apply,
    (nullSingletonClass_gaussianReal (μ := 30) (v := 1) one_ne_zero).measure_singleton 0,
    (nullSingletonClass_gaussianReal (μ := -30) (v := 1) one_ne_zero).measure_singleton 0]
  simp

private lemma tendsto_drfitSymmOneDimExp_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (drfitSymmOneDimExp ceμ₁ b) atTop (𝓝 ceEInf) := by
  have := ceμ₁_isProb
  simp only [ceEInf]
  rw [show drfitSymmOneDimExp ceμ₁ b = fun s ↦ ∫ x, (Real.sigmoid (2 * s * x)) ^ b ∂ceμ₁ from
    funext (drfitSymmOneDimExp_def ceμ₁ b)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun s ↦ ((_root_.continuous_sigmoid.comp
      (continuous_const.mul continuous_id)).rpow_const fun _ ↦ Or.inr hb.le).aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)]
      exact Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hb.le)
    (integrable_const 1) ?_
  have hne0 : ∀ᵐ x ∂ceμ₁, x ≠ (0 : ℝ) := ae_iff.mpr (by simpa using ceμ₁_singleton_zero)
  filter_upwards [hne0] with x hx
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have hsig : Tendsto (fun s : ℝ ↦ Real.sigmoid (2 * s * x)) atTop (𝓝 0) :=
      Real.tendsto_sigmoid_atBot.comp
        ((tendsto_id.const_mul_atTop two_pos).atTop_mul_const_of_neg hx_neg)
    have hrpow : Tendsto (fun s ↦ (Real.sigmoid (2 * s * x)) ^ b) atTop (𝓝 ((0 : ℝ) ^ b)) :=
      ((Real.continuous_rpow_const hb.le).continuousAt.tendsto).comp hsig
    rw [Real.zero_rpow hb.ne'] at hrpow
    rw [Set.indicator_of_notMem (not_lt.mpr hx_neg.le)]
    exact hrpow
  · have hsig : Tendsto (fun s ↦ Real.sigmoid (2 * s * x)) atTop (𝓝 1) :=
      Real.tendsto_sigmoid_atTop.comp
        ((tendsto_id.const_mul_atTop two_pos).atTop_mul_const hx_pos)
    have hrpow : Tendsto (fun s ↦ (Real.sigmoid (2 * s * x)) ^ b) atTop (𝓝 ((1 : ℝ) ^ b)) :=
      ((Real.continuous_rpow_const hb.le).continuousAt.tendsto).comp hsig
    rw [Real.one_rpow] at hrpow
    rw [Set.indicator_of_mem hx_pos]
    exact hrpow

private lemma rpow_neg_sub_one_le_secant {u b : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hb : 0 ≤ b) :
    (1 + u) ^ (-b) - 1 ≤ ((2 : ℝ) ^ (-b) - 1) * u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu0'
  · simp
  rcases eq_or_lt_of_le hu1 with rfl | hu1'
  · norm_num
  let f : ℝ → ℝ := fun t ↦ (1 + t) ^ (-b)
  have hcont : ContinuousOn f (Set.Icc 0 1) := fun t ht ↦
    ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by linarith [ht.1] : 1 + t ≠ 0))).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo 0 1, HasDerivAt f (-b * (1 + t) ^ (-b - 1)) t := fun t ht ↦ by
    have h1 := ((hasDerivAt_id t).const_add 1).rpow_const (p := -b)
      (Or.inl (by linarith [ht.1] : 1 + t ≠ 0))
    refine h1.congr_deriv ?_
    dsimp only [id_eq]; ring
  obtain ⟨c₁, hc₁, hmv₁⟩ := exists_hasDerivAt_eq_slope f _ hu0'
    (hcont.mono (Set.Icc_subset_Icc_right hu1))
    (fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans hu1'⟩)
  obtain ⟨c₂, hc₂, hmv₂⟩ := exists_hasDerivAt_eq_slope f _ hu1'
    (hcont.mono (Set.Icc_subset_Icc_left hu0))
    (fun t ht ↦ hderiv t ⟨hu0'.trans ht.1, ht.2⟩)
  have hc12 : c₁ ≤ c₂ := (hc₁.2.trans hc₂.1).le
  have hpow_le : (1 + c₂) ^ (-b - 1) ≤ (1 + c₁) ^ (-b - 1) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [hc₁.1]) (by linarith) (by linarith)
  have hslope_le : (f u - f 0) / (u - 0) ≤ (f 1 - f u) / (1 - u) := by
    rw [← hmv₁, ← hmv₂]
    nlinarith
  have hmul : (f u - f 0) * (1 - u) ≤ (f 1 - f u) * u := by
    rw [sub_zero] at hslope_le
    have hpos : 0 < u * (1 - u) := mul_pos hu0' (sub_pos.mpr hu1')
    have h := mul_le_mul_of_nonneg_right hslope_le hpos.le
    rw [show (f u - f 0) / u * (u * (1 - u)) = (f u - f 0) * (1 - u) by field_simp [hu0'.ne'],
      show (f 1 - f u) / (1 - u) * (u * (1 - u)) = (f 1 - f u) * u by
        field_simp [(sub_pos.mpr hu1').ne']] at h
    exact h
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = (2 : ℝ) ^ (-b) := by norm_num [f]
  rw [hf0, hf1] at hmul
  linarith

private lemma integral_piecewise_exp_Ioi {c k₁ k₂ r₁ r₂ : ℝ} (hc : 0 ≤ c)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ < 0) :
    IntegrableOn (fun w : ℝ ↦ if w ≤ c then k₁ * Real.exp (r₁ * w) else k₂ * Real.exp (r₂ * w))
        (Set.Ioi 0) ∧
      ∫ w in Set.Ioi (0 : ℝ),
          (if w ≤ c then k₁ * Real.exp (r₁ * w) else k₂ * Real.exp (r₂ * w)) =
        k₁ * ((Real.exp (r₁ * c) - 1) / r₁) + k₂ * (-Real.exp (r₂ * c) / r₂) := by
  let g : ℝ → ℝ := fun w ↦ if w ≤ c then k₁ * Real.exp (r₁ * w) else k₂ * Real.exp (r₂ * w)
  have hsplit_set : Set.Ioc (0 : ℝ) c ∪ Set.Ioi c = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h2) <;> linarith
    · intro h0
      rcases le_or_gt x c with hx | hx
      · exact Or.inl ⟨h0, hx⟩
      · exact Or.inr hx
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) c) (Set.Ioi c) := Set.Ioc_disjoint_Ioi le_rfl
  have hint1 : IntegrableOn g (Set.Ioc 0 c) := by
    have hcont : ContinuousOn (fun w : ℝ ↦ k₁ * Real.exp (r₁ * w)) (Set.Icc 0 c) :=
      (continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).continuousOn
    refine (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun w hw ↦ ?_) measurableSet_Ioc
    simp [g, hw.2]
  have hint2 : IntegrableOn g (Set.Ioi c) := by
    have hbase : IntegrableOn (fun w : ℝ ↦ k₂ * Real.exp (r₂ * w)) (Set.Ioi c) :=
      (integrableOn_exp_mul_Ioi hr₂ c).const_mul k₂
    refine hbase.congr_fun (fun w hw ↦ ?_) measurableSet_Ioi
    simp [g, not_le.mpr hw]
  have hint_all : IntegrableOn g (Set.Ioi 0) := by
    rw [← hsplit_set]
    exact hint1.union hint2
  refine ⟨hint_all, ?_⟩
  have h1 : ∫ w in Set.Ioc (0 : ℝ) c, g w = k₁ * ((Real.exp (r₁ * c) - 1) / r₁) := by
    calc
      ∫ w in Set.Ioc (0 : ℝ) c, g w
        = ∫ w in Set.Ioc (0 : ℝ) c, k₁ * Real.exp (r₁ * w) :=
          setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ by simp [g, hw.2]
      _ = ∫ w in (0 : ℝ)..c, k₁ * Real.exp (r₁ * w) :=
          (intervalIntegral.integral_of_le hc).symm
      _ = k₁ * ∫ w in (0 : ℝ)..c, Real.exp (r₁ * w) := intervalIntegral.integral_const_mul _ _
      _ = k₁ * ((Real.exp (r₁ * c) - 1) / r₁) := by
          rw [TauCeti.integral_exp_mul hr₁, mul_zero, Real.exp_zero]
  have h2 : ∫ w in Set.Ioi c, g w = k₂ * (-Real.exp (r₂ * c) / r₂) := by
    calc
      ∫ w in Set.Ioi c, g w
        = ∫ w in Set.Ioi c, k₂ * Real.exp (r₂ * w) :=
          setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by simp [g, not_le.mpr hw]
      _ = k₂ * ∫ w in Set.Ioi c, Real.exp (r₂ * w) := integral_const_mul _ _
      _ = k₂ * (-Real.exp (r₂ * c) / r₂) := by rw [integral_exp_mul_Ioi hr₂ c]
  rw [← hsplit_set, setIntegral_union hdisj measurableSet_Ioi hint1 hint2, h1, h2]

private lemma gaussian30_part2_exp_neg2_ub : Real.exp (-2 : ℝ) < (100 / 271 : ℝ) ^ 2 := by
  have he : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [show (-2 : ℝ) = -(((2 : ℕ) : ℝ) * 1) by norm_num, Real.exp_neg, Real.exp_nat_mul]
  rw [show (100 / 271 : ℝ) ^ 2 = ((271 / 100 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num]
  exact inv_strictAnti₀ (by positivity) (pow_lt_pow_left₀ he (by norm_num) (by norm_num))

private lemma gaussian30_part2_exp_3_20_ub : Real.exp (3 / 20 : ℝ) ≤ 20 / 17 := by
  have h := Real.add_one_le_exp (-(3 / 20 : ℝ))
  have hpos : (17 / 20 : ℝ) ≤ Real.exp (-(3 / 20 : ℝ)) := by linarith
  rw [Real.exp_neg] at hpos
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 17 / 20) hpos
  simpa [inv_inv] using hinv

private lemma gaussian30_part2_exp_neg7_10_ub : Real.exp (-(7 / 10 : ℝ)) < 1 / 2 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  have hsum : (∑ i ∈ Finset.range 4, (7 / 10 : ℝ) ^ i / (Nat.factorial i : ℝ)) =
      12013 / 6000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2 : (2 : ℝ) < Real.exp (7 / 10 : ℝ) := by linarith
  rw [Real.exp_neg]
  simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) h2

private lemma gaussian30_part2_exp_neg37_40_lb : (25 / 68 : ℝ) < Real.exp (-(37 / 40 : ℝ)) := by
  have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h37 : Real.exp (37 / 40 : ℝ) < 68 / 25 :=
    lt_trans (Real.exp_lt_exp.mpr (by norm_num : (37 / 40 : ℝ) < 1)) (by linarith)
  rw [Real.exp_neg]
  have hinv := inv_strictAnti₀ (Real.exp_pos (37 / 40 : ℝ)) h37
  simpa using hinv

private lemma gaussian30_part2_exp_neg27_20_ub : Real.exp (-(27 / 20 : ℝ)) < 3 / 10 := by
  have he : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h720 : (27 / 20 : ℝ) ≤ Real.exp (7 / 20 : ℝ) := by
    linarith [Real.add_one_le_exp (7 / 20 : ℝ)]
  have hsum : (10 / 3 : ℝ) < Real.exp (27 / 20 : ℝ) := by
    rw [show (27 / 20 : ℝ) = 1 + 7 / 20 by norm_num, Real.exp_add]
    nlinarith
  rw [Real.exp_neg]
  simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 10 / 3) hsum

private lemma integrableOn_pdf_mul_bounded (m : ℝ) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_bd : ∀ x, |g x| ≤ 1) :
    IntegrableOn (fun x ↦ gaussianPDFReal m 1 x * g x) (Set.Ioi 0) := by
  refine (integrable_gaussianPDFReal m 1).integrableOn.mono'
    ((measurable_gaussianPDFReal m 1).aestronglyMeasurable.mul hg_cont.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg m 1 x)]
  exact mul_le_of_le_one_right (gaussianPDFReal_nonneg m 1 x) (hg_bd x)

private lemma gaussian30_part2_b0_lt_einf :
    drfitSymmOneDimExp ceμ₁ (17 / 20) 30 < ceEInf := by
  let b₀ : ℝ := 17 / 20
  let p : ℝ := 49 / 50
  let q : ℝ := 1 / 50
  let φ : ℝ → ℝ := fun x ↦
    (Real.sigmoid (60 * x)) ^ b₀ - (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x
  have hcont_sig : ∀ t : ℝ, Continuous (fun x : ℝ ↦ (Real.sigmoid (t * x)) ^ b₀) := fun t ↦
    (_root_.continuous_sigmoid.comp (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr (by norm_num : 0 ≤ b₀)
  have hsig_bd : ∀ t x : ℝ, |(Real.sigmoid (t * x)) ^ b₀| ≤ 1 := fun t x ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)]
    exact Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) (by norm_num)
  have hint_sig : ∀ m : ℝ, Integrable (fun x ↦ (Real.sigmoid (60 * x)) ^ b₀)
      (gaussianReal m 1) := fun m ↦ (integrable_const (1 : ℝ)).mono'
    (hcont_sig 60).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hsig_bd 60 x)
  have hint_ind : ∀ m : ℝ, Integrable (fun x ↦ (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x)
      (gaussianReal m 1) := fun m ↦
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Ioi
  have hint_φ : ∀ m : ℝ, Integrable φ (gaussianReal m 1) := fun m ↦ (hint_sig m).sub (hint_ind m)
  have hce_int_sig : Integrable (fun x ↦ (Real.sigmoid (60 * x)) ^ b₀) ceμ₁ := by
    rw [ceμ₁_eq]
    exact ((hint_sig 30).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hint_sig (-30)).smul_measure ENNReal.ofReal_ne_top)
  have hce_int_ind : Integrable (fun x ↦ (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x) ceμ₁ :=
    by
      have := ceμ₁_isProb
      exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Ioi
  have hdiff_split : drfitSymmOneDimExp ceμ₁ b₀ 30 - ceEInf =
      p * ∫ x, φ x ∂(gaussianReal 30 1) + q * ∫ x, φ x ∂(gaussianReal (-30) 1) := by
    rw [drfitSymmOneDimExp_def, ceEInf, show 2 * (30 : ℝ) = 60 by norm_num,
      ← integral_sub hce_int_sig hce_int_ind]
    change ∫ x, φ x ∂ceμ₁ =
      p * ∫ x, φ x ∂(gaussianReal 30 1) + q * ∫ x, φ x ∂(gaussianReal (-30) 1)
    rw [ceμ₁_eq, integral_add_measure ((hint_φ 30).smul_measure ENNReal.ofReal_ne_top)
        ((hint_φ (-30)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
  have hsplit_pdf (m : ℝ) : ∫ x, φ x ∂(gaussianReal m 1) =
      ∫ x in Set.Ioi (0 : ℝ),
        gaussianPDFReal m 1 x * ((Real.sigmoid (60 * x)) ^ b₀ - 1) +
          gaussianPDFReal (-m) 1 x * (Real.sigmoid (-60 * x)) ^ b₀ := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul]
    have hφ_bd : ∀ x, |φ x| ≤ 1 := fun x ↦ by
      dsimp only [φ]
      have h1 : 0 ≤ (Real.sigmoid (60 * x)) ^ b₀ := Real.rpow_nonneg (Real.sigmoid_nonneg _) _
      have h2 : (Real.sigmoid (60 * x)) ^ b₀ ≤ 1 :=
        Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) (by norm_num)
      by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hx]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [Set.indicator_of_notMem hx]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hint_g : Integrable (fun x ↦ gaussianPDFReal m 1 x * φ x) volume := by
      refine (integrable_gaussianPDFReal m 1).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact (measurable_gaussianPDFReal m 1).aestronglyMeasurable.mul
          (((hcont_sig 60).aestronglyMeasurable).sub
            (aestronglyMeasurable_const.indicator measurableSet_Ioi))
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (hφ_bd x)
    have h1 : ∫ x, gaussianPDFReal m 1 x * φ x =
        (∫ x in Set.Iic (0 : ℝ), gaussianPDFReal m 1 x * φ x) +
          ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal m 1 x * φ x := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_g.integrableOn
        hint_g.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
    have h2 : ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal m 1 x * φ x =
        ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal (-m) 1 x * (Real.sigmoid (-60 * x)) ^ b₀ := by
      have hcomp := (integral_comp_neg_Iic (0 : ℝ) (fun x ↦ gaussianPDFReal m 1 (-x) * φ (-x))).symm
      simp only [neg_zero, neg_neg] at hcomp
      rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hpdf : gaussianPDFReal m 1 (-x) = gaussianPDFReal (-m) 1 x := by
        simp only [gaussianPDFReal_def]; congr 2; ring_nf
      have hnot : -x ∉ Set.Ioi (0 : ℝ) := not_lt.mpr (by linarith [hx.out])
      simp only [φ, Set.indicator_of_notMem hnot, sub_zero, hpdf]; ring_nf
    have h3 : ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal m 1 x * φ x =
        ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal m 1 x * ((Real.sigmoid (60 * x)) ^ b₀ - 1) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [φ, Set.indicator_of_mem hx]
    have h_pos_int : IntegrableOn
        (fun x ↦ gaussianPDFReal m 1 x * ((Real.sigmoid (60 * x)) ^ b₀ - 1)) (Set.Ioi 0) :=
      integrableOn_pdf_mul_bounded m ((hcont_sig 60).sub continuous_const) fun x ↦ abs_le.mpr
        ⟨by linarith [(Real.rpow_nonneg (Real.sigmoid_nonneg (60 * x)) b₀)],
         by linarith [(Real.rpow_le_one (Real.sigmoid_nonneg (60 * x)) (Real.sigmoid_le_one _)
           (by norm_num : 0 ≤ b₀))]⟩
    have h_neg_int : IntegrableOn
        (fun x ↦ gaussianPDFReal (-m) 1 x * (Real.sigmoid (-60 * x)) ^ b₀) (Set.Ioi 0) :=
      integrableOn_pdf_mul_bounded (-m) (hcont_sig (-60)) (hsig_bd (-60))
    rw [h1, h2, h3, ← integral_add h_neg_int h_pos_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    ring
  have hbd_sub1 : ∀ x, |(Real.sigmoid (60 * x)) ^ b₀ - 1| ≤ 1 := fun x ↦ abs_le.mpr
    ⟨by linarith [(Real.rpow_nonneg (Real.sigmoid_nonneg (60 * x)) b₀)],
     by linarith [(Real.rpow_le_one (Real.sigmoid_nonneg (60 * x)) (Real.sigmoid_le_one _)
       (by norm_num : 0 ≤ b₀))]⟩
  have hint_30_1 : IntegrableOn (fun x ↦ gaussianPDFReal 30 1 x *
      (p * ((Real.sigmoid (60 * x)) ^ b₀ - 1) + q * (Real.sigmoid (-60 * x)) ^ b₀))
      (Set.Ioi 0) :=
    integrableOn_pdf_mul_bounded 30
      ((continuous_const.mul ((hcont_sig 60).sub continuous_const)).add
        (continuous_const.mul (hcont_sig (-60))))
      (fun x ↦ (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ p),
          abs_of_nonneg (by norm_num : 0 ≤ q)]
        dsimp only [p, q]
        nlinarith [hbd_sub1 x, hsig_bd (-60) x]))
  have hint_neg30_q : IntegrableOn (fun x ↦ gaussianPDFReal (-30) 1 x *
      (p * (Real.sigmoid (-60 * x)) ^ b₀)) (Set.Ioi 0) :=
    integrableOn_pdf_mul_bounded (-30) (continuous_const.mul (hcont_sig (-60))) fun x ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ p)]
      dsimp only [p]
      nlinarith [hsig_bd (-60) x]
  have hint_neg30_full : IntegrableOn (fun x ↦ gaussianPDFReal (-30) 1 x *
      (p * (Real.sigmoid (-60 * x)) ^ b₀ + q * ((Real.sigmoid (60 * x)) ^ b₀ - 1)))
      (Set.Ioi 0) :=
    integrableOn_pdf_mul_bounded (-30)
      ((continuous_const.mul (hcont_sig (-60))).add
        (continuous_const.mul ((hcont_sig 60).sub continuous_const)))
      (fun x ↦ (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ p),
          abs_of_nonneg (by norm_num : 0 ≤ q)]
        dsimp only [p, q]
        nlinarith [hbd_sub1 x, hsig_bd (-60) x]))
  have hint_raw (m : ℝ) : IntegrableOn (fun x ↦ gaussianPDFReal m 1 x *
      ((Real.sigmoid (60 * x)) ^ b₀ - 1) +
      gaussianPDFReal (-m) 1 x * (Real.sigmoid (-60 * x)) ^ b₀) (Set.Ioi 0) :=
    (integrableOn_pdf_mul_bounded m ((hcont_sig 60).sub continuous_const) hbd_sub1).add
      (integrableOn_pdf_mul_bounded (-m) (hcont_sig (-60)) (hsig_bd (-60)))
  have hsub_ub : drfitSymmOneDimExp ceμ₁ b₀ 30 - ceEInf ≤
      ∫ x in Set.Ioi (0 : ℝ),
        (gaussianPDFReal 30 1 x * (p * ((Real.sigmoid (60 * x)) ^ b₀ - 1) +
          q * (Real.sigmoid (-60 * x)) ^ b₀) +
        gaussianPDFReal (-30) 1 x * (p * (Real.sigmoid (-60 * x)) ^ b₀)) := by
    rw [hdiff_split, hsplit_pdf 30, hsplit_pdf (-30), ← integral_const_mul,
      ← integral_const_mul,
      ← integral_add ((hint_raw 30).const_mul p) ((hint_raw (-30)).const_mul q), neg_neg]
    have hcongr_eq : ∫ x in Set.Ioi (0 : ℝ),
        (p * (gaussianPDFReal 30 1 x * ((Real.sigmoid (60 * x)) ^ b₀ - 1) +
            gaussianPDFReal (-30) 1 x * (Real.sigmoid (-60 * x)) ^ b₀) +
          q * (gaussianPDFReal (-30) 1 x * ((Real.sigmoid (60 * x)) ^ b₀ - 1) +
            gaussianPDFReal 30 1 x * (Real.sigmoid (-60 * x)) ^ b₀)) =
        ∫ x in Set.Ioi (0 : ℝ),
          (gaussianPDFReal 30 1 x * (p * ((Real.sigmoid (60 * x)) ^ b₀ - 1) +
            q * (Real.sigmoid (-60 * x)) ^ b₀) +
          gaussianPDFReal (-30) 1 x * (p * (Real.sigmoid (-60 * x)) ^ b₀ +
            q * ((Real.sigmoid (60 * x)) ^ b₀ - 1))) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
    rw [hcongr_eq]
    refine setIntegral_mono_on (hint_30_1.add hint_neg30_full) (hint_30_1.add hint_neg30_q)
      measurableSet_Ioi fun x _ ↦ ?_
    have hle1 : (Real.sigmoid (60 * x)) ^ b₀ - 1 ≤ 0 := by
      linarith [Real.rpow_le_one (Real.sigmoid_nonneg (60 * x)) (Real.sigmoid_le_one _)
        (by norm_num : 0 ≤ b₀)]
    dsimp only [q]; nlinarith [gaussianPDFReal_nonneg (-30) 1 x]
  let C : ℝ := (√(2 * π * (1 : ℝ≥0)))⁻¹ * Real.exp (-450) / 60
  have hC_pos : 0 < C := by positivity
  let termA : ℝ → ℝ := fun w ↦
    p * Real.exp (w / 2 - w ^ 2 / 7200) * ((Real.sigmoid w) ^ b₀ - 1)
  let termB : ℝ → ℝ := fun w ↦
    q * Real.exp (w / 2 - w ^ 2 / 7200) * (Real.sigmoid (-w)) ^ b₀
  let termC : ℝ → ℝ := fun w ↦
    p * Real.exp (-w / 2 - w ^ 2 / 7200) * (Real.sigmoid (-w)) ^ b₀
  let gA : ℝ → ℝ := fun w ↦
    if w ≤ 4 then p * (449 / 450 : ℝ) * (-(4 / 9 : ℝ)) * Real.exp (-(1 / 2) * w) else 0
  let gB : ℝ → ℝ := fun w ↦
    if w ≤ 2 then q * (5 / 9 : ℝ) * Real.exp ((3 / 40) * w) else q * Real.exp (-(7 / 20) * w)
  let gC : ℝ → ℝ := fun w ↦
    if w ≤ 1 then p * (5 / 9 : ℝ) * Real.exp (-(37 / 40) * w) else p * Real.exp (-(27 / 20) * w)
  have hgA' : IntegrableOn gA (Set.Ioi 0) ∧
      ∫ w in Set.Ioi (0 : ℝ), gA w =
        p * (449 / 450 : ℝ) * (-(4 / 9 : ℝ)) * ((Real.exp (-(1 / 2) * 4) - 1) / -(1 / 2)) := by
    simpa [gA] using integral_piecewise_exp_Ioi (c := 4)
      (k₁ := p * (449 / 450 : ℝ) * (-(4 / 9 : ℝ))) (k₂ := 0) (r₁ := -(1 / 2)) (r₂ := -1)
      (by norm_num) (by norm_num) (by norm_num)
  have hgB' : IntegrableOn gB (Set.Ioi 0) ∧
      ∫ w in Set.Ioi (0 : ℝ), gB w =
        q * (5 / 9 : ℝ) * ((Real.exp ((3 / 40) * 2) - 1) / (3 / 40)) +
          q * (-Real.exp (-(7 / 20) * 2) / -(7 / 20)) :=
    integral_piecewise_exp_Ioi (c := 2)
      (k₁ := q * (5 / 9 : ℝ)) (k₂ := q) (r₁ := 3 / 40) (r₂ := -(7 / 20))
      (by norm_num) (by norm_num) (by norm_num)
  have hgC' : IntegrableOn gC (Set.Ioi 0) ∧
      ∫ w in Set.Ioi (0 : ℝ), gC w =
        p * (5 / 9 : ℝ) * ((Real.exp (-(37 / 40) * 1) - 1) / -(37 / 40)) +
          p * (-Real.exp (-(27 / 20) * 1) / -(27 / 20)) :=
    integral_piecewise_exp_Ioi (c := 1)
      (k₁ := p * (5 / 9 : ℝ)) (k₂ := p) (r₁ := -(37 / 40)) (r₂ := -(27 / 20))
      (by norm_num) (by norm_num) (by norm_num)
  have hscale : ∫ x in Set.Ioi (0 : ℝ),
      (gaussianPDFReal 30 1 x * (p * ((Real.sigmoid (60 * x)) ^ b₀ - 1) +
        q * (Real.sigmoid (-60 * x)) ^ b₀) +
      gaussianPDFReal (-30) 1 x * (p * (Real.sigmoid (-60 * x)) ^ b₀)) =
      C * ∫ w in Set.Ioi (0 : ℝ), (termA w + termB w + termC w) := by
    let F : ℝ → ℝ := fun w ↦
      gaussianPDFReal 30 1 (w / 60) * (p * ((Real.sigmoid w) ^ b₀ - 1) +
        q * (Real.sigmoid (-w)) ^ b₀) +
      gaussianPDFReal (-30) 1 (w / 60) * (p * (Real.sigmoid (-w)) ^ b₀)
    have hcov := integral_comp_mul_left_Ioi' F 0 (by norm_num : (0 : ℝ) < 60)
    rw [mul_zero, smul_eq_mul] at hcov
    have hF_lhs : ∫ x in Set.Ioi (0 : ℝ), F (60 * x) = ∫ x in Set.Ioi (0 : ℝ),
        (gaussianPDFReal 30 1 x * (p * ((Real.sigmoid (60 * x)) ^ b₀ - 1) +
          q * (Real.sigmoid (-60 * x)) ^ b₀) +
        gaussianPDFReal (-30) 1 x * (p * (Real.sigmoid (-60 * x)) ^ b₀)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [F]
      rw [show 60 * x / 60 = x by ring, show -(60 * x) = -60 * x by ring]
    have hF_rhs (w : ℝ) : F w = ((√(2 * π * (1 : ℝ≥0)))⁻¹ * Real.exp (-450)) *
        (termA w + termB w + termC w) := by
      have hpdf1 : gaussianPDFReal 30 1 (w / 60) =
          ((√(2 * π * (1 : ℝ≥0)))⁻¹ * Real.exp (-450)) * Real.exp (w / 2 - w ^ 2 / 7200) := by
        rw [gaussianPDFReal_def]; dsimp only
        rw [mul_assoc _ (Real.exp (-450)), ← Real.exp_add]
        congr 2; simp only [NNReal.coe_one]; ring
      have hpdf2 : gaussianPDFReal (-30) 1 (w / 60) =
          ((√(2 * π * (1 : ℝ≥0)))⁻¹ * Real.exp (-450)) * Real.exp (-w / 2 - w ^ 2 / 7200) := by
        rw [gaussianPDFReal_def]; dsimp only
        rw [mul_assoc _ (Real.exp (-450)), ← Real.exp_add]
        congr 2; simp only [NNReal.coe_one]; ring
      simp only [F, termA, termB, termC, hpdf1, hpdf2]
      ring
    have h1 : ∫ x in Set.Ioi (0 : ℝ),
        (gaussianPDFReal 30 1 x * (p * ((Real.sigmoid (60 * x)) ^ b₀ - 1) +
          q * (Real.sigmoid (-60 * x)) ^ b₀) +
        gaussianPDFReal (-30) 1 x * (p * (Real.sigmoid (-60 * x)) ^ b₀)) =
        (60 : ℝ)⁻¹ * ∫ w in Set.Ioi (0 : ℝ), F w := by
      rw [← hF_lhs, ← hcov]
      ring
    rw [h1, setIntegral_congr_fun measurableSet_Ioi (fun w _ ↦ hF_rhs w), integral_const_mul]
    simp only [C]; ring
  have hint_terms : IntegrableOn (fun w ↦ termA w + termB w + termC w) (Set.Ioi 0) := by
    have hscaled : IntegrableOn (fun w ↦
        gaussianPDFReal 30 1 (w / 60) * (p * ((Real.sigmoid w) ^ b₀ - 1) +
          q * (Real.sigmoid (-w)) ^ b₀) +
        gaussianPDFReal (-30) 1 (w / 60) * (p * (Real.sigmoid (-w)) ^ b₀)) (Set.Ioi 0) := by
      have hcomp := (integrableOn_Ioi_comp_mul_left_iff
        (fun w ↦ gaussianPDFReal 30 1 (w / 60) * (p * ((Real.sigmoid w) ^ b₀ - 1) +
          q * (Real.sigmoid (-w)) ^ b₀) +
          gaussianPDFReal (-30) 1 (w / 60) * (p * (Real.sigmoid (-w)) ^ b₀))
        0 (by norm_num : (0 : ℝ) < 60)).mp
      rw [mul_zero] at hcomp
      refine hcomp ((hint_30_1.add hint_neg30_q).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi)
      dsimp only [Pi.add_apply]
      rw [show 60 * x / 60 = x by ring, show -(60 * x) = -60 * x by ring]
    have hfac : ∀ w, termA w + termB w + termC w =
        (((√(2 * π * (1 : ℝ≥0)))⁻¹ * Real.exp (-450))⁻¹) *
          (gaussianPDFReal 30 1 (w / 60) * (p * ((Real.sigmoid w) ^ b₀ - 1) +
            q * (Real.sigmoid (-w)) ^ b₀) +
          gaussianPDFReal (-30) 1 (w / 60) * (p * (Real.sigmoid (-w)) ^ b₀)) := by
      intro w
      have hpdf1 : gaussianPDFReal 30 1 (w / 60) =
          ((√(2 * π * (1 : ℝ≥0)))⁻¹ * Real.exp (-450)) * Real.exp (w / 2 - w ^ 2 / 7200) := by
        rw [gaussianPDFReal_def]; dsimp only
        rw [mul_assoc _ (Real.exp (-450)), ← Real.exp_add]
        congr 2; simp only [NNReal.coe_one]; ring
      have hpdf2 : gaussianPDFReal (-30) 1 (w / 60) =
          ((√(2 * π * (1 : ℝ≥0)))⁻¹ * Real.exp (-450)) * Real.exp (-w / 2 - w ^ 2 / 7200) := by
        rw [gaussianPDFReal_def]; dsimp only
        rw [mul_assoc _ (Real.exp (-450)), ← Real.exp_add]
        congr 2; simp only [NNReal.coe_one]; ring
      have hnz : (√(2 * π * (1 : ℝ≥0)))⁻¹ * Real.exp (-450) ≠ 0 := by positivity
      rw [hpdf1, hpdf2]
      dsimp only [termA, termB, termC]
      field_simp [hnz]
    exact IntegrableOn.congr_fun
      (hscaled.const_mul (((√(2 * π * (1 : ℝ≥0)))⁻¹ * Real.exp (-450))⁻¹))
      (fun w _ ↦ (hfac w).symm) measurableSet_Ioi
  have hpt_A : ∀ w ∈ Set.Ioi (0 : ℝ), termA w ≤ gA w := fun w hw ↦ by
    have hw_pos : 0 < w := hw
    dsimp only [termA, gA]
    by_cases hw4 : w ≤ 4
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw4 h]
      have hgauss : (449 / 450 : ℝ) ≤ Real.exp (-w ^ 2 / 7200) := by
        have h1 := Real.add_one_le_exp (-w ^ 2 / 7200)
        have hsq : w ^ 2 ≤ 16 := by nlinarith
        linarith
      have hsig_eq : (Real.sigmoid w) ^ b₀ - 1 = (1 + Real.exp (-w)) ^ (-b₀) - 1 := by
        rw [sigmoid_two_mul_rpow_eq]
      have hsec : (1 + Real.exp (-w)) ^ (-b₀) - 1 ≤ (-(4 / 9 : ℝ)) * Real.exp (-w) := by
        have h1 := rpow_neg_sub_one_le_secant (Real.exp_pos (-w)).le
          (Real.exp_le_one_iff.mpr (by linarith : -w ≤ 0)) (by norm_num : 0 ≤ b₀)
        have h2 : (2 : ℝ) ^ (-b₀) - 1 ≤ -(4 / 9 : ℝ) := by
          have := two_rpow_neg_17_20_lt
          dsimp only [b₀]
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      have hexp_split : Real.exp (w / 2 - w ^ 2 / 7200) * (-(4 / 9 : ℝ) * Real.exp (-w)) =
          (-(4 / 9 : ℝ)) * Real.exp (-w ^ 2 / 7200) * Real.exp (-(1 / 2) * w) := by
        rw [show w / 2 - w ^ 2 / 7200 = w / 2 + -w ^ 2 / 7200 by ring, Real.exp_add]
        have he : Real.exp (w / 2) * Real.exp (-w) = Real.exp (-(1 / 2) * w) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Real.exp (w / 2) * Real.exp (-w ^ 2 / 7200) * (-(4 / 9 : ℝ) * Real.exp (-w))
            = (-(4 / 9 : ℝ)) * Real.exp (-w ^ 2 / 7200) * (Real.exp (w / 2) * Real.exp (-w)) := by
              ring
          _ = (-(4 / 9 : ℝ)) * Real.exp (-w ^ 2 / 7200) * Real.exp (-(1 / 2) * w) := by
              rw [he]
      have hstep1 : p * Real.exp (w / 2 - w ^ 2 / 7200) * ((Real.sigmoid w) ^ b₀ - 1) ≤
          p * Real.exp (w / 2 - w ^ 2 / 7200) * (-(4 / 9 : ℝ) * Real.exp (-w)) := by
        refine mul_le_mul_of_nonneg_left (hsig_eq ▸ hsec) (by positivity)
      refine hstep1.trans ?_
      rw [mul_assoc p, hexp_split]
      have hneg_mul : -(4 / 9 : ℝ) * Real.exp (-w ^ 2 / 7200) ≤ (449 / 450 : ℝ) * -(4 / 9 : ℝ) := by
        nlinarith
      have hmul2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hneg_mul (by norm_num : 0 ≤ p))
        (Real.exp_pos (-(1 / 2) * w)).le
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw4]
      have hsig : (Real.sigmoid w) ^ b₀ - 1 ≤ 0 := by
        linarith [Real.rpow_le_one (Real.sigmoid_nonneg w) (Real.sigmoid_le_one w)
          (by norm_num : 0 ≤ b₀)]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsig
  have hsig_neg_half (w : ℝ) : Real.sigmoid (-w) ≤ (1 / 2 : ℝ) * Real.exp (-(w / 2)) := by
    rw [Real.sigmoid_def, neg_neg]
    have hamgm : 2 * Real.exp (w / 2) ≤ 1 + Real.exp w := by
      have hsq : 0 ≤ (1 - Real.exp (w / 2)) ^ 2 := sq_nonneg _
      have hexp : Real.exp w = Real.exp (w / 2) * Real.exp (w / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have hinv := inv_anti₀ (by positivity : 0 < 2 * Real.exp (w / 2)) hamgm
    rw [mul_inv, ← Real.exp_neg] at hinv
    simpa [one_div, mul_comm, neg_div] using hinv
  have hsig_neg_full (w : ℝ) : Real.sigmoid (-w) ≤ Real.exp (-w) := by
    rw [Real.sigmoid_def, neg_neg, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos w) (by linarith)
  have hpt_B : ∀ w ∈ Set.Ioi (0 : ℝ), termB w ≤ gB w := fun w _ ↦ by
    dsimp only [termB, gB]
    have hgauss : Real.exp (w / 2 - w ^ 2 / 7200) ≤ Real.exp (w / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg w])
    by_cases hw2 : w ≤ 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw2 h]
      have hsb : (Real.sigmoid (-w)) ^ b₀ ≤ (5 / 9 : ℝ) * Real.exp (-(17 / 40) * w) := by
        have h1 := Real.rpow_le_rpow (Real.sigmoid_nonneg _) (hsig_neg_half w)
          (by norm_num : 0 ≤ b₀)
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul,
          show (1 / 2 : ℝ) ^ b₀ = (2 : ℝ) ^ (-b₀) by
            rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two],
          show -(w / 2) * b₀ = -(17 / 40) * w by dsimp [b₀]; ring] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right two_rpow_neg_17_20_lt.le (Real.exp_pos _).le)
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hgauss (by norm_num : 0 ≤ q)) hsb
        (Real.rpow_nonneg (Real.sigmoid_nonneg _) _) (by positivity)
      refine hprod.trans_eq ?_
      calc
        q * Real.exp (w / 2) * ((5 / 9 : ℝ) * Real.exp (-(17 / 40) * w))
          = q * (5 / 9 : ℝ) * (Real.exp (w / 2) * Real.exp (-(17 / 40) * w)) := by ring
        _ = q * (5 / 9 : ℝ) * Real.exp ((3 / 40) * w) := by rw [← Real.exp_add]; congr 2; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw2]
      have hsb : (Real.sigmoid (-w)) ^ b₀ ≤ Real.exp (-(17 / 20) * w) := by
        have h1 := Real.rpow_le_rpow (Real.sigmoid_nonneg _) (hsig_neg_full w)
          (by norm_num : 0 ≤ b₀)
        rwa [← Real.exp_mul, show (-w) * b₀ = -(17 / 20) * w by dsimp [b₀]; ring] at h1
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hgauss (by norm_num : 0 ≤ q)) hsb
        (Real.rpow_nonneg (Real.sigmoid_nonneg _) _) (by positivity)
      refine hprod.trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hpt_C : ∀ w ∈ Set.Ioi (0 : ℝ), termC w ≤ gC w := fun w _ ↦ by
    dsimp only [termC, gC]
    have hgauss : Real.exp (-w / 2 - w ^ 2 / 7200) ≤ Real.exp (-w / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg w])
    by_cases hw1 : w ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw1 h]
      have hsb : (Real.sigmoid (-w)) ^ b₀ ≤ (5 / 9 : ℝ) * Real.exp (-(17 / 40) * w) := by
        have h1 := Real.rpow_le_rpow (Real.sigmoid_nonneg _) (hsig_neg_half w)
          (by norm_num : 0 ≤ b₀)
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul,
          show (1 / 2 : ℝ) ^ b₀ = (2 : ℝ) ^ (-b₀) by
            rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two],
          show -(w / 2) * b₀ = -(17 / 40) * w by dsimp [b₀]; ring] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right two_rpow_neg_17_20_lt.le (Real.exp_pos _).le)
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hgauss (by norm_num : 0 ≤ p)) hsb
        (Real.rpow_nonneg (Real.sigmoid_nonneg _) _) (by positivity)
      refine hprod.trans_eq ?_
      calc
        p * Real.exp (-w / 2) * ((5 / 9 : ℝ) * Real.exp (-(17 / 40) * w))
          = p * (5 / 9 : ℝ) * (Real.exp (-w / 2) * Real.exp (-(17 / 40) * w)) := by ring
        _ = p * (5 / 9 : ℝ) * Real.exp (-(37 / 40) * w) := by
            rw [← Real.exp_add]; congr 2; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw1]
      have hsb : (Real.sigmoid (-w)) ^ b₀ ≤ Real.exp (-(17 / 20) * w) := by
        have h1 := Real.rpow_le_rpow (Real.sigmoid_nonneg _) (hsig_neg_full w)
          (by norm_num : 0 ≤ b₀)
        rwa [← Real.exp_mul, show (-w) * b₀ = -(17 / 20) * w by dsimp [b₀]; ring] at h1
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hgauss (by norm_num : 0 ≤ p)) hsb
        (Real.rpow_nonneg (Real.sigmoid_nonneg _) _) (by positivity)
      refine hprod.trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_g : IntegrableOn (fun w ↦ gA w + gB w + gC w) (Set.Ioi 0) :=
    ((hgA'.1.add hgB'.1).add hgC'.1).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi
  have hmono_int : ∫ w in Set.Ioi (0 : ℝ), (termA w + termB w + termC w) ≤
      ∫ w in Set.Ioi (0 : ℝ), (gA w + gB w + gC w) :=
    setIntegral_mono_on hint_terms hint_g measurableSet_Ioi fun w hw ↦
      add_le_add (add_le_add (hpt_A w hw) (hpt_B w hw)) (hpt_C w hw)
  have hsum_neg : ∫ w in Set.Ioi (0 : ℝ), (gA w + gB w + gC w) < 0 := by
    have hgAB : IntegrableOn (fun w ↦ gA w + gB w) (Set.Ioi 0) :=
      (hgA'.1.add hgB'.1).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi
    rw [integral_add hgAB hgC'.1, integral_add hgA'.1 hgB'.1, hgA'.2, hgB'.2, hgC'.2]
    norm_num [p, q]
    have hA_val : (49 / 50 : ℝ) * (449 / 450) * -(4 / 9) * ((Real.exp (-2) - 1) / -(1 / 2)) <
        (49 / 50 : ℝ) * (449 / 450) * -(4 / 9) * ((1 - (100 / 271 : ℝ) ^ 2) * 2) := by
      have he := gaussian30_part2_exp_neg2_ub
      have hdiff : (1 - (100 / 271 : ℝ) ^ 2) * 2 < (Real.exp (-2) - 1) / -(1 / 2) := by linarith
      nlinarith
    have hB_val : (1 / 50 : ℝ) * (5 / 9) * ((Real.exp (3 / 20) - 1) / (3 / 40)) +
        (1 / 50 : ℝ) * (-Real.exp (-(7 / 10)) / -(7 / 20)) <
        (1 / 50 : ℝ) * (5 / 9) * (((20 / 17 : ℝ) - 1) / (3 / 40)) +
        (1 / 50 : ℝ) * ((1 / 2 : ℝ) / (7 / 20)) := by
      have he1 := gaussian30_part2_exp_3_20_ub
      have he2 := gaussian30_part2_exp_neg7_10_ub
      linarith
    have hC_val : (49 / 50 : ℝ) * (5 / 9) * ((Real.exp (-(37 / 40)) - 1) / -(37 / 40)) +
        (49 / 50 : ℝ) * (-Real.exp (-(27 / 20)) / -(27 / 20)) <
        (49 / 50 : ℝ) * (5 / 9) * ((1 - (25 / 68 : ℝ)) / (37 / 40)) +
        (49 / 50 : ℝ) * ((3 / 10 : ℝ) / (27 / 20)) := by
      have he1 := gaussian30_part2_exp_neg37_40_lb
      have he2 := gaussian30_part2_exp_neg27_20_ub
      linarith
    linarith
  have hfin : drfitSymmOneDimExp ceμ₁ b₀ 30 - ceEInf < 0 := by
    have h1 := hsub_ub.trans_eq hscale
    have h2 : C * ∫ w in Set.Ioi (0 : ℝ), (termA w + termB w + termC w) < 0 :=
      mul_neg_of_pos_of_neg hC_pos (lt_of_le_of_lt hmono_int hsum_neg)
    linarith
  exact sub_neg.mp hfin

/-- **Part 2 of the Gaussian counterexample**: for every `b ≥ 17/20`, there exists `s > 30`
such that `drfitSymmOneDimExp ceμ₁ b s > drfitSymmOneDimExp ceμ₁ b 30`. -/
theorem gaussian30_drfitSymmOneDimExp_part2 {b : ℝ} (hb0 : 17 / 20 ≤ b) :
    ∃ s > 30, drfitSymmOneDimExp ceμ₁ b 30 < drfitSymmOneDimExp ceμ₁ b s := by
  have hb_pos : 0 < b := by linarith
  have hle : drfitSymmOneDimExp ceμ₁ b 30 ≤ drfitSymmOneDimExp ceμ₁ (17 / 20) 30 :=
    drfitSymmOneDimExp_antitoneOn 30 (by norm_num) hb_pos.le hb0
  have hlt : drfitSymmOneDimExp ceμ₁ b 30 < ceEInf :=
    lt_of_le_of_lt hle gaussian30_part2_b0_lt_einf
  have htend := tendsto_drfitSymmOneDimExp_atTop hb_pos
  have hev : ∀ᶠ s in atTop, 30 < s ∧ drfitSymmOneDimExp ceμ₁ b 30 < drfitSymmOneDimExp ceμ₁ b s :=
    (eventually_gt_atTop 30).and (htend.eventually (lt_mem_nhds hlt))
  obtain ⟨s, hs⟩ := hev.exists
  exact ⟨s, hs.1, hs.2⟩

end PartTwoBounds

end Papers.arxiv_2112_08102
