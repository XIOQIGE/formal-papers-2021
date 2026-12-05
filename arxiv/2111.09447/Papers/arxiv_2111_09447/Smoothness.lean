module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Risk Estimation in the Normal Means Problem via Coupled Bootstrap
   Techniques", arXiv:2111.09447 (v3), https://arxiv.org/abs/2111.09447. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2111_09447.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Smoothness of Noise-Elevated Expectations and Quadratic Risk

Gaussian density dominance, polynomial absorption, moment-generating-function analyticity, Leibniz
first-derivative formulas, and $C^k$ / $C^\infty$ smoothness of noise-elevated Gaussian expectations
and quadratic risk in the isotropic normal means model on `EuclideanSpace ℝ (Fin n)`, formalized
under standard Lean axioms.

## Main declarations

- `integrable_elevatedNormalLaw_of_le`, `integrable_mul_norm_sub_pow_elevatedNormalLaw_of_lt`
- `contDiffOn_integral_elevatedNormalLaw_Ioo_top`, `contDiffOn_integral_elevatedNormalLaw_top`,
  `contDiffOn_integral_elevatedNormalLaw`
- `hasDerivAt_integral_elevatedNormalLaw`, `hasDerivWithinAt_integral_elevatedNormalLaw`,
  `derivWithin_integral_elevatedNormalLaw`
- `integrable_norm_sub_sq_elevatedNormalLaw`, `contDiffOn_elevatedRisk_top`,
  `contDiffOn_elevatedRisk`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_toarxiv.tex`):
  - Section 2.2,
  - Appendix B.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix WithLp Set
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Topology

namespace Papers.arxiv_2111_09447

/-! ### 1. Gaussian density dominance, smoothness, and Leibniz derivative formula -/

private lemma inv_smul_one_matrix {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hc, one_smul])

private lemma toEuclideanLin_one_apply {n : ℕ} (v : Euc n) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  ext i; simp [Matrix.toEuclideanLin]

private lemma elevatedGaussianPDFReal_eq {n : ℕ} (θ : Euc n) {c : ℝ} (hc : 0 < c) (y : Euc n) :
    TauCeti.Probability.multivariateGaussianPDFReal θ (c • (1 : Matrix (Fin n) (Fin n) ℝ)) y =
      (2 * Real.pi * c) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - θ‖ ^ 2 / (2 * c)) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Matrix.det_smul, Matrix.det_one, mul_one,
    inv_smul_one_matrix hc.ne', map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
    inner_smul_right, real_inner_self_eq_norm_sq]
  have hpow : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (c ^ n) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * c) ^ (-(n : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hc.le, ← Real.rpow_natCast c n, ← Real.rpow_mul hc.le]
    congr 2; ring
  rw [hpow, show -(c⁻¹ * ‖y - θ‖ ^ 2) / 2 = -‖y - θ‖ ^ 2 / (2 * c) by field_simp [hc.ne']]

private def elevatedRateDiff (σ β α : ℝ) : ℝ :=
  1 / (2 * (1 + α) * σ ^ 2) - 1 / (2 * (1 + β) * σ ^ 2)

private def elevatedDensityRatio {n : ℕ} (θ : Euc n) (σ β α : ℝ) (y : Euc n) : ℝ :=
  ((1 + β) / (1 + α)) ^ ((n : ℝ) / 2) * Real.exp (elevatedRateDiff σ β α * (-‖y - θ‖ ^ 2))

private lemma elevatedDensityRatio_nonneg {n : ℕ} (θ : Euc n) (σ : ℝ) {β α : ℝ}
    (hβ : -1 < β) (hα : -1 < α) (y : Euc n) :
    0 ≤ elevatedDensityRatio θ σ β α y := by
  have hdiv : 0 ≤ (1 + β) / (1 + α) := div_nonneg (by linarith) (by linarith)
  exact mul_nonneg (Real.rpow_nonneg hdiv _) (Real.exp_nonneg _)

private lemma measurable_elevatedDensityRatio {n : ℕ} (θ : Euc n) (σ β α : ℝ) :
    Measurable (elevatedDensityRatio θ σ β α) := by
  unfold elevatedDensityRatio elevatedRateDiff
  fun_prop

private lemma elevatedNormalLaw_eq_dirac_of_sigma_zero {n : ℕ} (θ : Euc n) (α : ℝ) :
    elevatedNormalLaw θ 0 α = Measure.dirac θ := by
  rw [elevatedNormalLaw_def]
  simp [TauCeti.Probability.multivariateGaussian_zero_right]

private lemma elevatedNormalLaw_eq_withDensity_ratio {n : ℕ} (θ : Euc n) {σ β α : ℝ}
    (hσ : σ ≠ 0) (hβ : -1 < β) (hα : -1 < α) :
    elevatedNormalLaw θ σ α =
      (elevatedNormalLaw θ σ β).withDensity
        (fun y ↦ ENNReal.ofReal (elevatedDensityRatio θ σ β α y)) := by
  have hcα : 0 < (1 + α) * σ ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hσ)
  have hcβ : 0 < (1 + β) * σ ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hσ)
  rw [elevatedNormalLaw_def θ σ α, elevatedNormalLaw_def θ σ β,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hcα) θ,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hcβ) θ,
    ← MeasureTheory.withDensity_mul volume
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
      ((measurable_elevatedDensityRatio θ σ β α).ennreal_ofReal)]
  congr 1; ext y
  rw [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDF_def]
  dsimp only
  rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [elevatedGaussianPDFReal_eq θ hcα y, elevatedGaussianPDFReal_eq θ hcβ y,
    elevatedDensityRatio, elevatedRateDiff]
  have h1α : 0 < 1 + α := by linarith
  have h1β : 0 < 1 + β := by linarith
  have h2πcβ : 0 < 2 * Real.pi * ((1 + β) * σ ^ 2) := by positivity
  have hrpow : (2 * Real.pi * ((1 + β) * σ ^ 2)) ^ (-(n : ℝ) / 2) *
      ((1 + β) / (1 + α)) ^ ((n : ℝ) / 2) =
      (2 * Real.pi * ((1 + α) * σ ^ 2)) ^ (-(n : ℝ) / 2) := by
    have hinv : ((1 + β) / (1 + α)) ^ ((n : ℝ) / 2) =
        ((1 + α) / (1 + β)) ^ (-(n : ℝ) / 2) := by
      rw [show (-(n : ℝ) / 2) = -((n : ℝ) / 2) by ring,
        Real.rpow_neg (div_nonneg h1α.le h1β.le),
        ← Real.inv_rpow (div_nonneg h1α.le h1β.le), inv_div]
    rw [hinv, ← Real.mul_rpow h2πcβ.le (div_nonneg h1α.le h1β.le)]
    congr 1; field_simp [h1β.ne']
  calc
    (2 * Real.pi * ((1 + α) * σ ^ 2)) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖y - θ‖ ^ 2 / (2 * ((1 + α) * σ ^ 2)))
      = ((2 * Real.pi * ((1 + β) * σ ^ 2)) ^ (-(n : ℝ) / 2) *
          ((1 + β) / (1 + α)) ^ ((n : ℝ) / 2)) *
        (Real.exp (-‖y - θ‖ ^ 2 / (2 * ((1 + β) * σ ^ 2))) *
          Real.exp ((1 / (2 * (1 + α) * σ ^ 2) - 1 / (2 * (1 + β) * σ ^ 2)) *
            (-‖y - θ‖ ^ 2))) := by
        rw [hrpow, ← Real.exp_add]
        congr 2; field_simp [h1α.ne', h1β.ne', hσ]; ring
    _ = _ := by ring

private lemma integral_elevatedNormalLaw_eq_ratio {n : ℕ} (θ : Euc n) {σ β α : ℝ}
    (hσ : σ ≠ 0) (hβ : -1 < β) (hα : -1 < α) (f : Euc n → ℝ) :
    ∫ y, f y ∂elevatedNormalLaw θ σ α =
      ∫ y, elevatedDensityRatio θ σ β α y * f y ∂elevatedNormalLaw θ σ β := by
  rw [elevatedNormalLaw_eq_withDensity_ratio θ hσ hβ hα,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_elevatedDensityRatio θ σ β α).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (elevatedDensityRatio_nonneg θ σ hβ hα y), smul_eq_mul]

private lemma norm_pow_mul_exp_neg_sq_le {c : ℝ} (hc : 0 < c) (r : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u ^ r * Real.exp (c * (-u ^ 2)) ≤ 1 + (r.factorial : ℝ) / c ^ r := by
  have hexp_neg : Real.exp (c * (-u ^ 2)) = (Real.exp (c * u ^ 2))⁻¹ := by
    rw [mul_neg, Real.exp_neg]
  by_cases hu1 : u ≤ 1
  · have h1 : u ^ r ≤ 1 := pow_le_one₀ hu hu1
    have h2 : Real.exp (c * (-u ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (neg_nonpos.mpr (sq_nonneg u)))
    have hprod : u ^ r * Real.exp (c * (-u ^ 2)) ≤ 1 := by
      calc u ^ r * Real.exp (c * (-u ^ 2))
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    linarith [div_nonneg (Nat.cast_nonneg r.factorial) (pow_nonneg hc.le r)]
  · push Not at hu1
    have hu_le_sq : u ≤ u ^ 2 := by nlinarith
    have hpow_le : u ^ r ≤ (u ^ 2) ^ r := pow_le_pow_left₀ hu hu_le_sq r
    have hexp := Real.pow_div_factorial_le_exp (c * u ^ 2) (by positivity) r
    have hfac_pos : (0 : ℝ) < r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have hcr_pos : 0 < c ^ r := pow_pos hc r
    have hbound : (u ^ 2) ^ r * Real.exp (c * (-u ^ 2)) ≤ (r.factorial : ℝ) / c ^ r := by
      rw [hexp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hcr_pos]
      have hmul : (u ^ 2) ^ r * c ^ r = (c * u ^ 2) ^ r := by rw [mul_pow, mul_comm]
      rw [hmul]
      linarith [(div_le_iff₀ hfac_pos).mp hexp]
    have hstep : u ^ r * Real.exp (c * (-u ^ 2)) ≤ (u ^ 2) ^ r * Real.exp (c * (-u ^ 2)) :=
      mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
    linarith

/-- Noise-level monotonicity of integrability under `elevatedNormalLaw`: if `-1 < α ≤ β` and `f`
is integrable at inflation level `β`, then `f` is integrable at inflation level `α`. -/
theorem integrable_elevatedNormalLaw_of_le {n : ℕ} {θ : Euc n} {σ α β : ℝ} {f : Euc n → ℝ}
    (hα : -1 < α) (hαβ : α ≤ β) (hf : Integrable f (elevatedNormalLaw θ σ β)) :
    Integrable f (elevatedNormalLaw θ σ α) := by
  by_cases hσ : σ = 0
  · subst hσ; rw [elevatedNormalLaw_eq_dirac_of_sigma_zero]; exact integrable_dirac eNorm_lt_top
  · have hβ : -1 < β := hα.trans_le hαβ
    rw [elevatedNormalLaw_eq_withDensity_ratio θ hσ hβ hα,
      MeasureTheory.integrable_withDensity_iff
        ((measurable_elevatedDensityRatio θ σ β α).ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hrate : 0 ≤ elevatedRateDiff σ β α := by
      rw [elevatedRateDiff]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le
        (mul_pos (by linarith) (sq_pos_of_ne_zero hσ))
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg σ)))
    have hbd (y : Euc n) : ‖elevatedDensityRatio θ σ β α y‖ ≤
        ((1 + β) / (1 + α)) ^ ((n : ℝ) / 2) := by
      rw [Real.norm_of_nonneg (elevatedDensityRatio_nonneg θ σ hβ hα y), elevatedDensityRatio]
      exact mul_le_of_le_one_right
        (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
        (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hrate (neg_nonpos.mpr (sq_nonneg _))))
    refine (hf.bdd_mul (measurable_elevatedDensityRatio θ σ β α).aestronglyMeasurable
      (Filter.Eventually.of_forall hbd)).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (elevatedDensityRatio_nonneg θ σ hβ hα y), mul_comm]

/-- Strict noise-level polynomial absorption under `elevatedNormalLaw`: if `-1 < α < β` and `f`
is integrable at inflation level `β`, then `y ↦ f y * ‖y - θ‖ ^ r` is integrable at inflation
level `α` for every exponent `r : ℕ`. -/
theorem integrable_mul_norm_sub_pow_elevatedNormalLaw_of_lt {n : ℕ} {θ : Euc n} {σ α β : ℝ}
    {f : Euc n → ℝ} (hα : -1 < α) (hαβ : α < β)
    (hf : Integrable f (elevatedNormalLaw θ σ β)) (r : ℕ) :
    Integrable (fun y ↦ f y * ‖y - θ‖ ^ r) (elevatedNormalLaw θ σ α) := by
  by_cases hσ : σ = 0
  · subst hσ; rw [elevatedNormalLaw_eq_dirac_of_sigma_zero]; exact integrable_dirac eNorm_lt_top
  · have hβ : -1 < β := hα.trans hαβ
    rw [elevatedNormalLaw_eq_withDensity_ratio θ hσ hβ hα,
      MeasureTheory.integrable_withDensity_iff
        ((measurable_elevatedDensityRatio θ σ β α).ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hc : 0 < elevatedRateDiff σ β α := by
      rw [elevatedRateDiff]
      exact sub_pos.mpr (one_div_lt_one_div_of_lt
        (mul_pos (by linarith) (sq_pos_of_ne_zero hσ))
        (mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_ne_zero hσ)))
    let A : ℝ := ((1 + β) / (1 + α)) ^ ((n : ℝ) / 2)
    have hA : 0 ≤ A := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
    have hmeas : Measurable (fun y : Euc n ↦ ‖y - θ‖ ^ r * elevatedDensityRatio θ σ β α y) :=
      ((continuous_id.sub continuous_const).norm.pow r).measurable.mul
        (measurable_elevatedDensityRatio θ σ β α)
    have hbd (y : Euc n) :
        ‖‖y - θ‖ ^ r * elevatedDensityRatio θ σ β α y‖ ≤
          A * (1 + (r.factorial : ℝ) / elevatedRateDiff σ β α ^ r) := by
      have hnn : 0 ≤ ‖y - θ‖ ^ r * elevatedDensityRatio θ σ β α y :=
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (elevatedDensityRatio_nonneg θ σ hβ hα y)
      rw [Real.norm_of_nonneg hnn, elevatedDensityRatio,
        show ‖y - θ‖ ^ r * (A * Real.exp (elevatedRateDiff σ β α * (-‖y - θ‖ ^ 2))) =
          A * (‖y - θ‖ ^ r * Real.exp (elevatedRateDiff σ β α * (-‖y - θ‖ ^ 2))) by ring]
      exact mul_le_mul_of_nonneg_left
        (norm_pow_mul_exp_neg_sq_le hc r ‖y - θ‖ (norm_nonneg _)) hA
    refine (hf.bdd_mul hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hbd)).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (elevatedDensityRatio_nonneg θ σ hβ hα y)]
    ring

private lemma mem_interior_integrableExpSet_neg_norm_sq {n : ℕ} (θ : Euc n)
    (ν : Measure (Euc n)) [IsFiniteMeasure ν] {u : ℝ} (hu : 0 < u) :
    u ∈ interior (integrableExpSet (fun y ↦ -‖y - θ‖ ^ 2) ν) := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ integrableExpSet (fun y ↦ -‖y - θ‖ ^ 2) ν := by
    intro v hv
    rw [Set.mem_Ioi] at hv
    refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact (Measurable.exp
        (((continuous_id.sub continuous_const).norm.pow 2).measurable.neg.const_mul
          v)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hv.le (neg_nonpos.mpr (sq_nonneg _)))
  exact isOpen_Ioi.subset_interior_iff.mpr hsub hu

private lemma mgf_withDensity_eq_integral {n : ℕ} (θ : Euc n) {μ : Measure (Euc n)}
    {w : Euc n → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ y, 0 ≤ w y) (hw_int : Integrable w μ)
    {u : ℝ} (hu : 0 < u) :
    let ν := μ.withDensity (fun y ↦ ENNReal.ofReal (w y))
    mgf (fun y ↦ -‖y - θ‖ ^ 2) ν u =
      ∫ y, w y * Real.exp (u * (-‖y - θ‖ ^ 2)) ∂μ := by
  intro ν
  have hfin : ∫⁻ y, ENNReal.ofReal (w y) ∂μ ≠ ⊤ := by
    have h := hw_int.hasFiniteIntegral
    rw [HasFiniteIntegral] at h
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) h)
    rw [Real.eNorm_eq_ofReal (hw_nn y)]
  have := isFiniteMeasure_withDensity hfin
  have hu_int := mem_interior_integrableExpSet_neg_norm_sq θ ν hu
  have hmgf := ProbabilityTheory.iteratedDeriv_mgf hu_int 0
  simp only [iteratedDeriv_zero, pow_zero, one_mul] at hmgf
  rw [hmgf, integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul]

private lemma elevatedRateDiff_pos {σ β t : ℝ} (hσ : σ ≠ 0) (ht : t ∈ Set.Ioo (-1) β) :
    0 < elevatedRateDiff σ β t := by
  rw [elevatedRateDiff]
  exact sub_pos.mpr (one_div_lt_one_div_of_lt
    (mul_pos (by linarith [ht.1]) (sq_pos_of_ne_zero hσ))
    (mul_lt_mul_of_pos_right (by linarith [ht.2]) (sq_pos_of_ne_zero hσ)))

private lemma contDiffAt_integral_elevatedNormalLaw_top {n : ℕ} {θ : Euc n} {σ β α : ℝ}
    {f : Euc n → ℝ} (hβ : -1 < β) (hf : Integrable f (elevatedNormalLaw θ σ β))
    (hα : α ∈ Set.Ioo (-1) β) :
    ContDiffAt ℝ ∞ (fun t ↦ ∫ y, f y ∂elevatedNormalLaw θ σ t) α := by
  by_cases hσ : σ = 0
  · subst hσ
    have hconst : (fun t ↦ ∫ y, f y ∂elevatedNormalLaw θ 0 t) = fun _ ↦ f θ := by
      ext t; rw [elevatedNormalLaw_eq_dirac_of_sigma_zero, integral_dirac]
    rw [hconst]; exact contDiffAt_const
  · set μβ := elevatedNormalLaw θ σ β
    let f₀ : Euc n → ℝ := hf.aemeasurable.mk f
    have hf₀_meas : Measurable f₀ := hf.aemeasurable.measurable_mk
    have hf₀_ae : f =ᵐ[μβ] f₀ := hf.aemeasurable.ae_eq_mk
    have hf₀_int : Integrable f₀ μβ := hf.congr hf₀_ae
    let fPos : Euc n → ℝ := fun y ↦ max (f₀ y) 0
    let fNeg : Euc n → ℝ := fun y ↦ max (-f₀ y) 0
    have hfPos_meas : Measurable fPos := hf₀_meas.max measurable_const
    have hfNeg_meas : Measurable fNeg := hf₀_meas.neg.max measurable_const
    have hfPos_nn (y : Euc n) : 0 ≤ fPos y := le_max_right _ _
    have hfNeg_nn (y : Euc n) : 0 ≤ fNeg y := le_max_right _ _
    have hfPos_int : Integrable fPos μβ := hf₀_int.pos_part
    have hfNeg_int : Integrable fNeg μβ := hf₀_int.neg_part
    let νPos := μβ.withDensity (fun y ↦ ENNReal.ofReal (fPos y))
    let νNeg := μβ.withDensity (fun y ↦ ENNReal.ofReal (fNeg y))
    have hfinPos : ∫⁻ y, ENNReal.ofReal (fPos y) ∂μβ ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hfPos_int.hasFiniteIntegral)
      rw [Real.eNorm_eq_ofReal (hfPos_nn y)]
    have hfinNeg : ∫⁻ y, ENNReal.ofReal (fNeg y) ∂μβ ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hfNeg_int.hasFiniteIntegral)
      rw [Real.eNorm_eq_ofReal (hfNeg_nn y)]
    have := isFiniteMeasure_withDensity hfinPos
    have := isFiniteMeasure_withDensity hfinNeg
    let X : Euc n → ℝ := fun y ↦ -‖y - θ‖ ^ 2
    have hEq : (fun t ↦ ((1 + β) / (1 + t)) ^ ((n : ℝ) / 2) *
        (mgf X νPos (elevatedRateDiff σ β t) - mgf X νNeg (elevatedRateDiff σ β t))) =ᶠ[𝓝 α]
        (fun t ↦ ∫ y, f y ∂elevatedNormalLaw θ σ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hα] with t ht
      have hst : 0 < elevatedRateDiff σ β t := elevatedRateDiff_pos hσ ht
      rw [mgf_withDensity_eq_integral θ hfPos_meas hfPos_nn hfPos_int hst,
        mgf_withDensity_eq_integral θ hfNeg_meas hfNeg_nn hfNeg_int hst]
      have hexp_meas : AEStronglyMeasurable (fun y ↦ Real.exp (elevatedRateDiff σ β t * X y)) μβ :=
        (Measurable.exp (((continuous_id.sub continuous_const).norm.pow 2).measurable.neg.const_mul
          _)).aestronglyMeasurable
      have hexp_bd : ∀ᵐ y ∂μβ, ‖Real.exp (elevatedRateDiff σ β t * X y)‖ ≤ 1 :=
        Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos hst.le (neg_nonpos.mpr (sq_nonneg _)))
      have hintPos : Integrable (fun y ↦ fPos y * Real.exp (elevatedRateDiff σ β t * X y)) μβ := by
        simpa [mul_comm] using hfPos_int.bdd_mul hexp_meas hexp_bd
      have hintNeg : Integrable (fun y ↦ fNeg y * Real.exp (elevatedRateDiff σ β t * X y)) μβ := by
        simpa [mul_comm] using hfNeg_int.bdd_mul hexp_meas hexp_bd
      rw [← integral_sub hintPos hintNeg, ← integral_const_mul,
        integral_elevatedNormalLaw_eq_ratio θ hσ hβ ht.1]
      refine integral_congr_ae (hf₀_ae.symm.mono fun y hy ↦ ?_)
      dsimp only [fPos, fNeg, X]
      rw [elevatedDensityRatio, ← sub_mul, max_zero_sub_eq_self, hy]
      ring
    refine ContDiffAt.congr_of_eventuallyEq ?_ hEq.symm
    have h1α : 1 + α ≠ 0 := by linarith [hα.1]
    have hdiv_ne : (1 + β) / (1 + α) ≠ 0 := div_ne_zero (by linarith) h1α
    have hA_smooth : ContDiffAt ℝ ∞ (fun t ↦ ((1 + β) / (1 + t)) ^ ((n : ℝ) / 2)) α :=
      (contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) h1α).rpow_const_of_ne hdiv_ne
    have hs_smooth : ContDiffAt ℝ ∞ (elevatedRateDiff σ β) α := by
      unfold elevatedRateDiff
      exact (contDiffAt_const.div
        ((contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).mul contDiffAt_const)
        (by positivity [sq_pos_of_ne_zero hσ])).sub contDiffAt_const
    have hsα : 0 < elevatedRateDiff σ β α := elevatedRateDiff_pos hσ hα
    have hMPos : ContDiffAt ℝ ∞ (mgf X νPos) (elevatedRateDiff σ β α) :=
      (ProbabilityTheory.analyticAt_mgf
        (mem_interior_integrableExpSet_neg_norm_sq θ νPos hsα)).contDiffAt
    have hMNeg : ContDiffAt ℝ ∞ (mgf X νNeg) (elevatedRateDiff σ β α) :=
      (ProbabilityTheory.analyticAt_mgf
        (mem_interior_integrableExpSet_neg_norm_sq θ νNeg hsα)).contDiffAt
    exact hA_smooth.mul ((hMPos.comp α hs_smooth).sub (hMNeg.comp α hs_smooth))

/-- Smoothness (`C^∞`) of the noise-elevated expectation `α ↦ ∫ y, f y ∂elevatedNormalLaw θ σ α`
on the open interval `(-1, β)` whenever `f` is integrable at level `β > -1`. -/
theorem contDiffOn_integral_elevatedNormalLaw_Ioo_top {n : ℕ} {θ : Euc n} {σ β : ℝ}
    {f : Euc n → ℝ} (hβ : -1 < β) (hf : Integrable f (elevatedNormalLaw θ σ β)) :
    ContDiffOn ℝ ∞ (fun α ↦ ∫ y, f y ∂elevatedNormalLaw θ σ α) (Set.Ioo (-1) β) :=
  fun _ hα ↦ (contDiffAt_integral_elevatedNormalLaw_top hβ hf hα).contDiffWithinAt

/-- Smoothness (`C^∞`) of the noise-elevated expectation `α ↦ ∫ y, f y ∂elevatedNormalLaw θ σ α`
on `[0, β)` whenever `0 < β` and `f` is integrable at level `β`. -/
theorem contDiffOn_integral_elevatedNormalLaw_top {n : ℕ} {θ : Euc n} {σ β : ℝ}
    {f : Euc n → ℝ} (hβ : 0 < β) (hf : Integrable f (elevatedNormalLaw θ σ β)) :
    ContDiffOn ℝ ∞ (fun α ↦ ∫ y, f y ∂elevatedNormalLaw θ σ α) (Set.Ico 0 β) :=
  (contDiffOn_integral_elevatedNormalLaw_Ioo_top (by linarith) hf).mono
    (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩)

/-- Smoothness of order `k` on `[0, β)` for `α ↦ ∫ y, f y ∂elevatedNormalLaw θ σ α` under the
polynomial-weighted integrability assumption at level `β > 0`. -/
theorem contDiffOn_integral_elevatedNormalLaw {n : ℕ} {θ : Euc n} {σ β : ℝ} {k : ℕ}
    {f : Euc n → ℝ} (hβ : 0 < β)
    (hf : ∀ m ≤ k, Integrable (fun y ↦ f y * ‖y - θ‖ ^ (2 * m)) (elevatedNormalLaw θ σ β)) :
    ContDiffOn ℝ k (fun α ↦ ∫ y, f y ∂elevatedNormalLaw θ σ α) (Set.Ico 0 β) := by
  have hf0 : Integrable f (elevatedNormalLaw θ σ β) := by simpa using hf 0 (Nat.zero_le k)
  exact (contDiffOn_integral_elevatedNormalLaw_top hβ hf0).of_le (by simp)

/-- Explicit Leibniz first-derivative formula for `t ↦ ∫ y, f y ∂elevatedNormalLaw θ σ t` at any
`α ∈ (-1, β)` when `σ ≠ 0` and `f` is integrable at level `β`. -/
theorem hasDerivAt_integral_elevatedNormalLaw {n : ℕ} {θ : Euc n} {σ β α : ℝ} {f : Euc n → ℝ}
    (hσ : σ ≠ 0) (hf : Integrable f (elevatedNormalLaw θ σ β)) (hα : α ∈ Set.Ioo (-1) β) :
    HasDerivAt (fun t ↦ ∫ y, f y ∂elevatedNormalLaw θ σ t)
      (-(n : ℝ) / (2 * (1 + α)) * (∫ y, f y ∂elevatedNormalLaw θ σ α) +
        (1 / (2 * σ ^ 2 * (1 + α) ^ 2)) *
          ∫ y, f y * ‖y - θ‖ ^ 2 ∂elevatedNormalLaw θ σ α) α := by
  have hβ : -1 < β := hα.1.trans hα.2
  set μβ := elevatedNormalLaw θ σ β
  let f₀ : Euc n → ℝ := hf.aemeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aemeasurable.measurable_mk
  have hf₀_ae : f =ᵐ[μβ] f₀ := hf.aemeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ μβ := hf.congr hf₀_ae
  let fPos : Euc n → ℝ := fun y ↦ max (f₀ y) 0
  let fNeg : Euc n → ℝ := fun y ↦ max (-f₀ y) 0
  have hfPos_meas : Measurable fPos := hf₀_meas.max measurable_const
  have hfNeg_meas : Measurable fNeg := hf₀_meas.neg.max measurable_const
  have hfPos_nn (y : Euc n) : 0 ≤ fPos y := le_max_right _ _
  have hfNeg_nn (y : Euc n) : 0 ≤ fNeg y := le_max_right _ _
  have hfPos_int : Integrable fPos μβ := hf₀_int.pos_part
  have hfNeg_int : Integrable fNeg μβ := hf₀_int.neg_part
  let νPos := μβ.withDensity (fun y ↦ ENNReal.ofReal (fPos y))
  let νNeg := μβ.withDensity (fun y ↦ ENNReal.ofReal (fNeg y))
  have hfinPos : ∫⁻ y, ENNReal.ofReal (fPos y) ∂μβ ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hfPos_int.hasFiniteIntegral)
    rw [Real.eNorm_eq_ofReal (hfPos_nn y)]
  have hfinNeg : ∫⁻ y, ENNReal.ofReal (fNeg y) ∂μβ ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hfNeg_int.hasFiniteIntegral)
    rw [Real.eNorm_eq_ofReal (hfNeg_nn y)]
  have := isFiniteMeasure_withDensity hfinPos
  have := isFiniteMeasure_withDensity hfinNeg
  let X : Euc n → ℝ := fun y ↦ -‖y - θ‖ ^ 2
  have hVal (t : ℝ) (ht : t ∈ Set.Ioo (-1) β) :
      ((1 + β) / (1 + t)) ^ ((n : ℝ) / 2) *
        (mgf X νPos (elevatedRateDiff σ β t) - mgf X νNeg (elevatedRateDiff σ β t)) =
      ∫ y, f y ∂elevatedNormalLaw θ σ t := by
    have hst : 0 < elevatedRateDiff σ β t := elevatedRateDiff_pos hσ ht
    rw [mgf_withDensity_eq_integral θ hfPos_meas hfPos_nn hfPos_int hst,
      mgf_withDensity_eq_integral θ hfNeg_meas hfNeg_nn hfNeg_int hst]
    have hexp_meas : AEStronglyMeasurable (fun y ↦ Real.exp (elevatedRateDiff σ β t * X y)) μβ :=
      (Measurable.exp (((continuous_id.sub continuous_const).norm.pow 2).measurable.neg.const_mul
        _)).aestronglyMeasurable
    have hexp_bd : ∀ᵐ y ∂μβ, ‖Real.exp (elevatedRateDiff σ β t * X y)‖ ≤ 1 :=
      Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hst.le (neg_nonpos.mpr (sq_nonneg _)))
    have hintPos : Integrable (fun y ↦ fPos y * Real.exp (elevatedRateDiff σ β t * X y)) μβ := by
      simpa [mul_comm] using hfPos_int.bdd_mul hexp_meas hexp_bd
    have hintNeg : Integrable (fun y ↦ fNeg y * Real.exp (elevatedRateDiff σ β t * X y)) μβ := by
      simpa [mul_comm] using hfNeg_int.bdd_mul hexp_meas hexp_bd
    rw [← integral_sub hintPos hintNeg, ← integral_const_mul,
      integral_elevatedNormalLaw_eq_ratio θ hσ hβ ht.1]
    refine integral_congr_ae (hf₀_ae.symm.mono fun y hy ↦ ?_)
    dsimp only [fPos, fNeg, X]
    rw [elevatedDensityRatio, hy, ← sub_mul, max_zero_sub_eq_self]
    ring
  have hEq : (fun t ↦ ((1 + β) / (1 + t)) ^ ((n : ℝ) / 2) *
      (mgf X νPos (elevatedRateDiff σ β t) - mgf X νNeg (elevatedRateDiff σ β t))) =ᶠ[𝓝 α]
      (fun t ↦ ∫ y, f y ∂elevatedNormalLaw θ σ t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hα] with t ht using hVal t ht
  have h1α_pos : 0 < 1 + α := by linarith [hα.1]
  have h1β_pos : 0 < 1 + β := by linarith
  have hdiv_pos : 0 < (1 + β) / (1 + α) := div_pos h1β_pos h1α_pos
  have hA_deriv : HasDerivAt (fun t ↦ ((1 + β) / (1 + t)) ^ ((n : ℝ) / 2))
      (-(n : ℝ) / (2 * (1 + α)) * ((1 + β) / (1 + α)) ^ ((n : ℝ) / 2)) α := by
    have hlin : HasDerivAt (fun t ↦ (1 + β) / (1 + t)) (-(1 + β) / (1 + α) ^ 2) α := by
      convert (((hasDerivAt_id α).const_add 1).inv h1α_pos.ne').const_mul (1 + β) using 1
      · ext t; simp [div_eq_mul_inv]
      · simp only [id_eq]; ring
    convert hlin.rpow_const (p := (n : ℝ) / 2) (Or.inl hdiv_pos.ne') using 1
    rw [Real.rpow_sub hdiv_pos, Real.rpow_one]
    field_simp [h1α_pos.ne', h1β_pos.ne']
  have hs_deriv : HasDerivAt (elevatedRateDiff σ β) (-1 / (2 * σ ^ 2 * (1 + α) ^ 2)) α := by
    unfold elevatedRateDiff
    have hden_pos : 0 < 2 * (1 + α) * σ ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hσ)
    have hden : HasDerivAt (fun t ↦ 2 * (1 + t) * σ ^ 2) (2 * σ ^ 2) α := by
      simpa [one_mul, mul_comm] using
        ((((hasDerivAt_id α).const_add 1).const_mul 2).mul_const (σ ^ 2))
    have hinv := (hden.inv hden_pos.ne').sub_const (1 / (2 * (1 + β) * σ ^ 2))
    convert hinv using 1
    · ext t; simp [one_div]
    · field_simp [h1α_pos.ne', hσ]
  have hsα : 0 < elevatedRateDiff σ β α := elevatedRateDiff_pos hσ hα
  have hMPos_deriv := ProbabilityTheory.hasDerivAt_mgf
    (mem_interior_integrableExpSet_neg_norm_sq θ νPos hsα)
  have hMNeg_deriv := ProbabilityTheory.hasDerivAt_mgf
    (mem_interior_integrableExpSet_neg_norm_sq θ νNeg hsα)
  have hMsub_deriv : HasDerivAt (fun u ↦ mgf X νPos u - mgf X νNeg u)
      (∫ y, f y * (-‖y - θ‖ ^ 2 * Real.exp (elevatedRateDiff σ β α * X y)) ∂μβ)
      (elevatedRateDiff σ β α) := by
    convert hMPos_deriv.sub hMNeg_deriv using 1
    rw [integral_withDensity_eq_integral_toReal_smul hfPos_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hfNeg_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hkern_meas : AEStronglyMeasurable
        (fun y ↦ -‖y - θ‖ ^ 2 * Real.exp (elevatedRateDiff σ β α * X y)) μβ :=
      (((continuous_id.sub continuous_const).norm.pow 2).measurable.neg.mul
        (Measurable.exp (((continuous_id.sub continuous_const).norm.pow 2).measurable.neg.const_mul
          _))).aestronglyMeasurable
    have hkern_bd : ∀ᵐ y ∂μβ,
        ‖-‖y - θ‖ ^ 2 * Real.exp (elevatedRateDiff σ β α * X y)‖ ≤
          1 + ((2 : ℕ).factorial : ℝ) / elevatedRateDiff σ β α ^ 2 :=
      Filter.Eventually.of_forall fun y ↦ by
        rw [norm_mul, norm_neg, Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact norm_pow_mul_exp_neg_sq_le hsα 2 ‖y - θ‖ (norm_nonneg _)
    have hintP : Integrable
        (fun y ↦ (ENNReal.ofReal (fPos y)).toReal •
          (X y * Real.exp (elevatedRateDiff σ β α * X y))) μβ := by
      refine (hfPos_int.bdd_mul hkern_meas hkern_bd).congr (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [X]; rw [ENNReal.toReal_ofReal (hfPos_nn y), smul_eq_mul, mul_comm]
    have hintN : Integrable
        (fun y ↦ (ENNReal.ofReal (fNeg y)).toReal •
          (X y * Real.exp (elevatedRateDiff σ β α * X y))) μβ := by
      refine (hfNeg_int.bdd_mul hkern_meas hkern_bd).congr (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [X]; rw [ENNReal.toReal_ofReal (hfNeg_nn y), smul_eq_mul, mul_comm]
    rw [← integral_sub hintP hintN]
    refine (integral_congr_ae (hf₀_ae.mono fun y hy ↦ ?_))
    dsimp only [fPos, fNeg, X]
    rw [ENNReal.toReal_ofReal (hfPos_nn y), ENNReal.toReal_ofReal (hfNeg_nn y),
      smul_eq_mul, smul_eq_mul, ← sub_mul, max_zero_sub_eq_self, ← hy]
  have hprod := hA_deriv.mul (hMsub_deriv.comp α hs_deriv)
  refine (hprod.congr_of_eventuallyEq hEq.symm).congr_deriv ?_
  have hfirst : -(n : ℝ) / (2 * (1 + α)) * ((1 + β) / (1 + α)) ^ ((n : ℝ) / 2) *
      (mgf X νPos (elevatedRateDiff σ β α) - mgf X νNeg (elevatedRateDiff σ β α)) =
      -(n : ℝ) / (2 * (1 + α)) * ∫ y, f y ∂elevatedNormalLaw θ σ α := by
    rw [mul_assoc, hVal α hα]
  have hsecond : ((1 + β) / (1 + α)) ^ ((n : ℝ) / 2) *
      ((∫ y, f y * (-‖y - θ‖ ^ 2 * Real.exp (elevatedRateDiff σ β α * X y)) ∂μβ) *
        (-1 / (2 * σ ^ 2 * (1 + α) ^ 2))) =
      (1 / (2 * σ ^ 2 * (1 + α) ^ 2)) *
        ∫ y, f y * ‖y - θ‖ ^ 2 ∂elevatedNormalLaw θ σ α := by
    rw [integral_elevatedNormalLaw_eq_ratio θ hσ hβ hα.1]
    have hrew : ((1 + β) / (1 + α)) ^ ((n : ℝ) / 2) *
        ((∫ y, f y * (-‖y - θ‖ ^ 2 * Real.exp (elevatedRateDiff σ β α * X y)) ∂μβ) *
          (-1 / (2 * σ ^ 2 * (1 + α) ^ 2))) =
        (1 / (2 * σ ^ 2 * (1 + α) ^ 2)) *
          ((-((1 + β) / (1 + α)) ^ ((n : ℝ) / 2)) *
            ∫ y, f y * (-‖y - θ‖ ^ 2 * Real.exp (elevatedRateDiff σ β α * X y)) ∂μβ) := by ring
    rw [hrew, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [X, elevatedDensityRatio]
    ring
  dsimp only [Function.comp_def] at hprod ⊢
  rw [hfirst, hsecond]

/-- Within-set Leibniz derivative formula on `[0, β)` for `t ↦ ∫ y, f y ∂elevatedNormalLaw θ σ t`
at any `α ∈ [0, β)`. -/
theorem hasDerivWithinAt_integral_elevatedNormalLaw {n : ℕ} {θ : Euc n} {σ β α : ℝ}
    {f : Euc n → ℝ} (hσ : σ ≠ 0) (hf : Integrable f (elevatedNormalLaw θ σ β))
    (hα : α ∈ Set.Ico 0 β) :
    HasDerivWithinAt (fun t ↦ ∫ y, f y ∂elevatedNormalLaw θ σ t)
      (-(n : ℝ) / (2 * (1 + α)) * (∫ y, f y ∂elevatedNormalLaw θ σ α) +
        (1 / (2 * σ ^ 2 * (1 + α) ^ 2)) *
          ∫ y, f y * ‖y - θ‖ ^ 2 ∂elevatedNormalLaw θ σ α) (Set.Ico 0 β) α :=
  (hasDerivAt_integral_elevatedNormalLaw hσ hf ⟨by linarith [hα.1], hα.2⟩).hasDerivWithinAt

/-- Closed-form `derivWithin` on `[0, β)` for `t ↦ ∫ y, f y ∂elevatedNormalLaw θ σ t`. -/
theorem derivWithin_integral_elevatedNormalLaw {n : ℕ} {θ : Euc n} {σ β α : ℝ}
    {f : Euc n → ℝ} (hσ : σ ≠ 0) (hf : Integrable f (elevatedNormalLaw θ σ β))
    (hα : α ∈ Set.Ico 0 β) :
    derivWithin (fun t ↦ ∫ y, f y ∂elevatedNormalLaw θ σ t) (Set.Ico 0 β) α =
      -(n : ℝ) / (2 * (1 + α)) * (∫ y, f y ∂elevatedNormalLaw θ σ α) +
        (1 / (2 * σ ^ 2 * (1 + α) ^ 2)) *
          ∫ y, f y * ‖y - θ‖ ^ 2 ∂elevatedNormalLaw θ σ α :=
  (hasDerivWithinAt_integral_elevatedNormalLaw hσ hf hα).derivWithin
    (uniqueDiffOn_Ico 0 β α hα)

/-! ### 2. Smoothness of noise-elevated quadratic risk -/

private lemma integrable_norm_sub_even_pow_elevatedNormalLaw {n : ℕ} (θ : Euc n) (σ β : ℝ)
    (m : ℕ) :
    Integrable (fun y : Euc n ↦ ‖y - θ‖ ^ (2 * m)) (elevatedNormalLaw θ σ β) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hmem : MemLp (fun y : Euc n ↦ y - θ) (2 * m : ℕ) (elevatedNormalLaw θ σ β) :=
      (IsGaussian.memLp_id (elevatedNormalLaw θ σ β) (2 * m : ℕ)
        (ENNReal.natCast_ne_top (2 * m))).sub (memLp_const θ)
    exact hmem.integrable_norm_pow (by positivity)

/-- Moment transfer from `‖g y‖ ^ 2` to squared estimation error `‖θ - g y‖ ^ 2` against
`‖y - θ‖ ^ (2 * m)` under `elevatedNormalLaw θ σ β`, via `‖θ - g y‖ ^ 2 ≤ 2 ‖θ‖ ^ 2 + 2 ‖g y‖ ^ 2`.
-/
theorem integrable_norm_sub_sq_elevatedNormalLaw {n : ℕ} {θ : Euc n} {σ β : ℝ} {m : ℕ}
    {g : Euc n → Euc n} (hg_meas : Measurable g)
    (hg : Integrable (fun y ↦ ‖g y‖ ^ 2 * ‖y - θ‖ ^ (2 * m)) (elevatedNormalLaw θ σ β)) :
    Integrable (fun y ↦ ‖θ - g y‖ ^ 2 * ‖y - θ‖ ^ (2 * m)) (elevatedNormalLaw θ σ β) := by
  have hdom : Integrable
      (fun y : Euc n ↦ 2 * ‖θ‖ ^ 2 * ‖y - θ‖ ^ (2 * m) + 2 * (‖g y‖ ^ 2 * ‖y - θ‖ ^ (2 * m)))
      (elevatedNormalLaw θ σ β) :=
    ((integrable_norm_sub_even_pow_elevatedNormalLaw θ σ β m).const_mul (2 * ‖θ‖ ^ 2)).add
      (hg.const_mul 2)
  have hmeas : Measurable (fun y : Euc n ↦ ‖θ - g y‖ ^ 2 * ‖y - θ‖ ^ (2 * m)) :=
    ((measurable_const.sub hg_meas).norm.pow_const 2).mul
      (((continuous_id.sub continuous_const).norm.pow (2 * m)).measurable)
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  have hnn : 0 ≤ ‖θ - g y‖ ^ 2 * ‖y - θ‖ ^ (2 * m) := by positivity
  rw [Real.norm_of_nonneg hnn]
  have htri : ‖θ - g y‖ ^ 2 ≤ 2 * ‖θ‖ ^ 2 + 2 * ‖g y‖ ^ 2 := by
    have h1 := norm_sub_le θ (g y)
    nlinarith [sq_nonneg (‖θ‖ - ‖g y‖), norm_nonneg (θ - g y)]
  calc
    ‖θ - g y‖ ^ 2 * ‖y - θ‖ ^ (2 * m)
      ≤ (2 * ‖θ‖ ^ 2 + 2 * ‖g y‖ ^ 2) * ‖y - θ‖ ^ (2 * m) :=
        mul_le_mul_of_nonneg_right htri (by positivity)
    _ = 2 * ‖θ‖ ^ 2 * ‖y - θ‖ ^ (2 * m) + 2 * (‖g y‖ ^ 2 * ‖y - θ‖ ^ (2 * m)) := by ring

/-- `C^∞` smoothness of `α ↦ elevatedRisk θ σ α g` on `[0, β)` under `MemLp g 2` at level `β > 0`.
-/
theorem contDiffOn_elevatedRisk_top {n : ℕ} {θ : Euc n} {σ β : ℝ} {g : Euc n → Euc n}
    (hβ : 0 < β) (hg : MemLp g 2 (elevatedNormalLaw θ σ β)) :
    ContDiffOn ℝ ∞ (fun α ↦ elevatedRisk θ σ α g) (Set.Ico 0 β) := by
  simp_rw [elevatedRisk_def]
  exact contDiffOn_integral_elevatedNormalLaw_top hβ ((memLp_const θ).sub hg).norm.integrable_sq

/-- Smoothness of order `k` on `[0, β)` for the noise-elevated risk `α ↦ elevatedRisk θ σ α g`
under `2m`-th polynomial-weighted second moments of `g` at level `β > 0`. -/
theorem contDiffOn_elevatedRisk {n : ℕ} {θ : Euc n} {σ β : ℝ} {k : ℕ} {g : Euc n → Euc n}
    (hβ : 0 < β) (hg_meas : Measurable g)
    (hg : ∀ m ≤ k, Integrable (fun y ↦ ‖g y‖ ^ 2 * ‖y - θ‖ ^ (2 * m)) (elevatedNormalLaw θ σ β)) :
    ContDiffOn ℝ k (fun α ↦ elevatedRisk θ σ α g) (Set.Ico 0 β) := by
  simp_rw [elevatedRisk_def]
  exact contDiffOn_integral_elevatedNormalLaw hβ
    (fun m hm ↦ integrable_norm_sub_sq_elevatedNormalLaw hg_meas (hg m hm))

end Papers.arxiv_2111_09447
