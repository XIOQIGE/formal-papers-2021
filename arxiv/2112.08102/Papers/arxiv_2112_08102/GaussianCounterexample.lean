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

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Papers.arxiv_2112_08102.GaussianCounterexample1D
import Papers.arxiv_2112_08102.MultivariateGaussian
import Papers.arxiv_2112_08102.OneDimLogistic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Non-Vacuity and Formal Disproofs for Proposition 4 and Theorem 1

This module lifts the 1D `N(30, 1)` Gaussian counterexample from
`Papers.arxiv_2112_08102.GaussianCounterexample1D` to 2D and establishes the public standing
non-vacuity witness and disproof theorems under standard Lean axioms only:

- In 1D, with clean class distributions `X₁* ~ N(30, 1)`, `X₀* ~ N(-30, 1)`, equal class priors
  `p₁* = p₀* = 1/2`, and label-independent mislabelling probability `q = 1/50 < 1/2`, the clean
  logistic MLE is uniquely `ŝ* = 30`, yet for **no** `b > 0` (nor `b = 0` or the `b ↓ 0` noisy
  logistic limit) is `30` a global maximizer of the DRFit objective (`refute_prop_uniqueness`).
- In 2D (`EuclideanSpace ℝ (Fin 2)`), with `μ = onesVec (Fin 2)`, `cov = (1/450 : ℝ) • 1`, and
  `q = 1/50`, the clean MLE is uniquely `ŝ* = cov⁻¹ μ = 450 • onesVec (Fin 2)`, yet for **no**
  `b ∈ (0, 1)` (nor `b = 0` or the `b ↓ 0` noisy logistic limit) is `ŝ*` a global maximizer of
  the DRFit objective (`refute_thm_exactly_right_multivariate`).

## Main declarations

- `Papers.arxiv_2112_08102.nonvacuity_standing_hypotheses`
- `Papers.arxiv_2112_08102.exists_prop_overestimate_b_one_counterexample`
- `Papers.arxiv_2112_08102.refute_prop_uniqueness`
- `Papers.arxiv_2112_08102.refute_thm_exactly_right_multivariate`

## Source correspondence

- Section 4, Proposition 3 (`\label{prop:overestimate}`, `main.tex:354-357`), Proposition 4
  (`\label{prop:uniqueness}`, `main.tex:385-387`), and Theorem 1
  (`\label{thm:exactly_right_multivariate}`, `main.tex:514-524`).

## Formalization Notes

- Exhibits a standing-hypothesis witness (`exists_prop_overestimate_b_one_counterexample`) for the
  `b = 1` boundary omission in `Proposition 3` (`\label{prop:overestimate}`, `main.tex:354-357`).
- Refutes `Proposition 4` (`\label{prop:uniqueness}`, `main.tex:385-387`) via
  `refute_prop_uniqueness`, and refutes `Theorem 1` part (i) / half-line / `b*` claim
  (`\label{thm:exactly_right_multivariate}`, `main.tex:514-524`) via
  `refute_thm_exactly_right_multivariate`; see `README.md#formalization-notes`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2112_08102

section Multivariate2DLift

private noncomputable def ceCov : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 450 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private noncomputable def ceμ₂s₁ : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian (onesVec (Fin 2)) ceCov

private noncomputable def ceμ₂s₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian (-onesVec (Fin 2)) ceCov

private noncomputable def ceμ₂Noisy : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal (49 / 50) • ceμ₂s₁ + ENNReal.ofReal (1 / 50) • ceμ₂s₀

private lemma ceCov_posDef : ceCov.PosDef :=
  Matrix.PosDef.one.smul (by norm_num)

private lemma ceCov_inv : ceCov⁻¹ = (450 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [ceCov, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
  norm_num

private lemma ceCov_inv_toEuclideanLin_onesVec :
    ceCov⁻¹.toEuclideanLin (onesVec (Fin 2)) = (450 : ℝ) • onesVec (Fin 2) := by
  ext i
  rw [ceCov_inv]
  simp [Matrix.toEuclideanLin]

private lemma onesVec_fin2_ne_zero : onesVec (Fin 2) ≠ 0 := by
  intro h
  have h0 : onesVec (Fin 2) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (· 0) h
  simp at h0

private lemma ceμ₂s₁_map_neg : ceμ₂s₁.map Neg.neg = ceμ₂s₀ := by
  simpa [ceμ₂s₁, ceμ₂s₀, show (fun x : EuclideanSpace ℝ (Fin 2) ↦
    (0 : EuclideanSpace ℝ (Fin 2)) + (-1 : ℝ) • x) = Neg.neg by ext x; simp] using
    TauCeti.Probability.map_add_smul_multivariateGaussian (onesVec (Fin 2))
      ceCov_posDef.posSemidef 0 (-1)

private lemma ce2d_map_w0_pos :
    ceμ₂s₁.map (fun x ↦ ⟪(15 : ℝ) • onesVec (Fin 2), x⟫) = gaussianReal 30 1 := by
  have hm := multivariateGaussian_map_inner (onesVec (Fin 2)) ceCov_posDef.posSemidef
    ((15 : ℝ) • onesVec (Fin 2))
  have hmean : ⟪(15 : ℝ) • onesVec (Fin 2), onesVec (Fin 2)⟫ = 30 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp; norm_num
  have hvar : (((15 : ℝ) • onesVec (Fin 2)).ofLp ⬝ᵥ ceCov *ᵥ
      ((15 : ℝ) • onesVec (Fin 2)).ofLp).toNNReal = 1 := by
    have hval : ((15 : ℝ) • onesVec (Fin 2)).ofLp ⬝ᵥ ceCov *ᵥ
        ((15 : ℝ) • onesVec (Fin 2)).ofLp = 1 := by
      simp [ceCov, dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    rw [hval]
    exact Real.toNNReal_one
  rw [hmean, hvar] at hm
  exact hm

private lemma ce2d_map_w0_neg :
    ceμ₂s₀.map (fun x ↦ ⟪(15 : ℝ) • onesVec (Fin 2), x⟫) = gaussianReal (-30) 1 := by
  have hm := multivariateGaussian_map_inner (-onesVec (Fin 2)) ceCov_posDef.posSemidef
    ((15 : ℝ) • onesVec (Fin 2))
  have hmean : ⟪(15 : ℝ) • onesVec (Fin 2), -onesVec (Fin 2)⟫ = -30 := by
    rw [inner_neg_right, PiLp.inner_apply, Fin.sum_univ_two]
    simp; norm_num
  have hvar : (((15 : ℝ) • onesVec (Fin 2)).ofLp ⬝ᵥ ceCov *ᵥ
      ((15 : ℝ) • onesVec (Fin 2)).ofLp).toNNReal = 1 := by
    have hval : ((15 : ℝ) • onesVec (Fin 2)).ofLp ⬝ᵥ ceCov *ᵥ
        ((15 : ℝ) • onesVec (Fin 2)).ofLp = 1 := by
      simp [ceCov, dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    rw [hval]
    exact Real.toNNReal_one
  rw [hmean, hvar] at hm
  exact hm

private lemma ce2d_projection {b : ℝ} (hb : 0 ≤ b) (a : ℝ) :
    multivariateDRFitExpObj ceμ₂Noisy b (a • onesVec (Fin 2)) =
      drfitSymmOneDimExp ceμ₁ b (a / 15) := by
  let w₀ : EuclideanSpace ℝ (Fin 2) := (15 : ℝ) • onesVec (Fin 2)
  have hint_m : ∀ μ : EuclideanSpace ℝ (Fin 2),
      Integrable (fun x ↦ (Real.sigmoid (2 * ⟪a • onesVec (Fin 2), x⟫)) ^ b)
        (multivariateGaussian μ ceCov) := fun μ ↦
    (integrable_const (1 : ℝ)).mono'
      (((_root_.continuous_sigmoid.comp (by fun_prop)).rpow_const
        fun _ ↦ Or.inr hb).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)]
        exact Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hb)
  have hinner (x : EuclideanSpace ℝ (Fin 2)) :
      2 * ⟪a • onesVec (Fin 2), x⟫ = 2 * (a / 15) * ⟪w₀, x⟫ := by
    dsimp only [w₀]
    rw [real_inner_smul_left, real_inner_smul_left]
    ring
  have hae_y (s : ℝ) (μ : Measure ℝ) :
      AEStronglyMeasurable (fun y : ℝ ↦ (Real.sigmoid (2 * s * y)) ^ b) μ :=
    ((_root_.continuous_sigmoid.comp (by fun_prop)).rpow_const
      fun _ ↦ Or.inr hb).aestronglyMeasurable
  have hint₁ : Integrable (fun x ↦ (Real.sigmoid (2 * ⟪a • onesVec (Fin 2), x⟫)) ^ b)
      (ENNReal.ofReal (49 / 50) • ceμ₂s₁) :=
    (hint_m (onesVec (Fin 2))).smul_measure ENNReal.ofReal_ne_top
  have hint₀ : Integrable (fun x ↦ (Real.sigmoid (2 * ⟪a • onesVec (Fin 2), x⟫)) ^ b)
      (ENNReal.ofReal (1 / 50) • ceμ₂s₀) :=
    (hint_m (-onesVec (Fin 2))).smul_measure ENNReal.ofReal_ne_top
  rw [multivariateDRFitExpObj_def]
  dsimp only [ceμ₂Noisy]
  rw [integral_add_measure hint₁ hint₀, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, smul_eq_mul]
  simp_rw [hinner]
  have h1 : ∫ x, (Real.sigmoid (2 * (a / 15) * ⟪w₀, x⟫)) ^ b ∂ceμ₂s₁ =
      ∫ y, (Real.sigmoid (2 * (a / 15) * y)) ^ b ∂(gaussianReal 30 1) := by
    rw [← ce2d_map_w0_pos, integral_map (by fun_prop) (hae_y (a / 15) _)]
  have h2 : ∫ x, (Real.sigmoid (2 * (a / 15) * ⟪w₀, x⟫)) ^ b ∂ceμ₂s₀ =
      ∫ y, (Real.sigmoid (-2 * (a / 15) * y)) ^ b ∂(gaussianReal 30 1) := by
    have hlhs : ∫ x, (Real.sigmoid (2 * (a / 15) * ⟪w₀, x⟫)) ^ b ∂ceμ₂s₀ =
        ∫ y, (Real.sigmoid (2 * (a / 15) * y)) ^ b ∂(gaussianReal (-30) 1) := by
      rw [← ce2d_map_w0_neg, integral_map (by fun_prop) (hae_y (a / 15) _)]
    rw [hlhs, ← gaussianReal_map_neg,
      integral_map measurable_neg.aemeasurable (hae_y (a / 15) _)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    ring_nf
  rw [h1, h2, drfitSymmOneDimExp_ceμ₁_eq hb (a / 15)]

private lemma ce2d_noisy_logistic_not_max :
    ¬ IsMaxOn (multivariateCleanLogLik ceμ₂Noisy) Set.univ
      (ceCov⁻¹.toEuclideanLin (onesVec (Fin 2))) := by
  intro hmax
  let sStar := ceCov⁻¹.toEuclideanLin (onesVec (Fin 2))
  let v := onesVec (Fin 2)
  let L₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun s ↦ multivariateCleanLogLik ceμ₂s₁ s
  have hL₁_eq (s : EuclideanSpace ℝ (Fin 2)) :
      multivariateCleanLogLik ceμ₂s₀ s = L₁ (-s) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.log (Real.sigmoid (2 * ⟪s, x⟫))) :=
      (_root_.continuous_sigmoid.comp (continuous_const.mul
        (continuous_const.inner continuous_id))).log fun _ ↦ (Real.sigmoid_pos _).ne'
    rw [multivariateCleanLogLik_def, ← ceμ₂s₁_map_neg,
      integral_map measurable_neg.aemeasurable hcont.aestronglyMeasurable]
    simp only [L₁, multivariateCleanLogLik_def, inner_neg_left, inner_neg_right]
  have hNoisy_eq (s : EuclideanSpace ℝ (Fin 2)) :
      multivariateCleanLogLik ceμ₂Noisy s =
        (49 / 50 : ℝ) * L₁ s + (1 / 50 : ℝ) * L₁ (-s) := by
    have hint_s : ∀ μ₀ : EuclideanSpace ℝ (Fin 2),
        Integrable (fun x ↦ Real.log (Real.sigmoid (2 * ⟪s, x⟫)))
          (multivariateGaussian μ₀ ceCov) := fun μ₀ ↦ by
      have hlog : ∀ x : EuclideanSpace ℝ (Fin 2),
          |Real.log (Real.sigmoid (2 * ⟪s, x⟫))| ≤ 2 * |⟪s, x⟫| + Real.log 2 := by
        intro x
        have hpos : 0 < Real.exp ⟪s, x⟫ + Real.exp (-⟪s, x⟫) := by positivity
        have hsig : Real.sigmoid (2 * ⟪s, x⟫) =
            Real.exp ⟪s, x⟫ / (Real.exp ⟪s, x⟫ + Real.exp (-⟪s, x⟫)) := by
          rw [Real.sigmoid_def, eq_div_iff (by positivity),
            ← show Real.exp ⟪s, x⟫ * (1 + Real.exp (-(2 * ⟪s, x⟫))) =
              Real.exp ⟪s, x⟫ + Real.exp (-⟪s, x⟫) by
                rw [mul_add, mul_one, ← Real.exp_add]; congr 1; ring_nf]
          field_simp
        have hlog_eq : Real.log (Real.sigmoid (2 * ⟪s, x⟫)) =
            ⟪s, x⟫ - Real.log (Real.exp ⟪s, x⟫ + Real.exp (-⟪s, x⟫)) := by
          rw [hsig, Real.log_div (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
        have hub : Real.exp ⟪s, x⟫ + Real.exp (-⟪s, x⟫) ≤ 2 * Real.exp |⟪s, x⟫| := by
          linarith [Real.exp_le_exp.mpr (le_abs_self ⟪s, x⟫),
            Real.exp_le_exp.mpr (neg_le_abs ⟪s, x⟫)]
        have hlog_le := (Real.log_le_log hpos hub).trans_eq
          (by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp])
        rw [abs_of_nonpos (Real.log_nonpos (Real.sigmoid_pos _).le (Real.sigmoid_le_one _)),
          hlog_eq]
        linarith [neg_le_abs ⟪s, x⟫]
      have hint_in : Integrable (fun x ↦ ⟪s, x⟫) (multivariateGaussian μ₀ ceCov) := by
        simpa [innerSL_apply_apply] using IsGaussian.integrable_dual _ (innerSL ℝ s)
      refine ((hint_in.abs.const_mul 2).add (integrable_const (Real.log 2))).mono' ?_
        (Eventually.of_forall fun x ↦ ?_)
      · exact ((_root_.continuous_sigmoid.comp (continuous_const.mul
          (continuous_const.inner continuous_id))).log
            fun _ ↦ (Real.sigmoid_pos _).ne').aestronglyMeasurable
      · rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; exact hlog x
    have hint₁ : Integrable (fun x ↦ Real.log (Real.sigmoid (2 * ⟪s, x⟫)))
        (ENNReal.ofReal (49 / 50) • ceμ₂s₁) :=
      (hint_s (onesVec (Fin 2))).smul_measure ENNReal.ofReal_ne_top
    have hint₀ : Integrable (fun x ↦ Real.log (Real.sigmoid (2 * ⟪s, x⟫)))
        (ENNReal.ofReal (1 / 50) • ceμ₂s₀) :=
      (hint_s (-onesVec (Fin 2))).smul_measure ENNReal.ofReal_ne_top
    rw [multivariateCleanLogLik_def]
    dsimp only [ceμ₂Noisy]
    rw [integral_add_measure hint₁ hint₀, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      smul_eq_mul, smul_eq_mul, ← multivariateCleanLogLik_def, ← multivariateCleanLogLik_def,
      hL₁_eq]
  have hd1 := hasDerivAt_multivariateCleanLogLik_add_smul (onesVec (Fin 2)) ceCov sStar v
  have hm1 : IsMaxOn (fun t : ℝ ↦ L₁ (sStar + t • v)) Set.univ (0 : ℝ) := by
    intro t _
    dsimp only [L₁, ceμ₂s₁, Set.mem_ofPred_eq]
    rw [zero_smul, add_zero]
    exact (thm_exactly_right_clean_mle_onesVec ceCov_posDef).1 (Set.mem_univ (sStar + t • v))
  have hd1_zero : ⟪v, onesVec (Fin 2)⟫ - ∫ x, ⟪v, x⟫ * Real.tanh ⟪sStar, x⟫ ∂ceμ₂s₁ = 0 :=
    (hm1.isLocalMax Filter.univ_mem).hasDerivAt_eq_zero hd1
  have hneg_deriv : HasDerivAt (fun t : ℝ ↦ L₁ (-(sStar + t • v)))
      (-(⟪v, onesVec (Fin 2)⟫ + ∫ x, ⟪v, x⟫ * Real.tanh ⟪sStar, x⟫ ∂ceμ₂s₁)) 0 := by
    have hd2 := hasDerivAt_multivariateCleanLogLik_add_smul (onesVec (Fin 2)) ceCov (-sStar) (-v)
    have heq_fn : (fun t : ℝ ↦ multivariateCleanLogLik ceμ₂s₁ (-sStar + t • (-v))) =
        fun t ↦ L₁ (-(sStar + t • v)) := by
      ext t; dsimp only [L₁]; congr 1; module
    change HasDerivAt (fun t : ℝ ↦ multivariateCleanLogLik ceμ₂s₁ (-sStar + t • (-v)))
      (⟪-v, onesVec (Fin 2)⟫ - ∫ x, ⟪-v, x⟫ * Real.tanh ⟪-sStar, x⟫ ∂ceμ₂s₁) 0 at hd2
    rw [heq_fn] at hd2
    refine hd2.congr_deriv ?_
    simp_rw [inner_neg_left, Real.tanh_neg, neg_mul, mul_neg, neg_neg]
    dsimp only [ceμ₂s₁]
    ring
  have hnoisy_deriv : HasDerivAt (fun t : ℝ ↦ multivariateCleanLogLik ceμ₂Noisy (sStar + t • v))
      ((49 / 50 : ℝ) * (⟪v, onesVec (Fin 2)⟫ - ∫ x, ⟪v, x⟫ * Real.tanh ⟪sStar, x⟫ ∂ceμ₂s₁) +
        (1 / 50 : ℝ) * (-(⟪v, onesVec (Fin 2)⟫ +
          ∫ x, ⟪v, x⟫ * Real.tanh ⟪sStar, x⟫ ∂ceμ₂s₁))) 0 := by
    have heq : (fun t : ℝ ↦ multivariateCleanLogLik ceμ₂Noisy (sStar + t • v)) =
        fun t ↦ (49 / 50 : ℝ) * L₁ (sStar + t • v) + (1 / 50 : ℝ) * L₁ (-(sStar + t • v)) :=
      funext fun t ↦ hNoisy_eq (sStar + t • v)
    rw [heq]
    exact (hd1.const_mul (49 / 50 : ℝ)).add (hneg_deriv.const_mul (1 / 50 : ℝ))
  have hm_noisy : IsMaxOn (fun t : ℝ ↦ multivariateCleanLogLik ceμ₂Noisy (sStar + t • v))
      Set.univ (0 : ℝ) := by
    intro t _
    simpa using hmax (Set.mem_univ (sStar + t • v))
  have hzero := (hm_noisy.isLocalMax Filter.univ_mem).hasDerivAt_eq_zero hnoisy_deriv
  have hvv : ⟪v, onesVec (Fin 2)⟫ = 2 := by
    dsimp [v]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; norm_num
  linarith

private lemma ce_prop_overestimate_ge_one {b : ℝ} (hb : 1 ≤ b) :
    ¬ ∃ s : ℝ, IsMaxOn (drfitOneDimLogObj (1 / 2) (1 / 2) ceμ₁ ceμ₀ b) Set.univ s := by
  have h1 := ceμ₁_isProb
  have h0 := ceμ₀_isProb
  have hint₁ : Integrable (fun x ↦ (1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 x +
      (1 / 50 : ℝ) * gaussianPDFReal 30 1 (-x)) :=
    (((integrable_gaussianPDFReal 30 1).const_mul _).add
      ((integrable_gaussianPDFReal 30 1).comp_neg.const_mul _)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply])
  have hint₀ : Integrable (fun x ↦ (1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 (-x) +
      (1 / 50 : ℝ) * gaussianPDFReal 30 1 (- -x)) :=
    (((integrable_gaussianPDFReal 30 1).comp_neg.const_mul _).add
      ((integrable_gaussianPDFReal 30 1).const_mul _)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; rw [neg_neg])
  have hpos_int : 0 < ∫ x in Set.Ioi (0 : ℝ),
      (((1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 x +
          (1 / 50 : ℝ) * gaussianPDFReal 30 1 (-x)) -
        ((1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 (-x) +
          (1 / 50 : ℝ) * gaussianPDFReal 30 1 (- -x))) := by
    have hsub : (fun x ↦ ((1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 x +
          (1 / 50 : ℝ) * gaussianPDFReal 30 1 (-x)) -
        ((1 - (1 / 50 : ℝ)) * gaussianPDFReal 30 1 (-x) +
          (1 / 50 : ℝ) * gaussianPDFReal 30 1 (- -x))) = fun x ↦
        (24 / 25 : ℝ) * (gaussianPDFReal 30 1 x - gaussianPDFReal 30 1 (-x)) := by
      ext x; simp only [neg_neg]; ring
    have hint_diff : IntegrableOn (fun x ↦
        (24 / 25 : ℝ) * (gaussianPDFReal 30 1 x - gaussianPDFReal 30 1 (-x)))
        (Set.Ioi 0) :=
      (((integrable_gaussianPDFReal 30 1).sub
        (integrable_gaussianPDFReal 30 1).comp_neg).const_mul _).integrableOn
    rw [hsub]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_diff).mpr ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_)
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (gaussianPDFReal_30_1_asym hx).le)
    · have hsup : Function.support (fun x ↦
          (24 / 25 : ℝ) * (gaussianPDFReal 30 1 x - gaussianPDFReal 30 1 (-x))) ∩
          Set.Ioi 0 = Set.Ioi 0 := by
        ext x
        refine ⟨fun hx ↦ hx.2, fun hx ↦ ⟨?_, hx⟩⟩
        exact (mul_pos (by norm_num) (sub_pos.mpr (gaussianPDFReal_30_1_asym hx))).ne'
      rw [hsup, Real.volume_Ioi]
      simp
  exact prop_overestimate_strict (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun x ↦ add_nonneg (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _)))
    (fun x ↦ add_nonneg (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _)))
    hint₁ hint₀ ceμ₁_def ceμ₀_def
    (fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hgt
      · simp
      · have hle := (gaussianPDFReal_30_1_asym hgt).le; simp only [neg_neg]; nlinarith)
    (fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hgt
      · simp
      · have hle := (gaussianPDFReal_30_1_asym hgt).le; simp only [neg_neg]; nlinarith)
    (Or.inr ⟨hb, Or.inl (by simpa only [neg_neg] using hpos_int)⟩)

end Multivariate2DLift

section PublicRefutations

/-- **Standing-hypothesis non-vacuity witness**: jointly inhabits both the one-dimensional
symmetric uniqueness hypotheses (`IsSymmetricUniquenessSetting` on `N(30, 1)` with `q = 1/50`) and
the multivariate Gaussian hypotheses of Theorem 1 (on `EuclideanSpace ℝ (Fin 2)` with
`μ = onesVec (Fin 2)`, `cov = (1/450 : ℝ) • 1`, `q = 1/50`). -/
theorem nonvacuity_standing_hypotheses :
    let q : ℝ := 1 / 50
    let f₁s : ℝ → ℝ := gaussianPDFReal 30 1
    let f₀s : ℝ → ℝ := fun x ↦ f₁s (-x)
    let f₁ : ℝ → ℝ := fun x ↦ (1 - q) * f₁s x + q * f₁s (-x)
    let f₀ : ℝ → ℝ := fun x ↦ f₁ (-x)
    let μ₁s : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₁s x))
    let μ₀s : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₀s x))
    let μ₁ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))
    let μ₀ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x))
    let μX : Measure ℝ := ENNReal.ofReal (1 / 2) • μ₁s + ENNReal.ofReal (1 / 2) • μ₀s
    let cov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 450 : ℝ) • 1
    let μ₂s₁ := multivariateGaussian (onesVec (Fin 2)) cov
    let μ₂s₀ := multivariateGaussian (-onesVec (Fin 2)) cov
    IsSymmetricUniquenessSetting q f₁s f₀s f₁ f₀ μ₁s μ₀s μ₁ μ₀ μX ∧
      cov.PosDef ∧
      onesVec (Fin 2) ≠ 0 ∧
      μ₂s₁.map Neg.neg = μ₂s₀ ∧
      ∫ x, x ∂μ₂s₁ = onesVec (Fin 2) := by
  dsimp only
  rw [← ceμ₁s_def, ← ceμ₀s_def, ← ceμ₁_def, ← ceμ₀_def, ← ceμX_def]
  exact ⟨ce_isSymmetricUniquenessSetting, ceCov_posDef, onesVec_fin2_ne_zero, ceμ₂s₁_map_neg,
    integral_id_multivariateGaussian⟩

/-- **Disproof of Proposition 4 (`\label{prop:uniqueness}`, `main.tex:385-387`)**:
on the concrete Gaussian model `X₁* ~ N(30, 1)`, `X₀* ~ N(-30, 1)`, `p₁* = p₀* = 1/2`, and
label-independent mislabelling probability `q = 1/50 < 1/2`:

1. All hypotheses of `IsSymmetricUniquenessSetting` hold.
2. `ŝ* = 30` is the unique global maximizer of the clean population logistic log-likelihood.
3. For every `b > 0`, `30` is **not** a global maximizer of either `drfitOneDimLogObj` or
   `drfitSymmOneDimExp`; for every `b ≥ 1`, no finite maximizer exists at all; and for any choice
   function `s_hat : ℝ → ℝ` selecting global maximizers on `(0, 1)`, no `b* ∈ (0, 1)` (nor
   `b* > 1`, nor `b* = 0`, nor the `b ↓ 0` noisy logistic limit) satisfies `s_hat b* = 30`. -/
theorem refute_prop_uniqueness :
    let q : ℝ := 1 / 50
    let f₁s : ℝ → ℝ := gaussianPDFReal 30 1
    let f₀s : ℝ → ℝ := fun x ↦ f₁s (-x)
    let f₁ : ℝ → ℝ := fun x ↦ (1 - q) * f₁s x + q * f₁s (-x)
    let f₀ : ℝ → ℝ := fun x ↦ f₁ (-x)
    let μ₁s : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₁s x))
    let μ₀s : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₀s x))
    let μ₁ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))
    let μ₀ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x))
    let μX : Measure ℝ := ENNReal.ofReal (1 / 2) • μ₁s + ENNReal.ofReal (1 / 2) • μ₀s
    let Lclean := logisticPopLogLik ((1 / 2) * ∫ x, x ∂μ₁s - (1 / 2) * ∫ x, x ∂μ₀s) μX
    let Lnoisy := logisticPopLogLik ((1 / 2) * ∫ x, x ∂μ₁ - (1 / 2) * ∫ x, x ∂μ₀) μX
    IsSymmetricUniquenessSetting q f₁s f₀s f₁ f₀ μ₁s μ₀s μ₁ μ₀ μX ∧
      (IsMaxOn Lclean Set.univ 30 ∧ ∀ s, IsMaxOn Lclean Set.univ s → s = 30) ∧
      (∀ b > (0 : ℝ), ¬ IsMaxOn (drfitOneDimLogObj (1 / 2) (1 / 2) μ₁ μ₀ b) Set.univ 30) ∧
      (∀ b > (0 : ℝ), ¬ IsMaxOn (drfitSymmOneDimExp μ₁ b) Set.univ 30) ∧
      (∀ b ≥ (1 : ℝ), ¬ ∃ s : ℝ, IsMaxOn (drfitOneDimLogObj (1 / 2) (1 / 2) μ₁ μ₀ b) Set.univ s) ∧
      (∀ s_hat : ℝ → ℝ,
        (∀ b ∈ Set.Ioo (0 : ℝ) 1,
          IsMaxOn (drfitOneDimLogObj (1 / 2) (1 / 2) μ₁ μ₀ b) Set.univ (s_hat b)) →
        ¬ ∃ bStar ∈ Set.Ioo (0 : ℝ) 1, s_hat bStar = 30) ∧
      (∀ s : ℝ, drfitOneDimLogObj (1 / 2) (1 / 2) μ₁ μ₀ 0 s = 0) ∧
      ¬ IsMaxOn Lnoisy Set.univ 30 := by
  dsimp only
  rw [← ceμ₁s_def, ← ceμ₀s_def, ← ceμ₁_def, ← ceμ₀_def, ← ceμX_def]
  have hsymm := ce_isSymmetricUniquenessSetting
  have hclean := ce_clean_mle_eq_30
  have hno_exp : ∀ b > (0 : ℝ), ¬ IsMaxOn (drfitSymmOneDimExp ceμ₁ b) Set.univ 30 := by
    intro b hb hmax
    rcases le_or_gt b (17 / 20) with hb_lo | hb_hi
    · exact (gaussian30_drfitSymmOneDimExp_part1 hb hb_lo).not_ge
        (hmax (Set.mem_univ (3 / 2)))
    · rcases lt_or_ge b 1 with _hb_lt1 | hb_ge1
      · obtain ⟨s, _, hs⟩ := gaussian30_drfitSymmOneDimExp_part2 hb_hi.le
        exact hs.not_ge (hmax (Set.mem_univ s))
      · refine ce_prop_overestimate_ge_one hb_ge1 ⟨30, fun s _ ↦ ?_⟩
        have hle : drfitSymmOneDimExp ceμ₁ b s ≤ drfitSymmOneDimExp ceμ₁ b 30 :=
          hmax (Set.mem_univ s)
        change drfitOneDimLogObj (1 / 2) (1 / 2) ceμ₁ ceμ₀ b s ≤
          drfitOneDimLogObj (1 / 2) (1 / 2) ceμ₁ ceμ₀ b 30
        rw [drfitOneDimLogObj_ce_eq hb.le s, drfitOneDimLogObj_ce_eq hb.le 30]
        exact Real.log_le_log (drfitSymmOneDimExp_ceμ₁_pos hb.le s) hle
  have hno_log_b : ∀ b > (0 : ℝ),
      ¬ IsMaxOn (drfitOneDimLogObj (1 / 2) (1 / 2) ceμ₁ ceμ₀ b) Set.univ 30 := by
    intro b hb hmax
    apply hno_exp b hb
    intro s _
    have hlog : drfitOneDimLogObj (1 / 2) (1 / 2) ceμ₁ ceμ₀ b s ≤
        drfitOneDimLogObj (1 / 2) (1 / 2) ceμ₁ ceμ₀ b 30 := hmax (Set.mem_univ s)
    rw [drfitOneDimLogObj_ce_eq hb.le s, drfitOneDimLogObj_ce_eq hb.le 30] at hlog
    exact (Real.log_le_log_iff (drfitSymmOneDimExp_ceμ₁_pos hb.le s)
      (drfitSymmOneDimExp_ceμ₁_pos hb.le 30)).mp hlog
  have hb0_const : ∀ s : ℝ, drfitOneDimLogObj (1 / 2) (1 / 2) ceμ₁ ceμ₀ 0 s = 0 := by
    intro s
    have h1 := ceμ₁_isProb
    have h0 := ceμ₀_isProb
    simp [drfitOneDimLogObj_def]
  have hnoisy_not_max : ¬ IsMaxOn (logisticPopLogLik ((1 / 2) * ∫ x, x ∂ceμ₁ -
      (1 / 2) * ∫ x, x ∂ceμ₀) ceμX) Set.univ 30 := by
    intro hmax
    have hset := (isSymmetricUniquenessSetting_def _ _ _ _ _ _ _ _ _ _).mp hsymm
    exact (prop_underestimate hset.1 hmax hclean.1).ne rfl
  refine ⟨hsymm, hclean, hno_log_b, hno_exp, fun _ hb ↦ ce_prop_overestimate_ge_one hb,
    fun s_hat hs_hat ⟨b, hb, hEq⟩ ↦ hno_log_b b hb.1 (hEq ▸ hs_hat b hb),
    hb0_const, hnoisy_not_max⟩

/-- **Disproof of Theorem 1 (`\label{thm:exactly_right_multivariate}`, `main.tex:514-524`)**:
on `EuclideanSpace ℝ (Fin 2)` with `μ = onesVec (Fin 2)`, `cov = (1/450 : ℝ) • 1`, and
`q = 1/50 < 1/2`:

1. All multivariate Gaussian hypotheses of Theorem 1 hold (`cov.PosDef`, `μ ≠ 0`,
   `X₀* =_d -X₁*`, `E[X₁*] = μ`).
2. `ŝ* = cov⁻¹ μ = 450 • onesVec (Fin 2)` uniquely maximizes clean `multivariateCleanLogLik`
   (Theorem 1(ii)).
3. For every `b ∈ (0, 1)`, `ŝ*` is **not** a global maximizer of `multivariateDRFitLogObj` or
   `multivariateDRFitExpObj`; hence no curve `c_hat b • u` of global maximizers can satisfy
   `∃ b* ∈ (0, 1), c_hat b* • u = ŝ*` (nor does `b = 0` give a unique MLE or the `b ↓ 0` noisy
   logistic limit attain `ŝ*`). -/
theorem refute_thm_exactly_right_multivariate :
    let q : ℝ := 1 / 50
    let p : ℝ := 1 - q
    let μ : EuclideanSpace ℝ (Fin 2) := onesVec (Fin 2)
    let cov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 450 : ℝ) • 1
    let μ₂s₁ := multivariateGaussian μ cov
    let μ₂s₀ := multivariateGaussian (-μ) cov
    let μ₂_noisy := ENNReal.ofReal p • μ₂s₁ + ENNReal.ofReal q • μ₂s₀
    let sStar := cov⁻¹.toEuclideanLin μ
    let u := gaussianNormalizedDir cov μ
    cov.PosDef ∧
      μ ≠ 0 ∧
      μ₂s₁.map Neg.neg = μ₂s₀ ∧
      ∫ x, x ∂μ₂s₁ = μ ∧
      (IsMaxOn (multivariateCleanLogLik μ₂s₁) Set.univ sStar ∧
        ∀ s, IsMaxOn (multivariateCleanLogLik μ₂s₁) Set.univ s → s = sStar) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1,
        ¬ IsMaxOn (multivariateDRFitLogObj μ₂_noisy b) Set.univ sStar) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1,
        ¬ IsMaxOn (multivariateDRFitExpObj μ₂_noisy b) Set.univ sStar) ∧
      (∀ c_hat : ℝ → ℝ,
        (∀ b ∈ Set.Ioo (0 : ℝ) 1,
          IsMaxOn (multivariateDRFitLogObj μ₂_noisy b) Set.univ (c_hat b • u)) →
        ¬ ∃ bStar ∈ Set.Ioo (0 : ℝ) 1, c_hat bStar • u = sStar) ∧
      (∀ s : EuclideanSpace ℝ (Fin 2), multivariateDRFitLogObj μ₂_noisy 0 s = 0) ∧
      ¬ IsMaxOn (multivariateCleanLogLik μ₂_noisy) Set.univ sStar := by
  have hp_eq : (1 - (1 / 50 : ℝ)) = 49 / 50 := by norm_num
  have hm_clean := thm_exactly_right_clean_mle_onesVec ceCov_posDef
  have hno_exp : ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      ¬ IsMaxOn (multivariateDRFitExpObj ceμ₂Noisy b) Set.univ
        (ceCov⁻¹.toEuclideanLin (onesVec (Fin 2))) := by
    intro b hb hmax
    rw [ceCov_inv_toEuclideanLin_onesVec] at hmax
    rcases le_or_gt b (17 / 20) with hb_lo | hb_hi
    · have hpt : multivariateDRFitExpObj ceμ₂Noisy b ((45 / 2 : ℝ) • onesVec (Fin 2)) ≤
          multivariateDRFitExpObj ceμ₂Noisy b ((450 : ℝ) • onesVec (Fin 2)) :=
        hmax (Set.mem_univ ((45 / 2 : ℝ) • onesVec (Fin 2)))
      rw [ce2d_projection hb.1.le (45 / 2), ce2d_projection hb.1.le 450] at hpt
      norm_num at hpt
      exact (gaussian30_drfitSymmOneDimExp_part1 hb.1 hb_lo).not_ge hpt
    · obtain ⟨s, _, hs_lt⟩ := gaussian30_drfitSymmOneDimExp_part2 hb_hi.le
      have hpt : multivariateDRFitExpObj ceμ₂Noisy b ((15 * s : ℝ) • onesVec (Fin 2)) ≤
          multivariateDRFitExpObj ceμ₂Noisy b ((450 : ℝ) • onesVec (Fin 2)) :=
        hmax (Set.mem_univ ((15 * s : ℝ) • onesVec (Fin 2)))
      rw [ce2d_projection hb.1.le (15 * s), ce2d_projection hb.1.le 450] at hpt
      have heq1 : (15 * s : ℝ) / 15 = s := by ring
      have heq2 : (450 : ℝ) / 15 = 30 := by norm_num
      rw [heq1, heq2] at hpt
      exact hs_lt.not_ge hpt
  have hno_log : ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      ¬ IsMaxOn (multivariateDRFitLogObj ceμ₂Noisy b) Set.univ
        (ceCov⁻¹.toEuclideanLin (onesVec (Fin 2))) := by
    intro b hb hmax
    apply hno_exp b hb
    intro s _
    have hlog : multivariateDRFitLogObj ceμ₂Noisy b s ≤
        multivariateDRFitLogObj ceμ₂Noisy b (ceCov⁻¹.toEuclideanLin (onesVec (Fin 2))) :=
      hmax (Set.mem_univ s)
    rw [multivariateDRFitLogObj_def, multivariateDRFitLogObj_def] at hlog
    have hpos_s : 0 < multivariateDRFitExpObj ceμ₂Noisy b s := by
      have : IsProbabilityMeasure ceμ₂s₁ := by dsimp only [ceμ₂s₁]; infer_instance
      have : IsProbabilityMeasure ceμ₂s₀ := by dsimp only [ceμ₂s₀]; infer_instance
      have : IsProbabilityMeasure ceμ₂Noisy := by
        dsimp only [ceμ₂Noisy, ceμ₂s₁, ceμ₂s₀]
        refine ⟨?_⟩
        simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      have hint : Integrable (fun x ↦ (Real.sigmoid (2 * ⟪s, x⟫)) ^ b) ceμ₂Noisy :=
        (integrable_const (1 : ℝ)).mono'
          (((_root_.continuous_sigmoid.comp (by fun_prop)).rpow_const
            fun _ ↦ Or.inr hb.1.le).aestronglyMeasurable)
          (Eventually.of_forall fun _ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)]
            exact Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hb.1.le)
      rw [multivariateDRFitExpObj_def]
      refine lt_of_le_of_ne
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.sigmoid_nonneg _) _) ?_
      intro hz
      have hae := (integral_eq_zero_iff_of_nonneg
        (fun _ ↦ Real.rpow_nonneg (Real.sigmoid_nonneg _) _) hint).mp hz.symm
      obtain ⟨x, hx⟩ := hae.exists
      exact (Real.rpow_pos_of_pos (Real.sigmoid_pos _) _).ne' hx
    have hpos_star : 0 < multivariateDRFitExpObj ceμ₂Noisy b
        (ceCov⁻¹.toEuclideanLin (onesVec (Fin 2))) := by
      rw [ceCov_inv_toEuclideanLin_onesVec, ce2d_projection hb.1.le 450]
      norm_num
      exact drfitSymmOneDimExp_ceμ₁_pos hb.1.le 30
    exact (Real.log_le_log_iff hpos_s hpos_star).mp hlog
  have hb0_const : ∀ s : EuclideanSpace ℝ (Fin 2), multivariateDRFitLogObj ceμ₂Noisy 0 s = 0 := by
    intro s
    have hprob : IsProbabilityMeasure ceμ₂Noisy := by
      dsimp only [ceμ₂Noisy, ceμ₂s₁, ceμ₂s₀]
      refine ⟨?_⟩
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    simp [multivariateDRFitLogObj_def, multivariateDRFitExpObj_def, Real.log_one]
  dsimp only
  rw [hp_eq]
  exact ⟨ceCov_posDef, onesVec_fin2_ne_zero, ceμ₂s₁_map_neg, integral_id_multivariateGaussian,
    hm_clean, hno_log, hno_exp, fun c_hat hc_hat ⟨b, hb, hEq⟩ ↦ hno_log b hb (hEq ▸ hc_hat b hb),
    hb0_const, ce2d_noisy_logistic_not_max⟩

/-- **Concrete standing-hypothesis counterexample for Proposition 3 at `b = 1`**
(`\label{prop:overestimate}`, `main.tex:354-357`): for `X₁* ~ N(30, 1)`, `X₀* ~ N(-30, 1)`,
equal priors `p₁* = p₀* = 1/2`, and label-independent symmetric mislabelling `q₁ = q₀ = 1/2`,
all standing Section 4 hypotheses `IsContaminatedBinarySetting` and Proposition 3's weak density
inequalities hold, both noisy densities `f₁, f₀` are even, and `drfitOneDimLogObj` at `b = 1`
is constant (`Real.log (1 / 2)`), so every `s : ℝ` is a global maximizer. -/
theorem exists_prop_overestimate_b_one_counterexample :
    ∃ p₁s p₀s p₁ p₀ : ℝ, ∃ f₁s f₀s f₁ f₀ : ℝ → ℝ, ∃ μ₁s μ₀s μ₁ μ₀ μX : Measure ℝ,
      IsContaminatedBinarySetting p₁s p₀s p₁ p₀ f₁s f₀s f₁ f₀ μ₁s μ₀s μ₁ μ₀ μX ∧
        (∀ x, f₁ (-x) = f₁ x) ∧
        (∀ x, f₀ (-x) = f₀ x) ∧
        (∀ x ≥ 0, f₁ (-x) ≤ f₁ x) ∧
        (∀ x ≥ 0, f₀ x ≤ f₀ (-x)) ∧
        (∀ s : ℝ, drfitOneDimLogObj p₁ p₀ μ₁ μ₀ 1 s = Real.log (1 / 2) ∧
          IsMaxOn (drfitOneDimLogObj p₁ p₀ μ₁ μ₀ 1) Set.univ s) := by
  have hμ₁s_eq : ceμ₁s = gaussianReal 30 1 := by
    simpa [ceμ₁s_def, gaussianPDF_def] using (gaussianReal_of_var_ne_zero 30 one_ne_zero).symm
  have hμ₀s_eq : ceμ₀s = gaussianReal (-30) 1 := by
    have h0 : ∀ x, gaussianPDFReal 30 1 (-x) = gaussianPDFReal (-30) 1 x := fun x ↦ by
      simp only [gaussianPDFReal_def]; congr 2; ring_nf
    have h : (fun x ↦ ENNReal.ofReal (gaussianPDFReal 30 1 (-x))) = gaussianPDF (-30) 1 := by
      ext x; rw [h0 x, gaussianPDF_def]
    rw [ceμ₀s_def, h, ← gaussianReal_of_var_ne_zero (-30) one_ne_zero]
  have hIio : 0 < ceμ₁s (Set.Iio 0) := by
    rw [hμ₁s_eq]
    refine pos_iff_ne_zero.mpr fun h ↦ ?_
    have hv := (gaussianReal_absolutelyContinuous' 30 one_ne_zero) h
    simp [Real.volume_Iio] at hv
  have hIoi : 0 < ceμ₀s (Set.Ioi 0) := by
    rw [hμ₀s_eq]
    refine pos_iff_ne_zero.mpr fun h ↦ ?_
    have hv := (gaussianReal_absolutelyContinuous' (-30) one_ne_zero) h
    simp [Real.volume_Ioi] at hv
  have hli := label_independent_mislabelling_satisfies_iii_iv
    (p₁s := 1 / 2) (p₀s := 1 / 2) (q₁ := 1 / 2) (q₀ := 1 / 2)
    (f₁s := gaussianPDFReal 30 1) (f₀s := fun x ↦ gaussianPDFReal 30 1 (-x))
    (μ₁s := ceμ₁s) (μ₀s := ceμ₀s) (μX := ceμX)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun x ↦ gaussianPDFReal_nonneg 30 1 x) (fun x ↦ gaussianPDFReal_nonneg 30 1 (-x))
    (measurable_gaussianPDFReal 30 1).aestronglyMeasurable
    ceμ₁s_def ceμ₀s_def
    (hμ₁s_eq ▸ inferInstance) (hμ₀s_eq ▸ inferInstance)
    (hμ₁s_eq ▸ (memLp_id_gaussianReal (μ := 30) (v := 1) 1).integrable le_rfl)
    (hμ₀s_eq ▸ (memLp_id_gaussianReal (μ := -30) (v := 1) 1).integrable le_rfl)
    ceμX_def
    (by rw [hμ₁s_eq, integral_id_gaussianReal]; norm_num)
    (by rw [hμ₀s_eq, integral_id_gaussianReal]; norm_num)
    hIio hIoi
  dsimp only at hli
  set p₁ : ℝ := (1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2)
  set p₀ : ℝ := (1 / 2 : ℝ) * (1 / 2) + (1 - (1 / 2 : ℝ)) * (1 / 2)
  set f₁ : ℝ → ℝ := fun x ↦
    ((1 - (1 / 2 : ℝ)) * (1 / 2) / p₁) * gaussianPDFReal 30 1 x +
      ((1 / 2) * (1 / 2) / p₁) * gaussianPDFReal 30 1 (-x)
  set f₀ : ℝ → ℝ := fun x ↦
    ((1 / 2 : ℝ) * (1 / 2) / p₀) * gaussianPDFReal 30 1 x +
      ((1 - (1 / 2 : ℝ)) * (1 / 2) / p₀) * gaussianPDFReal 30 1 (-x)
  set μ₁ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))
  set μ₀ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x))
  have hsetting := (isContaminatedBinarySetting_def _ _ _ _ _ _ _ _ _ _ _ _ _).mp hli.1
  rcases hsetting with ⟨_, _, _, _, _, hp_sum, _, _, hf₁_nn, hf₀_nn, _, _, _, _, _, _,
    hprob₁, hprob₀, _⟩
  have : IsProbabilityMeasure μ₁ := hprob₁
  have : IsProbabilityMeasure μ₀ := hprob₀
  have hf₁_int : Integrable f₁ :=
    (((integrable_gaussianPDFReal 30 1).const_mul _).add
      ((integrable_gaussianPDFReal 30 1).comp_neg.const_mul _)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply])
  have hf₀_int : Integrable f₀ :=
    (((integrable_gaussianPDFReal 30 1).const_mul _).add
      ((integrable_gaussianPDFReal 30 1).comp_neg.const_mul _)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply])
  have hf₁_even : ∀ x, f₁ (-x) = f₁ x := fun x ↦ by
    dsimp only [f₁]; simp only [neg_neg]; ring
  have hf₀_even : ∀ x, f₀ (-x) = f₀ x := fun x ↦ by
    dsimp only [f₀]; simp only [neg_neg]; ring
  have hce := prop_overestimate_b_one_symmetric_counterexample p₁ p₀ hf₁_nn hf₀_nn hf₁_int
    hf₀_int rfl rfl hf₁_even hf₀_even
  refine ⟨1 / 2, 1 / 2, p₁, p₀, gaussianPDFReal 30 1, (fun x ↦ gaussianPDFReal 30 1 (-x)),
    f₁, f₀, ceμ₁s, ceμ₀s, μ₁, μ₀, ceμX, hli.1, hf₁_even, hf₀_even,
    (fun x _ ↦ (hf₁_even x).le), (fun x _ ↦ (hf₀_even x).symm.le), fun s ↦ ?_⟩
  refine ⟨?_, hce.2 s⟩
  rw [hce.1 s, hp_sum, one_mul]

end PublicRefutations

end Papers.arxiv_2112_08102
