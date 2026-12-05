module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyan Ding, Qin Li, "Constrained Ensemble
   Langevin Monte Carlo", arXiv:2102.04279 (v4), https://arxiv.org/abs/2102.04279, DOI:
   https://doi.org/10.3934/fods.2021034. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi

/-!
# Core Definitions for Constrained Ensemble Langevin Monte Carlo

Canonical definitions for ensemble gradient estimators, Gaussian transition densities, EnLMC,
CEnLMC, coupled classical LMC, and particle-noise filtrations/disintegration on
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `alphaConst`, `ensembleGradExact`, `ensembleGradApprox`: normalization & gradient estimators.
* `gaussianStepDensity`, `gaussianStepDensity_eq_multivariateGaussianPDFReal`,
  `map_add_sqrt_smul_stdGaussian`, `lintegral_div_gaussianStepDensity`,
  `integrable_inv_gaussianStepDensity_smul_iff`, `integral_inv_gaussianStepDensity_smul`:
  Gaussian transition density and cancellation lemmas.
* `enLMCForcePair`, `enLMCForce`, `enLMCState`, `enLMCPos`, `enLMCDens`, `enLMCForceAt`,
  `enLMCErrorAt`, `enLMCDriftAt`: Ensemble LMC (EnLMC).
* `cEnLMCNeighbors`, `cEnLMCAccept`, `cEnLMCForcePair`, `cEnLMCExactPair`, `cEnLMCForce`,
  `cEnLMCExactForce`, `cEnLMCState`, `cEnLMCPos`, `cEnLMCDrift`, `cEnLMCDens`, `cEnLMCForceAt`,
  `cEnLMCExactForceAt`, `cEnLMCErrorAt`, `cEnLMCNeighborsAt`, `cEnLMCAcceptAt`: Constrained EnLMC.
* `lmcPosSingle`, `lmcDriftSingle`, `lmcPos`, `lmcDrift`: classical LMC & coupling identities.
* `pastSigma`, `pastPlusSigma`, `pastTuple`, `IsParticleNoise`, `exists_isParticleNoise`:
  particle-noise independence, filtrations/disintegration, and joint existence witness.

## Source correspondence (`arXiv:2102.04279v4`, `submit_revision.tex`)

* `eqn:def_alpha`, `eqn:def_d_tilde`, `eqn:def_d` -> `alphaConst`, `ensembleGradExact`,
  `ensembleGradApprox`; `eqn:p_j_x_j` -> `gaussianStepDensity`.
* `alg:EnOLMC`, `eqn:secondapproximation`, `eqn:update_alg1` -> `enLMCForcePair`, `enLMCForce`,
  `enLMCState`, `enLMCPos`, `enLMCDens`.
* `alg:CEnOLMC`, `eqn:w`, `eqn:N_neighbors`, `eqn:Fmibetter`, `eqn:thirdapproximation`,
  `eqn:algcelmc`, `eqn:Gmibetter` -> `cEnLMCNeighbors`, `cEnLMCAccept`, `cEnLMCForce`,
  `cEnLMCExactForce`, `cEnLMCState`, `cEnLMCPos`, `cEnLMCDrift`, `cEnLMCDens`.
* `eqn:lmc` -> `lmcPos`, `lmcDrift`.
-/

public section

namespace Papers.arxiv_2102_04279

noncomputable section

open MeasureTheory ProbabilityTheory Real
open TauCeti.Probability (blockSigma blockSigma_mono blockSigma_le measurable_blockSigma_of_mem
  indep_blockSigma_of_disjoint condExp_comp_prodMk_ae_eq_integral_of_indep
  multivariateGaussianPDF multivariateGaussianPDF_def measurable_multivariateGaussianPDF
  multivariateGaussianPDF_pos multivariateGaussianPDF_ne_top multivariateGaussianPDF_lt_top
  multivariateGaussianPDFReal multivariateGaussianPDFReal_def measurable_multivariateGaussianPDFReal
  multivariateGaussianPDFReal_pos toReal_multivariateGaussianPDF multivariateGaussian_eq_withDensity
  iIndepFun_eval_infinitePi)
open scoped ENNReal RealInnerProductSpace

private lemma measurable_inner_real {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {f g : α → E} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ ⟪f x, g x⟫) :=
  (continuous_inner (𝕜 := ℝ)).measurable.comp (hf.prodMk hg)

/-! ### Normalization Constant and Ensemble Gradient Approximation -/

/-- Normalization constant `\alpha_d = d / V` where `V` is the Lebesgue volume of the closed ball
of radius `η` in `EuclideanSpace ℝ (Fin d)`. -/
def alphaConst (d : ℕ) (η : ℝ) : ℝ :=
  (d : ℝ) / (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal
theorem alphaConst_def (d : ℕ) (η : ℝ) : alphaConst d η =
    (d : ℝ) / (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal := (rfl)
theorem alphaConst_nonneg (d : ℕ) (η : ℝ) : 0 ≤ alphaConst d η := by
  rw [alphaConst_def]; positivity
theorem alphaConst_pos {d : ℕ} {η : ℝ} (hd : 0 < d) (hη : 0 < η) : 0 < alphaConst d η := by
  rw [alphaConst_def]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hvol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η) =
      (.ofReal η) ^ d * .ofReal (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    simpa [Fintype.card_fin] using EuclideanSpace.volume_closedBall (Fin d) 0 η
  have hgamma : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpos_c : 0 < ENNReal.ofReal (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hne_zero : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η) ≠ 0 := by
    rw [hvol]; exact mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hη).ne') hpos_c.ne'
  have hne_top : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η) ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  exact div_pos (Nat.cast_pos.mpr hd) (ENNReal.toReal_pos hne_zero hne_top)
theorem alphaConst_one {η : ℝ} (hη : 0 ≤ η) : alphaConst 1 η = (2 * η)⁻¹ := by
  rw [alphaConst_def]
  have hvol := EuclideanSpace.volume_closedBall (Fin 1) 0 η
  have hg : Real.Gamma ((1 : ℝ) / 2 + 1) = √Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have htwo : √Real.pi / (√Real.pi / 2) = 2 := by
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'; field_simp [hpi]
  simp only [Fintype.card_fin, Nat.cast_one, pow_one, hg] at hvol
  rw [hvol, htwo, ← ENNReal.ofReal_mul hη, ENNReal.toReal_ofReal (by positivity)]; simp [mul_comm]

/-- Exact-directional ensemble gradient estimator `\tilde{d}_{\eta, q}(x^\star)` evaluated at
neighbor `x` (equal to `0` at `x = xStar`). -/
def ensembleGradExact {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖x - xStar‖ ≤ η then
    (alphaConst d η * (⟪gradient f xStar, x - xStar⟫ / ‖x - xStar‖ ^ 2) / q x) • (x - xStar)
  else 0
theorem ensembleGradExact_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    ensembleGradExact f η q xStar x = if ‖x - xStar‖ ≤ η then
      (alphaConst d η * (⟪gradient f xStar, x - xStar⟫ / ‖x - xStar‖ ^ 2) / q x) • (x - xStar)
    else 0 := (rfl)
@[simp] theorem ensembleGradExact_self {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    ensembleGradExact f η q xStar xStar = 0 := by rw [ensembleGradExact_def]; simp
theorem measurable_ensembleGradExact {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : Measurable q) (xStar : EuclideanSpace ℝ (Fin d)) :
    Measurable (ensembleGradExact f η q xStar) :=
  have hsub : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x - xStar) := by fun_prop
  Measurable.ite (measurableSet_le hsub.norm measurable_const)
    (((measurable_const.mul ((measurable_inner_real measurable_const hsub).div
      (hsub.norm.pow_const 2))).div hq).smul hsub) measurable_const

/-- Finite-difference ensemble gradient estimator `d_{\eta, q}(x^\star)` evaluated at `x`. -/
def ensembleGradApprox {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖x - xStar‖ ≤ η then
    (alphaConst d η * ((f x - f xStar) / ‖x - xStar‖ ^ 2) / q x) • (x - xStar)
  else 0
theorem ensembleGradApprox_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    ensembleGradApprox f η q xStar x = if ‖x - xStar‖ ≤ η then
      (alphaConst d η * ((f x - f xStar) / ‖x - xStar‖ ^ 2) / q x) • (x - xStar) else 0 := (rfl)
@[simp] theorem ensembleGradApprox_self {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    ensembleGradApprox f η q xStar xStar = 0 := by rw [ensembleGradApprox_def]; simp
theorem measurable_ensembleGradApprox {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (η : ℝ) {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : Measurable q)
    (xStar : EuclideanSpace ℝ (Fin d)) : Measurable (ensembleGradApprox f η q xStar) :=
  have hsub : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x - xStar) := by fun_prop
  Measurable.ite (measurableSet_le hsub.norm measurable_const)
    (((measurable_const.mul ((hf.sub_const _).div (hsub.norm.pow_const 2))).div hq).smul hsub)
    measurable_const

/-! ### Conditional Gaussian Transition Density -/

/-- Conditional Gaussian transition density `(4 \pi h)^{-d/2} \exp(-\|\xi\|^2 / 2)` evaluated at
the standard Gaussian innovation `\xi`. -/
def gaussianStepDensity (d : ℕ) (h : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * Real.pi * h) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)
theorem gaussianStepDensity_def (d : ℕ) (h : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    gaussianStepDensity d h ξ = (4 * Real.pi * h) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) :=
  (rfl)
theorem gaussianStepDensity_pos {d : ℕ} {h : ℝ} (hh : 0 < h) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianStepDensity d h ξ := by rw [gaussianStepDensity_def]; positivity
theorem gaussianStepDensity_nonneg {d : ℕ} {h : ℝ} (hh : 0 ≤ h) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianStepDensity d h ξ := by rw [gaussianStepDensity_def]; positivity
@[fun_prop] theorem measurable_gaussianStepDensity (d : ℕ) (h : ℝ) :
    Measurable (gaussianStepDensity d h) := by unfold gaussianStepDensity; fun_prop

/-- Identification of `gaussianStepDensity d h ξ` with `multivariateGaussianPDFReal` for mean `w`,
covariance `(2 * h) • 1`, and point `w + √(2 * h) • ξ`. -/
theorem gaussianStepDensity_eq_multivariateGaussianPDFReal (d : ℕ) {h : ℝ} (hh : 0 < h)
    (w ξ : EuclideanSpace ℝ (Fin d)) :
    gaussianStepDensity d h ξ = multivariateGaussianPDFReal w
      ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)) (w + √(2 * h) • ξ) := by
  rw [gaussianStepDensity_def, multivariateGaussianPDFReal_def]; dsimp only
  have h2h : (0 : ℝ) < 2 * h := by positivity
  have hdet : ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = (2 * h) ^ d := by
    simp [Fintype.card_fin]
  have hinv : ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (2 * h)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ h2h.ne', one_smul]
  have hpow : ((2 * h) ^ d : ℝ) ^ (-(1 : ℝ) / 2) = (2 * h) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2h.le]; congr 1; ring
  have hconst : (4 * Real.pi * h) ^ (-(d : ℝ) / 2) = (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ)
      / 2) * ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2) := by
    rw [Fintype.card_fin, hdet, hpow, ← Real.mul_rpow (by positivity) h2h.le]; congr 1; ring
  have hquad : ⟪w + √(2 * h) • ξ - w,
      (((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin)
        (w + √(2 * h) • ξ - w)⟫ = ‖ξ‖ ^ 2 := by
    rw [add_sub_cancel_left, hinv]
    simp only [map_smul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one,
      LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    calc √(2 * h) * ((2 * h)⁻¹ * (√(2 * h) * ‖ξ‖ ^ 2))
        = (√(2 * h) * √(2 * h)) * (2 * h)⁻¹ * ‖ξ‖ ^ 2 := by ring
      _ = ‖ξ‖ ^ 2 := by rw [Real.mul_self_sqrt h2h.le, mul_inv_cancel₀ h2h.ne', one_mul]
  rw [hconst, hquad]

/-- Pushforward of `stdGaussian` under `ξ ↦ w + √(2 * h) • ξ` equals
`multivariateGaussian w ((2 * h) • 1)`. -/
theorem map_add_sqrt_smul_stdGaussian (d : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (w : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun ξ ↦ w + √(2 * h) • ξ) =
      multivariateGaussian w ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hS : ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul (by positivity)
  apply Measure.ext_of_charFun; ext t
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ w + √(2 * h) • ξ) := by fun_prop
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop), charFun_multivariateGaussian hS]
  have hexp : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((⟪w + √(2 * h) • ξ, t⟫ : ℝ) * Complex.I)) = fun ξ ↦
      Complex.exp ((⟪w, t⟫ : ℝ) * Complex.I) *
        Complex.exp ((⟪ξ, √(2 * h) • t⟫ : ℝ) * Complex.I) := by
    ext ξ; rw [inner_add_left, real_inner_smul_left, ← real_inner_smul_right,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hexp, integral_const_mul, ← charFun_apply, charFun_stdGaussian, real_inner_comm w t]
  have hnorm : ‖√(2 * h) • t‖ ^ 2 = (2 * h) * ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
  have hdot : t.ofLp ⬝ᵥ t.ofLp = ‖t‖ ^ 2 := by
    simpa using (EuclideanSpace.inner_eq_star_dotProduct t t).symm.trans
      (real_inner_self_eq_norm_sq t)
  have hquad : t.ofLp ⬝ᵥ ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec t.ofLp =
      (2 * h) * ‖t‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot]
  rw [← Complex.ofReal_pow, hnorm, hquad, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma posDef_two_mul_one {d : ℕ} {h : ℝ} (hh : 0 < h) :
    ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)

private lemma gaussianStepDensity_eq_inv_smul_prep {d : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → E) :
    (fun ξ ↦ (gaussianStepDensity d h ξ)⁻¹ • g (w + √(2 * h) • ξ)) =
      (fun x ↦ (multivariateGaussianPDFReal w
        ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)) x)⁻¹ • g x) ∘
        fun ξ ↦ w + √(2 * h) • ξ := by
  ext ξ; dsimp only [Function.comp_apply]
  rw [gaussianStepDensity_eq_multivariateGaussianPDFReal d hh]

private lemma toReal_multivariateGaussianPDF_cancel {d : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → E) :
    (fun x ↦ (multivariateGaussianPDF w ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)) x).toReal •
        ((multivariateGaussianPDFReal w
          ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)) x)⁻¹ • g x)) = g := by
  ext x
  have hp := multivariateGaussianPDFReal_pos (posDef_two_mul_one hh).det_pos w x
  rw [toReal_multivariateGaussianPDF, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

/-- Integrating `g (w + √(2 * h) • ξ) / gaussianStepDensity d h ξ` against `stdGaussian` cancels the
Gaussian density and equals the Lebesgue `lintegral` of `g`. -/
theorem lintegral_div_gaussianStepDensity {d : ℕ} {h : ℝ} (hh : 0 < h)
    (w : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ξ, g (w + √(2 * h) • ξ) / ENNReal.ofReal (gaussianStepDensity d h ξ)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = ∫⁻ x, g x ∂volume := by
  let S : Matrix (Fin d) (Fin d) ℝ := (2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS : S.PosDef := posDef_two_mul_one hh
  have hdens : ∀ ξ, ENNReal.ofReal (gaussianStepDensity d h ξ) =
      multivariateGaussianPDF w S (w + √(2 * h) • ξ) := fun ξ ↦ by
    rw [gaussianStepDensity_eq_multivariateGaussianPDFReal d hh w ξ, multivariateGaussianPDF_def]
  simp_rw [hdens]
  have hmeas_div : Measurable (fun x ↦ g x / multivariateGaussianPDF w S x) :=
    hg.div (measurable_multivariateGaussianPDF w S)
  rw [← lintegral_map hmeas_div (by fun_prop), map_add_sqrt_smul_stdGaussian d hh.le w,
    multivariateGaussian_eq_withDensity hS w, lintegral_withDensity_eq_lintegral_mul volume
      (measurable_multivariateGaussianPDF w S) hmeas_div]
  refine lintegral_congr fun x ↦ ?_
  dsimp only [Pi.mul_apply]; rw [mul_comm]
  exact ENNReal.div_mul_cancel (multivariateGaussianPDF_pos hS.det_pos w x).ne'
    (multivariateGaussianPDF_ne_top w S x)

/-- Integrability equivalence for cancelling `gaussianStepDensity` against `stdGaussian`. -/
theorem integrable_inv_gaussianStepDensity_smul_iff {d : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → E}
    (hg : StronglyMeasurable g) :
    Integrable (fun ξ ↦ (gaussianStepDensity d h ξ)⁻¹ • g (w + √(2 * h) • ξ))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ↔ Integrable g volume := by
  let S : Matrix (Fin d) (Fin d) ℝ := (2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hF_meas : StronglyMeasurable (fun x ↦ (multivariateGaussianPDFReal w S x)⁻¹ • g x) :=
    (measurable_multivariateGaussianPDFReal w S).inv.stronglyMeasurable.smul hg
  rw [gaussianStepDensity_eq_inv_smul_prep hh w g,
    ← integrable_map_measure hF_meas.aestronglyMeasurable (by fun_prop),
    map_add_sqrt_smul_stdGaussian d hh.le w,
    multivariateGaussian_eq_withDensity (posDef_two_mul_one hh) w,
    integrable_withDensity_iff_integrable_smul' (measurable_multivariateGaussianPDF w S)
      (.of_forall fun _ ↦ multivariateGaussianPDF_lt_top w S _),
    toReal_multivariateGaussianPDF_cancel hh w g]

/-- Bochner integral cancellation of `(gaussianStepDensity d h ξ)⁻¹` against `stdGaussian`. -/
theorem integral_inv_gaussianStepDensity_smul {d : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → E}
    (hg : StronglyMeasurable g) :
    ∫ ξ, (gaussianStepDensity d h ξ)⁻¹ • g (w + √(2 * h) • ξ)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = ∫ x, g x ∂volume := by
  by_cases hInt : Integrable g volume
  · let S : Matrix (Fin d) (Fin d) ℝ := (2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)
    let F : EuclideanSpace ℝ (Fin d) → E := fun x ↦ (multivariateGaussianPDFReal w S x)⁻¹ • g x
    have hF_meas : StronglyMeasurable F :=
      (measurable_multivariateGaussianPDFReal w S).inv.stronglyMeasurable.smul hg
    calc ∫ ξ, (gaussianStepDensity d h ξ)⁻¹ • g (w + √(2 * h) • ξ)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        = ∫ x, F x ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun ξ ↦ w + √(2 * h) • ξ)) := by
          rw [gaussianStepDensity_eq_inv_smul_prep hh w g]
          exact (integral_map (by fun_prop) hF_meas.aestronglyMeasurable).symm
      _ = ∫ x, (multivariateGaussianPDF w S x).toReal • F x ∂volume := by
          rw [map_add_sqrt_smul_stdGaussian d hh.le w,
            multivariateGaussian_eq_withDensity (posDef_two_mul_one hh) w]
          exact integral_withDensity_eq_integral_toReal_smul
            (measurable_multivariateGaussianPDF w S)
            (.of_forall fun _ ↦ multivariateGaussianPDF_lt_top w S _) F
      _ = ∫ x, g x ∂volume := by rw [toReal_multivariateGaussianPDF_cancel hh w g]
  · have hnot : ¬ Integrable (fun ξ ↦ (gaussianStepDensity d h ξ)⁻¹ • g (w + √(2 * h) • ξ))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      rwa [integrable_inv_gaussianStepDensity_smul_iff hh w hg]
    rw [integral_undef hnot, integral_undef hInt]

/-! ### Algorithm 1: Ensemble LMC (EnLMC) -/

/-- Pairwise EnLMC force contribution `F^m_{ij}` between particles `i` and `j`. -/
def enLMCForcePair {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ) (i j : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖x j - x i‖ < η then
    (alphaConst d η * ((f (x j) - f (x i)) / ‖x j - x i‖ ^ 2) / p j) • (x j - x i)
  else 0

theorem enLMCForcePair_def {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ) (i j : Fin N) :
    enLMCForcePair f η x p i j = if ‖x j - x i‖ < η then
      (alphaConst d η * ((f (x j) - f (x i)) / ‖x j - x i‖ ^ 2) / p j) • (x j - x i) else 0 := (rfl)

@[simp] theorem enLMCForcePair_self {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ) (i : Fin N) :
    enLMCForcePair f η x p i i = 0 := by rw [enLMCForcePair_def]; simp

theorem measurable_enLMCForcePair {d N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (η : ℝ) (i j : Fin N) :
    Measurable (fun q : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) ↦
      enLMCForcePair f η q.1 q.2 i j) := by
  have hxi : Measurable (fun q : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) ↦ q.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hxj : Measurable (fun q : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) ↦ q.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hpj : Measurable (fun q : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) ↦ q.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hdx := hxj.sub hxi
  exact Measurable.ite (measurableSet_lt hdx.norm measurable_const)
    (((measurable_const.mul (((hf.comp hxj).sub (hf.comp hxi)).div
      (hdx.norm.pow_const 2))).div hpj).smul hdx) measurable_const

/-- Total EnLMC ensemble force `F^m_i = (N - 1)⁻¹ ∑_{j ≠ i} F^m_{ij}` acting on particle `i`. -/
def enLMCForce {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (((N : ℝ) - 1)⁻¹) • ∑ j ∈ Finset.univ.erase i, enLMCForcePair f η x p i j

theorem enLMCForce_def {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ) (i : Fin N) :
    enLMCForce f η x p i =
      (((N : ℝ) - 1)⁻¹) • ∑ j ∈ Finset.univ.erase i, enLMCForcePair f η x p i j := (rfl)

theorem measurable_enLMCForce {d N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (η : ℝ) (i : Fin N) :
    Measurable (fun q : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) ↦
      enLMCForce f η q.1 q.2 i) := by
  unfold enLMCForce
  exact (Finset.measurable_sum _ fun j _ ↦ measurable_enLMCForcePair hf η i j).const_smul (M := ℝ) _

/-- Recursive EnLMC trajectory `(x^m, p^m)` generated from `(x0, p0)` and innovations `ξ`. -/
def enLMCState {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h η : ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (p0 : Fin N → ℝ)
    (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) :
    ℕ → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ)
  | 0 => (x0, p0)
  | m + 1 =>
    let st := enLMCState f h η x0 p0 ξ m
    (fun i ↦ st.1 i - h • enLMCForce f η st.1 st.2 i + √(2 * h) • ξ m i,
      fun i ↦ gaussianStepDensity d h (ξ m i))

section EnLMC

variable {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h η : ℝ)
  (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (p0 : Fin N → ℝ)
  (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin d))

/-- EnLMC particle positions `x^m` at step `m`. -/
def enLMCPos (m : ℕ) : Fin N → EuclideanSpace ℝ (Fin d) := (enLMCState f h η x0 p0 ξ m).1
/-- EnLMC particle transition densities `p^m` at step `m`. -/
def enLMCDens (m : ℕ) : Fin N → ℝ := (enLMCState f h η x0 p0 ξ m).2
/-- EnLMC force vector `F^m` at step `m`. -/
def enLMCForceAt (m : ℕ) : Fin N → EuclideanSpace ℝ (Fin d) :=
  enLMCForce f η (enLMCPos f h η x0 p0 ξ m) (enLMCDens f h η x0 p0 ξ m)
/-- EnLMC gradient approximation error `E^m_i = ∇f(x^m_i) - F^m_i`. -/
def enLMCErrorAt (m : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  gradient f (enLMCPos f h η x0 p0 ξ m i) - enLMCForceAt f h η x0 p0 ξ m i
/-- EnLMC drift `w^{m+1}_i = x^m_i - h F^m_i` before adding the step-`m` Gaussian innovation. -/
def enLMCDriftAt (m : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  enLMCPos f h η x0 p0 ξ m i - h • enLMCForceAt f h η x0 p0 ξ m i

@[simp] theorem enLMCPos_zero : enLMCPos f h η x0 p0 ξ 0 = x0 := (rfl)
@[simp] theorem enLMCDens_zero : enLMCDens f h η x0 p0 ξ 0 = p0 := (rfl)
@[simp] theorem enLMCPos_succ (m : ℕ) : enLMCPos f h η x0 p0 ξ (m + 1) = fun i ↦
    enLMCPos f h η x0 p0 ξ m i - h • enLMCForceAt f h η x0 p0 ξ m i + √(2 * h) • ξ m i := (rfl)
@[simp] theorem enLMCDens_succ (m : ℕ) :
    enLMCDens f h η x0 p0 ξ (m + 1) = fun i ↦ gaussianStepDensity d h (ξ m i) := (rfl)
theorem enLMCForceAt_def (m : ℕ) : enLMCForceAt f h η x0 p0 ξ m =
    enLMCForce f η (enLMCPos f h η x0 p0 ξ m) (enLMCDens f h η x0 p0 ξ m) := (rfl)
theorem enLMCErrorAt_def (m : ℕ) (i : Fin N) : enLMCErrorAt f h η x0 p0 ξ m i =
    gradient f (enLMCPos f h η x0 p0 ξ m i) - enLMCForceAt f h η x0 p0 ξ m i := (rfl)
theorem enLMCDriftAt_def (m : ℕ) (i : Fin N) : enLMCDriftAt f h η x0 p0 ξ m i =
    enLMCPos f h η x0 p0 ξ m i - h • enLMCForceAt f h η x0 p0 ξ m i := (rfl)
theorem enLMCPos_succ_eq_drift_add_noise (m : ℕ) (i : Fin N) :
    enLMCPos f h η x0 p0 ξ (m + 1) i = enLMCDriftAt f h η x0 p0 ξ m i + √(2 * h) • ξ m i := (rfl)

end EnLMC

/-! ### Algorithm 2: Constrained Ensemble LMC (CEnLMC) -/

/-- Number of drift-neighbors `N^m_i = #{j ≠ i : ‖w_j - w_i‖ ≤ R2}` around particle `i`. -/
def cEnLMCNeighbors {d N : ℕ} (R2 : ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : ℕ :=
  ((Finset.univ.erase i).filter (fun j ↦ ‖w j - w i‖ ≤ R2)).card

theorem cEnLMCNeighbors_def {d N : ℕ} (R2 : ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : cEnLMCNeighbors R2 w i =
      ((Finset.univ.erase i).filter (fun j ↦ ‖w j - w i‖ ≤ R2)).card := (rfl)

theorem cEnLMCNeighbors_lt {d N : ℕ} (R2 : ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : cEnLMCNeighbors R2 w i < N := by
  have hle : cEnLMCNeighbors R2 w i ≤ (Finset.univ.erase i).card := Finset.card_filter_le _ _
  have herase : (Finset.univ.erase i).card = N - 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hpos : 0 < N := Fin.pos i
  omega

theorem measurable_cEnLMCNeighbors {d N : ℕ} (R2 : ℝ) (i : Fin N) :
    Measurable (fun w : Fin N → EuclideanSpace ℝ (Fin d) ↦ cEnLMCNeighbors R2 w i) := by
  have heq : (fun w : Fin N → EuclideanSpace ℝ (Fin d) ↦ cEnLMCNeighbors R2 w i) =
      fun w ↦ ∑ j ∈ Finset.univ.erase i, if ‖w j - w i‖ ≤ R2 then (1 : ℕ) else 0 := by
    ext w; rw [cEnLMCNeighbors_def, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
    (measurableSet_le ((measurable_pi_apply j).sub (measurable_pi_apply i)).norm measurable_const)
    measurable_const measurable_const

/-- Acceptance event `\Omega^m_i` deciding whether particle `i` uses the ensemble gradient
approximation rather than `\nabla f(x^m_i)`. -/
def cEnLMCAccept {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h R1 R2 Mf Nstar : ℝ)
    (x w ξprev : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : Prop :=
  √(2 * h) * ‖ξprev i‖ ≤ R1 ∧ f (x i) ≤ Mf ∧ Nstar ≤ (cEnLMCNeighbors R2 w i : ℝ)

@[simp] theorem cEnLMCAccept_iff {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h R1 R2 Mf Nstar : ℝ)
    (x w ξprev : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    cEnLMCAccept f h R1 R2 Mf Nstar x w ξprev i ↔
      √(2 * h) * ‖ξprev i‖ ≤ R1 ∧ f (x i) ≤ Mf ∧ Nstar ≤ (cEnLMCNeighbors R2 w i : ℝ) :=
  Iff.rfl

theorem measurableSet_cEnLMCAccept {d N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (h R1 R2 Mf Nstar : ℝ) (i : Fin N) :
    MeasurableSet {q : (Fin N → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) |
      cEnLMCAccept f h R1 R2 Mf Nstar q.1 q.2.1 q.2.2 i} := by
  let S := (Fin N → EuclideanSpace ℝ (Fin d)) ×
    (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))
  have h1 : Measurable (fun q : S ↦ √(2 * h) * ‖q.2.2 i‖) :=
    measurable_const.mul ((measurable_pi_apply i).comp measurable_snd.snd).norm
  have h2 : Measurable (fun q : S ↦ f (q.1 i)) :=
    hf.comp ((measurable_pi_apply i).comp measurable_fst)
  have h3 : Measurable (fun q : S ↦ (cEnLMCNeighbors R2 q.2.1 i : ℝ)) :=
    (measurable_from_top.comp (measurable_cEnLMCNeighbors R2 i)).comp measurable_snd.fst
  exact (measurableSet_le h1 measurable_const).inter
    ((measurableSet_le h2 measurable_const).inter (measurableSet_le measurable_const h3))

/-- Pairwise CEnLMC finite-difference contribution `F^m_{ij}` between particles `i` and `j`. -/
def cEnLMCForcePair {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η R2 : ℝ)
    (x w : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ) (i j : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖x j - x i‖ ≤ η ∧ ‖w j - w i‖ ≤ R2 then
    (alphaConst d η * ((f (x j) - f (x i)) / ‖x j - x i‖ ^ 2) / p j) • (x j - x i)
  else 0
theorem cEnLMCForcePair_def {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η R2 : ℝ)
    (x w : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ) (i j : Fin N) :
    cEnLMCForcePair f η R2 x w p i j = if ‖x j - x i‖ ≤ η ∧ ‖w j - w i‖ ≤ R2 then
      (alphaConst d η * ((f (x j) - f (x i)) / ‖x j - x i‖ ^ 2) / p j) • (x j - x i) else 0 := (rfl)
@[simp] theorem cEnLMCForcePair_self {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η R2 : ℝ)
    (x w : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ) (i : Fin N) :
    cEnLMCForcePair f η R2 x w p i i = 0 := by rw [cEnLMCForcePair_def]; simp

/-- Pairwise CEnLMC exact-directional contribution `G^m_{ij}` between particles `i` and `j`. -/
def cEnLMCExactPair {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η R2 : ℝ)
    (x w : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ) (i j : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖x j - x i‖ ≤ η ∧ ‖w j - w i‖ ≤ R2 then
    (alphaConst d η * (⟪gradient f (x i), x j - x i⟫ / ‖x j - x i‖ ^ 2) / p j) • (x j - x i)
  else 0
theorem cEnLMCExactPair_def {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η R2 : ℝ)
    (x w : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ) (i j : Fin N) :
    cEnLMCExactPair f η R2 x w p i j = if ‖x j - x i‖ ≤ η ∧ ‖w j - w i‖ ≤ R2 then
      (alphaConst d η * (⟪gradient f (x i), x j - x i⟫ / ‖x j - x i‖ ^ 2) / p j) • (x j - x i)
    else 0 := (rfl)
@[simp] theorem cEnLMCExactPair_self {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η R2 : ℝ)
    (x w : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ) (i : Fin N) :
    cEnLMCExactPair f η R2 x w p i i = 0 := by rw [cEnLMCExactPair_def]; simp

/-- CEnLMC force `F^m_i` for `m ≥ 1`: ensemble average when `cEnLMCAccept` holds, else
`gradient f (x i)`. -/
def cEnLMCForce {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h η R1 R2 Mf Nstar : ℝ)
    (x w : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ)
    (ξprev : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  @ite _ (cEnLMCAccept f h R1 R2 Mf Nstar x w ξprev i) (Classical.propDecidable _)
    (((cEnLMCNeighbors R2 w i : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, cEnLMCForcePair f η R2 x w p i j)
    (gradient f (x i))

/-- CEnLMC exact-directional auxiliary force `G^m_i` for `m ≥ 1`. -/
def cEnLMCExactForce {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h η R1 R2 Mf Nstar : ℝ)
    (x w : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ)
    (ξprev : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  @ite _ (cEnLMCAccept f h R1 R2 Mf Nstar x w ξprev i) (Classical.propDecidable _)
    (((cEnLMCNeighbors R2 w i : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, cEnLMCExactPair f η R2 x w p i j)
    (gradient f (x i))

section CEnLMCForce

variable {d N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf Nstar : ℝ}
  {x w : Fin N → EuclideanSpace ℝ (Fin d)} {p : Fin N → ℝ}
  {ξprev : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N}

theorem cEnLMCForce_of_accept (hacc : cEnLMCAccept f h R1 R2 Mf Nstar x w ξprev i) :
    cEnLMCForce f h η R1 R2 Mf Nstar x w p ξprev i =
      ((cEnLMCNeighbors R2 w i : ℝ)⁻¹) •
        ∑ j ∈ Finset.univ.erase i, cEnLMCForcePair f η R2 x w p i j := ite_eq_left hacc
theorem cEnLMCForce_of_not_accept (hacc : ¬ cEnLMCAccept f h R1 R2 Mf Nstar x w ξprev i) :
    cEnLMCForce f h η R1 R2 Mf Nstar x w p ξprev i = gradient f (x i) := ite_eq_right hacc
theorem cEnLMCExactForce_of_accept (hacc : cEnLMCAccept f h R1 R2 Mf Nstar x w ξprev i) :
    cEnLMCExactForce f h η R1 R2 Mf Nstar x w p ξprev i =
      ((cEnLMCNeighbors R2 w i : ℝ)⁻¹) •
        ∑ j ∈ Finset.univ.erase i, cEnLMCExactPair f η R2 x w p i j := ite_eq_left hacc
theorem cEnLMCExactForce_of_not_accept (hacc : ¬ cEnLMCAccept f h R1 R2 Mf Nstar x w ξprev i) :
    cEnLMCExactForce f h η R1 R2 Mf Nstar x w p ξprev i = gradient f (x i) := ite_eq_right hacc

end CEnLMCForce

private lemma measurable_cEnLMC_sum_ite {d N : ℕ} {α : Type*} [mα : MeasurableSpace α]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hgf : Measurable (gradient f))
    (h R1 R2 Mf Nstar : ℝ) {x w ξprev : α → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : Measurable x) (hw : Measurable w) (hξ : Measurable ξprev) (i : Fin N)
    {S : α → EuclideanSpace ℝ (Fin d)} (hS : Measurable S) :
    Measurable (fun a ↦
      @ite _ (cEnLMCAccept f h R1 R2 Mf Nstar (x a) (w a) (ξprev a) i) (Classical.propDecidable _)
        (((cEnLMCNeighbors R2 (w a) i : ℝ)⁻¹) • S a) (gradient f (x a i))) := by
  have hxi : Measurable (fun a ↦ x a i) := (measurable_pi_apply i).comp hx
  have h1 : Measurable (fun a ↦ √(2 * h) * ‖ξprev a i‖) :=
    ((measurable_pi_apply i).comp hξ).norm.const_mul _
  have hN : Measurable (fun a ↦ (cEnLMCNeighbors R2 (w a) i : ℝ)) :=
    (measurable_from_top.comp (measurable_cEnLMCNeighbors R2 i)).comp hw
  have hacc : MeasurableSet {a | cEnLMCAccept f h R1 R2 Mf Nstar (x a) (w a) (ξprev a) i} :=
    (measurableSet_le h1 measurable_const).inter
      ((measurableSet_le (hf.comp hxi) measurable_const).inter
        (measurableSet_le measurable_const hN))
  exact Measurable.ite hacc ((measurable_inv.comp hN).smul hS) (hgf.comp hxi)

private lemma measurable_cEnLMCPair_of {d N : ℕ} {α : Type*} [mα : MeasurableSpace α]
    (η R2 : ℝ) {x w : α → Fin N → EuclideanSpace ℝ (Fin d)} {p : α → Fin N → ℝ}
    (hx : Measurable x) (hw : Measurable w) (hp : Measurable p) (i j : Fin N)
    {c : α → ℝ} (hc : Measurable c) :
    Measurable (fun a ↦
      if ‖x a j - x a i‖ ≤ η ∧ ‖w a j - w a i‖ ≤ R2 then
        (alphaConst d η * (c a / ‖x a j - x a i‖ ^ 2) / p a j) • (x a j - x a i)
      else 0) := by
  have hdx : Measurable (fun a ↦ x a j - x a i) :=
    ((measurable_pi_apply j).comp hx).sub ((measurable_pi_apply i).comp hx)
  have hdw : Measurable (fun a ↦ w a j - w a i) :=
    ((measurable_pi_apply j).comp hw).sub ((measurable_pi_apply i).comp hw)
  have hcond : MeasurableSet {a | ‖x a j - x a i‖ ≤ η ∧ ‖w a j - w a i‖ ≤ R2} :=
    (measurableSet_le hdx.norm measurable_const).inter (measurableSet_le hdw.norm measurable_const)
  exact Measurable.ite hcond (((measurable_const.mul (hc.div (hdx.norm.pow_const 2))).div
    ((measurable_pi_apply j).comp hp)).smul hdx) measurable_const

private lemma measurable_cEnLMCForce_of {d N : ℕ} {α : Type*} [mα : MeasurableSpace α]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hgf : Measurable (gradient f))
    (h η R1 R2 Mf Nstar : ℝ) {x w : α → Fin N → EuclideanSpace ℝ (Fin d)} {p : α → Fin N → ℝ}
    {ξprev : α → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : Measurable x) (hw : Measurable w) (hp : Measurable p) (hξ : Measurable ξprev)
    (i : Fin N) :
    Measurable (fun a ↦ cEnLMCForce f h η R1 R2 Mf Nstar (x a) (w a) (p a) (ξprev a) i) := by
  dsimp only [cEnLMCForce, cEnLMCForcePair]
  refine measurable_cEnLMC_sum_ite hf hgf h R1 R2 Mf Nstar hx hw hξ i
    (Finset.measurable_sum _ fun j _ ↦ measurable_cEnLMCPair_of η R2 hx hw hp i j
      ((hf.comp ((measurable_pi_apply j).comp hx)).sub (hf.comp ((measurable_pi_apply i).comp hx))))

private lemma measurable_cEnLMCExactForce_of {d N : ℕ} {α : Type*} [mα : MeasurableSpace α]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hgf : Measurable (gradient f))
    (h η R1 R2 Mf Nstar : ℝ) {x w : α → Fin N → EuclideanSpace ℝ (Fin d)} {p : α → Fin N → ℝ}
    {ξprev : α → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : Measurable x) (hw : Measurable w) (hp : Measurable p) (hξ : Measurable ξprev)
    (i : Fin N) :
    Measurable (fun a ↦ cEnLMCExactForce f h η R1 R2 Mf Nstar (x a) (w a) (p a) (ξprev a) i) := by
  dsimp only [cEnLMCExactForce, cEnLMCExactPair]
  refine measurable_cEnLMC_sum_ite hf hgf h R1 R2 Mf Nstar hx hw hξ i
    (Finset.measurable_sum _ fun j _ ↦ measurable_cEnLMCPair_of η R2 hx hw hp i j
      (measurable_inner_real (hgf.comp ((measurable_pi_apply i).comp hx))
        (((measurable_pi_apply j).comp hx).sub ((measurable_pi_apply i).comp hx))))

theorem measurable_cEnLMCForce {d N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hgf : Measurable (gradient f)) (h η R1 R2 Mf Nstar : ℝ) (i : Fin N) :
    Measurable (fun q : (Fin N → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      cEnLMCForce f h η R1 R2 Mf Nstar q.1 q.2.1 q.2.2.1 q.2.2.2 i) :=
  measurable_cEnLMCForce_of hf hgf h η R1 R2 Mf Nstar
    measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd i
theorem measurable_cEnLMCExactForce {d N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hgf : Measurable (gradient f)) (h η R1 R2 Mf Nstar : ℝ) (i : Fin N) :
    Measurable (fun q : (Fin N → EuclideanSpace ℝ (Fin d)) ×
        (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      cEnLMCExactForce f h η R1 R2 Mf Nstar q.1 q.2.1 q.2.2.1 q.2.2.2 i) :=
  measurable_cEnLMCExactForce_of hf hgf h η R1 R2 Mf Nstar
    measurable_fst measurable_snd.fst measurable_snd.snd.fst measurable_snd.snd.snd i

/-- Recursive CEnLMC trajectory `(x^m, w^m, p^m)` starting from `x0` and innovations `ξ`. At
`m = 0`, `F^0_i = ∇f(x0 i)` (representing `w^{-1}_i = ∞`), producing `w^1`, `x^1`, `p^1`. -/
def cEnLMCState {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h η R1 R2 Mf Nstar : ℝ) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) :
    ℕ → (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ)
  | 0 => (x0, 0, 0)
  | m + 1 =>
    let st := cEnLMCState f h η R1 R2 Mf Nstar x0 ξ m
    let F : Fin N → EuclideanSpace ℝ (Fin d) := match m with
      | 0 => fun i ↦ gradient f (x0 i)
      | k + 1 => cEnLMCForce f h η R1 R2 Mf Nstar st.1 st.2.1 st.2.2 (ξ k)
    let wNext : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ st.1 i - h • F i
    (fun i ↦ wNext i + √(2 * h) • ξ m i, wNext, fun i ↦ gaussianStepDensity d h (ξ m i))

section CEnLMC

variable {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h η R1 R2 Mf Nstar : ℝ)
  (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin d))

/-- CEnLMC particle positions `x^m` at step `m`. -/
def cEnLMCPos (m : ℕ) : Fin N → EuclideanSpace ℝ (Fin d) :=
  (cEnLMCState f h η R1 R2 Mf Nstar x0 ξ m).1
/-- CEnLMC particle drifts `w^m` (`0` at `m = 0`; for `m ≥ 1`, `w^m = x^{m-1} - h F^{m-1}`). -/
def cEnLMCDrift (m : ℕ) : Fin N → EuclideanSpace ℝ (Fin d) :=
  (cEnLMCState f h η R1 R2 Mf Nstar x0 ξ m).2.1
/-- CEnLMC conditional transition densities `p^m` (`0` at `m = 0`). -/
def cEnLMCDens (m : ℕ) : Fin N → ℝ := (cEnLMCState f h η R1 R2 Mf Nstar x0 ξ m).2.2
/-- CEnLMC force vector `F^m` at step `m`. -/
def cEnLMCForceAt : ℕ → Fin N → EuclideanSpace ℝ (Fin d)
  | 0 => fun i ↦ gradient f (x0 i)
  | m + 1 => cEnLMCForce f h η R1 R2 Mf Nstar (cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ (m + 1))
      (cEnLMCDrift f h η R1 R2 Mf Nstar x0 ξ (m + 1))
      (cEnLMCDens f h η R1 R2 Mf Nstar x0 ξ (m + 1)) (ξ m)
/-- CEnLMC exact-directional force vector `G^m` at step `m`. -/
def cEnLMCExactForceAt : ℕ → Fin N → EuclideanSpace ℝ (Fin d)
  | 0 => fun i ↦ gradient f (x0 i)
  | m + 1 => cEnLMCExactForce f h η R1 R2 Mf Nstar (cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ (m + 1))
      (cEnLMCDrift f h η R1 R2 Mf Nstar x0 ξ (m + 1))
      (cEnLMCDens f h η R1 R2 Mf Nstar x0 ξ (m + 1)) (ξ m)
/-- CEnLMC force approximation error `E^m_i = ∇f(x^m_i) - F^m_i`. -/
def cEnLMCErrorAt (m : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  gradient f (cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ m i) -
    cEnLMCForceAt f h η R1 R2 Mf Nstar x0 ξ m i
/-- CEnLMC neighbor count `N^m_i` at step `m` (`0` at `m = 0`). -/
def cEnLMCNeighborsAt : ℕ → Fin N → ℕ
  | 0 => fun _ ↦ 0
  | m + 1 => cEnLMCNeighbors R2 (cEnLMCDrift f h η R1 R2 Mf Nstar x0 ξ (m + 1))
/-- CEnLMC acceptance event `\Omega^m_i` at step `m` (`False` at `m = 0`). -/
def cEnLMCAcceptAt : ℕ → Fin N → Prop
  | 0 => fun _ ↦ False
  | m + 1 => cEnLMCAccept f h R1 R2 Mf Nstar (cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ (m + 1))
      (cEnLMCDrift f h η R1 R2 Mf Nstar x0 ξ (m + 1)) (ξ m)

@[simp] theorem cEnLMCPos_zero : cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ 0 = x0 := (rfl)
@[simp] theorem cEnLMCDrift_zero : cEnLMCDrift f h η R1 R2 Mf Nstar x0 ξ 0 = 0 := (rfl)
@[simp] theorem cEnLMCDens_zero : cEnLMCDens f h η R1 R2 Mf Nstar x0 ξ 0 = 0 := (rfl)
@[simp] theorem cEnLMCForceAt_zero :
    cEnLMCForceAt f h η R1 R2 Mf Nstar x0 ξ 0 = fun i ↦ gradient f (x0 i) := (rfl)
@[simp] theorem cEnLMCExactForceAt_zero :
    cEnLMCExactForceAt f h η R1 R2 Mf Nstar x0 ξ 0 = fun i ↦ gradient f (x0 i) := (rfl)
@[simp] theorem cEnLMCErrorAt_zero (i : Fin N) :
    cEnLMCErrorAt f h η R1 R2 Mf Nstar x0 ξ 0 i = 0 := by rw [cEnLMCErrorAt]; simp
theorem cEnLMCErrorAt_def (m : ℕ) (i : Fin N) :
    cEnLMCErrorAt f h η R1 R2 Mf Nstar x0 ξ m i =
      gradient f (cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ m i) -
        cEnLMCForceAt f h η R1 R2 Mf Nstar x0 ξ m i := (rfl)
@[simp] theorem cEnLMCDrift_succ (m : ℕ) :
    cEnLMCDrift f h η R1 R2 Mf Nstar x0 ξ (m + 1) = fun i ↦
      cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ m i -
        h • cEnLMCForceAt f h η R1 R2 Mf Nstar x0 ξ m i := by cases m <;> rfl
@[simp] theorem cEnLMCDens_succ (m : ℕ) :
    cEnLMCDens f h η R1 R2 Mf Nstar x0 ξ (m + 1) =
      fun i ↦ gaussianStepDensity d h (ξ m i) := (rfl)
@[simp] theorem cEnLMCPos_succ (m : ℕ) :
    cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ (m + 1) = fun i ↦
      cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ m i -
        h • cEnLMCForceAt f h η R1 R2 Mf Nstar x0 ξ m i + √(2 * h) • ξ m i := by cases m <;> rfl
theorem cEnLMCPos_one : cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ 1 =
    fun i ↦ x0 i - h • gradient f (x0 i) + √(2 * h) • ξ 0 i := by simp
theorem cEnLMCForceAt_succ (m : ℕ) : cEnLMCForceAt f h η R1 R2 Mf Nstar x0 ξ (m + 1) =
    cEnLMCForce f h η R1 R2 Mf Nstar (cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ (m + 1))
      (cEnLMCDrift f h η R1 R2 Mf Nstar x0 ξ (m + 1))
      (cEnLMCDens f h η R1 R2 Mf Nstar x0 ξ (m + 1)) (ξ m) := (rfl)
theorem cEnLMCExactForceAt_succ (m : ℕ) : cEnLMCExactForceAt f h η R1 R2 Mf Nstar x0 ξ (m + 1) =
    cEnLMCExactForce f h η R1 R2 Mf Nstar (cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ (m + 1))
      (cEnLMCDrift f h η R1 R2 Mf Nstar x0 ξ (m + 1))
      (cEnLMCDens f h η R1 R2 Mf Nstar x0 ξ (m + 1)) (ξ m) := (rfl)
@[simp] theorem cEnLMCNeighborsAt_zero (i : Fin N) :
    cEnLMCNeighborsAt f h η R1 R2 Mf Nstar x0 ξ 0 i = 0 := (rfl)
theorem cEnLMCNeighborsAt_succ (m : ℕ) (i : Fin N) :
    cEnLMCNeighborsAt f h η R1 R2 Mf Nstar x0 ξ (m + 1) i =
      cEnLMCNeighbors R2 (cEnLMCDrift f h η R1 R2 Mf Nstar x0 ξ (m + 1)) i := (rfl)
@[simp] theorem cEnLMCAcceptAt_zero (i : Fin N) :
    cEnLMCAcceptAt f h η R1 R2 Mf Nstar x0 ξ 0 i ↔ False := Iff.rfl
theorem cEnLMCAcceptAt_succ (m : ℕ) (i : Fin N) :
    cEnLMCAcceptAt f h η R1 R2 Mf Nstar x0 ξ (m + 1) i ↔
      cEnLMCAccept f h R1 R2 Mf Nstar (cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ (m + 1))
        (cEnLMCDrift f h η R1 R2 Mf Nstar x0 ξ (m + 1)) (ξ m) i := Iff.rfl
theorem cEnLMCPos_eq_drift_add_noise {m : ℕ} (hm : 1 ≤ m) (i : Fin N) :
    cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ m i =
      cEnLMCDrift f h η R1 R2 Mf Nstar x0 ξ m i + √(2 * h) • ξ (m - 1) i := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; simp

end CEnLMC

/-! ### Classical LMC and Coupling Identities -/

/-- Single-particle classical Langevin Monte Carlo trajectory `z^m`. -/
def lmcPosSingle {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (z0 : EuclideanSpace ℝ (Fin d)) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => z0
  | m + 1 => let z := lmcPosSingle f h z0 ζ m; z - h • gradient f z + √(2 * h) • ζ m

/-- Single-particle classical LMC drift `\tilde{w}^m` (`0` at `m = 0`). -/
def lmcDriftSingle {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (z0 : EuclideanSpace ℝ (Fin d)) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | m + 1 => let z := lmcPosSingle f h z0 ζ m; z - h • gradient f z

/-- Coupled classical LMC ensemble trajectory `z^m` sharing `(x0, ξ)` with CEnLMC. -/
def lmcPos {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin N → EuclideanSpace ℝ (Fin d)
  | 0 => x0
  | m + 1 => fun i ↦
    lmcPos f h x0 ξ m i - h • gradient f (lmcPos f h x0 ξ m i) + √(2 * h) • ξ m i

/-- Coupled classical LMC drift `\tilde{w}^m` (`0` at `m = 0`). -/
def lmcDrift {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin N → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | m + 1 => fun i ↦ lmcPos f h x0 ξ m i - h • gradient f (lmcPos f h x0 ξ m i)

section LMC

variable {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
  (z0 : EuclideanSpace ℝ (Fin d)) (ζ : ℕ → EuclideanSpace ℝ (Fin d))
  (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Fin N → EuclideanSpace ℝ (Fin d))

@[simp] theorem lmcPosSingle_zero : lmcPosSingle f h z0 ζ 0 = z0 := (rfl)
@[simp] theorem lmcPosSingle_succ (m : ℕ) : lmcPosSingle f h z0 ζ (m + 1) =
    lmcPosSingle f h z0 ζ m - h • gradient f (lmcPosSingle f h z0 ζ m) + √(2 * h) • ζ m := (rfl)
@[simp] theorem lmcDriftSingle_zero : lmcDriftSingle f h z0 ζ 0 = 0 := (rfl)
@[simp] theorem lmcDriftSingle_succ (m : ℕ) : lmcDriftSingle f h z0 ζ (m + 1) =
    lmcPosSingle f h z0 ζ m - h • gradient f (lmcPosSingle f h z0 ζ m) := (rfl)
@[simp] theorem lmcPos_zero : lmcPos f h x0 ξ 0 = x0 := (rfl)
@[simp] theorem lmcPos_succ (m : ℕ) : lmcPos f h x0 ξ (m + 1) = fun i ↦
    lmcPos f h x0 ξ m i - h • gradient f (lmcPos f h x0 ξ m i) + √(2 * h) • ξ m i := (rfl)
@[simp] theorem lmcDrift_zero : lmcDrift f h x0 ξ 0 = 0 := (rfl)
@[simp] theorem lmcDrift_succ (m : ℕ) : lmcDrift f h x0 ξ (m + 1) = fun i ↦
    lmcPos f h x0 ξ m i - h • gradient f (lmcPos f h x0 ξ m i) := (rfl)

theorem lmcPos_eq_single (m : ℕ) (i : Fin N) :
    lmcPos f h x0 ξ m i = lmcPosSingle f h (x0 i) (fun k ↦ ξ k i) m := by
  induction m with | zero => rfl | succ m ih => simp [ih]

theorem lmcDrift_eq_single (m : ℕ) (i : Fin N) :
    lmcDrift f h x0 ξ m i = lmcDriftSingle f h (x0 i) (fun k ↦ ξ k i) m := by
  cases m with | zero => rfl | succ m => simp [lmcPos_eq_single]

/-- Since CEnLMC and classical LMC share `\xi^{m-1}_i`, their drift difference equals their
position difference for `m ≥ 1`. -/
theorem cEnLMCDrift_sub_lmcDrift_eq (η R1 R2 Mf Nstar : ℝ) {m : ℕ} (hm : 1 ≤ m) (i : Fin N) :
    cEnLMCDrift f h η R1 R2 Mf Nstar x0 ξ m i - lmcDrift f h x0 ξ m i =
      cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ m i - lmcPos f h x0 ξ m i := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [cEnLMCPos_succ, cEnLMCDrift_succ, lmcPos_succ, lmcDrift_succ]; abel

theorem cEnLMCPos_one_eq_lmcPos_one (η R1 R2 Mf Nstar : ℝ) (i : Fin N) :
    cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ 1 i = lmcPos f h x0 ξ 1 i := by simp

theorem cEnLMCPos_sub_lmcPos_succ (η R1 R2 Mf Nstar : ℝ) (m : ℕ) (i : Fin N) :
    cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ (m + 1) i - lmcPos f h x0 ξ (m + 1) i =
      (cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ m i - lmcPos f h x0 ξ m i) -
        h • (gradient f (cEnLMCPos f h η R1 R2 Mf Nstar x0 ξ m i) -
          gradient f (lmcPos f h x0 ξ m i)) +
        h • cEnLMCErrorAt f h η R1 R2 Mf Nstar x0 ξ m i := by
  simp only [cEnLMCPos_succ, lmcPos_succ, cEnLMCErrorAt_def, smul_sub]; abel

end LMC

/-! ### Particle Noise Filtrations, Measurability, and Disintegration Helpers -/

/-- Flattened family `(x_0, \xi_0, \xi_1, \dots)` indexed by `Option ℕ × Fin N`. -/
def particleNoiseFamily {d N : ℕ} {Ω : Type*}
    (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) :
    Option ℕ × Fin N → Ω → EuclideanSpace ℝ (Fin d) :=
  fun p ω ↦ match p.1 with | none => x0 p.2 ω | some m => ξ m p.2 ω

/-- Past `\sigma`-algebra generated by `x0` and `(\xi_k)_{k < m}`. -/
@[instance_reducible]
def pastSigma {d N : ℕ} {Ω : Type*}
    (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) : MeasurableSpace Ω :=
  blockSigma (particleNoiseFamily x0 ξ) {p | Option.elim p.1 True (· < m)}

/-- Past `\sigma`-algebra augmented with particle `i`'s step-`m` noise `\xi^m_i`. -/
@[instance_reducible]
def pastPlusSigma {d N : ℕ} {Ω : Type*}
    (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (i : Fin N) : MeasurableSpace Ω :=
  pastSigma x0 ξ m ⊔ MeasurableSpace.comap (ξ m i) inferInstance

/-- Tuple collecting `x0` and `(\xi_k)_{k < m}`. -/
def pastTuple {d N : ℕ} {Ω : Type*}
    (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (ω : Ω) :
    (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin N → EuclideanSpace ℝ (Fin d)) :=
  (fun i ↦ x0 i ω, fun k i ↦ ξ k i ω)

private lemma measurable_pi_sigma {α ι β : Type*} (mα : MeasurableSpace α) [MeasurableSpace β]
    {f : α → ι → β} (hf : ∀ i, Measurable[mα] (fun a ↦ f a i)) : Measurable[mα] f :=
  (@measurable_pi_iff α ι (fun _ ↦ β) mα _ f).mpr hf

private lemma measurable_prodMk_sigma {α β γ : Type*} (mα : MeasurableSpace α)
    [MeasurableSpace β] [MeasurableSpace γ] {f : α → β} {g : α → γ}
    (hf : Measurable[mα] f) (hg : Measurable[mα] g) : Measurable[mα] (fun a ↦ (f a, g a)) :=
  Measurable.prodMk (m := mα) hf hg

section Filtration

variable {d N : ℕ} {Ω : Type*}

theorem pastSigma_mono (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) : Monotone (pastSigma x0 ξ) := by
  intro m n hmn
  refine blockSigma_mono fun p hp ↦ ?_
  rcases p with ⟨_ | k, i⟩
  · exact trivial
  · exact Nat.lt_of_lt_of_le hp hmn

theorem pastSigma_le [MeasurableSpace Ω] {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) :
    pastSigma x0 ξ m ≤ (inferInstance : MeasurableSpace Ω) := by
  refine blockSigma_le _ fun p _ ↦ ?_
  rcases p with ⟨_ | k, i⟩ <;> [exact hx0 i; exact hξ k i]

theorem pastSigma_le_pastPlusSigma (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (i : Fin N) :
    pastSigma x0 ξ m ≤ pastPlusSigma x0 ξ m i := le_sup_left
theorem measurable_x0_pastSigma (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (i : Fin N) :
    Measurable[pastSigma x0 ξ m] (x0 i) :=
  measurable_blockSigma_of_mem (Z := particleNoiseFamily x0 ξ) (i := (none, i)) trivial
theorem measurable_xi_pastSigma (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) {k m : ℕ} (hkm : k < m) (i : Fin N) :
    Measurable[pastSigma x0 ξ m] (ξ k i) :=
  measurable_blockSigma_of_mem (Z := particleNoiseFamily x0 ξ) (i := (some k, i)) hkm
theorem pastPlusSigma_le_pastSigma_succ (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (i : Fin N) :
    pastPlusSigma x0 ξ m i ≤ pastSigma x0 ξ (m + 1) :=
  sup_le (pastSigma_mono x0 ξ (Nat.le_succ m))
    ((measurable_iff_comap_le).mp (measurable_xi_pastSigma x0 ξ (Nat.lt_succ_self m) i))
theorem pastPlusSigma_le [MeasurableSpace Ω] {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) (i : Fin N) :
    pastPlusSigma x0 ξ m i ≤ (inferInstance : MeasurableSpace Ω) :=
  (pastPlusSigma_le_pastSigma_succ x0 ξ m i).trans (pastSigma_le hx0 hξ (m + 1))
theorem measurable_xi_pastPlusSigma (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (i : Fin N) :
    Measurable[pastPlusSigma x0 ξ m i] (ξ m i) :=
  (Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl
theorem measurable_pastTuple_pastSigma (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Measurable[pastSigma x0 ξ m] (pastTuple x0 ξ m) :=
  measurable_prodMk_sigma (pastSigma x0 ξ m)
    (measurable_pi_sigma _ (measurable_x0_pastSigma x0 ξ m))
    (measurable_pi_sigma _ fun k ↦ measurable_pi_sigma _ (measurable_xi_pastSigma x0 ξ k.isLt))
theorem measurable_pastTuple [MeasurableSpace Ω] {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) :
    Measurable (pastTuple x0 ξ m) :=
  (measurable_pastTuple_pastSigma x0 ξ m).mono (pastSigma_le hx0 hξ m) le_rfl

/-! #### Measurability of EnLMC, CEnLMC, and LMC Trajectories -/

section EnLMCMeas

variable {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (h η : ℝ)
include hf

private lemma measurable_enLMCState_gen {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {p0 : Fin N → Ω → ℝ} {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (mF : ℕ → MeasurableSpace Ω) (hmF : Monotone mF) (hx0 : ∀ i, Measurable[mF 0] (x0 i))
    (hp0 : ∀ i, Measurable[mF 0] (p0 i)) (hξ : ∀ k i, Measurable[mF (k + 1)] (ξ k i)) (m : ℕ) :
    Measurable[mF m] (fun ω ↦
      enLMCState f h η (fun i ↦ x0 i ω) (fun i ↦ p0 i ω) (fun k i ↦ ξ k i ω) m) := by
  induction m with
  | zero =>
    exact measurable_prodMk_sigma (mF 0) (measurable_pi_sigma _ hx0) (measurable_pi_sigma _ hp0)
  | succ m ih =>
    have ih' := ih.mono (hmF (Nat.le_succ m)) le_rfl
    have hx := measurable_fst.comp ih'
    have hxi := measurable_pi_sigma (mF (m + 1)) (hξ m)
    have hF := measurable_pi_sigma (mF (m + 1)) fun i ↦ (measurable_enLMCForce hf η i).comp ih'
    exact measurable_prodMk_sigma (mF (m + 1))
      (measurable_pi_sigma _ fun i ↦ (((measurable_pi_apply i).comp hx).sub
        (((measurable_pi_apply i).comp hF).const_smul h)).add
        (((measurable_pi_apply i).comp hxi).const_smul √(2 * h)))
      (measurable_pi_sigma _ fun i ↦
        (measurable_gaussianStepDensity d h).comp ((measurable_pi_apply i).comp hxi))

theorem measurable_enLMCState_pastSigma {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {p0 : Fin N → Ω → ℝ} {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hp0 : ∀ i, Measurable[pastSigma x0 ξ 0] (p0 i)) (m : ℕ) :
    Measurable[pastSigma x0 ξ m] (fun ω ↦
      enLMCState f h η (fun i ↦ x0 i ω) (fun i ↦ p0 i ω) (fun k i ↦ ξ k i ω) m) :=
  measurable_enLMCState_gen hf h η (pastSigma x0 ξ) (pastSigma_mono x0 ξ)
    (measurable_x0_pastSigma x0 ξ 0) hp0
    (fun k i ↦ measurable_xi_pastSigma x0 ξ (Nat.lt_succ_self k) i) m
theorem measurable_enLMCPos_pastSigma {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {p0 : Fin N → Ω → ℝ} {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hp0 : ∀ i, Measurable[pastSigma x0 ξ 0] (p0 i)) (m : ℕ) :
    Measurable[pastSigma x0 ξ m]
      (fun ω ↦ enLMCPos f h η (fun i ↦ x0 i ω) (fun i ↦ p0 i ω) (fun k i ↦ ξ k i ω) m) :=
  measurable_fst.comp (measurable_enLMCState_pastSigma hf h η hp0 m)
theorem measurable_enLMCDriftAt_pastSigma {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {p0 : Fin N → Ω → ℝ} {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hp0 : ∀ i, Measurable[pastSigma x0 ξ 0] (p0 i)) (m : ℕ) :
    Measurable[pastSigma x0 ξ m]
      (fun ω ↦ enLMCDriftAt f h η (fun i ↦ x0 i ω) (fun i ↦ p0 i ω) (fun k i ↦ ξ k i ω) m) :=
  have hst := measurable_enLMCState_pastSigma hf h η hp0 m
  measurable_pi_sigma _ fun i ↦ ((measurable_pi_apply i).comp (measurable_fst.comp hst)).sub
    (((measurable_enLMCForce hf η i).comp hst).const_smul h)
private lemma measurable_enLMCState [MeasurableSpace Ω] {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) {p0 : Fin N → Ω → ℝ} (hp0 : ∀ i, Measurable (p0 i))
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) :
    Measurable (fun ω ↦
      enLMCState f h η (fun i ↦ x0 i ω) (fun i ↦ p0 i ω) (fun k i ↦ ξ k i ω) m) :=
  measurable_enLMCState_gen hf h η (fun _ ↦ inferInstance) monotone_const hx0 hp0 hξ m
theorem measurable_enLMCPos [MeasurableSpace Ω] {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) {p0 : Fin N → Ω → ℝ} (hp0 : ∀ i, Measurable (p0 i))
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) :
    Measurable (fun ω ↦
      enLMCPos f h η (fun i ↦ x0 i ω) (fun i ↦ p0 i ω) (fun k i ↦ ξ k i ω) m) :=
  (measurable_enLMCState hf h η hx0 hp0 hξ m).fst
theorem measurable_enLMCDriftAt [MeasurableSpace Ω] {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) {p0 : Fin N → Ω → ℝ} (hp0 : ∀ i, Measurable (p0 i))
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) :
    Measurable (fun ω ↦
      enLMCDriftAt f h η (fun i ↦ x0 i ω) (fun i ↦ p0 i ω) (fun k i ↦ ξ k i ω) m) :=
  have hst := measurable_enLMCState hf h η hx0 hp0 hξ m
  measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hst.fst).sub
    (((measurable_enLMCForce hf η i).comp hst).const_smul h)
theorem measurable_enLMCForceAt [MeasurableSpace Ω] {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) {p0 : Fin N → Ω → ℝ} (hp0 : ∀ i, Measurable (p0 i))
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) :
    Measurable (fun ω ↦
      enLMCForceAt f h η (fun i ↦ x0 i ω) (fun i ↦ p0 i ω) (fun k i ↦ ξ k i ω) m) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_enLMCForce hf η i).comp (measurable_enLMCState hf h η hx0 hp0 hξ m)

end EnLMCMeas

private lemma measurable_cEnLMC_tuple_pastSigma {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hgf : Measurable (gradient f)) (h η R1 R2 Mf Nstar : ℝ)
    (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Measurable[pastSigma x0 ξ m] (fun ω ↦
      cEnLMCState f h η R1 R2 Mf Nstar (fun i ↦ x0 i ω) (fun k i ↦ ξ k i ω) m) ∧
    Measurable[pastSigma x0 ξ m] (fun ω ↦
      cEnLMCForceAt f h η R1 R2 Mf Nstar (fun i ↦ x0 i ω) (fun k i ↦ ξ k i ω) m) ∧
    Measurable[pastSigma x0 ξ m] (fun ω ↦
      cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun i ↦ x0 i ω) (fun k i ↦ ξ k i ω) m) := by
  induction m with
  | zero =>
    have hx0m : Measurable[pastSigma x0 ξ 0] (fun ω i ↦ x0 i ω) :=
      measurable_pi_sigma _ (measurable_x0_pastSigma x0 ξ 0)
    have hgrad := (measurable_pi_iff.mpr fun i ↦ hgf.comp (measurable_pi_apply i)).comp hx0m
    exact ⟨measurable_prodMk_sigma _ hx0m (@measurable_const _ _ _ (pastSigma x0 ξ 0) (0, 0)),
      hgrad, hgrad⟩
  | succ m ih =>
    have hle := pastSigma_mono x0 ξ (Nat.le_succ m)
    have hx_m := measurable_fst.comp (ih.1.mono hle le_rfl)
    have hF_m := ih.2.1.mono hle le_rfl
    have hxi_m := measurable_pi_sigma (pastSigma x0 ξ (m + 1))
      (measurable_xi_pastSigma x0 ξ (Nat.lt_succ_self m))
    have hw_next : Measurable[pastSigma x0 ξ (m + 1)] (fun ω ↦
        cEnLMCDrift f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) (m + 1)) := by
      refine measurable_pi_sigma _ fun i ↦ ?_; simp_rw [cEnLMCDrift_succ]
      exact ((measurable_pi_apply i).comp hx_m).sub
        (((measurable_pi_apply i).comp hF_m).const_smul h)
    have hx_next : Measurable[pastSigma x0 ξ (m + 1)] (fun ω ↦
        cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) (m + 1)) := by
      refine measurable_pi_sigma _ fun i ↦ ?_
      simp_rw [cEnLMCPos_eq_drift_add_noise f h η R1 R2 Mf Nstar _ _ (Nat.succ_pos m) i]
      exact ((measurable_pi_apply i).comp hw_next).add
        (((measurable_pi_apply i).comp hxi_m).const_smul √(2 * h))
    have hp_next : Measurable[pastSigma x0 ξ (m + 1)] (fun ω ↦
        cEnLMCDens f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) (m + 1)) := by
      refine measurable_pi_sigma _ fun i ↦ ?_; simp_rw [cEnLMCDens_succ]
      exact (measurable_gaussianStepDensity d h).comp ((measurable_pi_apply i).comp hxi_m)
    exact ⟨measurable_prodMk_sigma _ hx_next (measurable_prodMk_sigma _ hw_next hp_next),
      measurable_pi_sigma _ fun i ↦ measurable_cEnLMCForce_of (mα := pastSigma x0 ξ (m + 1))
        hf hgf h η R1 R2 Mf Nstar hx_next hw_next hp_next hxi_m i,
      measurable_pi_sigma _ fun i ↦ measurable_cEnLMCExactForce_of (mα := pastSigma x0 ξ (m + 1))
        hf hgf h η R1 R2 Mf Nstar hx_next hw_next hp_next hxi_m i⟩

section CEnLMCMeas

variable {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
  (hgf : Measurable (gradient f)) (h η R1 R2 Mf Nstar : ℝ)
include hf hgf

theorem measurable_cEnLMCPos_pastSigma (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Measurable[pastSigma x0 ξ m] (fun ω ↦
      cEnLMCPos f h η R1 R2 Mf Nstar (fun i ↦ x0 i ω) (fun k i ↦ ξ k i ω) m) :=
  measurable_fst.comp (measurable_cEnLMC_tuple_pastSigma hf hgf h η R1 R2 Mf Nstar x0 ξ m).1
theorem measurable_cEnLMCForceAt_pastSigma (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Measurable[pastSigma x0 ξ m] (fun ω ↦
      cEnLMCForceAt f h η R1 R2 Mf Nstar (fun i ↦ x0 i ω) (fun k i ↦ ξ k i ω) m) :=
  (measurable_cEnLMC_tuple_pastSigma hf hgf h η R1 R2 Mf Nstar x0 ξ m).2.1
theorem measurable_cEnLMCDrift_succ_pastSigma (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Measurable[pastSigma x0 ξ m] (fun ω ↦
      cEnLMCDrift f h η R1 R2 Mf Nstar (fun i ↦ x0 i ω) (fun k i ↦ ξ k i ω) (m + 1)) := by
  have hx := measurable_cEnLMCPos_pastSigma hf hgf h η R1 R2 Mf Nstar x0 ξ m
  have hF := measurable_cEnLMCForceAt_pastSigma hf hgf h η R1 R2 Mf Nstar x0 ξ m
  refine measurable_pi_sigma _ fun i ↦ ?_; simp_rw [cEnLMCDrift_succ]
  exact ((measurable_pi_apply i).comp hx).sub (((measurable_pi_apply i).comp hF).const_smul h)
theorem measurable_cEnLMCPos [MeasurableSpace Ω] {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) :
    Measurable (fun ω ↦
      cEnLMCPos f h η R1 R2 Mf Nstar (fun i ↦ x0 i ω) (fun k i ↦ ξ k i ω) m) :=
  (measurable_cEnLMCPos_pastSigma hf hgf h η R1 R2 Mf Nstar x0 ξ m).mono
    (pastSigma_le hx0 hξ m) le_rfl
theorem measurable_cEnLMCDrift [MeasurableSpace Ω] {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) :
    Measurable (fun ω ↦
      cEnLMCDrift f h η R1 R2 Mf Nstar (fun i ↦ x0 i ω) (fun k i ↦ ξ k i ω) m) := by
  cases m with
  | zero => exact measurable_const
  | succ m =>
    exact (measurable_cEnLMCDrift_succ_pastSigma hf hgf h η R1 R2 Mf Nstar x0 ξ m).mono
      (pastSigma_le hx0 hξ m) le_rfl
theorem measurable_cEnLMCForceAt [MeasurableSpace Ω] {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) :
    Measurable (fun ω ↦
      cEnLMCForceAt f h η R1 R2 Mf Nstar (fun i ↦ x0 i ω) (fun k i ↦ ξ k i ω) m) :=
  (measurable_cEnLMCForceAt_pastSigma hf hgf h η R1 R2 Mf Nstar x0 ξ m).mono
    (pastSigma_le hx0 hξ m) le_rfl
theorem measurable_cEnLMCExactForceAt [MeasurableSpace Ω]
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) :
    Measurable (fun ω ↦
      cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun i ↦ x0 i ω) (fun k i ↦ ξ k i ω) m) :=
  (measurable_cEnLMC_tuple_pastSigma hf hgf h η R1 R2 Mf Nstar x0 ξ m).2.2.mono
    (pastSigma_le hx0 hξ m) le_rfl
theorem measurable_cEnLMCErrorAt [MeasurableSpace Ω]
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) (i : Fin N) :
    Measurable (fun ω ↦
      cEnLMCErrorAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) :=
  (hgf.comp ((measurable_pi_apply i).comp
    (measurable_cEnLMCPos hf hgf h η R1 R2 Mf Nstar hx0 hξ m))).sub
    ((measurable_pi_apply i).comp
      (measurable_cEnLMCForceAt hf hgf h η R1 R2 Mf Nstar hx0 hξ m))

end CEnLMCMeas

section LMCMeas

variable [MeasurableSpace Ω] {f : EuclideanSpace ℝ (Fin d) → ℝ} (hgf : Measurable (gradient f))
  (h : ℝ)
include hgf

theorem measurable_lmcPosSingle {z0 : Ω → EuclideanSpace ℝ (Fin d)} (hz0 : Measurable z0)
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : ∀ k, Measurable (ζ k)) (m : ℕ) :
    Measurable (fun ω ↦ lmcPosSingle f h (z0 ω) (fun k ↦ ζ k ω) m) := by
  induction m with
  | zero => exact hz0
  | succ m ih => exact (ih.sub ((hgf.comp ih).const_smul h)).add ((hζ m).const_smul √(2 * h))
theorem measurable_lmcDriftSingle {z0 : Ω → EuclideanSpace ℝ (Fin d)} (hz0 : Measurable z0)
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : ∀ k, Measurable (ζ k)) (m : ℕ) :
    Measurable (fun ω ↦ lmcDriftSingle f h (z0 ω) (fun k ↦ ζ k ω) m) := by
  cases m with
  | zero => exact measurable_const
  | succ m =>
    have hz := measurable_lmcPosSingle hgf h hz0 hζ m
    exact hz.sub ((hgf.comp hz).const_smul h)
theorem measurable_lmcPos {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) :
    Measurable (fun ω ↦ lmcPos f h (fun i ↦ x0 i ω) (fun k i ↦ ξ k i ω) m) :=
  measurable_pi_iff.mpr fun i ↦ by
    simp_rw [lmcPos_eq_single]; exact measurable_lmcPosSingle hgf h (hx0 i) (fun k ↦ hξ k i) m
theorem measurable_lmcDrift {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ i, Measurable (x0 i)) {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ k i, Measurable (ξ k i)) (m : ℕ) :
    Measurable (fun ω ↦ lmcDrift f h (fun i ↦ x0 i ω) (fun k i ↦ ξ k i ω) m) :=
  measurable_pi_iff.mpr fun i ↦ by
    simp_rw [lmcDrift_eq_single]; exact measurable_lmcDriftSingle hgf h (hx0 i) (fun k ↦ hξ k i) m

end LMCMeas

end Filtration

/-! #### Particle Noise Assumption, Joint Existence, and Disintegration Helpers -/

/-- Predicate expressing that `x0` are i.i.d. with law `q0`, `ξ m i` are i.i.d. standard Gaussian
innovations on `EuclideanSpace ℝ (Fin d)`, all components are measurable, and `(x0, ξ)` is jointly
independent under probability measure `P`. -/
def IsParticleNoise {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (q0 : Measure (EuclideanSpace ℝ (Fin d))) (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i, Measurable (x0 i)) ∧ (∀ m i, Measurable (ξ m i)) ∧
  (∀ i, HasLaw (x0 i) q0 P) ∧
  (∀ m i, HasLaw (ξ m i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) ∧
  iIndepFun (particleNoiseFamily x0 ξ) P

theorem isParticleNoise_iff {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (q0 : Measure (EuclideanSpace ℝ (Fin d))) (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) :
    IsParticleNoise q0 x0 ξ P ↔
      IsProbabilityMeasure P ∧ (∀ i, Measurable (x0 i)) ∧ (∀ m i, Measurable (ξ m i)) ∧
      (∀ i, HasLaw (x0 i) q0 P) ∧
      (∀ m i, HasLaw (ξ m i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) ∧
      iIndepFun (particleNoiseFamily x0 ξ) P := Iff.rfl

private lemma iIndep_blockSigma_of_pairwise_disjoint {d : ℕ} {Ω α ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : α → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ_indep : iIndepFun Z P) (hZ : ∀ a, Measurable (Z a))
    {S : ι → Set α} (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    iIndep (fun i ↦ blockSigma Z (S i)) P := by
  classical
  have hP : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  rw [iIndep_iff]; intro t A hA
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h_meas_s : MeasurableSet[blockSigma Z (⋃ i ∈ s, S i)] (⋂ i ∈ s, A i) :=
      Finset.measurableSet_biInter s fun i hi ↦
        (blockSigma_mono (Set.subset_biUnion_of_mem hi)) _ (hA i (Finset.mem_insert_of_mem hi))
    have h_disj : Disjoint (S a) (⋃ i ∈ s, S i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hS (fun hEq ↦ ha (hEq ▸ hi))
    have h_ind := indep_blockSigma_of_disjoint hZ_indep hZ h_disj
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      (Indep_iff _ _ P).1 h_ind _ _ (hA a (Finset.mem_insert_self a s)) h_meas_s,
      ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))]

private lemma comap_le_blockSigma {d N : ℕ} {Ω : Type*}
    (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {p : Option ℕ × Fin N} {S : Set (Option ℕ × Fin N)} (hp : p ∈ S) :
    MeasurableSpace.comap (particleNoiseFamily x0 ξ p) inferInstance ≤
      blockSigma (particleNoiseFamily x0 ξ) S :=
  (measurable_blockSigma_of_mem (Z := particleNoiseFamily x0 ξ) (i := p) hp).comap_le

namespace IsParticleNoise

variable {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
  {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}

theorem isProbabilityMeasure (h : IsParticleNoise q0 x0 ξ P) : IsProbabilityMeasure P := h.1
theorem measurable_x0 (h : IsParticleNoise q0 x0 ξ P) (i : Fin N) : Measurable (x0 i) := h.2.1 i
theorem measurable_xi (h : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    Measurable (ξ m i) := h.2.2.1 m i
theorem hasLaw_x0 (h : IsParticleNoise q0 x0 ξ P) (i : Fin N) : HasLaw (x0 i) q0 P := h.2.2.2.1 i
theorem hasLaw_xi (h : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    HasLaw (ξ m i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P := h.2.2.2.2.1 m i
theorem iIndepFun (h : IsParticleNoise q0 x0 ξ P) :
    ProbabilityTheory.iIndepFun (particleNoiseFamily x0 ξ) P := h.2.2.2.2.2
theorem measurable_particleNoiseFamily (h : IsParticleNoise q0 x0 ξ P)
    (p : Option ℕ × Fin N) : Measurable (particleNoiseFamily x0 ξ p) := by
  rcases p with ⟨_ | k, i⟩ <;> [exact h.measurable_x0 i; exact h.measurable_xi k i]
theorem pastSigma_le (h : IsParticleNoise q0 x0 ξ P) (m : ℕ) :
    pastSigma x0 ξ m ≤ (inferInstance : MeasurableSpace Ω) :=
  Papers.arxiv_2102_04279.pastSigma_le h.measurable_x0 h.measurable_xi m
theorem pastPlusSigma_le (h : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    pastPlusSigma x0 ξ m i ≤ (inferInstance : MeasurableSpace Ω) :=
  Papers.arxiv_2102_04279.pastPlusSigma_le h.measurable_x0 h.measurable_xi m i
theorem iIndepFun_noise (h : IsParticleNoise q0 x0 ξ P) (m : ℕ) :
    ProbabilityTheory.iIndepFun (ξ m) P :=
  h.iIndepFun.precomp (g := fun i : Fin N ↦ (some m, i)) fun i j hij ↦ by simpa using hij
theorem hasLaw_noiseVec (h : IsParticleNoise q0 x0 ξ P) (m : ℕ) :
    HasLaw (fun ω i ↦ ξ m i ω)
      (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) P :=
  (h.iIndepFun_noise m).hasLaw_pi (h.hasLaw_xi m)

theorem indep_noiseVec_pastSigma (h : IsParticleNoise q0 x0 ξ P) (m : ℕ) :
    Indep (MeasurableSpace.comap (fun ω i ↦ ξ m i ω) inferInstance) (pastSigma x0 ξ m) P := by
  have hdisj : Disjoint {p : Option ℕ × Fin N | p.1 = some m}
      {p : Option ℕ × Fin N | Option.elim p.1 True (· < m)} := by
    rw [Set.disjoint_left]; rintro ⟨_ | k, i⟩ hp1 hp2
    · simp at hp1
    · simp only [Set.mem_ofPred_eq, Option.some.injEq] at hp1; subst hp1; exact Nat.lt_irrefl k hp2
  refine indep_of_indep_of_le_left
    (indep_blockSigma_of_disjoint h.iIndepFun h.measurable_particleNoiseFamily hdisj) ?_
  rw [← measurable_iff_comap_le]
  exact measurable_pi_sigma _
    fun i ↦ measurable_blockSigma_of_mem (Z := particleNoiseFamily x0 ξ) (i := (some m, i)) rfl

theorem indepFun_of_measurable_pastSigma (h : IsParticleNoise q0 x0 ξ P)
    {α : Type*} [MeasurableSpace α] {X : Ω → α} {m : ℕ}
    (hX : Measurable[pastSigma x0 ξ m] X) : IndepFun X (fun ω i ↦ ξ m i ω) P :=
  (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_left (h.indep_noiseVec_pastSigma m).symm hX.comap_le)

theorem indepFun_noise_past (h : IsParticleNoise q0 x0 ξ P) (m : ℕ) :
    IndepFun (fun ω i ↦ ξ m i ω) (pastTuple x0 ξ m) P :=
  (h.indepFun_of_measurable_pastSigma (measurable_pastTuple_pastSigma x0 ξ m)).symm

theorem hasLaw_prod_noiseVec_of_measurable_pastSigma (h : IsParticleNoise q0 x0 ξ P)
    {α : Type*} [MeasurableSpace α] {X : Ω → α} {m : ℕ}
    (hX : Measurable[pastSigma x0 ξ m] X) :
    HasLaw (fun ω ↦ (X ω, fun i ↦ ξ m i ω))
      ((P.map X).prod (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hX_meas : Measurable X := hX.mono (h.pastSigma_le m) le_rfl
  have hY_meas : Measurable (fun ω i ↦ ξ m i ω) := measurable_pi_iff.mpr (h.measurable_xi m)
  rw [← (h.hasLaw_noiseVec m).map_eq]
  exact (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hX_meas.aemeasurable)
    (hasLaw_map hY_meas.aemeasurable)).mp (h.indepFun_of_measurable_pastSigma hX)

theorem iIndep_option_of_measurable_pastSigma (h : IsParticleNoise q0 x0 ξ P)
    {α : Type*} [MeasurableSpace α] {X : Ω → α} {m : ℕ}
    (hX : Measurable[pastSigma x0 ξ m] X) :
    ProbabilityTheory.iIndep (fun p : Option (Fin N) ↦ match p with
      | none => MeasurableSpace.comap X inferInstance
      | some i => MeasurableSpace.comap (ξ m i) inferInstance) P := by
  let S : Option (Fin N) → Set (Option ℕ × Fin N)
    | none => {p | Option.elim p.1 True (· < m)} | some i => {(some m, i)}
  have hdisj : Pairwise (fun a b ↦ Disjoint (S a) (S b)) := by
    rintro (_ | i) (_ | j) hab
    · exact absurd rfl hab
    · exact Set.disjoint_singleton_right.mpr (Nat.lt_irrefl m)
    · exact Set.disjoint_singleton_left.mpr (Nat.lt_irrefl m)
    · exact Set.disjoint_singleton.mpr fun hEq ↦ hab (congrArg some (Prod.ext_iff.mp hEq).2)
  refine ProbabilityTheory.iIndep_of_iIndep_of_le
    (iIndep_blockSigma_of_pairwise_disjoint h.iIndepFun h.measurable_particleNoiseFamily hdisj) ?_
  rintro (_ | i) <;> [exact hX.comap_le;
    exact comap_le_blockSigma x0 ξ (p := (some m, i)) (Set.mem_singleton _)]

theorem condExp_comp_pastSigma (h : IsParticleNoise q0 x0 ξ P)
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : Ω → α} {m : ℕ} (hX : Measurable[pastSigma x0 ξ m] X)
    {g : α × (Fin N → EuclideanSpace ℝ (Fin d)) → E} (hg : StronglyMeasurable g)
    (hint : Integrable (fun ω ↦ g (X ω, fun i ↦ ξ m i ω)) P) :
    P[fun ω ↦ g (X ω, fun i ↦ ξ m i ω) | pastSigma x0 ξ m] =ᵐ[P]
      fun ω ↦ ∫ y, g (X ω, y)
        ∂(Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hcond := condExp_comp_prodMk_ae_eq_integral_of_indep (h.pastSigma_le m) hX
    (measurable_pi_iff.mpr (h.measurable_xi m)) (h.indep_noiseVec_pastSigma m) hg hint
  rwa [(h.hasLaw_noiseVec m).map_eq] at hcond

theorem indep_xi_pastPlusSigma (h : IsParticleNoise q0 x0 ξ P)
    {m : ℕ} {i j : Fin N} (hij : j ≠ i) :
    Indep (MeasurableSpace.comap (ξ m j) inferInstance) (pastPlusSigma x0 ξ m i) P := by
  have hdisj : Disjoint {(some m, j)}
      ({p : Option ℕ × Fin N | Option.elim p.1 True (· < m)} ∪ {(some m, i)}) := by
    rw [Set.disjoint_singleton_left]; rintro (h1 | h2)
    · exact Nat.lt_irrefl m h1
    · exact hij (Prod.ext_iff.mp h2).2
  exact indep_of_indep_of_le
    (indep_blockSigma_of_disjoint h.iIndepFun h.measurable_particleNoiseFamily hdisj)
    (comap_le_blockSigma x0 ξ (p := (some m, j)) (Set.mem_singleton _))
    (sup_le (blockSigma_mono Set.subset_union_left)
      (comap_le_blockSigma x0 ξ (p := (some m, i)) (Set.mem_union_right _ rfl)))

theorem condExp_comp_pastPlusSigma (h : IsParticleNoise q0 x0 ξ P)
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : Ω → α} {m : ℕ} {i j : Fin N} (hij : j ≠ i)
    (hX : Measurable[pastPlusSigma x0 ξ m i] X)
    {g : α × EuclideanSpace ℝ (Fin d) → E} (hg : StronglyMeasurable g)
    (hint : Integrable (fun ω ↦ g (X ω, ξ m j ω)) P) :
    P[fun ω ↦ g (X ω, ξ m j ω) | pastPlusSigma x0 ξ m i] =ᵐ[P]
      fun ω ↦ ∫ y, g (X ω, y) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hcond := condExp_comp_prodMk_ae_eq_integral_of_indep
    (h.pastPlusSigma_le m i) hX (h.measurable_xi m j) (h.indep_xi_pastPlusSigma hij) hg hint
  rwa [(h.hasLaw_xi m j).map_eq] at hcond

theorem indep_xi_pastPlusSigma_pair (h : IsParticleNoise q0 x0 ξ P)
    {m : ℕ} {i j₁ j₂ : Fin N} (hi2 : j₂ ≠ i) (h12 : j₁ ≠ j₂) :
    Indep (MeasurableSpace.comap (ξ m j₂) inferInstance)
      (pastPlusSigma x0 ξ m i ⊔ MeasurableSpace.comap (ξ m j₁) inferInstance) P := by
  have hdisj : Disjoint {(some m, j₂)}
      (({p : Option ℕ × Fin N | Option.elim p.1 True (· < m)} ∪ {(some m, i)}) ∪
        {(some m, j₁)}) := by
    rw [Set.disjoint_singleton_left]; rintro ((h1 | h2) | h3)
    · exact Nat.lt_irrefl m h1
    · exact hi2 (Prod.ext_iff.mp h2).2
    · exact h12 (Prod.ext_iff.mp h3).2.symm
  exact indep_of_indep_of_le
    (indep_blockSigma_of_disjoint h.iIndepFun h.measurable_particleNoiseFamily hdisj)
    (comap_le_blockSigma x0 ξ (p := (some m, j₂)) (Set.mem_singleton _))
    (sup_le (sup_le (blockSigma_mono (Set.subset_union_left.trans Set.subset_union_left))
      (comap_le_blockSigma x0 ξ (p := (some m, i))
        (Set.mem_union_left _ (Set.mem_union_right _ rfl))))
      (comap_le_blockSigma x0 ξ (p := (some m, j₁)) (Set.mem_union_right _ rfl)))

theorem iIndepFun_particleStreams (h : IsParticleNoise q0 x0 ξ P) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ (x0 i ω, fun k ↦ ξ k i ω)) P := by
  let S : Fin N → Set (Option ℕ × Fin N) := fun i ↦ {p | p.2 = i}
  have hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := fun i j hij ↦
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ hij (hp1.symm.trans hp2)
  refine iIndep_of_iIndep_of_le (iIndep_blockSigma_of_pairwise_disjoint h.iIndepFun
    h.measurable_particleNoiseFamily hdisj) fun i ↦ ?_
  rw [← measurable_iff_comap_le]
  exact measurable_prodMk_sigma _
    (measurable_blockSigma_of_mem (Z := particleNoiseFamily x0 ξ) (i := (none, i)) rfl)
    (measurable_pi_sigma _ fun k ↦
      measurable_blockSigma_of_mem (Z := particleNoiseFamily x0 ξ) (i := (some k, i)) rfl)

theorem hasLaw_particleStream (h : IsParticleNoise q0 x0 ξ P) (i : Fin N) :
    HasLaw (fun ω ↦ (x0 i ω, fun k ↦ ξ k i ω))
      (q0.prod (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hdisj : Disjoint {(none, i)} {p : Option ℕ × Fin N | ∃ k, p = (some k, i)} := by
    rw [Set.disjoint_singleton_left]; rintro ⟨k, hk⟩; simp at hk
  have hind : IndepFun (x0 i) (fun ω k ↦ ξ k i ω) P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le
      (indep_blockSigma_of_disjoint h.iIndepFun h.measurable_particleNoiseFamily hdisj)
      (comap_le_blockSigma x0 ξ (p := (none, i)) (Set.mem_singleton _)) ?_
    rw [← measurable_iff_comap_le]
    exact measurable_pi_sigma _ fun k ↦
      measurable_blockSigma_of_mem (Z := particleNoiseFamily x0 ξ) (i := (some k, i)) ⟨k, rfl⟩
  have hxi_indep : ProbabilityTheory.iIndepFun (fun k ↦ ξ k i) P :=
    h.iIndepFun.precomp (g := fun k : ℕ ↦ (some k, i)) fun a b hab ↦ by simpa using hab
  have hxi_law : HasLaw (fun ω k ↦ ξ k i ω)
      (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) P :=
    hxi_indep.hasLaw_infinitePi (fun k ↦ h.hasLaw_xi k i)
      (measurable_pi_iff.mpr (fun k ↦ h.measurable_xi k i)).aemeasurable
  exact (indepFun_iff_hasLaw_prodMk_prod (h.hasLaw_x0 i) hxi_law).mp hind

private lemma iIndepFun_particleStream_comp (hNoise : IsParticleNoise q0 x0 ξ P)
    {φ : EuclideanSpace ℝ (Fin d) × (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hφ : Measurable φ) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ φ (x0 i ω, fun k ↦ ξ k i ω)) P :=
  hNoise.iIndepFun_particleStreams.comp (fun _ ↦ φ) (fun _ ↦ hφ)

private lemma identDistrib_particleStream_comp (hNoise : IsParticleNoise q0 x0 ξ P)
    {φ : EuclideanSpace ℝ (Fin d) × (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hφ : Measurable φ) (i j : Fin N) :
    IdentDistrib (fun ω ↦ φ (x0 i ω, fun k ↦ ξ k i ω))
      (fun ω ↦ φ (x0 j ω, fun k ↦ ξ k j ω)) P P := by
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  have hi := (hasLaw_map hφ.aemeasurable).comp (hNoise.hasLaw_particleStream i)
  have hj := (hasLaw_map hφ.aemeasurable).comp (hNoise.hasLaw_particleStream j)
  exact ⟨hi.aemeasurable, hj.aemeasurable,
    by simpa [Function.comp_def] using hi.map_eq.trans hj.map_eq.symm⟩

theorem iIndepFun_lmcPos (hNoise : IsParticleNoise q0 x0 ξ P)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (hgf : Measurable (gradient f)) (m : ℕ) :
    ProbabilityTheory.iIndepFun
      (fun i ω ↦ lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) P := by
  simpa [lmcPos_eq_single] using hNoise.iIndepFun_particleStream_comp
    (measurable_lmcPosSingle hgf h measurable_fst
      (fun k ↦ (measurable_pi_apply k).comp measurable_snd) m)
theorem identDistrib_lmcPos (hNoise : IsParticleNoise q0 x0 ξ P)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (hgf : Measurable (gradient f))
    (m : ℕ) (i j : Fin N) :
    IdentDistrib
      (fun ω ↦ lmcPos f h (fun r ↦ x0 r ω) (fun k r ↦ ξ k r ω) m i)
      (fun ω ↦ lmcPos f h (fun r ↦ x0 r ω) (fun k r ↦ ξ k r ω) m j) P P := by
  simpa [lmcPos_eq_single] using hNoise.identDistrib_particleStream_comp
    (measurable_lmcPosSingle hgf h measurable_fst
      (fun k ↦ (measurable_pi_apply k).comp measurable_snd) m) i j
theorem iIndepFun_lmcDrift (hNoise : IsParticleNoise q0 x0 ξ P)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (hgf : Measurable (gradient f)) (m : ℕ) :
    ProbabilityTheory.iIndepFun
      (fun i ω ↦ lmcDrift f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) P := by
  simpa [lmcDrift_eq_single] using hNoise.iIndepFun_particleStream_comp
    (measurable_lmcDriftSingle hgf h measurable_fst
      (fun k ↦ (measurable_pi_apply k).comp measurable_snd) m)
theorem identDistrib_lmcDrift (hNoise : IsParticleNoise q0 x0 ξ P)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (hgf : Measurable (gradient f))
    (m : ℕ) (i j : Fin N) :
    IdentDistrib
      (fun ω ↦ lmcDrift f h (fun r ↦ x0 r ω) (fun k r ↦ ξ k r ω) m i)
      (fun ω ↦ lmcDrift f h (fun r ↦ x0 r ω) (fun k r ↦ ξ k r ω) m j) P P := by
  simpa [lmcDrift_eq_single] using hNoise.identDistrib_particleStream_comp
    (measurable_lmcDriftSingle hgf h measurable_fst
      (fun k ↦ (measurable_pi_apply k).comp measurable_snd) m) i j

end IsParticleNoise

/-- Joint non-vacuity witness: for any dimension `d`, particle count `N`, and initial probability
measure `q0` on `EuclideanSpace ℝ (Fin d)`, there exists a probability space supporting an i.i.d.
particle noise family `IsParticleNoise q0 x0 ξ P`. -/
theorem exists_isParticleNoise (d N : ℕ) (q0 : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure q0] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
      (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)),
      IsParticleNoise q0 x0 ξ P := by
  let μ : Option ℕ × Fin N → Measure (EuclideanSpace ℝ (Fin d)) := fun p ↦
    match p.1 with | none => q0 | some _ => stdGaussian (EuclideanSpace ℝ (Fin d))
  have hμ : ∀ p, IsProbabilityMeasure (μ p) := fun p ↦ by
    rcases p with ⟨_ | m, i⟩ <;> infer_instance
  refine ⟨(Option ℕ × Fin N) → EuclideanSpace ℝ (Fin d), inferInstance, Measure.infinitePi μ,
    fun i ω ↦ ω (none, i), fun m i ω ↦ ω (some m, i), inferInstance,
    fun i ↦ measurable_pi_apply _, fun m i ↦ measurable_pi_apply _,
    fun i ↦ (measurePreserving_eval_infinitePi μ (none, i)).hasLaw,
    fun m i ↦ (measurePreserving_eval_infinitePi μ (some m, i)).hasLaw, ?_⟩
  have heq : particleNoiseFamily (fun i (ω : (Option ℕ × Fin N) → EuclideanSpace ℝ (Fin d)) ↦
      ω (none, i)) (fun m i ω ↦ ω (some m, i)) = fun p ω ↦ ω p := by
    ext p ω; rcases p with ⟨_ | m, i⟩ <;> rfl
  rw [heq]; exact iIndepFun_eval_infinitePi μ

end

end Papers.arxiv_2102_04279
