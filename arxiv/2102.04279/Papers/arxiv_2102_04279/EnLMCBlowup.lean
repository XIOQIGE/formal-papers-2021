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

public import PaperLib.Probability.Diffusion.LogConcaveGibbs
public import Papers.arxiv_2102_04279.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# EnLMC Variance Blowup and Section 2.2 Gradient Approximation

Formalizes Sections 2.2, 3.1, and 5.1 of `arXiv:2102.04279v4` (`submit_revision.tex`):
unbiasedness of `ensembleGradExact` (`eqn:ensemble_approx`), finite-difference bias bound for
`ensembleGradApprox` (`eqn:fd_error`), 1D conditional pairwise force blowup (`eqn:var_F_comp2`),
Proposition 1 (`prop:blowupvariance`, `enLMC_error_secondMoment_eq_top`, `m ≥ 1`), repaired
Theorem 3.1 (`thm:blowupvariance`, `enLMC_secondMoment_eq_top`, `m ≥ 2`), and the `m = 1`
compact-support counterexample and standard-Gaussian `m = 1` blowup.

## Formalization Notes

Theorem 3.1 (`thm:blowupvariance`, `submit_revision.tex:370-375`, `838-868`) states second-moment
blowup for `m ≥ 1`, applying Proposition 1 (`prop:blowupvariance`, `m ≥ 1`) at step `m - 1 ≥ 0`.
At `m = 1`, `p^0` is user-supplied rather than the Gaussian transition density:
`uniformClosedBall1D` with `p0 = 1 / 2` gives finite `m = 1` second moment, whereas standard
Gaussian initialization with exact density recovers `m = 1` blowup and `m ≥ 2` holds
unconditionally.
-/

public section

namespace Papers.arxiv_2102_04279

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open TauCeti.Probability (measurable_multivariateGaussianPDF multivariateGaussianPDF
  multivariateGaussianPDF_def multivariateGaussianPDFReal multivariateGaussian_eq_withDensity)
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 2.2: Ensemble Mean Gradient Approximation -/

section EnsembleGrad

private lemma integral_withDensity_ballKernel {d : ℕ} (η : ℝ)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq_meas : Measurable q)
    (xStar : EuclideanSpace ℝ (Fin d)) (hq_pos : ∀ x ∈ closedBall xStar η, 0 < q x)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, (if ‖x - xStar‖ ≤ η then
        (alphaConst d η * (g x / ‖x - xStar‖ ^ 2) / q x) • (x - xStar) else 0)
      ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) =
      ((d : ℝ) / (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal) •
        ∫ z in closedBall (0 : EuclideanSpace ℝ (Fin d)) η, (g (xStar + z) / ‖z‖ ^ 2) • z := by
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (q x))
    (ENNReal.measurable_ofReal.comp hq_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcancel (x : EuclideanSpace ℝ (Fin d)) : (ENNReal.ofReal (q x)).toReal • (if ‖x - xStar‖ ≤ η
      then (alphaConst d η * (g x / ‖x - xStar‖ ^ 2) / q x) • (x - xStar) else 0) =
      if ‖x - xStar‖ ≤ η then (alphaConst d η * (g x / ‖x - xStar‖ ^ 2)) • (x - xStar)
      else 0 := by
    by_cases hx : ‖x - xStar‖ ≤ η
    · have hq := hq_pos x (by simpa [mem_closedBall, dist_eq_norm] using hx)
      rw [ite_eq_left hx, ite_eq_left hx, ENNReal.toReal_ofReal hq.le, smul_smul]
      congr 1; field_simp [hq.ne']
    · simp [hx]
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
    if ‖z‖ ≤ η then (alphaConst d η * (g (xStar + z) / ‖z‖ ^ 2)) • z else 0
  simp_rw [hcancel]
  rw [show (fun x ↦ if ‖x - xStar‖ ≤ η then (alphaConst d η * (g x / ‖x - xStar‖ ^ 2)) •
        (x - xStar) else 0) = fun x ↦ H (x - xStar) from
      funext fun x ↦ (by dsimp [H]; rw [add_sub_cancel]), integral_sub_right_eq_self H xStar,
    show H = (closedBall (0 : EuclideanSpace ℝ (Fin d)) η).indicator
        (fun z ↦ alphaConst d η • ((g (xStar + z) / ‖z‖ ^ 2) • z)) from
      funext fun z ↦ (by by_cases hz : ‖z‖ ≤ η <;> simp [H, hz, smul_smul]),
    integral_indicator measurableSet_closedBall, integral_smul, alphaConst_def]

/-- **Section 2.2 (`eqn:ensemble_approx`)**: Exact-directional ensemble gradient estimator
`ensembleGradExact` is unbiased under `μ = volume.withDensity (fun x ↦ ENNReal.ofReal (q x))`
whenever `q` is measurable and strictly positive on `closedBall xStar η`. -/
theorem integral_ensembleGradExact {d : ℕ} (hd : 0 < d) {η : ℝ} (hη : 0 < η)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq_meas : Measurable q)
    (xStar : EuclideanSpace ℝ (Fin d)) (hq_pos : ∀ x ∈ closedBall xStar η, 0 < q x) :
    ∫ x, ensembleGradExact f η q xStar x
        ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) = gradient f xStar := by
  simp_rw [ensembleGradExact_def]
  rw [integral_withDensity_ballKernel η hq_meas xStar hq_pos
    (fun x ↦ ⟪gradient f xStar, x - xStar⟫)]
  simpa [add_sub_cancel_left] using integral_closedBall_inner_smul_div_sq hd hη (gradient f xStar)

/-- **Section 2.2 (`eqn:fd_error`)**: Bias bound for the finite-difference ensemble gradient
estimator `ensembleGradApprox` when `f` is differentiable with `L`-Lipschitz gradient. -/
theorem norm_sub_integral_ensembleGradApprox_le {d : ℕ} (hd : 0 < d) {η L : ℝ} (hη : 0 < η)
    (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f)
    (hlip : LipschitzWith ⟨L, hL⟩ (gradient f)) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_meas : Measurable q) (xStar : EuclideanSpace ℝ (Fin d))
    (hq_pos : ∀ x ∈ closedBall xStar η, 0 < q x) :
    ‖gradient f xStar - ∫ x, ensembleGradApprox f η q xStar x
        ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (q x)))‖ ≤ (L * η * (d : ℝ)) / 2 := by
  simp_rw [ensembleGradApprox_def]
  rw [integral_withDensity_ballKernel η hq_meas xStar hq_pos (fun x ↦ f x - f xStar)]
  exact norm_sub_integral_closedBall_finiteDiff_le hd hη hL hf_diff hlip xStar

/-- Coarser `L * η * d` bias bound for `ensembleGradApprox`, matching the unhalved display
bound. -/
theorem norm_sub_integral_ensembleGradApprox_le_mul {d : ℕ} (hd : 0 < d) {η L : ℝ} (hη : 0 < η)
    (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f)
    (hlip : LipschitzWith ⟨L, hL⟩ (gradient f)) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_meas : Measurable q) (xStar : EuclideanSpace ℝ (Fin d))
    (hq_pos : ∀ x ∈ closedBall xStar η, 0 < q x) :
    ‖gradient f xStar - ∫ x, ensembleGradApprox f η q xStar x
        ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (q x)))‖ ≤ L * η * (d : ℝ) :=
  (norm_sub_integral_ensembleGradApprox_le hd hη hL hf_diff hlip hq_meas xStar hq_pos).trans
    (half_le_self (by positivity))

end EnsembleGrad

/-! ### 1D Harmonic Potential and Conditional Pairwise Blowup (`eqn:var_F_comp2`) -/

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev covMat (h : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := (2 * h) • 1
private abbrev fHarm : E1 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
private noncomputable abbrev γ1 : Measure E1 := stdGaussian E1
private noncomputable abbrev γN (N : ℕ) : Measure (Fin N → E1) := Measure.pi fun _ ↦ γ1
private lemma measurable_fHarm : Measurable fHarm :=
  (continuous_const.mul (continuous_norm.pow 2)).measurable

section BlowupPair

private lemma gradient_half_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x :=
  (hasGradientAt_iff_hasFDerivAt.mpr ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul
    (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [smul_eq_mul, nsmul_eq_mul]))).gradient

private lemma lintegral_enorm_sq_stdGaussian_lt_top {d : ℕ} :
    ∫⁻ z : EuclideanSpace ℝ (Fin d), ‖z‖ₑ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) < ⊤ := by
  have hmem := IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) 2 (by simp)
  simpa [ENNReal.rpow_two] using
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hmem.eLpNorm_lt_top

private lemma enorm_sq_add_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  induction a using ENNReal.recTopCoe with
  | top => simp
  | coe a => induction b using ENNReal.recTopCoe with
    | top => simp
    | coe b => norm_cast; rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]

private def equiv1D : ℝ ≃ₗᵢ[ℝ] E1 where
  toFun a := WithLp.toLp 2 (fun _ : Fin 1 ↦ a); invFun x := x 0
  map_add' _ _ := (by ext _; rfl); map_smul' _ _ := (by ext _; rfl); left_inv _ := rfl
  right_inv x := (by ext i; fin_cases i; rfl)
  norm_map' a := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma measurePreserving_equiv1D :
    MeasurePreserving equiv1D (volume : Measure ℝ) (volume : Measure E1) :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma multivariateGaussianPDFReal_one_smul_one {h : ℝ} (hh : 0 < h) (w : E1) (a : ℝ) :
    multivariateGaussianPDFReal w (covMat h) (equiv1D a) =
      (4 * Real.pi * h) ^ (-(1 : ℝ) / 2) * Real.exp (-(a - w 0) ^ 2 / (4 * h)) := by
  have hsq : 0 < √(2 * h) := Real.sqrt_pos.mpr (by positivity)
  let ξ : E1 := (√(2 * h))⁻¹ • (equiv1D a - w)
  have hnorm : ‖ξ‖ ^ 2 = (a - w 0) ^ 2 / (2 * h) := by
    rw [show ξ = (√(2 * h))⁻¹ • equiv1D (a - w 0) from (by ext i; fin_cases i; simp [ξ, equiv1D]),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsq.le), mul_pow, inv_pow,
      Real.sq_sqrt (by positivity), equiv1D.norm_map, Real.norm_eq_abs, sq_abs, inv_mul_eq_div]
  have hdens := gaussianStepDensity_eq_multivariateGaussianPDFReal 1 hh w ξ
  rw [show w + √(2 * h) • ξ = equiv1D a from
    (by dsimp [ξ]; rw [smul_smul, mul_inv_cancel₀ hsq.ne', one_smul, add_sub_cancel])] at hdens
  rw [← hdens, gaussianStepDensity_def, Nat.cast_one, hnorm]; congr 2; ring

private lemma lintegral_quad_mul_exp_eq_top (α z : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal ((2 * y + z) ^ 2 * Real.exp (α * y)) ∂volume = ⊤ := by
  let s : Set ℝ := if 0 ≤ α then Ici (|z| + 1) else Iic (-(|z| + 1))
  have hs_m : MeasurableSet s := (by dsimp [s]; split_ifs <;> simp [measurableSet_Ici])
  have hs_v : volume s = ⊤ := (by dsimp [s]; split_ifs <;> simp [Real.volume_Ici, Real.volume_Iic])
  rw [← top_le_iff, ← hs_v, ← setLIntegral_one (μ := volume) s]
  refine (setLIntegral_mono' hs_m fun y hy ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  have hbd : 1 ≤ (2 * y + z) ^ 2 ∧ 0 ≤ α * y := by
    dsimp only [s] at hy; split_ifs at hy with hα
    · have := mem_Ici.mp hy; have : 2 ≤ 2 * y + z := by linarith [abs_nonneg z, neg_abs_le z]
      exact ⟨by nlinarith, mul_nonneg hα (by linarith [abs_nonneg z])⟩
    · have := mem_Iic.mp hy; have : 2 * y + z ≤ -2 := by linarith [abs_nonneg z, le_abs_self z]
      exact ⟨by nlinarith,
        mul_nonneg_of_nonpos_of_nonpos (not_le.mp hα).le (by linarith [abs_nonneg z])⟩
  simpa using ENNReal.ofReal_le_ofReal
    (one_le_mul_of_one_le_of_one_le hbd.1 (Real.one_le_exp hbd.2))

private def harmonicPairForce (η : ℝ) (y_i y_j : E1) (p_j : ℝ) : E1 :=
  if ‖y_j - y_i‖ < η then (alphaConst 1 η * (((1 / 2 : ℝ) * ‖y_j‖ ^ 2 -
    (1 / 2 : ℝ) * ‖y_i‖ ^ 2) / ‖y_j - y_i‖ ^ 2) / p_j) • (y_j - y_i) else 0

private lemma measurable_harmonicPairForce_on {α : Type*} [MeasurableSpace α] (η : ℝ)
    {yi yj : α → E1} {pj : α → ℝ} (hyi : Measurable yi) (hyj : Measurable yj)
    (hpj : Measurable pj) : Measurable (fun a ↦ harmonicPairForce η (yi a) (yj a) (pj a)) :=
  Measurable.ite (measurableSet_lt (hyj.sub hyi).norm measurable_const) (((measurable_const.mul
    ((((hyj.norm.pow_const 2).const_mul _).sub ((hyi.norm.pow_const 2).const_mul _)).div
      ((hyj.sub hyi).norm.pow_const 2))).div hpj).smul (hyj.sub hyi)) measurable_const

private lemma measurable_harmonicPairForce_sq (h η : ℝ) (w_i w_j : E1) :
    Measurable (fun z : E1 × E1 ↦ ‖harmonicPairForce η (w_i + √(2 * h) • z.1)
      (w_j + √(2 * h) • z.2) (gaussianStepDensity 1 h z.2)‖ₑ ^ 2) :=
  (measurable_harmonicPairForce_on η (measurable_const.add (measurable_fst.const_smul √(2 * h)))
    (measurable_const.add (measurable_snd.const_smul √(2 * h)))
    ((measurable_gaussianStepDensity 1 h).comp measurable_snd)).eNorm.pow_const 2

private lemma harmonicPairForce_enorm_sq_eq {h η : ℝ} (hh : 0 < h) (w_j ξ_j y_i : E1) :
    ‖harmonicPairForce η y_i (w_j + √(2 * h) • ξ_j) (gaussianStepDensity 1 h ξ_j)‖ₑ ^ 2 =
      (‖harmonicPairForce η y_i (w_j + √(2 * h) • ξ_j) 1‖ₑ ^ 2 / multivariateGaussianPDF w_j
        (covMat h) (w_j + √(2 * h) • ξ_j)) / ENNReal.ofReal (gaussianStepDensity 1 h ξ_j) := by
  have hdens : ENNReal.ofReal (gaussianStepDensity 1 h ξ_j) =
      multivariateGaussianPDF w_j (covMat h) (w_j + √(2 * h) • ξ_j) := by
    rw [gaussianStepDensity_eq_multivariateGaussianPDFReal 1 hh w_j ξ_j,
      multivariateGaussianPDF_def]
  have hp_pos := gaussianStepDensity_pos hh ξ_j; dsimp only [harmonicPairForce]; split_ifs
  · set c := alphaConst 1 η * (((1 / 2 : ℝ) * ‖w_j + √(2 * h) • ξ_j‖ ^ 2 -
      (1 / 2 : ℝ) * ‖y_i‖ ^ 2) / ‖(w_j + √(2 * h) • ξ_j) - y_i‖ ^ 2)
    rw [show (c / gaussianStepDensity 1 h ξ_j) • ((w_j + √(2 * h) • ξ_j) - y_i) =
        (gaussianStepDensity 1 h ξ_j)⁻¹ • (c • ((w_j + √(2 * h) • ξ_j) - y_i)) from
        (by rw [smul_smul, div_eq_inv_mul]), eNorm_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_pos (inv_pos.2 hp_pos), ENNReal.ofReal_inv_of_pos hp_pos, mul_pow, ← hdens,
      div_one, div_eq_mul_inv, div_eq_mul_inv]; ring
  · simp

private lemma lintegral_harmonicPairForce_one_inner_top {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (w_i w_j : E1) {z : ℝ} (hz : z ∈ Ioo 0 η) :
    (∫⁻ a : ℝ, ‖harmonicPairForce η (equiv1D a) (equiv1D (a + z)) 1‖ₑ ^ 2 *
      (multivariateGaussianPDF w_i (covMat h) (equiv1D a) /
        multivariateGaussianPDF w_j (covMat h) (equiv1D (a + z))) ∂volume) = ⊤ := by
  let C_z := (16 * η ^ 2)⁻¹ * Real.exp (((z - w_j 0) ^ 2 - (w_i 0) ^ 2) / (4 * h))
  let α_z := (z + w_i 0 - w_j 0) / (2 * h); have hC_pos : 0 < C_z := by positivity
  have heq_a (a : ℝ) : ‖harmonicPairForce η (equiv1D a) (equiv1D (a + z)) 1‖ₑ ^ 2 *
      (multivariateGaussianPDF w_i (covMat h) (equiv1D a) /
        multivariateGaussianPDF w_j (covMat h) (equiv1D (a + z))) =
      ENNReal.ofReal C_z * ENNReal.ofReal ((2 * a + z) ^ 2 * Real.exp (α_z * a)) := by
    have hdiff : equiv1D (a + z) - equiv1D a = equiv1D z :=
      (by rw [← equiv1D.map_sub, add_sub_cancel_left])
    have hG : ‖harmonicPairForce η (equiv1D a) (equiv1D (a + z)) 1‖ₑ ^ 2 =
        ENNReal.ofReal ((2 * a + z) ^ 2 * (16 * η ^ 2)⁻¹) := by
      dsimp only [harmonicPairForce]
      rw [ite_eq_left (by simpa [hdiff, equiv1D.norm_map, abs_of_pos hz.1] using hz.2), hdiff,
        ← ofReal_norm, norm_smul, Real.norm_eq_abs]
      simp only [equiv1D.norm_map, Real.norm_eq_abs, abs_of_pos hz.1, sq_abs, alphaConst_one hη.le,
        div_one]
      rw [← ENNReal.ofReal_pow (mul_nonneg (abs_nonneg _) hz.1.le), mul_pow, sq_abs]
      congr 1; field_simp [hη.ne', hz.1.ne']; ring
    have hratio : multivariateGaussianPDF w_i (covMat h) (equiv1D a) /
        multivariateGaussianPDF w_j (covMat h) (equiv1D (a + z)) = ENNReal.ofReal
          (Real.exp (((z - w_j 0) ^ 2 - (w_i 0) ^ 2) / (4 * h)) * Real.exp (α_z * a)) := by
      rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def]; dsimp only
      rw [multivariateGaussianPDFReal_one_smul_one hh w_i a,
        multivariateGaussianPDFReal_one_smul_one hh w_j (a + z),
        ← ENNReal.ofReal_div_of_pos (by positivity), ← Real.exp_add,
        mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]
      congr 2; dsimp [α_z]; field_simp [hh.ne']; ring
    rw [hG, hratio, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_pos.le]
    congr 1; dsimp [C_z]; ring
  simp_rw [heq_a]
  rw [lintegral_const_mul (ENNReal.ofReal C_z) (f := fun a : ℝ ↦ ENNReal.ofReal
      ((2 * a + z) ^ 2 * Real.exp (α_z * a))) (ENNReal.measurable_ofReal.comp (by fun_prop)),
    lintegral_quad_mul_exp_eq_top α_z z, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']

private def pairForceK (h η : ℝ) (w_j y_i y_j : E1) : ℝ≥0∞ :=
  ‖harmonicPairForce η y_i y_j 1‖ₑ ^ 2 / multivariateGaussianPDF w_j (covMat h) y_j
private def pairForceR (h η : ℝ) (w_i w_j y_i y_j : E1) : ℝ≥0∞ :=
  ‖harmonicPairForce η y_i y_j 1‖ₑ ^ 2 *
    (multivariateGaussianPDF w_i (covMat h) y_i / multivariateGaussianPDF w_j (covMat h) y_j)

private lemma lintegral_pairForceR_eq_swap {h η : ℝ} (w_i w_j : E1) :
    (∫⁻ y_i : E1, ∫⁻ y_j : E1, pairForceR h η w_i w_j y_i y_j ∂volume ∂volume) =
      ∫⁻ z : ℝ, ∫⁻ a : ℝ, pairForceR h η w_i w_j (equiv1D a) (equiv1D (a + z)) ∂volume ∂volume := by
  have hm1 : Measurable equiv1D := equiv1D.continuous.measurable
  have hmeas_ratio : Measurable
      (fun p : ℝ × ℝ ↦ pairForceR h η w_i w_j (equiv1D p.1) (equiv1D (p.1 + p.2))) :=
    ((measurable_harmonicPairForce_on η (hm1.comp measurable_fst) (hm1.comp
      (measurable_fst.add measurable_snd)) measurable_const).eNorm.pow_const 2).mul
      (((measurable_multivariateGaussianPDF w_i (covMat h)).comp (hm1.comp measurable_fst)).div
        ((measurable_multivariateGaussianPDF w_j (covMat h)).comp (hm1.comp
          (measurable_fst.add measurable_snd))))
  have hemb := equiv1D.toMeasurableEquiv.measurableEmbedding
  rw [← measurePreserving_equiv1D.lintegral_comp_emb hemb
    (fun y_i ↦ ∫⁻ y_j, pairForceR h η w_i w_j y_i y_j ∂volume)]
  have hinner (a : ℝ) : (∫⁻ y_j : E1, pairForceR h η w_i w_j (equiv1D a) y_j ∂volume) =
      ∫⁻ z : ℝ, pairForceR h η w_i w_j (equiv1D a) (equiv1D (a + z)) ∂volume :=
    (measurePreserving_equiv1D.lintegral_comp_emb hemb
      (pairForceR h η w_i w_j (equiv1D a))).symm.trans
      (lintegral_add_left_eq_self
        (fun b : ℝ ↦ pairForceR h η w_i w_j (equiv1D a) (equiv1D b)) a).symm
  rw [lintegral_congr hinner, lintegral_lintegral_swap hmeas_ratio.aemeasurable]

private lemma lintegral_stdGaussian_add_sqrt_eq {h : ℝ} (hh : 0 < h) (w_i : E1)
    {g : E1 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ξ_i : E1, g (w_i + √(2 * h) • ξ_i) ∂γ1 =
      ∫⁻ y_i : E1, multivariateGaussianPDF w_i (covMat h) y_i * g y_i ∂volume := by
  have hS : (covMat h).PosDef := Matrix.PosDef.one.smul (by positivity)
  have hm : Measurable (fun ξ_i : E1 ↦ w_i + √(2 * h) • ξ_i) := by fun_prop
  have hmap : γ1.map (fun ξ_i : E1 ↦ w_i + √(2 * h) • ξ_i) =
      volume.withDensity (multivariateGaussianPDF w_i (covMat h)) := by
    change (stdGaussian E1).map (fun ξ_i : E1 ↦ w_i + √(2 * h) • ξ_i) = _
    rw [map_add_sqrt_smul_stdGaussian 1 hh.le w_i]
    exact multivariateGaussian_eq_withDensity hS w_i
  calc ∫⁻ ξ_i : E1, g (w_i + √(2 * h) • ξ_i) ∂γ1
      = ∫⁻ y_i : E1, g y_i ∂(γ1.map (fun ξ_i : E1 ↦ w_i + √(2 * h) • ξ_i)) :=
        (lintegral_map hg hm).symm
    _ = ∫⁻ y_i : E1, g y_i ∂(volume.withDensity (multivariateGaussianPDF w_i (covMat h))) := by
        rw [hmap]
    _ = ∫⁻ y_i : E1, multivariateGaussianPDF w_i (covMat h) y_i * g y_i ∂volume :=
        lintegral_withDensity_eq_lintegral_mul volume
          (measurable_multivariateGaussianPDF w_i (covMat h)) hg

private lemma measurable_pairForceK (h η : ℝ) (w_j : E1) :
    Measurable (fun p : E1 × E1 ↦ pairForceK h η w_j p.1 p.2) :=
  ((measurable_harmonicPairForce_on η measurable_fst measurable_snd measurable_const
    ).eNorm.pow_const 2).div
    ((measurable_multivariateGaussianPDF w_j (covMat h)).comp measurable_snd)

private lemma measurable_pairForceK_right (h η : ℝ) (w_j y_i : E1) :
    Measurable (fun y_j : E1 ↦ pairForceK h η w_j y_i y_j) :=
  ((measurable_harmonicPairForce_on η measurable_const measurable_id measurable_const
    ).eNorm.pow_const 2).div (measurable_multivariateGaussianPDF w_j (covMat h))

private lemma lintegral_pairForce_eq_pairForceK {h η : ℝ} (hh : 0 < h) (w_i w_j : E1) :
    (∫⁻ z : E1 × E1, ‖harmonicPairForce η (w_i + √(2 * h) • z.1) (w_j + √(2 * h) • z.2)
      (gaussianStepDensity 1 h z.2)‖ₑ ^ 2 ∂(γ1.prod γ1)) =
      ∫⁻ ξ_i : E1, ∫⁻ y_j : E1, pairForceK h η w_j (w_i + √(2 * h) • ξ_i) y_j ∂volume ∂γ1 := by
  rw [lintegral_prod _ (measurable_harmonicPairForce_sq h η w_i w_j).aemeasurable]
  refine lintegral_congr fun ξ_i ↦ ?_
  rw [lintegral_congr fun ξ_j ↦ harmonicPairForce_enorm_sq_eq hh w_j ξ_j (w_i + √(2 * h) • ξ_i)]
  exact lintegral_div_gaussianStepDensity hh w_j (measurable_pairForceK_right h η w_j _)

private lemma lintegral_harmonicPairForce_sq_eq_top {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (w_i w_j : E1) :
    ∫⁻ z : E1 × E1, ‖harmonicPairForce η (w_i + √(2 * h) • z.1) (w_j + √(2 * h) • z.2)
        (gaussianStepDensity 1 h z.2)‖ₑ ^ 2 ∂(γ1.prod γ1) = ⊤ := by
  have houter : Measurable (fun y_i : E1 ↦ ∫⁻ y_j : E1, pairForceK h η w_j y_i y_j ∂volume) :=
    (measurable_pairForceK h η w_j).lintegral_prod_right'
  have h2 := lintegral_stdGaussian_add_sqrt_eq hh w_i houter
  have h3 : (∫⁻ y_i : E1, multivariateGaussianPDF w_i (covMat h) y_i *
        ∫⁻ y_j : E1, pairForceK h η w_j y_i y_j ∂volume) =
      ∫⁻ y_i : E1, ∫⁻ y_j : E1, pairForceR h η w_i w_j y_i y_j ∂volume ∂volume :=
    lintegral_congr fun y_i ↦ by
      rw [← lintegral_const_mul (multivariateGaussianPDF w_i (covMat h) y_i)
        (measurable_pairForceK_right h η w_j y_i)]
      exact lintegral_congr fun y_j ↦ by
        dsimp only [pairForceK, pairForceR]
        rw [mul_comm (multivariateGaussianPDF w_i (covMat h) y_i), div_eq_mul_inv, div_eq_mul_inv,
          mul_right_comm, mul_assoc]
  have hvol : volume (Ioo 0 η) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_pos.mpr hη).ne'
  rw [lintegral_pairForce_eq_pairForceK hh w_i w_j, h2, h3,
    lintegral_pairForceR_eq_swap w_i w_j, ← top_le_iff]
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioo 0 η) _)
  rw [← ENNReal.top_mul hvol, ← setLIntegral_const (Ioo 0 η) ⊤]
  exact setLIntegral_mono' measurableSet_Ioo fun z hz ↦
    le_of_eq (lintegral_harmonicPairForce_one_inner_top hh hη w_i w_j hz).symm

/-- **Equation (`eqn:var_F_comp2`)**: 1D conditional pairwise variance blowup for EnLMC on
`f(x) = ‖x‖² / 2` under independent standard Gaussian innovations. -/
theorem lintegral_norm_sq_enLMCForcePair_stdGaussian_eq_top {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (w_i w_j : EuclideanSpace ℝ (Fin 1)) :
    ∫⁻ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      ‖enLMCForcePair (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) η
        (fun k : Fin 2 ↦ if k = 0 then w_i + √(2 * h) • z.1 else w_j + √(2 * h) • z.2)
        (fun k : Fin 2 ↦ if k = 0 then 1 else gaussianStepDensity 1 h z.2) 0 1‖ₑ ^ 2
      ∂((stdGaussian (EuclideanSpace ℝ (Fin 1))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin 1)))) = ⊤ := by
  simpa [enLMCForcePair_def, harmonicPairForce] using
    lintegral_harmonicPairForce_sq_eq_top hh hη w_i w_j

end BlowupPair

/-! ### Proposition 1: One-Step Conditional Error Blowup and `enLMC_error_secondMoment_eq_top` -/

section PropOne

private def stepX {N : ℕ} (w : Fin N → E1) (h : ℝ) (ξ : Fin N → E1) (j : Fin N) : E1 :=
  w j + √(2 * h) • ξ j
private def stepP {N : ℕ} (h : ℝ) (ξ : Fin N → E1) (j : Fin N) : ℝ :=
  gaussianStepDensity 1 h (ξ j)
private def stepY {N : ℕ} (w : Fin N → E1) (h η : ℝ) (i j : Fin N) (ξ : Fin N → E1) : E1 :=
  stepX w h ξ i - harmonicPairForce η (stepX w h ξ i) (stepX w h ξ j) (stepP h ξ j)
private def stepErr {N : ℕ} (w : Fin N → E1) (h η : ℝ) (i : Fin N) (ξ : Fin N → E1) : E1 :=
  stepX w h ξ i - enLMCForce fHarm η (stepX w h ξ) (stepP h ξ) i
private def nextPosApprox {N : ℕ} (h₀ h η : ℝ) (i : Fin N) (w z v : Fin N → E1) : E1 :=
  ((1 - h) • stepX w h₀ z i + √(2 * h) • v i) + h • stepErr w h₀ η i z
private def pairForceBound (h η R : ℝ) (w_j : E1) : ℝ :=
  (2 * η)⁻¹ * ((η + 2 * R) / 2) /
    ((4 * Real.pi * h) ^ (-(1 : ℝ) / 2) * Real.exp (-((η + R + ‖w_j‖) / √(2 * h)) ^ 2 / 2))

private lemma measurable_stepX {N : ℕ} (w : Fin N → E1) (h : ℝ) (j : Fin N) :
    Measurable (fun ξ : Fin N → E1 ↦ stepX w h ξ j) :=
  measurable_const.add ((measurable_pi_apply j).const_smul √(2 * h))
private lemma measurable_stepY {N : ℕ} (w : Fin N → E1) (h η : ℝ) (i j : Fin N) :
    Measurable (stepY w h η i j) :=
  (measurable_stepX w h i).sub (measurable_harmonicPairForce_on η (measurable_stepX w h i)
    (measurable_stepX w h j) ((measurable_gaussianStepDensity 1 h).comp (measurable_pi_apply j)))
private lemma measurable_stepErr {N : ℕ} (h η : ℝ) (i : Fin N) :
    Measurable (fun q : (Fin N → E1) × (Fin N → E1) ↦ stepErr q.1 h η i q.2) :=
  let hx : Measurable fun q : (Fin N → E1) × (Fin N → E1) ↦ stepX q.1 h q.2 :=
    measurable_pi_iff.mpr fun j ↦ ((measurable_pi_apply j).comp measurable_fst).add
      (((measurable_pi_apply j).comp measurable_snd).const_smul √(2 * h))
  ((measurable_pi_apply i).comp hx).sub ((measurable_enLMCForce measurable_fHarm η i).comp
    (hx.prodMk (measurable_pi_iff.mpr fun j ↦
      (measurable_gaussianStepDensity 1 h).comp ((measurable_pi_apply j).comp measurable_snd))))
private lemma measurable_nextPosApprox {N : ℕ} (h₀ h η : ℝ) (i : Fin N) :
    Measurable (fun q : ((Fin N → E1) × (Fin N → E1)) × (Fin N → E1) ↦
      nextPosApprox h₀ h η i q.1.1 q.1.2 q.2) :=
  ((((((measurable_pi_apply i).comp measurable_fst.fst).add
    (((measurable_pi_apply i).comp measurable_fst.snd).const_smul √(2 * h₀))).const_smul
      (1 - h)).add (((measurable_pi_apply i).comp measurable_snd).const_smul √(2 * h))).add
    (((measurable_stepErr h₀ η i).comp measurable_fst).const_smul h))
private lemma measurable_nextPosApprox_at {N : ℕ} (h₀ h η : ℝ) (i : Fin N) (w : Fin N → E1) :
    Measurable (fun p : (Fin N → E1) × (Fin N → E1) ↦ nextPosApprox h₀ h η i w p.1 p.2) := by
  unfold nextPosApprox stepX
  exact ((((measurable_const (a := w i)).add (((measurable_pi_apply i).comp
    measurable_fst).const_smul √(2 * h₀))).const_smul (1 - h)).add (((measurable_pi_apply i).comp
    measurable_snd).const_smul √(2 * h))).add (((measurable_stepErr h₀ η i).comp
    ((measurable_const (a := w)).prodMk measurable_fst)).const_smul h)

private lemma stepErr_eq_smul_sum {N : ℕ} (hN : 2 ≤ N) (w : Fin N → E1) (h η : ℝ) (i : Fin N)
    (ξ : Fin N → E1) :
    stepErr w h η i ξ = ((N : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase i, stepY w h η i j ξ := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
  have hnsm (n : ℕ) (v : E1) : n • v = (n : ℝ) • v := by ext k; exact nsmul_eq_mul _ _
  have hsum_x : ((N : ℝ) - 1)⁻¹ • ∑ _j ∈ Finset.univ.erase i, stepX w h ξ i = stepX w h ξ i := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, hnsm, Nat.cast_sub (by omega), Nat.cast_one, smul_smul,
      inv_mul_cancel₀ hN1, one_smul]
  dsimp only [stepErr, stepY]; conv_lhs => rw [← hsum_x, enLMCForce_def]
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  exact congrArg (((N : ℝ) - 1)⁻¹ • ·) (Finset.sum_congr rfl fun _ _ ↦ by
    rw [enLMCForcePair_def]; rfl)

private lemma norm_diff_half_sq_div_smul_le {x y : E1} {M : ℝ} (hM : 0 ≤ M)
    (hxy : ‖x‖ + ‖y‖ ≤ M) :
    ‖(((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2) / ‖x - y‖ ^ 2) • (x - y)‖ ≤ M / 2 := by
  by_cases h0 : x - y = 0; · simp only [h0, smul_zero, norm_zero]; positivity
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr h0
  have hnum : |(1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2| ≤ (M / 2) * ‖x - y‖ := by
    rw [show (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2 = (1 / 2 : ℝ) * ((‖x‖ - ‖y‖) *
      (‖x‖ + ‖y‖)) from by ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (abs_norm_sub_norm_le x y) hxy (add_nonneg
      (norm_nonneg x) (norm_nonneg y)) (norm_nonneg _)) (by positivity)).trans_eq (by ring)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖x - y‖), show (|(1 / 2 : ℝ)
    * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2| / ‖x - y‖ ^ 2) * ‖x - y‖ = |(1 / 2 : ℝ) * ‖x‖ ^ 2 -
    (1 / 2 : ℝ) * ‖y‖ ^ 2| / ‖x - y‖ by field_simp [hpos.ne']]
  exact (div_le_iff₀ hpos).mpr hnum

private lemma harmonicPairForce_norm_le_of_bound {h η R : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hR : 0 ≤ R) (w_j : E1) {y_i ξ_j : E1} (hyi : ‖y_i‖ ≤ R) :
    ‖harmonicPairForce η y_i (w_j + √(2 * h) • ξ_j) (gaussianStepDensity 1 h ξ_j)‖ ≤
      pairForceBound h η R w_j := by
  let y_j := w_j + √(2 * h) • ξ_j
  let c := (4 * Real.pi * h) ^ (-(1 : ℝ) / 2) * Real.exp (-((η + R + ‖w_j‖) / √(2 * h)) ^ 2 / 2)
  have hc_pos : 0 < c := by positivity
  dsimp only [harmonicPairForce, pairForceBound]; split_ifs with hlt
  · have hyj : ‖y_j‖ ≤ η + R :=
      (by have := norm_add_le (y_j - y_i) y_i; rw [sub_add_cancel] at this; linarith)
    have hsq : 0 < √(2 * h) := Real.sqrt_pos.mpr (by positivity)
    have hξj : ‖ξ_j‖ ≤ (η + R + ‖w_j‖) / √(2 * h) := by
      rw [le_div_iff₀ hsq, mul_comm, ← Real.norm_of_nonneg hsq.le, ← norm_smul,
        show √(2 * h) • ξ_j = y_j - w_j from by dsimp [y_j]; abel]
      exact (norm_sub_le y_j w_j).trans (by linarith)
    have hp_ge : c ≤ gaussianStepDensity 1 h ξ_j := by
      rw [gaussianStepDensity_def, Nat.cast_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have := pow_le_pow_left₀ (norm_nonneg _) hξj 2; linarith
    have hquot := norm_diff_half_sq_div_smul_le (x := y_j) (y := y_i) (M := η + 2 * R)
      (by positivity) (by linarith)
    set q := ((1 / 2 : ℝ) * ‖y_j‖ ^ 2 - (1 / 2 : ℝ) * ‖y_i‖ ^ 2) / ‖y_j - y_i‖ ^ 2
    rw [alphaConst_one hη.le, show ((2 * η)⁻¹ * q / gaussianStepDensity 1 h ξ_j) • (y_j - y_i) =
        ((2 * η)⁻¹ / gaussianStepDensity 1 h ξ_j) • (q • (y_j - y_i)) from
        (by rw [smul_smul]; ring_nf), norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity)
        (gaussianStepDensity_nonneg hh.le _))]
    exact (mul_le_mul (div_le_div_of_nonneg_left (by positivity) hc_pos hp_ge) hquot
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · simp only [norm_zero]; positivity

private lemma norm_inner_sub_harmonicPairForce_le {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {R : ℕ}
    {x_i ξ₁ ξ₂ w₁ w₂ : E1} (hx : ‖x_i‖ ≤ (R : ℝ)) :
    ‖⟪x_i - harmonicPairForce η x_i (w₁ + √(2 * h) • ξ₁) (gaussianStepDensity 1 h ξ₁),
       x_i - harmonicPairForce η x_i (w₂ + √(2 * h) • ξ₂) (gaussianStepDensity 1 h ξ₂)⟫‖ ≤
      ((R : ℝ) + pairForceBound h η R w₁) * ((R : ℝ) + pairForceBound h η R w₂) :=
  (Real.norm_eq_abs _).trans_le ((abs_real_inner_le_norm _ _).trans (mul_le_mul
    ((norm_sub_le _ _).trans (add_le_add hx (harmonicPairForce_norm_le_of_bound hh hη
      (Nat.cast_nonneg R) w₁ hx))) ((norm_sub_le _ _).trans (add_le_add hx
      (harmonicPairForce_norm_le_of_bound hh hη (Nat.cast_nonneg R) w₂ hx)))
    (norm_nonneg _) (add_nonneg (Nat.cast_nonneg R) (by unfold pairForceBound; positivity))))

private lemma integrable_harmonicPairForce_stdGaussian {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (y_i w_j : E1) : Integrable (fun z : E1 ↦
      harmonicPairForce η y_i (w_j + √(2 * h) • z) (gaussianStepDensity 1 h z)) γ1 :=
  Integrable.of_bound (measurable_harmonicPairForce_on η measurable_const (measurable_const.add
    (measurable_id.const_smul √(2 * h))) (measurable_gaussianStepDensity 1 h)).aestronglyMeasurable
    (pairForceBound h η ‖y_i‖ w_j)
    (ae_of_all _ fun _ ↦ harmonicPairForce_norm_le_of_bound hh hη (norm_nonneg y_i) w_j le_rfl)

private lemma integral_harmonicPairForce_stdGaussian {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (y_i w_j : E1) :
    ∫ z : E1, harmonicPairForce η y_i (w_j + √(2 * h) • z) (gaussianStepDensity 1 h z)
      ∂γ1 = y_i := by
  classical
  let g : E1 → E1 := fun y ↦ if ‖y - y_i‖ < η then (alphaConst 1 η * (((1 / 2 : ℝ) * ‖y‖ ^ 2 -
    (1 / 2 : ℝ) * ‖y_i‖ ^ 2) / ‖y - y_i‖ ^ 2)) • (y - y_i) else 0
  have hg_m : StronglyMeasurable g := (Measurable.ite (measurableSet_lt (measurable_id.sub_const
    _).norm measurable_const) ((measurable_const.mul ((((measurable_norm.pow_const 2).const_mul
      _).sub_const _).div ((measurable_id.sub_const _).norm.pow_const 2))).smul
        (measurable_id.sub_const _)) measurable_const).stronglyMeasurable
  rw [show (fun z : E1 ↦ harmonicPairForce η y_i (w_j + √(2 * h) • z) (gaussianStepDensity 1 h z)) =
      fun z ↦ (gaussianStepDensity 1 h z)⁻¹ • g (w_j + √(2 * h) • z) from funext fun z ↦ by
        dsimp [harmonicPairForce, g]; split_ifs <;> simp [smul_smul, div_eq_inv_mul],
    integral_inv_gaussianStepDensity_smul hh w_j hg_m, ← integral_add_left_eq_self g y_i]
  let F1 : E1 → E1 := fun u ↦ alphaConst 1 η • ((⟪y_i, u⟫ / ‖u‖ ^ 2) • u)
  let F2 : E1 → E1 := fun u ↦ (alphaConst 1 η / 2) • u; have hα := alphaConst_nonneg 1 η
  have hF1_int : IntegrableOn F1 (closedBall 0 η) volume := Measure.integrableOn_of_bounded
    measure_closedBall_lt_top.ne (by fun_prop : Measurable F1).aestronglyMeasurable
    (M := alphaConst 1 η * ‖y_i‖) (ae_of_all _ fun u ↦ by
      rw [norm_smul, Real.norm_of_nonneg hα]; refine mul_le_mul_of_nonneg_left ?_ hα
      by_cases hu : ‖u‖ = 0; · simp [hu]
      have hp : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖u‖), show (|⟪y_i, u⟫| /
        ‖u‖ ^ 2) * ‖u‖ = |⟪y_i, u⟫| / ‖u‖ by field_simp [hp.ne']]
      exact (div_le_iff₀ hp).mpr (abs_real_inner_le_norm y_i u))
  have hsphere : volume {u : E1 | ‖u‖ = η} = 0 :=
    measure_mono_null (t := {equiv1D η, equiv1D (-η)}) (fun u hu ↦ by
      have hnu : |u 0| = η := by simpa [equiv1D.norm_map, Real.norm_eq_abs] using
        (congrArg norm (show equiv1D (u 0) = u by ext i; fin_cases i; rfl)).trans hu
      rcases (abs_eq hη.le).mp hnu with h0 | h0 <;>
        [left; right] <;> ext i <;> fin_cases i <;> exact h0)
      (((Set.finite_singleton _).insert _).measure_zero _)
  have hae : (fun u ↦ g (y_i + u)) =ᵐ[volume] (closedBall 0 η).indicator (fun u ↦ F1 u + F2 u) := by
    filter_upwards [ae_iff.mpr (by simpa using hsphere : volume {u : E1 | ¬‖u‖ ≠ η} = 0)] with u hu
    dsimp [g, F1, F2]; rw [add_sub_cancel_left, indicator_apply, mem_closedBall, dist_zero_right]
    by_cases hlt : ‖u‖ < η
    · rw [ite_eq_left hlt, ite_eq_left hlt.le, show (1 / 2 : ℝ) * ‖y_i + u‖ ^ 2 - (1 / 2 : ℝ) *
        ‖y_i‖ ^ 2 = ⟪y_i, u⟫ + (1 / 2 : ℝ) * ‖u‖ ^ 2 from (by rw [norm_add_sq_real]; ring)]
      by_cases hu0 : u = 0; · simp [hu0]
      rw [smul_smul, ← add_smul]; congr 1; field_simp [norm_ne_zero_iff.mpr hu0]
    · rw [ite_eq_right hlt, ite_eq_right (fun h ↦ hu (le_antisymm h (not_lt.mp hlt)))]
  have hF2_zero : ∫ u in closedBall 0 η, F2 u ∂volume = 0 := by
    let eNeg : E1 ≃ₗᵢ[ℝ] E1 := LinearIsometryEquiv.neg ℝ
    have h1 := (eNeg.measurePreserving.setIntegral_preimage_emb
      eNeg.toMeasurableEquiv.measurableEmbedding F2 (closedBall 0 η)).symm
    rw [show eNeg ⁻¹' closedBall 0 η = closedBall 0 η by ext u; simp [eNeg]] at h1
    have hc : ∫ u in closedBall 0 η, F2 u ∂volume = -∫ u in closedBall 0 η, F2 u ∂volume :=
      h1.trans (by rw [← integral_neg]; congr 1 with u; simp [eNeg, F2, smul_neg])
    exact (smul_eq_zero.mp (by rw [two_smul]; nth_rw 2 [hc]; rw [add_neg_cancel] :
      (2 : ℝ) • ∫ u in closedBall 0 η, F2 u ∂volume = 0)).resolve_left (by norm_num)
  rw [integral_congr_ae hae, integral_indicator measurableSet_closedBall, integral_add hF1_int
      ((continuous_const_smul (alphaConst 1 η / 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 η)), hF2_zero, add_zero,
    show ∫ u in closedBall 0 η, F1 u ∂volume = alphaConst 1 η • ∫ u in closedBall 0 η,
      (⟪y_i, u⟫ / ‖u‖ ^ 2) • u ∂volume from integral_smul _ _, alphaConst_def,
    integral_closedBall_inner_smul_div_sq one_pos hη y_i]

private lemma setIntegral_inner_stepY_eq_zero {n : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (w : Fin (n + 1) → E1) (i j₁ j₂ : Fin (n + 1)) (hj₁ : j₁ ≠ i) (h12 : j₁ ≠ j₂) (R : ℕ) :
    ∫ ξ in {ξ : Fin (n + 1) → E1 | ‖stepX w h ξ i‖ ≤ (R : ℝ)},
      ⟪stepY w h η i j₁ ξ, stepY w h η i j₂ ξ⟫ ∂(γN (n + 1)) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E1) j₁
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hj₁.symm
  obtain ⟨j₂', hj₂'⟩ := Fin.exists_succAbove_eq h12.symm
  let S'_R : Set (Fin n → E1) := {r | ‖w i + √(2 * h) • r i'‖ ≤ (R : ℝ)}
  let U : Set (E1 × (Fin n → E1)) := Set.univ ×ˢ S'_R
  let y₁ : E1 → (Fin n → E1) → E1 := fun z r ↦ (w i + √(2 * h) • r i') -
    harmonicPairForce η (w i + √(2 * h) • r i') (w j₁ + √(2 * h) • z) (gaussianStepDensity 1 h z)
  let y₂ : (Fin n → E1) → E1 := fun r ↦ (w i + √(2 * h) • r i') - harmonicPairForce η
    (w i + √(2 * h) • r i') (w j₂ + √(2 * h) • r j₂') (gaussianStepDensity 1 h (r j₂'))
  have h_i (ξ : Fin (n + 1) → E1) : (e ξ).2 i' = ξ i :=
    (by change (Fin.removeNth j₁ ξ) i' = ξ i; rw [Fin.removeNth_apply, hi'])
  have hpre : e ⁻¹' U = {ξ | ‖stepX w h ξ i‖ ≤ (R : ℝ)} := by
    ext ξ; simp only [U, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
    change ‖w i + √(2 * h) • (e ξ).2 i'‖ ≤ (R : ℝ) ↔ ‖w i + √(2 * h) • ξ i‖ ≤ (R : ℝ); rw [h_i ξ]
  have hS'_m : MeasurableSet S'_R := measurableSet_le
    (measurable_const.add ((measurable_pi_apply i').const_smul √(2 * h))).norm measurable_const
  rw [show ∫ ξ in {ξ | ‖stepX w h ξ i‖ ≤ (R : ℝ)}, ⟪stepY w h η i j₁ ξ, stepY w h η i j₂ ξ⟫
      ∂(γN (n + 1)) = ∫ ξ in e ⁻¹' U, ⟪y₁ (e ξ).1 (e ξ).2, y₂ (e ξ).2⟫ ∂(γN (n + 1)) by
      rw [hpre]; refine setIntegral_congr_fun (measurableSet_le (measurable_stepX w h i).norm
        measurable_const) fun ξ _ ↦ ?_
      have h_j2 : (e ξ).2 j₂' = ξ j₂ :=
        (by change (Fin.removeNth j₁ ξ) j₂' = ξ j₂; rw [Fin.removeNth_apply, hj₂'])
      simp only [y₁, y₂, stepY, stepX, stepP, show (e ξ).1 = ξ j₁ from rfl, h_i ξ, h_j2],
    (measurePreserving_piFinSuccAbove _ j₁).setIntegral_preimage_emb e.measurableEmbedding
      (fun p : E1 × (Fin n → E1) ↦ ⟪y₁ p.1 p.2, y₂ p.2⟫) U,
    ← Measure.prod_restrict, Measure.restrict_univ]
  have hint_prod : Integrable (fun p : E1 × (Fin n → E1) ↦ ⟪y₁ p.1 p.2, y₂ p.2⟫)
      (γ1.prod ((γN n).restrict S'_R)) := by
    have hxi : Measurable (fun p : E1 × (Fin n → E1) ↦ w i + √(2 * h) • p.2 i') :=
      measurable_const.add (((measurable_pi_apply i').comp measurable_snd).const_smul √(2 * h))
    have hm1 := hxi.sub (measurable_harmonicPairForce_on η hxi ((measurable_const (a := w j₁)).add
      (measurable_fst.const_smul √(2 * h))) ((measurable_gaussianStepDensity 1 h).comp
        measurable_fst))
    have hm2 := hxi.sub (measurable_harmonicPairForce_on η hxi ((measurable_const (a := w j₂)).add
      (((measurable_pi_apply j₂').comp measurable_snd).const_smul √(2 * h)))
      ((measurable_gaussianStepDensity 1 h).comp ((measurable_pi_apply j₂').comp measurable_snd)))
    refine Integrable.of_bound ((continuous_inner (𝕜 := ℝ)).measurable.comp
      (hm1.prodMk hm2)).aestronglyMeasurable
      (((R : ℝ) + pairForceBound h η R (w j₁)) * ((R : ℝ) + pairForceBound h η R (w j₂))) ?_
    have hae_r : ∀ᵐ p ∂(γ1.prod ((γN n).restrict S'_R)), p.2 ∈ S'_R := by
      rw [show γ1.prod ((γN n).restrict S'_R) = (γ1.prod (γN n)).restrict U by
        rw [← Measure.prod_restrict, Measure.restrict_univ]]
      exact (ae_restrict_mem (MeasurableSet.univ.prod hS'_m)).mono fun _ hp ↦ hp.2
    exact hae_r.mono fun p hp ↦ norm_inner_sub_harmonicPairForce_le hh hη hp
  rw [integral_prod_symm _ hint_prod]; refine integral_eq_zero_of_ae (ae_of_all _ fun r ↦ ?_)
  let x_i := w i + √(2 * h) • r i'
  have hy1 : Integrable (fun z : E1 ↦ y₁ z r) γ1 :=
    (integrable_const x_i).sub (integrable_harmonicPairForce_stdGaussian hh hη x_i (w j₁))
  have hcomm : ∫ z : E1, ⟪y₁ z r, y₂ r⟫ ∂γ1 = ⟪∫ z : E1, y₁ z r ∂γ1, y₂ r⟫ := by
    simpa only [real_inner_comm, innerSL_apply_apply] using
      ContinuousLinearMap.integral_comp_comm (innerSL ℝ (y₂ r)) hy1
  have hint_eq : ∫ z : E1, y₁ z r ∂γ1 = 0 := by
    rw [show (fun z ↦ y₁ z r) = fun z ↦ x_i - harmonicPairForce η x_i (w j₁ + √(2 * h) • z)
        (gaussianStepDensity 1 h z) from rfl, integral_sub (integrable_const x_i)
      (integrable_harmonicPairForce_stdGaussian hh hη x_i (w j₁)), integral_const, probReal_univ,
      one_smul, integral_harmonicPairForce_stdGaussian hh hη x_i (w j₁), sub_self]
  change ∫ z : E1, ⟪y₁ z r, y₂ r⟫ ∂γ1 = 0; rw [hcomm, hint_eq, inner_zero_left]

private lemma lintegral_eval_sq_pi_eq {N : ℕ} (i : Fin N) :
    ∫⁻ ξ : Fin N → E1, ‖ξ i‖ₑ ^ 2 ∂(γN N) = ∫⁻ z : E1, ‖z‖ₑ ^ 2 ∂γ1 := by
  conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin N ↦ γ1) i).hasLaw.map_eq]
  exact (lintegral_map (measurable_eNorm.pow_const 2) (measurable_pi_apply i)).symm

private lemma lintegral_enorm_sq_lt_top_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {X Y : α → E1} (hY_meas : Measurable Y)
    (hY_int : ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂μ < ⊤) {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hle : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ C + a * ‖Y ω‖) : ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ < ⊤ := by
  have hmY := hY_meas.eNorm.pow_const 2
  refine (lintegral_mono_ae (hle.mono fun ω hω ↦ ((pow_le_pow_left' (by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add hC
      (mul_nonneg ha (norm_nonneg _))]; exact ENNReal.ofReal_le_ofReal hω :
    ‖X ω‖ₑ ≤ ENNReal.ofReal C + ENNReal.ofReal a * ‖Y ω‖ₑ) 2).trans
    (enorm_sq_add_le _ _)).trans_eq (by rw [mul_pow]))).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (hmY.const_mul _), lintegral_const_mul _ hmY]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) (by simp),
    ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp) hY_int)⟩

private lemma lintegral_stepX_sq_lt_top {N : ℕ} (w : Fin N → E1) (h : ℝ) (i : Fin N) :
    ∫⁻ ξ : Fin N → E1, ‖stepX w h ξ i‖ₑ ^ 2 ∂(γN N) < ⊤ :=
  lintegral_enorm_sq_lt_top_of_le (measurable_pi_apply i)
    (lintegral_eval_sq_pi_eq i ▸ lintegral_enorm_sq_stdGaussian_lt_top)
    (norm_nonneg (w i)) (Real.sqrt_nonneg _) (ae_of_all _ fun ξ ↦
      (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]))

private lemma lintegral_enorm_add_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X Y : α → E1} (hX : Measurable X) (hY : Measurable Y)
    (hX_lt : ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ < ⊤) (hY_lt : ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂μ < ⊤) :
    ∫⁻ ω, ‖X ω + Y ω‖ₑ ^ 2 ∂μ < ⊤ := by
  refine (lintegral_mono fun ω ↦ (pow_le_pow_left' (eNorm_add_le _ _) 2).trans
    (enorm_sq_add_le _ _)).trans_lt ?_
  rw [lintegral_add_left ((hX.eNorm.pow_const 2).const_mul 2),
    lintegral_const_mul _ (hX.eNorm.pow_const 2), lintegral_const_mul _ (hY.eNorm.pow_const 2)]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by simp) hX_lt, ENNReal.mul_lt_top (by simp) hY_lt⟩

private lemma lintegral_enLMCError_sq_step_eq_top {N : ℕ} (hN : 2 ≤ N) {h η : ℝ}
    (hh : 0 < h) (hη : 0 < η) (w : Fin N → E1) (i : Fin N) :
    ∫⁻ ξ : Fin N → E1, ‖stepErr w h η i ξ‖ₑ ^ 2 ∂(γN N) = ⊤ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0); let πN := γN (n + 1)
  let j₀ : Fin (n + 1) := ⟨if i.1 = 0 then 1 else 0, by have := i.2; split_ifs <;> omega⟩
  have hj₀ : j₀ ≠ i := fun he ↦ by
    have hv := congrArg Fin.val he; dsimp [j₀] at hv; split_ifs at hv <;> omega
  let c_real : ℝ := ((n + 1 : ℝ) - 1)⁻¹ ^ 2
  have hc_pos : 0 < c_real :=
    pow_pos (inv_pos.mpr (by have h2 : (2 : ℝ) ≤ n + 1 := (by exact_mod_cast hN); linarith)) 2
  let S_R (R : ℕ) : Set (Fin (n + 1) → E1) := {ξ | ‖stepX w h ξ i‖ ≤ (R : ℝ)}
  have hS_meas (R : ℕ) : MeasurableSet (S_R R) :=
    measurableSet_le (measurable_stepX w h i).norm measurable_const
  have h_trunc_le (R : ℕ) : ENNReal.ofReal c_real * ∫⁻ ξ in S_R R, ‖stepY w h η i j₀ ξ‖ₑ ^ 2 ∂πN ≤
      ∫⁻ ξ : Fin (n + 1) → E1, ‖stepErr w h η i ξ‖ₑ ^ 2 ∂πN := by
    have hint_pair (j₁ j₂ : Fin (n + 1)) :
        IntegrableOn (fun ξ ↦ ⟪stepY w h η i j₁ ξ, stepY w h η i j₂ ξ⟫) (S_R R) πN :=
      Measure.integrableOn_of_bounded (measure_lt_top _ _).ne ((continuous_inner
        (𝕜 := ℝ)).measurable.comp ((measurable_stepY w h η i j₁).prodMk
        (measurable_stepY w h η i j₂))).aestronglyMeasurable
        (M := ((R : ℝ) + pairForceBound h η R (w j₁)) * ((R : ℝ) + pairForceBound h η R (w j₂)))
        ((ae_restrict_mem (hS_meas R)).mono fun _ hξ ↦ norm_inner_sub_harmonicPairForce_le hh hη hξ)
    have heq : (fun ξ ↦ ‖stepErr w h η i ξ‖ ^ 2) = fun ξ ↦ c_real * ∑ j₁ ∈ Finset.univ.erase i,
        ∑ j₂ ∈ Finset.univ.erase i, ⟪stepY w h η i j₁ ξ, stepY w h η i j₂ ξ⟫ := by
      ext ξ; rw [stepErr_eq_smul_sum hN w h η i ξ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        ← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]; dsimp [c_real]; push_cast; rfl
    have hreal_eq : ∫ ξ in S_R R, ‖stepErr w h η i ξ‖ ^ 2 ∂πN =
        c_real * ∑ j ∈ Finset.univ.erase i, ∫ ξ in S_R R, ‖stepY w h η i j ξ‖ ^ 2 ∂πN := by
      rw [heq, integral_const_mul, integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _
        ↦ hint_pair j₁ j₂]; refine congrArg (c_real * ·) (Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_)
      rw [integral_finsetSum _ fun j₂ _ ↦ hint_pair j₁ j₂, Finset.sum_eq_single j₁]
      · simp only [real_inner_self_eq_norm_sq]
      · intro j₂ _ h21; exact setIntegral_inner_stepY_eq_zero hh hη w i j₁ j₂
          (Finset.mem_erase.mp hj₁).1 (Ne.symm h21) R
      · exact fun hnot ↦ absurd hj₁ hnot
    have hof := ENNReal.ofReal_le_ofReal (hreal_eq ▸ mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j ↦ ∫ ξ in S_R R, ‖stepY w h η i j ξ‖ ^ 2 ∂πN)
        (fun _ _ ↦ setIntegral_nonneg (hS_meas R) fun _ _ ↦ sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩)) hc_pos.le)
    have hint_j0 : IntegrableOn (fun ξ ↦ ‖stepY w h η i j₀ ξ‖ ^ 2) (S_R R) πN := by
      simpa [IntegrableOn, real_inner_self_eq_norm_sq] using hint_pair j₀ j₀
    have hint_err : IntegrableOn (fun ξ ↦ ‖stepErr w h η i ξ‖ ^ 2) (S_R R) πN := heq ▸
      (integrable_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦
        hint_pair j₁ j₂).const_mul c_real
    rw [ENNReal.ofReal_mul hc_pos.le,
      ofReal_integral_eq_lintegral_ofReal hint_j0 (ae_of_all _ fun _ ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_err (ae_of_all _ fun _ ↦ sq_nonneg _)] at hof
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hof
    exact hof.trans (setLIntegral_le_lintegral _ _)
  have hsup : ⨆ R : ℕ, ∫⁻ ξ in S_R R, ‖stepY w h η i j₀ ξ‖ₑ ^ 2 ∂πN =
      ∫⁻ ξ, ‖stepY w h η i j₀ ξ‖ₑ ^ 2 ∂πN := by
    let F (R : ℕ) := (S_R R).indicator (‖stepY w h η i j₀ ·‖ₑ ^ 2)
    have hmono : Monotone F := fun _ _ hab ξ ↦ by
      simp only [F, Set.indicator_apply, S_R, Set.mem_ofPred_eq]; split_ifs with h1 h2
      · rfl
      · exact absurd (le_trans h1 (Nat.cast_le.mpr hab)) h2
      · exact zero_le
      · rfl
    simp_rw [show ∀ R : ℕ, ∫⁻ ξ in S_R R, ‖stepY w h η i j₀ ξ‖ₑ ^ 2 ∂πN = ∫⁻ ξ, F R ξ ∂πN from
      fun R ↦ (lintegral_indicator (hS_meas R) _).symm]
    rw [← lintegral_iSup (fun R ↦ ((measurable_stepY w h η i j₀).eNorm.pow_const 2).indicator
      (hS_meas R)) hmono]
    refine lintegral_congr fun ξ ↦ ?_; obtain ⟨R, hR⟩ := exists_nat_ge ‖stepX w h ξ i‖
    exact le_antisymm (iSup_le fun _ ↦ indicator_le_self _ _ _)
      ((le_iSup (fun k ↦ F k ξ) R).trans_eq' (indicator_of_mem hR _))
  have hy_top : ∫⁻ ξ : Fin (n + 1) → E1, ‖stepY w h η i j₀ ξ‖ₑ ^ 2 ∂πN = ⊤ := by
    let g : E1 × E1 → ℝ≥0∞ := fun z ↦ ‖harmonicPairForce η (w i + √(2 * h) • z.1)
      (w j₀ + √(2 * h) • z.2) (gaussianStepDensity 1 h z.2)‖ₑ ^ 2
    have hpair_top : ∫⁻ ξ : Fin (n + 1) → E1, g (ξ i, ξ j₀) ∂πN = ⊤ := by
      have hind := (iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ γ1)
        fun _ ↦ aemeasurable_id).indepFun hj₀.symm
      rw [show (∫⁻ ξ : Fin (n + 1) → E1, g (ξ i, ξ j₀) ∂πN) = lintegral πN (g ∘ fun ξ ↦
          (ξ i, ξ j₀)) from rfl, lintegral_comp (measurable_harmonicPairForce_sq h η (w i) (w j₀))
          ((measurable_pi_apply i).prodMk (measurable_pi_apply j₀)),
        ((indepFun_iff_hasLaw_prodMk_prod (measurePreserving_eval _ i).hasLaw
          (measurePreserving_eval _ j₀).hasLaw).mp hind).map_eq]
      exact lintegral_harmonicPairForce_sq_eq_top hh hη (w i) (w j₀)
    by_contra hne
    have h1 : (fun ξ : Fin (n + 1) → E1 ↦ g (ξ i, ξ j₀)) = fun ξ ↦ ‖stepX w h ξ i +
        (-stepY w h η i j₀ ξ)‖ₑ ^ 2 := funext fun ξ ↦ congrArg (‖·‖ₑ ^ 2) (by
          dsimp [stepY, stepX, stepP]; abel)
    exact (lt_irrefl ⊤) (hpair_top ▸ h1 ▸ lintegral_enorm_add_sq_lt_top (measurable_stepX w h i)
      (measurable_stepY w h η i j₀).neg (lintegral_stepX_sq_lt_top w h i)
      (by simpa only [Pi.neg_apply, eNorm_neg] using lt_top_iff_ne_top.mpr hne))
  rw [← top_le_iff]
  calc (⊤ : ℝ≥0∞) = ENNReal.ofReal c_real * ∫⁻ ξ, ‖stepY w h η i j₀ ξ‖ₑ ^ 2 ∂πN := by
        rw [hy_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
    _ = ⨆ R : ℕ, ENNReal.ofReal c_real * ∫⁻ ξ in S_R R, ‖stepY w h η i j₀ ξ‖ₑ ^ 2 ∂πN := by
        rw [← hsup, ENNReal.mul_iSup]
    _ ≤ ∫⁻ ξ : Fin (n + 1) → E1, ‖stepErr w h η i ξ‖ₑ ^ 2 ∂πN := iSup_le h_trunc_le

private lemma lintegral_prod_fst_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] {f : α → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ p : α × β, f p.1 ∂(μ.prod ν) = ∫⁻ a, f a ∂μ := by
  rw [lintegral_prod (fun p : α × β ↦ f p.1) (hf.comp measurable_fst).aemeasurable]
  dsimp only; simp_rw [lintegral_const, measure_univ, mul_one]

private lemma lintegral_prod_snd_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν] {g : β → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ p : α × β, g p.2 ∂(μ.prod ν) = ∫⁻ b, g b ∂ν := by
  rw [lintegral_prod_symm (fun p : α × β ↦ g p.2) (hg.comp measurable_snd).aemeasurable]
  dsimp only; simp_rw [lintegral_const, measure_univ, mul_one]

private lemma lintegral_add_stepErr_sq_eq_top {N : ℕ} (hN : 2 ≤ N) {h₀ h η : ℝ}
    (hh₀ : 0 < h₀) (hh : 0 < h) (hη : 0 < η) (w : Fin N → E1) (i : Fin N) :
    ∫⁻ p : (Fin N → E1) × (Fin N → E1), ‖nextPosApprox h₀ h η i w p.1 p.2‖ₑ ^ 2
      ∂((γN N).prod (γN N)) = ⊤ := by
  let μ := (γN N).prod (γN N)
  let A : (Fin N → E1) × (Fin N → E1) → E1 := fun p ↦ (1 - h) • stepX w h₀ p.1 i + √(2 * h) • p.2 i
  let B : (Fin N → E1) × (Fin N → E1) → E1 := fun p ↦ h • stepErr w h₀ η i p.1
  have hX_m : Measurable (fun p : (Fin N → E1) × (Fin N → E1) ↦ stepX w h₀ p.1 i) :=
    (measurable_stepX w h₀ i).comp measurable_fst
  have hP2_m : Measurable (fun p : (Fin N → E1) × (Fin N → E1) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hsmul (c : ℝ) {X : (Fin N → E1) × (Fin N → E1) → E1} (hX : Measurable X)
      (hX_lt : ∫⁻ p, ‖X p‖ₑ ^ 2 ∂μ < ⊤) : ∫⁻ p, ‖c • X p‖ₑ ^ 2 ∂μ < ⊤ := by
    rw [show (fun p ↦ ‖c • X p‖ₑ ^ 2) = fun p ↦ ‖c‖ₑ ^ 2 * ‖X p‖ₑ ^ 2 from funext fun p ↦ by
        rw [eNorm_smul, mul_pow], lintegral_const_mul _ (f := fun p ↦ ‖X p‖ₑ ^ 2)
        (hX.eNorm.pow_const 2)]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) hX_lt
  have hX_int : ∫⁻ p, ‖stepX w h₀ p.1 i‖ₑ ^ 2 ∂μ < ⊤ := by
    rw [lintegral_prod_fst_eq (γN N) (γN N) ((measurable_stepX w h₀ i).eNorm.pow_const 2)]
    exact lintegral_stepX_sq_lt_top w h₀ i
  have hP2_int : ∫⁻ p, ‖p.2 i‖ₑ ^ 2 ∂μ < ⊤ := by
    rw [lintegral_prod_snd_eq (γN N) (γN N) ((measurable_pi_apply i).eNorm.pow_const 2),
      lintegral_eval_sq_pi_eq i]
    exact lintegral_enorm_sq_stdGaussian_lt_top
  have hA_lt : ∫⁻ p, ‖A p‖ₑ ^ 2 ∂μ < ⊤ := lintegral_enorm_add_sq_lt_top
    (hX_m.const_smul (1 - h)) (hP2_m.const_smul √(2 * h)) (hsmul _ hX_m hX_int)
    (hsmul _ hP2_m hP2_int)
  have hm1 : Measurable (fun x : Fin N → E1 ↦ ‖stepErr w h₀ η i x‖ₑ ^ 2) :=
    ((measurable_stepErr h₀ η i).comp (measurable_const.prodMk measurable_id)).eNorm.pow_const 2
  have hB_top : ∫⁻ p, ‖B p‖ₑ ^ 2 ∂μ = ⊤ := by
    rw [show (fun p : (Fin N → E1) × (Fin N → E1) ↦ ‖B p‖ₑ ^ 2) = fun p ↦ ‖h‖ₑ ^ 2 *
        ‖stepErr w h₀ η i p.1‖ₑ ^ 2 from funext fun p ↦ (by dsimp [B]; rw [eNorm_smul, mul_pow]),
      lintegral_const_mul _ (f := fun p : (Fin N → E1) × (Fin N → E1) ↦ ‖stepErr w h₀ η i p.1‖ₑ ^ 2)
        (hm1.comp measurable_fst), lintegral_prod_fst_eq (γN N) (γN N) hm1,
      lintegral_enLMCError_sq_step_eq_top hN hh₀ hη w i,
      ENNReal.mul_top (pow_ne_zero 2 (eNorm_ne_zero.mpr hh.ne'))]
  by_contra hne
  have hA_m := (hX_m.const_smul (1 - h)).add (hP2_m.const_smul √(2 * h))
  have hB_m : Measurable B :=
    ((measurable_stepErr h₀ η i).comp ((measurable_const (a := w)).prodMk measurable_fst
      )).const_smul h
  have hB_lt : ∫⁻ p, ‖B p‖ₑ ^ 2 ∂μ < ⊤ := by
    rw [show B = fun p ↦ (A p + B p) + (-A p) from by ext p; abel_nf]
    exact lintegral_enorm_add_sq_lt_top (hA_m.add hB_m) hA_m.neg (lt_top_iff_ne_top.mpr hne)
      (by simpa only [eNorm_neg] using hA_lt)
  exact (lt_irrefl ⊤) (hB_top ▸ hB_lt)

end PropOne

/-! ### Proposition 1, Repaired Theorem 3.1, and `m = 1` Counterexample -/

section MainTheorems

private lemma enLMC_error_eq_stepErr {N : ℕ} (h η : ℝ) (x0 : Fin N → E1) (p0 : Fin N → ℝ)
    (ξ : ℕ → Fin N → E1) (k : ℕ) (i : Fin N) :
    enLMCErrorAt fHarm h η x0 p0 ξ (k + 1) i =
      stepErr (enLMCDriftAt fHarm h η x0 p0 ξ k) h η i (ξ k) := by
  rw [enLMCErrorAt_def, gradient_half_norm_sq, enLMCForceAt_def, enLMCPos_succ, enLMCDens_succ]
  dsimp only; simp_rw [← enLMCDriftAt_def]; rfl

private lemma enLMCPos_succ_eq_add_stepErr {N : ℕ} (h η : ℝ) (x0 : Fin N → E1) (p0 : Fin N → ℝ)
    (ξ : ℕ → Fin N → E1) (k : ℕ) (i : Fin N) :
    enLMCPos fHarm h η x0 p0 ξ (k + 2) i =
      nextPosApprox h h η i (enLMCDriftAt fHarm h η x0 p0 ξ k) (ξ k) (ξ (k + 1)) := by
  rw [enLMCPos_succ, enLMCForceAt_def, enLMCPos_succ, enLMCDens_succ]; dsimp only
  simp_rw [← enLMCDriftAt_def]; unfold nextPosApprox stepErr stepX stepP
  rw [sub_smul, one_smul, smul_sub]; abel_nf

/-- **Proposition 1 (`prop:blowupvariance`)**: For `N ≥ 2`, `h > 0`, `η > 0`, and
`f(x) = ‖x‖² / 2` in 1D, the EnLMC force approximation error `E^m_i = ∇f(x^m_i) - F^m_i`
has infinite second moment for every `m ≥ 1` and particle `i : Fin N`. -/
theorem enLMC_error_secondMoment_eq_top {N : ℕ} (hN : 2 ≤ N) {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    {Ω : Type*} [MeasurableSpace Ω] {q0 : Measure (EuclideanSpace ℝ (Fin 1))}
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin 1)} {p0 : Fin N → Ω → ℝ}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin 1)} {P : Measure Ω}
    (hp0 : ∀ j, Measurable[pastSigma x0 ξ 0] (p0 j)) (hNoise : IsParticleNoise q0 x0 ξ P)
    {m : ℕ} (hm : 1 ≤ m) (i : Fin N) :
    ∫⁻ ω, ‖enLMCErrorAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) h η
      (fun j ↦ x0 j ω) (fun j ↦ p0 j ω) (fun k j ↦ ξ k j ω) m i‖ₑ ^ 2 ∂P = ⊤ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let W := fun ω ↦ enLMCDriftAt fHarm h η (fun j ↦ x0 j ω) (fun j ↦ p0 j ω) (fun r j ↦ ξ r j ω) k
  have hW_m : Measurable[pastSigma x0 ξ k] W :=
    measurable_enLMCDriftAt_pastSigma measurable_fHarm h η hp0 k
  have hW_m' := hW_m.mono (hNoise.pastSigma_le k) le_rfl
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  have hm_err := (measurable_stepErr h η i).eNorm.pow_const 2
  rw [show (∫⁻ ω, ‖enLMCErrorAt fHarm h η (fun j ↦ x0 j ω) (fun j ↦ p0 j ω) (fun r j ↦ ξ r j ω)
      (k + 1) i‖ₑ ^ 2 ∂P) = lintegral P ((fun q : (Fin N → E1) × (Fin N → E1) ↦
        ‖stepErr q.1 h η i q.2‖ₑ ^ 2) ∘ fun ω ↦ (W ω, fun j ↦ ξ k j ω)) from
      lintegral_congr fun ω ↦ congrArg (‖·‖ₑ ^ 2) (enLMC_error_eq_stepErr h η _ _ _ k i),
    lintegral_comp hm_err (hW_m'.prodMk (measurable_pi_iff.mpr (hNoise.measurable_xi k))),
    (hNoise.hasLaw_prod_noiseVec_of_measurable_pastSigma hW_m).map_eq,
    lintegral_prod _ hm_err.aemeasurable]
  simp_rw [lintegral_enLMCError_sq_step_eq_top hN hh hη _ i, lintegral_const,
    Measure.map_apply hW_m' MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]

/-- **Theorem 3.1 (`thm:blowupvariance`, repaired for `m ≥ 2`)**: Under the standing assumptions
of Algorithm 1, EnLMC on `f(x) = ‖x‖² / 2` in 1D has infinite second moment for every `m ≥ 2`
and particle `i : Fin N`. -/
theorem enLMC_secondMoment_eq_top {N : ℕ} (hN : 2 ≤ N) {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    {Ω : Type*} [MeasurableSpace Ω] {q0 : Measure (EuclideanSpace ℝ (Fin 1))}
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin 1)} {p0 : Fin N → Ω → ℝ}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin 1)} {P : Measure Ω}
    (hp0 : ∀ j, Measurable[pastSigma x0 ξ 0] (p0 j)) (hNoise : IsParticleNoise q0 x0 ξ P)
    {m : ℕ} (hm : 2 ≤ m) (i : Fin N) :
    ∫⁻ ω, ‖enLMCPos (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) h η
      (fun j ↦ x0 j ω) (fun j ↦ p0 j ω) (fun k j ↦ ξ k j ω) m i‖ₑ ^ 2 ∂P = ⊤ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  let W := fun ω ↦ enLMCDriftAt fHarm h η (fun j ↦ x0 j ω) (fun j ↦ p0 j ω) (fun r j ↦ ξ r j ω) k
  have hW_m : Measurable[pastSigma x0 ξ k] W :=
    measurable_enLMCDriftAt_pastSigma measurable_fHarm h η hp0 k
  have hW_m' := hW_m.mono (hNoise.pastSigma_le k) le_rfl
  let WZ : Ω → (Fin N → E1) × (Fin N → E1) := fun ω ↦ (W ω, fun j ↦ ξ k j ω)
  have hWZ_m : Measurable[pastSigma x0 ξ (k + 1)] WZ :=
    (hW_m.mono (pastSigma_mono x0 ξ (Nat.le_succ k)) le_rfl).prodMk
      ((@measurable_pi_iff Ω (Fin N) _ (pastSigma x0 ξ (k + 1)) _ _).mpr
        (measurable_xi_pastSigma x0 ξ (Nat.lt_succ_self k)))
  have h2 := hNoise.hasLaw_prod_noiseVec_of_measurable_pastSigma hWZ_m
  rw [(hNoise.hasLaw_prod_noiseVec_of_measurable_pastSigma hW_m).map_eq] at h2
  let Φ : ((Fin N → E1) × (Fin N → E1)) × (Fin N → E1) → ℝ≥0∞ :=
    fun q ↦ ‖nextPosApprox h h η i q.1.1 q.1.2 q.2‖ₑ ^ 2
  have hΦ_m : Measurable Φ := (measurable_nextPosApprox h h η i).eNorm.pow_const 2
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  rw [show (∫⁻ ω, ‖enLMCPos fHarm h η (fun j ↦ x0 j ω) (fun j ↦ p0 j ω) (fun r j ↦ ξ r j ω)
      (k + 2) i‖ₑ ^ 2 ∂P) = lintegral P (Φ ∘ fun ω ↦ (WZ ω, fun j ↦ ξ (k + 1) j ω)) from
      lintegral_congr fun ω ↦ congrArg (‖·‖ₑ ^ 2) (enLMCPos_succ_eq_add_stepErr h η _ _ _ k i),
    lintegral_comp hΦ_m ((hWZ_m.mono (hNoise.pastSigma_le (k + 1)) le_rfl).prodMk
      (measurable_pi_iff.mpr (hNoise.measurable_xi (k + 1)))), h2.map_eq,
    lintegral_prod _ hΦ_m.aemeasurable, lintegral_prod _ hΦ_m.lintegral_prod_right'.aemeasurable]
  simp_rw [show ∀ w : Fin N → E1, (∫⁻ z, ∫⁻ v, Φ ((w, z), v) ∂(γN N) ∂(γN N)) = ⊤ from fun w ↦ by
      rw [← lintegral_prod _ ((measurable_nextPosApprox_at h h η i w).eNorm.pow_const 2
        ).aemeasurable]; exact lintegral_add_stepErr_sq_eq_top hN hh hh hη w i,
    lintegral_const, Measure.map_apply hW_m' MeasurableSet.univ, Set.preimage_univ, measure_univ,
    mul_one]

/-- Uniform probability measure on the closed unit ball `[-1, 1]` in `EuclideanSpace ℝ (Fin 1)`. -/
def uniformClosedBall1D : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)

private lemma volume_closedBall_finOne_one : volume (closedBall (0 : E1) 1) = 2 := by
  have hvol := EuclideanSpace.volume_closedBall (Fin 1) 0 1
  have hg : Real.Gamma ((1 : ℝ) / 2 + 1) = √Real.pi / 2 :=
    (by rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring)
  simp only [Fintype.card_fin, Nat.cast_one, pow_one, hg, ENNReal.ofReal_one, one_mul] at hvol
  rw [hvol, show √Real.pi / (√Real.pi / 2) = 2 by
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'], ENNReal.ofReal_ofNat]

/-- `uniformClosedBall1D` is a probability measure on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isProbabilityMeasure_uniformClosedBall1D : IsProbabilityMeasure uniformClosedBall1D :=
  ⟨by rw [uniformClosedBall1D, smul_apply, Measure.restrict_apply_univ,
    volume_closedBall_finOne_one, smul_eq_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

/-- `uniformClosedBall1D` equals Lebesgue volume weighted by the constant density `1 / 2` on
`closedBall 0 1`. -/
theorem uniformClosedBall1D_eq_withDensity :
    uniformClosedBall1D = volume.withDensity
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (if ‖x‖ ≤ 1 then 1 / 2 else 0)) := by
  ext s hs
  have hind : (fun x : E1 ↦ ENNReal.ofReal (if ‖x‖ ≤ 1 then 1 / 2 else 0)) =
      (closedBall (0 : E1) 1).indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹) := by
    ext x; by_cases hx : x ∈ closedBall (0 : E1) 1
    · simp [hx, show ‖x‖ ≤ 1 by simpa [mem_closedBall, dist_zero_right] using hx,
        ENNReal.ofReal_inv_of_pos]
    · simp [hx, show ¬ ‖x‖ ≤ 1 by simpa [mem_closedBall, dist_zero_right] using hx]
  rw [uniformClosedBall1D, smul_apply, Measure.restrict_apply hs, smul_eq_mul,
    withDensity_apply _ hs, hind, setLIntegral_indicator measurableSet_closedBall,
    setLIntegral_const, Set.inter_comm, mul_comm]

/-- For `uniformClosedBall1D` initial positions and constant initial density `p^0 = 1 / 2`, the
`m = 1` second moment of EnLMC on `f(x) = ‖x‖² / 2` is finite for every `N ≥ 2`, `h > 0`, `η > 0`.
-/
theorem enLMC_stepOne_secondMoment_lt_top_of_uniformClosedBall {N : ℕ} (hN : 2 ≤ N) {h η : ℝ}
    (hh : 0 < h) (hη : 0 < η) {Ω : Type*} [MeasurableSpace Ω]
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin 1)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin 1)} {P : Measure Ω}
    (hNoise : IsParticleNoise uniformClosedBall1D x0 ξ P) (i : Fin N) :
    ∫⁻ ω, ‖enLMCPos (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) h η
      (fun j ↦ x0 j ω) (fun _ ↦ (1 / 2 : ℝ)) (fun k j ↦ ξ k j ω) 1 i‖ₑ ^ 2 ∂P < ⊤ := by
  have hae_x0 : ∀ᵐ ω ∂P, ∀ j : Fin N, ‖x0 j ω‖ ≤ 1 := ae_all_iff.mpr fun j ↦ ae_iff.mpr (by
    rw [show {a | ¬‖x0 j a‖ ≤ 1} = x0 j ⁻¹' (closedBall (0 : E1) 1)ᶜ from Set.ext fun _ ↦ by
        simp [mem_closedBall, dist_zero_right], ← Measure.map_apply (hNoise.measurable_x0 j)
        measurableSet_closedBall.compl, (hNoise.hasLaw_x0 j).map_eq, uniformClosedBall1D,
      smul_apply, Measure.restrict_apply measurableSet_closedBall.compl, Set.compl_inter_self,
      measure_empty, smul_zero])
  have hforce (x : Fin N → E1) (hx : ∀ j, ‖x j‖ ≤ 1) :
      ‖enLMCForce fHarm η x (fun _ ↦ (1 / 2 : ℝ)) i‖ ≤ η⁻¹ := by
    have hpair (j : Fin N) : ‖enLMCForcePair fHarm η x (fun _ ↦ (1 / 2 : ℝ)) i j‖ ≤ η⁻¹ := by
      rw [enLMCForcePair_def]; split_ifs
      · have hq := norm_diff_half_sq_div_smul_le (x := x j) (y := x i) (M := 2) (by norm_num)
          (by linarith [hx j, hx i])
        set q := ((1 / 2 : ℝ) * ‖x j‖ ^ 2 - (1 / 2 : ℝ) * ‖x i‖ ^ 2) / ‖x j - x i‖ ^ 2
        rw [show alphaConst 1 η * q / (1 / 2 : ℝ) = (alphaConst 1 η / (1 / 2 : ℝ)) * q by ring,
          ← smul_smul, alphaConst_one hη.le, show (2 * η)⁻¹ / (1 / 2 : ℝ) = η⁻¹ by
            field_simp [hη.ne'], norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
        exact (mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hη.le)).trans_eq (by norm_num)
      · simp only [norm_zero]; exact inv_nonneg.mpr hη.le
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
    rw [enLMCForce_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN1.le)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ η⁻¹
      fun j _ ↦ hpair j)) (inv_nonneg.mpr hN1.le)).trans_eq ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, ← mul_assoc, inv_mul_cancel₀ hN1.ne',
      one_mul]
  have hξ_int : ∫⁻ ω, ‖ξ 0 i ω‖ₑ ^ 2 ∂P < ⊤ := by
    rw [show ∫⁻ ω, ‖ξ 0 i ω‖ₑ ^ 2 ∂P = ∫⁻ z : E1, ‖z‖ₑ ^ 2 ∂stdGaussian E1 from by
      conv_rhs => rw [← (hNoise.hasLaw_xi 0 i).map_eq]
      exact (lintegral_map (measurable_eNorm.pow_const 2) (hNoise.measurable_xi 0 i)).symm]
    exact lintegral_enorm_sq_stdGaussian_lt_top
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  refine lintegral_enorm_sq_lt_top_of_le (hNoise.measurable_xi 0 i) hξ_int (C := 1 + h * η⁻¹)
    (a := √(2 * h)) (by positivity) (Real.sqrt_nonneg _) (hae_x0.mono fun ω hω ↦ ?_)
  rw [enLMCPos_succ, enLMCForceAt_def, enLMCPos_zero, enLMCDens_zero]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    exact add_le_add (hω i) (mul_le_mul_of_nonneg_left (hforce _ hω) hh.le)))
    (by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]))

/-- **Counterexample to `thm:blowupvariance` at `m = 1`**: With `N = 2`, `h = 1`, `η = 1`,
`q0 = uniformClosedBall1D`, and `p0 = 1 / 2`, all standing hypotheses of Algorithm 1 hold, yet the
`m = 1` second moment of `enLMCPos` is finite. -/
theorem enLMC_stepOne_secondMoment_lt_top_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (x0 : Fin 2 → Ω → EuclideanSpace ℝ (Fin 1))
      (ξ : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 1)),
      IsParticleNoise uniformClosedBall1D x0 ξ P ∧
        ∫⁻ ω, ‖enLMCPos (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
          1 1 (fun j ↦ x0 j ω) (fun _ ↦ (1 / 2 : ℝ)) (fun k j ↦ ξ k j ω) 1 0‖ₑ ^ 2 ∂P < ⊤ := by
  have : IsProbabilityMeasure uniformClosedBall1D := isProbabilityMeasure_uniformClosedBall1D
  obtain ⟨Ω, mΩ, P, x0, ξ, hNoise⟩ := exists_isParticleNoise 1 2 uniformClosedBall1D
  exact ⟨Ω, mΩ, P, x0, ξ, hNoise,
    enLMC_stepOne_secondMoment_lt_top_of_uniformClosedBall le_rfl one_pos one_pos hNoise 0⟩

/-- When `x0` is initialized from `stdGaussian` and `p0` equals the exact `stdGaussian` density
`gaussianStepDensity 1 (1 / 2)` (`(2π)^(-1/2) exp(-‖x‖²/2)`), EnLMC on `f(x) = ‖x‖² / 2` in 1D
also blows up at `m = 1`. -/
theorem enLMC_stepOne_secondMoment_eq_top_of_stdGaussian {N : ℕ} (hN : 2 ≤ N) {h η : ℝ}
    (hh : 0 < h) (hη : 0 < η) {Ω : Type*} [MeasurableSpace Ω]
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin 1)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin 1)} {P : Measure Ω}
    (hNoise : IsParticleNoise (stdGaussian (EuclideanSpace ℝ (Fin 1))) x0 ξ P) (i : Fin N) :
    ∫⁻ ω, ‖enLMCPos (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) h η
      (fun j ↦ x0 j ω) (fun j ↦ gaussianStepDensity 1 (1 / 2) (x0 j ω))
      (fun k j ↦ ξ k j ω) 1 i‖ₑ ^ 2 ∂P = ⊤ := by
  have hx0_law : HasLaw (fun ω j ↦ x0 j ω) (γN N) P := (hNoise.iIndepFun_particleStreams.comp
    (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)).hasLaw_pi hNoise.hasLaw_x0
  have hpair := hNoise.hasLaw_prod_noiseVec_of_measurable_pastSigma
    ((@measurable_pi_iff Ω (Fin N) _ (pastSigma x0 ξ 0) _ _).mpr (measurable_x0_pastSigma x0 ξ 0))
  rw [hx0_law.map_eq] at hpair
  have hrew_pt (x' : Fin N → E1) (ξ' : ℕ → Fin N → E1) :
      enLMCPos fHarm h η x' (fun j ↦ gaussianStepDensity 1 (1 / 2) (x' j)) ξ' 1 i =
        nextPosApprox (1 / 2) h η i 0 x' (ξ' 0) := by
    have hstep : stepX (0 : Fin N → E1) (1 / 2) x' = x' := by ext j k; simp [stepX]
    rw [enLMCPos_succ, enLMCForceAt_def, enLMCPos_zero, enLMCDens_zero]
    dsimp only [fHarm, nextPosApprox, stepErr]; unfold stepP
    rw [hstep, sub_smul, one_smul, smul_sub]; abel_nf
  rw [show (∫⁻ ω, ‖enLMCPos fHarm h η (fun j ↦ x0 j ω) (fun j ↦ gaussianStepDensity 1 (1 / 2)
      (x0 j ω)) (fun k j ↦ ξ k j ω) 1 i‖ₑ ^ 2 ∂P) = lintegral P ((fun p : (Fin N → E1) ×
        (Fin N → E1) ↦ ‖nextPosApprox (1 / 2) h η i 0 p.1 p.2‖ₑ ^ 2) ∘
          fun ω ↦ (fun j ↦ x0 j ω, fun j ↦ ξ 0 j ω)) from
      lintegral_congr fun ω ↦ congrArg (‖·‖ₑ ^ 2) (hrew_pt _ _),
    lintegral_comp ((measurable_nextPosApprox_at (1 / 2) h η i 0).eNorm.pow_const 2)
      ((measurable_pi_iff.mpr hNoise.measurable_x0).prodMk
        (measurable_pi_iff.mpr (hNoise.measurable_xi 0))), hpair.map_eq]
  exact lintegral_add_stepErr_sq_eq_top hN (by norm_num) hh hη 0 i

end MainTheorems

end

end Papers.arxiv_2102_04279
