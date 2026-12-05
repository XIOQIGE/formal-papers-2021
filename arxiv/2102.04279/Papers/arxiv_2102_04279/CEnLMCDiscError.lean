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

public import Papers.arxiv_2102_04279.Defs
public import PaperLib.Optimization.FirstOrder.StrongSmooth

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Probability.Diffusion.LogConcaveGibbs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Independence.CondExp

/-!
# CEnLMC Discretization Error and Conditional Bias Decomposition

Bounds on the Constrained Ensemble Langevin Monte Carlo (CEnLMC) finite-difference discretization
error `‖G^m_i - F^m_i‖`, conditional discretization bias `cEnLMCDiscBias`, and zero-mean
fluctuation `cEnLMCFluctAt`.

## Source correspondence (`arXiv:2102.04279v4`, `submit_revision.tex`)

* `lem:E^m_i`, `bound:discrete3` -> `cEnLMC_discError_integral_le`,
  `cEnLMCDiscBias`, `norm_cEnLMCDiscBias_le_half`, `norm_cEnLMCDiscBias_le`,
  `cEnLMCFluctAt`, `cEnLMCErrorAt_eq_discBias_add_fluctAt`.
-/

public section

namespace Papers.arxiv_2102_04279

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib.Optimization.FirstOrder (hasGradientAt_iff_hasFDerivAt_innerSL)
open TauCeti.Probability (condExp_comp_prodMk_ae_eq_integral_of_indep)
open scoped ENNReal RealInnerProductSpace

/-! ### Private Geometric, Smoothness, and Gaussian Helpers -/

private lemma norm_div_norm_sq_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {a b : ℝ} (hb : 0 ≤ b) (ha : |a| ≤ b * ‖z‖) : ‖(a / ‖z‖ ^ 2) • z‖ ≤ b := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖z‖)]
  by_cases hz : ‖z‖ = 0
  · simp [hz, hb]
  · have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    calc |a| / ‖z‖ ^ 2 * ‖z‖ ≤ (b * ‖z‖) / ‖z‖ ^ 2 * ‖z‖ := by gcongr
      _ = b := by field_simp [hpos.ne']

private lemma volume_closedBall_toReal_eq {d : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall x r)).toReal =
      r ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hv := EuclideanSpace.volume_closedBall (Fin d) x r
  simp only [Fintype.card_fin] at hv
  rw [hv, ENNReal.toReal_mul, ← ENNReal.ofReal_pow hr,
    ENNReal.toReal_ofReal (pow_nonneg hr d), ENNReal.toReal_ofReal (by positivity)]

private lemma alphaConst_mul_volume_closedBall {d : ℕ} {η : ℝ} (hη : 0 < η) :
    alphaConst d η * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal = d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [alphaConst_def]
  · rw [alphaConst_def]
    have hv := volume_closedBall_toReal_eq hd (0 : EuclideanSpace ℝ (Fin d)) hη.le
    have hg := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1)
    exact div_mul_cancel₀ _ (by rw [hv]; positivity)

theorem alphaConst_sq_mul_volumes {d : ℕ} (hd : 0 < d) {η R1 : ℝ} (hη : 0 < η)
    (hR1 : 0 ≤ R1) :
    (alphaConst d η) ^ 2 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R1)).toReal *
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal =
      R1 ^ d * (d : ℝ) ^ 2 / η ^ d := by
  have hg := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1)
  have hc : 0 < √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by positivity
  have hVη := volume_closedBall_toReal_eq hd (0 : EuclideanSpace ℝ (Fin d)) hη.le
  have hVR1 := volume_closedBall_toReal_eq hd (0 : EuclideanSpace ℝ (Fin d)) hR1
  have hVηp : 0 < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal := by
    rw [hVη]; positivity
  rw [alphaConst_def, div_pow, mul_assoc, show (d : ℝ) ^ 2 /
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal ^ 2 *
    ((volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R1)).toReal *
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal) =
    (d : ℝ) ^ 2 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R1)).toReal /
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal by
    field_simp [hVηp.ne'], hVR1, hVη]
  field_simp [hc.ne', (pow_pos hη d).ne']

private lemma hasLipschitzGrad_of_diff_lip {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f)) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt,
    fun x y ↦ by have h := hf_lip.dist_le_mul x y; rwa [dist_eq_norm, dist_eq_norm] at h⟩

theorem abs_inner_sub_diff_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {η L : ℝ}
    (hL : 0 ≤ L) (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f))
    {xj xi : EuclideanSpace ℝ (Fin d)} (hdx : ‖xj - xi‖ ≤ η) :
    |⟪gradient f xi, xj - xi⟫ - (f xj - f xi)| ≤ (L / 2 * η) * ‖xj - xi‖ := by
  rw [abs_sub_comm]
  calc |f xj - f xi - ⟪gradient f xi, xj - xi⟫| ≤ L / 2 * ‖xj - xi‖ ^ 2 :=
        (hasLipschitzGrad_of_diff_lip hL hf_diff hf_lip).abs_sub_sub_inner_le xi xj
    _ = (L / 2 * ‖xj - xi‖) * ‖xj - xi‖ := by ring
    _ ≤ (L / 2 * η) * ‖xj - xi‖ := by gcongr

theorem norm_gradient_sq_le_two_mul_sub {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L : ℝ} (hL : 0 < L) (hf_diff : Differentiable ℝ f)
    (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f)) (hf_min : ∀ x, fStar ≤ f x)
    (x : EuclideanSpace ℝ (Fin d)) : ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
  have hd := (hasLipschitzGrad_of_diff_lip hL.le hf_diff
    hf_lip).apply_le_add_inner_add_div_norm_sq x (x - (1 / L) • gradient f x)
  have hm := hf_min (x - (1 / L) • gradient f x)
  rw [show x - (1 / L) • gradient f x - x = -((1 / L) • gradient f x) by abel, inner_neg_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.2 hL.le), mul_pow] at hd
  have ha : -(1 / L * ‖gradient f x‖ ^ 2) + L / 2 * ((1 / L) ^ 2 * ‖gradient f x‖ ^ 2) =
      -(1 / (2 * L) * ‖gradient f x‖ ^ 2) := by field_simp [hL.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left (show 1 / (2 * L) * ‖gradient f x‖ ^ 2 ≤ f x - fStar by
    linarith) (by positivity : 0 ≤ 2 * L)
  rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L ≠ 0), one_mul] at hmul

theorem gaussianStepDensity_inv_eq {d : ℕ} {h : ℝ} (hh : 0 < h)
    (w y : EuclideanSpace ℝ (Fin d)) : (gaussianStepDensity d h y)⁻¹ =
      (4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp (‖(w + √(2 * h) • y) - w‖ ^ 2 / (4 * h)) := by
  rw [gaussianStepDensity_def, mul_inv, ← Real.rpow_neg (by positivity), neg_div, neg_neg,
    ← Real.exp_neg, neg_div, neg_neg, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
  congr 2; field_simp [hh.ne']; norm_num

theorem gaussianStepDensity_inv_le_of_ball {d : ℕ} {h : ℝ} (hh : 0 < h)
    {w_i w_j x_i : EuclideanSpace ℝ (Fin d)} {R1 R2 η : ℝ} (y : EuclideanSpace ℝ (Fin d))
    (hxi : ‖x_i - w_i‖ ≤ R1) (hw : ‖w_j - w_i‖ ≤ R2)
    (hdx : ‖(w_j + √(2 * h) • y) - x_i‖ ≤ η) : (gaussianStepDensity d h y)⁻¹ ≤
      (4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp ((η + R1 + R2) ^ 2 / (2 * h)) := by
  have h2h : 0 < √(2 * h) := Real.sqrt_pos.2 (by positivity)
  have hny : ‖y‖ ≤ (η + R1 + R2) / √(2 * h) := (le_div_iff₀' h2h).2 <| by
    rw [← show ‖√(2 * h) • y‖ = √(2 * h) * ‖y‖ from by
        rw [norm_smul, Real.norm_of_nonneg h2h.le],
      show √(2 * h) • y = ((w_j + √(2 * h) • y) - x_i) + ((x_i - w_i) + (w_i - w_j)) by abel]
    exact (norm_add_le _ _).trans ((add_le_add hdx ((norm_add_le _ _).trans
      (add_le_add hxi (norm_sub_rev w_i w_j ▸ hw)))).trans_eq (by ring))
  rw [gaussianStepDensity_def, mul_inv, ← Real.rpow_neg (by positivity), neg_div, neg_neg,
    ← Real.exp_neg, neg_div, neg_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : ‖y‖ ^ 2 ≤ ((η + R1 + R2) / √(2 * h)) ^ 2 := by nlinarith [norm_nonneg y]
  have hdiv : ((η + R1 + R2) / √(2 * h)) ^ 2 / 2 = (η + R1 + R2) ^ 2 / (4 * h) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  linarith [div_le_div_of_nonneg_left (sq_nonneg (η + R1 + R2)) (by positivity : 0 < 2 * h)
    (by linarith : 2 * h ≤ 4 * h)]

theorem norm_sub_sq_add_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x w_i w_j z : E} {R1 R2 η : ℝ} (hx : ‖x - w_i‖ ≤ R1) (hz : ‖z‖ ≤ η)
    (hw : ‖w_j - w_i‖ ≤ R2) (hηR2 : η ≤ R2) :
    ‖x + z - w_j‖ ^ 2 - ‖x - w_i‖ ^ 2 ≤ 4 * R2 * (R2 + R1) := by
  have hR1 : 0 ≤ R1 := (norm_nonneg _).trans hx
  have hv : ‖z + (w_i - w_j)‖ ≤ 2 * R2 :=
    (norm_add_le _ _).trans (by linarith [add_le_add hz (norm_sub_rev w_i w_j ▸ hw)])
  rw [show x + z - w_j = (x - w_i) + (z + (w_i - w_j)) by abel,
    show ‖(x - w_i) + (z + (w_i - w_j))‖ ^ 2 - ‖x - w_i‖ ^ 2 =
      2 * ⟪x - w_i, z + (w_i - w_j)⟫ + ‖z + (w_i - w_j)‖ ^ 2 from by rw [norm_add_sq_real]; ring]
  have hin := (real_inner_le_norm (x - w_i) (z + (w_i - w_j))).trans
    (mul_le_mul hx hv (norm_nonneg _) hR1)
  nlinarith [norm_nonneg (z + (w_i - w_j))]

theorem sq_integral_le_integral_sq_of_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : Integrable U P)
    (hU2 : Integrable (fun ω ↦ (U ω) ^ 2) P) : (∫ ω, U ω ∂P) ^ 2 ≤ ∫ ω, (U ω) ^ 2 ∂P := by
  let m : ℝ := ∫ ω, U ω ∂P
  have h0 : 0 ≤ ∫ ω, (U ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun ω ↦ U ω ^ 2 - 2 * m * U ω) P := hU2.sub (hU.const_mul (2 * m))
  rw [show (fun ω ↦ (U ω - m) ^ 2) = fun ω ↦ (U ω ^ 2 - 2 * m * U ω) + m ^ 2 from
      funext fun _ ↦ by ring,
    integral_add hsub (integrable_const _), integral_sub hU2 (hU.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  change 0 ≤ ∫ ω, U ω ^ 2 ∂P - 2 * m * m + m ^ 2 at h0; linarith

theorem integral_norm_sub_integral_sq_le {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : α → E} (hφ : Integrable φ μ)
    (hφ2 : Integrable (fun a ↦ ‖φ a‖ ^ 2) μ) :
    ∫ a, ‖φ a - ∫ b, φ b ∂μ‖ ^ 2 ∂μ ≤ ∫ a, ‖φ a‖ ^ 2 ∂μ := by
  let c : E := ∫ b, φ b ∂μ
  have hin : Integrable (fun a ↦ 2 * ⟪c, φ a⟫) μ := ((innerSL ℝ c).integrable_comp hφ).const_mul 2
  have hc : ∫ a, ⟪c, φ a⟫ ∂μ = ‖c‖ ^ 2 := by
    simpa [c, innerSL_apply_apply, real_inner_self_eq_norm_sq] using
      (innerSL ℝ c).integral_comp_comm hφ
  have hsub : Integrable (fun a ↦ ‖φ a‖ ^ 2 - 2 * ⟪c, φ a⟫) μ := hφ2.sub hin
  rw [show (fun a ↦ ‖φ a - c‖ ^ 2) = fun a ↦ (‖φ a‖ ^ 2 - 2 * ⟪c, φ a⟫) + ‖c‖ ^ 2 from
      funext fun a ↦ by rw [norm_sub_sq_real, real_inner_comm (φ a) c],
    integral_add hsub (integrable_const _), integral_sub hφ2 hin,
    integral_const_mul, integral_const, probReal_univ, one_smul, hc]
  linarith [sq_nonneg ‖c‖]

/-! ### Private Conditioning, Kernel, and Discretization Bias Helpers -/

theorem integral_comp_pastPlusSigma {d N : ℕ} {Ω α E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) {k : ℕ} {i j : Fin N} (hij : j ≠ i)
    {X : Ω → α} (hX : Measurable[pastPlusSigma x0 ξ k i] X)
    {g : α × EuclideanSpace ℝ (Fin d) → E} (hg : StronglyMeasurable g)
    (hint : Integrable (fun ω ↦ g (X ω, ξ k j ω)) P) :
    ∫ ω, g (X ω, ξ k j ω) ∂P =
      ∫ ω, ∫ y, g (X ω, y) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ∂P := by
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  exact (integral_condExp (hNoise.pastPlusSigma_le k i)).symm.trans
    (integral_congr_ae (hNoise.condExp_comp_pastPlusSigma hij hX hg hint))

theorem integral_comp_pastSigma {d N : ℕ} {Ω α E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) {k : ℕ} {i : Fin N}
    {X : Ω → α} (hX : Measurable[pastSigma x0 ξ k] X)
    {g : α × EuclideanSpace ℝ (Fin d) → E} (hg : StronglyMeasurable g)
    (hint : Integrable (fun ω ↦ g (X ω, ξ k i ω)) P) :
    ∫ ω, g (X ω, ξ k i ω) ∂P =
      ∫ ω, ∫ y, g (X ω, y) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ∂P := by
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  have hind : Indep (MeasurableSpace.comap (ξ k i) inferInstance) (pastSigma x0 ξ k) P :=
    indep_of_indep_of_le_left (hNoise.indep_noiseVec_pastSigma k) (measurable_iff_comap_le.mp <|
      (measurable_pi_apply i).comp (@Measurable.of_comap_le _ _
        (MeasurableSpace.comap (fun ω r ↦ ξ k r ω) inferInstance) inferInstance _ le_rfl))
  have hcond := condExp_comp_prodMk_ae_eq_integral_of_indep
    (hNoise.pastSigma_le k) hX (hNoise.measurable_xi k i) hind hg hint
  rw [(hNoise.hasLaw_xi k i).map_eq] at hcond
  exact (integral_condExp (hNoise.pastSigma_le k)).symm.trans (integral_congr_ae hcond)

/-- Auxiliary finiteDiffBiasVec for CEnLMC discretization error and variance analysis. -/
def finiteDiffBiasVec {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  alphaConst d η • ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η,
    ((⟪gradient f x, z⟫ - (f (x + z) - f x)) / ‖z‖ ^ 2) • z

/-- Definitional formula for `finiteDiffBiasVec`. -/
theorem finiteDiffBiasVec_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : finiteDiffBiasVec f η x =
      alphaConst d η • ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η,
        ((⟪gradient f x, z⟫ - (f (x + z) - f x)) / ‖z‖ ^ 2) • z := (rfl)

theorem measurable_finiteDiffBiasVec {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hgf : Measurable (gradient f)) (η : ℝ) :
    Measurable (finiteDiffBiasVec f η) :=
  ((((((continuous_inner (𝕜 := ℝ)).measurable.comp ((hgf.comp measurable_fst).prodMk
    measurable_snd)).sub ((hf.comp (measurable_fst.add measurable_snd)).sub
      (hf.comp measurable_fst))).div (measurable_snd.norm.pow_const 2)).smul
    measurable_snd).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Metric.closedBall 0 η))).measurable.const_smul (alphaConst d η)

theorem norm_finiteDiffBiasVec_le_half {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L) (hf_diff : Differentiable ℝ f)
    (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖finiteDiffBiasVec f η x‖ ≤ (L * η * (d : ℝ)) / 2 := by
  rw [finiteDiffBiasVec, norm_smul, Real.norm_of_nonneg (alphaConst_nonneg d η)]
  have herr : ‖∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η,
        ((⟪gradient f x, z⟫ - (f (x + z) - f x)) / ‖z‖ ^ 2) • z‖ ≤
      (L / 2 * η) * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal :=
    norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun z hz ↦
      norm_div_norm_sq_smul_le (by positivity) <| by
        have hz_le : ‖z‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        simpa using abs_inner_sub_diff_le hL hf_diff hf_lip (xj := x + z) (xi := x) (by simpa)
  calc alphaConst d η * ‖∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η,
          ((⟪gradient f x, z⟫ - (f (x + z) - f x)) / ‖z‖ ^ 2) • z‖
      ≤ (L / 2 * η) * (alphaConst d η *
          (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal) := by
        nlinarith [alphaConst_nonneg d η]
    _ = (L * η * (d : ℝ)) / 2 := by rw [alphaConst_mul_volume_closedBall hη]; ring

/-- Auxiliary pairCore for CEnLMC discretization error and variance analysis. -/
def pairCore {d : ℕ} (η : ℝ) (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xj xi : EuclideanSpace ℝ (Fin d)) (pj : ℝ) : EuclideanSpace ℝ (Fin d) :=
  if ‖xj - xi‖ ≤ η then (alphaConst d η * (c xj xi / ‖xj - xi‖ ^ 2) / pj) • (xj - xi) else 0

theorem measurable_pairCore {d : ℕ} {α : Type*} [MeasurableSpace α] {η : ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ c p.1 p.2))
    {xj xi : α → EuclideanSpace ℝ (Fin d)} {pj : α → ℝ}
    (hxj : Measurable xj) (hxi : Measurable xi) (hpj : Measurable pj) :
    Measurable (fun a ↦ pairCore η c (xj a) (xi a) (pj a)) :=
  let hdx := hxj.sub hxi
  Measurable.ite (measurableSet_le hdx.norm measurable_const)
    (((measurable_const.mul ((hc.comp (hxj.prodMk hxi)).div
      (hdx.norm.pow_const 2))).div hpj).smul hdx) measurable_const

theorem norm_pairCore_le {d : ℕ} {η M : ℝ} (hM : 0 ≤ M)
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {xj xi : EuclideanSpace ℝ (Fin d)} {pj : ℝ} (hpj : 0 < pj)
    (hc : ‖xj - xi‖ ≤ η → |c xj xi| ≤ M * ‖xj - xi‖) :
    ‖pairCore η c xj xi pj‖ ≤ if ‖xj - xi‖ ≤ η then alphaConst d η * M / pj else 0 := by
  rw [pairCore]; split_ifs with hdx
  · rw [show (alphaConst d η * (c xj xi / ‖xj - xi‖ ^ 2) / pj) • (xj - xi) =
        (alphaConst d η / pj) • ((c xj xi / ‖xj - xi‖ ^ 2) • (xj - xi)) by
          rw [smul_smul]; congr 1; ring,
      norm_smul, Real.norm_of_nonneg (div_nonneg (alphaConst_nonneg d η) hpj.le)]
    exact (mul_le_mul_of_nonneg_left (norm_div_norm_sq_smul_le hM (hc hdx))
      (div_nonneg (alphaConst_nonneg d η) hpj.le)).trans_eq (by ring)
  · simp

theorem cEnLMCExactPair_eq_ite_core {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (η R2 : ℝ)
    (x w : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ) (i j : Fin N) :
    cEnLMCExactPair f η R2 x w p i j = if ‖w j - w i‖ ≤ R2 then
      pairCore η (fun xj' xi' ↦ ⟪gradient f xi', xj' - xi'⟫) (x j) (x i) (p j) else 0 := by
  rw [cEnLMCExactPair_def, pairCore]; by_cases hdw : ‖w j - w i‖ ≤ R2 <;> simp [hdw]

theorem cEnLMCExactPair_sub_forcePair_eq_ite_core {d N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η R2 : ℝ)
    (x w : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N → ℝ) (i j : Fin N) :
    cEnLMCExactPair f η R2 x w p i j - cEnLMCForcePair f η R2 x w p i j =
      if ‖w j - w i‖ ≤ R2 then pairCore η (fun xj' xi' ↦
        ⟪gradient f xi', xj' - xi'⟫ - (f xj' - f xi')) (x j) (x i) (p j) else 0 := by
  rw [cEnLMCExactPair_def, cEnLMCForcePair_def, pairCore]
  by_cases hdw : ‖w j - w i‖ ≤ R2
  · by_cases hdx : ‖x j - x i‖ ≤ η
    · simp only [hdw, hdx, and_self, ↓reduceIte, ← sub_smul]; congr 1; ring
    · simp [hdw, hdx]
  · simp [hdw]

theorem cEnLMC_pos_succ_pastPlusSigma_measurable {d N : ℕ} {Ω : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hgf : Measurable (gradient f))
    (h η R1 R2 Mf Nstar : ℝ) (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin N) :
    Measurable[pastPlusSigma x0 ξ k i] (fun ω ↦
      cEnLMCPos f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun m r ↦ ξ m r ω) (k + 1) i) := by
  have hw := (measurable_cEnLMCDrift_succ_pastSigma hf hgf h η R1 R2 Mf Nstar x0 ξ k).mono
    (pastSigma_le_pastPlusSigma x0 ξ k i) le_rfl
  rw [show (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun m r ↦ ξ m r ω) (k + 1) i)
      = fun ω ↦ cEnLMCDrift f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun m r ↦ ξ m r ω) (k + 1) i +
        √(2 * h) • ξ k i ω from funext fun ω ↦ by simp [cEnLMCPos_succ, cEnLMCDrift_succ]]
  exact ((measurable_pi_apply i).comp hw).add
    ((measurable_xi_pastPlusSigma x0 ξ k i).const_smul √(2 * h))

theorem cEnLMCAcceptAt_succ_pastPlusSigma_measurableSet {d N : ℕ} {Ω : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (hgf : Measurable (gradient f)) (h η R1 R2 Mf Nstar : ℝ)
    (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin N) :
    MeasurableSet[pastPlusSigma x0 ξ k i] {ω |
      cEnLMCAcceptAt f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun m r ↦ ξ m r ω) (k + 1) i} := by
  have hw := (measurable_cEnLMCDrift_succ_pastSigma hf hgf h η R1 R2 Mf Nstar x0 ξ k).mono
    (pastSigma_le_pastPlusSigma x0 ξ k i) le_rfl
  have hxi := cEnLMC_pos_succ_pastPlusSigma_measurable hf hgf h η R1 R2 Mf Nstar x0 ξ k i
  have h1 : Measurable[pastPlusSigma x0 ξ k i] (fun ω ↦ √(2 * h) * ‖ξ k i ω‖) :=
    (continuous_const.mul continuous_norm).measurable.comp (measurable_xi_pastPlusSigma x0 ξ k i)
  have hN : Measurable[pastPlusSigma x0 ξ k i] (fun ω ↦ (cEnLMCNeighbors R2
      (cEnLMCDrift f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun m r ↦ ξ m r ω) (k + 1)) i : ℝ)) :=
    (measurable_from_top.comp (measurable_cEnLMCNeighbors R2 i)).comp hw
  rw [show {ω | cEnLMCAcceptAt f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun m r ↦ ξ m r ω) (k + 1) i}
      = (fun ω ↦ √(2 * h) * ‖ξ k i ω‖) ⁻¹' Set.Iic R1 ∩
        ((fun ω ↦ f (cEnLMCPos f h η R1 R2 Mf Nstar
          (fun r ↦ x0 r ω) (fun m r ↦ ξ m r ω) (k + 1) i)) ⁻¹' Set.Iic Mf ∩
        (fun ω ↦ (cEnLMCNeighbors R2 (cEnLMCDrift f h η R1 R2 Mf Nstar
          (fun r ↦ x0 r ω) (fun m r ↦ ξ m r ω) (k + 1)) i : ℝ)) ⁻¹' Set.Ici Nstar) from by
    ext ω; simp [cEnLMCAcceptAt_succ, cEnLMCAccept_iff]]
  exact (h1 measurableSet_Iic).inter
    (((hf.comp hxi) measurableSet_Iic).inter (hN measurableSet_Ici))

theorem cEnLMCNeighbors_inv_le_one {d N : ℕ} (R2 : ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : (cEnLMCNeighbors R2 w i : ℝ)⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos (cEnLMCNeighbors R2 w i) with h0 | hpos
  · simp [h0]
  · exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hpos)

theorem sum_neighbors_ind {d N : ℕ} (R2 : ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, (if ‖w j - w i‖ ≤ R2 then (1 : ℝ) else 0) =
      (cEnLMCNeighbors R2 w i : ℝ) := by rw [cEnLMCNeighbors_def, Finset.card_filter]; simp

private lemma sum_neighbors_indicator_inv_mul_le {d N : ℕ} {Ω : Type*} (R2 C : ℝ) (hC : 0 ≤ C)
    (S : Set Ω) (w : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (ω : Ω) :
    ∑ j ∈ Finset.univ.erase i, ({ω' | ω' ∈ S ∧ ‖w j - w i‖ ≤ R2}).indicator
        (fun _ ↦ (cEnLMCNeighbors R2 w i : ℝ)⁻¹ * C) ω ≤ C := by
  classical
  by_cases hω : ω ∈ S
  · have hs : ∑ j ∈ Finset.univ.erase i, ({ω' | ω' ∈ S ∧ ‖w j - w i‖ ≤ R2}).indicator
        (fun _ ↦ (cEnLMCNeighbors R2 w i : ℝ)⁻¹ * C) ω =
        ((cEnLMCNeighbors R2 w i : ℝ) * (cEnLMCNeighbors R2 w i : ℝ)⁻¹) * C := by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hω, true_and]
      rw [← sum_neighbors_ind R2 w i, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hs]; refine mul_le_of_le_one_left hC ?_
    rcases Nat.eq_zero_or_pos (cEnLMCNeighbors R2 w i) with h0 | hpos
    · simp [h0]
    · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]
  · rw [Finset.sum_eq_zero fun j _ ↦
      Set.indicator_of_notMem (fun (h' : ω ∈ S ∧ ‖w j - w i‖ ≤ R2) ↦ hω h'.1) _]; exact hC

theorem integral_stdGaussian_closedBall_inv_density {d : ℕ} {h : ℝ} (η : ℝ) (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w x : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : StronglyMeasurable g) :
    ∫ y, (if ‖(w + √(2 * h) • y) - x‖ ≤ η then
        (gaussianStepDensity d h y)⁻¹ • g (w + √(2 * h) • y) else 0)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η, g (x + z) ∂volume := by
  classical
  let g_ind := (Metric.closedBall x η).indicator g
  have hgi : (fun y ↦ if ‖(w + √(2 * h) • y) - x‖ ≤ η then
      (gaussianStepDensity d h y)⁻¹ • g (w + √(2 * h) • y) else 0) =
      fun y ↦ (gaussianStepDensity d h y)⁻¹ • g_ind (w + √(2 * h) • y) := funext fun y ↦ by
    simp [g_ind, Set.indicator_apply, Metric.mem_closedBall, dist_eq_norm]
  rw [hgi, integral_inv_gaussianStepDensity_smul hh w (hg.indicator measurableSet_closedBall),
    ← integral_add_left_eq_self g_ind x, show (fun z ↦ g_ind (x + z)) =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η).indicator (fun z ↦ g (x + z)) from
      funext fun z ↦ by
        simp only [g_ind, Set.indicator_apply]; exact if_congr (by simp [dist_eq_norm]) rfl rfl,
    integral_indicator measurableSet_closedBall]

theorem integrable_inv_gaussianStepDensity_closedBall {d : ℕ} {h : ℝ} (η : ℝ) (hh : 0 < h)
    (w x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ if ‖(w + √(2 * h) • y) - x‖ ≤ η then (gaussianStepDensity d h y)⁻¹ else 0)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hub : Integrable ((Metric.closedBall x η).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (hs := (measure_closedBall_lt_top (μ := volume)).ne))
  refine ((integrable_inv_gaussianStepDensity_smul_iff hh w
    (measurable_const.indicator measurableSet_closedBall).stronglyMeasurable).mpr hub).congr
    (ae_of_all _ fun y ↦ by simp [Set.indicator_apply, Metric.mem_closedBall, dist_eq_norm])

theorem integral_inv_gaussianStepDensity_closedBall {d : ℕ} {h : ℝ} (η : ℝ) (hh : 0 < h)
    (w x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, (if ‖(w + √(2 * h) • y) - x‖ ≤ η then (gaussianStepDensity d h y)⁻¹ else 0)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal := by
  simpa [smul_eq_mul, mul_one, setIntegral_one_eq_measureReal, measureReal_def,
    Measure.addHaar_closedBall_center] using integral_stdGaussian_closedBall_inv_density (E := ℝ)
      η hh w x (stronglyMeasurable_const (b := (1 : ℝ)))

theorem integral_stdGaussian_pairCore_eq {d : ℕ} {h : ℝ} (η : ℝ) (hh : 0 < h)
    (wj xi : EuclideanSpace ℝ (Fin d))
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Measurable (fun xj ↦ c xj xi)) :
    ∫ y, pairCore η c (wj + √(2 * h) • y) xi (gaussianStepDensity d h y)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      alphaConst d η • ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η,
        (c (xi + z) xi / ‖z‖ ^ 2) • z ∂volume := by
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun xj ↦ (alphaConst d η * (c xj xi / ‖xj - xi‖ ^ 2)) • (xj - xi)
  have hg : Measurable g := (measurable_const.mul
    (hc.div ((measurable_id.sub_const _).norm.pow_const 2))).smul (measurable_id.sub_const _)
  have heq : (fun y ↦ pairCore η c (wj + √(2 * h) • y) xi (gaussianStepDensity d h y)) =
      fun y ↦ if ‖(wj + √(2 * h) • y) - xi‖ ≤ η then
        (gaussianStepDensity d h y)⁻¹ • g (wj + √(2 * h) • y) else 0 := funext fun y ↦ by
    rw [pairCore]; by_cases hy : ‖(wj + √(2 * h) • y) - xi‖ ≤ η
    · rw [ite_eq_left hy, ite_eq_left hy]; dsimp only [g]
      rw [smul_smul, div_eq_mul_inv, mul_comm _ (gaussianStepDensity d h y)⁻¹]
    · rw [ite_eq_right hy, ite_eq_right hy]
  rw [heq, integral_stdGaussian_closedBall_inv_density η hh wj xi hg.stronglyMeasurable]
  simp only [g, add_sub_cancel_left]
  rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ (alphaConst d η * (c (xi + z) xi / ‖z‖ ^ 2)) • z)
      = fun z ↦ alphaConst d η • ((c (xi + z) xi / ‖z‖ ^ 2) • z) from
      funext fun _ ↦ (smul_smul _ _ _).symm, integral_smul]

theorem integral_stdGaussian_exactPair_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h η : ℝ} (hd : 0 < d) (hh : 0 < h) (hη : 0 < η) (wj xi : EuclideanSpace ℝ (Fin d)) :
    ∫ y, pairCore η (fun xj' xi' ↦ ⟪gradient f xi', xj' - xi'⟫)
        (wj + √(2 * h) • y) xi (gaussianStepDensity d h y)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = gradient f xi := by
  have hc : Measurable (fun xj ↦ ⟪gradient f xi, xj - xi⟫) :=
    (continuous_inner (𝕜 := ℝ)).measurable.comp
      (measurable_const.prodMk (measurable_id.sub_const _))
  rw [integral_stdGaussian_pairCore_eq η hh wj xi hc]
  simp only [add_sub_cancel_left, alphaConst_def]
  exact ProbabilityTheory.integral_closedBall_inner_smul_div_sq hd hη (gradient f xi)

theorem integral_stdGaussian_exactSubForce_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h η : ℝ} (hh : 0 < h) (hf : Measurable f) (wj xi : EuclideanSpace ℝ (Fin d)) :
    ∫ y, pairCore η (fun xj' xi' ↦ ⟪gradient f xi', xj' - xi'⟫ - (f xj' - f xi'))
        (wj + √(2 * h) • y) xi (gaussianStepDensity d h y)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = finiteDiffBiasVec f η xi := by
  have hc : Measurable (fun xj ↦ ⟪gradient f xi, xj - xi⟫ - (f xj - f xi)) :=
    ((continuous_inner (𝕜 := ℝ)).measurable.comp
      (measurable_const.prodMk (measurable_id.sub_const _))).sub (hf.sub_const _)
  simpa only [add_sub_cancel_left, finiteDiffBiasVec] using
    integral_stdGaussian_pairCore_eq (c := fun xj' xi' ↦ ⟪gradient f xi', xj' - xi'⟫ -
      (f xj' - f xi')) η hh wj xi hc

theorem norm_pairCore_le_const_of_ball {d : ℕ} {h η R1 R2 M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {w_i w_j x_i : EuclideanSpace ℝ (Fin d)} (y : EuclideanSpace ℝ (Fin d))
    (hxi : ‖x_i - w_i‖ ≤ R1) (hw : ‖w_j - w_i‖ ≤ R2)
    (hc : ‖(w_j + √(2 * h) • y) - x_i‖ ≤ η →
      |c (w_j + √(2 * h) • y) x_i| ≤ M * ‖(w_j + √(2 * h) • y) - x_i‖) :
    ‖pairCore η c (w_j + √(2 * h) • y) x_i (gaussianStepDensity d h y)‖ ≤ alphaConst d η * M *
      ((4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp ((η + R1 + R2) ^ 2 / (2 * h))) := by
  have hpair := norm_pairCore_le (c := c) (η := η) hM (gaussianStepDensity_pos hh y) hc
  split_ifs at hpair with hdx
  · rw [div_eq_mul_inv] at hpair
    exact hpair.trans (mul_le_mul_of_nonneg_left
      (gaussianStepDensity_inv_le_of_ball hh y hxi hw hdx) (mul_nonneg (alphaConst_nonneg d η) hM))
  · rw [norm_le_zero_iff.mp hpair, norm_zero]
    exact mul_nonneg (mul_nonneg (alphaConst_nonneg d η) hM) (by positivity)

theorem norm_pairCore_le_ite_inv {d : ℕ} {h η M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (wj xi y : EuclideanSpace ℝ (Fin d)) (hc : ∀ xj, ‖xj - xi‖ ≤ η → |c xj xi| ≤ M * ‖xj - xi‖) :
    ‖pairCore η c (wj + √(2 * h) • y) xi (gaussianStepDensity d h y)‖ ≤ (alphaConst d η * M) *
      (if ‖wj + √(2 * h) • y - xi‖ ≤ η then (gaussianStepDensity d h y)⁻¹ else 0) := by
  have hnp := norm_pairCore_le (η := η) hM (gaussianStepDensity_pos hh y) (hc (wj + √(2 * h) • y))
  by_cases hy : ‖wj + √(2 * h) • y - xi‖ ≤ η
  · rw [ite_eq_left hy] at hnp ⊢; exact hnp.trans_eq (by ring)
  · rw [ite_eq_right hy] at hnp ⊢; exact hnp.trans (by rw [mul_zero])

theorem integrable_stdGaussian_pairCore {d : ℕ} {h η M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (wj xi : EuclideanSpace ℝ (Fin d)) {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_meas : Measurable (fun xj ↦ c xj xi))
    (hc : ∀ xj, ‖xj - xi‖ ≤ η → |c xj xi| ≤ M * ‖xj - xi‖) :
    Integrable (fun y ↦ pairCore η c (wj + √(2 * h) • y) xi (gaussianStepDensity d h y))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  have hker : Measurable (fun y ↦ pairCore η (fun xj' _ ↦ c xj' xi) (wj + √(2 * h) • y) xi
      (gaussianStepDensity d h y)) :=
    measurable_pairCore (η := η) (c := fun xj' _ ↦ c xj' xi) (hc_meas.comp measurable_fst)
      ((measurable_const (a := wj)).add (measurable_id.const_smul √(2 * h)))
      (measurable_const (a := xi)) (measurable_gaussianStepDensity d h)
  ((integrable_inv_gaussianStepDensity_closedBall η hh wj xi).const_mul
    (alphaConst d η * M)).mono' hker.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa using norm_pairCore_le_ite_inv hh hM wj xi y hc)

theorem integral_stdGaussian_norm_pairCore_le {d : ℕ} {h η M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (wj xi : EuclideanSpace ℝ (Fin d)) {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_meas : Measurable (fun xj ↦ c xj xi))
    (hc : ∀ xj, ‖xj - xi‖ ≤ η → |c xj xi| ≤ M * ‖xj - xi‖) :
    ∫ y, ‖pairCore η c (wj + √(2 * h) • y) xi (gaussianStepDensity d h y)‖
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      alphaConst d η * M * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η)).toReal :=
  (integral_mono (integrable_stdGaussian_pairCore hh hM wj xi hc_meas hc).norm
    ((integrable_inv_gaussianStepDensity_closedBall η hh wj xi).const_mul _)
    (norm_pairCore_le_ite_inv hh hM wj xi · hc)).trans_eq <| by
    rw [integral_const_mul, integral_inv_gaussianStepDensity_closedBall η hh wj xi]


/-! ### Conditional Discretization Bias and Fluctuation Decomposition -/

/-- Conditional discretization bias `𝔼[G^m_i - F^m_i | w^m, x^m_i]` on `Ω^m_i`, else `0`. -/
def cEnLMCDiscBias {d N : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h η R1 R2 Mf Nstar : ℝ) (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (i : Fin N) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  @ite _ (cEnLMCAcceptAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i)
    (Classical.propDecidable _)
    (finiteDiffBiasVec f η
      (cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i)) 0

/-- Definitional formula for `cEnLMCDiscBias`. -/
theorem cEnLMCDiscBias_def {d N : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h η R1 R2 Mf Nstar : ℝ) (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (i : Fin N) (ω : Ω) :
    cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ m i ω =
      let x := cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i
      @ite _ (cEnLMCAcceptAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i)
        (Classical.propDecidable _)
        (alphaConst d η • ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η,
          ((⟪gradient f x, z⟫ - (f (x + z) - f x)) / ‖z‖ ^ 2) • z) 0 := (rfl)

@[simp] theorem cEnLMCDiscBias_zero {d N : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h η R1 R2 Mf Nstar : ℝ) (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin N) (ω : Ω) :
    cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ 0 i ω = 0 := ite_eq_right (by simp)

theorem cEnLMCDiscBias_of_accept {d N : ℕ} {Ω : Type*} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h η R1 R2 Mf Nstar : ℝ} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {m : ℕ} {i : Fin N} {ω : Ω}
    (hacc : cEnLMCAcceptAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) :
    cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ m i ω =
      let x := cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i
      alphaConst d η • ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) η,
        ((⟪gradient f x, z⟫ - (f (x + z) - f x)) / ‖z‖ ^ 2) • z := ite_eq_left hacc

theorem cEnLMCDiscBias_of_not_accept {d N : ℕ} {Ω : Type*} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h η R1 R2 Mf Nstar : ℝ} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {m : ℕ} {i : Fin N} {ω : Ω}
    (hacc : ¬ cEnLMCAcceptAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) :
    cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ m i ω = 0 := ite_eq_right hacc

theorem measurable_cEnLMCDiscBias {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hgf : Measurable (gradient f))
    (h η R1 R2 Mf Nstar : ℝ) {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ j, Measurable (x0 j)) {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ k j, Measurable (ξ k j)) (m : ℕ) (i : Fin N) :
    Measurable (cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ m i) := by
  cases m with
  | zero =>
    rw [show cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ 0 i = fun _ ↦ 0 from
      funext (cEnLMCDiscBias_zero f h η R1 R2 Mf Nstar x0 ξ i)]
    exact measurable_const
  | succ k =>
    classical
    have hacc := pastPlusSigma_le hx0 hξ k i _
      (cEnLMCAcceptAt_succ_pastPlusSigma_measurableSet hf hgf h η R1 R2 Mf Nstar x0 ξ k i)
    have hpos := (measurable_pi_apply i).comp
      (measurable_cEnLMCPos hf hgf h η R1 R2 Mf Nstar hx0 hξ (k + 1))
    rw [show cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ (k + 1) i =
        {ω | cEnLMCAcceptAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
          (fun r j ↦ ξ r j ω) (k + 1) i}.indicator (fun ω ↦ finiteDiffBiasVec f η
            (cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i)) from
      funext fun ω ↦ by
        rw [Set.indicator_apply]; split_ifs with hω
        · exact cEnLMCDiscBias_of_accept hω
        · exact cEnLMCDiscBias_of_not_accept hω]
    exact ((measurable_finiteDiffBiasVec hf hgf η).comp hpos).indicator hacc

/-- Sharp pointwise bound `‖cEnLMCDiscBias ... m i ω‖ ≤ L * η * d / 2`. -/
theorem norm_cEnLMCDiscBias_le_half {d N : ℕ} {Ω : Type*} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h η R1 R2 Mf Nstar L : ℝ} (hη : 0 < η) {hL : 0 ≤ L} (hf_diff : Differentiable ℝ f)
    (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f)) (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (i : Fin N) (ω : Ω) :
    ‖cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ m i ω‖ ≤ (L * η * (d : ℝ)) / 2 := by
  by_cases hacc : cEnLMCAcceptAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i
  · rw [cEnLMCDiscBias_of_accept hacc]; exact norm_finiteDiffBiasVec_le_half hη hL hf_diff hf_lip _
  · rw [cEnLMCDiscBias_of_not_accept hacc, norm_zero]; positivity

/-- Pointwise bound `‖cEnLMCDiscBias ... m i ω‖ ≤ L * η * d`. -/
theorem norm_cEnLMCDiscBias_le {d N : ℕ} {Ω : Type*} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h η R1 R2 Mf Nstar L : ℝ} (hη : 0 < η) {hL : 0 ≤ L} (hf_diff : Differentiable ℝ f)
    (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f)) (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (i : Fin N) (ω : Ω) :
    ‖cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ m i ω‖ ≤ L * η * (d : ℝ) :=
  (norm_cEnLMCDiscBias_le_half hη hf_diff hf_lip x0 ξ m i ω).trans (half_le_self (by positivity))

/-- Zero-mean fluctuation part `E^m_i - cEnLMCDiscBias` of the CEnLMC gradient error. -/
def cEnLMCFluctAt {d N : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h η R1 R2 Mf Nstar : ℝ) (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (i : Fin N) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  cEnLMCErrorAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
    cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ m i ω

/-- Definitional formula for `cEnLMCFluctAt`. -/
theorem cEnLMCFluctAt_def {d N : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h η R1 R2 Mf Nstar : ℝ) (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (i : Fin N) (ω : Ω) :
    cEnLMCFluctAt f h η R1 R2 Mf Nstar x0 ξ m i ω =
      cEnLMCErrorAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ m i ω := (rfl)

@[simp] theorem cEnLMCFluctAt_zero {d N : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h η R1 R2 Mf Nstar : ℝ) (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin N) (ω : Ω) :
    cEnLMCFluctAt f h η R1 R2 Mf Nstar x0 ξ 0 i ω = 0 := by
  rw [cEnLMCFluctAt_def, cEnLMCErrorAt_zero, cEnLMCDiscBias_zero, sub_self]

theorem measurable_cEnLMCFluctAt {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hgf : Measurable (gradient f))
    (h η R1 R2 Mf Nstar : ℝ) {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ j, Measurable (x0 j)) {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ k j, Measurable (ξ k j)) (m : ℕ) (i : Fin N) :
    Measurable (cEnLMCFluctAt f h η R1 R2 Mf Nstar x0 ξ m i) :=
  (measurable_cEnLMCErrorAt hf hgf h η R1 R2 Mf Nstar hx0 hξ m i).sub
    (measurable_cEnLMCDiscBias hf hgf h η R1 R2 Mf Nstar hx0 hξ m i)

/-- Decomposition of the CEnLMC force error into conditional discretization bias and fluctuation. -/
theorem cEnLMCErrorAt_eq_discBias_add_fluctAt {d N : ℕ} {Ω : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (h η R1 R2 Mf Nstar : ℝ)
    (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (i : Fin N) (ω : Ω) :
    cEnLMCErrorAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i =
      cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ m i ω +
        cEnLMCFluctAt f h η R1 R2 Mf Nstar x0 ξ m i ω := by rw [cEnLMCFluctAt_def]; abel

/-! ### Lemma 5.1: Discretization Error and Neighbor-Refined Variance Bounds -/

theorem cEnLMCPos_succ_eq {d N : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h η R1 R2 Mf Nstar : ℝ) (x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (j : Fin N) (ω : Ω) :
    cEnLMCPos f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1) j =
      cEnLMCDrift f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1) j +
        √(2 * h) • ξ k j ω := by simp [cEnLMCPos_succ, cEnLMCDrift_succ]

theorem acceptAt_succ_props {d N : ℕ} {Ω : Type*} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {h η R1 R2 Mf Nstar : ℝ} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ} {i : Fin N} {ω : Ω}
    (hacc : cEnLMCAcceptAt f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1) i) :
    ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1) i -
        cEnLMCDrift f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1) i‖ ≤ R1 ∧
      f (cEnLMCPos f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1) i) ≤ Mf ∧
      Nstar ≤ (cEnLMCNeighbors R2 (cEnLMCDrift f h η R1 R2 Mf Nstar
        (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1)) i : ℝ) := by
  rcases (cEnLMCAccept_iff _ _ _ _ _ _ _ _ _ _).mp
    ((cEnLMCAcceptAt_succ _ _ _ _ _ _ _ _ _ _ _).mp hacc) with ⟨h1, h2, h3⟩
  refine ⟨?_, h2, h3⟩
  rwa [cEnLMCPos_succ_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem inv_neighbors_smul_sum_const {d N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R2 Nstar : ℝ} (hN : 0 < Nstar)
    {w : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N}
    (hw : Nstar ≤ (cEnLMCNeighbors R2 w i : ℝ)) (v : E) :
    (cEnLMCNeighbors R2 w i : ℝ)⁻¹ •
      ∑ j ∈ Finset.univ.erase i, (if ‖w j - w i‖ ≤ R2 then v else 0) = v := by
  rw [show (∑ j ∈ Finset.univ.erase i, if ‖w j - w i‖ ≤ R2 then v else 0) =
      (∑ j ∈ Finset.univ.erase i, if ‖w j - w i‖ ≤ R2 then (1 : ℝ) else 0) • v from by
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp,
    sum_neighbors_ind, smul_smul, inv_mul_cancel₀ (hN.trans_le hw).ne', one_smul]

theorem integral_pastPlusSigma_pair_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (k : ℕ) {i j : Fin N} (hij : j ≠ i)
    {w : Ω → Fin N → EuclideanSpace ℝ (Fin d)} (hw : Measurable[pastPlusSigma x0 ξ k i] w)
    {xi : Ω → EuclideanSpace ℝ (Fin d)} (hxi : Measurable[pastPlusSigma x0 ξ k i] xi)
    {S : Set Ω} (hS : MeasurableSet[pastPlusSigma x0 ξ k i] S)
    {coeff : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} (hcoeff : Measurable coeff)
    (hcoeff_nn : ∀ w', 0 ≤ coeff w')
    {core : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hcore : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
      core q.1 q.2.1 q.2.2)) (R2 h : ℝ)
    (bound : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hcore_le : ∀ ω ∈ S, ‖w ω j - w ω i‖ ≤ R2 →
      ∫ y, core (w ω j + √(2 * h) • y) (xi ω) (gaussianStepDensity d h y)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ bound (w ω) (xi ω))
    (hcore_nn : ∀ xj' xi' pj', 0 ≤ core xj' xi' pj')
    (hint_lhs : Integrable (fun ω ↦ ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator (fun ω' ↦
      coeff (w ω') * core (w ω' j + √(2 * h) • ξ k j ω') (xi ω')
        (gaussianStepDensity d h (ξ k j ω'))) ω) P)
    (hint_rhs : Integrable (fun ω ↦ ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator
      (fun ω' ↦ coeff (w ω') * bound (w ω') (xi ω')) ω) P) :
    ∫ ω, ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator (fun ω' ↦ coeff (w ω') *
        core (w ω' j + √(2 * h) • ξ k j ω') (xi ω') (gaussianStepDensity d h (ξ k j ω'))) ω ∂P ≤
      ∫ ω, ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator
        (fun ω' ↦ coeff (w ω') * bound (w ω') (xi ω')) ω ∂P := by
  classical
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  let Q := (((Fin N → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) × Bool) ×
    EuclideanSpace ℝ (Fin d)
  let B : Ω → ((Fin N → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) × Bool :=
    fun ω ↦ ((w ω, xi ω), if ω ∈ S then true else false)
  have hB : Measurable[pastPlusSigma x0 ξ k i] B :=
    (hw.prodMk hxi).prodMk (Measurable.ite hS measurable_const measurable_const)
  let Q_set : Set Q := {q | q.1.2 = true ∧ ‖q.1.1.1 j - q.1.1.1 i‖ ≤ R2}
  let g : Q → ℝ := Q_set.indicator fun q ↦
    coeff q.1.1.1 * core (q.1.1.1 j + √(2 * h) • q.2) q.1.1.2 (gaussianStepDensity d h q.2)
  have hg : StronglyMeasurable g := by
    have hw' : Measurable (fun q : Q ↦ q.1.1.1) := measurable_fst.fst.fst
    exact (((hcoeff.comp hw').mul (hcore.comp ((((measurable_pi_apply j).comp hw').add
      (measurable_snd.const_smul √(2 * h))).prodMk (measurable_fst.fst.snd.prodMk
        ((measurable_gaussianStepDensity d h).comp measurable_snd))))).indicator
      (((measurableSet_singleton true).preimage (measurable_fst.snd : Measurable
        (fun q : Q ↦ q.1.2))).inter (measurableSet_le (((measurable_pi_apply j).comp hw').sub
          ((measurable_pi_apply i).comp hw')).norm measurable_const))).stronglyMeasurable
  have hg_eq : ∀ ω, g (B ω, ξ k j ω) =
      ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator (fun ω' ↦ coeff (w ω') *
        core (w ω' j + √(2 * h) • ξ k j ω') (xi ω') (gaussianStepDensity d h (ξ k j ω'))) ω :=
    fun ω ↦ by dsimp only [g, Q_set, B]; by_cases hω : ω ∈ S <;>
      by_cases hdw : ‖w ω j - w ω i‖ ≤ R2 <;> simp [hω, hdw]
  rw [← integral_congr_ae (ae_of_all _ hg_eq), integral_comp_pastPlusSigma hNoise hij hB hg
    (hint_lhs.congr (ae_of_all _ fun ω ↦ (hg_eq ω).symm))]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ integral_nonneg fun y ↦
    Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (hcoeff_nn _) (hcore_nn _ _ _)) (B ω, y))
    hint_rhs (ae_of_all _ fun ω ↦ ?_)
  dsimp only; by_cases hc : ω ∈ S ∧ ‖w ω j - w ω i‖ ≤ R2
  · rw [show (fun y ↦ g (B ω, y)) = fun y ↦ coeff (w ω) *
        core (w ω j + √(2 * h) • y) (xi ω) (gaussianStepDensity d h y) from funext fun y ↦ by
        dsimp only [g, Q_set, B]; rw [Set.indicator_of_mem]; simp [hc.1, hc.2],
      Set.indicator_of_mem hc, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hcore_le ω hc.1 hc.2) (hcoeff_nn _)
  · rw [show (fun y ↦ g (B ω, y)) = fun _ ↦ 0 from funext fun y ↦ by
        dsimp only [g, Q_set, B]; rw [Set.indicator_of_notMem]
        rintro ⟨h1, h2⟩; apply hc; refine ⟨?_, h2⟩; by_contra hnot; simp [hnot] at h1,
      Set.indicator_of_notMem hc, integral_zero]

theorem integrable_indicator_inv_neighbors_of_bound {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (R2 h : ℝ) (i j : Fin N) {S : Set Ω} (hS : MeasurableSet S)
    {w : Ω → Fin N → EuclideanSpace ℝ (Fin d)} (hw : Measurable w)
    {xi ξkj : Ω → EuclideanSpace ℝ (Fin d)} (hxi : Measurable xi) (hξkj : Measurable ξkj)
    {coeff : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} (hcoeff : Measurable coeff)
    {core : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hcore : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
      core q.1 q.2.1 q.2.2)) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ ω ∈ S, ‖w ω j - w ω i‖ ≤ R2 →
      ‖coeff (w ω) *
        core (w ω j + √(2 * h) • ξkj ω) (xi ω) (gaussianStepDensity d h (ξkj ω))‖ ≤ C) :
    Integrable (fun ω ↦ ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator (fun ω' ↦ coeff (w ω') *
      core (w ω' j + √(2 * h) • ξkj ω') (xi ω') (gaussianStepDensity d h (ξkj ω'))) ω) P :=
  Integrable.of_bound ((((hcoeff.comp hw).mul (hcore.comp ((((measurable_pi_apply j).comp hw).add
    (hξkj.const_smul √(2 * h))).prodMk (hxi.prodMk ((measurable_gaussianStepDensity d h).comp
      hξkj))))).indicator (hS.inter (measurableSet_le (((measurable_pi_apply j).comp hw).sub
        ((measurable_pi_apply i).comp hw)).norm measurable_const))).aestronglyMeasurable) C
    (ae_of_all _ fun ω ↦ by
      by_cases hc : ω ∈ S ∧ ‖w ω j - w ω i‖ ≤ R2
      · rw [Set.indicator_of_mem hc]; exact hb ω hc.1 hc.2
      · rw [Set.indicator_of_notMem hc, norm_zero]; exact hC)

theorem cEnLMC_discError_integrable_and_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf Nstar L : ℝ}
    (hh : 0 < h) (hη : 0 < η) {hL : 0 ≤ L} (hf_diff : Differentiable ℝ f)
    (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f))
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ ‖cEnLMCExactForceAt f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        cEnLMCForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖) P ∧
      ∫ ω, ‖cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        cEnLMCForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ ∂P ≤
        (L * η * (d : ℝ)) / 2 := by
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  cases m with
  | zero =>
    simp only [cEnLMCExactForceAt_zero, cEnLMCForceAt_zero, sub_self, norm_zero, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩
  | succ k =>
    classical
    let x := fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1)
    let w := fun ω ↦ cEnLMCDrift f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1)
    let p := fun ω ↦ cEnLMCDens f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1)
    let S : Set Ω := {ω | cEnLMCAcceptAt f h η R1 R2 Mf Nstar
      (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1) i}
    let c_sf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun xj' xi' ↦ ⟪gradient f xi', xj' - xi'⟫ - (f xj' - f xi')
    have hf_meas := hf_diff.continuous.measurable
    have hgf_meas := hf_lip.continuous.measurable
    have hc_sf : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        c_sf q.1 q.2) := ((continuous_inner (𝕜 := ℝ)).measurable.comp
      ((hgf_meas.comp measurable_snd).prodMk (measurable_fst.sub measurable_snd))).sub
      ((hf_meas.comp measurable_fst).sub (hf_meas.comp measurable_snd))
    have hm1 := hNoise.pastPlusSigma_le k i
    have hw_m1 := (measurable_cEnLMCDrift_succ_pastSigma hf_meas hgf_meas h η R1 R2 Mf Nstar
      x0 ξ k).mono (pastSigma_le_pastPlusSigma x0 ξ k i) le_rfl
    have hxi_m1 := cEnLMC_pos_succ_pastPlusSigma_measurable hf_meas hgf_meas
      h η R1 R2 Mf Nstar x0 ξ k i
    have hS_m1 := cEnLMCAcceptAt_succ_pastPlusSigma_measurableSet hf_meas hgf_meas
      h η R1 R2 Mf Nstar x0 ξ k i
    let coeff : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun w' ↦ (cEnLMCNeighbors R2 w' i : ℝ)⁻¹
    have hcoeff_meas : Measurable coeff := by
      simpa only [Function.comp_def] using
        measurable_inv.comp (measurable_from_top.comp (measurable_cEnLMCNeighbors R2 i))
    let core : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
      fun xj xi pj ↦ ‖pairCore η c_sf xj xi pj‖
    have hcore_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ ↦
        core q.1 q.2.1 q.2.2) :=
      (measurable_pairCore hc_sf measurable_fst measurable_snd.fst measurable_snd.snd).norm
    let term : Fin N → Ω → ℝ := fun j ω ↦
      ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator (fun ω' ↦ coeff (w ω') *
        core (w ω' j + √(2 * h) • ξ k j ω') (x ω' i) (gaussianStepDensity d h (ξ k j ω'))) ω
    have hpt_le : ∀ ω, ‖cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω)
          (fun r s ↦ ξ r s ω) (k + 1) i - cEnLMCForceAt f h η R1 R2 Mf Nstar
          (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω) (k + 1) i‖ ≤
        ∑ j ∈ Finset.univ.erase i, term j ω := fun ω ↦ by
      rw [cEnLMCExactForceAt_succ, cEnLMCForceAt_succ]
      by_cases hω : ω ∈ S
      · have hacc' : cEnLMCAccept f h R1 R2 Mf Nstar (x ω) (w ω) (ξ k · ω) i := by
          simpa only [S, Set.mem_ofPred_eq, cEnLMCAcceptAt_succ] using hω
        rw [cEnLMCExactForce_of_accept hacc', cEnLMCForce_of_accept hacc', ← smul_sub,
          ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
        simp_rw [cEnLMCExactPair_sub_forcePair_eq_ite_core]
        have hs : ‖∑ j ∈ Finset.univ.erase i, (if ‖w ω j - w ω i‖ ≤ R2 then
              pairCore η c_sf (x ω j) (x ω i) (p ω j) else 0)‖ ≤
            ∑ j ∈ Finset.univ.erase i, if ‖w ω j - w ω i‖ ≤ R2 then
              ‖pairCore η c_sf (x ω j) (x ω i) (p ω j)‖ else 0 :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp)
        refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [term, coeff, core, x, w, p]
        rw [Set.indicator_apply, ← cEnLMCPos_succ_eq, cEnLMCDens_succ]; simp [hω]
      · have hacc' : ¬ cEnLMCAccept f h R1 R2 Mf Nstar (x ω) (w ω) (ξ k · ω) i := by
          simpa only [S, Set.mem_ofPred_eq, cEnLMCAcceptAt_succ] using hω
        rw [cEnLMCExactForce_of_not_accept hacc', cEnLMCForce_of_not_accept hacc',
          sub_self, norm_zero]
        exact Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg
          (fun _ _ ↦ mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (norm_nonneg _)) _
    let C_d : ℝ := alphaConst d η * (L / 2 * η) *
      ((4 * Real.pi * h) ^ ((d : ℝ) / 2) * Real.exp ((η + R1 + R2) ^ 2 / (2 * h)))
    have hterm_int : ∀ j : Fin N, Integrable (term j) P := fun j ↦
      integrable_indicator_inv_neighbors_of_bound R2 h i j (hm1 S hS_m1) (hw_m1.mono hm1 le_rfl)
        (hxi_m1.mono hm1 le_rfl) (hNoise.measurable_xi k j) hcoeff_meas hcore_meas
        (C := C_d) (mul_nonneg (mul_nonneg (alphaConst_nonneg d η) (by positivity)) (by positivity))
        fun ω hω hdw ↦ by
          dsimp only [coeff, core]; rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2
            (Nat.cast_nonneg _)) (norm_nonneg _))]
          exact (mul_le_mul (cEnLMCNeighbors_inv_le_one R2 (w ω) i)
            (norm_pairCore_le_const_of_ball hh (by positivity) (ξ k j ω) (acceptAt_succ_props hω).1
              hdw fun hdx ↦ abs_inner_sub_diff_le hL hf_diff hf_lip hdx)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hdiff_int : Integrable (fun ω ↦ ‖cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω)
        (fun r s ↦ ξ r s ω) (k + 1) i - cEnLMCForceAt f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω)
        (fun r s ↦ ξ r s ω) (k + 1) i‖) P := (integrable_finsetSum _ fun j _ ↦ hterm_int j).mono'
      ((((measurable_pi_apply i).comp (measurable_cEnLMCExactForceAt hf_meas hgf_meas h η R1 R2 Mf
        Nstar hNoise.measurable_x0 hNoise.measurable_xi (k + 1))).sub ((measurable_pi_apply i).comp
          (measurable_cEnLMCForceAt hf_meas hgf_meas h η R1 R2 Mf Nstar hNoise.measurable_x0
            hNoise.measurable_xi (k + 1)))).norm.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_le ω)
    let rhs_term : Fin N → Ω → ℝ := fun j ω ↦ ({ω' | ω' ∈ S ∧ ‖w ω' j - w ω' i‖ ≤ R2}).indicator
      (fun ω' ↦ coeff (w ω') * ((L * η * (d : ℝ)) / 2)) ω
    have hrhs_int : ∀ j : Fin N, Integrable (rhs_term j) P := fun j ↦
      integrable_indicator_inv_neighbors_of_bound R2 h i j (hm1 S hS_m1) (hw_m1.mono hm1 le_rfl)
        (hxi_m1.mono hm1 le_rfl) (hNoise.measurable_xi k j) hcoeff_meas
        (core := fun _ _ _ ↦ (L * η * (d : ℝ)) / 2) measurable_const (C := (L * η * (d : ℝ)) / 2)
        (by positivity) fun ω _ _ ↦ by
          dsimp only [coeff]; rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (by positivity) (cEnLMCNeighbors_inv_le_one R2 (w ω) i)
    refine ⟨hdiff_int, ?_⟩
    calc ∫ ω, ‖cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω)
              (k + 1) i - cEnLMCForceAt f h η R1 R2 Mf Nstar (fun r ↦ x0 r ω) (fun r s ↦ ξ r s ω)
              (k + 1) i‖ ∂P
        ≤ ∫ ω, ∑ j ∈ Finset.univ.erase i, term j ω ∂P :=
          integral_mono hdiff_int (integrable_finsetSum _ fun j _ ↦ hterm_int j) hpt_le
      _ = ∑ j ∈ Finset.univ.erase i, ∫ ω, term j ω ∂P :=
          integral_finsetSum _ fun j _ ↦ hterm_int j
      _ ≤ ∑ j ∈ Finset.univ.erase i, ∫ ω, rhs_term j ω ∂P :=
          Finset.sum_le_sum fun j hj ↦ integral_pastPlusSigma_pair_le hNoise k
            (Finset.mem_erase.mp hj).1 hw_m1 hxi_m1 hS_m1 hcoeff_meas
            (fun w' ↦ inv_nonneg.2 (Nat.cast_nonneg _)) hcore_meas R2 h
            (fun _ _ ↦ (L * η * (d : ℝ)) / 2) (fun ω _ _ ↦
              (integral_stdGaussian_norm_pairCore_le (M := L / 2 * η) hh (by positivity)
                (w ω j) (x ω i) (hc_sf.comp (measurable_id.prodMk measurable_const))
                (fun xj hdx ↦ abs_inner_sub_diff_le hL hf_diff hf_lip hdx)).trans_eq <| by
                rw [mul_assoc, mul_comm (L / 2 * η), ← mul_assoc,
                  alphaConst_mul_volume_closedBall hη]; ring)
            (fun _ _ _ ↦ norm_nonneg _) (hterm_int j) (hrhs_int j)
      _ = ∫ ω, ∑ j ∈ Finset.univ.erase i, rhs_term j ω ∂P :=
          (integral_finsetSum _ fun j _ ↦ hrhs_int j).symm
      _ ≤ ∫ ω, ((L * η * (d : ℝ)) / 2) ∂P :=
          integral_mono (integrable_finsetSum _ fun j _ ↦ hrhs_int j) (integrable_const _)
            fun ω ↦ sum_neighbors_indicator_inv_mul_le R2 ((L * η * (d : ℝ)) / 2)
              (by positivity) S (w ω) i ω
      _ = (L * η * (d : ℝ)) / 2 := by simp

/-- Discretization error bound: `𝔼‖G^m_i - F^m_i‖ ≤ (L * η * d) / 2` for all `m` and `i`. -/
theorem cEnLMC_discError_integral_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf Nstar L : ℝ}
    (hh : 0 < h) (hη : 0 < η) {hL : 0 ≤ L} (hf_diff : Differentiable ℝ f)
    (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f))
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    ∫ ω, ‖cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        cEnLMCForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ ∂P ≤
      (L * η * (d : ℝ)) / 2 :=
  (cEnLMC_discError_integrable_and_le hh hη hf_diff hf_lip hNoise m i).2


end

end Papers.arxiv_2102_04279
