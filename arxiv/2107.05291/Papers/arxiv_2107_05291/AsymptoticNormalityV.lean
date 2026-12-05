module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2107_05291.AsymptoticPerturbation

import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Asymptotic Normality of the SGN Iterate Estimator `V̂_n` (`\eqref{eq:anVn}`)

Multivariate martingale central limit theorem and matrix Slutsky transfer proving `\eqref{eq:anVn}`
in Theorem `theo:anVn` of *A stochastic Gauss-Newton algorithm for regularized semi-discrete optimal
transport* (`arXiv:2107.05291`):

1. **Conditional noise covariance (`noiseCov`)**: for any `k : ℕ`, the `ℱ k`-conditional
   covariance of `sgnAsympNoise ... k` equals
   `G_ε(V̂_k) - ∇ H_ε(V̂_k) ∇ H_ε(V̂_k)ᵀ`, which is continuous in `V̂_k` and converges a.s. to
   `G_* = G_ε(v*)`.
2. **Clean martingale CLT (`tendstoInDistribution_sqrt_mul_neg_Qclean`)**: under `α = 0`,
   `0 < β < 1/2`, `0 < γ`, `0 < orthLambdaMin G_*`, `1/2 < orthLambdaMin Γ_*`, and
   `V₀ ∈ L¹(μProb)`, `-√n Q_n^{clean} → N(0, (2 Γ_* - P_J)^-)` in distribution via
   `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_multivariate`.
3. **Iterate asymptotic normality (`tendstoInDistribution_sqrt_mul_sgnV_sub`)**: combining
   `sgnAsympU_eq_pMat_sub_Qfull_sub_DeltaVec`, `tendsto_sqrt_mul_pMat_sgnAsympU_one_zero`,
   `tendsto_measureReal_sqrt_mul_Qfull_sub_Qclean_zero`,
   `ae_tendsto_sqrt_mul_sgnAsympDeltaVec_zero`, additive Slutsky, and matrix Slutsky
   (`ProbabilityTheory.tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae`) yields
   `√n (V̂_n - v*) → N(0, Σ_ε(v*))` in distribution.

## Source correspondence

* Section 3.3 (`theo:anVn`, `\eqref{eq:anVn}`) and Section 6.3 (`subsec:an-conv-proof`,
  `\eqref{eq:prclt4}`, `\eqref{eq:prclt5}`) of `arXiv:2107.05291`.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Matrix Algebra, Noise Covariance, and Polarization Sum -/

section Helpers

private lemma cfc_sqrt_pinv_mul_self_mul_cfc_sqrt_pinv {J : ℕ} (hJ2 : 2 ≤ J)
    {G : Matrix (Fin J) (Fin J) ℝ} (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0)
    (hGpos : 0 < orthLambdaMin G) :
    CFC.sqrt G.covariancePseudoInverse * G * CFC.sqrt G.covariancePseudoInverse = projJ J := by
  set A := G.covariancePseudoInverse
  set S := CFC.sqrt A
  have hA_psd : A.PosSemidef := posSemidef_covariancePseudoInverse G
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA_psd.nonneg
  have hScomm : S * G = G * S := by
    have hsqrt : S = cfc Real.sqrt A := by
      simp only [S]
      rw [CFC.sqrt_eq_real_sqrt (a := A) (ha := hA_psd.nonneg), cfcₙ_eq_cfc]
    rw [hsqrt]
    exact hA_psd.isHermitian.cfc_mul_eq_mul_cfc hA_psd.isHermitian
      (commute_covariancePseudoInverse G).symm.eq Real.sqrt
  calc S * G * S = G * S * S := by rw [hScomm]
    _ = G * (S * S) := Matrix.mul_assoc G S S
    _ = G * A := by rw [hSS]
    _ = projJ J := mul_covariancePseudoInverse_eq_projJ_of_pos hJ2 hG hGv hGpos

private lemma pMat_sum_Icc_entry_tendsto {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ}
    (hΓ : Γ.IsHermitian) (hΓv : Γ.mulVec (vJ J).ofLp = 0) (hΓ_gt : 1 / 2 < orthLambdaMin Γ)
    (a b : Fin J) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        ((n : ℝ) / (k : ℝ) ^ 2) * (pMat Γ k n * pMat Γ k n) a b)
      atTop (𝓝 ((2 • Γ - projJ J).covariancePseudoInverse a b)) := by
  have hΓpos : 0 < orthLambdaMin Γ := lt_trans (by norm_num) hΓ_gt
  set D := (2 • Γ - projJ J).covariancePseudoInverse
  have hD_herm : D.IsHermitian := (posSemidef_covariancePseudoInverse (2 • Γ - projJ J)).isHermitian
  have hD_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hD_herm
  let ea : EuclideanSpace ℝ (Fin J) := EuclideanSpace.single a (1 : ℝ)
  let eb : EuclideanSpace ℝ (Fin J) := EuclideanSpace.single b (1 : ℝ)
  have helem : ∀ M : Matrix (Fin J) (Fin J) ℝ, ⟪ea, M.toEuclideanLin eb⟫_ℝ = M a b := fun M ↦ by
    simp [ea, eb, EuclideanSpace.inner_single_left, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hp_pol : ∀ k n : ℕ,
      (pMat Γ k n * pMat Γ k n) a b =
        (‖(pMat Γ k n).toEuclideanLin (ea + eb)‖ ^ 2 -
          ‖(pMat Γ k n).toEuclideanLin (ea - eb)‖ ^ 2) / 4 := fun k n ↦ by
    have hP_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (pMat_isHermitian Γ k n)
    have hmul : (pMat Γ k n * pMat Γ k n) a b =
        ⟪(pMat Γ k n).toEuclideanLin ea, (pMat Γ k n).toEuclideanLin eb⟫_ℝ := by
      rw [← helem (pMat Γ k n * pMat Γ k n)]
      have hcomp : (pMat Γ k n * pMat Γ k n).toEuclideanLin eb =
          (pMat Γ k n).toEuclideanLin ((pMat Γ k n).toEuclideanLin eb) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      rw [hcomp, ← hP_sym ea ((pMat Γ k n).toEuclideanLin eb)]
    rw [hmul, map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]
    ring
  have hD_pol :
      D a b =
        (⟪ea + eb, D.toEuclideanLin (ea + eb)⟫_ℝ -
          ⟪ea - eb, D.toEuclideanLin (ea - eb)⟫_ℝ) / 4 := by
    rw [← helem D]
    have h1 : ⟪ea + eb, D.toEuclideanLin (ea + eb)⟫_ℝ =
        ⟪ea, D.toEuclideanLin ea⟫_ℝ + ⟪eb, D.toEuclideanLin eb⟫_ℝ +
          2 * ⟪ea, D.toEuclideanLin eb⟫_ℝ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, ← hD_sym eb ea,
        real_inner_comm (D.toEuclideanLin eb) ea]
      ring
    have h2 : ⟪ea - eb, D.toEuclideanLin (ea - eb)⟫_ℝ =
        ⟪ea, D.toEuclideanLin ea⟫_ℝ + ⟪eb, D.toEuclideanLin eb⟫_ℝ -
          2 * ⟪ea, D.toEuclideanLin eb⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hD_sym eb ea,
        real_inner_comm (D.toEuclideanLin eb) ea]
      ring
    rw [h1, h2]
    ring
  have hsum_pol : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, ((n : ℝ) / (k : ℝ) ^ 2) * (pMat Γ k n * pMat Γ k n) a b =
        ((∑ k ∈ Finset.Icc 1 n,
            ((n : ℝ) / (k : ℝ) ^ 2) * ‖(pMat Γ k n).toEuclideanLin (ea + eb)‖ ^ 2) -
          (∑ k ∈ Finset.Icc 1 n,
            ((n : ℝ) / (k : ℝ) ^ 2) * ‖(pMat Γ k n).toEuclideanLin (ea - eb)‖ ^ 2)) / 4 :=
    fun n ↦ by
      simp_rw [hp_pol, mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib]
  have hlim1 := sum_Icc_pMat_norm_sq_tendsto hΓ hΓv hΓ_gt (ea + eb)
  have hlim2 := sum_Icc_pMat_norm_sq_tendsto hΓ hΓv hΓ_gt (ea - eb)
  rw [hD_pol]
  refine ((hlim1.sub hlim2).div_const 4).congr fun n ↦ ?_
  exact (hsum_pol n).symm

/-- Centered conditional covariance matrix of `∇_v h_ε(X, v)`:
`noiseCov c ε μ ν v = G_ε(v) - ∇ H_ε(v) (∇ H_ε(v))ᵀ`. -/
noncomputable def noiseCov {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) :
    Matrix (Fin J) (Fin J) ℝ :=
  gradCov c ε μ ν v -
    Matrix.vecMulVec (gradHEps c ε μ ν v).ofLp (gradHEps c ε μ ν v).ofLp

theorem noiseCov_def {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) :
    noiseCov c ε μ ν v = gradCov c ε μ ν v -
      Matrix.vecMulVec (gradHEps c ε μ ν v).ofLp (gradHEps c ε μ ν v).ofLp := rfl

private lemma continuous_noiseCov {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ) :
    Continuous (noiseCov c ε μ ν) := by
  have hG : Continuous (gradCov c ε μ ν) := continuous_gradCov c hε μ hν hν_sum hc_meas
  have hgrad : Continuous (gradHEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_meas v).differentiableAt.continuousAt
  refine hG.sub ?_
  change Continuous (fun v i j ↦ (gradHEps c ε μ ν v).ofLp i * (gradHEps c ε μ ν v).ofLp j)
  rw [continuous_pi_iff]
  intro i
  rw [continuous_pi_iff]
  intro j
  have hi : Continuous (fun v ↦ (gradHEps c ε μ ν v).ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hgrad
  have hj : Continuous (fun v ↦ (gradHEps c ε μ ν v).ofLp j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hgrad
  exact hi.mul hj

private lemma condExp_sgnAsympNoise_mul_eq {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (k : ℕ) (r q : Fin J) :
    μProb[fun ω' ↦ (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω').ofLp r *
        (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω').ofLp q | ℱ k] =ᵐ[μProb]
      fun ω ↦ noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) r q := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hadpV := adapted_sgnV c ε ν Xseq V₀ 0 γ β hc_meas hX_meas hV0_meas k
  let F : X → EuclideanSpace ℝ (Fin J) → ℝ := fun x v ↦
    (gradhEps c ε ν x v - gradHEps c ε μ ν v).ofLp r *
      (gradhEps c ε ν x v - gradHEps c ε μ ν v).ofLp q
  have hcont_g : Continuous (gradHEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_aem v).differentiableAt.continuousAt
  have hF_meas : Measurable (Function.uncurry F) := by
    have hgrad_x := measurable_gradhEps c ε ν hc_meas
    have hgrad_H : Measurable (fun p : X × EuclideanSpace ℝ (Fin J) ↦ gradHEps c ε μ ν p.2) :=
      hcont_g.measurable.comp measurable_snd
    have hdiff := hgrad_x.sub hgrad_H
    have hr := (PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) r).measurable.comp hdiff
    have hq := (PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) q).measurable.comp hdiff
    exact hr.mul hq
  have hX_amb : Measurable (Xseq (k + 1)) := (hX_meas k).mono (ℱ.le (k + 1)) le_rfl
  have hV_amb : Measurable (sgnV c ε ν Xseq V₀ 0 γ β k) := hadpV.mono (ℱ.le k) le_rfl
  have hF_int : Integrable
      (fun ω ↦ F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω)) μProb := by
    have hsm : AEStronglyMeasurable
        (fun ω ↦ F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω)) μProb :=
      (hF_meas.comp (hX_amb.prodMk hV_amb)).stronglyMeasurable.aestronglyMeasurable
    refine Integrable.of_bound hsm 16 (ae_of_all _ fun ω ↦ ?_)
    have hn := norm_sgnAsympNoise_le c ε μ hν hν_sum Xseq V₀ γ β k ω
    have h1 : |(sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω).ofLp r| ≤ 4 :=
      (PiLp.norm_apply_le _ r).trans hn
    have h2 : |(sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω).ofLp q| ≤ 4 :=
      (PiLp.norm_apply_le _ q).trans hn
    rw [Real.norm_eq_abs]
    have hab : |F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω)| =
        |(sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω).ofLp r| *
          |(sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω).ofLp q| := by
      simp [F, sgnAsympNoise_def]
    rw [hab]
    nlinarith [abs_nonneg ((sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω).ofLp r),
      abs_nonneg ((sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω).ofLp q)]
  have hcf := condExp_comp_of_indep (ℱ.le k) hX_amb (hX_law k) (hX_indep k) hadpV hF_meas hF_int
  have hint_F : ∀ v : EuclideanSpace ℝ (Fin J), ∫ x, F x v ∂μ = noiseCov c ε μ ν v r q := fun v ↦ by
    have hg_int := integrable_gradhEps c ε μ hν hν_sum hc_aem v
    have hi_int : ∀ i : Fin J, Integrable (fun x ↦ (gradhEps c ε ν x v).ofLp i) μ := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg_int
    have hij_int : Integrable
        (fun x ↦ (gradhEps c ε ν x v).ofLp r * (gradhEps c ε ν x v).ofLp q) μ := by
      have hsm : AEStronglyMeasurable
          (fun x ↦ (gradhEps c ε ν x v).ofLp r * (gradhEps c ε ν x v).ofLp q) μ :=
        (hi_int r).aestronglyMeasurable.mul (hi_int q).aestronglyMeasurable
      refine Integrable.of_bound hsm 4 (ae_of_all _ fun x ↦ ?_)
      have hn := norm_gradhEps_le c ε hν hν_sum x v
      have h1 : |(gradhEps c ε ν x v).ofLp r| ≤ 2 := (PiLp.norm_apply_le _ r).trans hn
      have h2 : |(gradhEps c ε ν x v).ofLp q| ≤ 2 := (PiLp.norm_apply_le _ q).trans hn
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg ((gradhEps c ε ν x v).ofLp r),
        abs_nonneg ((gradhEps c ε ν x v).ofLp q)]
    have hEr : ∫ x, (gradhEps c ε ν x v).ofLp r ∂μ = (gradHEps c ε μ ν v).ofLp r := by
      rw [gradHEps_def]
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm hg_int
    have hEq : ∫ x, (gradhEps c ε ν x v).ofLp q ∂μ = (gradHEps c ε μ ν v).ofLp q := by
      rw [gradHEps_def]
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) q).integral_comp_comm hg_int
    let ar := (gradHEps c ε μ ν v).ofLp r
    let aq := (gradHEps c ε μ ν v).ofLp q
    have hsplit : (fun x ↦ F x v) = fun x ↦
        ((gradhEps c ε ν x v).ofLp r * (gradhEps c ε ν x v).ofLp q -
          (gradhEps c ε ν x v).ofLp r * aq) -
        ((gradhEps c ε ν x v).ofLp q * ar) + ar * aq := by
      ext x
      simp only [F, WithLp.ofLp_sub, Pi.sub_apply, ar, aq]
      ring
    have hA : Integrable (fun x ↦
        (gradhEps c ε ν x v).ofLp r * (gradhEps c ε ν x v).ofLp q -
          (gradhEps c ε ν x v).ofLp r * aq) μ := hij_int.sub ((hi_int r).mul_const _)
    have hB : Integrable (fun x ↦
        ((gradhEps c ε ν x v).ofLp r * (gradhEps c ε ν x v).ofLp q -
          (gradhEps c ε ν x v).ofLp r * aq) - (gradhEps c ε ν x v).ofLp q * ar) μ :=
      hA.sub ((hi_int q).mul_const _)
    have hi1 := integral_add hB (integrable_const (ar * aq))
    have hi2 := integral_sub hA ((hi_int q).mul_const ar)
    have hi3 := integral_sub hij_int ((hi_int r).mul_const aq)
    dsimp only [Pi.sub_apply] at hi1 hi2
    rw [hsplit, hi1, hi2, hi3, integral_mul_const, integral_mul_const, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hEr, hEq]
    dsimp only [ar, aq]
    rw [noiseCov_def, Matrix.sub_apply, gradCov_apply, Matrix.vecMulVec_apply]
    ring
  filter_upwards [hcf] with ω hω
  change μProb[fun ω' ↦ F (Xseq (k + 1) ω') (sgnV c ε ν Xseq V₀ 0 γ β k ω') | ℱ k] ω =
    noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) r q
  rw [hω, hint_F]

end Helpers

/-! ### 2. Clean Martingale CLT (`-√n Q_n^{clean} →_d N(0, (2 Γ_* - P_J)^-)`) -/

section CleanMartingaleCLT

/-- Clean linearized martingale CLT:
`-√n Q_n^{clean} → N(0, (2 Γ_* - P_J)^-)` in distribution under `α = 0`, `0 < β < 1/2`, `0 < γ`,
`0 < orthLambdaMin G_*`, `1/2 < orthLambdaMin Γ_*`, and `V₀ ∈ L¹(μProb)`. -/
theorem tendstoInDistribution_sqrt_mul_neg_Qclean {X Ω Ω' : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] [MeasurableSpace Ω'] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ}
    (hε : 0 < ε) (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X)
    [IsProbabilityMeasure μ] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {γ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hγ : 0 < γ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_int : Integrable V₀ μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hΓ_gt : 1 / 2 < orthLambdaMin
      (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)))
    {Z : Ω' → EuclideanSpace ℝ (Fin J)}
    (hZ : HasLaw Z (multivariateGaussian 0
      (2 • gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar) -
        projJ J).covariancePseudoInverse) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ)) •
        (-sgnAsympQclean c ε μ ν Xseq V₀ γ β vStar n ω))
      atTop Z (fun _ ↦ μProb) P' := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  set G := gradCov c ε μ ν vStar
  set H := hessHEps c ε μ ν vStar
  set Γ := gammaMatrix G H
  set S_lim := (2 • Γ - projJ J).covariancePseudoInverse
  have hG_psd : G.PosSemidef := gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar
  have hGv : G.mulVec (vJ J).ofLp = 0 := gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar
  have hH_psd : H.PosSemidef := hessHEps_posSemidef hJ c hε.le μ hν hc_aem vStar
  have hΓ_herm : Γ.IsHermitian := gammaMatrix_isHermitian G hH_psd.isHermitian
  have hΓv : Γ.mulVec (vJ J).ofLp = 0 := gammaMatrix_mulVec_vJ H hG_psd.isHermitian hGv
  have hΓ_psd : Γ.PosSemidef := gammaMatrix_posSemidef G hH_psd
  have hΓpos : 0 < orthLambdaMin Γ := lt_trans (by norm_num) hΓ_gt
  have hS_psd : S_lim.PosSemidef := posSemidef_covariancePseudoInverse (2 • Γ - projJ J)
  have hgrad0 : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar_min
  let ρ : ℝ := (1 / 2 + min 1 (orthLambdaMin Γ)) / 2
  have hρ_half : 1 / 2 < ρ := by
    have : 1 / 2 < min 1 (orthLambdaMin Γ) := lt_min (by norm_num) hΓ_gt
    dsimp only [ρ]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by
    have : min 1 (orthLambdaMin Γ) ≤ 1 := min_le_left _ _
    dsimp only [ρ]; linarith
  have hρ_le : ρ ≤ orthLambdaMin Γ := by
    have : min 1 (orthLambdaMin Γ) ≤ orthLambdaMin Γ := min_le_right _ _
    dsimp only [ρ]; linarith
  obtain ⟨κ, hκ0, hκ⟩ := norm_pMat_toEuclideanLin_le hΓ_herm hΓv hΓ_psd hΓpos hρ0 hρ_le
  let Gpinv_sqrt := CFC.sqrt G.covariancePseudoInverse
  have hGpinv_sqrt_psd : Gpinv_sqrt.PosSemidef :=
    Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have heig_Gpinv_sqrt : 0 ≤ eigMax Gpinv_sqrt := eigMax_nonneg_of_posSemidef hJ hGpinv_sqrt_psd
  let ℱ₁ : Filtration ℕ m0 :=
    ⟨fun j ↦ ℱ (j + 1), fun _ _ hij ↦ ℱ.mono (Nat.succ_le_succ hij), fun j ↦ ℱ.le (j + 1)⟩
  let M_mat : ℕ → ℕ → Matrix (Fin J) (Fin J) ℝ := fun n j ↦
    pMat Γ (j + 1) n * Gpinv_sqrt
  let Ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin J) := fun n j ω ↦
    if n = 0 then 0 else
      -((Real.sqrt (n : ℝ) / ((j : ℝ) + 1)) •
        (M_mat n j).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β (j + 1) ω))
  have hsum_eq : ∀ n ω, ∑ j ∈ Finset.range n, Ξ n j ω =
      (Real.sqrt (n : ℝ)) • (-sgnAsympQclean c ε μ ν Xseq V₀ γ β vStar n ω) := fun n ω ↦ by
    by_cases hn0 : n = 0
    · subst hn0; simp [Ξ]
    · have hIcc : ∀ (m : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin J)),
          ∑ k ∈ Finset.Icc 1 m, f k = ∑ j ∈ Finset.range m, f (j + 1) := by
        intro m f
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), Finset.sum_range_succ, ih]
      rw [sgnAsympQclean_def, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib, hIcc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Ξ, hn0, ↓reduceIte, M_mat, Gpinv_sqrt]
      rw [smul_smul, div_eq_mul_inv]
      push_cast
      congr 2
      ext i
      simp [G, H, Γ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hΞ_mda : IsMartingaleDiffArray Ξ (fun _ ↦ ℱ₁) id (fun _ ↦ μProb) := by
    rw [isMartingaleDiffArray_iff]
    intro n j _
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : Ξ 0 j = 0 := funext fun _ ↦ by simp [Ξ]
      rw [h0]
      exact ⟨stronglyMeasurable_const, MemLp.zero, integrable_zero _ _ _, by rw [condExp_zero]⟩
    · have hNs := sgnAsympNoise_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
        hX_meas hV0_meas (j + 1)
      let L : EuclideanSpace ℝ (Fin J) →L[ℝ] EuclideanSpace ℝ (Fin J) :=
        (-(Real.sqrt (n : ℝ) / ((j : ℝ) + 1)) • (M_mat n j).toEuclideanLin).toContinuousLinearMap
      have hΞ_fn : Ξ n j = fun ω ↦ L (sgnAsympNoise c ε μ ν Xseq V₀ γ β (j + 1) ω) := by
        funext ω
        simp [Ξ, hn0, L]
      have hsm : StronglyMeasurable[ℱ₁ (j + 1)] (Ξ n j) := by
        rw [hΞ_fn]
        exact L.continuous.comp_stronglyMeasurable hNs
      have hL_bd : ∀ ω, ‖Ξ n j ω‖ ≤ ‖L‖ * 4 := fun ω ↦ by
        rw [hΞ_fn]
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (norm_sgnAsympNoise_le c ε μ hν hν_sum Xseq V₀ γ β (j + 1) ω) (norm_nonneg L))
      have hΞ_mem : MemLp (Ξ n j) 2 μProb :=
        MemLp.of_bound ((hsm.mono (ℱ₁.le (j + 1))).aestronglyMeasurable) (‖L‖ * 4)
          (ae_of_all _ hL_bd)
      have hN_int : Integrable (sgnAsympNoise c ε μ ν Xseq V₀ γ β (j + 1)) μProb :=
        Integrable.of_bound
          ((hNs.mono (ℱ.le ((j + 1) + 1))).aestronglyMeasurable) 4
          (ae_of_all _ (norm_sgnAsympNoise_le c ε μ hν hν_sum Xseq V₀ γ β (j + 1)))
      have hN_zero := condExp_sgnAsympNoise_eq_zero c hε μProb μ hν hν_sum hc_meas hc_int Xseq V₀
        γ β hX_meas hX_law hX_indep hV0_meas (j + 1)
      have hcond : μProb[Ξ n j | ℱ₁ j] =ᵐ[μProb] 0 := by
        have hcomm := (L.comp_condExp_comm hN_int (m := ℱ₁ j)).symm
        filter_upwards [hcomm, hN_zero] with ω h1 h2
        have hcomp_eq : L ∘ sgnAsympNoise c ε μ ν Xseq V₀ γ β (j + 1) = Ξ n j := by
          ext ω' i; exact (congrArg (fun f ↦ (f ω').ofLp i) hΞ_fn).symm
        change μProb[Ξ n j | ℱ₁ j] ω = 0
        rw [← hcomp_eq, h1]
        change L (μProb[sgnAsympNoise c ε μ ν Xseq V₀ γ β (j + 1) | ℱ (j + 1)] ω) = 0
        simp only [Pi.zero_apply] at h2
        rw [h2, map_zero]
      exact ⟨hsm, hΞ_mem, hΞ_mem.integrable one_le_two, hcond⟩
  let M_seq : ℕ → ℝ := fun n ↦
    (4 * κ * 2 ^ ρ * eigMax Gpinv_sqrt) * ((n : ℝ) + 1) ^ (1 / 2 - ρ)
  have hM_tendsto : Tendsto M_seq atTop (𝓝 0) := by
    have hneg : 0 < -(1 / 2 - ρ) := by linarith
    have ht := (tendsto_rpow_neg_atTop hneg).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [M_seq, Function.comp_def, neg_neg, mul_zero] using ht.const_mul _
  have hΞ_bdd : ∀ n, ∀ j < id n, ∀ᵐ ω ∂μProb, ‖Ξ n j ω‖ ≤ M_seq n := fun n j hj ↦ by
    have hjn : j < n := hj
    refine ae_of_all _ fun ω ↦ ?_
    have hn0 : n ≠ 0 := by omega
    simp only [Ξ, hn0, ↓reduceIte, M_mat, Gpinv_sqrt]
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hcomp : (pMat Γ (j + 1) n * CFC.sqrt G.covariancePseudoInverse).toEuclideanLin
          (sgnAsympNoise c ε μ ν Xseq V₀ γ β (j + 1) ω) =
        (pMat Γ (j + 1) n).toEuclideanLin ((CFC.sqrt G.covariancePseudoInverse).toEuclideanLin
          (sgnAsympNoise c ε μ ν Xseq V₀ γ β (j + 1) ω)) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp]
    have hp := hκ (j + 1) n (Nat.succ_le_of_lt hjn)
      ((CFC.sqrt G.covariancePseudoInverse).toEuclideanLin
        (sgnAsympNoise c ε μ ν Xseq V₀ γ β (j + 1) ω))
    have hG_le : ‖(CFC.sqrt G.covariancePseudoInverse).toEuclideanLin
        (sgnAsympNoise c ε μ ν Xseq V₀ γ β (j + 1) ω)‖ ≤ eigMax Gpinv_sqrt * 4 :=
      (norm_mulVec_le_eigMax_mul hJ hGpinv_sqrt_psd _).trans
        (mul_le_mul_of_nonneg_left (norm_sgnAsympNoise_le c ε μ hν hν_sum Xseq V₀ γ β (j + 1) ω)
          heig_Gpinv_sqrt)
    have hj_add : ((j + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((j : ℝ) + 1) := by push_cast; linarith
    have hj_rpow : (((j + 1 : ℕ) : ℝ) + 1) ^ ρ ≤ 2 ^ ρ * ((j : ℝ) + 1) ^ ρ := by
      rw [← Real.mul_rpow zero_le_two hj1_pos.le]
      exact Real.rpow_le_rpow (by positivity) hj_add hρ0.le
    have hdiv_rpow : ((((j + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ ≤
        2 ^ ρ * ((j : ℝ) + 1) ^ ρ * ((n : ℝ) + 1) ^ (-ρ) := by
      rw [Real.div_rpow (by positivity) hnp1_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hnp1_pos.le]
      exact mul_le_mul_of_nonneg_right hj_rpow (Real.rpow_nonneg hnp1_pos.le _)
    have hj_inv_le1 : ((j : ℝ) + 1)⁻¹ * ((j : ℝ) + 1) ^ ρ ≤ 1 := by
      have h1r : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have heq : ((j : ℝ) + 1)⁻¹ * ((j : ℝ) + 1) ^ ρ = ((j : ℝ) + 1) ^ (ρ - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hj1_pos, neg_add_eq_sub]
      rw [heq]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1r (by linarith [hρ1])
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) (by norm_num)
    calc (Real.sqrt (n : ℝ) / ((j : ℝ) + 1)) * ‖(pMat Γ (j + 1) n).toEuclideanLin _‖
        ≤ (Real.sqrt (n : ℝ) / ((j : ℝ) + 1)) *
            (κ * ((((j + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ * (eigMax Gpinv_sqrt * 4)) := by
          refine mul_le_mul_of_nonneg_left (hp.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hG_le (by positivity)
      _ ≤ (Real.sqrt (n : ℝ) / ((j : ℝ) + 1)) *
            (κ * (2 ^ ρ * ((j : ℝ) + 1) ^ ρ * ((n : ℝ) + 1) ^ (-ρ)) *
              (eigMax Gpinv_sqrt * 4)) := by gcongr
      _ = (4 * κ * 2 ^ ρ * eigMax Gpinv_sqrt) *
            (Real.sqrt (n : ℝ) * ((n : ℝ) + 1) ^ (-ρ)) *
            (((j : ℝ) + 1)⁻¹ * ((j : ℝ) + 1) ^ ρ) := by rw [div_eq_mul_inv]; ring
      _ ≤ (4 * κ * 2 ^ ρ * eigMax Gpinv_sqrt) *
            (((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-ρ)) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hnp1_pos.le _))
            (by positivity)) hj_inv_le1 (by positivity) (by positivity)
      _ = M_seq n := by
          rw [mul_one, ← Real.rpow_add hnp1_pos, show (1 / 2 : ℝ) + (-ρ) = 1 / 2 - ρ by ring]
  have hcov_prob : ∀ (a b : Fin J) (η : ℝ), 0 < η → Tendsto (fun n ↦ μProb.real {ω | η ≤
      |(∑ j ∈ Finset.range (id n),
        (μProb[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ₁ j]) ω) - S_lim a b|}) atTop (𝓝 0) := by
    intro a b η hη
    have hV_ae := ae_tendsto_sgnV c hε μProb μ hν hν_sum Xseq V₀ le_rfl hβ0.le
      (by linarith : 0 + β < 1 / 2) hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas
      hV0_int hV0_orth hvStar_orth hvStar_min
    have hcont_nc := continuous_noiseCov c hε μ hν hν_sum hc_aem
    have hnc_vStar : noiseCov c ε μ ν vStar = G := by
      rw [noiseCov_def, hgrad0]
      ext i j
      simp [G]
    have hG_sqrt_eq : Gpinv_sqrt * G * Gpinv_sqrt = projJ J :=
      cfc_sqrt_pinv_mul_self_mul_cfc_sqrt_pinv hJ2 hG_psd hGv hGpos
    have hM_G_Mt : ∀ k n : ℕ, M_mat n k * G * (M_mat n k)ᵀ =
        pMat Γ (k + 1) n * pMat Γ (k + 1) n := fun k n ↦ by
      have hGp_sym : Gpinv_sqrtᵀ = Gpinv_sqrt := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hGpinv_sqrt_psd.isHermitian.eq]
      have hp_sym : (pMat Γ (k + 1) n)ᵀ = pMat Γ (k + 1) n := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, (pMat_isHermitian Γ (k + 1) n).eq]
      calc (pMat Γ (k + 1) n * Gpinv_sqrt) * G * (pMat Γ (k + 1) n * Gpinv_sqrt)ᵀ
          = pMat Γ (k + 1) n * (Gpinv_sqrt * G * Gpinv_sqrt) * pMat Γ (k + 1) n := by
            rw [Matrix.transpose_mul, hGp_sym, hp_sym]; simp only [Matrix.mul_assoc]
        _ = pMat Γ (k + 1) n * projJ J * pMat Γ (k + 1) n := by rw [hG_sqrt_eq]
        _ = pMat Γ (k + 1) n * pMat Γ (k + 1) n := by
            rw [pMat_mul_projJ hΓ_herm hΓv hΓpos]
    let d : ℕ → Ω → ℝ := fun k ω ↦ ∑ r : Fin J, ∑ q : Fin J,
      |noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) r q - G r q|
    let f_sum : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n,
      ((n : ℝ) / ((j : ℝ) + 1) ^ 2) *
        (M_mat n j * noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (j + 1) ω) *
          (M_mat n j)ᵀ) a b
    have hce_ae : ∀ n : ℕ, (fun ω ↦ ∑ j ∈ Finset.range n,
          (μProb[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ₁ j]) ω) =ᵐ[μProb] f_sum n := fun n ↦ by
      by_cases hn0 : n = 0
      · subst hn0; exact ae_of_all _ fun _ ↦ by simp [f_sum]
      have hterm_ae : ∀ j : Fin n, ∀ᵐ ω ∂μProb,
          (μProb[fun ω' ↦ Ξ n j.1 ω' a * Ξ n j.1 ω' b | ℱ₁ j.1]) ω =
            ((n : ℝ) / ((j.1 : ℝ) + 1) ^ 2) *
              (M_mat n j.1 * noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (j.1 + 1) ω) *
                (M_mat n j.1)ᵀ) a b := fun j ↦ by
        let s : ℝ := -(Real.sqrt (n : ℝ) / ((j.1 : ℝ) + 1))
        let N := sgnAsympNoise c ε μ ν Xseq V₀ γ β (j.1 + 1)
        have hN_int : ∀ r q : Fin J, Integrable (fun ω' ↦ (N ω').ofLp r * (N ω').ofLp q) μProb :=
          fun r q ↦ by
            have hNs := sgnAsympNoise_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀
              γ β hX_meas hV0_meas (j.1 + 1)
            have hsm : AEStronglyMeasurable (fun ω' ↦ (N ω').ofLp r * (N ω').ofLp q) μProb := by
              have hNamb : AEStronglyMeasurable N μProb :=
                (hNs.mono (ℱ.le ((j.1 + 1) + 1))).aestronglyMeasurable
              exact ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp_aestronglyMeasurable
                hNamb).mul ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp_aestronglyMeasurable
                hNamb)
            refine Integrable.of_bound hsm 16 (ae_of_all _ fun ω' ↦ ?_)
            have hn4 := norm_sgnAsympNoise_le c ε μ hν hν_sum Xseq V₀ γ β (j.1 + 1) ω'
            have hr4 : |(N ω').ofLp r| ≤ 4 := (PiLp.norm_apply_le _ r).trans hn4
            have hq4 : |(N ω').ofLp q| ≤ 4 := (PiLp.norm_apply_le _ q).trans hn4
            rw [Real.norm_eq_abs, abs_mul]
            nlinarith [abs_nonneg ((N ω').ofLp r), abs_nonneg ((N ω').ofLp q)]
        have hprod_eq : (fun ω' ↦ Ξ n j.1 ω' a * Ξ n j.1 ω' b) =
            ∑ p : Fin J × Fin J,
              (s ^ 2 * M_mat n j.1 a p.1 * M_mat n j.1 b p.2) •
                (fun ω' ↦ (N ω').ofLp p.1 * (N ω').ofLp p.2) := by
          ext ω'
          have hXa : Ξ n j.1 ω' a = ∑ r : Fin J, (s * M_mat n j.1 a r) * (N ω').ofLp r := by
            simp only [Ξ, hn0, ↓reduceIte, s, N, WithLp.ofLp_neg, WithLp.ofLp_smul,
              Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
              Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
              ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          have hXb : Ξ n j.1 ω' b = ∑ q : Fin J, (s * M_mat n j.1 b q) * (N ω').ofLp q := by
            simp only [Ξ, hn0, ↓reduceIte, s, N, WithLp.ofLp_neg, WithLp.ofLp_smul,
              Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
              Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
              ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
          rw [hXa, hXb, Finset.sum_mul, Fintype.sum_prod_type]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
        have hsum1 := condExp_finsetSum (μ := μProb) (s := Finset.univ)
          (fun (p : Fin J × Fin J) _ ↦ (hN_int p.1 p.2).smul
            (s ^ 2 * M_mat n j.1 a p.1 * M_mat n j.1 b p.2)) (ℱ₁ j.1)
        have hsm : ∀ p : Fin J × Fin J,
            μProb[(s ^ 2 * M_mat n j.1 a p.1 * M_mat n j.1 b p.2) •
                (fun ω' ↦ (N ω').ofLp p.1 * (N ω').ofLp p.2) | ℱ₁ j.1] =ᵐ[μProb]
              (s ^ 2 * M_mat n j.1 a p.1 * M_mat n j.1 b p.2) •
                μProb[fun ω' ↦ (N ω').ofLp p.1 * (N ω').ofLp p.2 | ℱ₁ j.1] := fun p ↦
          condExp_smul (s ^ 2 * M_mat n j.1 a p.1 * M_mat n j.1 b p.2) _ (ℱ₁ j.1)
        have hce_rq : ∀ p : Fin J × Fin J, ∀ᵐ ω ∂μProb,
            μProb[fun ω' ↦ (N ω').ofLp p.1 * (N ω').ofLp p.2 | ℱ₁ j.1] ω =
              noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (j.1 + 1) ω) p.1 p.2 := fun p ↦
          condExp_sgnAsympNoise_mul_eq c hε μProb μ hν hν_sum Xseq V₀ γ β hc_meas hc_int
            hX_meas hX_law hX_indep hV0_meas (j.1 + 1) p.1 p.2
        filter_upwards [hsum1, ae_all_iff.mpr hsm, ae_all_iff.mpr hce_rq] with ω h1 h2 h3
        rw [hprod_eq]
        calc μProb[∑ p : Fin J × Fin J, (s ^ 2 * M_mat n j.1 a p.1 * M_mat n j.1 b p.2) •
                (fun ω' ↦ (N ω').ofLp p.1 * (N ω').ofLp p.2) | ℱ₁ j.1] ω
            = ∑ p : Fin J × Fin J,
                μProb[(s ^ 2 * M_mat n j.1 a p.1 * M_mat n j.1 b p.2) •
                  (fun ω' ↦ (N ω').ofLp p.1 * (N ω').ofLp p.2) | ℱ₁ j.1] ω := by
                simpa only [Finset.sum_apply] using h1
          _ = ∑ p : Fin J × Fin J, (s ^ 2 * M_mat n j.1 a p.1 * M_mat n j.1 b p.2) *
                μProb[fun ω' ↦ (N ω').ofLp p.1 * (N ω').ofLp p.2 | ℱ₁ j.1] ω :=
                Finset.sum_congr rfl fun p _ ↦ h2 p
          _ = ∑ p : Fin J × Fin J, (s ^ 2 * M_mat n j.1 a p.1 * M_mat n j.1 b p.2) *
                noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (j.1 + 1) ω) p.1 p.2 :=
                Finset.sum_congr rfl fun p _ ↦ by rw [h3 p]
          _ = ((n : ℝ) / ((j.1 : ℝ) + 1) ^ 2) *
                (M_mat n j.1 * noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (j.1 + 1) ω) *
                  (M_mat n j.1)ᵀ) a b := by
                have hs2 : s ^ 2 = (n : ℝ) / ((j.1 : ℝ) + 1) ^ 2 := by
                  dsimp only [s]; rw [neg_sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
                rw [hs2, Fintype.sum_prod_type]
                simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      filter_upwards [ae_all_iff.mpr hterm_ae] with ω hω
      exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    have hIcc_range : ∀ (n : ℕ) (f : ℕ → ℝ),
        ∑ j ∈ Finset.range n, f (j + 1) = ∑ k ∈ Finset.Icc 1 n, f k := fun n f ↦ by
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]
    have hf_ae : ∀ᵐ ω ∂μProb, Tendsto (fun n ↦ f_sum n ω) atTop (𝓝 (S_lim a b)) := by
      filter_upwards [hV_ae] with ω hV_lim
      have hd_nn : ∀ k, 0 ≤ d k ω := fun k ↦
        Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun q _ ↦ abs_nonneg _
      have hd_lim : Tendsto (fun k ↦ d k ω) atTop (𝓝 0) := by
        have hnc_lim : Tendsto (fun k ↦ noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω))
            atTop (𝓝 G) := by
          simpa only [hnc_vStar, Function.comp_def] using (hcont_nc.tendsto vStar).comp hV_lim
        have hsum0 : (∑ _r : Fin J, ∑ _q : Fin J, (0 : ℝ)) = 0 := by simp
        rw [← hsum0]
        refine tendsto_finsetSum Finset.univ fun r _ ↦ tendsto_finsetSum Finset.univ fun q _ ↦ ?_
        have hpt := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hnc_lim r) q).sub_const (G r q)
        simpa using hpt.abs
      let C_M : ℝ := (κ * eigMax Gpinv_sqrt) ^ 2
      have herr_lim : Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
          ((n : ℝ) / ((j : ℝ) + 1) ^ 2) *
            (M_mat n j * (noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (j + 1) ω) - G) *
              (M_mat n j)ᵀ) a b) atTop (𝓝 0) := by
        have hces := (tendsto_sum_Icc_weight_mul_zero hρ_half hρ1 hd_nn hd_lim).const_mul C_M
        rw [mul_zero] at hces
        refine squeeze_zero_norm (fun n ↦ ?_) hces
        rw [Real.norm_eq_abs]
        have hIcc_eq := hIcc_range n (fun k ↦ ((n : ℝ) / (k : ℝ) ^ 2) *
          (M_mat n (k - 1) * (noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) - G) *
            (M_mat n (k - 1))ᵀ) a b)
        have hrhs_eq : ∑ j ∈ Finset.range n, ((n : ℝ) / ((j : ℝ) + 1) ^ 2) *
            (M_mat n j * (noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (j + 1) ω) - G) *
              (M_mat n j)ᵀ) a b =
            ∑ k ∈ Finset.Icc 1 n, ((n : ℝ) / (k : ℝ) ^ 2) *
              (M_mat n (k - 1) * (noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) - G) *
                (M_mat n (k - 1))ᵀ) a b := by
          rw [← hIcc_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast; rfl
        rw [hrhs_eq]
        calc |∑ k ∈ Finset.Icc 1 n, ((n : ℝ) / (k : ℝ) ^ 2) *
                (M_mat n (k - 1) * (noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) - G) *
                  (M_mat n (k - 1))ᵀ) a b|
            ≤ ∑ k ∈ Finset.Icc 1 n, |((n : ℝ) / (k : ℝ) ^ 2) *
                (M_mat n (k - 1) * (noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) - G) *
                  (M_mat n (k - 1))ᵀ) a b| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc 1 n, C_M *
                (((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) *
                  d k ω) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
              have hkm1 : k - 1 + 1 = k := Nat.sub_add_cancel hk1
              have hM_entry : ∀ i r : Fin J, |M_mat n (k - 1) i r| ≤
                  κ * eigMax Gpinv_sqrt * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ := fun i r ↦ by
                let er : EuclideanSpace ℝ (Fin J) := EuclideanSpace.single r (1 : ℝ)
                have her : ‖er‖ = 1 := by simp [er, PiLp.norm_single]
                have h1 : M_mat n (k - 1) i r =
                    ((M_mat n (k - 1)).toEuclideanLin er).ofLp i := by
                  simp [er, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
                rw [h1, ← Real.norm_eq_abs]
                refine (PiLp.norm_apply_le _ i).trans ?_
                have hcomp : (M_mat n (k - 1)).toEuclideanLin er =
                    (pMat Γ k n).toEuclideanLin (Gpinv_sqrt.toEuclideanLin er) := by
                  simp [M_mat, hkm1, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
                rw [hcomp]
                have hp := hκ k n hkn (Gpinv_sqrt.toEuclideanLin er)
                have hg := norm_mulVec_le_eigMax_mul hJ hGpinv_sqrt_psd er
                rw [her, mul_one] at hg
                calc ‖(pMat Γ k n).toEuclideanLin (Gpinv_sqrt.toEuclideanLin er)‖
                    ≤ κ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ * eigMax Gpinv_sqrt :=
                      hp.trans (mul_le_mul_of_nonneg_left hg (by positivity))
                  _ = κ * eigMax Gpinv_sqrt * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ := by ring
              let E := noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) - G
              have hMEM : |(M_mat n (k - 1) * E * (M_mat n (k - 1))ᵀ) a b| ≤
                  C_M * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k ω := by
                have hexp : (M_mat n (k - 1) * E * (M_mat n (k - 1))ᵀ) a b =
                    ∑ r : Fin J, ∑ q : Fin J,
                      M_mat n (k - 1) a r * E r q * M_mat n (k - 1) b q := by
                  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
                  exact Finset.sum_comm
                rw [hexp]
                calc |∑ r : Fin J, ∑ q : Fin J,
                        M_mat n (k - 1) a r * E r q * M_mat n (k - 1) b q|
                    ≤ ∑ r : Fin J, |∑ q : Fin J,
                        M_mat n (k - 1) a r * E r q * M_mat n (k - 1) b q| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ r : Fin J, ∑ q : Fin J,
                        |M_mat n (k - 1) a r * E r q * M_mat n (k - 1) b q| :=
                      Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ r : Fin J, ∑ q : Fin J,
                        (C_M * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ)) * |E r q| := by
                      refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
                      rw [abs_mul, abs_mul]
                      have h1 := hM_entry a r
                      have h2 := hM_entry b q
                      have hrp : ((((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ) *
                          ((((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ) =
                          (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) := by
                        rw [← Real.rpow_add (by positivity), ← two_mul]
                      calc |M_mat n (k - 1) a r| * |E r q| * |M_mat n (k - 1) b q|
                          ≤ (κ * eigMax Gpinv_sqrt * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ) *
                              |E r q| *
                              (κ * eigMax Gpinv_sqrt * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ) :=
                            mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2
                              (abs_nonneg _) (by positivity)
                        _ = C_M * ((((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ *
                              (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ) * |E r q| := by
                            dsimp only [C_M]; ring
                        _ = C_M * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * |E r q| := by
                            rw [hrp]
                  _ = C_M * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k ω := by
                      dsimp only [d, E]
                      simp_rw [← Finset.mul_sum, Matrix.sub_apply]
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / (k : ℝ) ^ 2)]
              calc ((n : ℝ) / (k : ℝ) ^ 2) *
                    |(M_mat n (k - 1) * E * (M_mat n (k - 1))ᵀ) a b|
                  ≤ ((n : ℝ) / (k : ℝ) ^ 2) *
                      (C_M * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k ω) :=
                    mul_le_mul_of_nonneg_left hMEM (by positivity)
                _ = C_M * (((n : ℝ) / (k : ℝ) ^ 2) *
                      (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k ω) := by ring
          _ = C_M * ∑ k ∈ Finset.Icc 1 n,
                ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k ω := by
              rw [← Finset.mul_sum]
      have hG_part : Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
          ((n : ℝ) / ((j : ℝ) + 1) ^ 2) * (M_mat n j * G * (M_mat n j)ᵀ) a b)
          atTop (𝓝 (S_lim a b)) := by
        have hIcc_G : ∀ n : ℕ,
            ∑ j ∈ Finset.range n, ((n : ℝ) / ((j : ℝ) + 1) ^ 2) *
                (M_mat n j * G * (M_mat n j)ᵀ) a b =
              ∑ k ∈ Finset.Icc 1 n, ((n : ℝ) / (k : ℝ) ^ 2) *
                (pMat Γ k n * pMat Γ k n) a b := fun n ↦ by
          rw [← hIcc_range n (fun k ↦ ((n : ℝ) / (k : ℝ) ^ 2) *
            (pMat Γ k n * pMat Γ k n) a b)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hM_G_Mt]; push_cast; rfl
        exact (pMat_sum_Icc_entry_tendsto hΓ_herm hΓv hΓ_gt a b).congr
          (fun n ↦ (hIcc_G n).symm)
      have hf_split : ∀ n, f_sum n ω =
          (∑ j ∈ Finset.range n,
            ((n : ℝ) / ((j : ℝ) + 1) ^ 2) *
              (M_mat n j * (noiseCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (j + 1) ω) - G) *
                (M_mat n j)ᵀ) a b) +
          (∑ j ∈ Finset.range n,
            ((n : ℝ) / ((j : ℝ) + 1) ^ 2) * (M_mat n j * G * (M_mat n j)ᵀ) a b) := fun n ↦ by
        simp_rw [f_sum, ← Finset.sum_add_distrib, ← mul_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, sub_add_cancel]
      simpa only [zero_add] using (herr_lim.add hG_part).congr fun n ↦ (hf_split n).symm
    have hcov_ae : ∀ᵐ ω ∂μProb, Tendsto (fun n : ℕ ↦
        ∑ j ∈ Finset.range (id n), (μProb[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ₁ j]) ω)
        atTop (𝓝 (S_lim a b)) := by
      filter_upwards [ae_all_iff.mpr hce_ae, hf_ae] with ω heq hlim
      exact hlim.congr fun n ↦ (heq n).symm
    have hmeas : ∀ n, AEMeasurable (fun ω ↦
        ∑ j ∈ Finset.range (id n), (μProb[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ₁ j]) ω) μProb :=
      fun n ↦ (Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦
        stronglyMeasurable_condExp.mono (ℱ₁.le _)).aestronglyMeasurable.aemeasurable
    simpa only [Real.dist_eq] using tendsto_measureReal_dist_ge_of_tendsto_ae hmeas hcov_ae hη
  have hclt := hΞ_mda.tendstoInDistribution_sum_multivariate hS_psd hM_tendsto hΞ_bdd hcov_prob hZ
  have hmeas_q : ∀ n : ℕ, AEMeasurable (fun ω ↦
      (Real.sqrt (n : ℝ)) • (-sgnAsympQclean c ε μ ν Xseq V₀ γ β vStar n ω)) μProb := fun n ↦ by
    have hsm := (sgnAsympQclean_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
      vStar hX_meas hV0_meas n).mono (ℱ.le (n + 1))
    exact ((hsm.neg.const_smul (Real.sqrt (n : ℝ))).aestronglyMeasurable).aemeasurable
  exact hclt.congr_ae_eventually_eq hmeas_q (ae_of_all _ fun ω ↦ Eventually.of_forall fun n ↦
    (hsum_eq n ω).symm)

end CleanMartingaleCLT

/-! ### 3. Asymptotic Normality of `V̂_n` (`\eqref{eq:anVn}`) -/

section IterateCLT

/-- **Asymptotic normality `\eqref{eq:anVn}` under `1/2 < orthLambdaMin Γ_*`**:
`√n (V̂_n - v*) → N(0, Σ_ε(v*))` in distribution for `α = 0`, `0 < β < 1/2`, `0 < γ`,
`0 < orthLambdaMin G_*`, `1/2 < orthLambdaMin Γ_*`, and `V₀ ∈ L¹(μProb)`. -/
theorem tendstoInDistribution_sqrt_mul_sgnV_sub_of_half_lt_gamma {X Ω Ω' : Type*}
    [MeasurableSpace X] [m0 : MeasurableSpace Ω] [MeasurableSpace Ω'] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω) [IsProbabilityMeasure μProb]
    (μ : Measure X) [IsProbabilityMeasure μ] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {γ β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1 / 2) (hγ : 0 < γ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_int : Integrable V₀ μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hΓ_gt : 1 / 2 < orthLambdaMin
      (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)))
    {Y : Ω' → EuclideanSpace ℝ (Fin J)}
    (hY : HasLaw Y (multivariateGaussian 0
      (sgnAsympCov (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar))) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ)) •
        (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar))
      atTop Y (fun _ ↦ μProb) P' := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  set G := gradCov c ε μ ν vStar
  set H := hessHEps c ε μ ν vStar
  set Γ := gammaMatrix G H
  set S_lim := (2 • Γ - projJ J).covariancePseudoInverse
  have hG_psd : G.PosSemidef := gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar
  have hGv : G.mulVec (vJ J).ofLp = 0 := gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar
  have hH_psd : H.PosSemidef := hessHEps_posSemidef hJ c hε.le μ hν hc_aem vStar
  have hS_psd : S_lim.PosSemidef := posSemidef_covariancePseudoInverse (2 • Γ - projJ J)
  have hΓpos : 0 < orthLambdaMin Γ := lt_trans (by norm_num) hΓ_gt
  let μZ : Measure (EuclideanSpace ℝ (Fin J)) := multivariateGaussian 0 S_lim
  have hμZ_prob : IsProbabilityMeasure μZ := inferInstance
  have hQ_clt := tendstoInDistribution_sqrt_mul_neg_Qclean c hε μProb μ hν hν_sum Xseq V₀ hβ0
    hβ1 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth hvStar_orth
    hvStar_min hGpos hΓ_gt (HasLaw.id (μ := μZ))
  let W1 : ℕ → Ω → EuclideanSpace ℝ (Fin J) := fun n ω ↦
    (Real.sqrt (n : ℝ)) • ((pMat Γ 0 n).toEuclideanLin (sgnAsympU c ε μ ν Xseq V₀ γ β vStar 1 ω))
  let W2 : ℕ → Ω → EuclideanSpace ℝ (Fin J) := fun n ω ↦
    -((Real.sqrt (n : ℝ)) •
      (sgnAsympQfull c ε μ ν Xseq V₀ γ β vStar n ω -
        sgnAsympQclean c ε μ ν Xseq V₀ γ β vStar n ω))
  let W3 : ℕ → Ω → EuclideanSpace ℝ (Fin J) := fun n ω ↦
    -((Real.sqrt (n : ℝ)) • sgnAsympDeltaVec c ε μ ν Xseq V₀ γ β vStar n ω)
  have hW1_meas : ∀ n, AEMeasurable (W1 n) μProb := fun n ↦ by
    have hsm := sgnAsympU_stronglyMeasurable c ε μ ν Xseq V₀ γ β vStar hc_meas hX_meas hV0_meas 1
    let L : EuclideanSpace ℝ (Fin J) →L[ℝ] EuclideanSpace ℝ (Fin J) :=
      ((Real.sqrt (n : ℝ)) • (pMat Γ 0 n).toEuclideanLin).toContinuousLinearMap
    exact (L.continuous.comp_stronglyMeasurable
      (hsm.mono (ℱ.le 1))).aestronglyMeasurable.aemeasurable
  have hW1_prob : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ μProb.real {ω | η ≤ ‖W1 n ω‖}) atTop (𝓝 0) :=
    fun η hη ↦ by
      have hae : ∀ᵐ ω ∂μProb, Tendsto (fun n ↦ W1 n ω) atTop (𝓝 0) :=
        ae_of_all _ fun ω ↦ tendsto_sqrt_mul_pMat_sgnAsympU_one_zero c ε μ hν hν_sum hc_aem
          Xseq V₀ γ β hH_psd hΓ_gt ω
      simpa only [dist_zero_right] using tendsto_measureReal_dist_ge_of_tendsto_ae hW1_meas hae hη
  have hW2_meas : ∀ n, AEMeasurable (W2 n) μProb := fun n ↦ by
    have hQf := (sgnAsympQfull_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
      vStar hX_meas hV0_meas n).mono (ℱ.le (n + 1))
    have hQc := (sgnAsympQclean_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
      vStar hX_meas hV0_meas n).mono (ℱ.le (n + 1))
    exact ((hQf.sub hQc).const_smul (Real.sqrt (n : ℝ))).neg.aestronglyMeasurable.aemeasurable
  have hW2_prob : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ μProb.real {ω | η ≤ ‖W2 n ω‖}) atTop (𝓝 0) :=
    fun η hη ↦ by
      have ht := tendsto_measureReal_sqrt_mul_Qfull_sub_Qclean_zero c hε μProb μ hν hν_sum Xseq V₀
        hβ0 hβ1 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth hvStar_orth
        hvStar_min hGpos hΓ_gt η hη
      refine ht.congr fun n ↦ ?_
      congr 1; ext ω; simp [W2]
  have hW3_meas : ∀ n, AEMeasurable (W3 n) μProb := fun n ↦ by
    have hU := (sgnAsympU_stronglyMeasurable c ε μ ν Xseq V₀ γ β vStar hc_meas hX_meas hV0_meas
      (n + 1)).mono (ℱ.le (n + 1))
    have hQf := (sgnAsympQfull_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
      vStar hX_meas hV0_meas n).mono (ℱ.le (n + 1))
    have hU1 := (sgnAsympU_stronglyMeasurable c ε μ ν Xseq V₀ γ β vStar hc_meas hX_meas hV0_meas
      1).mono (ℱ.le 1)
    let L : EuclideanSpace ℝ (Fin J) →L[ℝ] EuclideanSpace ℝ (Fin J) :=
      (pMat Γ 0 n).toEuclideanLin.toContinuousLinearMap
    have hLU1 := L.continuous.comp_stronglyMeasurable hU1
    have hD_sm : StronglyMeasurable (fun ω ↦ sgnAsympDeltaVec c ε μ ν Xseq V₀ γ β vStar n ω) := by
      by_cases hn0 : n = 0
      · subst hn0; simp [sgnAsympDeltaVec_def, stronglyMeasurable_const]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have heq : (fun ω ↦ sgnAsympDeltaVec c ε μ ν Xseq V₀ γ β vStar n ω) =
            fun ω ↦ L (sgnAsympU c ε μ ν Xseq V₀ γ β vStar 1 ω) -
              sgnAsympQfull c ε μ ν Xseq V₀ γ β vStar n ω -
              sgnAsympU c ε μ ν Xseq V₀ γ β vStar (n + 1) ω := by
          funext ω
          have hlin := sgnAsympU_eq_pMat_sub_Qfull_sub_DeltaVec hJ c ε μ hν hν_sum hc_aem Xseq V₀
            hγ.le β hV0_orth hvStar_orth hGpos hH_psd hΓpos hn1 ω
          dsimp only [G, H, Γ] at hlin L ⊢
          rw [hlin]
          simp only [L, LinearMap.coe_toContinuousLinearMap']
          abel
        rw [heq]
        exact (hLU1.sub hQf).sub hU
    exact ((hD_sm.const_smul (Real.sqrt (n : ℝ))).neg).aestronglyMeasurable.aemeasurable
  have hW3_prob : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ μProb.real {ω | η ≤ ‖W3 n ω‖}) atTop (𝓝 0) :=
    fun η hη ↦ by
      have hae0 := ae_tendsto_sqrt_mul_sgnAsympDeltaVec_zero c hε μProb μ hν hν_sum Xseq V₀ hβ0
        hβ1 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth hvStar_orth
        hvStar_min hGpos hΓ_gt
      have hae : ∀ᵐ ω ∂μProb, Tendsto (fun n ↦ W3 n ω) atTop (𝓝 0) :=
        hae0.mono fun ω hω ↦ by simpa only [W3, neg_zero] using hω.neg
      simpa only [dist_zero_right] using tendsto_measureReal_dist_ge_of_tendsto_ae hW3_meas hae hη
  have hadd1 := hQ_clt.add_of_tendstoInMeasure_zero hW1_meas hW1_prob
  have hadd2 := hadd1.add_of_tendstoInMeasure_zero hW2_meas hW2_prob
  have hadd3 := hadd2.add_of_tendstoInMeasure_zero hW3_meas hW3_prob
  have hU_clt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ)) • sgnAsympU c ε μ ν Xseq V₀ γ β vStar (n + 1) ω)
      atTop (id : EuclideanSpace ℝ (Fin J) → _) (fun _ ↦ μProb) μZ := by
    have hU_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦
        (Real.sqrt (n : ℝ)) • sgnAsympU c ε μ ν Xseq V₀ γ β vStar (n + 1) ω) μProb := fun n ↦
      (((sgnAsympU_stronglyMeasurable c ε μ ν Xseq V₀ γ β vStar hc_meas hX_meas hV0_meas
        (n + 1)).mono (ℱ.le (n + 1))).const_smul
          (Real.sqrt (n : ℝ))).aestronglyMeasurable.aemeasurable
    refine hadd3.congr_ae_eventually_eq hU_meas
      (ae_of_all _ fun ω ↦ Eventually.of_forall fun n ↦ ?_)
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, Real.sqrt_zero, zero_smul, W1, W2, W3, neg_zero, add_zero]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hlin := sgnAsympU_eq_pMat_sub_Qfull_sub_DeltaVec hJ c ε μ hν hν_sum hc_aem Xseq V₀
        hγ.le β hV0_orth hvStar_orth hGpos hH_psd hΓpos hn1 ω
      dsimp only [G, H, Γ] at hlin ⊢
      rw [hlin]
      dsimp only [W1, W2, W3]
      simp only [smul_sub, smul_neg]
      abel
  let Gpinv_sqrt := CFC.sqrt G.covariancePseudoInverse
  let A_seq : ℕ → Ω → Matrix (Fin J) (Fin J) ℝ := fun n _ ↦
    if n = 0 then Gpinv_sqrt else Real.sqrt (((n : ℝ) + 1) / (n : ℝ)) • Gpinv_sqrt
  have hA_meas : ∀ n, AEMeasurable (A_seq n) μProb := fun _ ↦ aemeasurable_const
  have hA_lim : ∀ᵐ ω ∂μProb, Tendsto (fun n ↦ A_seq n ω) atTop (𝓝 Gpinv_sqrt) := by
    refine ae_of_all _ fun _ ↦ ?_
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      field_simp [hn0]
    have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 1) := by
      simpa only [Real.sqrt_one] using hratio.sqrt
    have hsmul_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (((n : ℝ) + 1) / (n : ℝ)) • Gpinv_sqrt)
        atTop (𝓝 Gpinv_sqrt) := by
      simpa only [one_smul] using hsqrt_lim.smul (tendsto_const_nhds (x := Gpinv_sqrt))
    exact hsmul_lim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      simp [A_seq, Nat.ne_of_gt hn])
  have hcov_eq : Gpinv_sqrt * S_lim * Gpinv_sqrtᵀ = sgnAsympCov G H := by
    have hGp_psd : Gpinv_sqrt.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
    have hGp_tr : Gpinv_sqrtᵀ = Gpinv_sqrt := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hGp_psd.isHermitian.eq]
    rw [hGp_tr, sgnAsympCov_def]
  have hslut := tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae hS_psd hU_clt
    (HasLaw.id (μ := μZ)) hA_meas hA_lim (hcov_eq.symm ▸ hY)
  have hV_shift_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦
      (Real.sqrt ((n + 1 : ℕ) : ℝ)) • (sgnV c ε ν Xseq V₀ 0 γ β (n + 1) ω - vStar)) μProb :=
    fun n ↦ by
      have hsm := ((stronglyAdapted_sgnV c ε ν Xseq V₀ 0 γ β hc_meas hX_meas hV0_meas
        (n + 1)).mono (ℱ.le (n + 1))).sub (stronglyMeasurable_const (b := vStar))
      exact (hsm.const_smul (Real.sqrt ((n + 1 : ℕ) : ℝ))).aestronglyMeasurable.aemeasurable
  have hmul_id : Gpinv_sqrt * CFC.sqrt G = projJ J :=
    cfc_sqrt_covariancePseudoInverse_mul_cfc_sqrt hG_psd hGv hGpos
  have hV_shift_clt : TendstoInDistribution (fun n ω ↦
        (Real.sqrt ((n + 1 : ℕ) : ℝ)) • (sgnV c ε ν Xseq V₀ 0 γ β (n + 1) ω - vStar))
      atTop Y (fun _ ↦ μProb) P' := by
    refine hslut.congr_ae_eventually_eq hV_shift_meas (ae_of_all _ fun ω ↦ ?_)
    refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hV_orth : sgnV c ε ν Xseq V₀ 0 γ β (n + 1) ω - vStar ∈ vJOrth J :=
      (vJOrth J).sub_mem (sgnV_mem_vJOrth hJ c ε ν Xseq V₀ 0 γ β hV0_orth (n + 1) ω) hvStar_orth
    have hPV : (projJ J).toEuclideanLin (sgnV c ε ν Xseq V₀ 0 γ β (n + 1) ω - vStar) =
        sgnV c ε ν Xseq V₀ 0 γ β (n + 1) ω - vStar :=
      (projJ_mulVec_eq_self_iff hJ _).mpr hV_orth
    have hG_back : Gpinv_sqrt.toEuclideanLin (sgnAsympU c ε μ ν Xseq V₀ γ β vStar (n + 1) ω) =
        sgnV c ε ν Xseq V₀ 0 γ β (n + 1) ω - vStar := by
      rw [sgnAsympU_def]
      calc Gpinv_sqrt.toEuclideanLin ((CFC.sqrt G).toEuclideanLin
            (sgnV c ε ν Xseq V₀ 0 γ β (n + 1) ω - vStar))
          = (Gpinv_sqrt * CFC.sqrt G).toEuclideanLin
              (sgnV c ε ν Xseq V₀ 0 γ β (n + 1) ω - vStar) := by
            simp [G, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = sgnV c ε ν Xseq V₀ 0 γ β (n + 1) ω - vStar := by rw [hmul_id, hPV]
    have hA_eq : (A_seq n ω).toEuclideanLin
        ((Real.sqrt (n : ℝ)) • sgnAsympU c ε μ ν Xseq V₀ γ β vStar (n + 1) ω) =
        (Real.sqrt (((n : ℝ) + 1) / (n : ℝ)) * Real.sqrt (n : ℝ)) •
          Gpinv_sqrt.toEuclideanLin (sgnAsympU c ε μ ν Xseq V₀ γ β vStar (n + 1) ω) := by
      simp only [A_seq, hn0, ↓reduceIte, map_smul]
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply, Matrix.mulVec, dotProduct]
      ring
    have hsqrt_mul : Real.sqrt (((n : ℝ) + 1) / (n : ℝ)) * Real.sqrt (n : ℝ) =
        Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn_pos.ne']
      push_cast; rfl
    rw [hA_eq, hG_back, hsqrt_mul]
  have hV_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦
      (Real.sqrt (n : ℝ)) • (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar)) μProb := fun n ↦ by
    have hsm := ((stronglyAdapted_sgnV c ε ν Xseq V₀ 0 γ β hc_meas hX_meas hV0_meas n).mono
      (ℱ.le n)).sub (stronglyMeasurable_const (b := vStar))
    exact (hsm.const_smul (Real.sqrt (n : ℝ))).aestronglyMeasurable.aemeasurable
  refine ⟨hV_meas, hY.aemeasurable, ?_⟩
  exact (Filter.tendsto_add_atTop_iff_nat 1 (f := fun n : ℕ ↦
    (⟨μProb.map fun ω ↦ (Real.sqrt (n : ℝ)) •
      (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin J))))).mp hV_shift_clt.tendsto

/-- **Asymptotic normality `\eqref{eq:anVn}` under the repaired keystone condition**:
`√n (V̂_n - v*) → N(0, Σ_ε(v*))` in distribution. -/
theorem tendstoInDistribution_sqrt_mul_sgnV_sub {X Ω Ω' : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] [MeasurableSpace Ω'] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ}
    (hε : 0 < ε) (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X)
    [IsProbabilityMeasure μ] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {γ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hγ : 0 < γ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_L2 : MemLp V₀ 2 μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hcond :
      let hJ : 0 < J := Nat.pos_of_ne_zero fun hz ↦ by subst hz; simp at hν_sum
      Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν ≤
        (1 + ε) * orthLambdaMin (hessHEps c ε μ ν vStar))
    {Y : Ω' → EuclideanSpace ℝ (Fin J)}
    (hY : HasLaw Y (multivariateGaussian 0
      (sgnAsympCov (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar))) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ)) •
        (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar))
      atTop Y (fun _ ↦ μProb) P' := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hgrad0 : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar_min
  have hΓ_ge1 := one_le_orthLambdaMin_gammaMatrix_at_minimizer hJ2 c hε μ hν hν_sum hc_aem
    hgrad0 hGpos hcond
  exact tendstoInDistribution_sqrt_mul_sgnV_sub_of_half_lt_gamma c hε μProb μ hν hν_sum Xseq V₀
    hβ0 hβ1 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas (hV0_L2.integrable one_le_two)
    hV0_orth hvStar_orth hvStar_min hGpos (by linarith) hY

end IterateCLT

end Papers.arxiv_2107_05291

