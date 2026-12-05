module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunava Naha, André Teixeira,
   Anders Ahlén, Subhrakanti Dey, "Quickest Detection of Deception Attacks in Networked
   Control Systems with Physical Watermarking", arXiv:2101.01466 (v1),
   https://arxiv.org/abs/2101.01466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01466.MimoDefs
public import Papers.arxiv_2101_01466.DetectionDelay
public import Papers.arxiv_2101_01466.MimoCusum
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# MIMO Kullback–Leibler Divergences, Asymptotic SADD, and Optimality Gap

Lean 4 formalization of the closed-form Kullback–Leibler divergences for the optimal and
sub-optimal MIMO physical-watermarking CUSUM detectors, the asymptotic minimax detection delay
specialization (including a direct a.e.-LLN lower bound for the sub-optimal CUSUM stopping time
that requires no true-likelihood-ratio `hllr` change-of-measure assumption; see
`Papers.«arxiv-2101.01466».MimoSaddWitness` for a genuinely non-i.i.d. witness where `hllr` fails),
and the Loewner determinant optimality-gap comparison (together with counterexamples documenting
the missing `1/2` factor and equality boundary) from `arXiv:2101.01466v1`, proved under standard
Lean axioms.

## Main declarations

- **MIMO Expected & Joint Kullback–Leibler Divergences**:
  `vecSecondMoment_add_of_isVecUncorrelated`, `toReal_klDiv_multivariateGaussian_zero_right`,
  `integrable_toReal_klDiv_multivariateGaussian_cond`,
  `integral_toReal_klDiv_multivariateGaussian_eq_optCusumExpectedKLD`,
  `klDiv_multivariateGaussian_prod_watermark`,
  `integral_toReal_klDiv_prod_watermark_eq_optCusumExpectedKLD`, `det_normalJointCov`,
  `posDef_normalJointCov`, `attackJointCov_eq_shear_conj`, `det_attackJointCov`,
  `posSemidef_attackJointCov`, `posDef_attackJointCov`, `log_det_normalJointCov_div_attackJointCov`,
  `trace_inv_normalJointCov_mul_attackJointCov`,
  `toReal_klDiv_multivariateGaussian_joint_eq_suboptCusumKLD`,
  `suboptCusumKLD_eq_optCusumExpectedKLD_schur`,
  `integrable_toReal_klDiv_multivariateGaussian_subopt_cond`,
  `integral_toReal_klDiv_subopt_cond_eq_suboptCusumKLD`,
  `tendsto_supAvgDetectionDelay_optCusum_div_log`,
  `eventually_le_supAvgDetectionDelayENNReal_cusumStoppingTime_of_tendsto_ae`,
  `tendsto_supAvgDetectionDelay_cusumStoppingTime_div_log_of_tendsto_ae`,
  `measurable_suboptCusumLLR`, `tendsto_supAvgDetectionDelay_suboptCusum_div_log`.
- **Optimality Gap & Loewner Determinant Monotonicity**:
  `optCusumExpectedKLD_sub_optCusumExpectedKLD`, `optCusumExpectedKLD_sub_suboptCusumKLD`,
  `det_le_det_of_sub_posSemidef`, `det_lt_det_iff_ne_of_sub_posSemidef`,
  `optCusumExpectedKLD_sub_suboptCusumKLD_nonneg`, `optCusumExpectedKLD_sub_suboptCusumKLD_pos_iff`,
  `exists_optimalityGap_missing_half_counterexample`, `exists_optimalityGap_eq_zero_counterexample`.

## Source correspondence

Compiled source `physical_watermarking_vector_case.tex`:
- `\label{th:th_kld}`, `\label{eqn:opt_kld}`, `\label{eqn:subopt_kld}`, `\label{eqn:I_eq_kld}`,
  `\label{ref:opt_SADD}`, `\label{ref:subopt_SADD}`, `\label{apdx:kld_mimo}`,
  `\label{eqn:sigma_sq_gamma_dep_apn}`, `\label{eqn:opt_kld_apn}`, `\label{eqn:kld_full_apn}`,
  `\label{eqn:det_Sigma_gamma_e}`, `\label{eqn:det_Sigma_gamma_e_attack}`,
  `\label{eqn:log_sigam_apn}`, `\label{eqn:tr_sigma_sq_gamma_apndx}`, `\label{eqn:subopt_kld_apn}`:
  `vecSecondMoment_add_of_isVecUncorrelated`,
  `integral_toReal_klDiv_multivariateGaussian_eq_optCusumExpectedKLD`,
  `klDiv_multivariateGaussian_prod_watermark`,
  `integral_toReal_klDiv_prod_watermark_eq_optCusumExpectedKLD`, `det_normalJointCov`,
  `det_attackJointCov`, `posDef_attackJointCov`, `trace_inv_normalJointCov_mul_attackJointCov`,
  `toReal_klDiv_multivariateGaussian_joint_eq_suboptCusumKLD`,
  `integral_toReal_klDiv_subopt_cond_eq_suboptCusumKLD`,
  `tendsto_supAvgDetectionDelay_optCusum_div_log`,
  `eventually_le_supAvgDetectionDelayENNReal_cusumStoppingTime_of_tendsto_ae`,
  `tendsto_supAvgDetectionDelay_cusumStoppingTime_div_log_of_tendsto_ae`,
  `measurable_suboptCusumLLR`, `tendsto_supAvgDetectionDelay_suboptCusum_div_log`.
- Optimality-gap corollary following `\label{th:th_kld}`: `optCusumExpectedKLD_sub_suboptCusumKLD`,
  `det_le_det_of_sub_posSemidef`, `det_lt_det_iff_ne_of_sub_posSemidef`,
  `optCusumExpectedKLD_sub_suboptCusumKLD_nonneg`, `optCusumExpectedKLD_sub_suboptCusumKLD_pos_iff`,
  `exists_optimalityGap_missing_half_counterexample`, `exists_optimalityGap_eq_zero_counterexample`.

## Formalization notes

- In the corollary immediately following `\label{th:th_kld}` (`arXiv:2101.01466v1`, p. 6),
  subtracting `\label{eqn:subopt_kld}` from `\label{eqn:opt_kld}` yields
  $\frac{1}{2}\log(|\Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top| / |Q_a|)$ rather
  than $\log(|\Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top| / |Q_a|)$, and the gap is
  nonnegative in general (`≥ 0`), being strictly positive if and only if
  $\Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top \ne Q_a$
  (for example, when $A_a = 0$ and $C(A + B L) = 0$, the Schur complement equals $Q_a$ and the
  gap vanishes). Both discrepancies are witnessed on controllable, observable `Fin 2` MIMO
  stabilizing LQG systems in `exists_optimalityGap_missing_half_counterexample` and
  `exists_optimalityGap_eq_zero_counterexample`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2101_01466

/-! ### 1. MIMO Optimal and Sub-Optimal CUSUM Kullback–Leibler Divergences -/

private lemma inner_neg_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (v : ι → ℝ) :
    ⟪(0 : EuclideanSpace ℝ ι) - WithLp.toLp 2 v,
      B.toEuclideanLin ((0 : EuclideanSpace ℝ ι) - WithLp.toLp 2 v)⟫ =
      v ⬝ᵥ (B *ᵥ v) := by
  rw [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg,
    EuclideanSpace.inner_eq_star_dotProduct]
  change star (B *ᵥ v) ⬝ᵥ v = v ⬝ᵥ (B *ᵥ v)
  rw [star_trivial, dotProduct_comm]

private lemma integrable_dotProduct_mulVec_of_memLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (B : Matrix ι ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) :
    Integrable (fun ω ↦ X ω ⬝ᵥ (B *ᵥ X ω)) μ := by
  have hpt : (fun ω ↦ X ω ⬝ᵥ (B *ᵥ X ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, B i j * (X ω j * X ω i) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      ((hX j).integrable_mul (hX i)).const_mul (B i j)

section SecondMomentAdd
variable {Ω nm : Type*} [MeasurableSpace Ω]

/-- Raw second-moment decomposition $\mathbb{E}[(w_a + \mu)(w_a + \mu)^\top] = Q_a +
\mathbb{E}[\mu \mu^\top]$ for uncorrelated zero-mean $L^2(\mu)$ random vectors with
$\mathrm{Cov}(w_a) = Q_a$. -/
theorem vecSecondMoment_add_of_isVecUncorrelated {μ : Measure Ω} [IsProbabilityMeasure μ]
    {wa μ_cond : Ω → nm → ℝ} {Qa : Matrix nm nm ℝ}
    (hwa_lp : ∀ i, MemLp (fun ω ↦ wa ω i) 2 μ)
    (hμ_lp : ∀ i, MemLp (fun ω ↦ μ_cond ω i) 2 μ)
    (hwa_mean : vecMean μ wa = 0) (hμ_mean : vecMean μ μ_cond = 0)
    (hwa_cov : vecCov μ wa = Qa) (huncorr : IsVecUncorrelated μ wa μ_cond) :
    vecSecondMoment μ (fun ω ↦ wa ω + μ_cond ω) = Qa + vecSecondMoment μ μ_cond := by
  have hadd_lp : ∀ i, MemLp (fun ω ↦ (wa ω + μ_cond ω) i) 2 μ :=
    fun i ↦ (hwa_lp i).add (hμ_lp i)
  have hadd_mean : vecMean μ (fun ω ↦ wa ω + μ_cond ω) = 0 := by
    rw [vecMean_add (fun i ↦ (hwa_lp i).integrable one_le_two)
      (fun i ↦ (hμ_lp i).integrable one_le_two), hwa_mean, hμ_mean, add_zero]
  rw [vecSecondMoment_eq_secondMomentMatrix (X := fun ω ↦ wa ω + μ_cond ω) hadd_lp, hadd_mean,
    vecCov_add_of_isVecUncorrelated hwa_lp hμ_lp huncorr, hwa_cov,
    vecSecondMoment_eq_secondMomentMatrix hμ_lp, hμ_mean]
  ext i j
  simp [secondMomentMatrix_apply]

end SecondMomentAdd

section ExpectedConditionalKLD
variable {Ω nm np : Type*} [MeasurableSpace Ω] [Fintype nm] [DecidableEq nm]

/-- Pointwise real Kullback–Leibler divergence from $\mathcal{N}(v, Q_a)$ to
$\mathcal{N}(0, \Sigma_\gamma)$ for positive-definite $Q_a$ and $\Sigma_\gamma$. -/
theorem toReal_klDiv_multivariateGaussian_zero_right (v : nm → ℝ)
    {Qa Sγ : Matrix nm nm ℝ} (hQa : Qa.PosDef) (hSγ : Sγ.PosDef) :
    (klDiv (multivariateGaussian (WithLp.toLp 2 v) Qa) (multivariateGaussian 0 Sγ)).toReal =
      2⁻¹ * (Real.log (Sγ.det / Qa.det) - (Fintype.card nm : ℝ) +
        (Sγ⁻¹ * Qa).trace + v ⬝ᵥ (Sγ⁻¹ *ᵥ v)) := by
  rw [toReal_klDiv_multivariateGaussian _ _ hQa hSγ,
    inner_neg_toEuclideanLin_eq_dotProduct Sγ⁻¹ v]

/-- Integrability of the conditional Gaussian Kullback–Leibler divergence
$\omega \mapsto D(\mathcal{N}(\mu(\omega), Q_a) \Vert \mathcal{N}(0, \Sigma_\gamma))$ for an
$L^2(\mu)$ random mean vector $\mu$. -/
theorem integrable_toReal_klDiv_multivariateGaussian_cond {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Qa Sγ : Matrix nm nm ℝ} (hQa : Qa.PosDef) (hSγ : Sγ.PosDef)
    {μ_cond : Ω → nm → ℝ} (hμ_lp : ∀ i, MemLp (fun ω ↦ μ_cond ω i) 2 μ) :
    Integrable (fun ω ↦
      (klDiv (multivariateGaussian (WithLp.toLp 2 (μ_cond ω)) Qa)
        (multivariateGaussian 0 Sγ)).toReal) μ := by
  have heq : (fun ω ↦ (klDiv (multivariateGaussian (WithLp.toLp 2 (μ_cond ω)) Qa)
      (multivariateGaussian 0 Sγ)).toReal) = fun ω ↦
      2⁻¹ * ((Real.log (Sγ.det / Qa.det) - (Fintype.card nm : ℝ) + (Sγ⁻¹ * Qa).trace) +
        μ_cond ω ⬝ᵥ (Sγ⁻¹ *ᵥ μ_cond ω)) :=
    funext fun ω ↦ toReal_klDiv_multivariateGaussian_zero_right (μ_cond ω) hQa hSγ
  rw [heq]
  exact ((integrable_const _).add (integrable_dotProduct_mulVec_of_memLp Sγ⁻¹ hμ_lp)).const_mul 2⁻¹

/-- **Expected Kullback–Leibler divergence of the optimal MIMO CUSUM detector**: whenever
$Q_a + \mathbb{E}_\mu[\mu_{\mathrm{cond}} \mu_{\mathrm{cond}}^\top] = \Sigma_{\widetilde{\gamma}}$,
the expected conditional Gaussian KL divergence equals
`optCusumExpectedKLD Sγ Sγ_tilde Qa`. -/
theorem integral_toReal_klDiv_multivariateGaussian_eq_optCusumExpectedKLD {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Qa Sγ Sγ_tilde : Matrix nm nm ℝ}
    (hQa : Qa.PosDef) (hSγ : Sγ.PosDef) {μ_cond : Ω → nm → ℝ}
    (hμ_lp : ∀ i, MemLp (fun ω ↦ μ_cond ω i) 2 μ)
    (hcov : Qa + vecSecondMoment μ μ_cond = Sγ_tilde) :
    ∫ ω, (klDiv (multivariateGaussian (WithLp.toLp 2 (μ_cond ω)) Qa)
        (multivariateGaussian 0 Sγ)).toReal ∂μ =
      optCusumExpectedKLD Sγ Sγ_tilde Qa := by
  let c : ℝ := Real.log (Sγ.det / Qa.det) - (Fintype.card nm : ℝ) + (Sγ⁻¹ * Qa).trace
  have hquad_int := integrable_dotProduct_mulVec_of_memLp Sγ⁻¹ hμ_lp
  have hpt : ∀ ω, (klDiv (multivariateGaussian (WithLp.toLp 2 (μ_cond ω)) Qa)
      (multivariateGaussian 0 Sγ)).toReal = 2⁻¹ * (c + μ_cond ω ⬝ᵥ (Sγ⁻¹ *ᵥ μ_cond ω)) :=
    fun ω ↦ toReal_klDiv_multivariateGaussian_zero_right (μ_cond ω) hQa hSγ
  have hlog : Real.log (Sγ.det / Qa.det) = -Real.log (Qa.det / Sγ.det) := by
    rw [Real.log_div hSγ.det_pos.ne' hQa.det_pos.ne',
      Real.log_div hQa.det_pos.ne' hSγ.det_pos.ne']
    ring
  have htr : (Sγ⁻¹ * Qa).trace + (Sγ⁻¹ * vecSecondMoment μ μ_cond).trace =
      (Sγ⁻¹ * Sγ_tilde).trace := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, hcov]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    integral_add (integrable_const c) hquad_int, integral_const, probReal_univ, one_smul,
    integral_dotProduct_mulVec_eq_trace_vecSecondMoment Sγ⁻¹ hμ_lp, optCusumExpectedKLD_def]
  dsimp only [c]
  linarith [hlog, htr]

/-- Product-measure invariance of relative entropy when adjoining a common independent watermark
law `multivariateGaussian 0 Se` (valid for arbitrary, possibly singular `Se`). -/
theorem klDiv_multivariateGaussian_prod_watermark [Fintype np] [DecidableEq np]
    (m : EuclideanSpace ℝ nm) (Qa Sγ : Matrix nm nm ℝ) (Se : Matrix np np ℝ) :
    klDiv ((multivariateGaussian m Qa).prod (multivariateGaussian 0 Se))
        ((multivariateGaussian 0 Sγ).prod (multivariateGaussian 0 Se)) =
      klDiv (multivariateGaussian m Qa) (multivariateGaussian 0 Sγ) := by
  rw [Measure.klDiv_prod_left, measure_univ, one_mul]

/-- Joint innovation-and-watermark conditional KL expectation equals
`optCusumExpectedKLD Sγ Sγ_tilde Qa` for arbitrary watermark covariance `Se`. -/
theorem integral_toReal_klDiv_prod_watermark_eq_optCusumExpectedKLD [Fintype np] [DecidableEq np]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Qa Sγ Sγ_tilde : Matrix nm nm ℝ}
    (hQa : Qa.PosDef) (hSγ : Sγ.PosDef) (Se : Matrix np np ℝ) {μ_cond : Ω → nm → ℝ}
    (hμ_lp : ∀ i, MemLp (fun ω ↦ μ_cond ω i) 2 μ)
    (hcov : Qa + vecSecondMoment μ μ_cond = Sγ_tilde) :
    ∫ ω, (klDiv
        ((multivariateGaussian (WithLp.toLp 2 (μ_cond ω)) Qa).prod (multivariateGaussian 0 Se))
        ((multivariateGaussian 0 Sγ).prod (multivariateGaussian 0 Se))).toReal ∂μ =
      optCusumExpectedKLD Sγ Sγ_tilde Qa := by
  simp_rw [klDiv_multivariateGaussian_prod_watermark]
  exact integral_toReal_klDiv_multivariateGaussian_eq_optCusumExpectedKLD hQa hSγ hμ_lp hcov

end ExpectedConditionalKLD

section JointPosDef
variable {nx np nm : Type*}

/-- Positive definiteness of `normalJointCov Sγ Se` when `Sγ` and `Se` are positive definite. -/
theorem posDef_normalJointCov [Finite nm] [Finite np] {Sγ : Matrix nm nm ℝ} {Se : Matrix np np ℝ}
    (hSγ : Sγ.PosDef) (hSe : Se.PosDef) : (normalJointCov Sγ Se).PosDef := by
  classical
  have := Fintype.ofFinite nm
  have := Fintype.ofFinite np
  let _ : Invertible Se := hSe.isUnit.invertible
  have hpsd : (normalJointCov Sγ Se).PosSemidef := by
    rw [normalJointCov_def, show (0 : Matrix np nm ℝ) = (0 : Matrix nm np ℝ)ᴴ by simp,
      hSe.fromBlocks₂₂]
    simpa using hSγ.posSemidef
  exact hpsd.posDef_iff_det_ne_zero.mpr <| by
    rw [normalJointCov_def, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hSγ.det_pos.ne' hSe.det_pos.ne'

/-- Block-shear congruence factorization expressing `attackJointCov C B Sγ_tilde Se` as
$L_{\mathrm{shear}} \, \mathrm{diag}(\Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top,
\Sigma_e) \, L_{\mathrm{shear}}^\top$ without any invertibility hypothesis on `Se`. -/
theorem attackJointCov_eq_shear_conj [Fintype nx] [Fintype np] [DecidableEq np]
    [Fintype nm] [DecidableEq nm] (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ) :
    let L_shear : Matrix (nm ⊕ np) (nm ⊕ np) ℝ := Matrix.fromBlocks 1 (-(C * B)) 0 1
    L_shear * Matrix.fromBlocks (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ) 0 0 Se * L_shearᵀ =
      attackJointCov C B Sγ_tilde Se := by
  dsimp only
  rw [attackJointCov_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_neg,
    Matrix.transpose_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_zero, zero_add, Matrix.mul_assoc]
  congr 1
  simp only [← Matrix.mul_assoc, sub_add_cancel]

/-- Positive semidefiniteness of `attackJointCov C B Sγ_tilde Se` whenever its Schur complement
`Sγ_tilde - C * B * Se * Bᵀ * Cᵀ` and `Se` are positive semidefinite. -/
theorem posSemidef_attackJointCov [Fintype nx] [Fintype np] [Finite nm]
    {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ} {Sγ_tilde : Matrix nm nm ℝ}
    {Se : Matrix np np ℝ} (hSξ : (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).PosSemidef)
    (hSe : Se.PosSemidef) : (attackJointCov C B Sγ_tilde Se).PosSemidef := by
  classical
  have := Fintype.ofFinite nm
  have hdiag : (Matrix.fromBlocks (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ) 0 0 Se).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hSξ.1.eq, hSe.1.eq]
      simp
    · have hquad : star x ⬝ᵥ
          (Matrix.fromBlocks (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ) 0 0 Se *ᵥ x) =
          star (x ∘ Sum.inl) ⬝ᵥ ((Sγ_tilde - C * B * Se * Bᵀ * Cᵀ) *ᵥ (x ∘ Sum.inl)) +
            star (x ∘ Sum.inr) ⬝ᵥ (Se *ᵥ (x ∘ Sum.inr)) := by
        simp [dotProduct, Matrix.mulVec, Matrix.fromBlocks]
      rw [hquad]
      exact add_nonneg (hSξ.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
        (hSe.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
  rw [← attackJointCov_eq_shear_conj C B Sγ_tilde Se]
  exact hdiag.mul_mul_conjTranspose_same (Matrix.fromBlocks 1 (-(C * B)) 0 1)

/-- Positive definiteness of `attackJointCov C B Sγ_tilde Se` when its Schur complement
`Sγ_tilde - C * B * Se * Bᵀ * Cᵀ` and `Se` are positive definite. -/
theorem posDef_attackJointCov [Fintype nx] [Fintype np] [Finite nm]
    {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ} {Sγ_tilde : Matrix nm nm ℝ}
    {Se : Matrix np np ℝ} (hSξ : (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).PosDef)
    (hSe : Se.PosDef) : (attackJointCov C B Sγ_tilde Se).PosDef := by
  classical
  have := Fintype.ofFinite nm
  refine (posSemidef_attackJointCov hSξ.posSemidef hSe.posSemidef).posDef_iff_det_ne_zero.mpr ?_
  rw [← attackJointCov_eq_shear_conj C B Sγ_tilde Se, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, one_mul, one_mul, mul_one]
  exact mul_ne_zero hSξ.det_pos.ne' hSe.det_pos.ne'

/-- `suboptCusumKLD C B Sγ Sγ_tilde Se` coincides algebraically with `optCusumExpectedKLD`
evaluated at the Schur-complement covariance `Sγ_tilde - C * B * Se * Bᵀ * Cᵀ`. -/
theorem suboptCusumKLD_eq_optCusumExpectedKLD_schur [Fintype nx] [Fintype np]
    [Fintype nm] [DecidableEq nm] (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ) :
    suboptCusumKLD C B Sγ Sγ_tilde Se =
      optCusumExpectedKLD Sγ Sγ_tilde (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ) := by
  rw [suboptCusumKLD_def, optCusumExpectedKLD_def]

end JointPosDef

section JointDetAndTrace
variable {nx np nm : Type*} [Fintype nx] [Fintype np] [DecidableEq np]
  [Fintype nm] [DecidableEq nm]

/-- Determinant factorization $|\Sigma_{\gamma_e}| = |\Sigma_\gamma| \, |\Sigma_e|$ for the
pre-attack block-diagonal joint covariance `normalJointCov`. -/
theorem det_normalJointCov (Sγ : Matrix nm nm ℝ) (Se : Matrix np np ℝ) :
    (normalJointCov Sγ Se).det = Sγ.det * Se.det := by
  rw [normalJointCov_def, Matrix.det_fromBlocks_zero₂₁]

/-- Schur-complement determinant identity
$|\Sigma_{\widetilde{\gamma}_e}| = |\Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top| \,
|\Sigma_e|$, valid unconditionally for all `Sγ_tilde` and `Se`. -/
theorem det_attackJointCov (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ) :
    (attackJointCov C B Sγ_tilde Se).det =
      (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).det * Se.det := by
  rw [← attackJointCov_eq_shear_conj C B Sγ_tilde Se, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, one_mul, one_mul, mul_one]

/-- Log-determinant ratio cancellation
$\log(|\Sigma_{\gamma_e}| / |\Sigma_{\widetilde{\gamma}_e}|) =
-\log(|\Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top| / |\Sigma_\gamma|)$ when
`Sγ`, `Se`, and the Schur complement are positive definite. -/
theorem log_det_normalJointCov_div_attackJointCov {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ}
    {Sγ Sγ_tilde : Matrix nm nm ℝ} {Se : Matrix np np ℝ}
    (hSγ : Sγ.PosDef) (hSξ : (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).PosDef) (hSe : Se.PosDef) :
    Real.log ((normalJointCov Sγ Se).det / (attackJointCov C B Sγ_tilde Se).det) =
      -Real.log ((Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).det / Sγ.det) := by
  rw [det_normalJointCov, det_attackJointCov,
    mul_div_mul_right _ _ hSe.det_pos.ne',
    Real.log_div hSγ.det_pos.ne' hSξ.det_pos.ne',
    Real.log_div hSξ.det_pos.ne' hSγ.det_pos.ne']
  ring

/-- Block trace identity $\mathrm{tr}(\Sigma_{\gamma_e}^{-1} \Sigma_{\widetilde{\gamma}_e}) =
\mathrm{tr}(\Sigma_\gamma^{-1} \Sigma_{\widetilde{\gamma}}) + p$ for positive-definite `Sγ` and
`Se`. -/
theorem trace_inv_normalJointCov_mul_attackJointCov (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    {Sγ : Matrix nm nm ℝ} (Sγ_tilde : Matrix nm nm ℝ) {Se : Matrix np np ℝ}
    (hSγ : Sγ.PosDef) (hSe : Se.PosDef) :
    ((normalJointCov Sγ Se)⁻¹ * attackJointCov C B Sγ_tilde Se).trace =
      (Sγ⁻¹ * Sγ_tilde).trace + (Fintype.card np : ℝ) := by
  rw [normalJointCov_def, attackJointCov_def,
    Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff Sγ 0 Se (iff_of_true hSγ.isUnit hSe.isUnit)]
  simp only [Matrix.mul_zero, Matrix.zero_mul, neg_zero, Matrix.fromBlocks_multiply,
    add_zero, zero_add]
  rw [Matrix.nonsing_inv_mul Se (isUnit_iff_ne_zero.mpr hSe.det_pos.ne')]
  simp [Matrix.trace]

/-- **Kullback–Leibler divergence of the sub-optimal MIMO CUSUM detector**: for positive-definite
`Sγ`, `Se`, and Schur complement `Sγ_tilde - C * B * Se * Bᵀ * Cᵀ`, the KL divergence between the
zero-mean joint Gaussian laws of $(\widetilde{\gamma}_k, e_{k-1})$ and $(\gamma_k, e_{k-1})$
equals `suboptCusumKLD C B Sγ Sγ_tilde Se`. -/
theorem toReal_klDiv_multivariateGaussian_joint_eq_suboptCusumKLD
    {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ} {Sγ Sγ_tilde : Matrix nm nm ℝ}
    {Se : Matrix np np ℝ} (hSγ : Sγ.PosDef)
    (hSξ : (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).PosDef) (hSe : Se.PosDef) :
    (klDiv (multivariateGaussian 0 (attackJointCov C B Sγ_tilde Se))
        (multivariateGaussian 0 (normalJointCov Sγ Se))).toReal =
      suboptCusumKLD C B Sγ Sγ_tilde Se := by
  rw [toReal_klDiv_multivariateGaussian_same_mean 0 (posDef_attackJointCov hSξ hSe)
      (posDef_normalJointCov hSγ hSe),
    log_det_normalJointCov_div_attackJointCov hSγ hSξ hSe,
    trace_inv_normalJointCov_mul_attackJointCov C B Sγ_tilde hSγ hSe,
    Fintype.card_sum, Nat.cast_add, suboptCusumKLD_def]
  ring

private lemma memLp_ofLp_multivariateGaussian_zero (Se : Matrix np np ℝ) (i : np) :
    MemLp (fun e : EuclideanSpace ℝ np ↦ WithLp.ofLp e i) 2 (multivariateGaussian 0 Se) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ np →L[ℝ] ℝ).comp_memLp'
    (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 Se))

private lemma vecSecondMoment_neg_mulVec_multivariateGaussian_zero {κ : Type*}
    (C : Matrix κ nx ℝ) (B : Matrix nx np ℝ) {Se : Matrix np np ℝ} (hSe : Se.PosSemidef) :
    vecSecondMoment (multivariateGaussian 0 Se)
        (fun e : EuclideanSpace ℝ np ↦ -((C * B) *ᵥ WithLp.ofLp e)) =
      C * B * Se * Bᵀ * Cᵀ := by
  let P_e : Measure (EuclideanSpace ℝ np) := multivariateGaussian 0 Se
  have hE_lp : ∀ i : np, MemLp (fun e : EuclideanSpace ℝ np ↦ WithLp.ofLp e i) 2 P_e :=
    memLp_ofLp_multivariateGaussian_zero Se
  have hE_mean : vecMean P_e (fun e : EuclideanSpace ℝ np ↦ WithLp.ofLp e) = 0 := by
    ext i; simp [vecMean_apply, P_e, integral_eval_multivariateGaussian]
  have hE_cov : vecCov P_e (fun e : EuclideanSpace ℝ np ↦ WithLp.ofLp e) = Se := by
    ext i j; simpa [vecCov_apply, P_e] using covariance_eval_multivariateGaussian hSe i j
  have hE_sec : vecSecondMoment P_e (fun e : EuclideanSpace ℝ np ↦ WithLp.ofLp e) = Se := by
    rw [vecSecondMoment_eq_secondMomentMatrix hE_lp, hE_mean, hE_cov]
    ext i j; simp [secondMomentMatrix_apply]
  have hneg : (fun e : EuclideanSpace ℝ np ↦ -((C * B) *ᵥ WithLp.ofLp e)) =
      fun e ↦ (-(C * B)) *ᵥ WithLp.ofLp e := funext fun e ↦ (Matrix.neg_mulVec _ _).symm
  rw [hneg, vecSecondMoment_mulVec (-(C * B)) hE_lp, hE_sec, Matrix.transpose_neg,
    Matrix.transpose_mul]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- Integrability of the watermark-conditioned Gaussian KL divergence under
`multivariateGaussian 0 Se` for arbitrary positive-semidefinite (possibly singular) `Se`. -/
theorem integrable_toReal_klDiv_multivariateGaussian_subopt_cond
    {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ} {Sγ Sγ_tilde : Matrix nm nm ℝ}
    {Se : Matrix np np ℝ} (hSγ : Sγ.PosDef)
    (hSξ : (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).PosDef) :
    Integrable (fun e : EuclideanSpace ℝ np ↦
      (klDiv (multivariateGaussian (WithLp.toLp 2 (-((C * B) *ᵥ WithLp.ofLp e)))
          (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ))
        (multivariateGaussian 0 Sγ)).toReal) (multivariateGaussian 0 Se) := by
  have hlp : ∀ i : nm, MemLp (fun e : EuclideanSpace ℝ np ↦
      (-((C * B) *ᵥ WithLp.ofLp e)) i) 2 (multivariateGaussian 0 Se) := fun i ↦ by
    simpa only [Matrix.neg_mulVec] using
      memLp_mulVec (-(C * B)) (memLp_ofLp_multivariateGaussian_zero Se) i
  exact integrable_toReal_klDiv_multivariateGaussian_cond hSξ hSγ hlp

/-- **Degenerate-watermark sub-optimal KLD identity**: for arbitrary positive-semidefinite
`Se` (including rank-one optimal watermarks), positive-definite `Sγ`, and positive-definite Schur
complement `Sγ_tilde - C * B * Se * Bᵀ * Cᵀ`, the expectation over `e ~ multivariateGaussian 0 Se`
of the conditional Gaussian KL divergence equals `suboptCusumKLD C B Sγ Sγ_tilde Se`. -/
theorem integral_toReal_klDiv_subopt_cond_eq_suboptCusumKLD
    {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ} {Sγ Sγ_tilde : Matrix nm nm ℝ}
    {Se : Matrix np np ℝ} (hSγ : Sγ.PosDef)
    (hSξ : (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).PosDef) (hSe : Se.PosSemidef) :
    ∫ e, (klDiv (multivariateGaussian (WithLp.toLp 2 (-((C * B) *ᵥ WithLp.ofLp e)))
          (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ))
        (multivariateGaussian 0 Sγ)).toReal ∂(multivariateGaussian 0 Se) =
      suboptCusumKLD C B Sγ Sγ_tilde Se := by
  have hlp : ∀ i : nm, MemLp (fun e : EuclideanSpace ℝ np ↦
      (-((C * B) *ᵥ WithLp.ofLp e)) i) 2 (multivariateGaussian 0 Se) := fun i ↦ by
    simpa only [Matrix.neg_mulVec] using
      memLp_mulVec (-(C * B)) (memLp_ofLp_multivariateGaussian_zero Se) i
  have hcov : (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ) + vecSecondMoment (multivariateGaussian 0 Se)
      (fun e : EuclideanSpace ℝ np ↦ -((C * B) *ᵥ WithLp.ofLp e)) = Sγ_tilde := by
    rw [vecSecondMoment_neg_mulVec_multivariateGaussian_zero C B hSe, sub_add_cancel]
  rw [suboptCusumKLD_eq_optCusumExpectedKLD_schur]
  exact integral_toReal_klDiv_multivariateGaussian_eq_optCusumExpectedKLD hSξ hSγ hlp hcov

end JointDetAndTrace

section AsymptoticSADDSpecialization
variable {Ω nm nx np : Type*} [m0 : MeasurableSpace Ω] [Fintype nm] [DecidableEq nm]
  {Pinf : Measure Ω} [IsProbabilityMeasure Pinf]
  {Pseq : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (Pseq ν)]
  {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ}
  (hagree : ∀ ⦃τ : Ω → WithTop ℕ⦄, IsStoppingTime ℱ τ → ∀ ⦃ν : ℕ⦄, 1 ≤ ν →
    (Pseq ν) {ω | (ν : WithTop ℕ) < τ ω} = Pinf {ω | (ν : WithTop ℕ) < τ ω})
  (hllr : ∀ ⦃τ : Ω → WithTop ℕ⦄, IsStoppingTime ℱ τ → ∀ ⦃ν : ℕ⦄, 1 ≤ ν → ∀ ⦃n : ℕ⦄, 1 ≤ n →
    ∀ a : ℝ, (Pseq ν) {ω | τ ω = ((ν + n : ℕ) : WithTop ℕ) ∧ llrWindowSum Z ν n ω < a} ≤
      ENNReal.ofReal (Real.exp a) * Pinf {ω | τ ω = ((ν + n : ℕ) : WithTop ℕ)})
  (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n))
  (hZ_int : ∀ n, Integrable (fun ω ↦ Real.exp (Z n ω)) Pinf)
  (hZ_cond : ∀ n, Pinf[fun ω ↦ Real.exp (Z n ω) | ℱ n] ≤ᵐ[Pinf] 1)
include hagree hllr hZ_meas hZ_int hZ_cond

/-- **Asymptotic SADD scaling for the optimal MIMO CUSUM detector**: under the Lai–Tartakovsky
drift concentration conditions with asymptotic KL rate `optCusumExpectedKLD Sγ Sγ_tilde Qa > 0`,
`SADD(τ_CUSUM(log arl_h)) / log arl_h → 1 / optCusumExpectedKLD Sγ Sγ_tilde Qa`. -/
theorem tendsto_supAvgDetectionDelay_optCusum_div_log {Sγ Sγ_tilde Qa : Matrix nm nm ℝ}
    (hI : 0 < optCusumExpectedKLD Sγ Sγ_tilde Qa)
    (hcond2 : ∀ ε > 0, ∃ η_up : ℕ → ℝ, (∀ M, 0 ≤ η_up M) ∧ Tendsto η_up atTop (𝓝 0) ∧
      ∀ ⦃τ : Ω → WithTop ℕ⦄, IsStoppingTime ℱ τ → ∀ ⦃M : ℕ⦄, 1 ≤ M → ∀ ⦃ν : ℕ⦄, 1 ≤ ν →
        (Pseq ν) {ω | (ν : WithTop ℕ) < τ ω ∧
            (1 + ε) * optCusumExpectedKLD Sγ Sγ_tilde Qa * (M : ℝ) ≤ llrMaxWindow Z ν M ω} ≤
          ENNReal.ofReal (η_up M) * (Pseq ν) {ω | (ν : WithTop ℕ) < τ ω})
    (hblock : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ : ℕ → ℝ, (∀ m, 0 ≤ δ m) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ ⦃h : ℝ⦄, 0 < h →
        h ≤ (m : ℝ) * optCusumExpectedKLD Sγ Sγ_tilde Qa * (1 - ε) →
        ∀ ⦃ν : ℕ⦄, 1 ≤ ν → ∀ r : ℕ,
          (Pseq ν) {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω ∧
              llrWindowSum Z (ν + r * m) m ω < h} ≤
            ENNReal.ofReal (δ m) *
              (Pseq ν) {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω}) :
    Tendsto (fun arl_h : ℝ ↦
      supAvgDetectionDelay Pseq (cusumStoppingTime Z (Real.log arl_h)) / Real.log arl_h)
      atTop (𝓝 (1 / optCusumExpectedKLD Sγ Sγ_tilde Qa)) :=
  tendsto_supAvgDetectionDelay_cusumStoppingTime_div_log hI hagree hllr hcond2
    hZ_meas hZ_int hZ_cond hblock

end AsymptoticSADDSpecialization

section SuboptAsymptoticSADD

open scoped ProbabilityTheory

private lemma natCast_eq_some_enat : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some_enat m]; rfl

private lemma toENNReal_sub_ge_of_add_lt {ν M : ℕ} {t : WithTop ℕ}
    (ht : ((ν + M : ℕ) : WithTop ℕ) < t) : (M : ℝ≥0∞) ≤ ENat.toENNReal (t - (ν : WithTop ℕ)) := by
  cases t with
  | top =>
    have htop : ((⊤ : WithTop ℕ) - (ν : WithTop ℕ) : ℕ∞) = (⊤ : ℕ∞) :=
      natCast_eq_some_enat ν ▸ WithTop.top_sub_coe
    rw [htop, ENat.toENNReal_top]; exact le_top
  | coe k =>
    have hlt : ν + M < k := WithTop.coe_lt_coe.mp (natCast_eq_some_enat (ν + M) ▸ ht)
    rw [show ENat.toENNReal (WithTop.some k - (ν : WithTop ℕ)) = ((k - ν : ℕ) : ℝ≥0∞) by
      rw [natCast_eq_some_enat ν, ← WithTop.coe_sub]; exact ENat.toENNReal_coe (k - ν)]
    exact Nat.cast_le.mpr (by omega)

private lemma cusumProcess_add_le_sup'_add_sup'_llrWindowSum {Ω : Type*}
    (Z : ℕ → Ω → ℝ) (ν₀ n : ℕ) (ω : Ω) :
    cusumProcess Z (ν₀ + n) ω ≤
      (Finset.range (ν₀ + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ cusumProcess Z j ω) +
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun a ↦ llrWindowSum Z ν₀ n ω - llrWindowSum Z ν₀ a ω) := by
  let G := (Finset.range (ν₀ + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ cusumProcess Z j ω)
  let D := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun a ↦ llrWindowSum Z ν₀ n ω - llrWindowSum Z ν₀ a ω)
  have hG_nn : 0 ≤ G := (cusumProcess_nonneg Z 0 ω).trans (Finset.le_sup'
    (fun j ↦ cusumProcess Z j ω) (Finset.mem_range.mpr (Nat.zero_lt_succ ν₀)))
  rw [cusumProcess_eq_sup'_sum_Ico]
  refine Finset.sup'_le Finset.nonempty_range_add_one _ fun k hk ↦ ?_
  have hk_le : k ≤ ν₀ + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases le_or_gt k ν₀ with hle | hgt
  · have hsplit : ∑ j ∈ Finset.Ico k (ν₀ + n), Z j ω =
        (∑ j ∈ Finset.Ico k ν₀, Z j ω) + llrWindowSum Z ν₀ n ω := by
      rw [llrWindowSum_def, Finset.sum_Ico_consecutive _ hle (Nat.le_add_right ν₀ n)]
    have hpre : ∑ j ∈ Finset.Ico k ν₀, Z j ω ≤ G :=
      ((cusumProcess_eq_sup'_sum_Ico Z ν₀ ω).symm ▸ Finset.le_sup'
        (fun j ↦ ∑ m ∈ Finset.Ico j ν₀, Z m ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        : ∑ j ∈ Finset.Ico k ν₀, Z j ω ≤ cusumProcess Z ν₀ ω).trans
        (Finset.le_sup' (fun j ↦ cusumProcess Z j ω) (Finset.mem_range.mpr (Nat.lt_succ_self ν₀)))
    have hpost : llrWindowSum Z ν₀ n ω ≤ D := by
      simpa only [llrWindowSum_zero, sub_zero] using Finset.le_sup'
        (fun a ↦ llrWindowSum Z ν₀ n ω - llrWindowSum Z ν₀ a ω)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    linarith
  · let a : ℕ := k - ν₀; have ha_le : a ≤ n := by omega
    have hcon := Finset.sum_Ico_consecutive (fun j ↦ Z j ω) (Nat.le_add_right ν₀ a)
      (Nat.add_le_add_left ha_le ν₀)
    rw [← llrWindowSum_def, ← llrWindowSum_def, show ν₀ + a = k by omega] at hcon
    have hD : llrWindowSum Z ν₀ n ω - llrWindowSum Z ν₀ a ω ≤ D := Finset.le_sup'
      (fun b ↦ llrWindowSum Z ν₀ n ω - llrWindowSum Z ν₀ b ω)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le))
    linarith

private lemma cusumProcess_le_of_driftBand {Ω : Type*} {Z : ℕ → Ω → ℝ} {ν₀ N M m : ℕ}
    {I ε : ℝ} {ω : Ω} (hI : 0 < I) (hε : 0 < ε) (hm : m ≤ ν₀ + M)
    (hG : (Finset.range (ν₀ + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ cusumProcess Z j ω) ≤ (N : ℝ))
    (hband : ∀ k : ℕ, |llrWindowSum Z ν₀ k ω - (k : ℝ) * I| ≤ (N : ℝ) + ε * (k : ℝ) * I) :
    cusumProcess Z m ω ≤ 3 * (N : ℝ) + (1 + 2 * ε) * I * (M : ℝ) := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  rcases le_or_gt m ν₀ with hle | hgt
  · have h1 := (Finset.le_sup' (fun j ↦ cusumProcess Z j ω)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).trans hG
    nlinarith [mul_pos hI hε]
  · let n : ℕ := m - ν₀; have hn_le : n ≤ M := by omega
    rw [← show ν₀ + n = m by omega]
    have hsup := cusumProcess_add_le_sup'_add_sup'_llrWindowSum Z ν₀ n ω
    have hD_le : (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun a ↦ llrWindowSum Z ν₀ n ω - llrWindowSum Z ν₀ a ω) ≤
        2 * (N : ℝ) + (1 + 2 * ε) * I * (M : ℝ) := by
      refine Finset.sup'_le Finset.nonempty_range_add_one _ fun a ha ↦ ?_
      have ha_c : (a : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
      have hn_c : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hn_le
      have h1 := (le_abs_self _).trans (hband n); have h2 := (neg_le_abs _).trans (hband a)
      have hI1 := mul_le_mul_of_nonneg_right hn_c hI.le
      have hI2 : 0 ≤ (a : ℝ) * I := mul_nonneg (Nat.cast_nonneg a) hI.le
      have hε1 : ε * (n : ℝ) * I ≤ ε * (M : ℝ) * I := by
        nlinarith [mul_le_mul_of_nonneg_right hn_c (mul_pos hε hI).le]
      have hε2 : ε * (a : ℝ) * I ≤ ε * (M : ℝ) * I := by
        nlinarith [mul_le_mul_of_nonneg_right (ha_c.trans hn_c) (mul_pos hε hI).le]
      linarith
    linarith

/-- **Direct a.e.-LLN asymptotic SADD lower bound for `cusumStoppingTime`**: if the post-change
increment averages `llrWindowSum Z ν₀ n / n` converge `Pseq ν₀`-almost surely to `I > 0` for
some `ν₀ ≥ 1`, then `SADD(cusumStoppingTime Z (log arl_h)) ≥ (1 / I - η) * log arl_h` eventually
as `arl_h → ∞`, with no true-likelihood-ratio `hllr` change-of-measure assumption. -/
theorem eventually_le_supAvgDetectionDelayENNReal_cusumStoppingTime_of_tendsto_ae
    {Ω : Type*} [MeasurableSpace Ω]
    {Pseq : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (Pseq ν)]
    {Z : ℕ → Ω → ℝ} {I η : ℝ} (hI : 0 < I) (hη : 0 < η)
    (hZ_meas : ∀ n, Measurable (Z n))
    (hlln : ∃ ν₀ : ℕ, 1 ≤ ν₀ ∧
      ∀ᵐ ω ∂(Pseq ν₀), Tendsto (fun n : ℕ ↦ llrWindowSum Z ν₀ n ω / (n : ℝ)) atTop (𝓝 I)) :
    ∀ᶠ arl_h : ℝ in atTop,
      ENNReal.ofReal ((1 / I - η) * Real.log arl_h) ≤
        supAvgDetectionDelayENNReal Pseq (cusumStoppingTime Z (Real.log arl_h)) := by
  obtain ⟨ν₀, hν₀, hlln_ae⟩ := hlln
  let G : Ω → ℝ := fun ω ↦
    (Finset.range (ν₀ + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ cusumProcess Z j ω)
  let ε : ℝ := min (1 / 4) (I * η / 6)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_q : ε ≤ 1 / 4 := min_le_left _ _; have hε_le_Iη : ε ≤ I * η / 6 := min_le_right _ _
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h12ε_pos : 0 < 1 + 2 * ε := by linarith
  have hcoef : 1 / I - η / 2 ≤ (1 - ε) / ((1 + 2 * ε) * I) := by
    rw [le_div_iff₀ (mul_pos h12ε_pos hI),
      show (1 / I - η / 2) * ((1 + 2 * ε) * I) = 1 + 2 * ε - (I * η / 2) * (1 + 2 * ε) by
        field_simp [hI.ne']]; nlinarith
  let E : ℕ → Set Ω := fun N ↦ {ω | G ω ≤ (N : ℝ)} ∩
    ⋂ k : ℕ, {ω | |llrWindowSum Z ν₀ k ω - (k : ℝ) * I| ≤ (N : ℝ) + ε * (k : ℝ) * I}
  have hE_mono : Monotone E := fun N₁ N₂ hle ω hω ↦
    ⟨Set.mem_ofPred_eq.mpr ((Set.mem_ofPred_eq.mp hω.1).trans (Nat.cast_le.mpr hle)),
      Set.mem_iInter.mpr fun k ↦ Set.mem_ofPred_eq.mpr (by
        have hc : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hle
        linarith [Set.mem_ofPred_eq.mp (Set.mem_iInter.mp hω.2 k)])⟩
  have hcov : {ω | Tendsto (fun n : ℕ ↦ llrWindowSum Z ν₀ n ω / (n : ℝ)) atTop (𝓝 I)} ⊆
      ⋃ N : ℕ, E N := fun ω hω ↦ by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hω (ε * I) (mul_pos hε_pos hI)
    let K₁ : ℕ := max K 1
    let B : ℝ := max (G ω) (∑ k ∈ Finset.range K₁, |llrWindowSum Z ν₀ k ω - (k : ℝ) * I|)
    let N : ℕ := Nat.ceil B; have hBN : B ≤ (N : ℝ) := Nat.le_ceil B
    refine Set.mem_iUnion.mpr ⟨N, (le_max_left _ _).trans hBN,
      Set.mem_iInter.mpr fun k ↦ Set.mem_ofPred_eq.mpr ?_⟩
    rcases lt_or_ge k K₁ with hk_lt | hk_ge
    · have hsum := Finset.single_le_sum (f := fun j ↦ |llrWindowSum Z ν₀ j ω - (j : ℝ) * I|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hk_lt)
      linarith [(le_max_right _ _).trans hBN, (by positivity : 0 ≤ ε * (k : ℝ) * I)]
    · have hk1 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr ((le_max_right K 1).trans hk_ge)
      have hdist : |llrWindowSum Z ν₀ k ω / (k : ℝ) - I| < ε * I := by
        simpa only [Real.dist_eq] using hK k ((le_max_left K 1).trans hk_ge)
      have habs : |llrWindowSum Z ν₀ k ω - (k : ℝ) * I| =
          |llrWindowSum Z ν₀ k ω / (k : ℝ) - I| * (k : ℝ) := by
        rw [show llrWindowSum Z ν₀ k ω - (k : ℝ) * I =
            (llrWindowSum Z ν₀ k ω / (k : ℝ) - I) * (k : ℝ) by
              rw [sub_mul, div_mul_cancel₀ _ hk1.ne', mul_comm I], abs_mul, abs_of_pos hk1]
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hUnion_one : (Pseq ν₀) (⋃ N : ℕ, E N) = 1 := by
    have h0 := measure_mono_null (Set.compl_subset_compl.mpr hcov) (ae_iff.mp hlln_ae)
    have hge1 := measure_union_le (μ := Pseq ν₀) (⋃ N : ℕ, E N) ((⋃ N : ℕ, E N)ᶜ)
    rw [Set.union_compl_self, measure_univ, h0,
      add_zero] at hge1; exact le_antisymm prob_le_one hge1
  have hlim : Tendsto (fun N : ℕ ↦ (Pseq ν₀) (E N)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, hUnion_one] using tendsto_measure_iUnion_atTop (μ :=
      Pseq ν₀) hE_mono
  have hlt1 : ENNReal.ofReal (1 - ε) < 1 :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  obtain ⟨N, hN_prob⟩ := ((tendsto_order.mp hlim).1 (ENNReal.ofReal (1 - ε)) hlt1).exists
  let c₀ : ℝ := (3 * (N : ℝ) + 1) / ((1 + 2 * ε) * I) + 1
  have hc₀_pos : 0 < c₀ := by positivity
  let H₀ : ℝ := 3 * (N : ℝ) + 1 + 2 * c₀ / η
  filter_upwards [eventually_ge_atTop (Real.exp H₀)] with arl_h harl
  let h : ℝ := Real.log arl_h
  have hH₀_le : H₀ ≤ h := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos H₀) harl
  have h2c : 0 < 2 * c₀ / η := div_pos (mul_pos zero_lt_two hc₀_pos) hη
  have hh_pos : 0 < h := by linarith [Nat.cast_nonneg (α := ℝ) N]
  let x : ℝ := (h - 3 * (N : ℝ) - 1) / ((1 + 2 * ε) * I)
  let M : ℕ := Nat.floor x
  have hbound_lt_h : 3 * (N : ℝ) + (1 + 2 * ε) * I * (M : ℝ) < h := by
    have hmul : (1 + 2 * ε) * I * (M : ℝ) ≤ h - 3 * (N : ℝ) - 1 :=
      (mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg (by linarith)
        (mul_pos h12ε_pos hI).le)) (mul_pos h12ε_pos hI).le).trans_eq
        (by field_simp [h12ε_pos.ne', hI.ne'])
    linarith
  let τ := cusumStoppingTime Z h; let A : Set Ω := {ω | (ν₀ : WithTop ℕ) < τ ω}
  let Bset : Set Ω := {ω | ((ν₀ + M : ℕ) : WithTop ℕ) < τ ω}
  have hτ_m := measurable_cusumStoppingTime hZ_meas h
  have hE_sub_B : E N ⊆ Bset := fun ω hω ↦ by
    by_contra hle; obtain ⟨m, hm_le, hm_ge⟩ := cusumStoppingTime_le_iff.mp (not_lt.mp hle)
    linarith [cusumProcess_le_of_driftBand hI hε_pos hm_le hω.1 (Set.mem_iInter.mp hω.2)]
  have hB_sub_A : Bset ⊆ A := fun _ hω ↦ Set.mem_ofPred_eq.mpr
    ((Nat.cast_le.mpr (Nat.le_add_right ν₀ M)).trans_lt (Set.mem_ofPred_eq.mp hω))
  have hQ_B_ge : ENNReal.ofReal (1 - ε) ≤ ((Pseq ν₀)[|A]) Bset := by
    rw [cond_apply (measurableSet_lt measurable_const hτ_m), Set.inter_eq_right.mpr hB_sub_A]
    have hone_le_inv : (1 : ℝ≥0∞) ≤ ((Pseq ν₀) A)⁻¹ := by
      simpa only [inv_one] using ENNReal.inv_le_inv.mpr (prob_le_one (μ := Pseq ν₀) (s := A))
    calc ENNReal.ofReal (1 - ε) ≤ (Pseq ν₀) (E N) := hN_prob.le
      _ ≤ (Pseq ν₀) Bset := measure_mono hE_sub_B
      _ = 1 * (Pseq ν₀) Bset := (one_mul _).symm
      _ ≤ ((Pseq ν₀) A)⁻¹ * (Pseq ν₀) Bset := by gcongr
  have hmarkov : (M : ℝ≥0∞) * ((Pseq ν₀)[|A]) Bset ≤ avgDetectionDelayENNReal (Pseq ν₀) τ ν₀ := by
    rw [avgDetectionDelayENNReal_def,
      ← lintegral_indicator_one (measurableSet_lt measurable_const hτ_m),
      ← lintegral_const_mul' (M : ℝ≥0∞) _ (ENNReal.natCast_ne_top M)]
    refine lintegral_mono fun ω ↦ ?_; by_cases hω : ω ∈ Bset
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]; exact toENNReal_sub_ge_of_add_lt hω
    · rw [Set.indicator_of_notMem hω, mul_zero]; exact zero_le
  have halg : (1 / I - η) * h ≤ (M : ℝ) * (1 - ε) := by
    have hc₀_le : c₀ * (1 - ε) ≤ (η / 2) * h := by
      have h1 : c₀ ≤ (η / 2) * h := by
        have hmul := mul_le_mul_of_nonneg_left (by linarith : 2 * c₀ / η ≤ h)
          (by positivity : 0 ≤ η / 2)
        linarith [(by field_simp [hη.ne'] : (η / 2) * (2 * c₀ / η) = c₀)]
      nlinarith
    have hM_mul : (h / ((1 + 2 * ε) * I) - c₀) * (1 - ε) ≤ (M : ℝ) * (1 - ε) := by
      rw [show h / ((1 + 2 * ε) * I) - c₀ = x - 1 by dsimp only [x, c₀]; ring]
      exact mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor x).le h1ε_pos.le
    have hfrac : (1 / I - η / 2) * h ≤ (h / ((1 + 2 * ε) * I)) * (1 - ε) :=
      (mul_le_mul_of_nonneg_right hcoef hh_pos.le).trans_eq (by ring)
    linarith [sub_mul (h / ((1 + 2 * ε) * I)) c₀ (1 - ε)]
  calc ENNReal.ofReal ((1 / I - η) * h) ≤ ENNReal.ofReal ((M : ℝ) * (1 - ε)) :=
        ENNReal.ofReal_le_ofReal halg
    _ = (M : ℝ≥0∞) * ENNReal.ofReal (1 - ε) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
    _ ≤ (M : ℝ≥0∞) * ((Pseq ν₀)[|A]) Bset := by gcongr
    _ ≤ avgDetectionDelayENNReal (Pseq ν₀) τ ν₀ := hmarkov
    _ ≤ supAvgDetectionDelayENNReal Pseq τ :=
      avgDetectionDelayENNReal_le_supAvgDetectionDelayENNReal hν₀

/-- **Exact asymptotic SADD limit for `cusumStoppingTime` from a.e.-LLN and block tail bounds**:
combining `eventually_le_supAvgDetectionDelayENNReal_cusumStoppingTime_of_tendsto_ae` with
`eventually_supAvgDetectionDelay_div_log_le` yields `SADD / log arl_h → 1 / I` without any
true-likelihood-ratio `hllr` hypothesis. -/
theorem tendsto_supAvgDetectionDelay_cusumStoppingTime_div_log_of_tendsto_ae
    {Ω : Type*} [MeasurableSpace Ω]
    {Pseq : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (Pseq ν)]
    {Z : ℕ → Ω → ℝ} {I : ℝ} (hI : 0 < I)
    (hZ_meas : ∀ n, Measurable (Z n))
    (hlln : ∃ ν₀ : ℕ, 1 ≤ ν₀ ∧
      ∀ᵐ ω ∂(Pseq ν₀), Tendsto (fun n : ℕ ↦ llrWindowSum Z ν₀ n ω / (n : ℝ)) atTop (𝓝 I))
    (hblock : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ : ℕ → ℝ, (∀ m, 0 ≤ δ m) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ ⦃h : ℝ⦄, 0 < h → h ≤ (m : ℝ) * I * (1 - ε) →
        ∀ ⦃ν : ℕ⦄, 1 ≤ ν → ∀ r : ℕ,
          (Pseq ν) {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω ∧
              llrWindowSum Z (ν + r * m) m ω < h} ≤
            ENNReal.ofReal (δ m) *
              (Pseq ν) {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω}) :
    Tendsto (fun arl_h : ℝ ↦
      supAvgDetectionDelay Pseq (cusumStoppingTime Z (Real.log arl_h)) / Real.log arl_h)
      atTop (𝓝 (1 / I)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hη : 0 < (1 / I - a) / 2 := by linarith
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      eventually_le_supAvgDetectionDelayENNReal_cusumStoppingTime_of_tendsto_ae hI hη hZ_meas hlln,
      eventually_supAvgDetectionDelayENNReal_le hI hZ_meas hblock zero_lt_one] with
        arl_h harl1 hlow hup
    have hlog_pos : 0 < Real.log arl_h := Real.log_pos harl1
    have hfin : supAvgDetectionDelayENNReal Pseq (cusumStoppingTime Z (Real.log arl_h)) ≠ ⊤ :=
      (hup.trans_lt ENNReal.ofReal_lt_top).ne
    have hdiv_ge : 1 / I - (1 / I - a) / 2 ≤
        supAvgDetectionDelay Pseq (cusumStoppingTime Z (Real.log arl_h)) / Real.log arl_h := by
      rw [le_div_iff₀ hlog_pos]
      by_cases hsign : 0 ≤ 1 / I - (1 / I - a) / 2
      · rw [supAvgDetectionDelay_def]
        simpa only [ENNReal.toReal_ofReal (mul_nonneg hsign hlog_pos.le)] using
          ENNReal.toReal_mono hfin hlow
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hsign)) hlog_pos.le).trans
          (supAvgDetectionDelay_nonneg Pseq _)
    linarith
  · filter_upwards [eventually_supAvgDetectionDelay_div_log_le hI hZ_meas hblock
      (by linarith : 0 < (b - 1 / I) / 2)] with arl_h hup
    linarith

/-- Measurability of the per-step sub-optimal MIMO CUSUM log-likelihood ratio increment
`ω ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γ ω) (e ω)` from measurability of `γ` and `e`. -/
theorem measurable_suboptCusumLLR
    {Ω nm nx np : Type*} [MeasurableSpace Ω]
    [Fintype nx] [Fintype np] [Fintype nm] [DecidableEq np] [DecidableEq nm]
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ)
    {γ : Ω → nm → ℝ} {e : Ω → np → ℝ}
    (hγ : Measurable γ) (he : Measurable e) :
    Measurable (fun ω ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γ ω) (e ω)) := by
  have hfun : (fun ω ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γ ω) (e ω)) = fun ω ↦
      Real.log (multivariateGaussianPDFReal 0 (attackJointCov C B Sγ_tilde Se)
          (WithLp.toLp 2 (Sum.elim (γ ω) (e ω))) /
        multivariateGaussianPDFReal 0 (normalJointCov Sγ Se)
          (WithLp.toLp 2 (Sum.elim (γ ω) (e ω)))) :=
    funext fun ω ↦ suboptCusumLLR_def C B Sγ Sγ_tilde Se (γ ω) (e ω)
  have hsum : Measurable (fun ω ↦ WithLp.toLp 2 (Sum.elim (γ ω) (e ω))) := by
    refine (WithLp.measurable_toLp 2 (nm ⊕ np → ℝ)).comp (Measurable.of_eval fun x ↦ ?_)
    cases x with
    | inl i => exact (measurable_pi_apply i).comp hγ
    | inr j => exact (measurable_pi_apply j).comp he
  rw [hfun]
  exact Real.measurable_log.comp
    (((measurable_multivariateGaussianPDFReal 0 _).comp hsum).div
      ((measurable_multivariateGaussianPDFReal 0 _).comp hsum))

/-- **Asymptotic SADD scaling for the sub-optimal MIMO CUSUM detector**: wired directly to
`suboptCusumStoppingTime` and `suboptCusumLLR` with no true-likelihood-ratio `hllr` hypothesis,
under positive `suboptCusumKLD`, a.e.-LLN convergence at one change point `ν₀ ≥ 1`, and uniform
geometric block tail bounds,
`SADD(suboptCusumStoppingTime ... arl_h) / log arl_h → 1 / suboptCusumKLD C B Sγ Sγ_tilde Se`. -/
theorem tendsto_supAvgDetectionDelay_suboptCusum_div_log
    {Ω nm nx np : Type*} [MeasurableSpace Ω]
    [Fintype nx] [Fintype np] [Fintype nm] [DecidableEq np] [DecidableEq nm]
    {Pseq : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (Pseq ν)]
    {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ}
    {Sγ Sγ_tilde : Matrix nm nm ℝ} {Se : Matrix np np ℝ}
    {γbar : ℕ → Ω → nm → ℝ} {e : ℕ → Ω → np → ℝ}
    (hI : 0 < suboptCusumKLD C B Sγ Sγ_tilde Se)
    (hγ_meas : ∀ n, Measurable (γbar n))
    (he_meas : ∀ n, Measurable (e n))
    (hlln : ∃ ν₀ : ℕ, 1 ≤ ν₀ ∧
      ∀ᵐ ω ∂(Pseq ν₀), Tendsto (fun n : ℕ ↦
        llrWindowSum (fun k ω' ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γbar k ω') (e k ω'))
          ν₀ n ω / (n : ℝ)) atTop (𝓝 (suboptCusumKLD C B Sγ Sγ_tilde Se)))
    (hblock : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ : ℕ → ℝ, (∀ m, 0 ≤ δ m) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ ⦃h : ℝ⦄, 0 < h →
        h ≤ (m : ℝ) * suboptCusumKLD C B Sγ Sγ_tilde Se * (1 - ε) →
        ∀ ⦃ν : ℕ⦄, 1 ≤ ν → ∀ r : ℕ,
          (Pseq ν) {ω | ((ν + r * m : ℕ) : WithTop ℕ) <
              cusumStoppingTime
                (fun k ω' ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γbar k ω') (e k ω')) h ω ∧
              llrWindowSum
                (fun k ω' ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γbar k ω') (e k ω'))
                (ν + r * m) m ω < h} ≤
            ENNReal.ofReal (δ m) *
              (Pseq ν) {ω | ((ν + r * m : ℕ) : WithTop ℕ) <
                cusumStoppingTime
                  (fun k ω' ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γbar k ω') (e k ω')) h ω}) :
    Tendsto (fun arl_h : ℝ ↦
      supAvgDetectionDelay Pseq (suboptCusumStoppingTime C B Sγ Sγ_tilde Se γbar e arl_h) /
        Real.log arl_h)
      atTop (𝓝 (1 / suboptCusumKLD C B Sγ Sγ_tilde Se)) := by
  have hZ_meas : ∀ n,
      Measurable (fun ω ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γbar n ω) (e n ω)) :=
    fun n ↦ measurable_suboptCusumLLR C B Sγ Sγ_tilde Se (hγ_meas n) (he_meas n)
  have hfun : (fun arl_h : ℝ ↦
      supAvgDetectionDelay Pseq (suboptCusumStoppingTime C B Sγ Sγ_tilde Se γbar e arl_h) /
        Real.log arl_h) = fun arl_h : ℝ ↦
      supAvgDetectionDelay Pseq
        (cusumStoppingTime (fun k ω' ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γbar k ω') (e k ω'))
          (Real.log arl_h)) / Real.log arl_h := by
    funext arl_h
    congr 2
    exact funext fun ω ↦ suboptCusumStoppingTime_def C B Sγ Sγ_tilde Se γbar e arl_h ω
  rw [hfun]
  exact tendsto_supAvgDetectionDelay_cusumStoppingTime_div_log_of_tendsto_ae hI hZ_meas hlln hblock

end SuboptAsymptoticSADD

/-! ### 2. Optimality-Gap Corollary, Loewner Determinant Monotonicity, and Counterexamples -/

private lemma one_le_prod_and_eq_one_iff {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ (∏ i ∈ s, f i) ∧ ((∏ i ∈ s, f i) = 1 ↔ ∀ i ∈ s, f i = 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.forall_mem_insert]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs1, hiff⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨by nlinarith, ⟨fun hmul ↦ ⟨by nlinarith, hiff.mp (by nlinarith)⟩,
      fun ⟨ha_eq, hs_eq⟩ ↦ by rw [ha_eq, one_mul, hiff.mpr hs_eq]⟩⟩

section GapAlgebra
variable {nx np nm : Type*} [Fintype nm] [DecidableEq nm]

/-- Exact difference between `optCusumExpectedKLD` at two nonsingular conditional covariances
`Qa` and `S₁` under nonsingular `Sγ`. -/
theorem optCusumExpectedKLD_sub_optCusumExpectedKLD (Sγ Sγ_tilde : Matrix nm nm ℝ)
    {Qa S₁ : Matrix nm nm ℝ} (hSγ : Sγ.det ≠ 0) (hQa : Qa.det ≠ 0) (hS₁ : S₁.det ≠ 0) :
    optCusumExpectedKLD Sγ Sγ_tilde Qa - optCusumExpectedKLD Sγ Sγ_tilde S₁ =
      2⁻¹ * Real.log (S₁.det / Qa.det) := by
  rw [optCusumExpectedKLD_def, optCusumExpectedKLD_def,
    Real.log_div hQa hSγ, Real.log_div hS₁ hSγ, Real.log_div hS₁ hQa]
  ring

/-- **Exact optimality gap between the optimal and sub-optimal MIMO CUSUM detectors**:
`optCusumExpectedKLD Sγ Sγ_tilde Qa - suboptCusumKLD C B Sγ Sγ_tilde Se =
2⁻¹ * log (|(Sγ_tilde - C B Se Bᵀ Cᵀ)| / |Qa|)`. -/
theorem optCusumExpectedKLD_sub_suboptCusumKLD [Fintype nx] [Fintype np]
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ) {Sγ Sγ_tilde Qa : Matrix nm nm ℝ}
    {Se : Matrix np np ℝ} (hQa : Qa.PosDef) (hSγ : Sγ.PosDef)
    (hSξ : (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).PosDef) :
    optCusumExpectedKLD Sγ Sγ_tilde Qa - suboptCusumKLD C B Sγ Sγ_tilde Se =
      2⁻¹ * Real.log ((Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).det / Qa.det) := by
  rw [suboptCusumKLD_eq_optCusumExpectedKLD_schur]
  exact optCusumExpectedKLD_sub_optCusumExpectedKLD Sγ Sγ_tilde
    hSγ.det_pos.ne' hQa.det_pos.ne' hSξ.det_pos.ne'

private theorem det_le_and_eq_iff_of_sub_posSemidef {Qa M : Matrix nm nm ℝ}
    (hQa : Qa.PosDef) (hsub : (M - Qa).PosSemidef) :
    Qa.det ≤ M.det ∧ (Qa.det = M.det ↔ M = Qa) := by
  let G : Matrix nm nm ℝ := CFC.sqrt Qa
  have hG_psd : G.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Qa)
  have hGG : G * G = Qa :=
    CFC.sqrt_mul_sqrt_self Qa (Matrix.nonneg_iff_posSemidef.mpr hQa.posSemidef)
  have hG_det : IsUnit G.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hdet : G.det * G.det = Qa.det := by rw [← Matrix.det_mul, hGG]
    exact hQa.det_pos.ne' (by rw [h0, zero_mul] at hdet; exact hdet.symm)
  let N : Matrix nm nm ℝ := G⁻¹ * M * G⁻¹
  have hGNG : G * N * G = M := by
    dsimp only [N]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left G M hG_det,
      Matrix.nonsing_inv_mul_cancel_right G M hG_det]
  have hM_det : M.det = Qa.det * N.det := by
    calc M.det = (G * N * G).det := by rw [hGNG]
      _ = (G.det * G.det) * N.det := by rw [Matrix.det_mul, Matrix.det_mul]; ring
      _ = Qa.det * N.det := by rw [← Matrix.det_mul, hGG]
  have hGinvQ : G⁻¹ * Qa * G⁻¹ = 1 := by
    rw [← hGG, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG_det, Matrix.one_mul,
      Matrix.mul_nonsing_inv G hG_det]
  have hN1_eq : N - 1 = G⁻¹ * (M - Qa) * (G⁻¹)ᴴ := by
    rw [hG_psd.inv.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, hGinvQ]
  have hN1_psd : (N - 1).PosSemidef := hN1_eq ▸ hsub.mul_mul_conjTranspose_same G⁻¹
  have hN_pd : N.PosDef := add_sub_cancel 1 N ▸ Matrix.PosDef.one.add_posSemidef hN1_psd
  have heig_ge : ∀ i : nm, 1 ≤ hN_pd.1.eigenvalues i := fun i ↦ by
    let u := hN_pd.1.eigenvectorBasis i
    let v : nm → ℝ := ⇑u
    have hv_norm : star v ⬝ᵥ v = 1 := by
      calc star v ⬝ᵥ v = u.ofLp ⬝ᵥ star u.ofLp := by simp [v]
        _ = ⟪u, u⟫ := (EuclideanSpace.inner_eq_star_dotProduct u u).symm
        _ = 1 := by rw [real_inner_self_eq_norm_sq, hN_pd.1.eigenvectorBasis.orthonormal.1 i]; ring
    have hpsd_v : 0 ≤ star v ⬝ᵥ ((N - 1) *ᵥ v) := hN1_psd.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv_norm] at hpsd_v
    have heig_i : hN_pd.1.eigenvalues i = star v ⬝ᵥ (N *ᵥ v) := by
      simpa using hN_pd.1.eigenvalues_eq i
    linarith
  have hN_det_eq : N.det = ∏ i : nm, hN_pd.1.eigenvalues i := by
    simpa using hN_pd.1.det_eq_prod_eigenvalues
  obtain ⟨hprod_ge, hprod_iff⟩ :=
    one_le_prod_and_eq_one_iff (s := Finset.univ) fun i _ ↦ heig_ge i
  refine ⟨by rw [hM_det]; exact le_mul_of_one_le_right hQa.det_pos.le (hN_det_eq ▸ hprod_ge),
    ⟨fun hdet_eq ↦ ?_, fun hMQ ↦ by rw [hMQ]⟩⟩
  have hN_det_one : N.det = 1 :=
    mul_left_cancel₀ hQa.det_pos.ne' (by rw [← hM_det, ← hdet_eq, mul_one])
  have heig_one : ∀ i ∈ (Finset.univ : Finset nm), hN_pd.1.eigenvalues i = 1 :=
    hprod_iff.mp (hN_det_eq ▸ hN_det_one)
  have htr_zero : (N - 1).trace = 0 := by
    rw [Matrix.trace_sub, (by simpa using hN_pd.1.trace_eq_sum_eigenvalues :
      N.trace = ∑ i : nm, hN_pd.1.eigenvalues i), Matrix.trace_one,
      Finset.sum_congr rfl heig_one]
    simp
  have hN_one : N = 1 := sub_eq_zero.mp (hN1_psd.trace_eq_zero_iff.mp htr_zero)
  rw [← hGNG, hN_one, Matrix.mul_one, hGG]

/-- **Loewner determinant monotonicity**: if `Qa` is positive definite and `M - Qa` is positive
semidefinite, then `Qa.det ≤ M.det`. -/
theorem det_le_det_of_sub_posSemidef {Qa M : Matrix nm nm ℝ}
    (hQa : Qa.PosDef) (hsub : (M - Qa).PosSemidef) : Qa.det ≤ M.det :=
  (det_le_and_eq_iff_of_sub_posSemidef hQa hsub).1

/-- **Strict Loewner determinant monotonicity**: if `Qa` is positive definite and `M - Qa` is
positive semidefinite, then `Qa.det < M.det` if and only if `M ≠ Qa`. -/
theorem det_lt_det_iff_ne_of_sub_posSemidef {Qa M : Matrix nm nm ℝ}
    (hQa : Qa.PosDef) (hsub : (M - Qa).PosSemidef) : Qa.det < M.det ↔ M ≠ Qa := by
  obtain ⟨hle, heq_iff⟩ := det_le_and_eq_iff_of_sub_posSemidef hQa hsub
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, heq_iff]

/-- **Nonnegativity of the MIMO CUSUM optimality gap**: whenever `Qa` and `Sγ` are positive
definite and `(Sγ_tilde - C * B * Se * Bᵀ * Cᵀ - Qa).PosSemidef`,
`0 ≤ optCusumExpectedKLD Sγ Sγ_tilde Qa - suboptCusumKLD C B Sγ Sγ_tilde Se`. -/
theorem optCusumExpectedKLD_sub_suboptCusumKLD_nonneg [Fintype nx] [Fintype np]
    {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ} {Sγ Sγ_tilde Qa : Matrix nm nm ℝ}
    {Se : Matrix np np ℝ} (hQa : Qa.PosDef) (hSγ : Sγ.PosDef)
    (hsub : (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ - Qa).PosSemidef) :
    0 ≤ optCusumExpectedKLD Sγ Sγ_tilde Qa - suboptCusumKLD C B Sγ Sγ_tilde Se := by
  have hSξ : (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).PosDef :=
    Matrix.posDef_of_posDef_of_posSemidef_sub hQa hsub
  rw [optCusumExpectedKLD_sub_suboptCusumKLD C B hQa hSγ hSξ]
  have hlog_nn : 0 ≤ Real.log ((Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).det / Qa.det) :=
    Real.log_nonneg ((one_le_div hQa.det_pos).mpr (det_le_det_of_sub_posSemidef hQa hsub))
  positivity

/-- **Strict positivity characterization of the MIMO CUSUM optimality gap**: under `Qa.PosDef`,
`Sγ.PosDef`, and `(Sγ_tilde - C * B * Se * Bᵀ * Cᵀ - Qa).PosSemidef`, the optimality gap is
strictly positive if and only if `Sγ_tilde - C * B * Se * Bᵀ * Cᵀ ≠ Qa`. -/
theorem optCusumExpectedKLD_sub_suboptCusumKLD_pos_iff [Fintype nx] [Fintype np]
    {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ} {Sγ Sγ_tilde Qa : Matrix nm nm ℝ}
    {Se : Matrix np np ℝ} (hQa : Qa.PosDef) (hSγ : Sγ.PosDef)
    (hsub : (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ - Qa).PosSemidef) :
    0 < optCusumExpectedKLD Sγ Sγ_tilde Qa - suboptCusumKLD C B Sγ Sγ_tilde Se ↔
      Sγ_tilde - C * B * Se * Bᵀ * Cᵀ ≠ Qa := by
  have hSξ : (Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).PosDef :=
    Matrix.posDef_of_posDef_of_posSemidef_sub hQa hsub
  rw [optCusumExpectedKLD_sub_suboptCusumKLD C B hQa hSγ hSξ,
    mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2⁻¹),
    Real.log_pos_iff (div_nonneg hSξ.det_pos.le hQa.det_pos.le),
    one_lt_div hQa.det_pos, det_lt_det_iff_ne_of_sub_posSemidef hQa hsub]

end GapAlgebra

section DiscrepancyCounterexamples

private lemma zero_lqg_standing_props {n : Type*} [Fintype n] [DecidableEq n] :
    let Z : Matrix n n ℝ := 0
    let I : Matrix n n ℝ := 1
    let K := kalmanFilterGain I I I
    let L := watermarkLqrGain Z I I I
    Matrix.IsControllable Z I ∧ Matrix.IsObservable Z I ∧
      IsStabilizingFilterDARE Z I I I I ∧ Matrix.IsStabilizingDARE Z I I I I ∧
      (attackFilterMatrix Z I I K L).IsSchurStable ∧ L = 0 := by
  dsimp only
  let Z : Matrix n n ℝ := 0
  let I : Matrix n n ℝ := 1
  have hctrl : Matrix.IsControllable Z I :=
    Matrix.isControllable_iff_forall_exists_control_zero.mpr fun x ↦
      ⟨1, fun _ ↦ x, by simp [Z, I, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]⟩
  have hobs : Matrix.IsObservable Z I :=
    Matrix.isObservable_iff_forall_eq_zero.mpr fun x hx ↦ by
      have h0 := hx 0; simpa [Z, I] using h0
  have hdare : Matrix.IsStabilizingDARE Z I I I I := by
    rw [Matrix.isStabilizingDARE_iff]
    refine ⟨Matrix.PosSemidef.one, by simp [Z, I, Matrix.riccatiStep_def], ?_⟩
    have hgain : Matrix.lqrGain Z I I I = 0 := by simp [Z, I, Matrix.lqrGain_def]
    rw [hgain, Matrix.mul_zero, sub_zero]; exact Matrix.isSchurStable_zero
  have hfdare : IsStabilizingFilterDARE Z I I I I := by
    rw [isStabilizingFilterDARE_iff_isStabilizingDARE_transpose Matrix.isSymm_one]
    simpa [Z, I] using hdare
  have hL : watermarkLqrGain Z I I I = 0 := by
    simp [Z, I, watermarkLqrGain_def, Matrix.lqrGain_def]
  have hcalA : (attackFilterMatrix Z I I
      (kalmanFilterGain I I I) (watermarkLqrGain Z I I I)).IsSchurStable := by
    rw [attackFilterMatrix_def, hL, Matrix.mul_zero, add_zero, Matrix.mul_zero]
    exact Matrix.isSchurStable_zero
  exact ⟨hctrl, hobs, hfdare, hdare, hcalA, hL⟩

private lemma zero_lqg_gap_eq {n : Type*} [Fintype n] [DecidableEq n]
    {Aa Qa : Matrix n n ℝ} (hQa : Qa.PosDef) (hEzz0 : attackObsCov Aa Qa = 1) :
    let Z : Matrix n n ℝ := 0
    let I : Matrix n n ℝ := 1
    let K := kalmanFilterGain I I I
    let L := watermarkLqrGain Z I I I
    let Sγ := kalmanInnovCov I I I
    let Sγ_tilde := attackInnovCov Z I I K L Aa (attackObsCov Aa Qa) I
    optCusumExpectedKLD Sγ Sγ_tilde Qa - suboptCusumKLD I I Sγ Sγ_tilde I =
        2⁻¹ * Real.log (I.det / Qa.det) ∧
      Sγ_tilde - I * I * I * Iᵀ * Iᵀ = I := by
  dsimp only
  let Z : Matrix n n ℝ := 0
  let I : Matrix n n ℝ := 1
  obtain ⟨_, _, _, _, _, hL⟩ := zero_lqg_standing_props (n := n)
  have hSγ : (kalmanInnovCov I I I).PosDef :=
    posDef_kalmanInnovCov I Matrix.PosSemidef.one Matrix.PosDef.one
  let Sξ := attackInnovCov Z I I (kalmanFilterGain I I I)
      (watermarkLqrGain Z I I I) Aa (attackObsCov Aa Qa) I - I * I * I * Iᵀ * Iᵀ
  have hschur : Sξ = I := by dsimp only [Sξ]; rw [attackInnovCov_def, hL, hEzz0]; simp [Z, I]
  have hSξ : Sξ.PosDef := hschur ▸ Matrix.PosDef.one
  have hgap := optCusumExpectedKLD_sub_suboptCusumKLD I I hQa hSγ hSξ
  refine ⟨?_, hschur⟩
  rw [hgap, show _ - _ = Sξ from rfl, hschur]

/-- **MIMO `Fin 2` counterexample to the unhalved optimality-gap formula**: on a controllable,
observable `Fin 2` stabilizing LQG plant (`A = 0`, `B = C = Q = R = W = U = P = S = Se = 1`,
`Aa = (1 / 2) • 1`, `Qa = (3 / 4) • 1`), all standing hypotheses hold, the true optimality gap is
`(1 / 2) * log (16 / 9) = log (4 / 3) > 0`, and it strictly differs from `log (16 / 9)`. -/
theorem exists_optimalityGap_missing_half_counterexample :
    ∃ (A B C Q R W U P S Aa Qa Se : Matrix (Fin 2) (Fin 2) ℝ),
      let K := kalmanFilterGain C R P
      let L := watermarkLqrGain A B U S
      let calA := attackFilterMatrix A B C K L
      let Ezz0 := attackObsCov Aa Qa
      let Sγ := kalmanInnovCov C R P
      let Sγ_tilde := attackInnovCov A B C K L Aa Ezz0 Se
      Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧
        Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ U.PosDef ∧ Qa.PosDef ∧ Se.PosDef ∧
        IsStabilizingFilterDARE A C Q R P ∧ Matrix.IsStabilizingDARE A B W U S ∧
        calA.IsSchurStable ∧ Aa.IsSchurStable ∧
        0 < optCusumExpectedKLD Sγ Sγ_tilde Qa - suboptCusumKLD C B Sγ Sγ_tilde Se ∧
        optCusumExpectedKLD Sγ Sγ_tilde Qa - suboptCusumKLD C B Sγ Sγ_tilde Se ≠
          Real.log ((Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).det / Qa.det) := by
  let Z2 : Matrix (Fin 2) (Fin 2) ℝ := 0
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Aa0 : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • I2
  let Qa0 : Matrix (Fin 2) (Fin 2) ℝ := (3 / 4 : ℝ) • I2
  refine ⟨Z2, I2, I2, I2, I2, I2, I2, I2, I2, Aa0, Qa0, I2, ?_⟩
  dsimp only
  obtain ⟨hctrl, hobs, hfdare, hdare, hcalA, _⟩ := zero_lqg_standing_props (n := Fin 2)
  have hQa : Qa0.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hAa : Aa0.IsSchurStable := Matrix.isSchurStable_smul_one (by norm_num)
  have hEzz0 : attackObsCov Aa0 Qa0 = I2 := by
    symm; refine eq_attackObsCov_of_lyapunov hAa ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Aa0, Qa0, I2] <;> norm_num
  obtain ⟨hgap, hschur⟩ := zero_lqg_gap_eq hQa hEzz0
  have hratio : I2.det / Qa0.det = 16 / 9 := by simp [Qa0, I2]; norm_num
  have hlog_pos : 0 < Real.log (16 / 9 : ℝ) := Real.log_pos (by norm_num)
  exact ⟨hctrl, hobs, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    hQa, Matrix.PosDef.one, hfdare, hdare, hcalA, hAa,
    by rw [hgap, hratio]; linarith, by rw [hgap, hschur, hratio]; linarith⟩

/-- **MIMO `Fin 2` boundary witness for zero optimality gap**: on the same controllable,
observable `Fin 2` stabilizing LQG plant with `Aa = 0`, `Qa = 1`, `Se = 1`, all standing
hypotheses hold and `optCusumExpectedKLD - suboptCusumKLD = 0`. -/
theorem exists_optimalityGap_eq_zero_counterexample :
    ∃ (A B C Q R W U P S Aa Qa Se : Matrix (Fin 2) (Fin 2) ℝ),
      let K := kalmanFilterGain C R P
      let L := watermarkLqrGain A B U S
      let calA := attackFilterMatrix A B C K L
      let Ezz0 := attackObsCov Aa Qa
      let Sγ := kalmanInnovCov C R P
      let Sγ_tilde := attackInnovCov A B C K L Aa Ezz0 Se
      Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧
        Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ U.PosDef ∧ Qa.PosDef ∧ Se.PosDef ∧
        IsStabilizingFilterDARE A C Q R P ∧ Matrix.IsStabilizingDARE A B W U S ∧
        calA.IsSchurStable ∧ Aa.IsSchurStable ∧
        optCusumExpectedKLD Sγ Sγ_tilde Qa - suboptCusumKLD C B Sγ Sγ_tilde Se = 0 := by
  let Z2 : Matrix (Fin 2) (Fin 2) ℝ := 0
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  refine ⟨Z2, I2, I2, I2, I2, I2, I2, I2, I2, Z2, I2, I2, ?_⟩
  dsimp only
  obtain ⟨hctrl, hobs, hfdare, hdare, hcalA, _⟩ := zero_lqg_standing_props (n := Fin 2)
  have hEzz0 : attackObsCov Z2 I2 = I2 :=
    (eq_attackObsCov_of_lyapunov Matrix.isSchurStable_zero (by simp [I2])).symm
  obtain ⟨hgap, _⟩ := zero_lqg_gap_eq Matrix.PosDef.one hEzz0
  refine ⟨hctrl, hobs, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, hfdare, hdare, hcalA,
    Matrix.isSchurStable_zero, ?_⟩
  rw [hgap, div_self Matrix.PosDef.one.det_pos.ne', Real.log_one, mul_zero]

end DiscrepancyCounterexamples

end Papers.arxiv_2101_01466
end
