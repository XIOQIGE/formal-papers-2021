module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abanoub M. Girgis, Jihong Park, Mehdi
   Bennis, Mérouane Debbah, "Predictive Control and Communication Co-Design via Two-Way Gaussian
   Process Regression and AoI-Aware Scheduling", arXiv:2101.11647 (v1),
   https://arxiv.org/abs/2101.11647. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Papers.arxiv_2101_11647.ChannelEstimation
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Gaussian.LowDimension
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Gaussian Conditional MMSE Law and Gaussian Process Regression Prediction

Formalizes Section II-C Gaussian MMSE laws and Section II-D Gaussian Process Regression (GPR) of
`arXiv:2101.11647v1` under standard Lean axioms on `Mathlib`, `TauCeti`, and `PaperLib` types:
1. **Gaussian conditional MMSE law**: `mmseJointCov`, `hasLaw_mmseJoint`, conditional mean/cov
   identities, `condDistrib_mmse_eq`, `condExp_mmse_eq`, and Gaussian law/independence of
   `mmseError`.
2. **Reception count & scalar GPR observation**: `rxCount`, `rxCountUpTo`, and `gprNoisyObs`.
3. **SE + periodic GPR kernel**: `seKernel`, `periodicKernel`, `gprKernel`, `gprGramMatrix`,
   `gprNoisyGramMatrix`, Mercer positive semidefiniteness, and strict positive definiteness.
4. **Joint GP prior, posterior law, $L^2(\mu)$ moments, and vector stack**: `IsGaussianProcess`
   joint law, `gprPosteriorMean`, `gprPosteriorVar`, Schur nonnegativity, `condDistrib_gpr_eq`,
   `condExp_gpr_eq`, error independence, $L^2(\mu)$ Gauss–Markov moments, `gprPredVec`, and
   `gprPredCovDiag`.

## Source correspondence (`IEEE_TCOM_V2_JH.tex`, `arXiv:2101.11647v1`)
- Eqs. (5)–(7) (Sec. II-C, lines 226–234): `mmseJointCov`, `hasLaw_mmseJoint`,
  `gaussianCondMean_mmseJointCov`, `gaussianCondCov_mmseJointCov`, `condDistrib_mmse_eq`,
  `indepFun_mmseError_channelOutput`, `indepFun_mmseError_mmseEstimate`, `hasLaw_mmseError`,
  `condExp_mmse_eq`.
- Sec. II-D reception & GPR kernel Eq. (8) (lines 238–242): `rxCount`, `rxCountUpTo`,
  `gprNoisyObs`, `seKernel`, `periodicKernel`, `gprKernel`, `gprGramMatrix`, `gprNoisyGramMatrix`,
  `posSemidef_seKernel`, `posSemidef_periodicKernel`, `posSemidef_gprKernel`,
  `posDef_gprNoisyGramMatrix_gprKernel`.
- Eqs. (9)–(12) (lines 244–263): `gprCrossCov`,
  `gprJointCov`, `hasLaw_isGaussianProcess_gprJoint`, `gprPosteriorMean`, `gprPosteriorVar`,
  `gprPredError`, `gprPosteriorVar_nonneg`, `gprPosteriorVar_noisy_nonneg`, `condDistrib_gpr_eq`,
  `indepFun_gprPredError_gprPosteriorMean`, `hasLaw_gprPredError`, `condExp_gpr_eq`,
  `gprPredError_mean_variance_cov`.
- Eqs. (13)–(14) (lines 265–273): `gprPredVec`, `gprPredErrorVec`,
  `gprPredCovDiag`, `posSemidef_gprPredCovDiag`, `vecCov_eq_gprPredCovDiag`. -/

public section

namespace Papers.arxiv_2101_11647

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace Topology NNReal

private lemma posSemidef_conj_real {ι κ : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (L : Matrix κ ι ℝ) : (L * S * Lᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same L

section GaussianHelpers
variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {μ : Measure Ω}

private lemma hasLaw_map_matrix_zero {X : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 S) μ) (L : Matrix κ ι ℝ) :
    HasLaw (fun ω ↦ L.toEuclideanLin (X ω)) (multivariateGaussian 0 (L * S * Lᵀ)) μ := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian 0 hS L 0
  rw [map_zero, add_zero] at hmap
  simpa only [Function.comp_def, add_zero] using HasLaw.comp ⟨by fun_prop, hmap⟩ hX
private lemma hasLaw_and_indepFun_gaussianError {X₁ : Ω → EuclideanSpace ℝ ι}
    {X₂ : Ω → EuclideanSpace ℝ κ} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef)
    (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef)
    (hLaw : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (X₁ ω, X₂ ω))
      (multivariateGaussian 0 S) μ) :
    let A := S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹
    IndepFun (fun ω ↦ A.toEuclideanLin (X₂ ω) - X₁ ω) X₂ μ ∧
      HasLaw (fun ω ↦ A.toEuclideanLin (X₂ ω) - X₁ ω)
        (multivariateGaussian 0 S.gaussianCondCov) μ := by
  intro A; have hind := hLaw.indepFun_gaussianResidual
  rw [covariancePseudoInverse_of_posDef hS₂₂] at hind
  have hind' : IndepFun (fun ω ↦ A.toEuclideanLin (X₂ ω) - X₁ ω) X₂ μ :=
    (hind.comp (φ := fun u : EuclideanSpace ℝ ι ↦ -u) (ψ := id) (by fun_prop) measurable_id).congr
      (Eventually.of_forall fun ω ↦ by
        change -(X₁ ω - 0 - A.toEuclideanLin (X₂ ω - 0)) = A.toEuclideanLin (X₂ ω) - X₁ ω
        simp [neg_sub]) (Eventually.of_forall fun _ ↦ rfl)
  let S₁₁ := S.submatrix Sum.inl Sum.inl; let S₁₂ := S.submatrix Sum.inl Sum.inr
  let S₂₁ := S.submatrix Sum.inr Sum.inl; let S₂₂ := S.submatrix Sum.inr Sum.inr
  let L : Matrix ι (ι ⊕ κ) ℝ := fromCols (-1) A
  have hblocks : fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S := by ext (i | i) (j | j) <;> rfl
  have hAS₂₂ : A * S₂₂ = S₁₂ := by simp [A, S₁₂, S₂₂, Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS₂₂.isUnit)]
  have hcov : L * S * Lᵀ = S.gaussianCondCov := by
    have h₁ : L * S * Lᵀ = (-S₁₁ + A * S₂₁) * (-1) + (-S₁₂ + A * S₂₂) * Aᵀ := by
      rw [← hblocks]; simp [L, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
    rw [gaussianCondCov_of_posDef hS₂₂, h₁, hAS₂₂, neg_add_cancel, Matrix.zero_mul, add_zero,
      Matrix.mul_neg, Matrix.mul_one, neg_add_rev, neg_neg, sub_eq_add_neg, add_comm]
  refine ⟨hind', (hcov ▸ hasLaw_map_matrix_zero hS hLaw L).congr
    (Eventually.of_forall fun ω ↦ ?_)⟩
  let z := EuclideanSpace.sumEquivProd.symm (X₁ ω, X₂ ω)
  have hz : z.ofLp = Sum.elim (X₁ ω).ofLp (X₂ ω).ofLp := by ext (i | j) <;> rfl
  ext i; change (A.toEuclideanLin (X₂ ω)).ofLp i - (X₁ ω).ofLp i = (L.toEuclideanLin z).ofLp i
  rw [congr_fun (ofLp_toLpLin 2 2 L z) i, congr_fun (ofLp_toLpLin 2 2 A (X₂ ω)) i, hz]
  simp [L, toLin'_apply, fromCols_mulVec, neg_mulVec, one_mulVec, sub_eq_neg_add, add_comm]
end GaussianHelpers

/-! ### Section II-C: Multivariate Gaussian conditional law for linear MMSE -/

section GaussianMMSE
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Joint covariance matrix of $(q, y)$ on $\iota \oplus \iota$ for $y = \sqrt{P}\,H q + n$. -/
@[expose]
noncomputable def mmseJointCov (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks Sq (Sq * (Real.sqrt P • H)ᵀ) ((Real.sqrt P • H) * Sq)
  (kalmanInnovCov (Real.sqrt P • H) (N₀ • (1 : Matrix ι ι ℝ)) Sq)
/-- Definitional block formula for `mmseJointCov`. -/
theorem mmseJointCov_def (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) :
    mmseJointCov P Sq H N₀ = fromBlocks Sq (Sq * (Real.sqrt P • H)ᵀ) ((Real.sqrt P • H) * Sq)
      (kalmanInnovCov (Real.sqrt P • H) (N₀ • (1 : Matrix ι ι ℝ)) Sq) := rfl
private lemma mmseJointCov_eq_sum_fromRows (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) :
    (Matrix.fromRows (1 : Matrix ι ι ℝ) (Real.sqrt P • H)) * Sq *
        (Matrix.fromRows (1 : Matrix ι ι ℝ) (Real.sqrt P • H))ᵀ +
      (Matrix.fromRows (0 : Matrix ι ι ℝ) 1) * (N₀ • (1 : Matrix ι ι ℝ)) *
        (Matrix.fromRows (0 : Matrix ι ι ℝ) 1)ᵀ = mmseJointCov P Sq H N₀ := by
  simp only [mmseJointCov_def, kalmanInnovCov_def, Matrix.fromRows_mul, Matrix.transpose_fromRows]
  ext (i | i) (a | a) <;> simp [Matrix.mul_assoc]
private lemma mmseJointCov_gain (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) :
    (mmseJointCov P Sq H N₀).submatrix Sum.inl Sum.inr *
      ((mmseJointCov P Sq H N₀).submatrix Sum.inr Sum.inr)⁻¹ = mmseGain P Sq H N₀ := by
  rw [mmseGain_def, kalmanFilterGain_eq_mul_inv_kalmanInnovCov]; rfl
private lemma toLp_mmseError_eq (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) (q y : ι → ℝ) :
    (mmseGain P Sq H N₀).toEuclideanLin (WithLp.toLp 2 y) - WithLp.toLp 2 q =
      WithLp.toLp 2 (mmseError P Sq H N₀ q y) := by
  ext i; simpa only [WithLp.ofLp_sub, Pi.sub_apply, mmseError_def, mmseEstimate_def,
    Matrix.toLin'_apply] using congr_arg (· - q i)
      (congr_fun (Matrix.ofLp_toLpLin 2 2 (mmseGain P Sq H N₀) (WithLp.toLp 2 y)) i)
/-- Positive semidefiniteness of `mmseJointCov` for $\mathcal{S}_q \succeq 0$ and $N_0 \ge 0$. -/
theorem posSemidef_mmseJointCov (P : ℝ) {Sq : Matrix ι ι ℝ} (hSq : Sq.PosSemidef)
    (H : Matrix ι ι ℝ) {N₀ : ℝ} (hN₀ : 0 ≤ N₀) : (mmseJointCov P Sq H N₀).PosSemidef := by
  rw [← mmseJointCov_eq_sum_fromRows]; exact (posSemidef_conj_real hSq _).add
    (posSemidef_conj_real ((Matrix.PosSemidef.one : (1 : Matrix ι ι ℝ).PosSemidef).smul hN₀) _)
/-- Joint zero-mean multivariate Gaussian law of $(q, y)$ for independent Gaussian $(q, n)$. -/
theorem hasLaw_mmseJoint {μ : Measure Ω} {q n : Ω → ι → ℝ} (P : ℝ) {Sq : Matrix ι ι ℝ}
    (hSq : Sq.PosSemidef) (H : Matrix ι ι ℝ) {N₀ : ℝ} (hN₀ : 0 ≤ N₀)
    (hq : HasLaw (fun ω ↦ WithLp.toLp 2 (q ω)) (multivariateGaussian 0 Sq) μ)
    (hn : HasLaw (fun ω ↦ WithLp.toLp 2 (n ω))
      (multivariateGaussian 0 (N₀ • (1 : Matrix ι ι ℝ))) μ) (hqn : IndepFun q n μ) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (WithLp.toLp 2 (q ω), WithLp.toLp 2 (channelOutput P 1 H (q ω) (n ω))))
      (multivariateGaussian 0 (mmseJointCov P Sq H N₀)) μ := by
  let : IsProbabilityMeasure μ := hq.hasGaussianLaw.isProbabilityMeasure
  let L₁ : Matrix (ι ⊕ ι) ι ℝ := Matrix.fromRows 1 (Real.sqrt P • H)
  let L₂ : Matrix (ι ⊕ ι) ι ℝ := Matrix.fromRows 0 1
  have hN := (Matrix.PosSemidef.one : (1 : Matrix ι ι ℝ).PosSemidef).smul hN₀
  have hprod := ((hqn.comp (by fun_prop) (by fun_prop)).comp (by fun_prop)
    (by fun_prop)).hasLaw_prod (hasLaw_map_matrix_zero hSq hq L₁)
      (hasLaw_map_matrix_zero hN hn L₂)
  have hadd : HasLaw (fun ω ↦ L₁.toEuclideanLin (WithLp.toLp 2 (q ω)) +
        L₂.toEuclideanLin (WithLp.toLp 2 (n ω)))
      ((multivariateGaussian 0 (L₁ * Sq * L₁ᵀ)) ∗
        (multivariateGaussian 0 (L₂ * (N₀ • (1 : Matrix ι ι ℝ)) * L₂ᵀ))) μ := ⟨by fun_prop, by
    rw [Measure.conv, ← hprod.map_eq,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hprod.aemeasurable]; rfl⟩
  rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
      (posSemidef_conj_real hSq L₁) (posSemidef_conj_real hN L₂),
    add_zero, mmseJointCov_eq_sum_fromRows P Sq H N₀] at hadd
  refine hadd.congr (Eventually.of_forall fun ω ↦ ?_)
  ext k; change (EuclideanSpace.sumEquivProd.symm _).ofLp k =
    (L₁.toEuclideanLin (WithLp.toLp 2 (q ω))).ofLp k +
      (L₂.toEuclideanLin (WithLp.toLp 2 (n ω))).ofLp k
  rw [congr_fun (Matrix.ofLp_toLpLin 2 2 L₁ (WithLp.toLp 2 (q ω))) k,
    congr_fun (Matrix.ofLp_toLpLin 2 2 L₂ (WithLp.toLp 2 (n ω))) k]
  rcases k with i | i <;> simp [L₁, L₂, Matrix.toLin'_apply, Matrix.fromRows_mulVec,
    channelOutput_one]
/-- Gaussian conditional mean identity $\mathbb{E}[q \mid y] = G y$ for `mmseJointCov`. -/
theorem gaussianCondMean_mmseJointCov (P : ℝ) {Sq : Matrix ι ι ℝ} (hSq : Sq.PosSemidef)
    (H : Matrix ι ι ℝ) {N₀ : ℝ} (hN₀ : 0 < N₀) (y : ι → ℝ) :
    EuclideanSpace.gaussianCondMean 0 (mmseJointCov P Sq H N₀) (WithLp.toLp 2 y) =
      WithLp.toLp 2 (mmseEstimate P Sq H N₀ y) := by
  have hS₂₂ : ((mmseJointCov P Sq H N₀).submatrix Sum.inr Sum.inr).PosDef :=
    posDef_mmseInnovCov P hSq H hN₀
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0 hS₂₂, mmseJointCov_gain]; ext i
  simp only [map_zero, Prod.fst_zero, Prod.snd_zero, sub_zero, zero_add, mmseEstimate_def]
  exact congr_fun (Matrix.ofLp_toLpLin 2 2 (mmseGain P Sq H N₀) (WithLp.toLp 2 y)) i
/-- Gaussian conditional covariance identity `gaussianCondCov = mmseErrorCov`. -/
theorem gaussianCondCov_mmseJointCov (P : ℝ) {Sq : Matrix ι ι ℝ} (hSq : Sq.PosSemidef)
    (H : Matrix ι ι ℝ) {N₀ : ℝ} (hN₀ : 0 < N₀) :
    (mmseJointCov P Sq H N₀).gaussianCondCov = mmseErrorCov P Sq H N₀ := by
  have hS₂₂ : ((mmseJointCov P Sq H N₀).submatrix Sum.inr Sum.inr).PosDef :=
    posDef_mmseInnovCov P hSq H hN₀
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, mmseErrorCov_def, mmseGain_def,
    kalmanFilterGain_eq_mul_inv_kalmanInnovCov]
  change Sq - (Sq * (Real.sqrt P • H)ᵀ) *
    (kalmanInnovCov (Real.sqrt P • H) (N₀ • (1 : Matrix ι ι ℝ)) Sq)⁻¹ *
    ((Real.sqrt P • H) * Sq) = _; simp only [Matrix.mul_assoc]

section MMSEGaussianLaw
variable {μ : Measure Ω} {q n : Ω → ι → ℝ} (P : ℝ) {Sq : Matrix ι ι ℝ} (hSq : Sq.PosSemidef)
  (H : Matrix ι ι ℝ) {N₀ : ℝ} (hN₀ : 0 < N₀)
  (hq : HasLaw (fun ω ↦ WithLp.toLp 2 (q ω)) (multivariateGaussian 0 Sq) μ)
  (hn : HasLaw (fun ω ↦ WithLp.toLp 2 (n ω))
    (multivariateGaussian 0 (N₀ • (1 : Matrix ι ι ℝ))) μ) (hqn : IndepFun q n μ)
include hSq hN₀ hq hn hqn
/-- Regular conditional distribution of $q$ given $y = \sqrt{P}\,H q + n$. -/
theorem condDistrib_mmse_eq [IsFiniteMeasure μ] :
    ∀ᵐ y ∂μ.map (fun ω ↦ WithLp.toLp 2 (channelOutput P 1 H (q ω) (n ω))),
      condDistrib (fun ω ↦ WithLp.toLp 2 (q ω))
          (fun ω ↦ WithLp.toLp 2 (channelOutput P 1 H (q ω) (n ω))) μ y =
        multivariateGaussian (WithLp.toLp 2 (mmseEstimate P Sq H N₀ y.ofLp))
          (mmseErrorCov P Sq H N₀) := by
  filter_upwards [TauCeti.Probability.condDistrib_multivariateGaussian
    (fun ω ↦ EuclideanSpace.sumEquivProd.symm
      (WithLp.toLp 2 (q ω), WithLp.toLp 2 (channelOutput P 1 H (q ω) (n ω))))
    0 (hasLaw_mmseJoint P hSq H hN₀.le hq hn hqn) (posSemidef_mmseJointCov P hSq H hN₀.le)]
    with y hy; refine hy.trans ?_
  rw [EuclideanSpace.gaussianCondKernel_apply, show y = WithLp.toLp 2 y.ofLp from rfl,
    gaussianCondMean_mmseJointCov P hSq H hN₀ y.ofLp, gaussianCondCov_mmseJointCov P hSq H hN₀]
/-- Stochastic independence of `mmseError` and `channelOutput` for jointly Gaussian $(q, n)$. -/
theorem indepFun_mmseError_channelOutput :
    IndepFun (fun ω ↦ mmseError P Sq H N₀ (q ω) (channelOutput P 1 H (q ω) (n ω)))
      (fun ω ↦ channelOutput P 1 H (q ω) (n ω)) μ := by
  have herr := (hasLaw_and_indepFun_gaussianError (posSemidef_mmseJointCov P hSq H hN₀.le)
    (posDef_mmseInnovCov P hSq H hN₀) (hasLaw_mmseJoint P hSq H hN₀.le hq hn hqn)).1
  rw [mmseJointCov_gain] at herr
  exact (herr.comp (φ := WithLp.ofLp) (ψ := WithLp.ofLp) (by fun_prop) (by fun_prop)).congr
    (Eventually.of_forall fun ω ↦ congr_arg WithLp.ofLp
      (toLp_mmseError_eq P Sq H N₀ (q ω) (channelOutput P 1 H (q ω) (n ω)))) EventuallyEq.rfl
/-- Stochastic independence of `mmseError` and `mmseEstimate` for jointly Gaussian $(q, n)$. -/
theorem indepFun_mmseError_mmseEstimate :
    IndepFun (fun ω ↦ mmseError P Sq H N₀ (q ω) (channelOutput P 1 H (q ω) (n ω)))
      (fun ω ↦ mmseEstimate P Sq H N₀ (channelOutput P 1 H (q ω) (n ω))) μ :=
  (indepFun_mmseError_channelOutput P hSq H hN₀ hq hn hqn).comp measurable_id
    ((funext (mmseEstimate_def P Sq H N₀)).symm ▸
      (Matrix.mulVecLin (mmseGain P Sq H N₀)).continuous_of_finiteDimensional.measurable)
/-- Zero-mean multivariate Gaussian law $\mathcal{N}(0, V)$ of `mmseError`. -/
theorem hasLaw_mmseError :
    HasLaw (fun ω ↦ WithLp.toLp 2 (mmseError P Sq H N₀ (q ω) (channelOutput P 1 H (q ω) (n ω))))
      (multivariateGaussian 0 (mmseErrorCov P Sq H N₀)) μ := by
  have herr := (hasLaw_and_indepFun_gaussianError (posSemidef_mmseJointCov P hSq H hN₀.le)
    (posDef_mmseInnovCov P hSq H hN₀) (hasLaw_mmseJoint P hSq H hN₀.le hq hn hqn)).2
  rw [mmseJointCov_gain, gaussianCondCov_mmseJointCov P hSq H hN₀] at herr
  exact herr.congr (Eventually.of_forall fun ω ↦
    (toLp_mmseError_eq P Sq H N₀ (q ω) (channelOutput P 1 H (q ω) (n ω))).symm)

/-- Almost-sure conditional expectation identity $\mathbb{E}[q \mid \sigma(y)] = G y$ for jointly
Gaussian independent $(q, n)$ and measurable $(q, n)$. -/
theorem condExp_mmse_eq (hq_m : Measurable q) (hn_m : Measurable n) (j : ι) :
    μ[fun ω ↦ q ω j |
        MeasurableSpace.comap (fun ω ↦ channelOutput P 1 H (q ω) (n ω)) inferInstance] =ᵐ[μ]
      fun ω ↦ mmseEstimate P Sq H N₀ (channelOutput P 1 H (q ω) (n ω)) j := by
  let : IsProbabilityMeasure μ := hq.hasGaussianLaw.isProbabilityMeasure
  let y : Ω → ι → ℝ := fun ω ↦ channelOutput P 1 H (q ω) (n ω)
  let v : Ω → ι → ℝ := fun ω ↦ mmseError P Sq H N₀ (q ω) (y ω)
  let qBar : Ω → ι → ℝ := fun ω ↦ mmseEstimate P Sq H N₀ (y ω)
  have hy_m : Measurable y := by
    simp only [y, channelOutput_def]; fun_prop
  have hv_m : Measurable v := by
    simp only [v, mmseError_def, mmseEstimate_def]; fun_prop
  have hv_law :
      HasLaw (fun ω ↦ v ω j) (gaussianReal 0 ((mmseErrorCov P Sq H N₀) j j).toNNReal) μ := by
    simpa only [v, y, Function.comp_def, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply] using
      (measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ ι)) (posSemidef_mmseErrorCov P hSq H hN₀) (i := j)).hasLaw.comp
        (hasLaw_mmseError P hSq H hN₀ hq hn hqn)
  have hqj_law : HasLaw (fun ω ↦ q ω j) (gaussianReal 0 (Sq j j).toNNReal) μ := by
    simpa only [Function.comp_def, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply] using
      (measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ ι)) hSq (i := j)).hasLaw.comp hq
  have hv_int : Integrable (fun ω ↦ v ω j) μ :=
    hv_law.hasGaussianLaw.memLp_two.integrable one_le_two
  have hqBar_int : Integrable (fun ω ↦ qBar ω j) μ :=
    ((hqj_law.hasGaussianLaw.memLp_two.integrable one_le_two).add hv_int).congr
      (Eventually.of_forall fun ω ↦
        congr_fun (add_mmseError_eq_mmseEstimate P Sq H N₀ (q ω) (y ω)) j)
  have hv0 : ∫ ω, v ω j ∂μ = 0 := by rw [hv_law.integral_eq, integral_id_gaussianReal]
  let mOrig : MeasurableSpace Ω := inferInstance
  have hind := indepFun_mmseError_channelOutput P hSq H hN₀ hq hn hqn
  let mY := MeasurableSpace.comap y inferInstance
  let mV := MeasurableSpace.comap v inferInstance
  have hy_mY : @Measurable Ω (ι → ℝ) mY _ y := comap_measurable y
  have hv_mV : @Measurable Ω (ι → ℝ) mV _ v := comap_measurable v
  have hφ : Measurable (fun z : ι → ℝ ↦ mmseEstimate P Sq H N₀ z j) := by
    simp only [mmseEstimate_apply]; fun_prop
  have hqBar_mY : StronglyMeasurable[mY] (fun ω ↦ qBar ω j) :=
    (hφ.comp hy_mY).stronglyMeasurable
  have hvj_mV : StronglyMeasurable[mV] (fun ω ↦ v ω j) :=
    ((measurable_pi_apply j).comp hv_mV).stronglyMeasurable
  have hce_bar : μ[fun ω ↦ qBar ω j | mY] = fun ω ↦ qBar ω j :=
    condExp_of_stronglyMeasurable (m₀ := mOrig) hy_m.comap_le hqBar_mY hqBar_int
  have hce_v : μ[fun ω ↦ v ω j | mY] =ᵐ[μ] 0 :=
    (condExp_indep_eq (m := mOrig) hv_m.comap_le hy_m.comap_le hvj_mV hind).trans
      (EventuallyEq.of_eq (funext fun _ ↦ hv0))
  rw [show (fun ω ↦ q ω j) = (fun ω ↦ qBar ω j) - fun ω ↦ v ω j from
    funext fun ω ↦ by simp [qBar, v, mmseError_def]]
  filter_upwards [condExp_sub hqBar_int hv_int mY, hce_v] with ω hsub hvz
  simp only [Pi.sub_apply, Pi.zero_apply] at hsub hvz ⊢
  rw [hsub, hce_bar, hvz, sub_zero]
end MMSEGaussianLaw
end GaussianMMSE

/-! ### Section II-D: Reception count and scalar GPR observation model -/

section ReceptionCountAndObs
variable {τ : Type*}

/-- Cumulative count $n_l = \sum_{k'} \xi_{k'}$ of received updates over a finite epoch set. -/
@[expose]
def rxCount [Fintype τ] (ξ : τ → ℝ) : ℝ := ∑ k', ξ k'
/-- Definitional formula for `rxCount`. -/
theorem rxCount_def [Fintype τ] (ξ : τ → ℝ) : rxCount ξ = ∑ k', ξ k' := rfl
/-- Bounds $0 \le n_l \le |\tau|$ for binary reception indicators $\xi_{k'} \in \{0, 1\}$. -/
theorem rxCount_mem_Icc_of_binary [Fintype τ] {ξ : τ → ℝ} (hξ : ∀ k', ξ k' = 0 ∨ ξ k' = 1) :
    0 ≤ rxCount ξ ∧ rxCount ξ ≤ Fintype.card τ :=
  ⟨Finset.sum_nonneg fun k' _ ↦ by rcases hξ k' with h | h <;> linarith, by
    simpa [rxCount_def] using Finset.sum_le_sum (s := Finset.univ) fun k' _ ↦
      show ξ k' ≤ (1 : ℝ) by rcases hξ k' with h | h <;> linarith⟩
/-- Finite-horizon $1$-indexed reception count $n_l = \sum_{k'=1}^n \xi_{k'}$ up to epoch $n$. -/
@[expose]
def rxCountUpTo (ξ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k' ∈ Finset.range n, ξ (k' + 1)
/-- Definitional formula for `rxCountUpTo`. -/
theorem rxCountUpTo_def (ξ : ℕ → ℝ) (n : ℕ) : rxCountUpTo ξ n = ∑ k' ∈ range n, ξ (k' + 1) := rfl
@[simp, grind =] lemma rxCountUpTo_zero (ξ : ℕ → ℝ) : rxCountUpTo ξ 0 = 0 := rfl
@[simp, grind =] lemma rxCountUpTo_succ (ξ : ℕ → ℝ) (n : ℕ) :
    rxCountUpTo ξ (n + 1) = rxCountUpTo ξ n + ξ (n + 1) := Finset.sum_range_succ _ n
/-- Bounds $0 \le \sum_{k'=1}^n \xi_{k'} \le n$ for binary indicators $\xi_{k'} \in \{0, 1\}$. -/
theorem rxCountUpTo_mem_Icc_of_binary {ξ : ℕ → ℝ} (hξ : ∀ k, ξ (k + 1) = 0 ∨ ξ (k + 1) = 1)
    (n : ℕ) : 0 ≤ rxCountUpTo ξ n ∧ rxCountUpTo ξ n ≤ n :=
  ⟨Finset.sum_nonneg fun k _ ↦ by rcases hξ k with h | h <;> linarith, by
    simpa [rxCountUpTo_def] using Finset.sum_le_sum (s := Finset.range n) fun k _ ↦
      show ξ (k + 1) ≤ (1 : ℝ) by rcases hξ k with h | h <;> linarith⟩
/-- Noisy scalar GPR regression observation $\bar{q}(j) = g_j(k') + \epsilon$. -/
@[expose]
def gprNoisyObs (g eps : ℝ) : ℝ := g + eps
/-- Definitional formula for `gprNoisyObs`. -/
theorem gprNoisyObs_def (g eps : ℝ) : gprNoisyObs g eps = g + eps := rfl
@[simp, grind =] lemma gprNoisyObs_apply (g eps : ℝ) : gprNoisyObs g eps = g + eps := rfl
end ReceptionCountAndObs

/-! ### Section II-D: Squared-exponential and periodic GPR covariance kernel -/

section GPRKernel
variable {n : Type*}

/-- Squared-exponential kernel $k_{\mathrm{SE}}(t, t') = h_q^2 \exp(-(t - t')^2 / (2 h_k^2))$. -/
@[expose]
noncomputable def seKernel (hq hk t s : ℝ) : ℝ := hq ^ 2 * Real.exp (-(t - s) ^ 2 / (2 * hk ^ 2))
/-- Definitional formula for `seKernel`. -/
theorem seKernel_def (hq hk t t' : ℝ) :
    seKernel hq hk t t' = hq ^ 2 * Real.exp (-(t - t') ^ 2 / (2 * hk ^ 2)) := rfl
/-- Periodic covariance kernel $k_{\mathrm{per}}(t, t') = \exp(-2 \sin^2(\nu \pi (t - t')))$. -/
@[expose]
noncomputable def periodicKernel (ν t t' : ℝ) : ℝ :=
  Real.exp (-2 * Real.sin (ν * Real.pi * (t - t')) ^ 2)
/-- Definitional formula for `periodicKernel`. -/
theorem periodicKernel_def (ν t t' : ℝ) :
    periodicKernel ν t t' = Real.exp (-2 * Real.sin (ν * Real.pi * (t - t')) ^ 2) := rfl
/-- Composite squared-exponential plus periodic GPR covariance kernel. -/
@[expose]
noncomputable def gprKernel (hq hk ν t t' : ℝ) : ℝ := seKernel hq hk t t' + periodicKernel ν t t'
/-- Definitional formula for `gprKernel`. -/
theorem gprKernel_def (hq hk ν t t' : ℝ) :
    gprKernel hq hk ν t t' = seKernel hq hk t t' + periodicKernel ν t t' := rfl
/-- Symmetry of `gprKernel` in its time arguments. -/
theorem gprKernel_comm (hq hk ν t t' : ℝ) : gprKernel hq hk ν t t' = gprKernel hq hk ν t' t := by
  simp only [gprKernel_def, seKernel_def, periodicKernel_def, show (t - t') ^ 2 = (t' - t) ^ 2 by
    ring, show ν * Real.pi * (t' - t) = -(ν * Real.pi * (t - t')) by ring, Real.sin_neg, neg_sq]
/-- Diagonal evaluation $\mathcal{R}(t, t) = h_q^2 + 1$ of `gprKernel`. -/
@[simp] theorem gprKernel_self (hq hk ν t : ℝ) : gprKernel hq hk ν t t = hq ^ 2 + 1 := by
  simp [gprKernel_def, seKernel_def, periodicKernel_def]
/-- Shift stationarity $\mathcal{R}(t + c, t' + c) = \mathcal{R}(t, t')$ of `gprKernel`. -/
theorem gprKernel_add_right (hq hk ν t t' c : ℝ) :
    gprKernel hq hk ν (t + c) (t' + c) = gprKernel hq hk ν t t' := by
  simp only [gprKernel_def, seKernel_def, periodicKernel_def, add_sub_add_right_eq_sub]
/-- Periodicity of `periodicKernel` with period $1 / \nu$ when $\nu \ne 0$. -/
theorem periodicKernel_periodic {ν : ℝ} (hν : ν ≠ 0) (t t' : ℝ) :
    periodicKernel ν (t + 1 / ν) t' = periodicKernel ν t t' := by
  rw [periodicKernel_def, periodicKernel_def, show ν * Real.pi * (t + 1 / ν - t') =
    ν * Real.pi * (t - t') + Real.pi by field_simp; ring, Real.sin_add_pi, neg_sq]
/-- Strict positivity $0 < \mathcal{R}(t, t')$ of `gprKernel`. -/
theorem gprKernel_pos (hq hk ν t t' : ℝ) : 0 < gprKernel hq hk ν t t' :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg hq) (Real.exp_nonneg _)) (Real.exp_pos _)
/-- Diagonal upper bound $\mathcal{R}(t, t') \le h_q^2 + 1$ of `gprKernel`. -/
theorem gprKernel_le_self (hq hk ν t t' : ℝ) : gprKernel hq hk ν t t' ≤ hq ^ 2 + 1 := by
  rw [gprKernel_def, seKernel_def, periodicKernel_def]
  have h₁ : Real.exp (-(t - t') ^ 2 / (2 * hk ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (mul_nonneg zero_le_two (sq_nonneg hk)))
  have h₂ : Real.exp (-2 * Real.sin (ν * Real.pi * (t - t')) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.sin (ν * Real.pi * (t - t')))])
  nlinarith [sq_nonneg hq]
/-- Finite-sample GPR covariance Gram matrix $\mathbf{R}(\mathbf{k}', \mathbf{k}')$. -/
@[expose]
def gprGramMatrix (R : ℝ → ℝ → ℝ) (kObs : n → ℝ) : Matrix n n ℝ := fun a b ↦ R (kObs a) (kObs b)
/-- Definitional formula for `gprGramMatrix`. -/
theorem gprGramMatrix_def (R : ℝ → ℝ → ℝ) (kObs : n → ℝ) :
    gprGramMatrix R kObs = fun a b ↦ R (kObs a) (kObs b) := rfl
@[simp, grind =] lemma gprGramMatrix_apply (R : ℝ → ℝ → ℝ) (kObs : n → ℝ) (a b : n) :
    gprGramMatrix R kObs a b = R (kObs a) (kObs b) := rfl
private lemma posSemidef_exp_of_posSemidef [Finite n] {K : Matrix n n ℝ} (hK : K.PosSemidef) :
    (Matrix.of fun a b ↦ Real.exp (K a b)).PosSemidef := by
  let _ := Fintype.ofFinite n; refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext a b; exact congr_arg Real.exp (by simpa using hK.isHermitian.apply a b)
  · have hpow (m : ℕ) : 0 ≤ ∑ a : n, ∑ b : n, x a * (K a b ^ m / (m.factorial : ℝ)) * x b := by
      have hc : (Matrix.of fun _ _ : n ↦ ((m.factorial : ℝ))⁻¹).PosSemidef :=
        TauCeti.posSemidef_const_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hm : (Matrix.of fun a b ↦ K a b ^ m).PosSemidef := hK.hadamard_pow m
      simpa only [dotProduct, mulVec, hadamard_apply, of_apply, star_trivial, mul_sum,
        div_eq_inv_mul, mul_assoc] using (hc.hadamard hm).dotProduct_mulVec_nonneg x
    have hsum : HasSum (fun m : ℕ ↦ ∑ a : n, ∑ b : n, x a * (K a b ^ m / (m.factorial : ℝ)) * x b)
        (∑ a : n, ∑ b : n, x a * Real.exp (K a b) * x b) :=
      hasSum_sum fun a _ ↦ hasSum_sum fun b _ ↦ by rw [Real.exp_eq_exp_ℝ]; exact
        ((NormedSpace.expSeries_div_hasSum_exp (K a b)).mul_left (x a)).mul_right (x b)
    simpa only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum,
      mul_assoc] using
      ge_of_tendsto' hsum.tendsto_sum_nat fun _ ↦ Finset.sum_nonneg fun m _ ↦ hpow m
/-- Mercer positive semidefiniteness of the squared-exponential Gram matrix. -/
theorem posSemidef_seKernel [Finite n] (hq hk : ℝ) (kObs : n → ℝ) :
    (gprGramMatrix (seKernel hq hk) kObs).PosSemidef := by
  by_cases hhk : hk = 0
  · exact (show gprGramMatrix (seKernel hq hk) kObs = fun _ _ : n ↦ hq ^ 2 by
      ext a b; simp [seKernel_def, hhk]) ▸ TauCeti.posSemidef_const_of_nonneg (sq_nonneg hq)
  · let d : n → ℝ := fun a ↦ hq * Real.exp (-(kObs a) ^ 2 / (2 * hk ^ 2))
    let g : n → ℝ := fun a ↦ kObs a / hk
    have hd : (Matrix.of fun a b ↦ star (d a) * d b).PosSemidef := TauCeti.posSemidef_rankOne d
    have hg : (Matrix.of fun a b ↦ star (g a) * g b).PosSemidef := TauCeti.posSemidef_rankOne g
    refine (?_ : _ = gprGramMatrix (seKernel hq hk) kObs) ▸
      hd.hadamard (posSemidef_exp_of_posSemidef hg)
    ext a b; simp only [Matrix.hadamard_apply, Matrix.of_apply, star_trivial, gprGramMatrix_apply,
      seKernel_def, d, g]; rw [show -(kObs a - kObs b) ^ 2 / (2 * hk ^ 2) =
      -(kObs a) ^ 2 / (2 * hk ^ 2) + (-(kObs b) ^ 2 / (2 * hk ^ 2) + kObs a / hk * (kObs b / hk))
      by field_simp; ring, Real.exp_add, Real.exp_add]; ring
/-- Mercer positive semidefiniteness of the periodic Gram matrix. -/
theorem posSemidef_periodicKernel [Finite n] (ν : ℝ) (kObs : n → ℝ) :
    (gprGramMatrix (periodicKernel ν) kObs).PosSemidef := by
  let α : n → ℝ := fun a ↦ 2 * ν * Real.pi * kObs a
  have hc : (Matrix.of fun a b ↦ star (Real.cos (α a)) * Real.cos (α b)).PosSemidef :=
    TauCeti.posSemidef_rankOne _
  have hs : (Matrix.of fun a b ↦ star (Real.sin (α a)) * Real.sin (α b)).PosSemidef :=
    TauCeti.posSemidef_rankOne _
  have hconst : (Matrix.of fun _ _ : n ↦ Real.exp (-1)).PosSemidef :=
    TauCeti.posSemidef_const_of_nonneg (Real.exp_pos (-1)).le
  refine (?_ : _ = gprGramMatrix (periodicKernel ν) kObs) ▸
    hconst.hadamard (posSemidef_exp_of_posSemidef (hc.add hs))
  ext a b; simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.of_apply, star_trivial,
    gprGramMatrix_apply, periodicKernel_def, ← Real.exp_add]; congr 1
  rw [← Real.cos_sub (α a) (α b),
    ← show 2 * (ν * Real.pi * (kObs a - kObs b)) = α a - α b by simp [α]; ring,
    Real.cos_two_mul, Real.sin_sq]; ring
/-- Mercer positive semidefiniteness of the composite GPR Gram matrix. -/
theorem posSemidef_gprKernel [Finite n] (hq hk ν : ℝ) (kObs : n → ℝ) :
    (gprGramMatrix (gprKernel hq hk ν) kObs).PosSemidef :=
  (posSemidef_seKernel hq hk kObs).add (posSemidef_periodicKernel ν kObs)
/-- Noise-regularized GPR Gram matrix $\mathbf{R}(\mathbf{k}', \mathbf{k}') + \sigma_n^2 I$. -/
@[expose]
def gprNoisyGramMatrix [DecidableEq n] (R : ℝ → ℝ → ℝ) (σnSq : ℝ) (kObs : n → ℝ) : Matrix n n ℝ :=
  gprGramMatrix R kObs + σnSq • (1 : Matrix n n ℝ)
/-- Definitional formula for `gprNoisyGramMatrix`. -/
theorem gprNoisyGramMatrix_def [DecidableEq n] (R : ℝ → ℝ → ℝ) (σnSq : ℝ) (kObs : n → ℝ) :
    gprNoisyGramMatrix R σnSq kObs = gprGramMatrix R kObs + σnSq • (1 : Matrix n n ℝ) := rfl
/-- Strict positive definiteness of `gprNoisyGramMatrix R σnSq kObs` when $\sigma_n^2 > 0$. -/
theorem posDef_gprNoisyGramMatrix [DecidableEq n] {R : ℝ → ℝ → ℝ} {kObs : n → ℝ}
    (hR : (gprGramMatrix R kObs).PosSemidef) {σnSq : ℝ} (hσ : 0 < σnSq) :
    (gprNoisyGramMatrix R σnSq kObs).PosDef := (Matrix.PosDef.one.smul hσ).posSemidef_add hR
/-- Strict positive definiteness of `gprNoisyGramMatrix` for `gprKernel` when $\sigma_n^2 > 0$. -/
theorem posDef_gprNoisyGramMatrix_gprKernel [Finite n] [DecidableEq n] (hq hk ν : ℝ)
    {σnSq : ℝ} (hσ : 0 < σnSq) (kObs : n → ℝ) :
    (gprNoisyGramMatrix (gprKernel hq hk ν) σnSq kObs).PosDef :=
  posDef_gprNoisyGramMatrix (posSemidef_gprKernel hq hk ν kObs) hσ
end GPRKernel

/-! ### Section II-D: Joint GP prior, posterior law, $L^2$ Gauss–Markov error, and stack -/

section GPRPrediction
variable {Ω n ι : Type*} [MeasurableSpace Ω]

/-- Cross-covariance vector $\mathbf{r}(\mathbf{k}', k)_a = R(k'_a, k)$. -/
@[expose]
def gprCrossCov (R : ℝ → ℝ → ℝ) (kObs : n → ℝ) (kTest : ℝ) : n → ℝ := fun a ↦ R (kObs a) kTest
/-- Definitional formula for `gprCrossCov`. -/
theorem gprCrossCov_def (R : ℝ → ℝ → ℝ) (kObs : n → ℝ) (kTest : ℝ) :
    gprCrossCov R kObs kTest = fun a ↦ R (kObs a) kTest := rfl
@[simp, grind =] lemma gprCrossCov_apply (R : ℝ → ℝ → ℝ) (kObs : n → ℝ) (kTest : ℝ) (a : n) :
    gprCrossCov R kObs kTest a = R (kObs a) kTest := rfl
/-- Partitioned joint covariance matrix on $\mathrm{Unit} \oplus n$ for test and observations. -/
@[expose]
def gprJointCov (rSelf : ℝ) (r : n → ℝ) (Rmat : Matrix n n ℝ) : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ rSelf) (Matrix.of fun _ : Unit ↦ r)
    (Matrix.of fun a (_ : Unit) ↦ r a) Rmat
/-- Definitional formula for `gprJointCov`. -/
theorem gprJointCov_def (rSelf : ℝ) (r : n → ℝ) (Rmat : Matrix n n ℝ) :
    gprJointCov rSelf r Rmat = Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ rSelf)
      (Matrix.of fun _ : Unit ↦ r) (Matrix.of fun a (_ : Unit) ↦ r a) Rmat := rfl
/-- Scalar GPR prediction error $e = \hat{q} - q$, so that $\hat{q} = q + e$. -/
@[expose]
def gprPredError (qHat q : ℝ) : ℝ := qHat - q
/-- Definitional formula for `gprPredError`. -/
theorem gprPredError_def (qHat q : ℝ) : gprPredError qHat q = qHat - q := rfl
/-- Additive decomposition $\hat{q} = q + e$ for `gprPredError`. -/
@[simp] theorem add_gprPredError_eq (qHat q : ℝ) : q + gprPredError qHat q = qHat :=
  add_sub_cancel q qHat
/-- Finite-dimensional joint Gaussian law of $(g(k), (g(k'_a))_{a \in n})$ for a GP $g$. -/
theorem hasGaussianLaw_isGaussianProcess_gprJoint [Fintype n] {μ : Measure Ω} {g : ℝ → Ω → ℝ}
    (hg : IsGaussianProcess g μ) (kObs : n → ℝ) (kTest : ℝ) :
    HasGaussianLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm
      (EuclideanSpace.single () (g kTest ω), WithLp.toLp 2 (fun a ↦ g (kObs a) ω))) μ := by
  classical
  let τ : Unit ⊕ n → ℝ := Sum.elim (fun _ ↦ kTest) kObs; let I : Finset ℝ := Finset.univ.image τ
  let L : (I → ℝ) →L[ℝ] (Unit ⊕ n → ℝ) := ContinuousLinearMap.pi fun idx ↦
    ContinuousLinearMap.proj (R := ℝ) ⟨τ idx, Finset.mem_image_of_mem τ (Finset.mem_univ idx)⟩
  exact (((hg.hasGaussianLaw I).map_fun L).toLp_pi 2).congr
    (Eventually.of_forall fun ω ↦ by ext (u | a) <;> simp [L, τ])

section FintypeGPR
variable [Fintype n] [DecidableEq n]
/-- Exact zero-mean multivariate Gaussian law of $(g(k), (g(k'_a))_{a \in n})$ with covariance
`gprJointCov` for any zero-mean `IsGaussianProcess g μ` with covariance kernel $R$. -/
theorem hasLaw_isGaussianProcess_gprJoint {μ : Measure Ω} {g : ℝ → Ω → ℝ}
    (hg : IsGaussianProcess g μ) (R : ℝ → ℝ → ℝ) (hmean : ∀ t, ∫ ω, g t ω ∂μ = 0)
    (hcov : ∀ t t', cov[g t, g t'; μ] = R t t') (kObs : n → ℝ) (kTest : ℝ) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (EuclideanSpace.single () (g kTest ω), WithLp.toLp 2 (fun a ↦ g (kObs a) ω)))
      (multivariateGaussian 0
        (gprJointCov (R kTest kTest) (gprCrossCov R kObs kTest) (gprGramMatrix R kObs))) μ := by
  let : IsProbabilityMeasure μ := hg.isProbabilityMeasure
  let τ : Unit ⊕ n → ℝ := Sum.elim (fun _ ↦ kTest) kObs
  let Z : Ω → EuclideanSpace ℝ (Unit ⊕ n) := fun ω ↦ EuclideanSpace.sumEquivProd.symm
    (EuclideanSpace.single () (g kTest ω), WithLp.toLp 2 (fun a ↦ g (kObs a) ω))
  have hZ : HasGaussianLaw Z μ := hasGaussianLaw_isGaussianProcess_gprJoint hg kObs kTest
  have hZ_apply (ω : Ω) (idx : Unit ⊕ n) : (Z ω).ofLp idx = g (τ idx) ω := by
    rcases idx with u | a <;> simp [Z, τ]
  have hmem (idx : Unit ⊕ n) : MemLp (fun ω ↦ g (τ idx) ω) 2 μ :=
    (hg.hasGaussianLaw_eval (τ idx)).memLp_two
  let S := gprJointCov (R kTest kTest) (gprCrossCov R kObs kTest) (gprGramMatrix R kObs)
  have hsym (b : n) : R kTest (kObs b) = R (kObs b) kTest := by rw [← hcov, covariance_comm, hcov]
  have hS_eq : vecCov μ (fun ω idx ↦ g (τ idx) ω) = S := by
    ext (u | a) (v | b) <;> simp [vecCov_apply, S, gprJointCov_def, τ, hcov, hsym]
  have hS : S.PosSemidef := hS_eq ▸ posSemidef_vecCov hmem
  refine ⟨hZ.aemeasurable, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [hZ.charFun_map_eq t, charFun_multivariateGaussian hS t]
  have hinter : (fun ω ↦ ⟪t, Z ω⟫) = fun ω ↦ ∑ idx : Unit ⊕ n, t.ofLp idx * g (τ idx) ω := by
    funext ω; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hZ_apply, mul_comm]
  have hint : ∫ ω, ⟪t, Z ω⟫ ∂μ = 0 := by
    rw [hinter, integral_finsetSum _ fun i _ ↦ ((hmem i).integrable (by norm_num)).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hmean (τ i), mul_zero]
  have hvar : Var[fun ω ↦ ⟪t, Z ω⟫; μ] = t.ofLp ⬝ᵥ (S *ᵥ t.ofLp) := by
    rw [hinter, ← covariance_self (Finset.aemeasurable_fun_sum _ fun idx _ ↦
        (hg.aemeasurable (τ idx)).const_mul _),
      covariance_fun_sum_fun_sum (fun i ↦ (hmem i).const_mul _) (fun j ↦ (hmem j).const_mul _)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right,
      show cov[g (τ i), g (τ j); μ] = S i j by rw [← hS_eq]; rfl]; ring
  rw [hint, hvar]; simp [S]
/-- Scalar GPR posterior mean $\hat{q} = \mathbf{r}^\top \mathbf{R}^{-1} \bar{\mathbf{q}}$. -/
@[expose]
noncomputable def gprPosteriorMean (r : n → ℝ) (Rmat : Matrix n n ℝ) (qObs : n → ℝ) : ℝ :=
  r ⬝ᵥ (Rmat⁻¹ *ᵥ qObs)
/-- Definitional formula for `gprPosteriorMean`. -/
theorem gprPosteriorMean_def (r : n → ℝ) (Rmat : Matrix n n ℝ) (qObs : n → ℝ) :
    gprPosteriorMean r Rmat qObs = r ⬝ᵥ (Rmat⁻¹ *ᵥ qObs) := rfl
/-- Scalar GPR posterior variance $\sigma^2 = r_0 - \mathbf{r}^\top \mathbf{R}^{-1}\mathbf{r}$. -/
@[expose]
noncomputable def gprPosteriorVar (rSelf : ℝ) (r : n → ℝ) (Rmat : Matrix n n ℝ) : ℝ :=
  rSelf - r ⬝ᵥ (Rmat⁻¹ *ᵥ r)
/-- Definitional formula for `gprPosteriorVar`. -/
theorem gprPosteriorVar_def (rSelf : ℝ) (r : n → ℝ) (Rmat : Matrix n n ℝ) :
    gprPosteriorVar rSelf r Rmat = rSelf - r ⬝ᵥ (Rmat⁻¹ *ᵥ r) := rfl
/-- Identification of the conditional Gaussian mean of `gprJointCov` with `gprPosteriorMean`. -/
theorem gaussianCondMean_gprJointCov (rSelf : ℝ) (r : n → ℝ) {Rmat : Matrix n n ℝ}
    (hR : Rmat.PosDef) (qObs : n → ℝ) :
    EuclideanSpace.gaussianCondMean 0 (gprJointCov rSelf r Rmat) (WithLp.toLp 2 qObs) () =
      gprPosteriorMean r Rmat qObs := by
  have hS₂₂ : ((gprJointCov rSelf r Rmat).submatrix Sum.inr Sum.inr).PosDef := hR
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0 hS₂₂]
  let M : Matrix Unit n ℝ := (Matrix.of fun _ : Unit ↦ r) * Rmat⁻¹
  simp only [map_zero, Prod.fst_zero, Prod.snd_zero, sub_zero, zero_add]
  change (M.toEuclideanLin (WithLp.toLp 2 qObs)).ofLp () = gprPosteriorMean r Rmat qObs
  rw [congr_fun (Matrix.ofLp_toLpLin 2 2 M (WithLp.toLp 2 qObs)) (), Matrix.toLin'_apply,
    show M *ᵥ qObs = (Matrix.of fun _ : Unit ↦ r) *ᵥ (Rmat⁻¹ *ᵥ qObs) from
      (Matrix.mulVec_mulVec _ _ _).symm]; rfl
/-- Identification of the conditional covariance of `gprJointCov` with `gprPosteriorVar`. -/
theorem gaussianCondCov_gprJointCov (rSelf : ℝ) (r : n → ℝ) {Rmat : Matrix n n ℝ}
    (hR : Rmat.PosDef) :
    (gprJointCov rSelf r Rmat).gaussianCondCov () () = gprPosteriorVar rSelf r Rmat := by
  have hS₂₂ : ((gprJointCov rSelf r Rmat).submatrix Sum.inr Sum.inr).PosDef := hR
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, gprPosteriorVar_def]
  change rSelf - ((Matrix.of fun _ : Unit ↦ r) * Rmat⁻¹ * (Matrix.of fun a (_ : Unit) ↦ r a))
    () () = rSelf - r ⬝ᵥ (Rmat⁻¹ *ᵥ r)
  simp only [Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
private lemma gprResidual_unit_apply (rSelf : ℝ) (r : n → ℝ) {Rmat : Matrix n n ℝ}
    (hR : Rmat.PosDef) (gTest : ℝ) (qObs : n → ℝ) :
    gprPredError (gprPosteriorMean r Rmat qObs) gTest =
      (((gprJointCov rSelf r Rmat).submatrix Sum.inl Sum.inr *
          ((gprJointCov rSelf r Rmat).submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
            (WithLp.toLp 2 qObs) - EuclideanSpace.single () gTest) () := by
  have hS₂₂ : ((gprJointCov rSelf r Rmat).submatrix Sum.inr Sum.inr).PosDef := hR
  have hmean := gaussianCondMean_gprJointCov rSelf r hR qObs
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0 hS₂₂] at hmean
  simp only [map_zero, Prod.fst_zero, Prod.snd_zero, sub_zero, zero_add] at hmean
  simpa [gprPredError_def] using (congr_arg (· - gTest) hmean).symm
/-- Nonnegativity $0 \le \sigma^2$ of `gprPosteriorVar` for noisy observations. -/
theorem gprPosteriorVar_noisy_nonneg {R : ℝ → ℝ → ℝ} {kObs : n → ℝ} {kTest σnSq : ℝ}
    (hPSD : (gprGramMatrix R (Sum.elim (fun _ : Unit ↦ kTest) kObs)).PosSemidef) (hσ : 0 ≤ σnSq)
    (hR : (gprNoisyGramMatrix R σnSq kObs).PosDef) :
    0 ≤ gprPosteriorVar (R kTest kTest) (gprCrossCov R kObs kTest)
      (gprNoisyGramMatrix R σnSq kObs) := by
  have hsym (a : n) : R kTest (kObs a) = R (kObs a) kTest := by
    simpa using hPSD.isHermitian.apply (Sum.inr a) (Sum.inl ())
  have hdiag :
      (Matrix.diagonal (Sum.elim (fun _ : Unit ↦ (0 : ℝ)) (fun _ : n ↦ σnSq))).PosSemidef :=
    Matrix.PosSemidef.diagonal (by rintro (_ | _) <;> [exact le_rfl; exact hσ])
  have hJ : (gprJointCov (R kTest kTest) (gprCrossCov R kObs kTest)
      (gprNoisyGramMatrix R σnSq kObs)).PosSemidef :=
    (show gprGramMatrix R (Sum.elim (fun _ : Unit ↦ kTest) kObs) +
        Matrix.diagonal (Sum.elim (fun _ : Unit ↦ (0 : ℝ)) (fun _ : n ↦ σnSq)) =
      gprJointCov (R kTest kTest) (gprCrossCov R kObs kTest) (gprNoisyGramMatrix R σnSq kObs) by
        ext (u | a) (v | b) <;> simp [gprJointCov_def, gprNoisyGramMatrix_def, gprCrossCov_def,
          Matrix.diagonal_apply, Matrix.one_apply, hsym]) ▸ hPSD.add hdiag
  exact gaussianCondCov_gprJointCov _ _ hR ▸ (Matrix.PosSemidef.gaussianCondCov hJ).diag_nonneg
/-- Nonnegativity $0 \le \sigma^2$ of `gprPosteriorVar` for any PSD kernel and PD Gram matrix. -/
theorem gprPosteriorVar_nonneg {R : ℝ → ℝ → ℝ} {kObs : n → ℝ} {kTest : ℝ}
    (hPSD : (gprGramMatrix R (Sum.elim (fun _ : Unit ↦ kTest) kObs)).PosSemidef)
    (hR : (gprGramMatrix R kObs).PosDef) :
    0 ≤ gprPosteriorVar (R kTest kTest) (gprCrossCov R kObs kTest) (gprGramMatrix R kObs) := by
  have h0 : gprNoisyGramMatrix R 0 kObs = gprGramMatrix R kObs := by simp [gprNoisyGramMatrix_def]
  exact h0 ▸ gprPosteriorVar_noisy_nonneg hPSD le_rfl (h0.symm ▸ hR)
/-- Nonnegativity of regularized posterior variance for `gprKernel` when $\sigma_n^2 > 0$. -/
theorem gprPosteriorVar_noisy_gprKernel_nonneg (hq hk ν : ℝ) {σnSq : ℝ} (hσ : 0 < σnSq)
    (kObs : n → ℝ) (kTest : ℝ) :
    0 ≤ gprPosteriorVar (gprKernel hq hk ν kTest kTest)
      (gprCrossCov (gprKernel hq hk ν) kObs kTest)
      (gprNoisyGramMatrix (gprKernel hq hk ν) σnSq kObs) :=
  gprPosteriorVar_noisy_nonneg (posSemidef_gprKernel hq hk ν _) hσ.le
    (posDef_gprNoisyGramMatrix_gprKernel hq hk ν hσ kObs)

section GPRGaussianLaw
variable {μ : Measure Ω} {gTest : Ω → ℝ} {qObs : Ω → n → ℝ} {rSelf : ℝ} {r : n → ℝ}
  {Rmat : Matrix n n ℝ} (hJ : (gprJointCov rSelf r Rmat).PosSemidef) (hR : Rmat.PosDef)
  (hLaw : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm
      (EuclideanSpace.single () (gTest ω), WithLp.toLp 2 (qObs ω)))
    (multivariateGaussian 0 (gprJointCov rSelf r Rmat)) μ)
include hJ hR hLaw
/-- Posterior Gaussian conditional distribution of $g(k)$ given observations. -/
theorem condDistrib_gpr_eq [IsFiniteMeasure μ] :
    ∀ᵐ y ∂μ.map (fun ω ↦ WithLp.toLp 2 (qObs ω)),
      condDistrib (fun ω ↦ EuclideanSpace.single () (gTest ω))
          (fun ω ↦ WithLp.toLp 2 (qObs ω)) μ y =
        (gaussianReal (gprPosteriorMean r Rmat y.ofLp)
          (gprPosteriorVar rSelf r Rmat).toNNReal).map (EuclideanSpace.single ()) := by
  filter_upwards [TauCeti.Probability.condDistrib_multivariateGaussian
    (fun ω ↦ EuclideanSpace.sumEquivProd.symm
      (EuclideanSpace.single () (gTest ω), WithLp.toLp 2 (qObs ω))) 0 hLaw hJ] with y hy
  refine hy.trans ?_; rw [EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.multivariateGaussian_eq_map_single, show y = WithLp.toLp 2 y.ofLp from rfl,
    PUnit.default_eq_unit, gaussianCondMean_gprJointCov rSelf r hR y.ofLp,
    gaussianCondCov_gprJointCov rSelf r hR]
/-- Stochastic independence of `gprPredError` and `qObs` under a jointly Gaussian prior. -/
theorem indepFun_gprPredError_qObs :
    IndepFun (fun ω ↦ gprPredError (gprPosteriorMean r Rmat (qObs ω)) (gTest ω)) qObs μ := by
  have hS₂₂ : ((gprJointCov rSelf r Rmat).submatrix Sum.inr Sum.inr).PosDef := hR
  exact ((hasLaw_and_indepFun_gaussianError hJ hS₂₂ hLaw).1.comp
    (φ := fun u : EuclideanSpace ℝ Unit ↦ u ()) (ψ := WithLp.ofLp) (by fun_prop)
    (by fun_prop)).congr
    (Eventually.of_forall fun ω ↦ (gprResidual_unit_apply rSelf r hR (gTest ω) (qObs ω)).symm)
    EventuallyEq.rfl
/-- Stochastic independence of `gprPredError` and `gprPosteriorMean` under a Gaussian prior. -/
theorem indepFun_gprPredError_gprPosteriorMean :
    IndepFun (fun ω ↦ gprPredError (gprPosteriorMean r Rmat (qObs ω)) (gTest ω))
      (fun ω ↦ gprPosteriorMean r Rmat (qObs ω)) μ :=
  (indepFun_gprPredError_qObs hJ hR hLaw).comp measurable_id
    (Finset.measurable_sum _ fun a _ ↦ measurable_const.mul ((measurable_pi_apply a).comp
      (Matrix.mulVecLin Rmat⁻¹).continuous_of_finiteDimensional.measurable))
/-- Zero-mean univariate Gaussian law $\mathcal{N}(0, \sigma^2)$ of `gprPredError`. -/
theorem hasLaw_gprPredError :
    HasLaw (fun ω ↦ gprPredError (gprPosteriorMean r Rmat (qObs ω)) (gTest ω))
      (gaussianReal 0 (gprPosteriorVar rSelf r Rmat).toNNReal) μ := by
  have hS₂₂ : ((gprJointCov rSelf r Rmat).submatrix Sum.inr Sum.inr).PosDef := hR
  have heval := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ Unit))
    (Matrix.PosSemidef.gaussianCondCov hJ) (i := ())).hasLaw.comp
    (hasLaw_and_indepFun_gaussianError hJ hS₂₂ hLaw).2
  rw [PiLp.zero_apply, gaussianCondCov_gprJointCov rSelf r hR] at heval
  exact heval.congr (Eventually.of_forall fun ω ↦
    gprResidual_unit_apply rSelf r hR (gTest ω) (qObs ω))

/-- Almost-sure conditional expectation identity
$\mathbb{E}[g(k) \mid \sigma(\bar{\mathbf{q}})] = \mathbf{r}^\top \mathbf{R}^{-1}\bar{\mathbf{q}}$
for measurable $g(k)$ and observations $\bar{\mathbf{q}}$ under a jointly Gaussian prior. -/
theorem condExp_gpr_eq (hg_m : Measurable gTest) (hq_m : Measurable qObs) :
    μ[gTest | MeasurableSpace.comap qObs inferInstance] =ᵐ[μ]
      fun ω ↦ gprPosteriorMean r Rmat (qObs ω) := by
  let : IsProbabilityMeasure μ := hLaw.hasGaussianLaw.isProbabilityMeasure
  let qHat : Ω → ℝ := fun ω ↦ gprPosteriorMean r Rmat (qObs ω)
  let e : Ω → ℝ := fun ω ↦ gprPredError (qHat ω) (gTest ω)
  have hφ : Measurable (gprPosteriorMean r Rmat) :=
    Finset.measurable_sum _ fun a _ ↦ measurable_const.mul ((measurable_pi_apply a).comp
      (Matrix.mulVecLin Rmat⁻¹).continuous_of_finiteDimensional.measurable)
  have he_m : Measurable e := (hφ.comp hq_m).sub hg_m
  have he_law := hasLaw_gprPredError hJ hR hLaw
  have hg_law : HasLaw gTest (gaussianReal 0 rSelf.toNNReal) μ := by
    simpa [gprJointCov_def, Function.comp_def] using
      (measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Unit ⊕ n))) hJ (i := Sum.inl ())).hasLaw.comp hLaw
  have he_int : Integrable e μ := he_law.hasGaussianLaw.memLp_two.integrable one_le_two
  have hqHat_int : Integrable qHat μ :=
    ((hg_law.hasGaussianLaw.memLp_two.integrable one_le_two).add he_int).congr
      (Eventually.of_forall fun ω ↦ add_gprPredError_eq (qHat ω) (gTest ω))
  have he0 : ∫ ω, e ω ∂μ = 0 := by rw [he_law.integral_eq, integral_id_gaussianReal]
  let mOrig : MeasurableSpace Ω := inferInstance
  have hind := indepFun_gprPredError_qObs hJ hR hLaw
  let mQ := MeasurableSpace.comap qObs inferInstance
  let mE := MeasurableSpace.comap e inferInstance
  have hq_mQ : @Measurable Ω (n → ℝ) mQ _ qObs := comap_measurable qObs
  have he_mE : @Measurable Ω ℝ mE _ e := comap_measurable e
  have hqHat_mQ : StronglyMeasurable[mQ] qHat := (hφ.comp hq_mQ).stronglyMeasurable
  have he_smE : StronglyMeasurable[mE] e := he_mE.stronglyMeasurable
  have hce_hat : μ[qHat | mQ] = qHat :=
    condExp_of_stronglyMeasurable (m₀ := mOrig) hq_m.comap_le hqHat_mQ hqHat_int
  have hce_e : μ[e | mQ] =ᵐ[μ] 0 :=
    (condExp_indep_eq (m := mOrig) he_m.comap_le hq_m.comap_le he_smE hind).trans
      (EventuallyEq.of_eq (funext fun _ ↦ he0))
  rw [show gTest = qHat - e from funext fun ω ↦ by simp [qHat, e, gprPredError_def]]
  filter_upwards [condExp_sub hqHat_int he_int mQ, hce_e] with ω hsub hez
  simp only [Pi.sub_apply, Pi.zero_apply] at hsub hez ⊢
  rw [hsub, hce_hat, hez, sub_zero]
end GPRGaussianLaw

/-- Pure $L^2(\mu)$ second-order Gauss–Markov identities for GPR prediction: zero mean, variance
`gprPosteriorVar rSelf r Rmat`, and zero covariance between $\hat{q}$ and $e = \hat{q} - q$. -/
theorem gprPredError_mean_variance_cov {μ : Measure Ω} [IsFiniteMeasure μ] {qObs : Ω → n → ℝ}
    {qTest : Ω → ℝ} (hqObs : ∀ a, MemLp (fun ω ↦ qObs ω a) 2 μ) (hqTest : MemLp qTest 2 μ)
    (hqObs0 : vecMean μ qObs = 0) (hqTest0 : ∫ ω, qTest ω ∂μ = 0) {rSelf : ℝ} {r : n → ℝ}
    {Rmat : Matrix n n ℝ} (hR : Rmat.PosDef) (hCovObs : vecCov μ qObs = Rmat)
    (hCross : ∀ a, cov[fun ω ↦ qObs ω a, qTest; μ] = r a) (hVarTest : Var[qTest; μ] = rSelf) :
    (∫ ω, gprPredError (gprPosteriorMean r Rmat (qObs ω)) (qTest ω) ∂μ = 0) ∧
      Var[fun ω ↦ gprPredError (gprPosteriorMean r Rmat (qObs ω)) (qTest ω); μ] =
        gprPosteriorVar rSelf r Rmat ∧
      cov[fun ω ↦ gprPosteriorMean r Rmat (qObs ω),
        fun ω ↦ gprPredError (gprPosteriorMean r Rmat (qObs ω)) (qTest ω); μ] = 0 := by
  let w : n → ℝ := Rmat⁻¹ *ᵥ r; let qHat : Ω → ℝ := fun ω ↦ gprPosteriorMean r Rmat (qObs ω)
  let err : Ω → ℝ := fun ω ↦ gprPredError (qHat ω) (qTest ω)
  have hRw : Rmat *ᵥ w = r := by simp [w, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv Rmat ((Matrix.isUnit_iff_isUnit_det Rmat).mp hR.isUnit)]
  have hqHat_eq (ω : Ω) : qHat ω = ∑ a : n, w a * qObs ω a := by
    rw [show qHat ω = gprPosteriorMean r Rmat (qObs ω) from rfl, gprPosteriorMean_def,
      Matrix.dotProduct_mulVec,
      show r ᵥ* Rmat⁻¹ = w by rw [← hR.isHermitian.isSymm.inv.eq, Matrix.vecMul_transpose],
      dotProduct]
  have hqHat_mem : MemLp qHat 2 μ := by
    rw [funext hqHat_eq]; exact memLp_finsetSum _ fun a _ ↦ (hqObs a).const_mul (w a)
  have he_mem : MemLp err 2 μ := hqHat_mem.sub hqTest
  have hmean_err : ∫ ω, err ω ∂μ = 0 := by
    change ∫ ω, (qHat ω - qTest ω) ∂μ = 0
    rw [integral_sub (hqHat_mem.integrable (by norm_num)) (hqTest.integrable (by norm_num)),
      hqTest0, sub_zero]; simp_rw [hqHat_eq]
    rw [integral_finsetSum _ fun a _ ↦ ((hqObs a).integrable (by norm_num)).const_mul (w a)]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [integral_const_mul, show ∫ ω, qObs ω a ∂μ = 0 by
      simpa [vecMean_apply] using congr_fun hqObs0 a, mul_zero]
  have hcov_obs_err (b : n) : cov[fun ω ↦ qObs ω b, err; μ] = 0 := by
    have hcov_obs_hat : cov[fun ω ↦ qObs ω b, qHat; μ] = r b := by
      rw [funext hqHat_eq, covariance_fun_sum_right (fun a ↦ (hqObs a).const_mul (w a)) (hqObs b),
        ← hRw]; simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [covariance_const_mul_right,
        show cov[fun ω ↦ qObs ω b, fun ω ↦ qObs ω a; μ] = Rmat b a by rw [← hCovObs]; rfl,
        mul_comm]
    change cov[fun ω ↦ qObs ω b, qHat - qTest; μ] = 0
    rw [covariance_sub_right (hqObs b) hqHat_mem hqTest, hcov_obs_hat, hCross b, sub_self]
  have hcov_hat_err : cov[qHat, err; μ] = 0 := by
    rw [funext hqHat_eq, covariance_fun_sum_left (fun b ↦ (hqObs b).const_mul (w b)) he_mem]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [covariance_const_mul_left, hcov_obs_err b, mul_zero]
  have hcov_hat_test : cov[qHat, qTest; μ] = r ⬝ᵥ w := by
    rw [funext hqHat_eq, covariance_fun_sum_left (fun b ↦ (hqObs b).const_mul (w b)) hqTest]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [covariance_const_mul_left, hCross b, mul_comm]
  refine ⟨hmean_err, ?_, hcov_hat_err⟩; rw [← covariance_self he_mem.aemeasurable]
  change cov[err, qHat - qTest; μ] = gprPosteriorVar rSelf r Rmat
  rw [covariance_sub_right he_mem hqHat_mem hqTest, covariance_comm err qHat, hcov_hat_err,
    zero_sub, show -(cov[err, qTest; μ]) = -(cov[qHat - qTest, qTest; μ]) from rfl,
    covariance_sub_left hqHat_mem hqTest hqTest, hcov_hat_test,
    covariance_self hqTest.aemeasurable, hVarTest, neg_sub, gprPosteriorVar_def]
/-- Multi-output GPR predicted signal vector $\hat{\mathbf{q}} = (\hat{q}(j))_{j \in \iota}$. -/
@[expose]
noncomputable def gprPredVec (r : ι → n → ℝ) (Rmat : ι → Matrix n n ℝ) (qObs : ι → n → ℝ) :
    ι → ℝ := fun j ↦ gprPosteriorMean (r j) (Rmat j) (qObs j)
/-- Definitional formula for `gprPredVec`. -/
theorem gprPredVec_def (r : ι → n → ℝ) (Rmat : ι → Matrix n n ℝ) (qObs : ι → n → ℝ) :
    gprPredVec r Rmat qObs = fun j ↦ gprPosteriorMean (r j) (Rmat j) (qObs j) := rfl
@[simp, grind =] lemma gprPredVec_apply (r : ι → n → ℝ) (Rmat : ι → Matrix n n ℝ)
    (qObs : ι → n → ℝ) (j : ι) :
    gprPredVec r Rmat qObs j = gprPosteriorMean (r j) (Rmat j) (qObs j) := rfl
end FintypeGPR

/-- Vector GPR prediction error $\mathbf{e} = \hat{\mathbf{q}} - \mathbf{q}$. -/
@[expose]
def gprPredErrorVec (qHat q : ι → ℝ) : ι → ℝ := fun j ↦ gprPredError (qHat j) (q j)
/-- Definitional formula for `gprPredErrorVec`. -/
theorem gprPredErrorVec_def (qHat q : ι → ℝ) :
    gprPredErrorVec qHat q = fun j ↦ gprPredError (qHat j) (q j) := rfl
/-- Additive vector decomposition $\hat{\mathbf{q}} = \mathbf{q} + \mathbf{e}$. -/
@[simp] theorem add_gprPredErrorVec_eq (qHat q : ι → ℝ) :
    q + gprPredErrorVec qHat q = qHat := by ext j; simp [gprPredErrorVec_def]
/-- Diagonal GPR prediction error covariance matrix $\mathcal{J} = \mathrm{diag}(\sigma^2)$. -/
@[expose]
def gprPredCovDiag [DecidableEq ι] (σSq : ι → ℝ) : Matrix ι ι ℝ := Matrix.diagonal σSq
/-- Definitional formula for `gprPredCovDiag`. -/
theorem gprPredCovDiag_def [DecidableEq ι] (σSq : ι → ℝ) :
    gprPredCovDiag σSq = Matrix.diagonal σSq := rfl
/-- Positive semidefiniteness of `gprPredCovDiag σSq` when $\sigma^2(j) \ge 0$. -/
theorem posSemidef_gprPredCovDiag [DecidableEq ι] {σSq : ι → ℝ} (hσ : ∀ j, 0 ≤ σSq j) :
    (gprPredCovDiag σSq).PosSemidef := Matrix.PosSemidef.diagonal hσ
/-- Identification $\mathrm{Cov}(\mathbf{e}) = \mathcal{J}$ of `vecCov μ e` with
`gprPredCovDiag σSq` for pairwise uncorrelated $L^2(\mu)$ coordinate prediction errors. -/
theorem vecCov_eq_gprPredCovDiag [DecidableEq ι] {μ : Measure Ω} {e : Ω → ι → ℝ} {σSq : ι → ℝ}
    (he : ∀ j, MemLp (fun ω ↦ e ω j) 2 μ) (hvar : ∀ j, Var[fun ω ↦ e ω j; μ] = σSq j)
    (hunc : ∀ i j, i ≠ j → cov[fun ω ↦ e ω i, fun ω ↦ e ω j; μ] = 0) :
    vecCov μ e = gprPredCovDiag σSq := by
  ext i j; rw [vecCov_apply, gprPredCovDiag_def]; by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq, covariance_self (he i).aemeasurable, hvar i]
  · rw [Matrix.diagonal_apply_ne _ hij, hunc i j hij]
end GPRPrediction

end Papers.arxiv_2101_11647
