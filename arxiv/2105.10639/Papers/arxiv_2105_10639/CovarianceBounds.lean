module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Themistoklis
   Charalambous, Miadreza Shafie-khah, Nader Meskin, Usman A. Khan, "Simultaneous Distributed
   Estimation and Attack Detection/Isolation in Social Networks: Structural Observability,
   Kronecker-Product Network, and Chi-Square Detector", arXiv:2105.10639 (v1),
   https://arxiv.org/abs/2105.10639. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2105_10639.DistributedEstimator
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Second-Moment Covariance Recursion, Steady-State $L^2$ Bounds, and Line 194 Norm Counterexample

Formalizes the probabilistic second-moment matrix derivations and steady-state error covariance
$L^2$ operator-norm bounds from Section 3 (`\label{sec_main}`, Equations (10)–(14),
`\label{eq_xi}`, `\label{eq_pinfty1}`, `\label{eq_pinfty}`, lines 173–204) of Doostmohammadian,
Charalambous, Shafie-khah, Meskin, and Khan (`arXiv:2105.10639v1`):

1. **Second-moment derivations** (Equation (10) & Equations (12)–(13), lines 189–194):
   `secondMomentMatrix`, `secondMomentMatrix_mulVec_sub`, `secondMomentMatrix_mulVec_add`,
   `secondMomentMatrix_errorCovSeq`, `secondMomentMatrix_stackedNoiseAttackVec_attackFree`.
2. **Error covariance recursion & steady-state $L^2$ bounds** (Equations (10)–(14)):
   `errorCovSeq`, `errorCovSeq_eq_pow_add_sum_range`, `errorCovSeq_eq_pow_add_sum_Ico` (Eq. 10),
   `steadyStateErrorCov`, `steadyStateErrorCov_eq_steinSeries`, `summable_steadyStateErrorCov`,
   `isSchurStable_of_l2OpNorm_lt_one`, `tendsto_errorCovSeq_steadyStateErrorCov`,
   `tendsto_errorCovSeq_steadyStateErrorCov_of_norm_lt_one`, `steadyStateErrorCov_eq_tsum_succ_add`,
   `l2OpNorm_steadyStateErrorCov_le` (Eq. 11), `onesMatrix`, `attackFreeNoiseCov`,
   `liftMeasNoiseCov`, `distributedNoiseMatrix_mul_diagonal_mul_transpose`,
   `l2OpNorm_onesMatrix_kronecker_le`, `l2OpNorm_attackFreeNoiseCov_le` (line 198),
   `errata_sigma_norm_additivity_counterexample`, `steadyStateErrorBoundPhi`,
   `div_l2OpNorm_steadyStateErrorCov_le_phi`, `estimatorPhi`,
   `estimatorPhi_eq_steadyStateErrorBoundPhi`, `div_l2OpNorm_steadyStateErrorCov_le_estimatorPhi`
   (Eq. 14), and `exists_nondegenerate_steadyStateErrorBoundPhi`.

## Formalization notes
- **Equation (12) (lines 189–191)**: Line 190 prints $\overline{D}_C$ for $\overline{D}_H$;
  formalized with `distributedNoiseMatrix` matching Equation (13) (line 194).
- **Equation (13) (line 194)**: Claims $\|\Sigma\|_2 = \|\Sigma_\nu\|_2 + \|\Sigma_\eta\|_2$,
  which fails when top eigenspaces differ (`errata_sigma_norm_additivity_counterexample`). The
  triangle inequality holds unconditionally and yields line 198 and Equation (14)
  (`\label{eq_pinfty}`).
-/

public section

namespace Papers.arxiv_2105_10639

open Filter Matrix MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator Topology

/-! ### 1. Probabilistic second-moment matrix derivations (Equation (10) and lines 190–194) -/

section SecondMomentDerivations

/-- Second-moment matrix $\mathbb{E}[X X^\top]$ of an $\mathbb{R}^\iota$-valued random vector
$X : \Omega \to \iota \to \mathbb{R}$ under measure `P`. -/
noncomputable def secondMomentMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : Type*} (X : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun p q ↦ ∫ ω, X ω p * X ω q ∂P

/-- Definitional unfolding of `secondMomentMatrix`. -/
theorem secondMomentMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : Type*} (X : Ω → ι → ℝ) :
    secondMomentMatrix P X = Matrix.of fun p q ↦ ∫ ω, X ω p * X ω q ∂P := by rfl

@[simp, grind =]
theorem secondMomentMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : Type*} (X : Ω → ι → ℝ) (p q : ι) :
    secondMomentMatrix P X p q = ∫ ω, X ω p * X ω q ∂P := by rfl

private lemma mulVec_mul_mulVec_eq {κ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix κ ι₁ ℝ) (B : Matrix κ ι₂ ℝ) (u : ι₁ → ℝ) (v : ι₂ → ℝ) (p q : κ) :
    (A *ᵥ u) p * (B *ᵥ v) q = ∑ r : ι₁, ∑ s : ι₂, (A p r * B q s) * (u r * v s) := by
  simp only [mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma integrable_mulVec_mul_mulVec {Ω κ ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix κ ι₁ ℝ) (B : Matrix κ ι₂ ℝ) {U : Ω → ι₁ → ℝ} {V : Ω → ι₂ → ℝ}
    (hUV : ∀ r s, Integrable (fun ω ↦ U ω r * V ω s) P) (p q : κ) :
    Integrable (fun ω ↦ (A *ᵥ U ω) p * (B *ᵥ V ω) q) P := by
  simp_rw [mulVec_mul_mulVec_eq]
  exact integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ (hUV r s).const_mul _

private lemma integral_mulVec_mul_mulVec {Ω κ ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix κ ι₁ ℝ) (B : Matrix κ ι₂ ℝ) {U : Ω → ι₁ → ℝ} {V : Ω → ι₂ → ℝ}
    (hUV : ∀ r s, Integrable (fun ω ↦ U ω r * V ω s) P) (p q : κ) :
    ∫ ω, (A *ᵥ U ω) p * (B *ᵥ V ω) q ∂P =
      ∑ r : ι₁, ∑ s : ι₂, A p r * (∫ ω, U ω r * V ω s ∂P) * B q s := by
  simp_rw [mulVec_mul_mulVec_eq]
  rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ (hUV r s).const_mul _]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun s _ ↦ (hUV r s).const_mul _]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_const_mul]; ring

/-- Second-moment matrix of `fun ω ↦ M *ᵥ X ω - N *ᵥ Y ω` for uncorrelated random vectors `X` and
`Y` (`∀ r s, ∫ ω, X ω r * Y ω s ∂P = 0`). -/
theorem secondMomentMatrix_mulVec_sub {Ω κ ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix κ ι₁ ℝ) (N : Matrix κ ι₂ ℝ) {X : Ω → ι₁ → ℝ} {Y : Ω → ι₂ → ℝ}
    (hXX : ∀ r s, Integrable (fun ω ↦ X ω r * X ω s) P)
    (hXY : ∀ r s, Integrable (fun ω ↦ X ω r * Y ω s) P)
    (hYY : ∀ r s, Integrable (fun ω ↦ Y ω r * Y ω s) P)
    (hUncorr : ∀ r s, ∫ ω, X ω r * Y ω s ∂P = 0) :
    secondMomentMatrix P (fun ω ↦ M *ᵥ X ω - N *ᵥ Y ω) =
      M * secondMomentMatrix P X * Mᵀ + N * secondMomentMatrix P Y * Nᵀ := by
  ext p q
  have hYX : ∀ s r, Integrable (fun ω ↦ Y ω s * X ω r) P :=
    fun s r ↦ by simpa [mul_comm] using hXY r s
  have hi1 := integrable_mulVec_mul_mulVec M M hXX p q
  have hi2 := integrable_mulVec_mul_mulVec M N hXY p q
  have hi3 := integrable_mulVec_mul_mulVec N M hYX p q
  have hi4 := integrable_mulVec_mul_mulVec N N hYY p q
  have hNM : ∫ ω, (N *ᵥ Y ω) p * (M *ᵥ X ω) q ∂P = 0 := by
    rw [integral_mulVec_mul_mulVec N M hYX]; simp [mul_comm, hUncorr]
  have hMN : ∫ ω, (M *ᵥ X ω) p * (N *ᵥ Y ω) q ∂P = 0 := by
    rw [integral_mulVec_mul_mulVec M N hXY]; simp [hUncorr]
  calc secondMomentMatrix P (fun ω ↦ M *ᵥ X ω - N *ᵥ Y ω) p q
      = ∫ ω, ((M *ᵥ X ω) p * (M *ᵥ X ω) q - (M *ᵥ X ω) p * (N *ᵥ Y ω) q) -
          ((N *ᵥ Y ω) p * (M *ᵥ X ω) q - (N *ᵥ Y ω) p * (N *ᵥ Y ω) q) ∂P := by
        rw [secondMomentMatrix_apply]; congr 1; ext ω; simp only [Pi.sub_apply]; ring
    _ = (∫ ω, (M *ᵥ X ω) p * (M *ᵥ X ω) q ∂P - ∫ ω, (M *ᵥ X ω) p * (N *ᵥ Y ω) q ∂P) -
          (∫ ω, (N *ᵥ Y ω) p * (M *ᵥ X ω) q ∂P - ∫ ω, (N *ᵥ Y ω) p * (N *ᵥ Y ω) q ∂P) := by
        rw [integral_sub
          (f := fun ω ↦ (M *ᵥ X ω) p * (M *ᵥ X ω) q - (M *ᵥ X ω) p * (N *ᵥ Y ω) q)
          (g := fun ω ↦ (N *ᵥ Y ω) p * (M *ᵥ X ω) q - (N *ᵥ Y ω) p * (N *ᵥ Y ω) q)
          (hi1.sub hi2) (hi3.sub hi4), integral_sub hi1 hi2, integral_sub hi3 hi4]
    _ = (M * secondMomentMatrix P X * Mᵀ + N * secondMomentMatrix P Y * Nᵀ) p q := by
        rw [hNM, hMN, sub_zero, zero_sub, sub_neg_eq_add,
          integral_mulVec_mul_mulVec M M hXX, integral_mulVec_mul_mulVec N N hYY]
        simp only [Matrix.add_apply]
        rw [Finset.sum_comm (f := fun r s ↦ M p r * _ * M q s),
          Finset.sum_comm (f := fun r s ↦ N p r * _ * N q s)]
        simp [Matrix.mul_apply, secondMomentMatrix_apply, Finset.sum_mul]

/-- Second-moment matrix of `fun ω ↦ M *ᵥ X ω + Y ω` for uncorrelated random vectors `X` and `Y`
(`∀ p q, ∫ ω, X ω p * Y ω q ∂P = 0`). -/
theorem secondMomentMatrix_mulVec_add {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι]
    (M : Matrix ι ι ℝ) {X Y : Ω → ι → ℝ}
    (hXX : ∀ p q, Integrable (fun ω ↦ X ω p * X ω q) P)
    (hXY : ∀ p q, Integrable (fun ω ↦ X ω p * Y ω q) P)
    (hYY : ∀ p q, Integrable (fun ω ↦ Y ω p * Y ω q) P)
    (hUncorr : ∀ p q, ∫ ω, X ω p * Y ω q ∂P = 0) :
    secondMomentMatrix P (fun ω ↦ M *ᵥ X ω + Y ω) =
      M * secondMomentMatrix P X * Mᵀ + secondMomentMatrix P Y := by
  classical
  have hfn : (fun ω ↦ M *ᵥ X ω + Y ω) = fun ω ↦ M *ᵥ X ω - (-1 : Matrix ι ι ℝ) *ᵥ Y ω := by
    ext ω p; simp [Matrix.neg_mulVec, sub_eq_add_neg]
  rw [hfn, secondMomentMatrix_mulVec_sub M (-1 : Matrix ι ι ℝ) hXX hXY hYY hUncorr]; simp

end SecondMomentDerivations

/-! ### 2. Error covariance recursion and steady-state $L^2$ norm bounds (Equations (10)–(14)) -/

section CovarianceBounds

variable {S V : Type*}

/-- Discrete-time estimation error covariance matrix sequence $\Xi_k = \mathbb{E}(\mathbf{e}_k
\mathbf{e}_k^\top)$ evolving via $\Xi_{k+1} = \overline{A} \Xi_k \overline{A}^\top + \Sigma$
(lines 173–178). -/
def errorCovSeq [Fintype S] [Fintype V] (Abar : Matrix (S × V) (S × V) ℝ)
    (Ξ₀ Qcov : Matrix (S × V) (S × V) ℝ) : ℕ → Matrix (S × V) (S × V) ℝ
  | 0 => Ξ₀
  | k + 1 => Abar * errorCovSeq Abar Ξ₀ Qcov k * Abarᵀ + Qcov

@[simp, grind =]
theorem errorCovSeq_zero [Fintype S] [Fintype V] (Abar Ξ₀ Qcov : Matrix (S × V) (S × V) ℝ) :
    errorCovSeq Abar Ξ₀ Qcov 0 = Ξ₀ := by rfl

@[simp, grind =]
theorem errorCovSeq_succ [Fintype S] [Fintype V] (Abar Ξ₀ Qcov : Matrix (S × V) (S × V) ℝ)
    (k : ℕ) :
    errorCovSeq Abar Ξ₀ Qcov (k + 1) = Abar * errorCovSeq Abar Ξ₀ Qcov k * Abarᵀ + Qcov := by rfl

/-- Closed-form unrolling of `errorCovSeq`:
$\Xi_k = \overline{A}^k \Xi_0 (\overline{A}^k)^\top + \sum_{j=0}^{k-1} \overline{A}^j \Sigma
(\overline{A}^j)^\top$. -/
theorem errorCovSeq_eq_pow_add_sum_range [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (Abar Ξ₀ Qcov : Matrix (S × V) (S × V) ℝ) (k : ℕ) :
    errorCovSeq Abar Ξ₀ Qcov k =
      (Abar ^ k) * Ξ₀ * (Abar ^ k)ᵀ + ∑ j ∈ Finset.range k, (Abar ^ j) * Qcov * (Abar ^ j)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [errorCovSeq_succ, ih, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_range_succ', show (Abar ^ 0) * Qcov * (Abar ^ 0)ᵀ = Qcov by simp]
    have hpow0 : Abar * ((Abar ^ k) * Ξ₀ * (Abar ^ k)ᵀ) * Abarᵀ =
        (Abar ^ (k + 1)) * Ξ₀ * (Abar ^ (k + 1))ᵀ := by
      rw [pow_succ', transpose_mul]; simp [Matrix.mul_assoc]
    have hsum : (∑ j ∈ Finset.range k, Abar * ((Abar ^ j) * Qcov * (Abar ^ j)ᵀ) * Abarᵀ) =
        ∑ j ∈ Finset.range k, (Abar ^ (j + 1)) * Qcov * (Abar ^ (j + 1))ᵀ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ', transpose_mul]; simp [Matrix.mul_assoc]
    rw [hpow0, hsum]; abel

/-- **Equation (10) (`\label{eq_xi}`)** of `arXiv:2105.10639v1`:
For every $k \ge 1$,
$$\Xi_k = \overline{A}^k \Xi_0 (\overline{A}^k)^\top +
  \sum_{j=1}^{k-1} \overline{A}^j \Sigma (\overline{A}^j)^\top + \Sigma.$$ -/
theorem errorCovSeq_eq_pow_add_sum_Ico [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (Abar Ξ₀ Qcov : Matrix (S × V) (S × V) ℝ) {k : ℕ} (hk : 1 ≤ k) :
    errorCovSeq Abar Ξ₀ Qcov k =
      (Abar ^ k) * Ξ₀ * (Abar ^ k)ᵀ +
        (∑ j ∈ Finset.Ico 1 k, (Abar ^ j) * Qcov * (Abar ^ j)ᵀ) + Qcov := by
  rw [errorCovSeq_eq_pow_add_sum_range]
  have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_zero, transpose_one,
    Matrix.one_mul, Matrix.mul_one]
  abel

/-- **Probabilistic Derivation of the Error Covariance Recursion (Equation (10), `\label{eq_xi}`)**:
Along `socialStateTrajectory` and `estimatorTrajectory` (`W ∈ Matrix.rowStochastic ℝ S`), if the
initial error has second moment `Ξ₀` and at each step `k` the estimation error and
`stackedNoiseAttackVec H K (ν ω k) (η ω (k + 1)) (τ ω (k + 1))` have integrable pairwise products,
are uncorrelated, and the noise/attack vector has second moment `Qcov`, then the second moment of
the estimation error at step `k` equals `errorCovSeq (errorTransitionMatrix W A H K) Ξ₀ Qcov k`. -/
theorem secondMomentMatrix_errorCovSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype S] [DecidableEq S] [Fintype V]
    {W : Matrix S S ℝ} (hW : W ∈ Matrix.rowStochastic ℝ S)
    (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (x₀ : Ω → V → ℝ) (xHat₀ : Ω → S → V → ℝ) (ν : Ω → ℕ → V → ℝ) (τ η : Ω → ℕ → S → ℝ)
    (Ξ₀ Qcov : Matrix (S × V) (S × V) ℝ)
    (hInit : secondMomentMatrix P (fun ω ↦ stackedEstimationError (x₀ ω) (xHat₀ ω)) = Ξ₀)
    (hErrInt : ∀ k p q, Integrable (fun ω ↦
      stackedEstimationError (socialStateTrajectory A (x₀ ω) (ν ω) k)
        (estimatorTrajectory W A H K (xHat₀ ω) (fun t ↦
          stackedMeasurement H (socialStateTrajectory A (x₀ ω) (ν ω) t) (τ ω t) (η ω t)) k) p *
      stackedEstimationError (socialStateTrajectory A (x₀ ω) (ν ω) k)
        (estimatorTrajectory W A H K (xHat₀ ω) (fun t ↦
          stackedMeasurement H (socialStateTrajectory A (x₀ ω) (ν ω) t) (τ ω t) (η ω t)) k) q) P)
    (hNoiseInt : ∀ k p q, Integrable (fun ω ↦
      stackedNoiseAttackVec H K (ν ω k) (η ω (k + 1)) (τ ω (k + 1)) p *
      stackedNoiseAttackVec H K (ν ω k) (η ω (k + 1)) (τ ω (k + 1)) q) P)
    (hCrossInt : ∀ k p q, Integrable (fun ω ↦
      stackedEstimationError (socialStateTrajectory A (x₀ ω) (ν ω) k)
        (estimatorTrajectory W A H K (xHat₀ ω) (fun t ↦
          stackedMeasurement H (socialStateTrajectory A (x₀ ω) (ν ω) t) (τ ω t) (η ω t)) k) p *
      stackedNoiseAttackVec H K (ν ω k) (η ω (k + 1)) (τ ω (k + 1)) q) P)
    (hUncorr : ∀ k p q, ∫ ω,
      stackedEstimationError (socialStateTrajectory A (x₀ ω) (ν ω) k)
        (estimatorTrajectory W A H K (xHat₀ ω) (fun t ↦
          stackedMeasurement H (socialStateTrajectory A (x₀ ω) (ν ω) t) (τ ω t) (η ω t)) k) p *
      stackedNoiseAttackVec H K (ν ω k) (η ω (k + 1)) (τ ω (k + 1)) q ∂P = 0)
    (hCovNoise : ∀ k, secondMomentMatrix P
      (fun ω ↦ stackedNoiseAttackVec H K (ν ω k) (η ω (k + 1)) (τ ω (k + 1))) = Qcov)
    (k : ℕ) :
    secondMomentMatrix P (fun ω ↦
      stackedEstimationError (socialStateTrajectory A (x₀ ω) (ν ω) k)
        (estimatorTrajectory W A H K (xHat₀ ω) (fun t ↦
          stackedMeasurement H (socialStateTrajectory A (x₀ ω) (ν ω) t) (τ ω t) (η ω t)) k)) =
      errorCovSeq (errorTransitionMatrix W A H K) Ξ₀ Qcov k := by
  induction k with
  | zero =>
    simpa [socialStateTrajectory_zero, estimatorTrajectory_zero, errorCovSeq_zero] using hInit
  | succ k ih =>
    let xT := fun ω t ↦ socialStateTrajectory A (x₀ ω) (ν ω) t
    let xHatT := fun ω t ↦ estimatorTrajectory W A H K (xHat₀ ω)
      (fun s ↦ stackedMeasurement H (xT ω s) (τ ω s) (η ω s)) t
    have hdyn : (fun ω ↦ stackedEstimationError (xT ω (k + 1)) (xHatT ω (k + 1))) =
        fun ω ↦ errorTransitionMatrix W A H K *ᵥ
          stackedEstimationError (xT ω k) (xHatT ω k) +
          stackedNoiseAttackVec H K (ν ω k) (η ω (k + 1)) (τ ω (k + 1)) :=
      funext fun ω ↦ stackedEstimationError_trajectory_succ hW A H K
        (x₀ ω) (xHat₀ ω) (ν ω) (τ ω) (η ω) k
    rw [hdyn, secondMomentMatrix_mulVec_add (errorTransitionMatrix W A H K)
      (hErrInt k) (hCrossInt k) (hNoiseInt k) (hUncorr k), ih, hCovNoise k, errorCovSeq_succ]

/-- Steady-state error covariance matrix
$$\Xi_\infty = \sum_{j=0}^\infty \overline{A}^j \Sigma (\overline{A}^j)^\top$$
(Equations (11) and (14), `\label{eq_pinfty1}`, `\label{eq_pinfty}`). -/
noncomputable def steadyStateErrorCov [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (Abar Qcov : Matrix (S × V) (S × V) ℝ) : Matrix (S × V) (S × V) ℝ :=
  ∑' j : ℕ, (Abar ^ j) * Qcov * (Abar ^ j)ᵀ

/-- Definitional unfolding of `steadyStateErrorCov`. -/
theorem steadyStateErrorCov_def [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (Abar Qcov : Matrix (S × V) (S × V) ℝ) :
    steadyStateErrorCov Abar Qcov = ∑' j : ℕ, (Abar ^ j) * Qcov * (Abar ^ j)ᵀ := by rfl

/-- Bridge from `steadyStateErrorCov Abar Qcov` to `Matrix.steinSeries Abarᵀ Qcov`. -/
theorem steadyStateErrorCov_eq_steinSeries [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (Abar Qcov : Matrix (S × V) (S × V) ℝ) :
    steadyStateErrorCov Abar Qcov = Matrix.steinSeries Abarᵀ Qcov := by
  rw [steadyStateErrorCov_def, Matrix.steinSeries_def]
  congr 1; funext j; rw [transpose_pow, transpose_transpose]

/-- When $\overline{A}$ is Schur stable (`Abar.IsSchurStable`), the series defining
`steadyStateErrorCov Abar Qcov` is unconditionally summable. -/
theorem summable_steadyStateErrorCov [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {Abar : Matrix (S × V) (S × V) ℝ}
    (hAbar : Abar.IsSchurStable) (Qcov : Matrix (S × V) (S × V) ℝ) :
    Summable (fun j : ℕ ↦ (Abar ^ j) * Qcov * (Abar ^ j)ᵀ) := by
  simpa [← transpose_pow] using hAbar.transpose.summable_steinSeries Qcov

/-- If $\|\overline{A}\|_2 < 1$, then $\overline{A}$ is Schur stable (`Abar.IsSchurStable`). -/
theorem isSchurStable_of_l2OpNorm_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {Abar : Matrix n n ℝ} (hb : ‖Abar‖ < 1) : Abar.IsSchurStable := by
  refine Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mpr
    ⟨1, zero_lt_one, max ‖Abar‖ (1 / 2), ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      max_lt hb (by norm_num)⟩, fun k x ↦ ?_⟩
  cases k with
  | zero => simp
  | succ k =>
    calc ‖WithLp.toLp 2 ((Abar ^ (k + 1)) *ᵥ x)‖
        ≤ ‖Abar ^ (k + 1)‖ * ‖WithLp.toLp 2 x‖ := by
            simpa using Matrix.l2_opNorm_mulVec (Abar ^ (k + 1)) (WithLp.toLp 2 x)
      _ ≤ ‖Abar‖ ^ (k + 1) * ‖WithLp.toLp 2 x‖ :=
          mul_le_mul_of_nonneg_right (norm_pow_le' Abar (Nat.succ_pos k)) (norm_nonneg _)
      _ ≤ 1 * (max ‖Abar‖ (1 / 2)) ^ (k + 1) * ‖WithLp.toLp 2 x‖ := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg Abar) (le_max_left _ _) (k + 1)) (norm_nonneg _)

/-- **Steady-State Error Covariance Limit ($\Xi_\infty = \lim_{k \to \infty} \Xi_k$, line 181)**:
When $\overline{A}$ is Schur stable (`Abar.IsSchurStable`),
  $\Xi_k \to \Xi_\infty$ as $k \to \infty$. -/
theorem tendsto_errorCovSeq_steadyStateErrorCov
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {Abar : Matrix (S × V) (S × V) ℝ}
    (hAbar : Abar.IsSchurStable) (Ξ₀ Qcov : Matrix (S × V) (S × V) ℝ) :
    Tendsto (errorCovSeq Abar Ξ₀ Qcov) atTop (𝓝 (steadyStateErrorCov Abar Qcov)) := by
  have hpow0 : Tendsto (fun k : ℕ ↦ (Abar ^ k) * Ξ₀ * (Abar ^ k)ᵀ) atTop (𝓝 0) := by
    have h1 := Matrix.isSchurStable_iff.mp hAbar
    have h2 : Tendsto (fun k : ℕ ↦ (Abar ^ k)ᵀ) atTop (𝓝 0) := by
      simpa [← transpose_pow] using Matrix.isSchurStable_iff.mp hAbar.transpose
    simpa using (h1.mul_const Ξ₀).mul h2
  have hsum : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (Abar ^ j) * Qcov * (Abar ^ j)ᵀ)
      atTop (𝓝 (steadyStateErrorCov Abar Qcov)) :=
    (summable_steadyStateErrorCov hAbar Qcov).hasSum.tendsto_sum_nat
  simpa using (hpow0.add hsum).congr fun k ↦ (errorCovSeq_eq_pow_add_sum_range Abar Ξ₀ Qcov k).symm

/-- Steady-state error covariance limit $\Xi_k \to \Xi_\infty$ when $\|\overline{A}\|_2 < 1$. -/
theorem tendsto_errorCovSeq_steadyStateErrorCov_of_norm_lt_one
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {Abar : Matrix (S × V) (S × V) ℝ} (hb : ‖Abar‖ < 1)
    (Ξ₀ Qcov : Matrix (S × V) (S × V) ℝ) :
    Tendsto (errorCovSeq Abar Ξ₀ Qcov) atTop (𝓝 (steadyStateErrorCov Abar Qcov)) :=
  tendsto_errorCovSeq_steadyStateErrorCov (isSchurStable_of_l2OpNorm_lt_one hb) Ξ₀ Qcov

/-- Decomposition $\Xi_\infty = \sum_{j=1}^\infty \overline{A}^j \Sigma (\overline{A}^j)^\top +
\Sigma$ matching Equation (11) (`\label{eq_pinfty1}`). -/
theorem steadyStateErrorCov_eq_tsum_succ_add
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {Abar : Matrix (S × V) (S × V) ℝ}
    (hAbar : Abar.IsSchurStable) (Qcov : Matrix (S × V) (S × V) ℝ) :
    steadyStateErrorCov Abar Qcov =
      (∑' j : ℕ, (Abar ^ (j + 1)) * Qcov * (Abar ^ (j + 1))ᵀ) + Qcov := by
  rw [steadyStateErrorCov_def, (summable_steadyStateErrorCov hAbar Qcov).tsum_eq_zero_add]
  simp [add_comm]

private lemma l2OpNorm_mul3 {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) (C : Matrix γ α ℝ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

private lemma l2OpNorm_conj_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) (B : Matrix β β ℝ) :
    ‖A * B * Aᵀ‖ ≤ ‖A‖ ^ 2 * ‖B‖ := by
  have htr : ‖Aᵀ‖ = ‖A‖ := by simpa using Matrix.l2_opNorm_conjTranspose A
  calc ‖A * B * Aᵀ‖
      ≤ ‖A‖ * ‖B‖ * ‖Aᵀ‖ := l2OpNorm_mul3 A B Aᵀ
    _ = ‖A‖ ^ 2 * ‖B‖ := by rw [htr]; ring

private lemma l2OpNorm_pow_conj_le [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (Abar Qcov : Matrix (S × V) (S × V) ℝ) (j : ℕ) :
    ‖(Abar ^ j) * Qcov * (Abar ^ j)ᵀ‖ ≤ ‖Qcov‖ * (‖Abar‖ ^ 2) ^ j := by
  cases j with
  | zero => simp
  | succ j =>
    calc ‖(Abar ^ (j + 1)) * Qcov * (Abar ^ (j + 1))ᵀ‖
        ≤ ‖Abar ^ (j + 1)‖ ^ 2 * ‖Qcov‖ := l2OpNorm_conj_le _ _
      _ ≤ (‖Abar‖ ^ (j + 1)) ^ 2 * ‖Qcov‖ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (norm_pow_le' Abar (Nat.succ_pos j)) 2)
            (norm_nonneg _)
      _ = ‖Qcov‖ * (‖Abar‖ ^ 2) ^ (j + 1) := by ring

/-- **Equation (11) (`\label{eq_pinfty1}`)** of `arXiv:2105.10639v1`:
In the $L^2$ operator norm, if $b = \|\overline{A}\|_2 < 1$, then
$$\|\Xi_\infty\|_2 = \left\|\sum_{j=1}^\infty \overline{A}^j \Sigma (\overline{A}^j)^\top +
  \Sigma\right\|_2 \le \frac{\|\Sigma\|_2}{1 - b^2}.$$ -/
theorem l2OpNorm_steadyStateErrorCov_le [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {Abar : Matrix (S × V) (S × V) ℝ}
    (hb : ‖Abar‖ < 1) (Qcov : Matrix (S × V) (S × V) ℝ) :
    ‖steadyStateErrorCov Abar Qcov‖ ≤ ‖Qcov‖ / (1 - ‖Abar‖ ^ 2) := by
  have hb0 : 0 ≤ ‖Abar‖ := norm_nonneg Abar
  have hb2 : ‖Abar‖ ^ 2 < 1 := by nlinarith
  have hgeom : Summable (fun j : ℕ ↦ ‖Qcov‖ * (‖Abar‖ ^ 2) ^ j) :=
    (summable_geometric_of_lt_one (sq_nonneg ‖Abar‖) hb2).mul_left ‖Qcov‖
  have hsum_norm : Summable (fun j : ℕ ↦ ‖(Abar ^ j) * Qcov * (Abar ^ j)ᵀ‖) :=
    Summable.of_norm_bounded hgeom fun j ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact l2OpNorm_pow_conj_le Abar Qcov j
  calc ‖steadyStateErrorCov Abar Qcov‖
      ≤ ∑' j : ℕ, ‖(Abar ^ j) * Qcov * (Abar ^ j)ᵀ‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j : ℕ, ‖Qcov‖ * (‖Abar‖ ^ 2) ^ j :=
        Summable.tsum_le_tsum (l2OpNorm_pow_conj_le Abar Qcov) hsum_norm hgeom
    _ = ‖Qcov‖ / (1 - ‖Abar‖ ^ 2) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg ‖Abar‖) hb2, div_eq_mul_inv]

/-- All-ones matrix $\mathbf{1}_{NN}$ of size $S \times S$ (line 192). -/
def onesMatrix (S : Type*) : Matrix S S ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `onesMatrix`. -/
theorem onesMatrix_def (S : Type*) :
    onesMatrix S = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp, grind =]
theorem onesMatrix_apply (i j : S) :
    onesMatrix S i j = 1 := by rfl

/-- Attack-free collective noise covariance matrix $\Sigma = \mathbb{E}(\mathbf{q}_k
\mathbf{q}_k^\top)$ for $\tau_k = 0$ (lines 189–195):
$$\Sigma = (I_{Nn} - K D_H)(\mathbf{1}_{NN} \otimes Q)(I_{Nn} - K D_H)^\top +
  (K \overline{D}_H) R (K \overline{D}_H)^\top.$$ -/
def attackFreeNoiseCov [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (Q : Matrix V V ℝ) (R : S → ℝ) : Matrix (S × V) (S × V) ℝ :=
  (1 - blockGainMatrix K * distributedMeasMatrix H) * (onesMatrix S ⊗ₖ Q) *
      (1 - blockGainMatrix K * distributedMeasMatrix H)ᵀ +
    (blockGainMatrix K * distributedNoiseMatrix H) * diagonal R *
      (blockGainMatrix K * distributedNoiseMatrix H)ᵀ

/-- Definitional unfolding of `attackFreeNoiseCov`. -/
theorem attackFreeNoiseCov_def [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (Q : Matrix V V ℝ) (R : S → ℝ) :
    attackFreeNoiseCov H K Q R =
      (1 - blockGainMatrix K * distributedMeasMatrix H) * (onesMatrix S ⊗ₖ Q) *
          (1 - blockGainMatrix K * distributedMeasMatrix H)ᵀ +
        (blockGainMatrix K * distributedNoiseMatrix H) * diagonal R *
          (blockGainMatrix K * distributedNoiseMatrix H)ᵀ := by rfl

/-- **Probabilistic Derivation of the Attack-Free Noise Covariance $\Sigma$ (Lines 190–194)**:
In the attack-free case $\tau_k = 0$, when $\nu$ and $\eta$ are uncorrelated
($\forall u\, j,\, \mathbb{E}[\nu_u \eta_j] = 0$) with second-moment matrices
$\mathbb{E}[\nu \nu^\top] = Q$ and $\mathbb{E}[\eta \eta^\top] = \mathrm{diag}[R_i]$,
$\mathbb{E}[\mathbf{q}_k \mathbf{q}_k^\top]$ equals `attackFreeNoiseCov H K Q R`. -/
theorem secondMomentMatrix_stackedNoiseAttackVec_attackFree
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    {ν : Ω → V → ℝ} {η : Ω → S → ℝ} {Q : Matrix V V ℝ} {R : S → ℝ}
    (hνInt : ∀ u₁ u₂, Integrable (fun ω ↦ ν ω u₁ * ν ω u₂) P)
    (hηInt : ∀ j₁ j₂, Integrable (fun ω ↦ η ω j₁ * η ω j₂) P)
    (hCrossInt : ∀ u j, Integrable (fun ω ↦ ν ω u * η ω j) P)
    (hUncorr : ∀ u j, ∫ ω, ν ω u * η ω j ∂P = 0)
    (hCovν : secondMomentMatrix P ν = Q)
    (hCovη : secondMomentMatrix P η = diagonal R) :
    secondMomentMatrix P (fun ω ↦ stackedNoiseAttackVec H K (ν ω) (η ω) 0) =
      attackFreeNoiseCov H K Q R := by
  let M : Matrix (S × V) (S × V) ℝ := 1 - blockGainMatrix K * distributedMeasMatrix H
  let N : Matrix (S × V) S ℝ := blockGainMatrix K * distributedNoiseMatrix H
  let νLift : Ω → S × V → ℝ := fun ω p ↦ ν ω p.2
  have hfn : (fun ω ↦ stackedNoiseAttackVec H K (ν ω) (η ω) 0) =
      fun ω ↦ M *ᵥ νLift ω - N *ᵥ η ω := by
    ext ω p
    have hones : onesKronVec S (ν ω) = νLift ω := funext fun q ↦ onesKronVec_apply (ν ω) q.1 q.2
    rw [stackedNoiseAttackVec_def, hones]
    simp only [M, N, Pi.sub_apply, Pi.zero_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, sub_zero]
  rw [hfn, secondMomentMatrix_mulVec_sub M N
    (fun p q ↦ hνInt p.2 q.2) (fun p j ↦ hCrossInt p.2 j) hηInt (fun p j ↦ hUncorr p.2 j)]
  have hkron : secondMomentMatrix P νLift = onesMatrix S ⊗ₖ Q := by
    ext ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
    simp [νLift, secondMomentMatrix_apply, kroneckerMap_apply, onesMatrix_apply, ← hCovν]
  rw [hkron, hCovη, attackFreeNoiseCov_def]

/-- Lifted block-diagonal measurement noise covariance matrix
$\overline{R} = \mathrm{diag}[H_i^\top R_i H_i]$ on `S × V` (line 200). -/
def liftMeasNoiseCov [DecidableEq S] (H : Matrix S V ℝ) (R : S → ℝ) :
    Matrix (S × V) (S × V) ℝ :=
  Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * R i₁ * H i₁ v else 0

/-- Definitional unfolding of `liftMeasNoiseCov`. -/
theorem liftMeasNoiseCov_def [DecidableEq S] (H : Matrix S V ℝ) (R : S → ℝ) :
    liftMeasNoiseCov H R =
      Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * R i₁ * H i₁ v else 0 := by rfl

@[simp, grind =]
theorem liftMeasNoiseCov_apply [DecidableEq S] (H : Matrix S V ℝ) (R : S → ℝ) (p q : S × V) :
    liftMeasNoiseCov H R p q =
      if p.1 = q.1 then H p.1 p.2 * R p.1 * H p.1 q.2 else 0 := by rfl

/-- Factorization $\overline{D}_H R \overline{D}_H^\top = \overline{R}$ relating
`distributedNoiseMatrix`, `diagonal R`, and `liftMeasNoiseCov` (lines 194–200). -/
theorem distributedNoiseMatrix_mul_diagonal_mul_transpose [Fintype S] [DecidableEq S]
    (H : Matrix S V ℝ) (R : S → ℝ) :
    distributedNoiseMatrix H * diagonal R * (distributedNoiseMatrix H)ᵀ =
      liftMeasNoiseCov H R := by
  ext ⟨i₁, u⟩ ⟨i₂, v⟩
  simp only [Matrix.mul_apply, diagonal_apply, transpose_apply, distributedNoiseMatrix_apply,
    liftMeasNoiseCov_apply]
  rw [Finset.sum_eq_single i₂ _ fun hi ↦ (hi (Finset.mem_univ i₂)).elim]
  · rw [Finset.sum_eq_single i₂ _ fun hi ↦ (hi (Finset.mem_univ i₂)).elim]
    · by_cases h : i₁ = i₂ <;> simp [h]
    · intro k _ hk; simp [hk]
  · intro j _ hj; simp [Ne.symm hj]

private def onesKronId (S V : Type*) [DecidableEq V] : Matrix (S × V) V ℝ :=
  Matrix.of fun (_, u) v ↦ if u = v then 1 else 0

private lemma onesMatrix_kronecker_eq_onesKronId_mul [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) :
    onesMatrix S ⊗ₖ Q = onesKronId S V * Q * (onesKronId S V)ᵀ := by
  ext ⟨i₁, u₁⟩ ⟨i₂, u₂⟩; simp [onesKronId, Matrix.mul_apply, kroneckerMap_apply]

private lemma conjTranspose_onesKronId_mul_self [Fintype S] [Fintype V] [DecidableEq V] :
    (onesKronId S V)ᴴ * onesKronId S V = (Fintype.card S : ℝ) • (1 : Matrix V V ℝ) := by
  ext v₁ v₂
  by_cases h : v₁ = v₂
  · subst h; simp [Matrix.mul_apply, onesKronId, Fintype.sum_prod_type]
  · simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, onesKronId, of_apply,
      Fintype.sum_prod_type]
    rw [show ((Fintype.card S : ℝ) • (1 : Matrix V V ℝ)) v₁ v₂ = 0 by simp [h]]
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : u = v₁ <;> simp [hu, h]

/-- Upper bound $\|\mathbf{1}_{NN} \otimes Q\|_2 \le N \|Q\|_2$ in the $L^2$ operator norm
(line 198). -/
theorem l2OpNorm_onesMatrix_kronecker_le [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) :
    ‖onesMatrix S ⊗ₖ Q‖ ≤ (Fintype.card S : ℝ) * ‖Q‖ := by
  have hsq : ‖onesKronId S V‖ ^ 2 ≤ Fintype.card S := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self (onesKronId S V),
      conjTranspose_onesKronId_mul_self, norm_smul, Real.norm_natCast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) Matrix.l2_opNorm_one_le
  calc ‖onesMatrix S ⊗ₖ Q‖
      = ‖onesKronId S V * Q * (onesKronId S V)ᵀ‖ := by rw [onesMatrix_kronecker_eq_onesKronId_mul]
    _ ≤ ‖onesKronId S V‖ ^ 2 * ‖Q‖ := l2OpNorm_conj_le _ _
    _ ≤ (Fintype.card S : ℝ) * ‖Q‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg Q)

/-- **Upper Bound on $\|\Sigma\|_2$ (Section 3, line 198)**:
$$\|\Sigma\|_2 \le \|I_{Nn} - K D_H\|_2^2 N \|Q\|_2 + \|K\|_2^2 \|\overline{R}\|_2.$$ -/
theorem l2OpNorm_attackFreeNoiseCov_le [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (Q : Matrix V V ℝ) (R : S → ℝ) :
    ‖attackFreeNoiseCov H K Q R‖ ≤
      ‖(1 : Matrix (S × V) (S × V) ℝ) - blockGainMatrix K * distributedMeasMatrix H‖ ^ 2 *
        (Fintype.card S : ℝ) * ‖Q‖ +
      ‖blockGainMatrix K‖ ^ 2 * ‖liftMeasNoiseCov H R‖ := by
  set M := (1 : Matrix (S × V) (S × V) ℝ) - blockGainMatrix K * distributedMeasMatrix H
  set BK := blockGainMatrix K
  set DHbar := distributedNoiseMatrix H
  have hterm₁ : ‖M * (onesMatrix S ⊗ₖ Q) * Mᵀ‖ ≤ ‖M‖ ^ 2 * (Fintype.card S : ℝ) * ‖Q‖ := by
    calc ‖M * (onesMatrix S ⊗ₖ Q) * Mᵀ‖
        ≤ ‖M‖ ^ 2 * ‖onesMatrix S ⊗ₖ Q‖ := l2OpNorm_conj_le M _
      _ ≤ ‖M‖ ^ 2 * ((Fintype.card S : ℝ) * ‖Q‖) :=
          mul_le_mul_of_nonneg_left (l2OpNorm_onesMatrix_kronecker_le Q) (sq_nonneg _)
      _ = ‖M‖ ^ 2 * (Fintype.card S : ℝ) * ‖Q‖ := by ring
  have hterm₂ : ‖(BK * DHbar) * diagonal R * (BK * DHbar)ᵀ‖ ≤
      ‖BK‖ ^ 2 * ‖liftMeasNoiseCov H R‖ := by
    rw [show (BK * DHbar) * diagonal R * (BK * DHbar)ᵀ = BK * liftMeasNoiseCov H R * BKᵀ by
      rw [transpose_mul, ← distributedNoiseMatrix_mul_diagonal_mul_transpose H R]
      simp [DHbar, Matrix.mul_assoc]]
    exact l2OpNorm_conj_le BK _
  rw [attackFreeNoiseCov_def]
  exact (norm_add_le _ _).trans (add_le_add hterm₁ hterm₂)

private lemma l2OpNorm_le_of_sq_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : n → ℝ, ∑ i : n, (M *ᵥ x) i ^ 2 ≤ c ^ 2 * ∑ i : n, x i ^ 2) : ‖M‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) M).opNorm_le_bound hc fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  simpa [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs] using h x.ofLp

private lemma le_l2OpNorm_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (c : ℝ) (v : n → ℝ) (i₀ : n) (hv : v i₀ ≠ 0)
    (hmv : M *ᵥ v = c • v) : c ≤ ‖M‖ := by
  have hle := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 v)
  rw [Matrix.toEuclideanCLM_toLp, hmv, WithLp.toLp_smul, Matrix.l2_opNorm_toEuclideanCLM,
    norm_smul, Real.norm_eq_abs] at hle
  exact (le_abs_self c).trans (le_of_mul_le_mul_right hle (norm_pos_iff.mpr
    fun h ↦ hv (congrFun (congrArg WithLp.ofLp h) i₀)))

/-- **Counterexample to Operator-Norm Additivity on Line 194**:
On `Fin 2`, `Unit` with $W = \frac{1}{2}\mathbf{1}_{2\times 2}$, $A = [1.1]$, $H = [1, 1]^\top$,
$K_0 = [\frac{1}{2}]$, $K_1 = [0]$, $Q = [1]$, $R = (1, 1)$: $\|\overline{A}\|_2 < 1$,
$|1 - H_i K_i H_i^\top| > 0.2$, and $\|\Sigma\|_2 < \|\Sigma_\nu\|_2 + \|\Sigma_\eta\|_2$. -/
theorem errata_sigma_norm_additivity_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let A : Matrix Unit Unit ℝ := (1.1 : ℝ) • 1
    let H : Matrix (Fin 2) Unit ℝ := Matrix.of fun _ _ ↦ 1
    let K : Fin 2 → Matrix Unit Unit ℝ := fun i ↦ if i = 0 then (1 / 2 : ℝ) • 1 else 0
    let Q : Matrix Unit Unit ℝ := 1
    let R : Fin 2 → ℝ := fun _ ↦ 1
    let M := (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ) -
      blockGainMatrix K * distributedMeasMatrix H
    let Q_ν := M * (onesMatrix (Fin 2) ⊗ₖ Q) * Mᵀ
    let Q_η := (blockGainMatrix K * distributedNoiseMatrix H) * diagonal R *
      (blockGainMatrix K * distributedNoiseMatrix H)ᵀ
    W ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
    A.det ≠ 0 ∧ (1 : ℝ) < |A () ()| ∧
    ‖errorTransitionMatrix W A H K‖ < 1 ∧
    (∀ i : Fin 2, (0.2 : ℝ) < |1 - sensorGainScalar H K i|) ∧
    ‖attackFreeNoiseCov H K Q R‖ ≠ ‖Q_ν‖ + ‖Q_η‖ ∧
    ‖attackFreeNoiseCov H K Q R‖ < ‖Q_ν‖ + ‖Q_η‖ := by
  intro W A H K Q R M Q_ν Q_η
  have hW : W ∈ Matrix.rowStochastic ℝ (Fin 2) := Matrix.mem_rowStochastic.mpr
    ⟨fun _ _ ↦ by norm_num [W], funext fun _ ↦ by simp [W, Matrix.mulVec, dotProduct]⟩
  have hAdet : A.det ≠ 0 := by simp [A, Matrix.det_unique]; norm_num
  have hAgt : (1 : ℝ) < |A () ()| := by simp [A]; norm_num
  have hAbar_entries : ∀ i j : Fin 2, errorTransitionMatrix W A H K (i, ()) (j, ()) =
      if i = 0 then (11 / 40 : ℝ) else 11 / 20 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [errorTransitionMatrix_def, W, A, H, K,
      Matrix.mul_apply, blockGainMatrix_apply, distributedMeasMatrix_apply,
      kroneckerMap_apply, Fintype.sum_prod_type] <;> norm_num
  have hAbar_norm : ‖errorTransitionMatrix W A H K‖ ≤ (0.9 : ℝ) :=
    l2OpNorm_le_of_sq_mulVec _ (by norm_num) fun x ↦ by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mulVec, dotProduct, hAbar_entries]
      nlinarith [sq_nonneg (x (0, default) - x (1, default))]
  have hGain : ∀ i : Fin 2, (0.2 : ℝ) < |1 - sensorGainScalar H K i| := fun i ↦ by
    fin_cases i <;> [simp [sensorGainScalar_def, H, K, Matrix.smul_mulVec, Matrix.one_mulVec];
      simp [sensorGainScalar_def, K]] <;> norm_num
  have hQν_entries : ∀ i j : Fin 2, Q_ν (i, ()) (j, ()) =
      (if i = 0 then (1 / 2 : ℝ) else 1) * (if j = 0 then (1 / 2 : ℝ) else 1) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Q_ν, M, H, K, Q, Matrix.mul_apply,
      blockGainMatrix_apply, distributedMeasMatrix_apply, kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num
  have hQη_entries : ∀ i j : Fin 2, Q_η (i, ()) (j, ()) =
      if i = 0 ∧ j = 0 then (1 / 4 : ℝ) else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Q_η, H, K, R, Matrix.mul_apply,
      blockGainMatrix_apply, distributedNoiseMatrix_apply, Fintype.sum_prod_type]
    norm_num
  have hnormν : (5 / 4 : ℝ) ≤ ‖Q_ν‖ := le_l2OpNorm_of_mulVec_eq_smul Q_ν (5 / 4)
    (fun p ↦ if p.1 = 0 then 1 / 2 else 1) (0, ()) (by norm_num) <| by
      ext ⟨i, ⟨⟩⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases i <;> simp [hQν_entries] <;> norm_num
  have hnormη : (1 / 4 : ℝ) ≤ ‖Q_η‖ := le_l2OpNorm_of_mulVec_eq_smul Q_η (1 / 4)
    (fun p ↦ if p.1 = 0 then 1 else 0) (0, ()) (by norm_num) <| by
      ext ⟨i, ⟨⟩⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases i <;> simp [hQη_entries]
  have hnormSum : ‖attackFreeNoiseCov H K Q R‖ ≤ (7 / 5 : ℝ) :=
    l2OpNorm_le_of_sq_mulVec (Q_ν + Q_η) (by norm_num) fun x ↦ by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
        Matrix.add_apply, hQν_entries, hQη_entries]
      nlinarith [sq_nonneg (12 * x (0, default) - 25 / 4 * x (1, default))]
  have hlt : ‖attackFreeNoiseCov H K Q R‖ < ‖Q_ν‖ + ‖Q_η‖ := by linarith
  exact ⟨hW, hAdet, hAgt, lt_of_le_of_lt hAbar_norm (by norm_num), hGain, hlt.ne, hlt⟩

/-- Scaled steady-state error covariance upper bound $\Phi$ from Equation (14)
(`\label{eq_pinfty}`):
$$\Phi = \frac{a_1 N \|Q\|_2 + a_2 a_3 \|R\|_2}{N (1 - b^2)}.$$ -/
noncomputable def steadyStateErrorBoundPhi (N : ℕ) (a₁ a₂ a₃ normQ normR b : ℝ) : ℝ :=
  (a₁ * (N : ℝ) * normQ + a₂ * a₃ * normR) / ((N : ℝ) * (1 - b ^ 2))

/-- Definitional unfolding of `steadyStateErrorBoundPhi`. -/
theorem steadyStateErrorBoundPhi_def (N : ℕ) (a₁ a₂ a₃ normQ normR b : ℝ) :
    steadyStateErrorBoundPhi N a₁ a₂ a₃ normQ normR b =
      (a₁ * (N : ℝ) * normQ + a₂ * a₃ * normR) / ((N : ℝ) * (1 - b ^ 2)) := by rfl

/-- **Equation (14) (`\label{eq_pinfty}`)** of `arXiv:2105.10639v1`:
For `[Nonempty S]` ($N = \mathrm{Fintype.card}\ S > 0$), $b = \|\overline{A}\|_2 < 1$,
$a_1 = \|I_{Nn} - K D_H\|_2^2$, $a_2 = \|K\|_2^2$, and $\|\overline{R}\|_2 = a_3 \|R\|_2$,
$$\frac{\|\Xi_\infty\|_2}{N} \le \frac{a_1 N \|Q\|_2 + a_2 a_3 \|R\|_2}{N (1 - b^2)} = \Phi.$$ -/
theorem div_l2OpNorm_steadyStateErrorCov_le_phi
    [Fintype S] [DecidableEq S] [Nonempty S] [Fintype V] [DecidableEq V]
    (W : Matrix S S ℝ) (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (Q : Matrix V V ℝ) (R : S → ℝ) {a₁ a₂ a₃ b : ℝ}
    (hb_eq : ‖errorTransitionMatrix W A H K‖ = b) (hb_lt : b < 1)
    (ha₁ : ‖(1 : Matrix (S × V) (S × V) ℝ) - blockGainMatrix K * distributedMeasMatrix H‖ ^ 2 = a₁)
    (ha₂ : ‖blockGainMatrix K‖ ^ 2 = a₂)
    (ha₃ : ‖liftMeasNoiseCov H R‖ = a₃ * ‖diagonal R‖) :
    ‖steadyStateErrorCov (errorTransitionMatrix W A H K) (attackFreeNoiseCov H K Q R)‖ /
        (Fintype.card S : ℝ) ≤
      steadyStateErrorBoundPhi (Fintype.card S) a₁ a₂ a₃ ‖Q‖ ‖diagonal R‖ b := by
  have hN_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have h1mb2 : 0 < 1 - b ^ 2 := by nlinarith [hb_eq ▸ norm_nonneg (errorTransitionMatrix W A H K)]
  have hstep1 := l2OpNorm_steadyStateErrorCov_le (hb_eq.symm ▸ hb_lt) (attackFreeNoiseCov H K Q R)
  have hstep2 := l2OpNorm_attackFreeNoiseCov_le H K Q R
  rw [hb_eq] at hstep1
  rw [ha₁, ha₂, ha₃, ← mul_assoc a₂ a₃] at hstep2
  rw [steadyStateErrorBoundPhi_def, mul_comm (Fintype.card S : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right
    (hstep1.trans (div_le_div_of_nonneg_right hstep2 h1mb2.le)) hN_pos.le

/-- Steady-state error covariance upper bound $\Phi(W, A, H, K, Q, R)$ (Equation (14)). -/
noncomputable def estimatorPhi
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (W : Matrix S S ℝ) (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (Q : Matrix V V ℝ) (R : S → ℝ) : ℝ :=
  (‖(1 : Matrix (S × V) (S × V) ℝ) - blockGainMatrix K * distributedMeasMatrix H‖ ^ 2 *
    (Fintype.card S : ℝ) * ‖Q‖ + ‖blockGainMatrix K‖ ^ 2 * ‖liftMeasNoiseCov H R‖) /
    ((Fintype.card S : ℝ) * (1 - ‖errorTransitionMatrix W A H K‖ ^ 2))

/-- Definitional unfolding of `estimatorPhi`. -/
theorem estimatorPhi_def
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (W : Matrix S S ℝ) (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (Q : Matrix V V ℝ) (R : S → ℝ) :
    estimatorPhi W A H K Q R =
      (‖(1 : Matrix (S × V) (S × V) ℝ) - blockGainMatrix K * distributedMeasMatrix H‖ ^ 2 *
        (Fintype.card S : ℝ) * ‖Q‖ + ‖blockGainMatrix K‖ ^ 2 * ‖liftMeasNoiseCov H R‖) /
        ((Fintype.card S : ℝ) * (1 - ‖errorTransitionMatrix W A H K‖ ^ 2)) := by rfl

/-- Identification of `estimatorPhi` with `steadyStateErrorBoundPhi` under Equation (14). -/
theorem estimatorPhi_eq_steadyStateErrorBoundPhi
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (W : Matrix S S ℝ) (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (Q : Matrix V V ℝ) (R : S → ℝ) {a₁ a₂ a₃ b : ℝ}
    (hb_eq : ‖errorTransitionMatrix W A H K‖ = b)
    (ha₁ : ‖(1 : Matrix (S × V) (S × V) ℝ) - blockGainMatrix K * distributedMeasMatrix H‖ ^ 2 = a₁)
    (ha₂ : ‖blockGainMatrix K‖ ^ 2 = a₂)
    (ha₃ : ‖liftMeasNoiseCov H R‖ = a₃ * ‖diagonal R‖) :
    estimatorPhi W A H K Q R =
      steadyStateErrorBoundPhi (Fintype.card S) a₁ a₂ a₃ ‖Q‖ ‖diagonal R‖ b := by
  rw [estimatorPhi_def, steadyStateErrorBoundPhi_def, ha₁, ha₂, ha₃, hb_eq]; ring

/-- **Equation (14) (`\label{eq_pinfty}`)** directly in terms of `estimatorPhi`. -/
theorem div_l2OpNorm_steadyStateErrorCov_le_estimatorPhi
    [Fintype S] [DecidableEq S] [Nonempty S] [Fintype V] [DecidableEq V]
    (W : Matrix S S ℝ) (A : Matrix V V ℝ) (H : Matrix S V ℝ) (K : S → Matrix V V ℝ)
    (Q : Matrix V V ℝ) (R : S → ℝ)
    (hb_lt : ‖errorTransitionMatrix W A H K‖ < 1) :
    ‖steadyStateErrorCov (errorTransitionMatrix W A H K) (attackFreeNoiseCov H K Q R)‖ /
        (Fintype.card S : ℝ) ≤
      estimatorPhi W A H K Q R := by
  have hN_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have h1mb2 : 0 < 1 - ‖errorTransitionMatrix W A H K‖ ^ 2 := by
    nlinarith [norm_nonneg (errorTransitionMatrix W A H K)]
  rw [estimatorPhi_def, mul_comm (Fintype.card S : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right ((l2OpNorm_steadyStateErrorCov_le hb_lt
    (attackFreeNoiseCov H K Q R)).trans (div_le_div_of_nonneg_right
      (l2OpNorm_attackFreeNoiseCov_le H K Q R) h1mb2.le)) hN_pos.le

private lemma l2OpNorm_diagonal_const {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (c : ℝ) : ‖diagonal (fun _ : ι ↦ c)‖ = |c| := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_const, Real.norm_eq_abs]

/-- **Non-Degenerate Witness for Equation (14) (`div_l2OpNorm_steadyStateErrorCov_le_phi`)**:
Exhibits a $2$-sensor, $1$-state distributed estimator (`S = Fin 2`, `V = Unit`) with
$W = \frac{1}{2}\mathbf{1}_{2\times 2}$, $A = 1$, $H = [1, 1]^\top$, $K_i = \frac{1}{2}$,
$Q = 1$, and $R = (1, 1)$, satisfying $b = \|\overline{A}\|_2 < 1$ and $0 < \Phi$. -/
theorem exists_nondegenerate_steadyStateErrorBoundPhi :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix Unit Unit ℝ) (H : Matrix (Fin 2) Unit ℝ)
      (K : Fin 2 → Matrix Unit Unit ℝ) (Q : Matrix Unit Unit ℝ) (R : Fin 2 → ℝ)
      (a₁ a₂ a₃ b : ℝ),
      W ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      ‖errorTransitionMatrix W A H K‖ = b ∧ b < 1 ∧
      ‖(1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ) -
          blockGainMatrix K * distributedMeasMatrix H‖ ^ 2 = a₁ ∧
      ‖blockGainMatrix K‖ ^ 2 = a₂ ∧
      ‖liftMeasNoiseCov H R‖ = a₃ * ‖diagonal R‖ ∧
      0 < steadyStateErrorBoundPhi (Fintype.card (Fin 2)) a₁ a₂ a₃ ‖Q‖ ‖diagonal R‖ b ∧
      ‖steadyStateErrorCov (errorTransitionMatrix W A H K) (attackFreeNoiseCov H K Q R)‖ /
          (Fintype.card (Fin 2) : ℝ) ≤
        steadyStateErrorBoundPhi (Fintype.card (Fin 2)) a₁ a₂ a₃ ‖Q‖ ‖diagonal R‖ b := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let H : Matrix (Fin 2) Unit ℝ := Matrix.of fun _ _ ↦ 1
  let K : Fin 2 → Matrix Unit Unit ℝ := fun _ ↦ (1 / 2 : ℝ) • 1
  let R : Fin 2 → ℝ := fun _ ↦ 1
  have hW : W ∈ Matrix.rowStochastic ℝ (Fin 2) := Matrix.mem_rowStochastic.mpr
    ⟨fun _ _ ↦ by norm_num [W], funext fun _ ↦ by simp [W, Matrix.mulVec, dotProduct]⟩
  have hM : (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ) -
      blockGainMatrix K * distributedMeasMatrix H =
      diagonal (fun _ : Fin 2 × Unit ↦ (1 / 2 : ℝ)) := by
    ext ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩
    fin_cases i₁ <;> fin_cases i₂ <;> simp [H, K, Matrix.mul_apply, blockGainMatrix_apply,
      distributedMeasMatrix_apply, Fintype.sum_prod_type] <;> norm_num
  have hnormR : ‖diagonal R‖ = 1 := by
    rw [show diagonal R = diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) from rfl,
      l2OpNorm_diagonal_const, abs_one]
  have hnormQ : ‖(1 : Matrix Unit Unit ℝ)‖ = 1 := by
    rw [show (1 : Matrix Unit Unit ℝ) = diagonal (fun _ : Unit ↦ (1 : ℝ)) by ext ⟨⟩ ⟨⟩; simp,
      l2OpNorm_diagonal_const, abs_one]
  have hnormPW : ‖W ⊗ₖ (1 : Matrix Unit Unit ℝ)‖ ≤ 1 := by
    have hidem : (W ⊗ₖ (1 : Matrix Unit Unit ℝ))ᴴ * (W ⊗ₖ (1 : Matrix Unit Unit ℝ)) = W ⊗ₖ 1 := by
      ext ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩
      fin_cases i₁ <;> fin_cases i₂ <;> simp [W, Matrix.mul_apply, Function.swap]
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self (W ⊗ₖ (1 : Matrix Unit Unit ℝ))
    rw [hidem] at hsq; nlinarith [norm_nonneg (W ⊗ₖ (1 : Matrix Unit Unit ℝ))]
  have hb_lt : ‖errorTransitionMatrix W 1 H K‖ < 1 := by
    have hAbar : errorTransitionMatrix W 1 H K = (1 / 2 : ℝ) • (W ⊗ₖ (1 : Matrix Unit Unit ℝ)) := by
      rw [errorTransitionMatrix_eq_sub_mul, hM]
      ext ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩; fin_cases i₁ <;> fin_cases i₂ <;>
        simp [W, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [hAbar, norm_smul, Real.norm_of_nonneg (by norm_num)]; nlinarith
  have ha₁ : ‖(1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℝ) -
      blockGainMatrix K * distributedMeasMatrix H‖ ^ 2 = 1 / 4 := by
    rw [hM, l2OpNorm_diagonal_const]; norm_num
  have ha₂ : ‖blockGainMatrix K‖ ^ 2 = 1 / 4 := by
    rw [show blockGainMatrix K = diagonal (fun _ : Fin 2 × Unit ↦ (1 / 2 : ℝ)) by
      ext ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [K, blockGainMatrix_apply],
      l2OpNorm_diagonal_const]; norm_num
  have ha₃ : ‖liftMeasNoiseCov H R‖ = 1 * ‖diagonal R‖ := by
    rw [show liftMeasNoiseCov H R = diagonal (fun _ : Fin 2 × Unit ↦ (1 : ℝ)) by
      ext ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [H, R, liftMeasNoiseCov_apply],
      l2OpNorm_diagonal_const, abs_one, hnormR, one_mul]
  have hphi_pos : 0 < steadyStateErrorBoundPhi (Fintype.card (Fin 2))
      (1 / 4) (1 / 4) 1 ‖(1 : Matrix Unit Unit ℝ)‖ ‖diagonal R‖
      ‖errorTransitionMatrix W 1 H K‖ := by
    rw [steadyStateErrorBoundPhi_def, hnormQ, hnormR]
    have : 0 < 1 - ‖errorTransitionMatrix W 1 H K‖ ^ 2 := by
      nlinarith [norm_nonneg (errorTransitionMatrix W 1 H K)]
    positivity
  exact ⟨W, 1, H, K, 1, R, 1 / 4, 1 / 4, 1, ‖errorTransitionMatrix W 1 H K‖,
    hW, rfl, hb_lt, ha₁, ha₂, ha₃, hphi_pos,
    div_l2OpNorm_steadyStateErrorCov_le_phi W 1 H K 1 R rfl hb_lt ha₁ ha₂ ha₃⟩

end CovarianceBounds

end Papers.arxiv_2105_10639
