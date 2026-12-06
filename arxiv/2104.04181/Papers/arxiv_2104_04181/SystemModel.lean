module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Karl H.
   Johansson, Branka Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of
   Multiple Systems over Multiple Markov Fading Channels", arXiv:2104.04181 (v3),
   https://arxiv.org/abs/2104.04181. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Papers.arxiv_2104_04181.MatrixPrelims

/-!
# Remote Estimation Model, LTI Covariance Growth, and Mean-Square Stability

Discrete-time linear time-invariant (LTI) processes with local steady-state Kalman filters,
covariance time-update recursion $\zeta_n(\mathbf{X}) = \mathbf{A}_n \mathbf{X} \mathbf{A}_n^\top
+ \mathbf{W}_n$ (`ProbabilityTheory.kalmanTimeUpdateCov`), trace estimation error $c_n(i)$ and
cycle sum cost $g_n(T)$, quadratic growth bounds (`lem:c` lower bound, uniform bound when
$\rho(\mathbf{A}_n) < 1$, and repaired upper bound), Markov fading channels with transition kernel
on `TauCeti.Probability.markovChainLaw`, admissible scheduling policies, and average mean-square
stability (`longterm`) from Section 2 of `arXiv:2104.04181v3`.

## Main declarations

- `Papers.arxiv_2104_04181.DiscreteLTI`,
  `Papers.arxiv_2104_04181.DiscreteLTI.IsSteadyStateKalman`: LTI process parameters
  $(\mathbf{A}, \mathbf{C}, \mathbf{W}, \mathbf{V}, \bar{\mathbf{P}})$ and steady-state local
  Kalman filter covariance fixed-point condition (`Eqs. (2a)–(2c)`).
- `Papers.arxiv_2104_04181.zeta`, `Papers.arxiv_2104_04181.traceErr`,
  `Papers.arxiv_2104_04181.cycleCost`: open-loop covariance iteration (`Eq. (9)`),
  step MSE (`Eq. (10)`), and cycle MSE (`Eq. (28)`).
- `Papers.arxiv_2104_04181.vecCov_ltiErrorStep_eq`,
  `Papers.arxiv_2104_04181.integral_dotProduct_ltiErrorStep`: stochastic second-order covariance
  realization of `zeta` (`Eq. (8)`).
- `Papers.arxiv_2104_04181.lemma_c_lower`, `Papers.arxiv_2104_04181.lemma_c_lower_sum`,
  `Papers.arxiv_2104_04181.lemma_c_upper_repaired`,
  `Papers.arxiv_2104_04181.traceErr_uniform_bound_of_perronRoot_lt_one`: sharp asymptotic trace
  growth bounds (`Lemma 1`).
- `Papers.arxiv_2104_04181.MarkovFadingChannel`,
  `Papers.arxiv_2104_04181.channelOnSet`,
  `Papers.arxiv_2104_04181.MarkovFadingChannel.channelLaw`,
  `Papers.arxiv_2104_04181.AdmissibleAction`, `Papers.arxiv_2104_04181.Policy`: Markov channel
  and gateway scheduler models (`Assumption 1`, `Assumption 2`).
- `Papers.arxiv_2104_04181.closedLoopKernel`, `Papers.arxiv_2104_04181.closedLoopLaw`,
  `Papers.arxiv_2104_04181.avgMSE`, `Papers.arxiv_2104_04181.IsStableUnder`,
  `Papers.arxiv_2104_04181.IsStabilizable`: closed-loop Markov chain and average mean-square
  stability (`Definition 1, Eq. (13)`).

## Source correspondence

- `Eq. (1)`, `Eqs. (2a)–(2c)`: `DiscreteLTI`, `DiscreteLTI.IsSteadyStateKalman`,
  `DiscreteLTI.isWellPosedStateSpaceCov`.
- `Eq. (8)`, `Eq. (9)`, `Eq. (10)`, `Eq. (11)`:
  `vecCov_ltiErrorStep_eq`, `zeta`, `traceErr`.
- `Lemma 1`: `lemma_c_lower`, `lemma_c_lower_sum`, `lemma_c_upper_repaired`,
  `lemma_c_upper_of_one_le_perronRoot`.
- `Assumption 1`, `Assumption 2`, `Eq. (12)`:
  `channelOnSet`, `MarkovFadingChannel.channelLaw`, `AdmissibleAction`, `Policy`,
  `closedLoopKernel`, `closedLoopLaw`.
- `Definition 1` (`Eq. (13)`): `avgMSE`, `IsStableUnder`, `IsStabilizable`, `IsStabilizableAt`.

## Source notes

See `README.md#formalization-notes`: the upper bound of Lemma 1 fails when
$\rho(\mathbf{A}_n) < 1$ and $\mathbf{W}_n \neq \mathbf{0}$; `lemma_c_upper_repaired` uses
$\max(\rho(\mathbf{A}_n)^2, 1) + \varepsilon$, while `lemma_c_upper_of_one_le_perronRoot` recovers
the exact bound when $\rho(\mathbf{A}_n) \ge 1$.
-/

public section

namespace Papers.arxiv_2104_04181

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section LTIAndTraceError

/-- Discrete-time LTI process $(\mathbf{A}, \mathbf{C}, \mathbf{W}, \mathbf{V})$ together with its
steady-state local Kalman estimation error covariance $\bar{\mathbf{P}}$. -/
@[ext]
structure DiscreteLTI (l r : Type*) where
  /-- State transition matrix $\mathbf{A} \in \mathbb{R}^{l \times l}$. -/
  matA : Matrix l l ℝ
  /-- Measurement matrix $\mathbf{C} \in \mathbb{R}^{r \times l}$. -/
  matC : Matrix r l ℝ
  /-- Process noise covariance $\mathbf{W} \in \mathbb{R}^{l \times l}$ ($\mathbf{W} \succ 0$). -/
  covW : Matrix l l ℝ
  /-- Measurement noise covariance $\mathbf{V} \in \mathbb{R}^{r \times r}$
  ($\mathbf{V} \succ 0$). -/
  covV : Matrix r r ℝ
  /-- Steady-state local Kalman posterior error covariance $\bar{\mathbf{P}} \succeq 0$. -/
  covPbar : Matrix l l ℝ
  /-- Process noise covariance is positive definite. -/
  cov_w_pos_def : covW.PosDef
  /-- Measurement noise covariance is positive definite. -/
  cov_v_pos_def : covV.PosDef
  /-- Steady-state local error covariance is positive semidefinite. -/
  cov_pbar_pos_semidef : covPbar.PosSemidef

/-- Every `DiscreteLTI` defines well-posed Kalman filter covariances in `ProbabilityTheory`. -/
theorem DiscreteLTI.isWellPosedStateSpaceCov {l r : Type*} (p : DiscreteLTI l r) :
    ProbabilityTheory.IsWellPosedStateSpaceCov
      p.covPbar (fun _ ↦ p.covW) (fun _ ↦ p.covV) :=
  ⟨p.cov_pbar_pos_semidef, fun _ ↦ p.cov_w_pos_def.posSemidef, fun _ ↦ p.cov_v_pos_def⟩

/-- Covariance time-update operator $\zeta(\mathbf{X}) = \mathbf{A} \mathbf{X} \mathbf{A}^\top +
\mathbf{W}$ (`ProbabilityTheory.kalmanTimeUpdateCov A 1 W X`, `Eq. (9)`). -/
def zeta {l : Type*} [Fintype l] [DecidableEq l] (A W X : Matrix l l ℝ) : Matrix l l ℝ :=
  ProbabilityTheory.kalmanTimeUpdateCov A 1 W X

/-- Definitional expansion of `zeta`. -/
lemma zeta_def {l : Type*} [Fintype l] [DecidableEq l] (A W X : Matrix l l ℝ) :
    zeta A W X = A * X * Aᵀ + W := by
  simp [zeta, ProbabilityTheory.kalmanTimeUpdateCov_def]

/-- For $\mathbf{W} \succ 0$ and $\mathbf{X} \succeq 0$, the time-updated covariance `zeta A W X`
is positive definite. -/
theorem zeta_posDef {l : Type*} [Fintype l] [DecidableEq l] (A : Matrix l l ℝ)
    {W X : Matrix l l ℝ} (hW : W.PosDef) (hX : X.PosSemidef) : (zeta A W X).PosDef := by
  rw [zeta_def]
  exact hW.posSemidef_add (hX.mul_mul_conjTranspose_same A)

/-- Steady-state local Kalman filter fixed-point condition (`Eqs. (2a)–(2c)`, `draft_v1.tex`
L232–249): $\bar{\mathbf{P}}$ is fixed by one local prediction step $\zeta(\bar{\mathbf{P}})$
followed by a Kalman measurement update with $(\mathbf{C}, \mathbf{V})$. -/
def DiscreteLTI.IsSteadyStateKalman {l r : Type*} [Fintype l] [DecidableEq l]
    [Fintype r] [DecidableEq r] (p : DiscreteLTI l r) : Prop :=
  ProbabilityTheory.kalmanMeasUpdateCov p.matC p.covV (zeta p.matA p.covW p.covPbar) = p.covPbar

/-- Definitional expansion of `DiscreteLTI.IsSteadyStateKalman`. -/
lemma DiscreteLTI.isSteadyStateKalman_def {l r : Type*} [Fintype l] [DecidableEq l]
    [Fintype r] [DecidableEq r] (p : DiscreteLTI l r) :
    p.IsSteadyStateKalman =
      (ProbabilityTheory.kalmanMeasUpdateCov p.matC p.covV
        (zeta p.matA p.covW p.covPbar) = p.covPbar) := by rfl

@[simp]
lemma DiscreteLTI.isSteadyStateKalman_iff {l r : Type*} [Fintype l] [DecidableEq l]
    [Fintype r] [DecidableEq r] (p : DiscreteLTI l r) :
    p.IsSteadyStateKalman ↔
      ProbabilityTheory.kalmanMeasUpdateCov p.matC p.covV
        (zeta p.matA p.covW p.covPbar) = p.covPbar := by rfl

/-- Precision-form criterion for `DiscreteLTI.IsSteadyStateKalman` when $\mathbf{C} = \mathbf{I}$,
$\bar{\mathbf{P}} \succ 0$, and $\mathbf{V}^{-1} = \bar{\mathbf{P}}^{-1} -
\zeta(\mathbf{A}, \mathbf{W}, \bar{\mathbf{P}})^{-1}$. -/
theorem DiscreteLTI.isSteadyStateKalman_of_matC_one {l : Type*} [Fintype l] [DecidableEq l]
    (p : DiscreteLTI l l) (hC : p.matC = 1) (hP : p.covPbar.PosDef)
    (hV : p.covV⁻¹ = p.covPbar⁻¹ - (zeta p.matA p.covW p.covPbar)⁻¹) :
    p.IsSteadyStateKalman := by
  rw [DiscreteLTI.isSteadyStateKalman_iff]
  have hZ : (zeta p.matA p.covW p.covPbar).PosDef :=
    zeta_posDef p.matA p.cov_w_pos_def p.cov_pbar_pos_semidef
  rw [ProbabilityTheory.kalmanMeasUpdateCov_eq_inv_precision p.matC hZ p.cov_v_pos_def,
    hC, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hV, add_sub_cancel]
  exact Matrix.nonsing_inv_nonsing_inv p.covPbar
    (p.covPbar.isUnit_iff_isUnit_det.mp hP.isUnit)

/-- Open-loop estimation error trajectory $\mathbf{e}_{k+1} = \mathbf{A}\mathbf{e}_k -
\mathbf{w}_k$ after `k` consecutive packet drops. -/
def ltiErrorStep {l Ω : Type*} [Fintype l] (A : Matrix l l ℝ) (e₀ : Ω → l → ℝ)
    (w : ℕ → Ω → l → ℝ) : ℕ → Ω → l → ℝ
  | 0 => e₀
  | k + 1 => fun ω ↦ A *ᵥ ltiErrorStep A e₀ w k ω - w k ω

private lemma memLp_ltiErrorStep {l Ω : Type*} [Fintype l] [MeasurableSpace Ω]
    {P : Measure Ω} (A : Matrix l l ℝ) {e₀ : Ω → l → ℝ} {w : ℕ → Ω → l → ℝ}
    (he₀ : ∀ i, MemLp (fun ω ↦ e₀ ω i) 2 P) (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P)
    (k : ℕ) (i : l) : MemLp (fun ω ↦ ltiErrorStep A e₀ w k ω i) 2 P := by
  induction k generalizing i with
  | zero => exact he₀ i
  | succ k ih =>
    exact (ProbabilityTheory.memLp_mulVec A ih i).sub (hw k i)

private lemma isVecUncorrelated_ltiErrorStep {l Ω : Type*} [Fintype l] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (A : Matrix l l ℝ) {e₀ : Ω → l → ℝ}
    {w : ℕ → Ω → l → ℝ} (he₀ : ∀ i, MemLp (fun ω ↦ e₀ ω i) 2 P)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P)
    (he₀w : ∀ k, ProbabilityTheory.IsVecUncorrelated P e₀ (w k))
    (hww : ∀ j k, j ≠ k → ProbabilityTheory.IsVecUncorrelated P (w j) (w k))
    {k m : ℕ} (hkm : k ≤ m) :
    ProbabilityTheory.IsVecUncorrelated P (ltiErrorStep A e₀ w k) (w m) := by
  induction k generalizing m with
  | zero => exact he₀w m
  | succ k ih =>
    have hek := memLp_ltiErrorStep A he₀ hw k
    have hAek := ProbabilityTheory.memLp_mulVec A hek
    exact ProbabilityTheory.isVecUncorrelated_sub_left hAek (hw k) (hw m)
      (ProbabilityTheory.isVecUncorrelated_mulVec_left hek (hw m)
        (ih (Nat.le_of_succ_le hkm)) A)
      (hww k m (Nat.ne_of_lt hkm))

private lemma vecCov_neg_vec {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ι → ℝ) :
    ProbabilityTheory.vecCov P (fun ω ↦ -X ω) = ProbabilityTheory.vecCov P X := by
  ext i j
  change cov[fun ω ↦ -X ω i, fun ω ↦ -X ω j; P] = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]
  rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg]

/-- Second-order error covariance recursion (`Eq. (8)`): if initial error $\mathbf{e}_0$
and noise sequence $\{\mathbf{w}_k\}$ are uncorrelated with covariances $\bar{\mathbf{P}}$ and
$\mathbf{W}$, then $\mathrm{Cov}(\mathbf{e}_k) = \zeta^k(\bar{\mathbf{P}})$. -/
theorem vecCov_ltiErrorStep_eq {l Ω : Type*} [Fintype l] [DecidableEq l] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (A W Pbar : Matrix l l ℝ)
    {e₀ : Ω → l → ℝ} {w : ℕ → Ω → l → ℝ} (he₀ : ∀ i, MemLp (fun ω ↦ e₀ ω i) 2 P)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P) (hPbar : ProbabilityTheory.vecCov P e₀ = Pbar)
    (hW : ∀ k, ProbabilityTheory.vecCov P (w k) = W)
    (he₀w : ∀ k, ProbabilityTheory.IsVecUncorrelated P e₀ (w k))
    (hww : ∀ j k, j ≠ k → ProbabilityTheory.IsVecUncorrelated P (w j) (w k)) (k : ℕ) :
    ProbabilityTheory.vecCov P (ltiErrorStep A e₀ w k) = (zeta A W)^[k] Pbar := by
  induction k with
  | zero => exact hPbar
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hek := memLp_ltiErrorStep A he₀ hw k
    have hAek := ProbabilityTheory.memLp_mulVec A hek
    have hneg : ∀ i, MemLp (fun ω ↦ -w k ω i) 2 P := fun i ↦ (hw k i).neg
    have hunc : ProbabilityTheory.IsVecUncorrelated P (fun ω ↦ A *ᵥ ltiErrorStep A e₀ w k ω)
        (fun ω ↦ -w k ω) :=
      ProbabilityTheory.isVecUncorrelated_neg_right
        (ProbabilityTheory.isVecUncorrelated_mulVec_left hek (hw k)
          (isVecUncorrelated_ltiErrorStep A he₀ hw he₀w hww (le_refl k)) A)
    have hsub : ltiErrorStep A e₀ w (k + 1) =
        fun ω ↦ (A *ᵥ ltiErrorStep A e₀ w k ω) + (-w k ω) := by
      ext ω i
      simp [ltiErrorStep, sub_eq_add_neg]
    have hadd := ProbabilityTheory.vecCov_add_of_isVecUncorrelated
      (P := P) (X := fun ω ↦ A *ᵥ ltiErrorStep A e₀ w k ω) (Y := fun ω ↦ -w k ω) hAek hneg hunc
    rw [hsub, hadd, ProbabilityTheory.vecCov_mulVec A hek, vecCov_neg_vec, ih, hW k, zeta_def]

private lemma vecMean_ltiErrorStep_zero {l Ω : Type*} [Fintype l] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (A : Matrix l l ℝ) {e₀ : Ω → l → ℝ} {w : ℕ → Ω → l → ℝ}
    (he₀ : ∀ i, MemLp (fun ω ↦ e₀ ω i) 2 P) (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P)
    (hm₀ : ProbabilityTheory.vecMean P e₀ = 0)
    (hmw : ∀ k, ProbabilityTheory.vecMean P (w k) = 0) (k : ℕ) :
    ProbabilityTheory.vecMean P (ltiErrorStep A e₀ w k) = 0 := by
  induction k with
  | zero => exact hm₀
  | succ k ih =>
    have hAek : ∀ i, Integrable (fun ω ↦ (A *ᵥ ltiErrorStep A e₀ w k ω) i) P :=
      fun i ↦ (ProbabilityTheory.memLp_mulVec A (memLp_ltiErrorStep A he₀ hw k) i).integrable
        (by norm_num)
    have hwk : ∀ i, Integrable (fun ω ↦ w k ω i) P :=
      fun i ↦ (hw k i).integrable (by norm_num)
    change ProbabilityTheory.vecMean P (fun ω ↦ A *ᵥ ltiErrorStep A e₀ w k ω - w k ω) = 0
    rw [ProbabilityTheory.vecMean_sub hAek hwk, ProbabilityTheory.vecMean_mulVec A
      (fun i ↦ (memLp_ltiErrorStep A he₀ hw k i).integrable (by norm_num)), ih, hmw k]
    simp

/-- Mean-square error trace identity (`Eq. (10)`, `Eq. (11)`): for zero-mean second-order LTI
errors and noises, $\mathbb{E}[\|\mathbf{e}_k\|_2^2] = \mathrm{Tr}(\zeta^k(\bar{\mathbf{P}}))$. -/
theorem integral_dotProduct_ltiErrorStep {l Ω : Type*} [Fintype l] [DecidableEq l]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (A W Pbar : Matrix l l ℝ)
    {e₀ : Ω → l → ℝ} {w : ℕ → Ω → l → ℝ} (he₀ : ∀ i, MemLp (fun ω ↦ e₀ ω i) 2 P)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 P) (hm₀ : ProbabilityTheory.vecMean P e₀ = 0)
    (hmw : ∀ k, ProbabilityTheory.vecMean P (w k) = 0)
    (hPbar : ProbabilityTheory.vecCov P e₀ = Pbar)
    (hW : ∀ k, ProbabilityTheory.vecCov P (w k) = W)
    (he₀w : ∀ k, ProbabilityTheory.IsVecUncorrelated P e₀ (w k))
    (hww : ∀ j k, j ≠ k → ProbabilityTheory.IsVecUncorrelated P (w j) (w k)) (k : ℕ) :
    ∫ ω, ltiErrorStep A e₀ w k ω ⬝ᵥ ltiErrorStep A e₀ w k ω ∂P =
      ((zeta A W)^[k] Pbar).trace := by
  rw [ProbabilityTheory.integral_dotProduct_self_eq_vecMean_add_trace_vecCov
      (memLp_ltiErrorStep A he₀ hw k),
    vecMean_ltiErrorStep_zero A he₀ hw hm₀ hmw k,
    vecCov_ltiErrorStep_eq A W Pbar he₀ hw hPbar hW he₀w hww k]
  simp

/-- Closed-form sum expansion of the `k`-fold iterate `(zeta A W)^[k] X`. -/
theorem zeta_iterate_eq {l : Type*} [Fintype l] [DecidableEq l]
    (A W X : Matrix l l ℝ) (k : ℕ) :
    (zeta A W)^[k] X =
      A ^ k * X * (A ^ k)ᵀ + ∑ j ∈ Finset.range k, A ^ j * W * (A ^ j)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', zeta_def, ih, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    have hmul : A * (A ^ k * X * (A ^ k)ᵀ) * Aᵀ = A ^ (k + 1) * X * (A ^ (k + 1))ᵀ := by
      rw [pow_succ' A k, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have hsum : (∑ j ∈ Finset.range k, A * (A ^ j * W * (A ^ j)ᵀ) * Aᵀ) =
        ∑ j ∈ Finset.range k, A ^ (j + 1) * W * (A ^ (j + 1))ᵀ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ' A j, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hmul, hsum, add_assoc, Finset.sum_range_succ']
    simp only [pow_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      Matrix.transpose_pow]

/-- Trace estimation error cost $c_n(i) = \mathrm{Tr}(\zeta_n^i(\bar{\mathbf{P}}_n))$
(`Eq. (10)`). -/
noncomputable def traceErr {l r : Type*} [Fintype l] (p : DiscreteLTI l r) (i : ℕ) : ℝ := by
  classical
  exact ((zeta p.matA p.covW)^[i] p.covPbar).trace

/-- Definitional formula for `traceErr` with an explicit `[DecidableEq l]` instance. -/
lemma traceErr_def {l r : Type*} [Fintype l] [DecidableEq l] (p : DiscreteLTI l r) (i : ℕ) :
    traceErr p i = ((zeta p.matA p.covW)^[i] p.covPbar).trace := by
  let _ := p.matA
  dsimp only [traceErr]
  convert rfl

/-- Sum formula for `traceErr`. -/
theorem traceErr_eq_sum {l r : Type*} [Fintype l] [DecidableEq l] (p : DiscreteLTI l r)
    (i : ℕ) :
    traceErr p i = (p.matA ^ i * p.covPbar * (p.matA ^ i)ᵀ).trace +
      ∑ j ∈ Finset.range i, (p.matA ^ j * p.covW * (p.matA ^ j)ᵀ).trace := by
  rw [traceErr_def p i, zeta_iterate_eq, Matrix.trace_add, Matrix.trace_sum]

private lemma posSemidef_trace_nonneg {l : Type*} [Fintype l] {P : Matrix l l ℝ}
    (hP : P.PosSemidef) : 0 ≤ P.trace :=
  Finset.sum_nonneg fun _ _ ↦ hP.diag_nonneg

private lemma posDef_trace_pos {l : Type*} [Fintype l] [Nonempty l] {P : Matrix l l ℝ}
    (hP : P.PosDef) : 0 < P.trace :=
  Finset.sum_pos (fun _ _ ↦ hP.diag_pos) Finset.univ_nonempty

/-- `traceErr p i` is always nonnegative. -/
theorem traceErr_nonneg {l r : Type*} [Fintype l] (p : DiscreteLTI l r) (i : ℕ) :
    0 ≤ traceErr p i := by
  classical
  rw [traceErr_eq_sum]
  refine add_nonneg ?_ (Finset.sum_nonneg fun j _ ↦ ?_)
  · exact posSemidef_trace_nonneg (p.cov_pbar_pos_semidef.mul_mul_conjTranspose_same (p.matA ^ i))
  · exact posSemidef_trace_nonneg
      (p.cov_w_pos_def.posSemidef.mul_mul_conjTranspose_same (p.matA ^ j))

/-- `traceErr p i` is strictly positive for $i \ge 1$ when `l` is nonempty. -/
theorem traceErr_pos {l r : Type*} [Fintype l] [Nonempty l] (p : DiscreteLTI l r) {i : ℕ}
    (hi : 1 ≤ i) : 0 < traceErr p i := by
  classical
  rw [traceErr_eq_sum]
  have hp : 0 ≤ (p.matA ^ i * p.covPbar * (p.matA ^ i)ᵀ).trace :=
    posSemidef_trace_nonneg (p.cov_pbar_pos_semidef.mul_mul_conjTranspose_same (p.matA ^ i))
  have hsum : p.covW.trace ≤
      ∑ j ∈ Finset.range i, (p.matA ^ j * p.covW * (p.matA ^ j)ᵀ).trace := by
    have h0mem : (0 : ℕ) ∈ Finset.range i := Finset.mem_range.mpr hi
    calc p.covW.trace
        = (p.matA ^ 0 * p.covW * (p.matA ^ 0)ᵀ).trace := by simp
      _ ≤ ∑ j ∈ Finset.range i, (p.matA ^ j * p.covW * (p.matA ^ j)ᵀ).trace :=
          Finset.single_le_sum (fun j _ ↦ posSemidef_trace_nonneg
            (p.cov_w_pos_def.posSemidef.mul_mul_conjTranspose_same (p.matA ^ j))) h0mem
  have hWpos : 0 < p.covW.trace := posDef_trace_pos p.cov_w_pos_def
  linarith

/-- `traceErr p i` is bounded below by $\mathrm{Tr}(\mathbf{W})$ for $i \ge 1$. -/
theorem trace_covW_le_traceErr {l r : Type*} [Fintype l] (p : DiscreteLTI l r) {i : ℕ}
    (hi : 1 ≤ i) : p.covW.trace ≤ traceErr p i := by
  classical
  rw [traceErr_eq_sum]
  have hp : 0 ≤ (p.matA ^ i * p.covPbar * (p.matA ^ i)ᵀ).trace :=
    posSemidef_trace_nonneg (p.cov_pbar_pos_semidef.mul_mul_conjTranspose_same (p.matA ^ i))
  have hsum : p.covW.trace ≤
      ∑ j ∈ Finset.range i, (p.matA ^ j * p.covW * (p.matA ^ j)ᵀ).trace := by
    have h0mem : (0 : ℕ) ∈ Finset.range i := Finset.mem_range.mpr hi
    calc p.covW.trace
        = (p.matA ^ 0 * p.covW * (p.matA ^ 0)ᵀ).trace := by simp
      _ ≤ ∑ j ∈ Finset.range i, (p.matA ^ j * p.covW * (p.matA ^ j)ᵀ).trace :=
          Finset.single_le_sum (fun j _ ↦ posSemidef_trace_nonneg
            (p.cov_w_pos_def.posSemidef.mul_mul_conjTranspose_same (p.matA ^ j))) h0mem
  linarith

/-- Estimation cycle cumulative cost $g_n(T) = \sum_{j=1}^T c_n(j)$ (`Eq. (28)`). -/
noncomputable def cycleCost {l r : Type*} [Fintype l] (p : DiscreteLTI l r) (T : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 T, traceErr p j

/-- Definitional unfolding of `cycleCost`. -/
lemma cycleCost_def {l r : Type*} [Fintype l] (p : DiscreteLTI l r) (T : ℕ) :
    cycleCost p T = ∑ j ∈ Finset.Icc 1 T, traceErr p j := by rfl

/-- `cycleCost p T` is nonnegative. -/
theorem cycleCost_nonneg {l r : Type*} [Fintype l] (p : DiscreteLTI l r) (T : ℕ) :
    0 ≤ cycleCost p T :=
  Finset.sum_nonneg fun j _ ↦ traceErr_nonneg p j

/-- `cycleCost p` is monotone nondecreasing in the cycle duration. -/
theorem cycleCost_mono {l r : Type*} [Fintype l] (p : DiscreteLTI l r) :
    Monotone (cycleCost p) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
    fun j _ _ ↦ traceErr_nonneg p j

/-- For $T \ge 1$, `traceErr p T ≤ cycleCost p T`. -/
theorem traceErr_le_cycleCost {l r : Type*} [Fintype l] (p : DiscreteLTI l r) {T : ℕ}
    (hT : 1 ≤ T) : traceErr p T ≤ cycleCost p T :=
  Finset.single_le_sum (fun j _ ↦ traceErr_nonneg p j) (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩)

/-- Uniform upper bound on `traceErr p i` when $\rho(\mathbf{A}) < 1$. -/
theorem traceErr_uniform_bound_of_perronRoot_lt_one {l r : Type*} [Fintype l]
    (p : DiscreteLTI l r) (hlt : perronRoot p.matA < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ, traceErr p i ≤ B := by
  classical
  have hsq_lt : perronRoot p.matA ^ 2 < 1 := by
    have hnn := perronRoot_nonneg p.matA
    nlinarith
  let ε : ℝ := (1 - perronRoot p.matA ^ 2) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let q : ℝ := perronRoot p.matA ^ 2 + ε
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by dsimp only [q, ε]; linarith
  obtain ⟨κ₁, hκ₁_pos, hPbar⟩ := trace_pow_mul_posSemidef_le p.matA p.covPbar hε_pos
  obtain ⟨κ₂, hκ₂_pos, hW⟩ := trace_pow_mul_posSemidef_le p.matA p.covW hε_pos
  refine ⟨κ₁ + κ₂ / (1 - q), by positivity, fun i ↦ ?_⟩
  rw [traceErr_eq_sum]
  have h1 : (p.matA ^ i * p.covPbar * (p.matA ^ i)ᵀ).trace ≤ κ₁ := by
    calc (p.matA ^ i * p.covPbar * (p.matA ^ i)ᵀ).trace ≤ κ₁ * q ^ i := hPbar i
      _ ≤ κ₁ * 1 := by gcongr; exact pow_le_one₀ hq_nonneg hq_lt.le
      _ = κ₁ := mul_one κ₁
  have h2 : ∑ j ∈ Finset.range i, (p.matA ^ j * p.covW * (p.matA ^ j)ᵀ).trace ≤
      κ₂ / (1 - q) := by
    calc ∑ j ∈ Finset.range i, (p.matA ^ j * p.covW * (p.matA ^ j)ᵀ).trace
        ≤ ∑ j ∈ Finset.range i, κ₂ * q ^ j := Finset.sum_le_sum fun j _ ↦ hW j
      _ = κ₂ * ∑ j ∈ Finset.range i, q ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ κ₂ * (1 / (1 - q)) := by
          gcongr
          rw [geom_sum_eq hq_lt.ne]
          have hsub : 1 - q ^ i ≤ 1 := sub_le_self 1 (pow_nonneg hq_nonneg i)
          have hdenom : 0 < 1 - q := sub_pos.mpr hq_lt
          have hneg : (q ^ i - 1) / (q - 1) = (1 - q ^ i) / (1 - q) := by
            rw [← neg_sub 1 (q ^ i), ← neg_sub 1 q, neg_div_neg_eq]
          rw [hneg]
          exact div_le_div_of_nonneg_right hsub hdenom.le
      _ = κ₂ / (1 - q) := by ring
  linarith

/-- Repaired upper bound for `Lemma 1` valid for all $\rho(\mathbf{A}) \ge 0$:
for every $\varepsilon > 0$, $c(i) < \kappa\,(\max(\rho(\mathbf{A})^2, 1) + \varepsilon)^i$
for all $i \ge 0$. -/
theorem lemma_c_upper_repaired {l r : Type*} [Fintype l] (p : DiscreteLTI l r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ i : ℕ,
      traceErr p i < κ * (max (perronRoot p.matA ^ 2) 1 + ε) ^ i := by
  classical
  let M : ℝ := max (perronRoot p.matA ^ 2) 1
  have hM_ge_one : 1 ≤ M := le_max_right _ _
  have hρ_le_M : perronRoot p.matA ^ 2 ≤ M := le_max_left _ _
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε
  obtain ⟨κ₁, hκ₁_pos, hPbar⟩ := trace_pow_mul_posSemidef_le p.matA p.covPbar hδ_pos
  obtain ⟨κ₂, hκ₂_pos, hW⟩ := trace_pow_mul_posSemidef_le p.matA p.covW hδ_pos
  let r₁ : ℝ := M + δ
  let r₂ : ℝ := M + ε
  have hr₁_gt_one : 1 < r₁ := by dsimp only [r₁]; linarith
  have hr₁_le_r₂ : r₁ ≤ r₂ := by dsimp only [r₁, r₂, δ]; linarith
  have hr₁_nonneg : 0 ≤ r₁ := by positivity
  let κ : ℝ := κ₁ + κ₂ / δ + 1
  refine ⟨κ, by positivity, fun i ↦ ?_⟩
  rw [traceErr_eq_sum]
  have hterm₁ : (p.matA ^ i * p.covPbar * (p.matA ^ i)ᵀ).trace ≤ κ₁ * r₁ ^ i := by
    calc (p.matA ^ i * p.covPbar * (p.matA ^ i)ᵀ).trace
        ≤ κ₁ * (perronRoot p.matA ^ 2 + δ) ^ i := hPbar i
      _ ≤ κ₁ * r₁ ^ i := by gcongr; dsimp [r₁]; linarith
  have hgeom : ∑ j ∈ Finset.range i, r₁ ^ j ≤ r₁ ^ i / δ := by
    rw [geom_sum_eq hr₁_gt_one.ne']
    have hnum : r₁ ^ i - 1 ≤ r₁ ^ i := sub_le_self _ zero_le_one
    have hden : δ ≤ r₁ - 1 := by dsimp [r₁]; linarith
    calc (r₁ ^ i - 1) / (r₁ - 1) ≤ r₁ ^ i / (r₁ - 1) :=
          div_le_div_of_nonneg_right hnum (sub_pos.mpr hr₁_gt_one).le
      _ ≤ r₁ ^ i / δ := by gcongr
  have hterm₂ : ∑ j ∈ Finset.range i, (p.matA ^ j * p.covW * (p.matA ^ j)ᵀ).trace ≤
      (κ₂ / δ) * r₁ ^ i := by
    calc ∑ j ∈ Finset.range i, (p.matA ^ j * p.covW * (p.matA ^ j)ᵀ).trace
        ≤ ∑ j ∈ Finset.range i, κ₂ * (perronRoot p.matA ^ 2 + δ) ^ j :=
          Finset.sum_le_sum fun j _ ↦ hW j
      _ ≤ ∑ j ∈ Finset.range i, κ₂ * r₁ ^ j := by gcongr; dsimp [r₁]; linarith
      _ = κ₂ * ∑ j ∈ Finset.range i, r₁ ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ κ₂ * (r₁ ^ i / δ) := by gcongr
      _ = (κ₂ / δ) * r₁ ^ i := by ring
  have hr₂_pow_pos : 0 < r₂ ^ i := by positivity
  calc (p.matA ^ i * p.covPbar * (p.matA ^ i)ᵀ).trace +
        ∑ j ∈ Finset.range i, (p.matA ^ j * p.covW * (p.matA ^ j)ᵀ).trace
      ≤ (κ₁ + κ₂ / δ) * r₁ ^ i := by linarith
    _ ≤ (κ₁ + κ₂ / δ) * r₂ ^ i := by gcongr
    _ < κ * r₂ ^ i := by
        have : κ * r₂ ^ i = (κ₁ + κ₂ / δ) * r₂ ^ i + r₂ ^ i := by dsimp [κ]; ring
        linarith

/-- Original upper bound of `Lemma 1` holds whenever $\rho(\mathbf{A}) \ge 1$. -/
theorem lemma_c_upper_of_one_le_perronRoot {l r : Type*} [Fintype l] (p : DiscreteLTI l r)
    (hge : 1 ≤ perronRoot p.matA) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ i : ℕ, traceErr p i < κ * (perronRoot p.matA ^ 2 + ε) ^ i := by
  obtain ⟨κ, hκ, h⟩ := lemma_c_upper_repaired p hε
  have hsq : 1 ≤ perronRoot p.matA ^ 2 := by nlinarith
  refine ⟨κ, hκ, fun i ↦ ?_⟩
  simpa [max_eq_left hsq] using h i

/-- Exponential upper bound for `cycleCost` when $1 \le \rho(\mathbf{A})$. -/
theorem cycleCost_le_of_one_le_perronRoot {l r : Type*} [Fintype l] (p : DiscreteLTI l r)
    (hge : 1 ≤ perronRoot p.matA) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ T : ℕ, cycleCost p T ≤ κ * (perronRoot p.matA ^ 2 + ε) ^ T := by
  obtain ⟨κ₀, hκ₀, hbound⟩ := lemma_c_upper_of_one_le_perronRoot p hge hε
  let r : ℝ := perronRoot p.matA ^ 2 + ε
  have hr_gt_one : 1 < r := by
    have : 1 ≤ perronRoot p.matA ^ 2 := by nlinarith
    dsimp only [r]
    linarith
  refine ⟨κ₀ * r / (r - 1), by positivity, fun T ↦ ?_⟩
  rw [cycleCost_def]
  calc ∑ j ∈ Finset.Icc 1 T, traceErr p j
      ≤ ∑ j ∈ Finset.Icc 1 T, κ₀ * r ^ j := Finset.sum_le_sum fun j _ ↦ (hbound j).le
    _ ≤ ∑ j ∈ Finset.range (T + 1), κ₀ * r ^ j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ by positivity
        intro j hj
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_range.mpr (by omega)
    _ = κ₀ * ∑ j ∈ Finset.range (T + 1), r ^ j := (Finset.mul_sum _ _ _).symm
    _ = κ₀ * ((r ^ (T + 1) - 1) / (r - 1)) := by rw [geom_sum_eq hr_gt_one.ne']
    _ ≤ κ₀ * (r ^ (T + 1) / (r - 1)) := by
        gcongr
        exact sub_le_self _ zero_le_one
    _ = (κ₀ * r / (r - 1)) * r ^ T := by rw [pow_succ]; ring

/-- Lower-bound sum form of `Lemma 1`:
$c(i) \ge \eta \sum_{k=0}^{i-1} \rho(\mathbf{A})^{2k}$. -/
theorem lemma_c_lower_sum {l r : Type*} [Fintype l] [Nonempty l] (p : DiscreteLTI l r) :
    ∃ η : ℝ, 0 < η ∧ ∀ i : ℕ, η * ∑ k ∈ Finset.range i, perronRoot p.matA ^ (2 * k) ≤
      traceErr p i := by
  classical
  obtain ⟨η, hη_pos, htr⟩ := trace_pow_mul_posDef_ge p.matA p.cov_w_pos_def
  refine ⟨η, hη_pos, fun i ↦ ?_⟩
  rw [traceErr_eq_sum]
  have hp : 0 ≤ (p.matA ^ i * p.covPbar * (p.matA ^ i)ᵀ).trace :=
    posSemidef_trace_nonneg (p.cov_pbar_pos_semidef.mul_mul_conjTranspose_same (p.matA ^ i))
  calc η * ∑ k ∈ Finset.range i, perronRoot p.matA ^ (2 * k)
      = ∑ k ∈ Finset.range i, η * perronRoot p.matA ^ (2 * k) := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range i, (p.matA ^ k * p.covW * (p.matA ^ k)ᵀ).trace :=
        Finset.sum_le_sum fun k _ ↦ htr k
    _ ≤ (p.matA ^ i * p.covPbar * (p.matA ^ i)ᵀ).trace +
        ∑ k ∈ Finset.range i, (p.matA ^ k * p.covW * (p.matA ^ k)ᵀ).trace :=
        le_add_of_nonneg_left hp

/-- Lower bound of `Lemma 1`: $\exists \eta > 0$, $c(i) \ge \eta\,\rho(\mathbf{A})^{2i}$
for all $i \ge 1$. -/
theorem lemma_c_lower {l r : Type*} [Fintype l] [Nonempty l] (p : DiscreteLTI l r) :
    ∃ η : ℝ, 0 < η ∧ ∀ i : ℕ, 1 ≤ i → η * perronRoot p.matA ^ (2 * i) ≤ traceErr p i := by
  obtain ⟨η₀, hη₀_pos, hsum⟩ := lemma_c_lower_sum p
  by_cases hρ : perronRoot p.matA = 0
  · refine ⟨1, zero_lt_one, fun i hi ↦ ?_⟩
    have hpow : perronRoot p.matA ^ (2 * i) = 0 := by
      rw [hρ, zero_pow (by omega)]
    rw [hpow, mul_zero]
    exact traceErr_nonneg p i
  · have hρ_pos : 0 < perronRoot p.matA :=
      lt_of_le_of_ne (perronRoot_nonneg p.matA) (Ne.symm hρ)
    refine ⟨η₀ / perronRoot p.matA ^ 2, by positivity, fun i hi ↦ ?_⟩
    have him1 : i - 1 ∈ Finset.range i := Finset.mem_range.mpr (by omega)
    have hsingle : η₀ * perronRoot p.matA ^ (2 * (i - 1)) ≤ traceErr p i := by
      calc η₀ * perronRoot p.matA ^ (2 * (i - 1))
          ≤ η₀ * ∑ k ∈ Finset.range i, perronRoot p.matA ^ (2 * k) := by
            gcongr
            exact Finset.single_le_sum (f := fun k : ℕ ↦ perronRoot p.matA ^ (2 * k))
              (fun k _ ↦ by positivity) him1
        _ ≤ traceErr p i := hsum i
    have hpow_eq : perronRoot p.matA ^ (2 * i) =
        perronRoot p.matA ^ 2 * perronRoot p.matA ^ (2 * (i - 1)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow_eq]
    calc (η₀ / perronRoot p.matA ^ 2) * (perronRoot p.matA ^ 2 *
            perronRoot p.matA ^ (2 * (i - 1)))
        = η₀ * perronRoot p.matA ^ (2 * (i - 1)) := by field_simp [hρ_pos.ne']
      _ ≤ traceErr p i := hsingle

end LTIAndTraceError

section MarkovChannelsAndPolicies

/-- Multi-channel Markov fading model with finite state space `S` and `M` frequency channels,
covering both binary on/off channels and general multi-level hidden Markov channels. -/
@[ext]
structure MarkovFadingChannel (S : Type*) [Fintype S] [DecidableEq S] (M : ℕ) where
  /-- Markov transition probability matrix $\mathbf{M}$ across channel states. -/
  transMat : Matrix S S ℝ
  /-- Packet failure probability $d_{j, m} \in [0, 1]$ at channel state $j$ on channel $m$. -/
  dropProb : S → Fin M → ℝ
  /-- `transMat` is row-stochastic. -/
  trans_stoch : ProbabilityTheory.IsStochasticMatrix transMat
  /-- `transMat` is irreducible. -/
  trans_irr : transMat.IsIrreducible
  /-- `transMat` is aperiodic. -/
  trans_ap : transMat.IsAperiodic
  /-- Every packet dropout probability lies in $[0, 1]$. -/
  drop_mem_icc : ∀ s m, dropProb s m ∈ Set.Icc (0 : ℝ) 1

/-- Smart constructor for a binary on/off Markov fading channel (`isOn s m = true` indicates
reliable transmission on channel `m` at channel state `s`, matching `Eq. (15)`, `Eq. (1)`). -/
def MarkovFadingChannel.ofBinary {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (transMat : Matrix S S ℝ) (isOn : S → Fin M → Bool)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic) :
    MarkovFadingChannel S M where
  transMat := transMat
  dropProb := fun s m ↦ if isOn s m then 0 else 1
  trans_stoch := hStoch
  trans_irr := hIrr
  trans_ap := hAp
  drop_mem_icc := fun s m ↦ by by_cases h : isOn s m <;> simp [h]

@[simp]
lemma MarkovFadingChannel.ofBinary_transMat {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (transMat : Matrix S S ℝ) (isOn : S → Fin M → Bool)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic) :
    (MarkovFadingChannel.ofBinary transMat isOn hStoch hIrr hAp).transMat = transMat := by rfl

@[simp]
lemma MarkovFadingChannel.ofBinary_dropProb {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (transMat : Matrix S S ℝ) (isOn : S → Fin M → Bool)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic) (s : S) (m : Fin M) :
    (MarkovFadingChannel.ofBinary transMat isOn hStoch hIrr hAp).dropProb s m =
      if isOn s m then 0 else 1 := by rfl

/-- Binary-channel on-state subset $\tilde{\mathcal{S}}_m \subseteq \mathcal{S}$
(`draft_v1.tex` eq. (4)). -/
def channelOnSet {S : Type*} {M : ℕ} (isOn : S → Fin M → Bool) (m : Fin M) : Set S :=
  {s | isOn s m = true}

/-- Definitional expansion of `channelOnSet`. -/
lemma channelOnSet_def {S : Type*} {M : ℕ} (isOn : S → Fin M → Bool) (m : Fin M) :
    channelOnSet isOn m = {s | isOn s m = true} := by rfl

@[simp]
lemma mem_channelOnSet_iff {S : Type*} {M : ℕ} (isOn : S → Fin M → Bool) (m : Fin M) (s : S) :
    s ∈ channelOnSet isOn m ↔ isOn s m = true := by rfl

instance instDecidableMemChannelOnSet {S : Type*} {M : ℕ} (isOn : S → Fin M → Bool)
    (m : Fin M) (s : S) : Decidable (s ∈ channelOnSet isOn m) :=
  inferInstanceAs (Decidable (isOn s m = true))

/-- On a binary Markov channel, the dropout probability at `(s, m)` is `0` on `channelOnSet isOn m`
and `1` on its complement (`draft_v1.tex` eq. (4)). -/
theorem MarkovFadingChannel.ofBinary_dropProb_eq_indicator_compl_channelOnSet
    {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (transMat : Matrix S S ℝ) (isOn : S → Fin M → Bool)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic)
    (s : S) (m : Fin M) [Decidable (s ∈ channelOnSet isOn m)] :
    (MarkovFadingChannel.ofBinary transMat isOn hStoch hIrr hAp).dropProb s m =
      if s ∈ channelOnSet isOn m then 0 else 1 := by
  by_cases h : isOn s m <;> simp [h]

/-- A channel state `s` belongs to `channelOnSet isOn m` if and only if the binary fading channel
has zero dropout probability on channel `m` at state `s` (`draft_v1.tex` eq. (4)). -/
theorem MarkovFadingChannel.mem_channelOnSet_iff_ofBinary_dropProb_eq_zero
    {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (transMat : Matrix S S ℝ) (isOn : S → Fin M → Bool)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic)
    (s : S) (m : Fin M) :
    s ∈ channelOnSet isOn m ↔
      (MarkovFadingChannel.ofBinary transMat isOn hStoch hIrr hAp).dropProb s m = 0 := by
  by_cases h : isOn s m <;> simp [h]

/-- Next-state probability mass function for `ch.transMat` from state `s`. -/
noncomputable def MarkovFadingChannel.channelPMF {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s : S) : PMF S :=
  PMF.ofFintype (fun s' ↦ ENNReal.ofReal (ch.transMat s s')) <| by
    have hsum : ∑ s' : S, ch.transMat s s' = 1 := ch.trans_stoch.row_sum s
    have hnn : ∀ s', 0 ≤ ch.transMat s s' := ch.trans_stoch.nonneg s
    calc ∑ s' : S, ENNReal.ofReal (ch.transMat s s')
        = ENNReal.ofReal (∑ s' : S, ch.transMat s s') :=
          (ENNReal.ofReal_sum_of_nonneg fun s' _ ↦ hnn s').symm
      _ = 1 := by rw [hsum, ENNReal.ofReal_one]

@[simp]
lemma MarkovFadingChannel.channelPMF_apply {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s s' : S) :
    ch.channelPMF s s' = ENNReal.ofReal (ch.transMat s s') := by
  let _ := ch.transMat
  simp [MarkovFadingChannel.channelPMF]

/-- Markov transition kernel of the fading channel on `S`. -/
noncomputable def MarkovFadingChannel.channelKernel {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {M : ℕ}
    (ch : MarkovFadingChannel S M) : Kernel S S :=
  Kernel.ofPMF ch.channelPMF

/-- Definitional expansion of `MarkovFadingChannel.channelKernel`. -/
lemma MarkovFadingChannel.channelKernel_def {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {M : ℕ}
    (ch : MarkovFadingChannel S M) :
    ch.channelKernel = Kernel.ofPMF ch.channelPMF := by rfl

instance instIsMarkovKernelChannelKernel {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {M : ℕ}
    (ch : MarkovFadingChannel S M) : IsMarkovKernel ch.channelKernel := by
  dsimp only [MarkovFadingChannel.channelKernel]
  infer_instance

/-- Path law of the uncontrolled channel Markov chain started from `μ₀` on `(ℕ → S)`. -/
noncomputable def MarkovFadingChannel.channelLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {M : ℕ} (ch : MarkovFadingChannel S M)
    (μ₀ : PMF S) : Measure (ℕ → S) :=
  TauCeti.Probability.markovChainLaw μ₀.toMeasure ch.channelKernel

/-- Definitional expansion of `MarkovFadingChannel.channelLaw`. -/
lemma MarkovFadingChannel.channelLaw_def {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {M : ℕ} (ch : MarkovFadingChannel S M)
    (μ₀ : PMF S) :
    ch.channelLaw μ₀ = TauCeti.Probability.markovChainLaw μ₀.toMeasure ch.channelKernel := by rfl

instance instIsProbabilityMeasureChannelLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {M : ℕ} (ch : MarkovFadingChannel S M)
    (μ₀ : PMF S) : IsProbabilityMeasure (ch.channelLaw μ₀) := by
  dsimp only [MarkovFadingChannel.channelLaw]
  infer_instance

/-- Initial-time marginal of `MarkovFadingChannel.channelLaw` equals `μ₀.toMeasure`. -/
theorem MarkovFadingChannel.channelLaw_map_eval_zero {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {M : ℕ} (ch : MarkovFadingChannel S M)
    (μ₀ : PMF S) :
    (ch.channelLaw μ₀).map (fun ω ↦ ω 0) = μ₀.toMeasure := by
  have hlaw : ch.channelLaw μ₀ =
      TauCeti.Probability.markovChainLaw μ₀.toMeasure ch.channelKernel :=
    MarkovFadingChannel.channelLaw_def ch μ₀
  have hmap :
      (TauCeti.Probability.markovChainLaw μ₀.toMeasure ch.channelKernel).map
        (fun ω ↦ ω 0) = μ₀.toMeasure :=
    TauCeti.Probability.markovChainLaw_map_eval_zero μ₀.toMeasure ch.channelKernel
  calc
    (ch.channelLaw μ₀).map (fun ω ↦ ω 0)
        = (TauCeti.Probability.markovChainLaw μ₀.toMeasure ch.channelKernel).map
            (fun ω ↦ ω 0) := by rw [hlaw]
    _ = μ₀.toMeasure := hmap

/-- One-step marginal of `MarkovFadingChannel.channelLaw` started at `s₀` equals
`(ch.channelPMF s₀).toMeasure` (`draft_v1.tex` eq. (3)). -/
theorem MarkovFadingChannel.channelLaw_map_eval_one {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {M : ℕ} (ch : MarkovFadingChannel S M)
    (s₀ : S) :
    (ch.channelLaw (PMF.pure s₀)).map (fun ω ↦ ω 1) = (ch.channelPMF s₀).toMeasure := by
  have hlaw := MarkovFadingChannel.channelLaw_def ch (PMF.pure s₀)
  have hev : (fun ω : ℕ → S ↦ ω 1) = (fun x ↦ x (0 + 1)) := rfl
  have hsucc := TauCeti.Probability.markovChainLaw_map_eval_succ
    (PMF.pure s₀).toMeasure ch.channelKernel 0
  have hzero := TauCeti.Probability.markovChainLaw_map_eval_zero
    (PMF.pure s₀).toMeasure ch.channelKernel
  have hker := MarkovFadingChannel.channelKernel_def ch
  rw [hlaw, hev, hsucc, hzero, hker, ← PMF.toMeasure_bind, PMF.pure_bind]

/-- Admissible scheduling assignment at a single time slot (`Assumption 2`): each sensor
takes at most one channel (`Option (Fin M)`) and each channel carries at most one sensor. -/
@[ext]
structure AdmissibleAction (N M : ℕ) where
  /-- Channel assigned to each sensor (`none` if unscheduled). -/
  assign : Fin N → Option (Fin M)
  /-- Each channel is assigned to at most one sensor. -/
  channel_inj : ∀ n₁ n₂ m, assign n₁ = some m → assign n₂ = some m → n₁ = n₂

/-- Single-sensor admissible action assigning sensor `n` to frequency channel `m`. -/
def AdmissibleAction.single (N M : ℕ) (n : Fin N) (m : Fin M) : AdmissibleAction N M where
  assign := fun k ↦ if k = n then some m else none
  channel_inj := by
    intro n₁ n₂ m' h₁ h₂
    by_cases hn₁ : n₁ = n <;> by_cases hn₂ : n₂ = n <;> simp_all

@[simp]
lemma AdmissibleAction.single_assign_self (N M : ℕ) (n : Fin N) (m : Fin M) :
    (AdmissibleAction.single N M n m).assign n = some m := by
  simp [AdmissibleAction.single]

@[simp]
lemma AdmissibleAction.single_assign_ne (N M : ℕ) {n k : Fin N} (hk : k ≠ n) (m : Fin M) :
    (AdmissibleAction.single N M n m).assign k = none := by
  simp [AdmissibleAction.single, hk]

/-- Deterministic stationary scheduling policy $\pi(\phi(t), \mathbf{h}(t-1))$
(`Eq. (12)`). -/
abbrev Policy (N M : ℕ) (S : Type*) := (Fin N → ℕ) → S → AdmissibleAction N M

/-- Bernoulli transmission-outcome PMF for a single scheduled/unscheduled sensor at channel state
`s_cur`: `true` indicates successful packet reception and `false` indicates dropout. -/
noncomputable def sensorOutcomePMF {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (o : Option (Fin M)) : PMF Bool :=
  match o with
  | none => PMF.pure false
  | some m =>
    PMF.ofFintype
      (fun b : Bool ↦ if b then ENNReal.ofReal (1 - ch.dropProb s_cur m)
        else ENNReal.ofReal (ch.dropProb s_cur m)) <| by
      have hm := ch.drop_mem_icc s_cur m
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hm.2) hm.1]
      ring_nf
      exact ENNReal.ofReal_one

@[simp]
lemma sensorOutcomePMF_none {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) :
    sensorOutcomePMF ch s_cur none false = 1 := by
  let _ := ch.dropProb
  simp [sensorOutcomePMF]

@[simp]
lemma sensorOutcomePMF_some_false {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (m : Fin M) :
    sensorOutcomePMF ch s_cur (some m) false = ENNReal.ofReal (ch.dropProb s_cur m) := by
  let _ := ch.dropProb
  simp [sensorOutcomePMF]

@[simp]
lemma sensorOutcomePMF_some_true {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (m : Fin M) :
    sensorOutcomePMF ch s_cur (some m) true = ENNReal.ofReal (1 - ch.dropProb s_cur m) := by
  let _ := ch.dropProb
  simp [sensorOutcomePMF]

/-- Product PMF of independent conditionally distributed packet outcomes across all `N` sensors. -/
noncomputable def jointOutcomePMF {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (a : AdmissibleAction N M) : PMF (Fin N → Bool) :=
  PMF.ofFintype (fun γ ↦ ∏ n : Fin N, sensorOutcomePMF ch s_cur (a.assign n) (γ n)) <| by
    rw [← Fintype.prod_sum fun n b ↦ sensorOutcomePMF ch s_cur (a.assign n) b]
    refine Finset.prod_eq_one fun n _ ↦ ?_
    simpa [tsum_fintype] using (sensorOutcomePMF ch s_cur (a.assign n)).tsum_coe

@[simp]
lemma jointOutcomePMF_apply {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (a : AdmissibleAction N M) (γ : Fin N → Bool) :
    jointOutcomePMF ch s_cur a γ = ∏ n : Fin N, sensorOutcomePMF ch s_cur (a.assign n) (γ n) := by
  let _ := (ch.dropProb, a.assign)
  simp [jointOutcomePMF]

/-- One-step closed-loop AoI-and-channel transition PMF under policy `π`. -/
noncomputable def closedLoopStepPMF {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (st : (Fin N → ℕ) × S) :
    PMF ((Fin N → ℕ) × S) :=
  (ch.channelPMF st.2).bind fun s_cur ↦
    (jointOutcomePMF ch s_cur (π st.1 st.2)).map fun γ ↦
      (fun n ↦ if γ n then 1 else st.1 n + 1, s_cur)

lemma closedLoopStepPMF_def {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (st : (Fin N → ℕ) × S) :
    closedLoopStepPMF ch π st = (ch.channelPMF st.2).bind fun s_cur ↦
      (jointOutcomePMF ch s_cur (π st.1 st.2)).map fun γ ↦
        (fun n ↦ if γ n then 1 else st.1 n + 1, s_cur) := by rfl

/-- Closed-loop Markov kernel on `(Fin N → ℕ) × S` induced by `ch` and policy `π`. -/
@[expose] noncomputable def closedLoopKernel {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) :
    Kernel ((Fin N → ℕ) × S) ((Fin N → ℕ) × S) :=
  Kernel.ofPMF (closedLoopStepPMF ch π)

lemma closedLoopKernel_def {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} (ch : MarkovFadingChannel S M) (π : Policy N M S) :
    closedLoopKernel ch π = Kernel.ofPMF (closedLoopStepPMF ch π) := by rfl

instance instIsMarkovKernelClosedLoopKernel {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) :
    IsMarkovKernel (closedLoopKernel ch π) := by
  dsimp only [closedLoopKernel]
  infer_instance

/-- Path probability measure of the closed-loop AoI-and-channel chain started from `μ₀`
(`TauCeti.Probability.markovChainLaw`). -/
@[expose] noncomputable def closedLoopLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    Measure (ℕ → (Fin N → ℕ) × S) :=
  TauCeti.Probability.markovChainLaw μ₀.toMeasure (closedLoopKernel ch π)

lemma closedLoopLaw_def {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) :
    closedLoopLaw ch π μ₀ =
      TauCeti.Probability.markovChainLaw μ₀.toMeasure (closedLoopKernel ch π) := by rfl

instance instIsProbabilityMeasureClosedLoopLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    IsProbabilityMeasure (closedLoopLaw ch π μ₀) := by
  dsimp only [closedLoopLaw]
  infer_instance

/-- Maximum spectral radius $\rho_{\max} = \max_{n \in \mathcal{N}} \rho(\mathbf{A}_n)$. -/
noncomputable def rhoMax {N : ℕ} [NeZero N] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ Matrix.perronRoot (proc n).matA

lemma rhoMax_def {N : ℕ} [NeZero N] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) :
    rhoMax proc =
      Finset.univ.sup' Finset.univ_nonempty fun n ↦ Matrix.perronRoot (proc n).matA := by
  rfl

/-- Existence of a process achieving `rhoMax`. -/
theorem exists_perronRoot_eq_rhoMax {N : ℕ} [NeZero N] {l r : Fin N → Type*}
    [∀ n, Fintype (l n)] (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) :
    ∃ n₀ : Fin N, Matrix.perronRoot (proc n₀).matA = rhoMax proc := by
  obtain ⟨n₀, _, hn₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun n : Fin N ↦ Matrix.perronRoot (proc n).matA)
  exact ⟨n₀, hn₀.symm⟩

/-- `rhoMax` is nonnegative and dominates every individual process spectral radius. -/
theorem perronRoot_le_rhoMax {N : ℕ} [NeZero N] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (n : Fin N) :
    Matrix.perronRoot (proc n).matA ≤ rhoMax proc :=
  Finset.le_sup' (fun k : Fin N ↦ Matrix.perronRoot (proc k).matA) (Finset.mem_univ n)

/-- Expected trace error $\mathsf{E}[\mathrm{Tr}(\mathbf{P}_n(t))]$ at time `t` in `ℝ≥0∞`. -/
noncomputable def stepTraceMSE {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (traceErr p ((ω t).1 n)) ∂(closedLoopLaw ch π μ₀)

lemma stepTraceMSE_def {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N) (t : ℕ) :
    stepTraceMSE ch π μ₀ p n t =
      ∫⁻ ω, ENNReal.ofReal (traceErr p ((ω t).1 n)) ∂(closedLoopLaw ch π μ₀) := by rfl

/-- Long-term average mean-square estimation error $J_n$ (`Definition 1, Eq. (13)`). -/
noncomputable def avgMSE {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N) : ℝ≥0∞ :=
  Filter.limsup
    (fun T : ℕ ↦ (∑ t ∈ Finset.range T, stepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞))
    Filter.atTop

lemma avgMSE_def {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N) :
    avgMSE ch π μ₀ p n = Filter.limsup
      (fun T : ℕ ↦ (∑ t ∈ Finset.range T, stepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞))
      Filter.atTop := by rfl

/-- Average mean-square stability of a policy `π` from initial state distribution `μ₀`
(Definition 1, Eq. (13)). -/
def IsStableUnder {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) : Prop :=
  (∑ n : Fin N, avgMSE ch π μ₀ (proc n) n) < ⊤

lemma isStableUnder_iff {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    IsStableUnder ch proc π μ₀ ↔ (∑ n : Fin N, avgMSE ch π μ₀ (proc n) n) < ⊤ := by rfl

/-- Uniform mean-square stabilizability across all valid initial AoI and channel states
(`Definition 1`). -/
def IsStabilizable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) : Prop :=
  ∃ π : Policy N M S, ∀ (φ₀ : Fin N → ℕ) (_ : ∀ n, 1 ≤ φ₀ n) (s₀ : S),
    IsStableUnder ch proc π (PMF.pure (φ₀, s₀))

lemma isStabilizable_iff {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) :
    IsStabilizable ch proc ↔
      ∃ π : Policy N M S, ∀ (φ₀ : Fin N → ℕ) (_ : ∀ n, 1 ≤ φ₀ n) (s₀ : S),
        IsStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by rfl

/-- Stabilizability from a given initial AoI configuration `φ₀` and initial channel state `s₀`. -/
def IsStabilizableAt {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (φ₀ : Fin N → ℕ) (s₀ : S) : Prop :=
  ∃ π : Policy N M S, IsStableUnder ch proc π (PMF.pure (φ₀, s₀))

lemma isStabilizableAt_iff {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (φ₀ : Fin N → ℕ) (s₀ : S) :
    IsStabilizableAt ch proc φ₀ s₀ ↔
      ∃ π : Policy N M S, IsStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by rfl

end MarkovChannelsAndPolicies

attribute [nolint defsWithUnderscore]
  DiscreteLTI.matA DiscreteLTI.matC DiscreteLTI.covW DiscreteLTI.covV DiscreteLTI.covPbar zeta
  DiscreteLTI.IsSteadyStateKalman ltiErrorStep traceErr cycleCost MarkovFadingChannel.transMat
  MarkovFadingChannel.dropProb MarkovFadingChannel.ofBinary channelOnSet
  instDecidableMemChannelOnSet MarkovFadingChannel.channelPMF MarkovFadingChannel.channelKernel
  MarkovFadingChannel.channelLaw AdmissibleAction.assign AdmissibleAction.single Policy
  sensorOutcomePMF jointOutcomePMF closedLoopStepPMF closedLoopKernel closedLoopLaw rhoMax
  stepTraceMSE avgMSE IsStableUnder IsStabilizable IsStabilizableAt

end Papers.arxiv_2104_04181
