module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anshu Mukherjee, Vaibhav Kumar, Eduard
   Jorswieck, Björn Ottersten, Le-Nam Tran, "On the Optimality of the Stationary Solution of
   Secrecy Rate Maximization for MIMO Wiretap Channel", arXiv:2105.11415 (v1),
   https://arxiv.org/abs/2105.11415. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2105_11415.Projection

/-!
# Accelerated Projected Gradient Algorithm and Global Convergence Analysis

Formalization of Algorithm 1 (``), Section IV-A, Section IV-B
(Eqs. 28a–31), and Section V of *On the Optimality of the Stationary Solution of Secrecy Rate
Maximization for MIMO Wiretap Channel* (`arXiv:2105.11415v1`): projected gradient step,
backtracking line search with step-count bound $2 + \log_{\gamma_u}(\beta_k / \beta_{k-1})$,
adaptive momentum extrapolation, monotonic and strict objective ascent, residual error decay,
subsequence stationarity, and full-sequence convergence to the unique KKT / global optimal
covariance matrix when $\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not
negative semidefinite.

## Main declarations

* **Projected gradient step & backtracking line search (Eqs. 28a–30)**:
  `projGradStep`, `projGradStep_variational`, `projGradStep_isMinOn_surrogate_loss`,
  `le_quadSurrogate_projGradStep`, `projGradStep_optsolcond`, `BacktrackCond`,
  `exists_backtrack_step`, `backtrackExpon`, `backtrackBeta`, `backtrackSteps`,
  `backtrackBeta_le_max`, `backtrack_steps_le_two_add_logb`, `backtrackSteps_le_two_add_logb`.
* **Algorithm 1 state machine and ascent (Algorithm 1 & Eq. 31)**:
  `AGPConfig`, `AGPState`, `agpInitState`, `agpStep`, `agpStateSeq`, `agpIterateSeq`,
  `IsValidAGPState`, `agpStateSeq_beta_le`, `agpStateSeq_backtrackBeta_le`,
  `backtrackSteps_agpStateSeq_le`, `secrecyRate_agpIterateSeq_step_le`,
  `monotone_secrecyRate_agpIterateSeq`, `strict_ascent_secrecyRate_agpIterateSeq`,
  `strict_ascent_secrecyRate_agpIterateSeq_of_ne`, `residualError`,
  `antitone_residualError_agpIterateSeq`.
* **Convergence to stationarity and global optimality (Section IV-B & Section V)**:
  `exists_tendsto_secrecyRate_agpIterateSeq`, `tendsto_norm_agpIterateSeq_sub_Y`,
  `exists_stopping_criterion_agpIterateSeq`, `exists_abs_sub_stopping_criterion_agpIterateSeq`,
  `exists_convergent_subseq_agpIterateSeq`, `isStationaryPoint_of_tendsto_agpIterateSeq_subseq`,
  `exists_isKKTPoint_of_tendsto_agpIterateSeq_subseq`,
  `exists_convergent_subseq_isStationaryPoint_agpIterateSeq`,
  `tendsto_agpIterateSeq_of_not_isReverseDegradedChannel`,
  `tendsto_secrecyRate_agpIterateSeq_secrecyCapacity`,
  `tendsto_residualError_agpIterateSeq_zero`.
* **Fixed-point characterizations & concrete algorithmic witnesses**:
  `projGradStep_eq_self_iff_isStationaryPoint`, `projGradStep_eq_self_iff_exists_isKKTPoint`,
  `projGradStep_eq_self_iff_isMaxOn`, `projGradStep_eq_self_iff_secrecyRate_eq_secrecyCapacity`,
  `agpConfig_witness`, `tendsto_agpIterateSeq_nondeg`, `tendsto_agpIterateSeq_deg`.

## Source correspondence

Corresponds to `Letter_final_draft.tex`: Section IV-A (Algorithm 1,
lines 445–516), Section IV-B (Eqs. 28a–31, lines 570–611), and Section V (lines 612–636).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2105_11415

variable {Nt Nr Ne : Type*}

/-! ### 1. Section IV-A & IV-B: Projected Gradient Step and Backtracking Line Search -/

section ProjectedGradientAndBacktracking

variable [Fintype Nt] [Fintype Nr] [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne]

/-- Projected gradient step $\Pi_{\mathcal{Q}}(\mathbf{Y} + \beta^{-1}\nabla C_s(\mathbf{Y}))$. -/
noncomputable def projGradStep (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T beta : ℝ)
    (Y : Matrix Nt Nt ℂ) : Matrix Nt Nt ℂ :=
  projectFeasible P_T (Y + ((beta⁻¹ : ℝ) : ℂ) • secrecyGrad H G Y)

/-- Definitional equation for `projGradStep`. -/
theorem projGradStep_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T beta : ℝ)
    (Y : Matrix Nt Nt ℂ) : projGradStep H G P_T beta Y =
      projectFeasible P_T (Y + ((beta⁻¹ : ℝ) : ℂ) • secrecyGrad H G Y) := rfl

/-- For $P_T \ge 0$, `projGradStep H G P_T beta Y` belongs to $\mathcal{Q}(P_T)$. -/
theorem projGradStep_mem (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {P_T : ℝ} (hP : 0 ≤ P_T)
    (beta : ℝ) (Y : Matrix Nt Nt ℂ) : projGradStep H G P_T beta Y ∈ feasibleSet P_T :=
  projectFeasible_mem hP _

/-- For $P_T \ge 0$, `projGradStep H G P_T beta Y` is positive semidefinite. -/
theorem posSemidef_projGradStep (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {P_T : ℝ}
    (hP : 0 ≤ P_T) (beta : ℝ) (Y : Matrix Nt Nt ℂ) :
    (projGradStep H G P_T beta Y).PosSemidef := (projGradStep_mem H G hP beta Y).1

/-- For PSD $Y$, $Y + \beta^{-1}\nabla C_s(Y)$ is Hermitian. -/
theorem isHermitian_add_inv_smul_secrecyGrad (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {Y : Matrix Nt Nt ℂ} (hY : Y.PosSemidef) (beta : ℝ) :
    (Y + ((beta⁻¹ : ℝ) : ℂ) • secrecyGrad H G Y).IsHermitian := by
  refine hY.isHermitian.add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    (isHermitian_secrecyGrad H G hY).eq]

/-- Variational inequality for `projGradStep H G P_T beta Y`. -/
theorem projGradStep_variational (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {P_T beta : ℝ}
    (hP : 0 ≤ P_T) (hbeta : 0 < beta) {Y : Matrix Nt Nt ℂ} (hY : Y.PosSemidef)
    {U : Matrix Nt Nt ℂ} (hU : U ∈ feasibleSet P_T) :
    ((secrecyGrad H G Y * (U - projGradStep H G P_T beta Y)).trace).re ≤ beta *
        (((projGradStep H G P_T beta Y - Y) *
          (U - projGradStep H G P_T beta Y)).trace).re := by
  let Q_next := projGradStep H G P_T beta Y
  have hvar := projectFeasible_variational hP (isHermitian_add_inv_smul_secrecyGrad H G hY beta) hU
  change ((((Y + ((beta⁻¹ : ℝ) : ℂ) • secrecyGrad H G Y) - Q_next) * (U - Q_next)).trace).re ≤ 0
    at hvar
  have hsplit : (Y + ((beta⁻¹ : ℝ) : ℂ) • secrecyGrad H G Y) - Q_next =
      ((beta⁻¹ : ℝ) : ℂ) • secrecyGrad H G Y - (Q_next - Y) := by abel
  rw [hsplit, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    sub_nonpos] at hvar
  have hmul := mul_le_mul_of_nonneg_left hvar hbeta.le
  rwa [← mul_assoc, mul_inv_cancel₀ hbeta.ne', one_mul] at hmul

/-- Equivalence between the projected gradient step and quadratic surrogate loss minimization. -/
theorem projGradStep_isMinOn_surrogate_loss (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {P_T beta : ℝ} (hP : 0 ≤ P_T) (hbeta : 0 < beta) {Y : Matrix Nt Nt ℂ} (hY : Y.PosSemidef)
    {U : Matrix Nt Nt ℂ} (hU : U ∈ feasibleSet P_T) :
    (beta / 2) * ‖projGradStep H G P_T beta Y - Y‖ ^ 2 -
        ((secrecyGrad H G Y * (projGradStep H G P_T beta Y - Y)).trace).re ≤
      (beta / 2) * ‖U - Y‖ ^ 2 - ((secrecyGrad H G Y * (U - Y)).trace).re := by
  let Q_next := projGradStep H G P_T beta Y
  have hQ_herm : Q_next.IsHermitian := (posSemidef_projGradStep H G hP beta Y).isHermitian
  have h3 := IsHermitian.frobenius_three_point_identity hU.1.isHermitian hY.isHermitian hQ_herm
  have hvar : ((secrecyGrad H G Y * (U - Q_next)).trace).re ≤
      beta * (((Q_next - Y) * (U - Q_next)).trace).re := projGradStep_variational H G hP hbeta hY hU
  have hneg : (((Y - Q_next) * (U - Q_next)).trace).re =
      -(((Q_next - Y) * (U - Q_next)).trace).re := by
    have hsub : Y - Q_next = -(Q_next - Y) := by abel
    rw [hsub, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  rw [hneg] at h3
  have htr : ((secrecyGrad H G Y * (U - Y)).trace).re -
      ((secrecyGrad H G Y * (Q_next - Y)).trace).re =
      ((secrecyGrad H G Y * (U - Q_next)).trace).re := by
    have hsub : (U - Y) - (Q_next - Y) = U - Q_next := by abel
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, hsub]
  have hsq : 0 ≤ (beta / 2) * ‖U - Q_next‖ ^ 2 :=
    mul_nonneg (div_nonneg hbeta.le zero_le_two) (sq_nonneg _)
  change (beta / 2) * ‖Q_next - Y‖ ^ 2 - ((secrecyGrad H G Y * (Q_next - Y)).trace).re ≤
    (beta / 2) * ‖U - Y‖ ^ 2 - ((secrecyGrad H G Y * (U - Y)).trace).re
  nlinarith

/-- `projGradStep H G P_T beta Y` maximizes $U \mapsto \mu_\beta(Y; U)$ over $\mathcal{Q}(P_T)$. -/
theorem le_quadSurrogate_projGradStep (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {P_T beta : ℝ} (hP : 0 ≤ P_T) (hbeta : 0 < beta) {Y : Matrix Nt Nt ℂ} (hY : Y.PosSemidef)
    {U : Matrix Nt Nt ℂ} (hU : U ∈ feasibleSet P_T) :
    quadSurrogate H G beta Y U ≤ quadSurrogate H G beta Y (projGradStep H G P_T beta Y) := by
  have hmin := projGradStep_isMinOn_surrogate_loss H G hP hbeta hY hU
  simp only [quadSurrogate_def]; linarith

/-- Gradient inner-product lower bound at the projected gradient iterate. -/
theorem beta_mul_norm_sq_le_trace_secrecyGrad_projGradStep (H : Matrix Nr Nt ℂ)
    (G : Matrix Ne Nt ℂ) {P_T beta : ℝ} (hP : 0 ≤ P_T) (hbeta : 0 < beta)
    {Y : Matrix Nt Nt ℂ} (hY : Y ∈ feasibleSet P_T) : beta * ‖projGradStep H G P_T beta Y - Y‖ ^ 2 ≤
      ((secrecyGrad H G Y * (projGradStep H G P_T beta Y - Y)).trace).re := by
  let Q_next := projGradStep H G P_T beta Y
  have hvar := projGradStep_variational H G hP hbeta hY.1 hY
  have hdiff_herm : (Q_next - Y).IsHermitian :=
    (posSemidef_projGradStep H G hP beta Y).isHermitian.sub hY.1.isHermitian
  have hnorm_sq : ‖Q_next - Y‖ ^ 2 = (((Q_next - Y) * (Q_next - Y)).trace).re := by
    rw [frobenius_norm_sq_eq_trace_re, hdiff_herm.eq]
  have hsub : Y - Q_next = -(Q_next - Y) := by abel
  rw [hsub, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, Matrix.mul_neg, Matrix.trace_neg,
    Complex.neg_re, ← hnorm_sq] at hvar
  linarith

/-- Optimality condition inequality for the projected gradient step. -/
theorem projGradStep_optsolcond (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {P_T beta : ℝ}
    (hP : 0 ≤ P_T) (hbeta : 0 < beta) {Y : Matrix Nt Nt ℂ} (hY : Y ∈ feasibleSet P_T) :
    (beta / 2) * ‖projGradStep H G P_T beta Y - Y‖ ^ 2 -
        ((secrecyGrad H G Y * (projGradStep H G P_T beta Y - Y)).trace).re ≤
      -(beta / 2) * ‖projGradStep H G P_T beta Y - Y‖ ^ 2 ∧
    (beta / 2) * ‖projGradStep H G P_T beta Y - Y‖ ^ 2 -
        ((secrecyGrad H G Y * (projGradStep H G P_T beta Y - Y)).trace).re ≤ 0 := by
  have h1 := beta_mul_norm_sq_le_trace_secrecyGrad_projGradStep H G hP hbeta hY
  have h2 : 0 ≤ (beta / 2) * ‖projGradStep H G P_T beta Y - Y‖ ^ 2 :=
    mul_nonneg (div_nonneg hbeta.le zero_le_two) (sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- Quadratic surrogate lower bound at the projected gradient iterate. -/
theorem secrecyRate_add_sq_le_quadSurrogate_projGradStep (H : Matrix Nr Nt ℂ)
    (G : Matrix Ne Nt ℂ) {P_T beta : ℝ} (hP : 0 ≤ P_T) (hbeta : 0 < beta)
    {Y : Matrix Nt Nt ℂ} (hY : Y ∈ feasibleSet P_T) :
    secrecyRate H G Y + (beta / 2) * ‖projGradStep H G P_T beta Y - Y‖ ^ 2 ≤
      quadSurrogate H G beta Y (projGradStep H G P_T beta Y) := by
  have h1 := (projGradStep_optsolcond H G hP hbeta hY).1; simp only [quadSurrogate_def]; linarith

/-- Backtracking acceptance condition $\mu_\beta(Y; Q_+) \le C_s(Q_+)$. -/
def BacktrackCond (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T beta : ℝ)
    (Y : Matrix Nt Nt ℂ) : Prop :=
  quadSurrogate H G beta Y (projGradStep H G P_T beta Y) ≤
    secrecyRate H G (projGradStep H G P_T beta Y)

/-- Definitional equation for `BacktrackCond`. -/
theorem backtrackCond_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T beta : ℝ)
    (Y : Matrix Nt Nt ℂ) : BacktrackCond H G P_T beta Y =
      (quadSurrogate H G beta Y (projGradStep H G P_T beta Y) ≤
        secrecyRate H G (projGradStep H G P_T beta Y)) := rfl

/-- Sufficient objective ascent bound under the backtracking acceptance condition. -/
theorem secrecyRate_add_sq_le_of_backtrackCond (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {P_T beta : ℝ} (hP : 0 ≤ P_T) (hbeta : 0 < beta) {Y : Matrix Nt Nt ℂ}
    (hY : Y ∈ feasibleSet P_T) (hacc : BacktrackCond H G P_T beta Y) :
    secrecyRate H G Y + (beta / 2) * ‖projGradStep H G P_T beta Y - Y‖ ^ 2 ≤
      secrecyRate H G (projGradStep H G P_T beta Y) :=
  (secrecyRate_add_sq_le_quadSurrogate_projGradStep H G hP hbeta hY).trans hacc

/-- Monotonic objective ascent of the projected gradient step under `BacktrackCond`. -/
theorem secrecyRate_le_of_backtrackCond (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {P_T beta : ℝ} (hP : 0 ≤ P_T) (hbeta : 0 < beta) {Y : Matrix Nt Nt ℂ}
    (hY : Y ∈ feasibleSet P_T) (hacc : BacktrackCond H G P_T beta Y) :
    secrecyRate H G Y ≤ secrecyRate H G (projGradStep H G P_T beta Y) := by
  have h1 := secrecyRate_add_sq_le_of_backtrackCond H G hP hbeta hY hacc
  have h2 : 0 ≤ (beta / 2) * ‖projGradStep H G P_T beta Y - Y‖ ^ 2 :=
    mul_nonneg (div_nonneg hbeta.le zero_le_two) (sq_nonneg _)
  linarith

/-- Strict objective ascent when $Q_{\mathrm{next}} \ne Y$ under `BacktrackCond`. -/
theorem secrecyRate_lt_of_backtrackCond_of_ne (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {P_T beta : ℝ} (hP : 0 ≤ P_T) (hbeta : 0 < beta) {Y : Matrix Nt Nt ℂ}
    (hY : Y ∈ feasibleSet P_T) (hacc : BacktrackCond H G P_T beta Y)
    (hne : projGradStep H G P_T beta Y ≠ Y) :
    secrecyRate H G Y < secrecyRate H G (projGradStep H G P_T beta Y) := by
  have h1 := secrecyRate_add_sq_le_of_backtrackCond H G hP hbeta hY hacc
  have hpos : 0 < ‖projGradStep H G P_T beta Y - Y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h2 : 0 < (beta / 2) * ‖projGradStep H G P_T beta Y - Y‖ ^ 2 :=
    mul_pos (div_pos hbeta zero_lt_two) (sq_pos_of_pos hpos)
  linarith

/-- Whenever $\beta \ge L$, `BacktrackCond H G P_T beta Y` holds automatically. -/
theorem backtrackCond_of_lipschitz_le [DecidableEq Nt] (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {P_T beta : ℝ} (hP : 0 ≤ P_T) {Y : Matrix Nt Nt ℂ} (hY : Y ∈ feasibleSet P_T)
    (hbeta : secrecyGradLipschitz H G ≤ beta) : BacktrackCond H G P_T beta Y :=
  quadSurrogate_le_secrecyRate H G hY.1 (posSemidef_projGradStep H G hP beta Y) hbeta

private theorem one_add_mul_sub_le_pow {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    1 + (m : ℝ) * (x - 1) ≤ x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast; rw [pow_succ]; nlinarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg (x - 1))]

/-- Finite termination of the backtracking line-search repeat loop. -/
theorem exists_backtrack_step (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {P_T beta_prev gamma_u : ℝ}
    (hP : 0 ≤ P_T) {Y : Matrix Nt Nt ℂ} (hY : Y ∈ feasibleSet P_T)
    (hbeta : 0 < beta_prev) (hgamma : 1 < gamma_u) :
    ∃ m : ℕ, BacktrackCond H G P_T (gamma_u ^ m * beta_prev) Y := by
  classical
  let L := secrecyGradLipschitz H G; let m : ℕ := ⌈(L / beta_prev) / (gamma_u - 1)⌉₊
  refine ⟨m, backtrackCond_of_lipschitz_le H G hP hY ?_⟩
  have hmul : L / beta_prev ≤ (m : ℝ) * (gamma_u - 1) :=
    (div_le_iff₀ (sub_pos.mpr hgamma)).mp (Nat.le_ceil _)
  have hpow : L / beta_prev ≤ gamma_u ^ m := by linarith [one_add_mul_sub_le_pow hgamma.le m]
  exact (div_le_iff₀ hbeta).mp hpow

/-- Smallest exponent $m \in \mathbb{N}$ satisfying the backtracking condition. -/
noncomputable def backtrackExpon (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (P_T beta_prev gamma_u : ℝ) (Y : Matrix Nt Nt ℂ) : ℕ :=
  @dite ℕ (0 ≤ P_T ∧ Y ∈ feasibleSet P_T ∧ 0 < beta_prev ∧ 1 < gamma_u)
    (Classical.propDecidable _) (fun h ↦
      @Nat.find (fun m ↦ BacktrackCond H G P_T (gamma_u ^ m * beta_prev) Y)
        (Classical.decPred _) (exists_backtrack_step H G h.1 h.2.1 h.2.2.1 h.2.2.2))
    (fun _ ↦ 0)

/-- Accepted step-size parameter $\beta_{\mathrm{acc}} = \gamma_u^m \beta_{\mathrm{prev}}$. -/
noncomputable def backtrackBeta (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (P_T beta_prev gamma_u : ℝ) (Y : Matrix Nt Nt ℂ) : ℝ :=
  gamma_u ^ backtrackExpon H G P_T beta_prev gamma_u Y * beta_prev

/-- Number of inner repeat-loop evaluations $m + 1 \ge 1$ in the backtracking line search. -/
noncomputable def backtrackSteps (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (P_T beta_prev gamma_u : ℝ) (Y : Matrix Nt Nt ℂ) : ℕ :=
  backtrackExpon H G P_T beta_prev gamma_u Y + 1

/-- The accepted step size `backtrackBeta` satisfies `BacktrackCond`. -/
theorem backtrackCond_backtrackBeta (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {P_T beta_prev gamma_u : ℝ} (hP : 0 ≤ P_T) {Y : Matrix Nt Nt ℂ} (hY : Y ∈ feasibleSet P_T)
    (hbeta : 0 < beta_prev) (hgamma : 1 < gamma_u) :
    BacktrackCond H G P_T (backtrackBeta H G P_T beta_prev gamma_u Y) Y := by
  have hcond : 0 ≤ P_T ∧ Y ∈ feasibleSet P_T ∧ 0 < beta_prev ∧ 1 < gamma_u :=
    ⟨hP, hY, hbeta, hgamma⟩
  have hexp : backtrackExpon H G P_T beta_prev gamma_u Y =
      @Nat.find (fun m ↦ BacktrackCond H G P_T (gamma_u ^ m * beta_prev) Y)
        (Classical.decPred _)
        (exists_backtrack_step H G hP hY hbeta hgamma) := by
    unfold backtrackExpon; rw [dite_eq_left_of_eq_true (eq_true hcond)]
  rw [backtrackBeta, hexp]
  exact @Nat.find_spec (fun m ↦ BacktrackCond H G P_T (gamma_u ^ m * beta_prev) Y)
    (Classical.decPred _) (exists_backtrack_step H G hP hY hbeta hgamma)

/-- Lower bound and positivity of the accepted step-size parameter `backtrackBeta`. -/
theorem le_backtrackBeta (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {P_T beta_prev gamma_u : ℝ}
    (hbeta : 0 < beta_prev) (hgamma : 1 < gamma_u) (Y : Matrix Nt Nt ℂ) :
    beta_prev ≤ backtrackBeta H G P_T beta_prev gamma_u Y ∧
      0 < backtrackBeta H G P_T beta_prev gamma_u Y := by
  have hle : beta_prev ≤ gamma_u ^ backtrackExpon H G P_T beta_prev gamma_u Y * beta_prev :=
    le_mul_of_one_le_left hbeta.le (one_le_pow₀ hgamma.le)
  exact ⟨hle, hbeta.trans_le hle⟩

/-- **Upper bound on the accepted backtracking step size**:
`backtrackBeta H G P_T beta_prev gamma_u Y ≤ max beta_prev (gamma_u * secrecyGradLipschitz H G)`. -/
theorem backtrackBeta_le_max [DecidableEq Nt] (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {P_T beta_prev gamma_u : ℝ} (hP : 0 ≤ P_T) {Y : Matrix Nt Nt ℂ} (hY : Y ∈ feasibleSet P_T)
    (hbeta : 0 < beta_prev) (hgamma : 1 < gamma_u) :
    backtrackBeta H G P_T beta_prev gamma_u Y ≤
      max beta_prev (gamma_u * secrecyGradLipschitz H G) := by
  have hcond : 0 ≤ P_T ∧ Y ∈ feasibleSet P_T ∧ 0 < beta_prev ∧ 1 < gamma_u :=
    ⟨hP, hY, hbeta, hgamma⟩
  have hexp : backtrackExpon H G P_T beta_prev gamma_u Y =
      @Nat.find (fun m ↦ BacktrackCond H G P_T (gamma_u ^ m * beta_prev) Y)
        (Classical.decPred _)
        (exists_backtrack_step H G hP hY hbeta hgamma) := by
    unfold backtrackExpon; rw [dite_eq_left_of_eq_true (eq_true hcond)]
  rw [backtrackBeta, hexp]
  cases hfind : @Nat.find (fun m ↦ BacktrackCond H G P_T (gamma_u ^ m * beta_prev) Y)
      (Classical.decPred _) (exists_backtrack_step H G hP hY hbeta hgamma) with
  | zero =>
    simp only [pow_zero, one_mul]
    exact le_max_left _ _
  | succ m =>
    have hnot : ¬ BacktrackCond H G P_T (gamma_u ^ m * beta_prev) Y := by
      have hlt : m < @Nat.find (fun k ↦ BacktrackCond H G P_T (gamma_u ^ k * beta_prev) Y)
          (Classical.decPred _) (exists_backtrack_step H G hP hY hbeta hgamma) := by
        rw [hfind]; exact Nat.lt_succ_self m
      exact @Nat.find_min (fun k ↦ BacktrackCond H G P_T (gamma_u ^ k * beta_prev) Y)
        (Classical.decPred _) (exists_backtrack_step H G hP hY hbeta hgamma) m hlt
    have hlt_L : gamma_u ^ m * beta_prev < secrecyGradLipschitz H G := by
      by_contra hge
      push Not at hge
      exact hnot (backtrackCond_of_lipschitz_le H G hP hY hge)
    have hgamma_pos : 0 < gamma_u := zero_lt_one.trans hgamma
    have hmul_le : gamma_u ^ (m + 1) * beta_prev ≤ gamma_u * secrecyGradLipschitz H G := by
      have hpow : gamma_u ^ (m + 1) * beta_prev = gamma_u * (gamma_u ^ m * beta_prev) := by
        rw [pow_succ]; ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_left hlt_L.le hgamma_pos.le
    exact hmul_le.trans (le_max_right _ _)

/-- Backtracking line-search step count bound $2 + \log_{\gamma_u}(\beta_k / \beta_{k-1})$. -/
theorem backtrack_steps_le_two_add_logb {beta_prev gamma_u L_0 : ℝ} (hbeta : 0 < beta_prev)
    (hgamma : 1 < gamma_u) (e : ℕ) :
    let beta_acc := gamma_u ^ e * beta_prev; let beta_next := max L_0 (beta_acc / gamma_u)
    ((e + 1 : ℕ) : ℝ) ≤ 2 + Real.logb gamma_u (beta_next / beta_prev) := by
  intro beta_acc beta_next; have hgamma_pos : 0 < gamma_u := zero_lt_one.trans hgamma
  have hnext_ge : beta_acc / gamma_u ≤ beta_next := le_max_right L_0 _
  have hnext_pos : 0 < beta_next :=
    (div_pos (mul_pos (pow_pos hgamma_pos e) hbeta) hgamma_pos).trans_le hnext_ge
  have hpow_le : gamma_u ^ e ≤ (beta_next / beta_prev) * gamma_u := by
    have h1 : gamma_u ^ e = ((beta_acc / gamma_u) / beta_prev) * gamma_u := by
      dsimp [beta_acc]; field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hnext_ge hbeta.le) hgamma_pos.le
  have hlog_le := Real.logb_le_logb_of_le hgamma (pow_pos hgamma_pos e) hpow_le
  rw [Real.logb_pow, Real.logb_self_eq_one hgamma, mul_one,
    Real.logb_mul (div_pos hnext_pos hbeta).ne' hgamma_pos.ne',
    Real.logb_self_eq_one hgamma] at hlog_le
  push_cast; linarith

/-- Specialization of `backtrack_steps_le_two_add_logb` to `backtrackSteps` and `backtrackBeta`. -/
theorem backtrackSteps_le_two_add_logb (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (P_T : ℝ) {beta_prev gamma_u L_0 : ℝ} (hbeta : 0 < beta_prev) (hgamma : 1 < gamma_u)
    (Y : Matrix Nt Nt ℂ) :
    let beta_next := max L_0 (backtrackBeta H G P_T beta_prev gamma_u Y / gamma_u)
    (backtrackSteps H G P_T beta_prev gamma_u Y : ℝ) ≤
      2 + Real.logb gamma_u (beta_next / beta_prev) :=
  backtrack_steps_le_two_add_logb hbeta hgamma (backtrackExpon H G P_T beta_prev gamma_u Y)

end ProjectedGradientAndBacktracking

/-! ### 2. Section IV-A, IV-B & Section V: Algorithm 1, Residual Error, and Global Convergence -/

section AlgorithmAndConvergence

/-- Configuration parameters of the accelerated projected gradient algorithm. -/
structure AGPConfig where
  /-- Total transmit power constraint $P_T > 0$. -/
  P_T : ℝ
  /-- Initial step-size lower bound $L_0 > 0$. -/
  L_0 : ℝ
  /-- Momentum decay factor $\xi \in (0, 1)$. -/
  xi : ℝ
  /-- Backtracking multiplier $\gamma_u > 1$. -/
  gamma_u : ℝ
  /-- Stopping tolerance $\epsilon > 0$. -/
  eps : ℝ
  /-- Positivity of $P_T$. -/
  hP_T : 0 < P_T
  /-- Positivity of $L_0$. -/
  hL_0 : 0 < L_0
  /-- Positivity of $\xi$. -/
  hxi_pos : 0 < xi
  /-- Upper bound $\xi < 1$. -/
  hxi_lt_one : xi < 1
  /-- Strict inequality $\gamma_u > 1$. -/
  hgamma_u : 1 < gamma_u
  /-- Positivity of $\epsilon$. -/
  heps : 0 < eps

/-- Per-iteration state of the accelerated projected gradient algorithm. -/
structure AGPState (Nt : Type*) where
  /-- Current covariance matrix iterate $\mathbf{Q}_{k-1}$. -/
  Q : Matrix Nt Nt ℂ
  /-- Operating point $\mathbf{Y}_k$ for the projected gradient step. -/
  Y : Matrix Nt Nt ℂ
  /-- Step-size parameter $\beta_{k-1}$. -/
  beta : ℝ
  /-- Adaptive momentum parameter $\alpha$. -/
  alpha : ℝ

/-- Initial state of the accelerated projected gradient algorithm. -/
def agpInitState (cfg : AGPConfig) (Q_0 : Matrix Nt Nt ℂ) : AGPState Nt :=
  { Q := Q_0, Y := Q_0, beta := cfg.L_0, alpha := 1 }

/-- Definitional equation for `agpInitState`. -/
theorem agpInitState_def (cfg : AGPConfig) (Q_0 : Matrix Nt Nt ℂ) :
    agpInitState cfg Q_0 = { Q := Q_0, Y := Q_0, beta := cfg.L_0, alpha := 1 } := rfl

variable [Fintype Nt] [Fintype Nr] [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne]

/-- Single outer iteration of the accelerated projected gradient algorithm. -/
noncomputable def agpStep (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (cfg : AGPConfig)
    (st : AGPState Nt) : AGPState Nt :=
  let beta_acc := backtrackBeta H G cfg.P_T st.beta cfg.gamma_u st.Y
  let Q_k := projGradStep H G cfg.P_T beta_acc st.Y
  let beta_k := max cfg.L_0 (beta_acc / cfg.gamma_u)
  let Z_k := Q_k + ((st.alpha : ℝ) : ℂ) • (Q_k - st.Q)
  @dite (AGPState Nt) (Z_k ∈ feasibleSet cfg.P_T ∧ secrecyRate H G Q_k ≤ secrecyRate H G Z_k)
    (Classical.propDecidable _)
    (fun _ ↦ { Q := Q_k, Y := Z_k, beta := beta_k, alpha := min (st.alpha / cfg.xi) 1 })
    (fun _ ↦ { Q := Q_k, Y := Q_k, beta := beta_k, alpha := cfg.xi * st.alpha })

/-- The covariance iterate $\mathbf{Q}_k$ produced by `agpStep`. -/
@[simp, grind =]
theorem agpStep_Q (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (cfg : AGPConfig) (st : AGPState Nt) :
    (agpStep H G cfg st).Q =
      projGradStep H G cfg.P_T (backtrackBeta H G cfg.P_T st.beta cfg.gamma_u st.Y) st.Y := by
  classical
  dsimp [agpStep]; split_ifs <;> rfl

/-- The step-size parameter $\beta_k$ produced by `agpStep`. -/
@[simp, grind =] theorem agpStep_beta (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (cfg : AGPConfig)
    (st : AGPState Nt) : (agpStep H G cfg st).beta =
      max cfg.L_0 (backtrackBeta H G cfg.P_T st.beta cfg.gamma_u st.Y / cfg.gamma_u) := by
  classical
  dsimp [agpStep]; split_ifs <;> rfl

/-- State sequence $\{\mathrm{st}_k\}_{k \in \mathbb{N}}$ of the projected gradient algorithm. -/
noncomputable def agpStateSeq (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (cfg : AGPConfig)
    (Q_0 : Matrix Nt Nt ℂ) : ℕ → AGPState Nt
  | 0 => agpInitState cfg Q_0
  | k + 1 => agpStep H G cfg (agpStateSeq H G cfg Q_0 k)

/-- Covariance iterate sequence $\{Q_k\}_{k \in \mathbb{N}}$ of the projected gradient algorithm. -/
noncomputable def agpIterateSeq (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (cfg : AGPConfig)
    (Q_0 : Matrix Nt Nt ℂ) (k : ℕ) : Matrix Nt Nt ℂ := (agpStateSeq H G cfg Q_0 k).Q

/-- At $k = 0$, `agpIterateSeq H G cfg Q_0 0 = Q_0`. -/
@[simp, grind =]
theorem agpIterateSeq_zero (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (cfg : AGPConfig)
    (Q_0 : Matrix Nt Nt ℂ) : agpIterateSeq H G cfg Q_0 0 = Q_0 := rfl

/-- State validity invariant for the accelerated projected gradient algorithm. -/
def IsValidAGPState (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (cfg : AGPConfig)
    (st : AGPState Nt) : Prop :=
  st.Q ∈ feasibleSet cfg.P_T ∧ st.Y ∈ feasibleSet cfg.P_T ∧
    secrecyRate H G st.Q ≤ secrecyRate H G st.Y ∧ cfg.L_0 ≤ st.beta ∧ 0 < st.alpha ∧ st.alpha ≤ 1

/-- For $Q_0 \in \mathcal{Q}(P_T)$, `agpInitState cfg Q_0` satisfies `IsValidAGPState H G cfg`. -/
theorem isValidAGPState_agpInitState (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (cfg : AGPConfig)
    {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) :
    IsValidAGPState H G cfg (agpInitState cfg Q_0) :=
  ⟨hQ_0, hQ_0, le_rfl, le_rfl, zero_lt_one, le_rfl⟩

/-- `agpStep` preserves `IsValidAGPState` and increases $C_s$ by $(L_0/2)\|Q_k - Y_k\|_F^2$. -/
theorem isValidAGPState_agpStep (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (cfg : AGPConfig)
    {st : AGPState Nt} (hst : IsValidAGPState H G cfg st) :
    IsValidAGPState H G cfg (agpStep H G cfg st) ∧
      secrecyRate H G st.Q + (cfg.L_0 / 2) * ‖(agpStep H G cfg st).Q - st.Y‖ ^ 2 ≤
        secrecyRate H G st.Y + (cfg.L_0 / 2) * ‖(agpStep H G cfg st).Q - st.Y‖ ^ 2 ∧
      secrecyRate H G st.Y + (cfg.L_0 / 2) * ‖(agpStep H G cfg st).Q - st.Y‖ ^ 2 ≤
        secrecyRate H G (agpStep H G cfg st).Q := by
  classical
  rcases hst with ⟨_, hY, hQY_rate, hbeta_ge, halpha_pos, halpha_le⟩
  have hbeta_pos : 0 < st.beta := cfg.hL_0.trans_le hbeta_ge
  let beta_acc := backtrackBeta H G cfg.P_T st.beta cfg.gamma_u st.Y
  have hL0_le_acc : cfg.L_0 ≤ beta_acc :=
    hbeta_ge.trans (le_backtrackBeta H G hbeta_pos cfg.hgamma_u st.Y).1
  have hacc_pos : 0 < beta_acc := cfg.hL_0.trans_le hL0_le_acc
  have hcond := backtrackCond_backtrackBeta H G cfg.hP_T.le hY hbeta_pos cfg.hgamma_u
  have hascent := secrecyRate_add_sq_le_of_backtrackCond H G cfg.hP_T.le hacc_pos hY hcond
  have hL0_ascent : secrecyRate H G st.Y + (cfg.L_0 / 2) * ‖(agpStep H G cfg st).Q - st.Y‖ ^ 2 ≤
        secrecyRate H G (agpStep H G cfg st).Q := by
    rw [agpStep_Q]
    have hmul : (cfg.L_0 / 2) * ‖projGradStep H G cfg.P_T beta_acc st.Y - st.Y‖ ^ 2 ≤
        (beta_acc / 2) * ‖projGradStep H G cfg.P_T beta_acc st.Y - st.Y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL0_le_acc zero_le_two) (sq_nonneg _)
    linarith
  have hQk_mem : (agpStep H G cfg st).Q ∈ feasibleSet cfg.P_T := by
    rw [agpStep_Q]; exact projGradStep_mem H G cfg.hP_T.le beta_acc st.Y
  refine ⟨⟨hQk_mem, ?_, ?_, ?_, ?_, ?_⟩, by linarith, hL0_ascent⟩
  · dsimp [agpStep]; split_ifs with hZ; · exact hZ.1
    exact projGradStep_mem H G cfg.hP_T.le _ _
  · dsimp [agpStep]; split_ifs with hZ; · exact hZ.2
    exact le_rfl
  · rw [agpStep_beta]; exact le_max_left _ _
  · dsimp [agpStep]; split_ifs with hZ
    · exact lt_min (div_pos halpha_pos cfg.hxi_pos) zero_lt_one
    · exact mul_pos cfg.hxi_pos halpha_pos
  · dsimp [agpStep]; split_ifs with hZ; · exact min_le_right _ _
    exact (mul_le_mul_of_nonneg_right cfg.hxi_lt_one.le halpha_pos.le).trans
      (by simpa using halpha_le)

/-- Every state in `agpStateSeq H G cfg Q_0` is valid when $Q_0 \in \mathcal{Q}(P_T)$. -/
theorem isValidAGPState_agpStateSeq (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (cfg : AGPConfig)
    {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) (k : ℕ) :
    IsValidAGPState H G cfg (agpStateSeq H G cfg Q_0 k) := by
  induction k with
  | zero => exact isValidAGPState_agpInitState H G cfg hQ_0
  | succ k ih => exact (isValidAGPState_agpStep H G cfg ih).1

/-- Every covariance iterate $\mathbf{Q}_k$ belongs to $\mathcal{Q}(P_T)$. -/
theorem agpIterateSeq_mem_feasibleSet (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (cfg : AGPConfig)
    {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) (k : ℕ) :
    agpIterateSeq H G cfg Q_0 k ∈ feasibleSet cfg.P_T :=
  (isValidAGPState_agpStateSeq H G cfg hQ_0 k).1

/-- Uniform upper bound on the step-size sequence $\beta_k \le \max(L_0, L)$ along
`agpStateSeq`. -/
theorem agpStateSeq_beta_le [DecidableEq Nt] (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) (k : ℕ) :
    (agpStateSeq H G cfg Q_0 k).beta ≤ max cfg.L_0 (secrecyGradLipschitz H G) := by
  induction k with
  | zero =>
    change cfg.L_0 ≤ max cfg.L_0 (secrecyGradLipschitz H G)
    exact le_max_left _ _
  | succ k ih =>
    have hst := isValidAGPState_agpStateSeq H G cfg hQ_0 k
    have hbeta_pos : 0 < (agpStateSeq H G cfg Q_0 k).beta := cfg.hL_0.trans_le hst.2.2.2.1
    have hgamma_pos : 0 < cfg.gamma_u := zero_lt_one.trans cfg.hgamma_u
    have hacc_le := backtrackBeta_le_max H G cfg.hP_T.le hst.2.1 hbeta_pos cfg.hgamma_u
    change (agpStep H G cfg (agpStateSeq H G cfg Q_0 k)).beta ≤
      max cfg.L_0 (secrecyGradLipschitz H G)
    rw [agpStep_beta]
    refine max_le (le_max_left _ _) ?_
    refine (div_le_iff₀ hgamma_pos).mpr (hacc_le.trans (max_le ?_ ?_))
    · calc (agpStateSeq H G cfg Q_0 k).beta
          ≤ max cfg.L_0 (secrecyGradLipschitz H G) := ih
        _ ≤ max cfg.L_0 (secrecyGradLipschitz H G) * cfg.gamma_u :=
            le_mul_of_one_le_right (cfg.hL_0.le.trans (le_max_left _ _)) cfg.hgamma_u.le
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hgamma_pos.le

/-- Uniform upper bound on the accepted backtracking step sizes along `agpStateSeq`:
$\beta_{\mathrm{acc}}(k) \le \max(L_0, \gamma_u L)$. -/
theorem agpStateSeq_backtrackBeta_le [DecidableEq Nt] (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) (k : ℕ) :
    backtrackBeta H G cfg.P_T (agpStateSeq H G cfg Q_0 k).beta cfg.gamma_u
        (agpStateSeq H G cfg Q_0 k).Y ≤
      max cfg.L_0 (cfg.gamma_u * secrecyGradLipschitz H G) := by
  have hst := isValidAGPState_agpStateSeq H G cfg hQ_0 k
  have hbeta_pos : 0 < (agpStateSeq H G cfg Q_0 k).beta := cfg.hL_0.trans_le hst.2.2.2.1
  have hacc := backtrackBeta_le_max H G cfg.hP_T.le hst.2.1 hbeta_pos cfg.hgamma_u
  have hbeta_le := agpStateSeq_beta_le H G cfg hQ_0 k
  have hL_le : secrecyGradLipschitz H G ≤ cfg.gamma_u * secrecyGradLipschitz H G :=
    le_mul_of_one_le_left (secrecyGradLipschitz_nonneg H G) cfg.hgamma_u.le
  have hmax_le : max cfg.L_0 (secrecyGradLipschitz H G) ≤
      max cfg.L_0 (cfg.gamma_u * secrecyGradLipschitz H G) :=
    max_le (le_max_left _ _) (hL_le.trans (le_max_right _ _))
  exact hacc.trans (max_le (hbeta_le.trans hmax_le) (le_max_right _ _))

/-- Backtracking line-search evaluation bound at iteration $k$ of `agpStateSeq`:
`backtrackSteps ≤ 2 + Real.logb cfg.gamma_u (beta_{k+1} / beta_k)`. -/
theorem backtrackSteps_agpStateSeq_le (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (cfg : AGPConfig)
    {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) (k : ℕ) :
    (backtrackSteps H G cfg.P_T (agpStateSeq H G cfg Q_0 k).beta cfg.gamma_u
        (agpStateSeq H G cfg Q_0 k).Y : ℝ) ≤
      2 + Real.logb cfg.gamma_u
        ((agpStateSeq H G cfg Q_0 (k + 1)).beta / (agpStateSeq H G cfg Q_0 k).beta) := by
  have hst := isValidAGPState_agpStateSeq H G cfg hQ_0 k
  have hbeta_pos : 0 < (agpStateSeq H G cfg Q_0 k).beta := cfg.hL_0.trans_le hst.2.2.2.1
  simpa [agpStateSeq, agpStep_beta] using
    backtrackSteps_le_two_add_logb H G cfg.P_T (L_0 := cfg.L_0) hbeta_pos cfg.hgamma_u
      (agpStateSeq H G cfg Q_0 k).Y

/-- Quantitative per-iteration secrecy rate ascent inequality along `agpIterateSeq`. -/
theorem secrecyRate_agpIterateSeq_step_le (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) (k : ℕ) :
    secrecyRate H G (agpIterateSeq H G cfg Q_0 k) +
        (cfg.L_0 / 2) * ‖agpIterateSeq H G cfg Q_0 (k + 1) - (agpStateSeq H G cfg Q_0 k).Y‖ ^ 2 ≤
      secrecyRate H G (agpIterateSeq H G cfg Q_0 (k + 1)) := by
  obtain ⟨_, h1, h2⟩ := isValidAGPState_agpStep H G cfg (isValidAGPState_agpStateSeq H G cfg hQ_0 k)
  exact h1.trans h2

/-- Monotonic nondecreasing convergence of the secrecy rate sequence $\{C_s(\mathbf{Q}_k)\}$. -/
theorem monotone_secrecyRate_agpIterateSeq (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) :
    Monotone (fun k : ℕ ↦ secrecyRate H G (agpIterateSeq H G cfg Q_0 k)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hstep := secrecyRate_agpIterateSeq_step_le H G cfg hQ_0 k
  have hnonneg : 0 ≤ (cfg.L_0 / 2) *
        ‖agpIterateSeq H G cfg Q_0 (k + 1) - (agpStateSeq H G cfg Q_0 k).Y‖ ^ 2 :=
    mul_nonneg (div_nonneg cfg.hL_0.le zero_le_two) (sq_nonneg _)
  linarith

/-- Strict secrecy rate increase whenever $\mathbf{Q}_{k+1} \ne \mathbf{Y}_{k+1}$. -/
theorem strict_ascent_secrecyRate_agpIterateSeq (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) {k : ℕ}
    (hne : agpIterateSeq H G cfg Q_0 (k + 1) ≠ (agpStateSeq H G cfg Q_0 k).Y) :
    secrecyRate H G (agpIterateSeq H G cfg Q_0 k) <
      secrecyRate H G (agpIterateSeq H G cfg Q_0 (k + 1)) := by
  have hstep := secrecyRate_agpIterateSeq_step_le H G cfg hQ_0 k
  have hpos : 0 < ‖agpIterateSeq H G cfg Q_0 (k + 1) - (agpStateSeq H G cfg Q_0 k).Y‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsq_pos : 0 < (cfg.L_0 / 2) *
        ‖agpIterateSeq H G cfg Q_0 (k + 1) - (agpStateSeq H G cfg Q_0 k).Y‖ ^ 2 :=
    mul_pos (div_pos cfg.hL_0 zero_lt_two) (sq_pos_of_pos hpos)
  linarith

/-- Residual error $C_s(P_T) - C_s(Q)$ between the secrecy capacity and the secrecy rate. -/
noncomputable def residualError (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T : ℝ)
    (Q : Matrix Nt Nt ℂ) : ℝ := secrecyCapacity H G P_T - secrecyRate H G Q

/-- Definitional equation for `residualError`. -/
theorem residualError_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T : ℝ) (Q : Matrix Nt Nt ℂ) :
    residualError H G P_T Q = secrecyCapacity H G P_T - secrecyRate H G Q := rfl

/-- The residual error is nonnegative on $\mathcal{Q}(P_T)$. -/
theorem residualError_nonneg (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {P_T : ℝ}
    {Q : Matrix Nt Nt ℂ} (hQ : Q ∈ feasibleSet P_T) : 0 ≤ residualError H G P_T Q :=
  sub_nonneg.mpr (le_secrecyCapacity_of_mem_feasibleSet H G hQ)

/-- Monotonic nonincreasing decay of the residual error along `agpIterateSeq`. -/
theorem antitone_residualError_agpIterateSeq (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) :
    Antitone (fun k : ℕ ↦ residualError H G cfg.P_T (agpIterateSeq H G cfg Q_0 k)) :=
  fun _ _ hkl ↦ sub_le_sub_left (monotone_secrecyRate_agpIterateSeq H G cfg hQ_0 hkl) _

/-- Convergence of the secrecy rate sequence $\{C_s(\mathbf{Q}_k)\}$ to a finite limit $c^\star$. -/
theorem exists_tendsto_secrecyRate_agpIterateSeq (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) : ∃ c_star : ℝ,
      secrecyRate H G Q_0 ≤ c_star ∧
      c_star ≤ secrecyCapacity H G cfg.P_T ∧
      Filter.Tendsto (fun k : ℕ ↦ secrecyRate H G (agpIterateSeq H G cfg Q_0 k))
        Filter.atTop (nhds c_star) := by
  let f : ℕ → ℝ := fun k ↦ secrecyRate H G (agpIterateSeq H G cfg Q_0 k)
  have hmono : Monotone f := monotone_secrecyRate_agpIterateSeq H G cfg hQ_0
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨secrecyCapacity H G cfg.P_T, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact le_secrecyCapacity_of_mem_feasibleSet H G (agpIterateSeq_mem_feasibleSet H G cfg hQ_0 k)
  refine ⟨⨆ k : ℕ, f k, by simpa [f] using le_ciSup hbdd 0, ?_, tendsto_atTop_ciSup hmono hbdd⟩
  exact ciSup_le fun k ↦
    le_secrecyCapacity_of_mem_feasibleSet H G (agpIterateSeq_mem_feasibleSet H G cfg hQ_0 k)

/-- Asymptotic step-length vanishing $\|Q_{k+1} - Y_{k+1}\|_F \to 0$ as $k \to \infty$. -/
theorem tendsto_norm_agpIterateSeq_sub_Y (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) : Filter.Tendsto
      (fun k : ℕ ↦ ‖agpIterateSeq H G cfg Q_0 (k + 1) - (agpStateSeq H G cfg Q_0 k).Y‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨c_star, _, _, hlim⟩ := exists_tendsto_secrecyRate_agpIterateSeq H G cfg hQ_0
  let f : ℕ → ℝ := fun k ↦ secrecyRate H G (agpIterateSeq H G cfg Q_0 k)
  have hlim_succ : Filter.Tendsto (fun k : ℕ ↦ f (k + 1)) Filter.atTop (nhds c_star) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hlim
  have hdiff_zero : Filter.Tendsto (fun k : ℕ ↦ f (k + 1) - f k) Filter.atTop (nhds 0) := by
    simpa [sub_self] using hlim_succ.sub hlim
  have hsq_zero : Filter.Tendsto
        (fun k : ℕ ↦ ‖agpIterateSeq H G cfg Q_0 (k + 1) - (agpStateSeq H G cfg Q_0 k).Y‖ ^ 2)
        Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun k : ℕ ↦ (2 / cfg.L_0) * (f (k + 1) - f k))
        Filter.atTop (nhds 0) := by simpa using hdiff_zero.const_mul (2 / cfg.L_0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
    have hstep : f k + (cfg.L_0 / 2) *
        ‖agpIterateSeq H G cfg Q_0 (k + 1) - (agpStateSeq H G cfg Q_0 k).Y‖ ^ 2 ≤ f (k + 1) :=
      secrecyRate_agpIterateSeq_step_le H G cfg hQ_0 k
    have h1 : (cfg.L_0 / 2) *
        ‖agpIterateSeq H G cfg Q_0 (k + 1) - (agpStateSeq H G cfg Q_0 k).Y‖ ^ 2 ≤
        f (k + 1) - f k := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (div_pos zero_lt_two cfg.hL_0).le
    have hcancel : (2 / cfg.L_0) * (cfg.L_0 / 2) = 1 := by field_simp [cfg.hL_0.ne']
    rwa [← mul_assoc, hcancel, one_mul] at h2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Finite-time termination of the stopping criterion $|C_s(Q_k)| - |C_s(Q_{k-1})| \le \epsilon$. -/
theorem exists_stopping_criterion_agpIterateSeq (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) : ∃ k : ℕ, 1 ≤ k ∧
      |secrecyRate H G (agpIterateSeq H G cfg Q_0 k)| -
        |secrecyRate H G (agpIterateSeq H G cfg Q_0 (k - 1))| ≤ cfg.eps := by
  obtain ⟨c_star, _, _, hlim⟩ := exists_tendsto_secrecyRate_agpIterateSeq H G cfg hQ_0
  let f : ℕ → ℝ := fun k ↦ secrecyRate H G (agpIterateSeq H G cfg Q_0 k)
  have hlim_succ : Filter.Tendsto (fun k : ℕ ↦ f (k + 1)) Filter.atTop (nhds c_star) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hlim
  have hdiff : Filter.Tendsto (fun k : ℕ ↦ f (k + 1) - f k) Filter.atTop (nhds 0) := by
    simpa [sub_self] using hlim_succ.sub hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdiff.eventually (gt_mem_nhds cfg.heps))
  refine ⟨N + 1, Nat.succ_le_succ (Nat.zero_le N), ?_⟩
  have hle : f (N + 1) - f N ≤ cfg.eps := (hN N le_rfl).le
  have hmono : f N ≤ f (N + 1) := monotone_secrecyRate_agpIterateSeq H G cfg hQ_0 (Nat.le_succ N)
  have habs : |f (N + 1)| - |f N| ≤ f (N + 1) - f N :=
    (abs_sub_abs_le_abs_sub _ _).trans_eq (abs_of_nonneg (sub_nonneg.mpr hmono))
  simpa using habs.trans hle

/-- Finite-time termination of the absolute difference criterion
$|C_s(\mathbf{Q}_k) - C_s(\mathbf{Q}_{k-1})| \le \epsilon$. -/
theorem exists_abs_sub_stopping_criterion_agpIterateSeq (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) : ∃ k : ℕ, 1 ≤ k ∧
      |secrecyRate H G (agpIterateSeq H G cfg Q_0 k) -
        secrecyRate H G (agpIterateSeq H G cfg Q_0 (k - 1))| ≤ cfg.eps := by
  obtain ⟨c_star, _, _, hlim⟩ := exists_tendsto_secrecyRate_agpIterateSeq H G cfg hQ_0
  let f : ℕ → ℝ := fun k ↦ secrecyRate H G (agpIterateSeq H G cfg Q_0 k)
  have hlim_succ : Filter.Tendsto (fun k : ℕ ↦ f (k + 1)) Filter.atTop (nhds c_star) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hlim
  have hdiff : Filter.Tendsto (fun k : ℕ ↦ f (k + 1) - f k) Filter.atTop (nhds 0) := by
    simpa [sub_self] using hlim_succ.sub hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdiff.eventually (gt_mem_nhds cfg.heps))
  refine ⟨N + 1, Nat.succ_le_succ (Nat.zero_le N), ?_⟩
  have hle : f (N + 1) - f N ≤ cfg.eps := (hN N le_rfl).le
  have hmono : f N ≤ f (N + 1) := monotone_secrecyRate_agpIterateSeq H G cfg hQ_0 (Nat.le_succ N)
  simpa [f, abs_of_nonneg (sub_nonneg.mpr hmono)] using hle

/-- Existence of a convergent subsequence of `agpIterateSeq` in $\mathcal{Q}(P_T)$. -/
theorem exists_convergent_subseq_agpIterateSeq (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) :
    ∃ (Q_star : Matrix Nt Nt ℂ) (φ : ℕ → ℕ), Q_star ∈ feasibleSet cfg.P_T ∧ StrictMono φ ∧
      Filter.Tendsto (fun k : ℕ ↦ agpIterateSeq H G cfg Q_0 (φ k)) Filter.atTop (nhds Q_star) ∧
      Filter.Tendsto (fun k : ℕ ↦ secrecyRate H G (agpIterateSeq H G cfg Q_0 k))
        Filter.atTop (nhds (secrecyRate H G Q_star)) := by
  have : FirstCountableTopology (Matrix Nt Nt ℂ) :=
    inferInstanceAs (FirstCountableTopology (Nt → Nt → ℂ))
  obtain ⟨Q_star, hQ_star, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_feasibleSet cfg.P_T).tendsto_subseq
      (fun k ↦ agpIterateSeq_mem_feasibleSet H G cfg hQ_0 k)
  obtain ⟨c_star, _, _, hlim⟩ := exists_tendsto_secrecyRate_agpIterateSeq H G cfg hQ_0
  have hsub_rate : Filter.Tendsto (fun k : ℕ ↦ secrecyRate H G (agpIterateSeq H G cfg Q_0 (φ k)))
        Filter.atTop (nhds (secrecyRate H G Q_star)) :=
    ((continuousOn_secrecyRate_feasibleSet H G cfg.P_T).continuousWithinAt hQ_star).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Filter.Eventually.of_forall fun k ↦ agpIterateSeq_mem_feasibleSet H G cfg hQ_0 (φ k)))
  have hc_eq : c_star = secrecyRate H G Q_star :=
    tendsto_nhds_unique (hlim.comp hφ_mono.tendsto_atTop) hsub_rate
  rw [hc_eq] at hlim; exact ⟨Q_star, φ, hQ_star, hφ_mono, hφ_lim, hlim⟩

/-- **Stationarity of every limit point of `agpIterateSeq`**:
if a subsequence `agpIterateSeq H G cfg Q_0 (φ k)` converges to `Q_star`, then `Q_star` is a
first-order stationary point of the secrecy rate maximization problem on $\mathcal{Q}(P_T)$. -/
theorem isStationaryPoint_of_tendsto_agpIterateSeq_subseq (H : Matrix Nr Nt ℂ)
    (G : Matrix Ne Nt ℂ) (cfg : AGPConfig) {Q_0 Q_star : Matrix Nt Nt ℂ}
    (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Filter.Tendsto (fun k : ℕ ↦ agpIterateSeq H G cfg Q_0 (φ k)) Filter.atTop
      (nhds Q_star)) :
    IsStationaryPoint H G cfg.P_T Q_star := by
  classical
  have hQ_star : Q_star ∈ feasibleSet cfg.P_T :=
    (isClosed_feasibleSet cfg.P_T).mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun k ↦ agpIterateSeq_mem_feasibleSet H G cfg hQ_0 (φ k))
  refine ⟨hQ_star, fun U hU ↦ ?_⟩
  let m : ℕ → ℕ := fun k ↦ φ (k + 1) - 1
  have hm_succ (k : ℕ) : m k + 1 = φ (k + 1) := by
    have hge : 1 ≤ φ (k + 1) := by
      have h0 : 0 < φ (k + 1) := (Nat.zero_le (φ 0)).trans_lt (hφ (Nat.succ_pos k))
      exact h0
    exact Nat.sub_add_cancel hge
  have hm_top : Filter.Tendsto m Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hge : k + 1 ≤ φ (k + 1) := hφ.id_le (k + 1)
    dsimp only [m]
    omega
  have hQ_lim :
      Filter.Tendsto (fun k : ℕ ↦ agpIterateSeq H G cfg Q_0 (m k + 1)) Filter.atTop
        (nhds Q_star) := by
    have hshift : Filter.Tendsto (fun k : ℕ ↦ agpIterateSeq H G cfg Q_0 (φ (k + 1))) Filter.atTop
        (nhds Q_star) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr hlim
    simpa only [hm_succ] using hshift
  have hnorm_zero :
      Filter.Tendsto
        (fun k : ℕ ↦ ‖agpIterateSeq H G cfg Q_0 (m k + 1) - (agpStateSeq H G cfg Q_0 (m k)).Y‖)
        Filter.atTop (nhds 0) :=
    (tendsto_norm_agpIterateSeq_sub_Y H G cfg hQ_0).comp hm_top
  have hdiff_zero :
      Filter.Tendsto
        (fun k : ℕ ↦ agpIterateSeq H G cfg Q_0 (m k + 1) - (agpStateSeq H G cfg Q_0 (m k)).Y)
        Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  have hY_lim :
      Filter.Tendsto (fun k : ℕ ↦ (agpStateSeq H G cfg Q_0 (m k)).Y) Filter.atTop
        (nhds Q_star) := by
    have hsub : Filter.Tendsto
        (fun k : ℕ ↦ agpIterateSeq H G cfg Q_0 (m k + 1) -
          (agpIterateSeq H G cfg Q_0 (m k + 1) - (agpStateSeq H G cfg Q_0 (m k)).Y))
        Filter.atTop (nhds (Q_star - 0)) := hQ_lim.sub hdiff_zero
    simpa only [sub_sub_cancel, sub_zero] using hsub
  have hgrad_lim :
      Filter.Tendsto (fun k : ℕ ↦ secrecyGrad H G (agpStateSeq H G cfg Q_0 (m k)).Y) Filter.atTop
        (nhds (secrecyGrad H G Q_star)) := by
    refine ((continuousOn_secrecyGrad H G).continuousWithinAt hQ_star.1).tendsto.comp ?_
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hY_lim
      (Filter.Eventually.of_forall fun k ↦ (isValidAGPState_agpStateSeq H G cfg hQ_0 (m k)).2.1.1)
  have hUsub_lim :
      Filter.Tendsto (fun k : ℕ ↦ U - agpIterateSeq H G cfg Q_0 (m k + 1)) Filter.atTop
        (nhds (U - Q_star)) :=
    tendsto_const_nhds.sub hQ_lim
  have hmul_lim :
      Filter.Tendsto
        (fun k : ℕ ↦ secrecyGrad H G (agpStateSeq H G cfg Q_0 (m k)).Y *
          (U - agpIterateSeq H G cfg Q_0 (m k + 1)))
        Filter.atTop (nhds (secrecyGrad H G Q_star * (U - Q_star))) :=
    (Continuous.matrix_mul continuous_fst continuous_snd).continuousAt.tendsto.comp
      (hgrad_lim.prodMk_nhds hUsub_lim)
  have hLHS_lim :
      Filter.Tendsto
        (fun k : ℕ ↦ ((secrecyGrad H G (agpStateSeq H G cfg Q_0 (m k)).Y *
          (U - agpIterateSeq H G cfg Q_0 (m k + 1))).trace).re)
        Filter.atTop (nhds (((secrecyGrad H G Q_star * (U - Q_star)).trace).re)) :=
    (Complex.continuous_re.comp continuous_id.matrix_trace).continuousAt.tendsto.comp hmul_lim
  let beta_max : ℝ := max cfg.L_0 (cfg.gamma_u * secrecyGradLipschitz H G)
  have hRHS_lim :
      Filter.Tendsto
        (fun k : ℕ ↦ beta_max *
          ‖agpIterateSeq H G cfg Q_0 (m k + 1) - (agpStateSeq H G cfg Q_0 (m k)).Y‖ *
          ‖U - agpIterateSeq H G cfg Q_0 (m k + 1)‖)
        Filter.atTop (nhds 0) := by
    have h1 := (hnorm_zero.const_mul beta_max).mul hUsub_lim.norm
    simpa only [mul_zero, zero_mul] using h1
  refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall fun k ↦ ?_)
  let st := agpStateSeq H G cfg Q_0 (m k)
  have hst : IsValidAGPState H G cfg st := isValidAGPState_agpStateSeq H G cfg hQ_0 (m k)
  have hbeta_pos : 0 < st.beta := cfg.hL_0.trans_le hst.2.2.2.1
  let beta_acc := backtrackBeta H G cfg.P_T st.beta cfg.gamma_u st.Y
  have hacc_pos : 0 < beta_acc := (le_backtrackBeta H G hbeta_pos cfg.hgamma_u st.Y).2
  have hacc_le : beta_acc ≤ beta_max := agpStateSeq_backtrackBeta_le H G cfg hQ_0 (m k)
  have hQnext : agpIterateSeq H G cfg Q_0 (m k + 1) = projGradStep H G cfg.P_T beta_acc st.Y := by
    change (agpStep H G cfg st).Q = _
    exact agpStep_Q H G cfg st
  have hvar := projGradStep_variational H G cfg.hP_T.le hacc_pos hst.2.1.1 hU
  rw [← hQnext] at hvar
  have hQnext_mem : agpIterateSeq H G cfg Q_0 (m k + 1) ∈ feasibleSet cfg.P_T :=
    agpIterateSeq_mem_feasibleSet H G cfg hQ_0 (m k + 1)
  have hcs := IsHermitian.abs_trace_re_mul_le_frobenius_norm
    (hQnext_mem.1.isHermitian.sub hst.2.1.1.isHermitian)
    (hU.1.isHermitian.sub hQnext_mem.1.isHermitian)
  have hle_cs :
      (((agpIterateSeq H G cfg Q_0 (m k + 1) - st.Y) *
        (U - agpIterateSeq H G cfg Q_0 (m k + 1))).trace).re ≤
      ‖agpIterateSeq H G cfg Q_0 (m k + 1) - st.Y‖ *
        ‖U - agpIterateSeq H G cfg Q_0 (m k + 1)‖ :=
    (le_abs_self _).trans hcs
  calc ((secrecyGrad H G st.Y * (U - agpIterateSeq H G cfg Q_0 (m k + 1))).trace).re
      ≤ beta_acc * (((agpIterateSeq H G cfg Q_0 (m k + 1) - st.Y) *
          (U - agpIterateSeq H G cfg Q_0 (m k + 1))).trace).re := hvar
    _ ≤ beta_acc * (‖agpIterateSeq H G cfg Q_0 (m k + 1) - st.Y‖ *
          ‖U - agpIterateSeq H G cfg Q_0 (m k + 1)‖) :=
        mul_le_mul_of_nonneg_left hle_cs hacc_pos.le
    _ ≤ beta_max * (‖agpIterateSeq H G cfg Q_0 (m k + 1) - st.Y‖ *
          ‖U - agpIterateSeq H G cfg Q_0 (m k + 1)‖) :=
        mul_le_mul_of_nonneg_right hacc_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = beta_max * ‖agpIterateSeq H G cfg Q_0 (m k + 1) - st.Y‖ *
          ‖U - agpIterateSeq H G cfg Q_0 (m k + 1)‖ := by ring

/-- Every cluster point of `agpIterateSeq` is a KKT point of the secrecy rate maximization
problem on $\mathcal{Q}(P_T)$. -/
theorem exists_isKKTPoint_of_tendsto_agpIterateSeq_subseq [DecidableEq Nt] (H : Matrix Nr Nt ℂ)
    (G : Matrix Ne Nt ℂ) (cfg : AGPConfig) {Q_0 Q_star : Matrix Nt Nt ℂ}
    (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Filter.Tendsto (fun k : ℕ ↦ agpIterateSeq H G cfg Q_0 (φ k)) Filter.atTop
      (nhds Q_star)) :
    ∃ Z lam, IsKKTPoint H G cfg.P_T Q_star Z lam :=
  (isStationaryPoint_iff_exists_isKKTPoint H G cfg.hP_T Q_star).mp
    (isStationaryPoint_of_tendsto_agpIterateSeq_subseq H G cfg hQ_0 hφ hlim)

/-- **Subsequence convergence to a stationary / KKT point**:
the iterate sequence `agpIterateSeq` admits a subsequence converging to a stationary point
$\mathbf{Q}^\star \in \mathcal{Q}(P_T)$ (which is a KKT point) with
$C_s(\mathbf{Q}_k) \to C_s(\mathbf{Q}^\star)$. -/
theorem exists_convergent_subseq_isStationaryPoint_agpIterateSeq [DecidableEq Nt]
    (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ}
    (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) :
    ∃ (Q_star : Matrix Nt Nt ℂ) (φ : ℕ → ℕ),
      IsStationaryPoint H G cfg.P_T Q_star ∧
      (∃ Z lam, IsKKTPoint H G cfg.P_T Q_star Z lam) ∧
      StrictMono φ ∧
      Filter.Tendsto (fun k : ℕ ↦ agpIterateSeq H G cfg Q_0 (φ k)) Filter.atTop (nhds Q_star) ∧
      Filter.Tendsto (fun k : ℕ ↦ secrecyRate H G (agpIterateSeq H G cfg Q_0 k))
        Filter.atTop (nhds (secrecyRate H G Q_star)) := by
  obtain ⟨Q_star, φ, _, hφ, hφ_lim, hrate_lim⟩ :=
    exists_convergent_subseq_agpIterateSeq H G cfg hQ_0
  have hstat := isStationaryPoint_of_tendsto_agpIterateSeq_subseq H G cfg hQ_0 hφ hφ_lim
  exact ⟨Q_star, φ, hstat,
    (isStationaryPoint_iff_exists_isKKTPoint H G cfg.hP_T Q_star).mp hstat,
    hφ, hφ_lim, hrate_lim⟩

/-- **Global convergence of `agpIterateSeq`**:
when $\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite,
the entire iterate sequence $\{\mathbf{Q}_k\}$ produced by the accelerated projected gradient
method converges to the unique KKT / globally optimal covariance matrix
$\mathbf{Q}^\star \in \mathcal{Q}(P_T)$, achieving the secrecy capacity $C_s(P_T)$. -/
theorem tendsto_agpIterateSeq_of_not_isReverseDegradedChannel [DecidableEq Nt]
    {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} (hNotRev : ¬ IsReverseDegradedChannel H G)
    (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) :
    ∃ Q_opt : Matrix Nt Nt ℂ,
      Q_opt ∈ feasibleSet cfg.P_T ∧
      IsMaxOn (secrecyRate H G) (feasibleSet cfg.P_T) Q_opt ∧
      secrecyRate H G Q_opt = secrecyCapacity H G cfg.P_T ∧
      (∃ Z lam, IsKKTPoint H G cfg.P_T Q_opt Z lam) ∧
      Filter.Tendsto (agpIterateSeq H G cfg Q_0) Filter.atTop (nhds Q_opt) := by
  obtain ⟨Q_opt, hQ_opt_stat, hQ_opt_uniq⟩ :=
    existsUnique_isStationaryPoint_of_not_isReverseDegradedChannel hNotRev cfg.hP_T
  obtain ⟨hQ_opt_mem, hQ_opt_max⟩ :=
    (isMaxOn_iff_isStationaryPoint hNotRev cfg.hP_T Q_opt).mpr hQ_opt_stat
  have hQ_opt_cap : secrecyRate H G Q_opt = secrecyCapacity H G cfg.P_T :=
    (secrecyRate_eq_secrecyCapacity_iff_isMaxOn H G hQ_opt_mem).mpr hQ_opt_max
  have hQ_opt_kkt : ∃ Z lam, IsKKTPoint H G cfg.P_T Q_opt Z lam :=
    (isStationaryPoint_iff_exists_isKKTPoint H G cfg.hP_T Q_opt).mp hQ_opt_stat
  refine ⟨Q_opt, hQ_opt_mem, hQ_opt_max, hQ_opt_cap, hQ_opt_kkt, ?_⟩
  by_contra hnot
  rw [Filter.tendsto_def] at hnot
  push Not at hnot
  obtain ⟨U, hU_nhds, hnot_ev⟩ := hnot
  obtain ⟨V, hVU, hV_open, hQ_opt_V⟩ := mem_nhds_iff.mp hU_nhds
  have hfreq : ∃ᶠ k : ℕ in Filter.atTop, agpIterateSeq H G cfg Q_0 k ∉ V := by
    rw [Filter.frequently_iff]
    intro s hs
    by_contra hall
    push Not at hall
    apply hnot_ev
    exact Filter.mem_of_superset hs fun k hk ↦ hVU (hall k hk)
  obtain ⟨φ, hφ_mono, hφ_notV⟩ := Filter.extraction_of_frequently_atTop hfreq
  have : FirstCountableTopology (Matrix Nt Nt ℂ) :=
    inferInstanceAs (FirstCountableTopology (Nt → Nt → ℂ))
  obtain ⟨Q_lim, _, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_feasibleSet cfg.P_T).tendsto_subseq
      (fun j ↦ agpIterateSeq_mem_feasibleSet H G cfg hQ_0 (φ j))
  have hcomp_stat : IsStationaryPoint H G cfg.P_T Q_lim :=
    isStationaryPoint_of_tendsto_agpIterateSeq_subseq H G cfg hQ_0 (hφ_mono.comp hψ_mono) hψ_lim
  have hQ_lim_eq : Q_lim = Q_opt := hQ_opt_uniq Q_lim hcomp_stat
  rw [hQ_lim_eq] at hψ_lim
  obtain ⟨j, hj⟩ := (hψ_lim.eventually (hV_open.mem_nhds hQ_opt_V)).exists
  exact hφ_notV (ψ j) hj

/-- **Objective convergence to the secrecy capacity**: when
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite,
$C_s(\mathbf{Q}_k) \to C_s(P_T)$ as $k \to \infty$. -/
theorem tendsto_secrecyRate_agpIterateSeq_secrecyCapacity {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} (hNotRev : ¬ IsReverseDegradedChannel H G) (cfg : AGPConfig)
    {Q_0 : Matrix Nt Nt ℂ} (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) :
    Filter.Tendsto (fun k : ℕ ↦ secrecyRate H G (agpIterateSeq H G cfg Q_0 k))
      Filter.atTop (nhds (secrecyCapacity H G cfg.P_T)) := by
  classical
  obtain ⟨Q_opt, hQ_opt_mem, _, hQ_opt_cap, _, hlim⟩ :=
    tendsto_agpIterateSeq_of_not_isReverseDegradedChannel hNotRev cfg hQ_0
  rw [← hQ_opt_cap]
  exact ((continuousOn_secrecyRate_feasibleSet H G cfg.P_T).continuousWithinAt
      hQ_opt_mem).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Filter.Eventually.of_forall fun k ↦ agpIterateSeq_mem_feasibleSet H G cfg hQ_0 k))

/-- **Vanishing of the residual error**:
when $\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite,
the residual error $C_s(P_T) - C_s(\mathbf{Q}_k)$ converges to $0$ as $k \to \infty$. -/
theorem tendsto_residualError_agpIterateSeq_zero {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    (hNotRev : ¬ IsReverseDegradedChannel H G) (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ}
    (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) :
    Filter.Tendsto (fun k : ℕ ↦ residualError H G cfg.P_T (agpIterateSeq H G cfg Q_0 k))
      Filter.atTop (nhds 0) := by
  have hlim := tendsto_secrecyRate_agpIterateSeq_secrecyCapacity hNotRev cfg hQ_0
  simpa only [residualError_def, sub_self] using
    (tendsto_const_nhds (x := secrecyCapacity H G cfg.P_T)).sub hlim

/-! ### 3. Fixed-Point Characterizations and Strict Ascent for $\mathbf{Q}_{k+1} \ne \mathbf{Q}_k$
-/

/-- Fixed-point stationarity equivalence for the projected gradient operator. -/
theorem projGradStep_eq_self_iff_isStationaryPoint (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {P_T beta : ℝ} (hbeta : 0 < beta) {Q : Matrix Nt Nt ℂ} (hQ : Q ∈ feasibleSet P_T) :
    projGradStep H G P_T beta Q = Q ↔ IsStationaryPoint H G P_T Q := by
  have hP : 0 ≤ P_T := (PosSemidef.trace_re_nonneg hQ.1).trans hQ.2
  have hX_herm : (Q + ((beta⁻¹ : ℝ) : ℂ) • secrecyGrad H G Q).IsHermitian :=
    isHermitian_add_inv_smul_secrecyGrad H G hQ.1 beta
  have hproj_iff : projGradStep H G P_T beta Q = Q ↔
        IsFeasibleProjection P_T (Q + ((beta⁻¹ : ℝ) : ℂ) • secrecyGrad H G Q) Q := by
    refine ⟨fun h ↦ ?_, fun h ↦ (IsFeasibleProjection.eq_projectFeasible hX_herm h).symm⟩
    have hproj := isFeasibleProjection_projectFeasible hP
      (Q + ((beta⁻¹ : ℝ) : ℂ) • secrecyGrad H G Q)
    rwa [← projGradStep_def, h] at hproj
  rw [hproj_iff, isFeasibleProjection_iff_variational hX_herm, isStationaryPoint_iff,
    and_iff_right hQ, and_iff_right hQ]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · have hU' := h U hU
    rw [add_sub_cancel_left, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hU'
    have hmul := mul_le_mul_of_nonneg_left hU' hbeta.le
    rwa [← mul_assoc, mul_inv_cancel₀ hbeta.ne', one_mul, mul_zero] at hmul
  · rw [add_sub_cancel_left, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hbeta.le) (h U hU)

/-- Fixed-point KKT equivalence for the projected gradient operator. -/
theorem projGradStep_eq_self_iff_exists_isKKTPoint [DecidableEq Nt] (H : Matrix Nr Nt ℂ)
    (G : Matrix Ne Nt ℂ) {P_T beta : ℝ} (hP : 0 < P_T) (hbeta : 0 < beta) {Q : Matrix Nt Nt ℂ}
    (hQ : Q ∈ feasibleSet P_T) :
    projGradStep H G P_T beta Q = Q ↔ ∃ Z lam, IsKKTPoint H G P_T Q Z lam :=
  (projGradStep_eq_self_iff_isStationaryPoint H G hbeta hQ).trans
    (isStationaryPoint_iff_exists_isKKTPoint H G hP Q)

/-- **Global optimality of projected gradient fixed points**: when
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite,
$P_T > 0$, and $\beta > 0$, a feasible covariance matrix $\mathbf{Q} \in \mathcal{Q}(P_T)$ is a
fixed point of `projGradStep H G P_T beta` if and only if $\mathbf{Q}$ globally maximizes
`secrecyRate H G` on $\mathcal{Q}(P_T)$. -/
theorem projGradStep_eq_self_iff_isMaxOn {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    {P_T beta : ℝ} (hNotRev : ¬ IsReverseDegradedChannel H G) (hP : 0 < P_T) (hbeta : 0 < beta)
    {Q : Matrix Nt Nt ℂ} (hQ : Q ∈ feasibleSet P_T) :
    projGradStep H G P_T beta Q = Q ↔ IsMaxOn (secrecyRate H G) (feasibleSet P_T) Q := by
  rw [projGradStep_eq_self_iff_isStationaryPoint H G hbeta hQ,
    ← isMaxOn_iff_isStationaryPoint hNotRev hP Q, and_iff_right hQ]

/-- **Capacity attainment of projected gradient fixed points**: when
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite,
$P_T > 0$, and $\beta > 0$, a feasible covariance matrix $\mathbf{Q} \in \mathcal{Q}(P_T)$ is a
fixed point of `projGradStep H G P_T beta` if and only if $C_s(\mathbf{Q}) = C_s(P_T)$. -/
theorem projGradStep_eq_self_iff_secrecyRate_eq_secrecyCapacity {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} {P_T beta : ℝ} (hNotRev : ¬ IsReverseDegradedChannel H G) (hP : 0 < P_T)
    (hbeta : 0 < beta) {Q : Matrix Nt Nt ℂ} (hQ : Q ∈ feasibleSet P_T) :
    projGradStep H G P_T beta Q = Q ↔ secrecyRate H G Q = secrecyCapacity H G P_T := by
  rw [projGradStep_eq_self_iff_isMaxOn hNotRev hP hbeta hQ,
    secrecyRate_eq_secrecyCapacity_iff_isMaxOn H G hQ]

/-- **Strict ascent when $\mathbf{Q}_{k+1} \ne \mathbf{Q}_k$**:
when $\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite,
if $\mathbf{Q}_{k+1} \ne \mathbf{Q}_k$, then $C_s(\mathbf{Q}_k) < C_s(\mathbf{Q}_{k+1})$. -/
theorem strict_ascent_secrecyRate_agpIterateSeq_of_ne {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    (hNotRev : ¬ IsReverseDegradedChannel H G) (cfg : AGPConfig) {Q_0 : Matrix Nt Nt ℂ}
    (hQ_0 : Q_0 ∈ feasibleSet cfg.P_T) {k : ℕ}
    (hne : agpIterateSeq H G cfg Q_0 (k + 1) ≠ agpIterateSeq H G cfg Q_0 k) :
    secrecyRate H G (agpIterateSeq H G cfg Q_0 k) <
      secrecyRate H G (agpIterateSeq H G cfg Q_0 (k + 1)) := by
  let st := agpStateSeq H G cfg Q_0 k
  by_cases hY : agpIterateSeq H G cfg Q_0 (k + 1) ≠ st.Y
  · exact strict_ascent_secrecyRate_agpIterateSeq H G cfg hQ_0 hY
  · push Not at hY
    have hst : IsValidAGPState H G cfg st := isValidAGPState_agpStateSeq H G cfg hQ_0 k
    have hle : secrecyRate H G st.Q ≤ secrecyRate H G (agpIterateSeq H G cfg Q_0 (k + 1)) :=
      monotone_secrecyRate_agpIterateSeq H G cfg hQ_0 (Nat.le_succ k)
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    have hbeta_pos : 0 < st.beta := cfg.hL_0.trans_le hst.2.2.2.1
    let beta_acc := backtrackBeta H G cfg.P_T st.beta cfg.gamma_u st.Y
    have hacc_pos : 0 < beta_acc := (le_backtrackBeta H G hbeta_pos cfg.hgamma_u st.Y).2
    have hfix : projGradStep H G cfg.P_T beta_acc st.Y = st.Y := by
      have hQnext : agpIterateSeq H G cfg Q_0 (k + 1) = projGradStep H G cfg.P_T beta_acc st.Y := by
        change (agpStep H G cfg st).Q = _
        exact agpStep_Q H G cfg st
      exact hQnext.symm.trans hY
    have hY_cap : secrecyRate H G st.Y = secrecyCapacity H G cfg.P_T :=
      (projGradStep_eq_self_iff_secrecyRate_eq_secrecyCapacity hNotRev cfg.hP_T hacc_pos
        hst.2.1).mp hfix
    have hQ_cap : secrecyRate H G st.Q = secrecyCapacity H G cfg.P_T := by
      change secrecyRate H G (agpIterateSeq H G cfg Q_0 k) = secrecyCapacity H G cfg.P_T
      rw [heq, hY, hY_cap]
    have hY_stat : IsStationaryPoint H G cfg.P_T st.Y :=
      (isMaxOn_iff_isStationaryPoint hNotRev cfg.hP_T st.Y).mp
        ⟨hst.2.1, (secrecyRate_eq_secrecyCapacity_iff_isMaxOn H G hst.2.1).mp hY_cap⟩
    have hQ_stat : IsStationaryPoint H G cfg.P_T st.Q :=
      (isMaxOn_iff_isStationaryPoint hNotRev cfg.hP_T st.Q).mp
        ⟨hst.1, (secrecyRate_eq_secrecyCapacity_iff_isMaxOn H G hst.1).mp hQ_cap⟩
    obtain ⟨_, _, huniq⟩ :=
      existsUnique_isStationaryPoint_of_not_isReverseDegradedChannel hNotRev cfg.hP_T
    have hYQ : st.Y = st.Q := (huniq st.Y hY_stat).trans (huniq st.Q hQ_stat).symm
    exact hY.trans hYQ

/-! ### 4. Concrete Algorithmic Convergence Witnesses -/

/-- Concrete valid configuration for the accelerated projected gradient method
($P_T = 1$, $L_0 = 1$, $\xi = 1/2$, $\gamma_u = 2$, $\epsilon = 1/10$). -/
noncomputable def agpConfig_witness : AGPConfig where
  P_T := 1
  L_0 := 1
  xi := 1 / 2
  gamma_u := 2
  eps := 1 / 10
  hP_T := by norm_num
  hL_0 := by norm_num
  hxi_pos := by norm_num
  hxi_lt_one := by norm_num
  hgamma_u := by norm_num
  heps := by norm_num

/-- On the concrete $2 \times 2$ non-degraded channel `(H_nondeg, G_nondeg)` initialized at
$\mathbf{Q}_0 = \mathbf{0}$, the accelerated projected gradient iterate sequence converges globally
to the unique KKT maximizer and its residual error converges to $0$. -/
theorem tendsto_agpIterateSeq_nondeg :
    (∃ Q_opt : Matrix (Fin 2) (Fin 2) ℂ,
      IsMaxOn (secrecyRate H_nondeg G_nondeg) (feasibleSet agpConfig_witness.P_T) Q_opt ∧
      Filter.Tendsto (agpIterateSeq H_nondeg G_nondeg agpConfig_witness 0) Filter.atTop
        (nhds Q_opt)) ∧
    Filter.Tendsto
      (fun k : ℕ ↦ residualError H_nondeg G_nondeg agpConfig_witness.P_T
        (agpIterateSeq H_nondeg G_nondeg agpConfig_witness 0 k))
      Filter.atTop (nhds 0) := by
  have hQ0 : (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈ feasibleSet agpConfig_witness.P_T :=
    zero_mem_feasibleSet agpConfig_witness.hP_T.le
  obtain ⟨Q_opt, _, hmax, _, _, hlim⟩ :=
    tendsto_agpIterateSeq_of_not_isReverseDegradedChannel not_isReverseDegradedChannel_nondeg
      agpConfig_witness hQ0
  exact ⟨⟨Q_opt, hmax, hlim⟩,
    tendsto_residualError_agpIterateSeq_zero not_isReverseDegradedChannel_nondeg
      agpConfig_witness hQ0⟩

/-- On the concrete $2 \times 2$ degraded channel `(H_deg, G_deg)` initialized at
$\mathbf{Q}_0 = \mathbf{0}$, the accelerated projected gradient iterate sequence converges globally
to the unique KKT maximizer and its residual error converges to $0$. -/
theorem tendsto_agpIterateSeq_deg :
    (∃ Q_opt : Matrix (Fin 2) (Fin 2) ℂ,
      IsMaxOn (secrecyRate H_deg G_deg) (feasibleSet agpConfig_witness.P_T) Q_opt ∧
      Filter.Tendsto (agpIterateSeq H_deg G_deg agpConfig_witness 0) Filter.atTop
        (nhds Q_opt)) ∧
    Filter.Tendsto
      (fun k : ℕ ↦ residualError H_deg G_deg agpConfig_witness.P_T
        (agpIterateSeq H_deg G_deg agpConfig_witness 0 k))
      Filter.atTop (nhds 0) := by
  have hQ0 : (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈ feasibleSet agpConfig_witness.P_T :=
    zero_mem_feasibleSet agpConfig_witness.hP_T.le
  obtain ⟨Q_opt, _, hmax, _, _, hlim⟩ :=
    tendsto_agpIterateSeq_of_not_isReverseDegradedChannel not_isReverseDegradedChannel_deg
      agpConfig_witness hQ0
  exact ⟨⟨Q_opt, hmax, hlim⟩,
    tendsto_residualError_agpIterateSeq_zero not_isReverseDegradedChannel_deg
      agpConfig_witness hQ0⟩

end AlgorithmAndConvergence

end Papers.arxiv_2105_11415
