module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Youngdae Kim, Michel
   Schanen, François Pacaud, Mihai Anitescu, "A Globally Convergent Distributed Jacobi Scheme
   for Block-Structured Nonconvex Constrained Optimization Problems", arXiv:2112.09027,
   https://arxiv.org/abs/2112.09027. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09027.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Global Convergence Lemmas and Residual Bounds for Distributed Proximal Jacobi

Complete formalization of Algorithm 1 existence and Appendix A (`global_convergence.tex`):

1. **Existence of Algorithm 1 trajectories** (`BlockProblem.exists_isJacobiStep`,
   `BlockProblem.exists_isJacobiSeq`): non-vacuity of warm-started block local minimizers on
   nonempty compact sets `X_t`.
2. **Iterate increments and multiplier-slack identity** (`deltaX`, `deltaZ`, `deltaLam`,
   `BlockProblem.deltaPhi`, `BlockProblem.lam_eq_neg_theta_z_sub_tauZ_deltaZ`,
   `BlockProblem.deltaLam_eq`).
3. **Lyapunov descent and lower bound** (`BlockProblem.lyapunov_descent`,
   `BlockProblem.lyapunovSeq_ge_lowerBound`, `thirty_two_mul_lt_of_etaZ_pos`).
4. **Increment, primal residual, and dual residual bounds**
   (`BlockProblem.exists_delta_z_bound_of_etaX_nonneg`,
   `BlockProblem.exists_delta_x_delta_z_bounds`,
   `BlockProblem.exists_delta_x_delta_z_bounds_from_one`,
   `BlockProblem.primalResidual_sq_le_lyapunovSeq`,
   `BlockProblem.exists_primal_residual_bound`,
   `BlockProblem.hasFDerivAt_subproblemObj`,
   `BlockProblem.subproblem_stationarity_mem_neg_normalCone`,
   `BlockProblem.dualResidual_le_of_step`,
   `BlockProblem.exists_dual_residual_bound`).

Main-text Theorem 1, Remark 1, and Algorithm 2 (`algorithm.tex`) are proved in
`Papers.«arxiv-2112.09027».AdaptiveTuning`.

## Source correspondence

- Algorithm 1 (`\label{algo:main}`, `algorithm.tex:6-31`): `BlockProblem.exists_isJacobiStep`,
  `BlockProblem.exists_isJacobiSeq`.
- Lemma 1 (`\label{lemma:lambda_z_relation}`, `global_convergence.tex:12-17`):
  `BlockProblem.lam_eq_neg_theta_z_sub_tauZ_deltaZ`, `BlockProblem.deltaLam_eq`.
- Lemma 2 (`\label{lemma:lyapunov_descent}`, `global_convergence.tex:26-35`):
  `BlockProblem.lyapunov_descent`.
- Lemma 3 (`\label{lemma:lyapunov_lower_bound}`, `global_convergence.tex:112-117`):
  `BlockProblem.lyapunovSeq_ge_lowerBound`.
- Lemma 4 (`\label{lemma:delta_x_delta_z_bounds}`, `global_convergence.tex:150-156`):
  `BlockProblem.exists_delta_x_delta_z_bounds`,
  `BlockProblem.exists_delta_x_delta_z_bounds_from_one`.
- Proposition 1 (`\label{prop:primal_residual_bound}`, `global_convergence.tex:161-166`):
  `BlockProblem.exists_primal_residual_bound`.
- Proposition 2 (`\label{prop:dual_residual_bound}`, `global_convergence.tex:204-210`):
  `BlockProblem.exists_dual_residual_bound`.

## Formalization notes

In Lemma 4 (`global_convergence.tex:150-156`) and Proposition 2 (`global_convergence.tex:204-210`),
summing $\Delta\Phi^k = \Phi^k - \Phi^{k-1}$ over $k \in \{1, \dots, K\}$ telescopes to
$\Phi^K - \Phi^0 = -(\Phi^0 - \Phi^K)$ rather than $-(\Phi^1 - \Phi^K)$ (which vanishes at
$K = 1$; see `ErrataWitnesses.lean`). By contrast, Proposition 1 (`global_convergence.tex:161-166`)
holds literally with $\Phi^1 - \hat\Phi$ for all $K \ge 1$ via square completion in $\Phi^k$.
-/

public section

namespace Papers.arxiv_2112_09027

open Filter Set
open scoped Topology BigOperators Matrix InnerProductSpace Matrix.Norms.L2Operator Pointwise

noncomputable section

/-! ### 1. Weighted Matrix Seminorm and Existence of Algorithm 1 Trajectories -/

section ExistenceAndIncrements

variable {T : ℕ} {n : Fin T → ℕ} {m : ℕ}

/-- Identity $\|A v\|^2 = \langle v, A^\top A v\rangle$ relating the Euclidean norm of $A v$ to the
weighted seminorm $\|v\|_{A^\top A}^2$. -/
theorem norm_sq_toEuclideanLin_eq_inner_adjoint {d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin v‖ ^ 2 = ⟪v, adjointMulVec A (A.toEuclideanLin v)⟫_ℝ := by
  rw [← inner_toEuclideanLin_eq_adjointMulVec, real_inner_self_eq_norm_sq]

/-- Under nonempty compact block sets `X_t` and continuous block objectives `f_t`, every iterate
`prev` with `prev.x t ∈ X_t` admits at least one valid proximal Jacobi successor `curr` (obtained by
taking global minimizers of the block subproblems on `X_t`). -/
theorem BlockProblem.exists_isJacobiStep (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (hX : ∀ t, (P.X t).Nonempty ∧ IsCompact (P.X t))
    (hf : ∀ t, ContinuousOn (P.f t) (P.X t))
    (prev : BlockIterate T n m) (hprev : ∀ t, prev.x t ∈ P.X t) :
    ∃ curr : BlockIterate T n m, P.IsJacobiStep ρ θ τ_x τ_z prev curr := by
  have hex : ∀ t : Fin T, ∃ x_t ∈ P.X t,
      IsLocalMinOn (fun y ↦ P.blockAugLag ρ t prev.x prev.z prev.lam y +
        (τ_x / 2) * ‖(P.A t).toEuclideanLin (y - prev.x t)‖ ^ 2) (P.X t) x_t ∧
      P.blockAugLag ρ t prev.x prev.z prev.lam x_t +
        (τ_x / 2) * ‖(P.A t).toEuclideanLin (x_t - prev.x t)‖ ^ 2 ≤
        P.blockAugLag ρ t prev.x prev.z prev.lam (prev.x t) := fun t ↦ by
    let g : EuclideanSpace ℝ (Fin (n t)) → ℝ := fun y ↦
      P.blockAugLag ρ t prev.x prev.z prev.lam y +
        (τ_x / 2) * ‖(P.A t).toEuclideanLin (y - prev.x t)‖ ^ 2
    have hcont_lin : Continuous fun y : EuclideanSpace ℝ (Fin (n t)) ↦
        (P.A t).toEuclideanLin.toContinuousLinearMap y :=
      (P.A t).toEuclideanLin.toContinuousLinearMap.continuous
    have hg_cont : ContinuousOn g (P.X t) := by
      have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin (n t)) ↦
          (P.A t).toEuclideanLin y + P.couplingMapExcept t prev.x + prev.z - P.b :=
        ((hcont_lin.add continuous_const).add continuous_const).sub continuous_const
      have hc2 : Continuous fun y : EuclideanSpace ℝ (Fin (n t)) ↦
          (P.A t).toEuclideanLin (y - prev.x t) :=
        hcont_lin.comp (continuous_id.sub continuous_const)
      dsimp only [g, BlockProblem.blockAugLag_apply]
      exact (((hf t).fun_add (continuous_const.inner hcont_lin).continuousOn).fun_add
        (continuous_const.mul (hc1.norm.pow 2)).continuousOn).fun_add
        (continuous_const.mul (hc2.norm.pow 2)).continuousOn
    obtain ⟨x_t, hx_t, hmin⟩ := (hX t).2.exists_isMinOn ⟨prev.x t, hprev t⟩ hg_cont
    refine ⟨x_t, hx_t, hmin.isLocalMinOn, ?_⟩
    have hle := hmin (hprev t)
    simpa [g] using hle
  choose xNext hx_mem hx_loc hx_desc using hex
  let xVec : BlockVec n := WithLp.toLp 2 xNext
  let zVec : DualVec m :=
    (τ_z + ρ + θ)⁻¹ • (τ_z • prev.z - ρ • (P.couplingMap xVec - P.b) - prev.lam)
  let lamVec : DualVec m := prev.lam + ρ • (P.couplingMap xVec + zVec - P.b)
  refine ⟨⟨xVec, zVec, lamVec⟩, ?_⟩
  rw [BlockProblem.isJacobiStep_iff]
  exact ⟨fun t ↦ hx_mem t, fun t ↦ hx_loc t, fun t ↦ hx_desc t, rfl, rfl⟩

/-- Under standing compactness and continuity assumptions on `X_t` and `f_t`, every initial iterate
`init` with `init.x t ∈ X_t` generates an infinite proximal Jacobi trajectory `seq` starting at
`seq 0 = init`. -/
theorem BlockProblem.exists_isJacobiSeq (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (hX : ∀ t, (P.X t).Nonempty ∧ IsCompact (P.X t))
    (hf : ∀ t, ContinuousOn (P.f t) (P.X t))
    (init : BlockIterate T n m) (hinit : ∀ t, init.x t ∈ P.X t) :
    ∃ seq : ℕ → BlockIterate T n m, seq 0 = init ∧ P.IsJacobiSeq ρ θ τ_x τ_z seq := by
  let stepFn : {it : BlockIterate T n m // ∀ t, it.x t ∈ P.X t} →
      {it : BlockIterate T n m // ∀ t, it.x t ∈ P.X t} := fun s ↦
    let h := P.exists_isJacobiStep ρ θ τ_x τ_z hX hf s.1 s.2
    ⟨h.choose, h.choose_spec.mem_X⟩
  let seqSub : ℕ → {it : BlockIterate T n m // ∀ t, it.x t ∈ P.X t} :=
    fun k ↦ stepFn^[k] ⟨init, hinit⟩
  refine ⟨fun k ↦ (seqSub k).1, rfl, hinit, fun k ↦ ?_⟩
  have hstep_sub : seqSub (k + 1) = stepFn (seqSub k) :=
    Function.iterate_succ_apply' stepFn k ⟨init, hinit⟩
  dsimp only
  rw [hstep_sub]
  exact (P.exists_isJacobiStep ρ θ τ_x τ_z hX hf (seqSub k).1 (seqSub k).2).choose_spec

/-- Primal increment sequence $\Delta x^k$, with $\Delta x^0 = 0$ and $\Delta x^{k+1} = x^{k+1} -
x^k$. -/
@[expose] def deltaX (seq : ℕ → BlockIterate T n m) : ℕ → BlockVec n
  | 0 => 0
  | k + 1 => (seq (k + 1)).x - (seq k).x

/-- Definitional unfolding of `deltaX`. -/
theorem deltaX_def (seq : ℕ → BlockIterate T n m) :
    deltaX seq = fun k ↦ match k with
      | 0 => 0
      | j + 1 => (seq (j + 1)).x - (seq j).x := rfl

@[simp] theorem deltaX_zero (seq : ℕ → BlockIterate T n m) : deltaX seq 0 = 0 := rfl

@[simp] theorem deltaX_succ (seq : ℕ → BlockIterate T n m) (k : ℕ) :
    deltaX seq (k + 1) = (seq (k + 1)).x - (seq k).x := rfl

/-- Slack increment sequence $\Delta z^k$, with $\Delta z^0 = -\tau_z^{-1}(\lambda^0 + \theta z^0)$
and $\Delta z^{k+1} = z^{k+1} - z^k$. -/
@[expose] def deltaZ (θ τ_z : ℝ) (seq : ℕ → BlockIterate T n m) : ℕ → DualVec m
  | 0 => -(τ_z⁻¹) • ((seq 0).lam + θ • (seq 0).z)
  | k + 1 => (seq (k + 1)).z - (seq k).z

/-- Definitional unfolding of `deltaZ`. -/
theorem deltaZ_def (θ τ_z : ℝ) (seq : ℕ → BlockIterate T n m) :
    deltaZ θ τ_z seq = fun k ↦ match k with
      | 0 => -(τ_z⁻¹) • ((seq 0).lam + θ • (seq 0).z)
      | j + 1 => (seq (j + 1)).z - (seq j).z := rfl

@[simp] theorem deltaZ_zero (θ τ_z : ℝ) (seq : ℕ → BlockIterate T n m) :
    deltaZ θ τ_z seq 0 = -(τ_z⁻¹) • ((seq 0).lam + θ • (seq 0).z) := rfl

@[simp] theorem deltaZ_succ (θ τ_z : ℝ) (seq : ℕ → BlockIterate T n m) (k : ℕ) :
    deltaZ θ τ_z seq (k + 1) = (seq (k + 1)).z - (seq k).z := rfl

/-- Dual multiplier increment $\Delta \lambda^k = \lambda^k - \lambda^{k-1}$ for $k \ge 1$ (and $0$
at $k = 0$). -/
@[expose] def deltaLam (seq : ℕ → BlockIterate T n m) : ℕ → DualVec m
  | 0 => 0
  | k + 1 => (seq (k + 1)).lam - (seq k).lam

/-- Definitional unfolding of `deltaLam`. -/
theorem deltaLam_def (seq : ℕ → BlockIterate T n m) :
    deltaLam seq = fun k ↦ match k with
      | 0 => 0
      | j + 1 => (seq (j + 1)).lam - (seq j).lam := rfl

@[simp] theorem deltaLam_zero (seq : ℕ → BlockIterate T n m) : deltaLam seq 0 = 0 := rfl

@[simp] theorem deltaLam_succ (seq : ℕ → BlockIterate T n m) (k : ℕ) :
    deltaLam seq (k + 1) = (seq (k + 1)).lam - (seq k).lam := rfl

/-- Lyapunov increment $\Delta \Phi^k = \Phi^k - \Phi^{k-1}$ for $k \ge 1$ (and $0$ at $k = 0$). -/
@[expose] def BlockProblem.deltaPhi (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) : ℕ → ℝ
  | 0 => 0
  | k + 1 => P.lyapunovSeq ρ θ τ_x τ_z seq (k + 1) - P.lyapunovSeq ρ θ τ_x τ_z seq k

/-- Definitional unfolding of `BlockProblem.deltaPhi`. -/
theorem BlockProblem.deltaPhi_def (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) :
    P.deltaPhi ρ θ τ_x τ_z seq = fun k ↦ match k with
      | 0 => 0
      | j + 1 => P.lyapunovSeq ρ θ τ_x τ_z seq (j + 1) - P.lyapunovSeq ρ θ τ_x τ_z seq j := rfl

@[simp] theorem BlockProblem.deltaPhi_zero (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) :
    P.deltaPhi ρ θ τ_x τ_z seq 0 = 0 := rfl

@[simp] theorem BlockProblem.deltaPhi_succ (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) (k : ℕ) :
    P.deltaPhi ρ θ τ_x τ_z seq (k + 1) =
      P.lyapunovSeq ρ θ τ_x τ_z seq (k + 1) - P.lyapunovSeq ρ θ τ_x τ_z seq k := rfl

end ExistenceAndIncrements

/-! ### 2. Multiplier-Slack Relation and Lyapunov Descent (Lemmas 1–3) -/

section LyapunovAnalysis

variable {T : ℕ} {n : Fin T → ℕ} {m : ℕ}

/-- **Multiplier-slack identity**: for every iterate $k \ge 0$ of the proximal Jacobi scheme with
$\tau_z \neq 0$ and $\tau_z + \rho + \theta \neq 0$,
$\lambda^k = -\theta z^k - \tau_z \Delta z^k$. -/
theorem BlockProblem.lam_eq_neg_theta_z_sub_tauZ_deltaZ (P : BlockProblem T n m)
    {ρ θ τ_x τ_z : ℝ} (hτz : τ_z ≠ 0) (hdenom : τ_z + ρ + θ ≠ 0)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq) (k : ℕ) :
    (seq k).lam = -(θ • (seq k).z) - τ_z • deltaZ θ τ_z seq k := by
  cases k with
  | zero =>
      simp only [deltaZ_zero, neg_smul, smul_neg, sub_neg_eq_add, smul_smul, mul_inv_cancel₀ hτz,
        one_smul]
      abel
  | succ j =>
      have hstep := hseq.step j
      have hz := hstep.z_eq
      have hlam := hstep.lam_eq
      have hmul : (τ_z + ρ + θ) • (seq (j + 1)).z =
          τ_z • (seq j).z - ρ • (P.couplingMap (seq (j + 1)).x - P.b) - (seq j).lam := by
        rw [hz, smul_smul, mul_inv_cancel₀ hdenom, one_smul]
      ext i
      have h1 := congr_arg (fun v : DualVec m ↦ v i) hmul
      have h2 := congr_arg (fun v : DualVec m ↦ v i) hlam
      simp only [deltaZ_succ, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul] at h1 h2 ⊢
      linarith

/-- Dual increment relation
$\Delta \lambda^k = -(\theta + \tau_z) \Delta z^k + \tau_z \Delta z^{k-1}$ for every $k \ge 1$. -/
theorem BlockProblem.deltaLam_eq (P : BlockProblem T n m)
    {ρ θ τ_x τ_z : ℝ} (hτz : τ_z ≠ 0) (hdenom : τ_z + ρ + θ ≠ 0)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq) {k : ℕ} (hk : 1 ≤ k) :
    deltaLam seq k = -((θ + τ_z) • deltaZ θ τ_z seq k) + τ_z • deltaZ θ τ_z seq (k - 1) := by
  rcases k with _ | j
  · omega
  have hk1 := P.lam_eq_neg_theta_z_sub_tauZ_deltaZ hτz hdenom hseq (j + 1)
  have hk0 := P.lam_eq_neg_theta_z_sub_tauZ_deltaZ hτz hdenom hseq j
  simp only [Nat.add_sub_cancel, deltaLam_succ, hk1, hk0]
  ext i
  simp only [deltaZ_succ, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] (u : ι → E) :
    ‖∑ i : ι, u i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ‖u i‖ ^ 2 := by
  have h0 : 0 ≤ ∑ i : ι, ‖u i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  calc ‖∑ i : ι, u i‖ ^ 2
      ≤ (∑ i : ι, ‖u i‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (∑ i, u i)]) (norm_sum_le _ _)
    _ ≤ ((Finset.univ : Finset ι).card : ℝ) * ∑ i : ι, ‖u i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = (Fintype.card ι : ℝ) * ∑ i : ι, ‖u i‖ ^ 2 := by simp

/-- **Lyapunov descent inequality**: along any proximal Jacobi sequence with $1 \le T$, $\rho > 0$,
$\theta > 0$, and $\tau_z > 0$, for every $k \ge 1$,
\[
  \Delta\Phi^k \le -\eta_x \sum_{t=1}^T \bigl(\|A_t \Delta x_t^k\|^2 +
  \|A_t \Delta x_t^{k-1}\|^2\bigr) - \eta_z \bigl(\|\Delta z^k\|^2 + \|\Delta z^{k-1}\|^2\bigr).
\] -/
theorem BlockProblem.lyapunov_descent (P : BlockProblem T n m)
    {ρ θ τ_x τ_z : ℝ} (hT : 1 ≤ T) (hρ : 0 < ρ) (hθ : 0 < θ) (hτz : 0 < τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq) {k : ℕ} (hk : 1 ≤ k) :
    P.deltaPhi ρ θ τ_x τ_z seq k ≤
      -etaX T ρ τ_x * ∑ t : Fin T,
          (‖(P.A t).toEuclideanLin (deltaX seq k t)‖ ^ 2 +
            ‖(P.A t).toEuclideanLin (deltaX seq (k - 1) t)‖ ^ 2) -
        etaZ θ ρ τ_z * (‖deltaZ θ τ_z seq k‖ ^ 2 + ‖deltaZ θ τ_z seq (k - 1)‖ ^ 2) := by
  rcases k with _ | j
  · omega
  simp only [Nat.add_sub_cancel]
  have hstep := hseq.step j
  have hdenom : τ_z + ρ + θ ≠ 0 := by linarith
  -- Step 1: Express ΔΦ^{j+1} uniformly for j = 0 and j ≥ 1
  have hphi_prev : P.lyapunovSeq ρ θ τ_x τ_z seq j =
      P.augLag ρ θ (seq j).x (seq j).z (seq j).lam +
        (τ_z / 4) * ‖deltaZ θ τ_z seq j‖ ^ 2 +
        ∑ t : Fin T, (τ_x / 4) * ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2 := by
    cases j with
    | zero => simp
    | succ l => simp
  have hdelta_phi : P.deltaPhi ρ θ τ_x τ_z seq (j + 1) =
      (P.augLag ρ θ (seq (j + 1)).x (seq (j + 1)).z (seq (j + 1)).lam -
        P.augLag ρ θ (seq j).x (seq j).z (seq j).lam) +
      (τ_z / 4) * (‖deltaZ θ τ_z seq (j + 1)‖ ^ 2 - ‖deltaZ θ τ_z seq j‖ ^ 2) +
      ∑ t : Fin T, (τ_x / 4) *
        (‖(P.A t).toEuclideanLin (deltaX seq (j + 1) t)‖ ^ 2 -
          ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2) := by
    rw [BlockProblem.deltaPhi_succ, BlockProblem.lyapunovSeq_succ, hphi_prev,
      BlockProblem.lyapunov_apply]
    simp only [deltaZ_succ, deltaX_succ, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  -- Step 2: Term (a) = L(x^{j+1}, z^{j+1}, lam^{j+1}) - L(x^{j+1}, z^{j+1}, lam^j)
  have ha_eq : P.augLag ρ θ (seq (j + 1)).x (seq (j + 1)).z (seq (j + 1)).lam -
      P.augLag ρ θ (seq (j + 1)).x (seq (j + 1)).z (seq j).lam =
      ρ⁻¹ * ‖deltaLam seq (j + 1)‖ ^ 2 := by
    have hres : P.couplingMap (seq (j + 1)).x + (seq (j + 1)).z - P.b =
        ρ⁻¹ • deltaLam seq (j + 1) := by
      rw [deltaLam_succ, hstep.lam_eq, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hρ.ne', one_smul]
    simp only [BlockProblem.augLag_apply]
    have hinn : ⟪(seq (j + 1)).lam, P.couplingMap (seq (j + 1)).x + (seq (j + 1)).z - P.b⟫_ℝ -
        ⟪(seq j).lam, P.couplingMap (seq (j + 1)).x + (seq (j + 1)).z - P.b⟫_ℝ =
        ρ⁻¹ * ‖deltaLam seq (j + 1)‖ ^ 2 := by
      rw [← inner_sub_left, ← deltaLam_succ, hres, inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  have ha_le : P.augLag ρ θ (seq (j + 1)).x (seq (j + 1)).z (seq (j + 1)).lam -
      P.augLag ρ θ (seq (j + 1)).x (seq (j + 1)).z (seq j).lam ≤
      (2 * (θ + τ_z) ^ 2 / ρ) *
        (‖deltaZ θ τ_z seq (j + 1)‖ ^ 2 + ‖deltaZ θ τ_z seq j‖ ^ 2) := by
    rw [ha_eq]
    have hdlam := P.deltaLam_eq hτz.ne' hdenom hseq (k := j + 1) (by omega)
    rw [Nat.add_sub_cancel] at hdlam
    have hnorm1 : ‖deltaLam seq (j + 1)‖ ≤
        (θ + τ_z) * ‖deltaZ θ τ_z seq (j + 1)‖ + τ_z * ‖deltaZ θ τ_z seq j‖ := by
      rw [hdlam]
      calc ‖-((θ + τ_z) • deltaZ θ τ_z seq (j + 1)) + τ_z • deltaZ θ τ_z seq j‖
          ≤ ‖-((θ + τ_z) • deltaZ θ τ_z seq (j + 1))‖ + ‖τ_z • deltaZ θ τ_z seq j‖ :=
            norm_add_le _ _
        _ = (θ + τ_z) * ‖deltaZ θ τ_z seq (j + 1)‖ + τ_z * ‖deltaZ θ τ_z seq j‖ := by
            rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (by linarith), abs_of_pos hτz]
    have hnorm2 : ‖deltaLam seq (j + 1)‖ ≤
        (θ + τ_z) * (‖deltaZ θ τ_z seq (j + 1)‖ + ‖deltaZ θ τ_z seq j‖) := by
      have h0 : 0 ≤ ‖deltaZ θ τ_z seq j‖ := norm_nonneg _
      nlinarith
    have hsq1 : ‖deltaLam seq (j + 1)‖ ^ 2 ≤
        (θ + τ_z) ^ 2 * (‖deltaZ θ τ_z seq (j + 1)‖ + ‖deltaZ θ τ_z seq j‖) ^ 2 := by
      have h := mul_self_le_mul_self (norm_nonneg _) hnorm2
      nlinarith
    have hsq2 : (‖deltaZ θ τ_z seq (j + 1)‖ + ‖deltaZ θ τ_z seq j‖) ^ 2 ≤
        2 * (‖deltaZ θ τ_z seq (j + 1)‖ ^ 2 + ‖deltaZ θ τ_z seq j‖ ^ 2) := by
      nlinarith [sq_nonneg (‖deltaZ θ τ_z seq (j + 1)‖ - ‖deltaZ θ τ_z seq j‖)]
    have hsq3 : ‖deltaLam seq (j + 1)‖ ^ 2 ≤
        2 * (θ + τ_z) ^ 2 * (‖deltaZ θ τ_z seq (j + 1)‖ ^ 2 + ‖deltaZ θ τ_z seq j‖ ^ 2) :=
      hsq1.trans (by nlinarith)
    rw [div_eq_mul_inv, mul_assoc, mul_comm ((2 * (θ + τ_z) ^ 2)), ← mul_assoc]
    have hρinv : 0 ≤ ρ⁻¹ := inv_nonneg.2 hρ.le
    nlinarith
  -- Step 3: Term α = L(x^{j+1}, z^{j+1}, lam^j) - L(x^{j+1}, z^j, lam^j)
  have halpha_le : P.augLag ρ θ (seq (j + 1)).x (seq (j + 1)).z (seq j).lam -
      P.augLag ρ θ (seq (j + 1)).x (seq j).z (seq j).lam ≤
      -(τ_z / 2) * ‖deltaZ θ τ_z seq (j + 1)‖ ^ 2 := by
    let dz := (seq (j + 1)).z - (seq j).z
    let s1 := P.couplingMap (seq (j + 1)).x + (seq (j + 1)).z - P.b
    have hgrad0 : (seq j).lam + ρ • s1 + θ • (seq (j + 1)).z + τ_z • dz = 0 := by
      have h1 := P.lam_eq_neg_theta_z_sub_tauZ_deltaZ hτz.ne' hdenom hseq (j + 1)
      have h2 := hstep.lam_eq
      ext i
      have hi1 := congr_arg (fun v : DualVec m ↦ v i) h1
      have hi2 := congr_arg (fun v : DualVec m ↦ v i) h2
      simp only [s1, dz, deltaZ_succ, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi1 hi2 ⊢
      linarith
    have hident : P.augLag ρ θ (seq (j + 1)).x (seq j).z (seq j).lam -
        P.augLag ρ θ (seq (j + 1)).x (seq (j + 1)).z (seq j).lam =
        (τ_z / 2) * ‖dz‖ ^ 2 + ((θ + ρ + τ_z) / 2) * ‖dz‖ ^ 2 := by
      have hz0 : (seq j).z = (seq (j + 1)).z - dz := by simp [dz]
      have hs0 : P.couplingMap (seq (j + 1)).x + (seq j).z - P.b = s1 - dz := by
        simp [s1, dz]; abel
      have hnorm_z : ‖(seq j).z‖ ^ 2 =
          ‖(seq (j + 1)).z‖ ^ 2 - 2 * ⟪(seq (j + 1)).z, dz⟫_ℝ + ‖dz‖ ^ 2 := by
        rw [hz0, norm_sub_sq_real]
      have hnorm_s : ‖P.couplingMap (seq (j + 1)).x + (seq j).z - P.b‖ ^ 2 =
          ‖s1‖ ^ 2 - 2 * ⟪s1, dz⟫_ℝ + ‖dz‖ ^ 2 := by
        rw [hs0, norm_sub_sq_real]
      have hinn_lam : ⟪(seq j).lam, P.couplingMap (seq (j + 1)).x + (seq j).z - P.b⟫_ℝ =
          ⟪(seq j).lam, s1⟫_ℝ - ⟪(seq j).lam, dz⟫_ℝ := by
        rw [hs0, inner_sub_right]
      have horth : ⟪(seq j).lam, dz⟫_ℝ + ρ * ⟪s1, dz⟫_ℝ + θ * ⟪(seq (j + 1)).z, dz⟫_ℝ +
          τ_z * ‖dz‖ ^ 2 = 0 := by
        have h0 : ⟪(seq j).lam + ρ • s1 + θ • (seq (j + 1)).z + τ_z • dz, dz⟫_ℝ = 0 := by
          rw [hgrad0, inner_zero_left]
        simpa [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq] using h0
      simp only [BlockProblem.augLag_apply]
      rw [hnorm_z, hnorm_s, hinn_lam]
      change _ + (θ / 2) * _ + _ + (ρ / 2) * _ -
        (_ + (θ / 2) * ‖(seq (j + 1)).z‖ ^ 2 + ⟪(seq j).lam, s1⟫_ℝ + (ρ / 2) * ‖s1‖ ^ 2) = _
      linarith
    have hpos_quad : 0 ≤ ((θ + ρ + τ_z) / 2) * ‖dz‖ ^ 2 := by positivity
    simp only [deltaZ_succ]
    linarith
  -- Step 4: Block updates β_t and cross coupling γ
  let u : Fin T → DualVec m := fun t ↦ (P.A t).toEuclideanLin ((seq (j + 1)).x t - (seq j).x t)
  let r0 : DualVec m := P.couplingMap (seq j).x + (seq j).z - P.b
  have hbeta_t : ∀ t : Fin T,
      P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq (j + 1)).x t) -
        P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq j).x t) ≤
        -(τ_x / 2) * ‖u t‖ ^ 2 := fun t ↦ by
    have hd := hstep.descent_obj t
    dsimp only [u]
    linarith [hd]
  have hbeta_expand : ∀ t : Fin T,
      P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq (j + 1)).x t) -
        P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq j).x t) =
        (P.f t ((seq (j + 1)).x t) - P.f t ((seq j).x t)) +
          ⟪(seq j).lam, u t⟫_ℝ + ρ * ⟪r0, u t⟫_ℝ + (ρ / 2) * ‖u t‖ ^ 2 := fun t ↦ by
    have hsplit1 : (P.A t).toEuclideanLin ((seq (j + 1)).x t) + P.couplingMapExcept t (seq j).x +
        (seq j).z - P.b = r0 + u t := by
      have h0 := P.add_couplingMapExcept t (seq j).x
      simp only [r0, u, map_sub]
      ext i
      have hi := congr_arg (fun v : DualVec m ↦ v i) h0
      simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
      linarith
    have hsplit0 : (P.A t).toEuclideanLin ((seq j).x t) + P.couplingMapExcept t (seq j).x +
        (seq j).z - P.b = r0 := by
      rw [P.add_couplingMapExcept]
    have hnsq : ‖r0 + u t‖ ^ 2 - ‖r0‖ ^ 2 = 2 * ⟪r0, u t⟫_ℝ + ‖u t‖ ^ 2 := by
      rw [norm_add_sq_real]; ring
    have hinn : ⟪(seq j).lam, (P.A t).toEuclideanLin ((seq (j + 1)).x t)⟫_ℝ -
        ⟪(seq j).lam, (P.A t).toEuclideanLin ((seq j).x t)⟫_ℝ = ⟪(seq j).lam, u t⟫_ℝ := by
      rw [← inner_sub_right, ← map_sub]
    rw [BlockProblem.blockAugLag_apply, BlockProblem.blockAugLag_apply, hsplit1, hsplit0]
    linear_combination (ρ / 2) * hnsq + hinn
  have hfull_x_expand : P.augLag ρ θ (seq (j + 1)).x (seq j).z (seq j).lam -
      P.augLag ρ θ (seq j).x (seq j).z (seq j).lam =
      (∑ t : Fin T, (P.f t ((seq (j + 1)).x t) - P.f t ((seq j).x t))) +
        ⟪(seq j).lam, ∑ t : Fin T, u t⟫_ℝ + ρ * ⟪r0, ∑ t : Fin T, u t⟫_ℝ +
        (ρ / 2) * ‖∑ t : Fin T, u t‖ ^ 2 := by
    have hcoup : P.couplingMap (seq (j + 1)).x + (seq j).z - P.b = r0 + ∑ t : Fin T, u t := by
      simp only [r0, u, BlockProblem.couplingMap_apply, map_sub, Finset.sum_sub_distrib]
      abel
    have hr0_def : P.couplingMap (seq j).x + (seq j).z - P.b = r0 := rfl
    have hsum_f : (∑ t : Fin T, P.f t ((seq (j + 1)).x t)) - ∑ t : Fin T, P.f t ((seq j).x t) =
        ∑ t : Fin T, (P.f t ((seq (j + 1)).x t) - P.f t ((seq j).x t)) := by
      rw [Finset.sum_sub_distrib]
    have hnsq : ‖r0 + ∑ t : Fin T, u t‖ ^ 2 - ‖r0‖ ^ 2 =
        2 * ⟪r0, ∑ t : Fin T, u t⟫_ℝ + ‖∑ t : Fin T, u t‖ ^ 2 := by
      rw [norm_add_sq_real]; ring
    have hinn : ⟪(seq j).lam, r0 + ∑ t : Fin T, u t⟫_ℝ - ⟪(seq j).lam, r0⟫_ℝ =
        ⟪(seq j).lam, ∑ t : Fin T, u t⟫_ℝ := by
      rw [inner_add_right]; ring
    rw [BlockProblem.augLag_apply, BlockProblem.augLag_apply, hcoup, hr0_def]
    linear_combination hsum_f + (ρ / 2) * hnsq + hinn
  have hcross : (P.augLag ρ θ (seq (j + 1)).x (seq j).z (seq j).lam -
        P.augLag ρ θ (seq j).x (seq j).z (seq j).lam) -
      ∑ t : Fin T, (P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq (j + 1)).x t) -
        P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq j).x t)) =
      (ρ / 2) * (‖∑ t : Fin T, u t‖ ^ 2 - ∑ t : Fin T, ‖u t‖ ^ 2) := by
    rw [hfull_x_expand, Finset.sum_congr rfl fun t _ ↦ hbeta_expand t]
    simp only [Finset.sum_add_distrib, ← inner_sum, ← Finset.mul_sum]
    ring
  have hx_diff_le : P.augLag ρ θ (seq (j + 1)).x (seq j).z (seq j).lam -
      P.augLag ρ θ (seq j).x (seq j).z (seq j).lam ≤
      ((ρ * ((T : ℝ) - 1) - τ_x) / 2) * ∑ t : Fin T, ‖u t‖ ^ 2 := by
    have hsum_beta : ∑ t : Fin T,
        (P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq (j + 1)).x t) -
          P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq j).x t)) ≤
        -(τ_x / 2) * ∑ t : Fin T, ‖u t‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ ↦ hbeta_t t
    have hcs : ‖∑ t : Fin T, u t‖ ^ 2 ≤ (T : ℝ) * ∑ t : Fin T, ‖u t‖ ^ 2 := by
      simpa using norm_sum_sq_le_card_mul_sum_norm_sq u
    have hcross_le : (P.augLag ρ θ (seq (j + 1)).x (seq j).z (seq j).lam -
          P.augLag ρ θ (seq j).x (seq j).z (seq j).lam) -
        ∑ t : Fin T, (P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq (j + 1)).x t) -
          P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq j).x t)) ≤
        (ρ / 2) * ((T : ℝ) * ∑ t : Fin T, ‖u t‖ ^ 2 - ∑ t : Fin T, ‖u t‖ ^ 2) := by
      rw [hcross]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right hcs _) (by positivity)
    calc P.augLag ρ θ (seq (j + 1)).x (seq j).z (seq j).lam -
          P.augLag ρ θ (seq j).x (seq j).z (seq j).lam
        = ((P.augLag ρ θ (seq (j + 1)).x (seq j).z (seq j).lam -
              P.augLag ρ θ (seq j).x (seq j).z (seq j).lam) -
            ∑ t : Fin T, (P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq (j + 1)).x t) -
              P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq j).x t))) +
            ∑ t : Fin T, (P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq (j + 1)).x t) -
              P.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam ((seq j).x t)) :=
          (sub_add_cancel _ _).symm
      _ ≤ (ρ / 2) * ((T : ℝ) * ∑ t : Fin T, ‖u t‖ ^ 2 - ∑ t : Fin T, ‖u t‖ ^ 2) +
            (-(τ_x / 2) * ∑ t : Fin T, ‖u t‖ ^ 2) := add_le_add hcross_le hsum_beta
      _ = ((ρ * ((T : ℝ) - 1) - τ_x) / 2) * ∑ t : Fin T, ‖u t‖ ^ 2 := by ring
  -- Step 5: Combine all pieces
  have hT1_nonneg : 0 ≤ ((T : ℝ) - 1) * ρ / 2 := by
    have hT_real : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
    positivity
  have hprev_x_nonneg : 0 ≤ ∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu_eq : ∑ t : Fin T, ‖u t‖ ^ 2 =
      ∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq (j + 1) t)‖ ^ 2 := rfl
  have hsum_x_split : ∑ t : Fin T, (τ_x / 4) *
      (‖(P.A t).toEuclideanLin (deltaX seq (j + 1) t)‖ ^ 2 -
        ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2) =
      (τ_x / 4) * (∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq (j + 1) t)‖ ^ 2) -
        (τ_x / 4) * (∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_rhs_x : ∑ t : Fin T,
      (‖(P.A t).toEuclideanLin (deltaX seq (j + 1) t)‖ ^ 2 +
        ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2) =
      (∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq (j + 1) t)‖ ^ 2) +
        (∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2) := Finset.sum_add_distrib
  rw [hdelta_phi, hsum_x_split, hsum_rhs_x, etaX_apply, etaZ_apply]
  rw [hu_eq] at hx_diff_le
  nlinarith [ha_le, halpha_le, hx_diff_le]

/-- **Lyapunov monotonicity and uniform lower bound**: under the standing assumptions with
$\eta_x \ge 0$ and $\eta_z \ge 0$, for every $k \ge 1$ we have $\hat\Phi \le \Phi^k \le
\Phi^{k-1}$. -/
theorem BlockProblem.lyapunovSeq_ge_lowerBound (P : BlockProblem T n m)
    (hP : P.HasStandingAssumptions)
    {ρ θ τ_x τ_z : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hτx : 0 ≤ τ_x) (hτz : 0 < τ_z)
    (hηx : 0 ≤ etaX T ρ τ_x) (hηz : 0 ≤ etaZ θ ρ τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    {k : ℕ} (hk : 1 ≤ k) :
    P.lyapunovLowerBound ≤ P.lyapunovSeq ρ θ τ_x τ_z seq k ∧
      P.lyapunovSeq ρ θ τ_x τ_z seq k ≤ P.lyapunovSeq ρ θ τ_x τ_z seq (k - 1) := by
  have hmono_step : ∀ r ≥ 1,
      P.lyapunovSeq ρ θ τ_x τ_z seq r ≤ P.lyapunovSeq ρ θ τ_x τ_z seq (r - 1) := fun r hr ↦ by
    have hd := P.lyapunov_descent hP.one_le_blocks hρ hθ hτz hseq hr
    have hnx : 0 ≤ ∑ t : Fin T, (‖(P.A t).toEuclideanLin (deltaX seq r t)‖ ^ 2 +
        ‖(P.A t).toEuclideanLin (deltaX seq (r - 1) t)‖ ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnz : 0 ≤ ‖deltaZ θ τ_z seq r‖ ^ 2 + ‖deltaZ θ τ_z seq (r - 1)‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    rcases r with _ | j
    · omega
    rw [BlockProblem.deltaPhi_succ] at hd
    simp only [Nat.add_sub_cancel] at hd hnx hnz ⊢
    exact sub_nonpos.1 (hd.trans (by nlinarith [mul_nonneg hηx hnx, mul_nonneg hηz hnz]))
  refine ⟨?_, hmono_step k hk⟩
  by_contra hlt
  push Not at hlt
  have hmono_ge : ∀ m ≥ k, P.lyapunovSeq ρ θ τ_x τ_z seq m ≤ P.lyapunovSeq ρ θ τ_x τ_z seq k := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hkm ih =>
        have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
        have hstep := hmono_step (m + 1) hm1
        simpa using hstep.trans ih
  have hstep_lb : ∀ j : ℕ,
      ‖(seq (j + 1)).lam‖ ^ 2 - ‖(seq j).lam‖ ^ 2 ≤
        2 * ρ * (P.lyapunovSeq ρ θ τ_x τ_z seq (j + 1) - P.lyapunovLowerBound) := fun j ↦ by
    let s : DualVec m := P.couplingMap (seq (j + 1)).x + (seq (j + 1)).z - P.b
    let dlam : DualVec m := (seq (j + 1)).lam - (seq j).lam
    have hlam_upd : (seq (j + 1)).lam = (seq j).lam + ρ • s := (hseq.step j).lam_eq
    have hdlam : dlam = ρ • s := by simp [dlam, hlam_upd]
    have hlam0 : (seq j).lam = (seq (j + 1)).lam - dlam := by simp [dlam]
    have hnsq : ‖(seq j).lam‖ ^ 2 =
        ‖(seq (j + 1)).lam‖ ^ 2 - 2 * ⟪(seq (j + 1)).lam, dlam⟫_ℝ + ‖dlam‖ ^ 2 := by
      rw [hlam0, norm_sub_sq_real]
    have hinn : 2 * ρ * ⟪(seq (j + 1)).lam, s⟫_ℝ = 2 * ⟪(seq (j + 1)).lam, dlam⟫_ℝ := by
      rw [hdlam, inner_smul_right]; ring
    have h2 : ‖(seq (j + 1)).lam‖ ^ 2 - ‖(seq j).lam‖ ^ 2 ≤
        2 * ρ * ⟪(seq (j + 1)).lam, s⟫_ℝ := by
      linarith [sq_nonneg ‖dlam‖]
    have hf_lb : P.lyapunovLowerBound ≤ ∑ t : Fin T, P.f t ((seq (j + 1)).x t) :=
      hP.lyapunovLowerBound_le (hseq.mem_X (j + 1))
    have hpos_x : 0 ≤ ∑ t : Fin T,
        (τ_x / 4) * ‖(P.A t).toEuclideanLin ((seq (j + 1)).x t - (seq j).x t)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
    have hphi_ge : ⟪(seq (j + 1)).lam, s⟫_ℝ ≤
        P.lyapunovSeq ρ θ τ_x τ_z seq (j + 1) - P.lyapunovLowerBound := by
      simp only [BlockProblem.lyapunovSeq_succ, BlockProblem.lyapunov_apply,
        BlockProblem.augLag_apply]
      change ⟪(seq (j + 1)).lam, s⟫_ℝ ≤
        ((∑ t, P.f t ((seq (j + 1)).x t)) + (θ / 2) * ‖(seq (j + 1)).z‖ ^ 2 +
          ⟪(seq (j + 1)).lam, s⟫_ℝ + (ρ / 2) * ‖s‖ ^ 2 +
          (τ_z / 4) * ‖(seq (j + 1)).z - (seq j).z‖ ^ 2 +
          ∑ t, (τ_x / 4) * ‖(P.A t).toEuclideanLin ((seq (j + 1)).x t - (seq j).x t)‖ ^ 2) -
          P.lyapunovLowerBound
      have hpos_z : 0 ≤ (θ / 2) * ‖(seq (j + 1)).z‖ ^ 2 := by positivity
      have hpos_s : 0 ≤ (ρ / 2) * ‖s‖ ^ 2 := by positivity
      have hpos_dz : 0 ≤ (τ_z / 4) * ‖(seq (j + 1)).z - (seq j).z‖ ^ 2 := by positivity
      linarith
    nlinarith
  have htele : ∀ M : ℕ, -‖(seq 0).lam‖ ^ 2 ≤
      2 * ρ * ∑ j ∈ Finset.range M,
        (P.lyapunovSeq ρ θ τ_x τ_z seq (j + 1) - P.lyapunovLowerBound) := by
    suffices ∀ M : ℕ, ‖(seq M).lam‖ ^ 2 - ‖(seq 0).lam‖ ^ 2 ≤
        2 * ρ * ∑ j ∈ Finset.range M,
          (P.lyapunovSeq ρ θ τ_x τ_z seq (j + 1) - P.lyapunovLowerBound) from
      fun M ↦ (by linarith [sq_nonneg ‖(seq M).lam‖] :
        -‖(seq 0).lam‖ ^ 2 ≤ ‖(seq M).lam‖ ^ 2 - ‖(seq 0).lam‖ ^ 2).trans (this M)
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ, mul_add]
        linarith [hstep_lb M]
  let δ : ℝ := P.lyapunovLowerBound - P.lyapunovSeq ρ θ τ_x τ_z seq k
  have hδ : 0 < δ := sub_pos.2 hlt
  let S_k : ℝ := ∑ j ∈ Finset.range k,
    (P.lyapunovSeq ρ θ τ_x τ_z seq (j + 1) - P.lyapunovLowerBound)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ρ * S_k + ‖(seq 0).lam‖ ^ 2) / (2 * ρ * δ))
  have htail : ∑ i ∈ Finset.range N,
      (P.lyapunovSeq ρ θ τ_x τ_z seq (k + i + 1) - P.lyapunovLowerBound) ≤ -(N : ℝ) * δ := by
    calc ∑ i ∈ Finset.range N,
          (P.lyapunovSeq ρ θ τ_x τ_z seq (k + i + 1) - P.lyapunovLowerBound)
        ≤ ∑ _ ∈ Finset.range N, (-δ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc P.lyapunovSeq ρ θ τ_x τ_z seq (k + i + 1) - P.lyapunovLowerBound
              ≤ P.lyapunovSeq ρ θ τ_x τ_z seq k - P.lyapunovLowerBound :=
                sub_le_sub_right (hmono_ge (k + i + 1) (by omega)) _
            _ = -δ := by dsimp [δ]; ring
      _ = -(N : ℝ) * δ := by simp
  have hsplit : ∑ j ∈ Finset.range (k + N),
      (P.lyapunovSeq ρ θ τ_x τ_z seq (j + 1) - P.lyapunovLowerBound) ≤ S_k - (N : ℝ) * δ := by
    rw [Finset.sum_range_add]
    linarith [htail]
  have hlow := htele (k + N)
  have hN' : 2 * ρ * S_k + ‖(seq 0).lam‖ ^ 2 < (N : ℝ) * (2 * ρ * δ) :=
    (div_lt_iff₀ (by positivity)).1 hN
  nlinarith

/-- Positivity of $\eta_z$ implies $\rho > 32\theta$ and $\rho > 16\theta + 8\tau_z$
(`global_convergence.tex:188-193`). -/
theorem thirty_two_mul_lt_of_etaZ_pos {θ ρ τ_z : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) (hτz : 0 < τ_z)
    (hηz : 0 < etaZ θ ρ τ_z) :
    32 * θ < ρ ∧ 16 * θ + 8 * τ_z < ρ := by
  rw [etaZ_apply, sub_pos, div_lt_iff₀ hρ] at hηz
  have h8 : 8 * (θ + τ_z) ^ 2 < τ_z * ρ := by linarith
  have hamgm : 4 * θ * τ_z ≤ (θ + τ_z) ^ 2 := by nlinarith [sq_nonneg (θ - τ_z)]
  have h32 : 32 * θ * τ_z < ρ * τ_z := by nlinarith
  have h16 : (16 * θ + 8 * τ_z) * τ_z < ρ * τ_z := by nlinarith [sq_pos_of_pos hθ]
  exact ⟨by nlinarith, by nlinarith⟩

end LyapunovAnalysis

/-! ### 4. Increment Bounds, Primal Residual Bound, and Dual Residual Bound -/

section ResidualBounds

variable {T : ℕ} {n : Fin T → ℕ} {m : ℕ}

private lemma exists_min_descent_step_from (P : BlockProblem T n m)
    {ρ θ τ_x τ_z : ℝ} (hT : 1 ≤ T) (hρ : 0 < ρ) (hθ : 0 < θ) (hτz : 0 < τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    (s M : ℕ) (hM : 1 ≤ M) :
    ∃ j : ℕ, s + 1 ≤ j ∧ j ≤ s + M ∧
      (M : ℝ) * (etaX T ρ τ_x *
          (∑ t : Fin T, (‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2 +
            ‖(P.A t).toEuclideanLin (deltaX seq (j - 1) t)‖ ^ 2)) +
        etaZ θ ρ τ_z * (‖deltaZ θ τ_z seq j‖ ^ 2 + ‖deltaZ θ τ_z seq (j - 1)‖ ^ 2)) ≤
      P.lyapunovSeq ρ θ τ_x τ_z seq s - P.lyapunovSeq ρ θ τ_x τ_z seq (s + M) := by
  let D : ℕ → ℝ := fun j ↦
    etaX T ρ τ_x * (∑ t : Fin T, (‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2 +
      ‖(P.A t).toEuclideanLin (deltaX seq (j - 1) t)‖ ^ 2)) +
    etaZ θ ρ τ_z * (‖deltaZ θ τ_z seq j‖ ^ 2 + ‖deltaZ θ τ_z seq (j - 1)‖ ^ 2)
  have hstep_D : ∀ i : ℕ, D (s + i + 1) ≤
      P.lyapunovSeq ρ θ τ_x τ_z seq (s + i) - P.lyapunovSeq ρ θ τ_x τ_z seq (s + i + 1) :=
    fun i ↦ by
      have hd := P.lyapunov_descent hT hρ hθ hτz hseq (k := s + i + 1) (by omega)
      calc D (s + i + 1)
          ≤ -P.deltaPhi ρ θ τ_x τ_z seq (s + i + 1) := by
            simp only [D, Nat.add_sub_cancel] at hd ⊢; linarith [hd]
        _ = P.lyapunovSeq ρ θ τ_x τ_z seq (s + i) -
              P.lyapunovSeq ρ θ τ_x τ_z seq (s + i + 1) := by
            rw [BlockProblem.deltaPhi_succ]; ring
  have htele_eq : ∀ R : ℕ, ∑ i ∈ Finset.range R,
      (P.lyapunovSeq ρ θ τ_x τ_z seq (s + i) - P.lyapunovSeq ρ θ τ_x τ_z seq (s + i + 1)) =
      P.lyapunovSeq ρ θ τ_x τ_z seq s - P.lyapunovSeq ρ θ τ_x τ_z seq (s + R) := fun R ↦ by
    induction R with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]; ring
  have hsum_tele : ∑ i ∈ Finset.range M, D (s + i + 1) ≤
      P.lyapunovSeq ρ θ τ_x τ_z seq s - P.lyapunovSeq ρ θ τ_x τ_z seq (s + M) :=
    (Finset.sum_le_sum fun i _ ↦ hstep_D i).trans (htele_eq M).le
  have hne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image (Finset.range M)
    (fun i ↦ D (s + i + 1)) hne
  have hi₀_lt : i₀ < M := Finset.mem_range.1 hi₀_mem
  refine ⟨s + i₀ + 1, by omega, by omega, ?_⟩
  have hle_sum : (M : ℝ) * D (s + i₀ + 1) ≤ ∑ i ∈ Finset.range M, D (s + i + 1) := by
    calc (M : ℝ) * D (s + i₀ + 1)
        = ∑ _ ∈ Finset.range M, D (s + i₀ + 1) := by simp
      _ ≤ ∑ i ∈ Finset.range M, D (s + i + 1) := Finset.sum_le_sum fun i hi ↦ hi₀_min i hi
  exact hle_sum.trans hsum_tele

/-- **Slack increment bound under $\eta_x \ge 0$ and $\eta_z > 0$** (valid including at $T = 1,
\tau_x = 0$): for every $K \ge 1$, there exists $j \in \{1, \dots, K\}$ with
$\|\Delta z^j\|^2 + \|\Delta z^{j-1}\|^2 \le (\Phi^0 - \Phi^K) / (K \eta_z)$. -/
theorem BlockProblem.exists_delta_z_bound_of_etaX_nonneg (P : BlockProblem T n m)
    {ρ θ τ_x τ_z : ℝ} (hT : 1 ≤ T) (hρ : 0 < ρ) (hθ : 0 < θ) (hτz : 0 < τ_z)
    (hηx : 0 ≤ etaX T ρ τ_x) (hηz : 0 < etaZ θ ρ τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧
      ‖deltaZ θ τ_z seq j‖ ^ 2 + ‖deltaZ θ τ_z seq (j - 1)‖ ^ 2 ≤
        (P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K) /
          ((K : ℝ) * etaZ θ ρ τ_z) := by
  obtain ⟨j, hj1, hjK, hbound⟩ := exists_min_descent_step_from P hT hρ hθ hτz hseq 0 K hK
  simp only [zero_add] at hj1 hjK hbound
  refine ⟨j, hj1, hjK, ?_⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hnx : 0 ≤ ∑ t : Fin T, (‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2 +
      ‖(P.A t).toEuclideanLin (deltaX seq (j - 1) t)‖ ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [le_div_iff₀ (mul_pos hK_pos hηz)]
  nlinarith [mul_nonneg hηx hnx]

/-- **Primal and slack increment bounds** (repaired Lemma 4, `global_convergence.tex:150-156`,
replacing the off-by-one $\Phi^1 - \Phi^K$ numerator by $\Phi^0 - \Phi^K$ so that $K = 1$ holds):
for every $K \ge 1$, a single iterate $j \in \{1, \dots, K\}$ simultaneously satisfies the
$\Delta z$, $\Delta x$, and joint $(\Delta x, \Delta z)$ energy bounds. -/
theorem BlockProblem.exists_delta_x_delta_z_bounds (P : BlockProblem T n m)
    {ρ θ τ_x τ_z : ℝ} (hT : 1 ≤ T) (hρ : 0 < ρ) (hθ : 0 < θ) (hτz : 0 < τ_z)
    (hηx : 0 < etaX T ρ τ_x) (hηz : 0 < etaZ θ ρ τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧
      ‖deltaZ θ τ_z seq j‖ ^ 2 + ‖deltaZ θ τ_z seq (j - 1)‖ ^ 2 ≤
        (P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K) /
          ((K : ℝ) * etaZ θ ρ τ_z) ∧
      (∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2) ≤
        (P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K) /
          ((K : ℝ) * etaX T ρ τ_x) ∧
      (∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2) + ‖deltaZ θ τ_z seq j‖ ^ 2 ≤
        (P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K) /
          ((K : ℝ) * min (etaX T ρ τ_x) (etaZ θ ρ τ_z)) := by
  obtain ⟨j, hj1, hjK, hbound⟩ := exists_min_descent_step_from P hT hρ hθ hτz hseq 0 K hK
  simp only [zero_add] at hj1 hjK hbound
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hx_curr_le : (∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2) ≤
      ∑ t : Fin T, (‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2 +
        ‖(P.A t).toEuclideanLin (deltaX seq (j - 1) t)‖ ^ 2) :=
    Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_right (sq_nonneg _)
  have hx_nonneg : 0 ≤ ∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnx : 0 ≤ ∑ t : Fin T, (‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2 +
      ‖(P.A t).toEuclideanLin (deltaX seq (j - 1) t)‖ ^ 2) := hx_nonneg.trans hx_curr_le
  have hnz : 0 ≤ ‖deltaZ θ τ_z seq j‖ ^ 2 + ‖deltaZ θ τ_z seq (j - 1)‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨j, hj1, hjK, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (mul_pos hK_pos hηz)]
    nlinarith [mul_nonneg hηx.le hnx]
  · rw [le_div_iff₀ (mul_pos hK_pos hηx)]
    nlinarith [mul_nonneg hηz.le hnz, mul_le_mul_of_nonneg_left hx_curr_le hηx.le]
  · have hmin_pos : 0 < min (etaX T ρ τ_x) (etaZ θ ρ τ_z) := lt_min hηx hηz
    rw [le_div_iff₀ (mul_pos hK_pos hmin_pos)]
    have hmx : min (etaX T ρ τ_x) (etaZ θ ρ τ_z) *
        (∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2) ≤
        etaX T ρ τ_x * ∑ t : Fin T, (‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2 +
          ‖(P.A t).toEuclideanLin (deltaX seq (j - 1) t)‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hx_nonneg).trans
        (mul_le_mul_of_nonneg_left hx_curr_le hηx.le)
    have hmz : min (etaX T ρ τ_x) (etaZ θ ρ τ_z) * ‖deltaZ θ τ_z seq j‖ ^ 2 ≤
        etaZ θ ρ τ_z * (‖deltaZ θ τ_z seq j‖ ^ 2 + ‖deltaZ θ τ_z seq (j - 1)‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hηz.le)
    nlinarith

/-- Companion $K \ge 2$ form of Lemma 4 retaining $\Phi^1 - \Phi^K$ by telescoping over
$k \in \{2, \dots, K\}$. -/
theorem BlockProblem.exists_delta_x_delta_z_bounds_from_one (P : BlockProblem T n m)
    {ρ θ τ_x τ_z : ℝ} (hT : 1 ≤ T) (hρ : 0 < ρ) (hθ : 0 < θ) (hτz : 0 < τ_z)
    (hηx : 0 < etaX T ρ τ_x) (hηz : 0 < etaZ θ ρ τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    {K : ℕ} (hK : 2 ≤ K) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ K ∧
      ‖deltaZ θ τ_z seq j‖ ^ 2 + ‖deltaZ θ τ_z seq (j - 1)‖ ^ 2 ≤
        (P.lyapunovSeq ρ θ τ_x τ_z seq 1 - P.lyapunovSeq ρ θ τ_x τ_z seq K) /
          (((K - 1 : ℕ) : ℝ) * etaZ θ ρ τ_z) ∧
      (∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2) ≤
        (P.lyapunovSeq ρ θ τ_x τ_z seq 1 - P.lyapunovSeq ρ θ τ_x τ_z seq K) /
          (((K - 1 : ℕ) : ℝ) * etaX T ρ τ_x) := by
  obtain ⟨j, hj2, hjK, hbound⟩ := exists_min_descent_step_from P hT hρ hθ hτz hseq
    1 (K - 1) (by omega)
  have h1K : 1 + (K - 1) = K := by omega
  rw [h1K] at hjK hbound
  have hKm1_pos : (0 : ℝ) < (K - 1 : ℕ) := Nat.cast_pos.2 (by omega)
  have hx_curr_le : (∑ t : Fin T, ‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2) ≤
      ∑ t : Fin T, (‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2 +
        ‖(P.A t).toEuclideanLin (deltaX seq (j - 1) t)‖ ^ 2) :=
    Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_right (sq_nonneg _)
  have hnx : 0 ≤ ∑ t : Fin T, (‖(P.A t).toEuclideanLin (deltaX seq j t)‖ ^ 2 +
      ‖(P.A t).toEuclideanLin (deltaX seq (j - 1) t)‖ ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnz : 0 ≤ ‖deltaZ θ τ_z seq j‖ ^ 2 + ‖deltaZ θ τ_z seq (j - 1)‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨j, hj2, hjK, ?_, ?_⟩
  · rw [le_div_iff₀ (mul_pos hKm1_pos hηz)]
    nlinarith [mul_nonneg hηx.le hnx]
  · rw [le_div_iff₀ (mul_pos hKm1_pos hηx)]
    nlinarith [mul_nonneg hηz.le hnz, mul_le_mul_of_nonneg_left hx_curr_le hηx.le]

/-- **Pointwise primal residual energy bound via square completion in $\Phi^k$**: for every
$k \ge 1$, when $\eta_z > 0$ and $\tau_x \ge 0$, we have
$\frac{\theta}{2} (\pi^k)^2 \le \Phi^k - \hat\Phi$. -/
theorem BlockProblem.primalResidual_sq_le_lyapunovSeq (P : BlockProblem T n m)
    (hP : P.HasStandingAssumptions)
    {ρ θ τ_x τ_z : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hτx : 0 ≤ τ_x) (hτz : 0 < τ_z)
    (hηz : 0 < etaZ θ ρ τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    {k : ℕ} (hk : 1 ≤ k) :
    (θ / 2) * P.primalResidual (seq k).x ^ 2 ≤
      P.lyapunovSeq ρ θ τ_x τ_z seq k - P.lyapunovLowerBound := by
  rcases k with _ | j
  · omega
  let s : DualVec m := P.couplingMap (seq (j + 1)).x + (seq (j + 1)).z - P.b
  let dz : DualVec m := (seq (j + 1)).z - (seq j).z
  have hdenom : τ_z + ρ + θ ≠ 0 := by linarith
  have hlam : (seq (j + 1)).lam = -(θ • (seq (j + 1)).z + τ_z • dz) := by
    rw [P.lam_eq_neg_theta_z_sub_tauZ_deltaZ hτz.ne' hdenom hseq (j + 1), deltaZ_succ]
    dsimp [dz]; abel
  have hpr_eq : P.couplingMap (seq (j + 1)).x - P.b = s - (seq (j + 1)).z := by dsimp [s]; abel
  have hpr_sq : P.primalResidual (seq (j + 1)).x ^ 2 =
      ‖s‖ ^ 2 - 2 * ⟪s, (seq (j + 1)).z⟫_ℝ + ‖(seq (j + 1)).z‖ ^ 2 := by
    rw [BlockProblem.primalResidual_apply, hpr_eq, norm_sub_sq_real]
  have hinn_lam : ⟪(seq (j + 1)).lam, s⟫_ℝ =
      -θ * ⟪s, (seq (j + 1)).z⟫_ℝ - τ_z * ⟪dz, s⟫_ℝ := by
    rw [hlam, inner_neg_left, inner_add_left, inner_smul_left, inner_smul_left,
      real_inner_comm (seq (j + 1)).z s]
    simp; ring
  have hdz_sq : ‖dz - (2 : ℝ) • s‖ ^ 2 = ‖dz‖ ^ 2 - 4 * ⟪dz, s⟫_ℝ + 4 * ‖s‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hρ16 : 16 * θ + 8 * τ_z < ρ := (thirty_two_mul_lt_of_etaZ_pos hθ hρ hτz hηz).2
  have hs_coeff : 0 ≤ ((ρ - θ - 2 * τ_z) / 2) * ‖s‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hdz_coeff : 0 ≤ (τ_z / 4) * ‖dz - (2 : ℝ) • s‖ ^ 2 := by positivity
  have hx_nonneg : 0 ≤ ∑ t : Fin T,
      (τ_x / 4) * ‖(P.A t).toEuclideanLin ((seq (j + 1)).x t - (seq j).x t)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  have hf_lb : P.lyapunovLowerBound ≤ ∑ t : Fin T, P.f t ((seq (j + 1)).x t) :=
    hP.lyapunovLowerBound_le (hseq.mem_X (j + 1))
  simp only [BlockProblem.lyapunovSeq_succ, BlockProblem.lyapunov_apply, BlockProblem.augLag_apply]
  change (θ / 2) * P.primalResidual (seq (j + 1)).x ^ 2 ≤
    ((∑ t, P.f t ((seq (j + 1)).x t)) + (θ / 2) * ‖(seq (j + 1)).z‖ ^ 2 +
      ⟪(seq (j + 1)).lam, s⟫_ℝ + (ρ / 2) * ‖s‖ ^ 2 + (τ_z / 4) * ‖dz‖ ^ 2 +
      ∑ t, (τ_x / 4) * ‖(P.A t).toEuclideanLin ((seq (j + 1)).x t - (seq j).x t)‖ ^ 2) -
      P.lyapunovLowerBound
  nlinarith [hpr_sq, hinn_lam, hdz_sq, hs_coeff, hdz_coeff, hx_nonneg, hf_lb]

/-- **Primal residual bound** (Proposition 1, `global_convergence.tex:161-166`): literally as
stated in the paper, for every $K \ge 1$ there exists $j \in \{1, \dots, K\}$ (in fact every
$j \in \{1, \dots, K\}$ qualifies!) satisfying
$\pi^j \le \sqrt{\frac{2(\Phi^1 - \hat\Phi)}{\theta}\left(1 + \frac{2(\theta + \tau_z)^2}{K\eta_z
\rho}\right)}$. -/
theorem BlockProblem.exists_primal_residual_bound (P : BlockProblem T n m)
    (hP : P.HasStandingAssumptions)
    {ρ θ τ_x τ_z : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hτx : 0 ≤ τ_x) (hτz : 0 < τ_z)
    (hηx : 0 ≤ etaX T ρ τ_x) (hηz : 0 < etaZ θ ρ τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧
      P.primalResidual (seq j).x ≤
        Real.sqrt ((2 * (P.lyapunovSeq ρ θ τ_x τ_z seq 1 - P.lyapunovLowerBound) / θ) *
          (1 + 2 * (θ + τ_z) ^ 2 / ((K : ℝ) * etaZ θ ρ τ_z * ρ))) := by
  refine ⟨1, le_rfl, hK, ?_⟩
  have h1 := P.primalResidual_sq_le_lyapunovSeq hP hρ hθ hτx hτz hηz hseq le_rfl
  have hdiff_nonneg : 0 ≤ P.lyapunovSeq ρ θ τ_x τ_z seq 1 - P.lyapunovLowerBound :=
    sub_nonneg.2 (P.lyapunovSeq_ge_lowerBound hP hρ hθ hτx hτz hηx hηz.le hseq le_rfl).1
  have hsq_le : P.primalResidual (seq 1).x ^ 2 ≤
      2 * (P.lyapunovSeq ρ θ τ_x τ_z seq 1 - P.lyapunovLowerBound) / θ := by
    rw [le_div_iff₀ hθ]; linarith
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hextra_ge : 1 ≤ 1 + 2 * (θ + τ_z) ^ 2 / ((K : ℝ) * etaZ θ ρ τ_z * ρ) :=
    le_add_of_nonneg_right (by positivity)
  have hrhs_le : 2 * (P.lyapunovSeq ρ θ τ_x τ_z seq 1 - P.lyapunovLowerBound) / θ ≤
      (2 * (P.lyapunovSeq ρ θ τ_x τ_z seq 1 - P.lyapunovLowerBound) / θ) *
        (1 + 2 * (θ + τ_z) ^ 2 / ((K : ℝ) * etaZ θ ρ τ_z * ρ)) :=
    le_mul_of_one_le_right (by positivity) hextra_ge
  exact Real.le_sqrt_of_sq_le (hsq_le.trans hrhs_le)

private lemma hasFDerivAt_half_mul_norm_sq_affine {d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (α : ℝ) (c : DualVec m) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x ↦ (α / 2) * ‖A.toEuclideanLin x + c‖ ^ 2)
      (innerSL ℝ (α • adjointMulVec A (A.toEuclideanLin y + c))) y := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] DualVec m := A.toEuclideanLin.toContinuousLinearMap
  let w₀ : DualVec m := L y + c
  have haff : HasFDerivAt (fun x ↦ L x + c) L y := L.hasFDerivAt.add_const c
  have hbi := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := DualVec m)).hasFDerivAt (w₀, w₀)
  have hsq_eq : (fun x ↦ ‖L x + c‖ ^ 2) =
      ((fun p : DualVec m × DualVec m ↦ ⟪p.1, p.2⟫_ℝ) ∘ fun x ↦ (L x + c, L x + c)) := by
    ext x; exact (real_inner_self_eq_norm_sq (L x + c)).symm
  have hsq : HasFDerivAt (fun x ↦ ‖L x + c‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • adjointMulVec A w₀)) y := by
    rw [hsq_eq]
    refine (hbi.comp y (haff.prodMk haff)).congr_fderiv ?_
    ext v
    change ⟪w₀, L v⟫_ℝ + ⟪L v, w₀⟫_ℝ = ⟪(2 : ℝ) • adjointMulVec A w₀, v⟫_ℝ
    rw [inner_smul_left, RCLike.conj_to_real, inner_adjointMulVec_left,
      real_inner_comm w₀ (L v)]
    dsimp [L]; ring
  exact (hsq.const_mul (α / 2)).congr_fderiv (by
    ext v
    change (α / 2) * ⟪(2 : ℝ) • adjointMulVec A w₀, v⟫_ℝ =
      ⟪α • adjointMulVec A (A.toEuclideanLin y + c), v⟫_ℝ
    rw [inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    dsimp [w₀, L]; ring)

/-- Exact Fréchet derivative of the $t$-th block proximal augmented Lagrangian subproblem objective
at any $y \in \mathbb{R}^{n_t}$. -/
theorem BlockProblem.hasFDerivAt_subproblemObj (P : BlockProblem T n m)
    {t : Fin T} (hft : ContDiff ℝ 2 (P.f t)) (ρ τ_x : ℝ)
    (prev : BlockIterate T n m) (y : EuclideanSpace ℝ (Fin (n t))) :
    HasFDerivAt (fun x_t ↦ P.blockAugLag ρ t prev.x prev.z prev.lam x_t +
        (τ_x / 2) * ‖(P.A t).toEuclideanLin (x_t - prev.x t)‖ ^ 2)
      (innerSL ℝ (gradient (P.f t) y + adjointMulVec (P.A t) prev.lam +
        ρ • adjointMulVec (P.A t)
          ((P.A t).toEuclideanLin y + P.couplingMapExcept t prev.x + prev.z - P.b) +
        τ_x • adjointMulVec (P.A t) ((P.A t).toEuclideanLin (y - prev.x t)))) y := by
  have hf_grad : HasFDerivAt (P.f t) (innerSL ℝ (gradient (P.f t) y)) y := by
    have hg := ((hft.differentiable (by norm_num)) y).hasGradientAt.hasFDerivAt
    exact hg.congr_fderiv (by ext v; rfl)
  have hlin_eq : (fun x_t ↦ ⟪prev.lam, (P.A t).toEuclideanLin x_t⟫_ℝ) =
      innerSL ℝ (adjointMulVec (P.A t) prev.lam) := by
    ext x_t; rw [real_inner_comm, inner_toEuclideanLin_eq_adjointMulVec, real_inner_comm]; rfl
  have hlin : HasFDerivAt (fun x_t ↦ ⟪prev.lam, (P.A t).toEuclideanLin x_t⟫_ℝ)
      (innerSL ℝ (adjointMulVec (P.A t) prev.lam)) y := by
    rw [hlin_eq]; exact (innerSL ℝ (adjointMulVec (P.A t) prev.lam)).hasFDerivAt
  have hpen_eq : (fun x_t ↦ (ρ / 2) *
        ‖(P.A t).toEuclideanLin x_t + P.couplingMapExcept t prev.x + prev.z - P.b‖ ^ 2) =
      (fun x_t ↦ (ρ / 2) *
        ‖(P.A t).toEuclideanLin x_t + (P.couplingMapExcept t prev.x + prev.z - P.b)‖ ^ 2) := by
    ext x_t; congr 2; abel_nf
  have hpen : HasFDerivAt (fun x_t ↦ (ρ / 2) *
        ‖(P.A t).toEuclideanLin x_t + P.couplingMapExcept t prev.x + prev.z - P.b‖ ^ 2)
      (innerSL ℝ (ρ • adjointMulVec (P.A t)
        ((P.A t).toEuclideanLin y + P.couplingMapExcept t prev.x + prev.z - P.b))) y := by
    rw [hpen_eq]
    simpa [add_assoc, add_sub_assoc] using
      hasFDerivAt_half_mul_norm_sq_affine (P.A t) ρ
        (P.couplingMapExcept t prev.x + prev.z - P.b) y
  have hprox_eq : (fun x_t ↦ (τ_x / 2) * ‖(P.A t).toEuclideanLin (x_t - prev.x t)‖ ^ 2) =
      (fun x_t ↦ (τ_x / 2) *
        ‖(P.A t).toEuclideanLin x_t + (-(P.A t).toEuclideanLin (prev.x t))‖ ^ 2) := by
    ext x_t; simp [sub_eq_add_neg]
  have hprox : HasFDerivAt (fun x_t ↦ (τ_x / 2) * ‖(P.A t).toEuclideanLin (x_t - prev.x t)‖ ^ 2)
      (innerSL ℝ (τ_x • adjointMulVec (P.A t) ((P.A t).toEuclideanLin (y - prev.x t)))) y := by
    rw [hprox_eq]
    simpa [map_sub, sub_eq_add_neg] using
      hasFDerivAt_half_mul_norm_sq_affine (P.A t) τ_x (-(P.A t).toEuclideanLin (prev.x t)) y
  have hsum := ((hf_grad.fun_add hlin).fun_add hpen).fun_add hprox
  exact hsum.congr_fderiv (by simp only [map_add])

/-- **First-order normal-cone optimality of the $x_t$-update** (`global_convergence.tex:224-230`):
at step $k \ge 1$, the perturbed block Lagrangian gradient belongs to $-N_{X_t}(x_t^k)$. -/
theorem BlockProblem.subproblem_stationarity_mem_neg_normalCone (P : BlockProblem T n m)
    {t : Fin T} (hft : ContDiff ℝ 2 (P.f t))
    {ρ θ τ_x τ_z : ℝ} {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    {k : ℕ} (hk : 1 ≤ k) :
    gradient (P.f t) ((seq k).x t) + adjointMulVec (P.A t) (seq k).lam -
        ρ • adjointMulVec (P.A t) (P.couplingMapExcept t (deltaX seq k)) -
        ρ • adjointMulVec (P.A t) (deltaZ θ τ_z seq k) +
        τ_x • adjointMulVec (P.A t) ((P.A t).toEuclideanLin (deltaX seq k t)) ∈
      -VariationalAnalysis.innerLimitingNormalCone (P.X t) ((seq k).x t) := by
  rcases k with _ | j
  · omega
  have hstep := hseq.step j
  have hfd := P.hasFDerivAt_subproblemObj hft ρ τ_x (seq j) ((seq (j + 1)).x t)
  have hfn := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
    (hstep.mem_X t) (hstep.isLocalMinOn t) hfd
  rw [← map_neg, ← VariationalAnalysis.mem_innerFrechetNormalCone_iff] at hfn
  have hln := VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone
    (P.X t) ((seq (j + 1)).x t) hfn
  rw [Set.mem_neg]
  convert hln using 1
  rw [neg_inj]
  have hlam_prev : (seq j).lam =
      (seq (j + 1)).lam - ρ • (P.couplingMap (seq (j + 1)).x + (seq (j + 1)).z - P.b) := by
    rw [hstep.lam_eq, add_sub_cancel_right]
  have hcoup_split : P.couplingMap (seq (j + 1)).x =
      (P.A t).toEuclideanLin ((seq (j + 1)).x t) + P.couplingMapExcept t (seq (j + 1)).x :=
    (P.add_couplingMapExcept t (seq (j + 1)).x).symm
  have hexcept_sub : P.couplingMapExcept t (deltaX seq (j + 1)) =
      P.couplingMapExcept t (seq (j + 1)).x - P.couplingMapExcept t (seq j).x := by
    simp [deltaX_succ, map_sub]
  have hvec_eq : (seq j).lam + ρ • ((P.A t).toEuclideanLin ((seq (j + 1)).x t) +
        P.couplingMapExcept t (seq j).x + (seq j).z - P.b) =
      (seq (j + 1)).lam - ρ • P.couplingMapExcept t (deltaX seq (j + 1)) -
        ρ • deltaZ θ τ_z seq (j + 1) := by
    rw [hlam_prev, hcoup_split, hexcept_sub, deltaZ_succ]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hadj_eq : adjointMulVec (P.A t) (seq j).lam + ρ • adjointMulVec (P.A t)
        ((P.A t).toEuclideanLin ((seq (j + 1)).x t) +
          P.couplingMapExcept t (seq j).x + (seq j).z - P.b) =
      adjointMulVec (P.A t) (seq (j + 1)).lam -
        ρ • adjointMulVec (P.A t) (P.couplingMapExcept t (deltaX seq (j + 1))) -
        ρ • adjointMulVec (P.A t) (deltaZ θ τ_z seq (j + 1)) := by
    rw [← map_smul, ← map_add, hvec_eq, map_sub, map_sub, map_smul, map_smul]
  simp only [deltaX_succ, PiLp.sub_apply] at hadj_eq ⊢
  rw [add_assoc (gradient _ _), hadj_eq]
  abel_nf

/-- **Pointwise dual residual estimates** (`global_convergence.tex:236-240`): at step $k \ge 1$,
both the exact blockwise norm bound and the $(T + 1)$ Cauchy--Schwarz bound hold. -/
theorem BlockProblem.dualResidual_le_of_step (P : BlockProblem T n m)
    {t : Fin T} (hft : ContDiff ℝ 2 (P.f t))
    {ρ θ τ_x τ_z : ℝ} (hρ : 0 < ρ) (hτx : 0 ≤ τ_x)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    {k : ℕ} (hk : 1 ≤ k) :
    P.dualResidual t ((seq k).x t) (seq k).lam ≤
      ‖P.A t‖ * (ρ * ‖P.couplingMapExcept t (deltaX seq k)‖ + ρ * ‖deltaZ θ τ_z seq k‖ +
        τ_x * ‖(P.A t).toEuclideanLin (deltaX seq k t)‖) ∧
    P.dualResidual t ((seq k).x t) (seq k).lam ≤
      (ρ + τ_x) * ‖P.A t‖ * Real.sqrt ((T + 1 : ℝ) *
        ((∑ s : Fin T, ‖(P.A s).toEuclideanLin (deltaX seq k s)‖ ^ 2) +
          ‖deltaZ θ τ_z seq k‖ ^ 2)) := by
  have hmem := P.subproblem_stationarity_mem_neg_normalCone hft hseq hk
  have hd_le := P.dualResidual_le_norm_sub t ((seq k).x t) (seq k).lam hmem
  let w : DualVec m := ρ • P.couplingMapExcept t (deltaX seq k) + ρ • deltaZ θ τ_z seq k -
    τ_x • (P.A t).toEuclideanLin (deltaX seq k t)
  have hdiff_eq : gradient (P.f t) ((seq k).x t) + adjointMulVec (P.A t) (seq k).lam -
      (gradient (P.f t) ((seq k).x t) + adjointMulVec (P.A t) (seq k).lam -
        ρ • adjointMulVec (P.A t) (P.couplingMapExcept t (deltaX seq k)) -
        ρ • adjointMulVec (P.A t) (deltaZ θ τ_z seq k) +
        τ_x • adjointMulVec (P.A t) ((P.A t).toEuclideanLin (deltaX seq k t))) =
      adjointMulVec (P.A t) w := by
    simp only [w, map_sub, map_add, map_smul]; abel
  rw [hdiff_eq] at hd_le
  have hw_norm : ‖w‖ ≤ ρ * ‖P.couplingMapExcept t (deltaX seq k)‖ + ρ * ‖deltaZ θ τ_z seq k‖ +
      τ_x * ‖(P.A t).toEuclideanLin (deltaX seq k t)‖ := by
    calc ‖w‖
        ≤ ‖ρ • P.couplingMapExcept t (deltaX seq k) + ρ • deltaZ θ τ_z seq k‖ +
            ‖τ_x • (P.A t).toEuclideanLin (deltaX seq k t)‖ := norm_sub_le _ _
      _ ≤ ‖ρ • P.couplingMapExcept t (deltaX seq k)‖ + ‖ρ • deltaZ θ τ_z seq k‖ +
            ‖τ_x • (P.A t).toEuclideanLin (deltaX seq k t)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, abs_of_nonneg hτx]
  have h1 : P.dualResidual t ((seq k).x t) (seq k).lam ≤
      ‖P.A t‖ * (ρ * ‖P.couplingMapExcept t (deltaX seq k)‖ + ρ * ‖deltaZ θ τ_z seq k‖ +
        τ_x * ‖(P.A t).toEuclideanLin (deltaX seq k t)‖) :=
    hd_le.trans ((norm_adjointMulVec_le (P.A t) w).trans
      (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)))
  refine ⟨h1, h1.trans ?_⟩
  rw [mul_comm (ρ + τ_x) ‖P.A t‖, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  let a : Fin T → ℝ := fun s ↦ ‖(P.A s).toEuclideanLin (deltaX seq k s)‖
  have hex_norm : ‖P.couplingMapExcept t (deltaX seq k)‖ ≤ ∑ s ∈ Finset.univ.erase t, a s := by
    rw [BlockProblem.couplingMapExcept_apply]
    exact norm_sum_le _ _
  have hsum_erase : a t + ∑ s ∈ Finset.univ.erase t, a s = ∑ s : Fin T, a s :=
    Finset.add_sum_erase Finset.univ a (Finset.mem_univ t)
  have ha_nonneg : 0 ≤ ∑ s ∈ Finset.univ.erase t, a s :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hat_nonneg : 0 ≤ a t := norm_nonneg _
  have hdz_nonneg : 0 ≤ ‖deltaZ θ τ_z seq k‖ := norm_nonneg _
  have hlin_le : ρ * ‖P.couplingMapExcept t (deltaX seq k)‖ + ρ * ‖deltaZ θ τ_z seq k‖ +
      τ_x * a t ≤ (ρ + τ_x) * ((∑ s : Fin T, a s) + ‖deltaZ θ τ_z seq k‖) := by
    have h0 : ρ * ‖P.couplingMapExcept t (deltaX seq k)‖ ≤ ρ * ∑ s ∈ Finset.univ.erase t, a s :=
      mul_le_mul_of_nonneg_left hex_norm hρ.le
    nlinarith [hsum_erase, ha_nonneg, hat_nonneg, hdz_nonneg]
  refine hlin_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let v : Option (Fin T) → ℝ := fun o ↦ o.elim ‖deltaZ θ τ_z seq k‖ a
  have hcs : (∑ o ∈ (Finset.univ : Finset (Option (Fin T))), v o) ^ 2 ≤
      ((Finset.univ : Finset (Option (Fin T))).card : ℝ) *
        ∑ o ∈ (Finset.univ : Finset (Option (Fin T))), (v o) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.univ : Finset (Option (Fin T))).card : ℝ) = (T : ℝ) + 1 := by
    simp [Fintype.card_option]
  have hv_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin T))), v o =
      (∑ s : Fin T, a s) + ‖deltaZ θ τ_z seq k‖ := by
    simp [v, Fintype.sum_option, add_comm]
  have hv_sq : ∑ o ∈ (Finset.univ : Finset (Option (Fin T))), (v o) ^ 2 =
      (∑ s : Fin T, (a s) ^ 2) + ‖deltaZ θ τ_z seq k‖ ^ 2 := by
    simp [v, Fintype.sum_option, add_comm]
  rw [hcard, hv_sum, hv_sq] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- **Dual residual bound** (repaired Proposition 2, `global_convergence.tex:204-210`, with
$\Phi^0 - \Phi^K$ for all $K \ge 1$). -/
theorem BlockProblem.exists_dual_residual_bound (P : BlockProblem T n m)
    (hP : P.HasStandingAssumptions)
    {ρ θ τ_x τ_z : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hτx : 0 ≤ τ_x) (hτz : 0 < τ_z)
    (hηx : 0 < etaX T ρ τ_x) (hηz : 0 < etaZ θ ρ τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧
      ∀ t : Fin T, P.dualResidual t ((seq j).x t) (seq j).lam ≤
        (ρ + τ_x) * ‖P.A t‖ *
          Real.sqrt (((T + 1 : ℝ) *
            (P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K)) /
              ((K : ℝ) * min (etaX T ρ τ_x) (etaZ θ ρ τ_z))) := by
  obtain ⟨j, hj1, hjK, _, _, hjoint⟩ :=
    P.exists_delta_x_delta_z_bounds hP.one_le_blocks hρ hθ hτz hηx hηz hseq hK
  refine ⟨j, hj1, hjK, fun t ↦ ?_⟩
  have hd := (P.dualResidual_le_of_step (hP.contDiff_f t) hρ hτx hseq hj1).2
  refine hd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hjoint (by positivity)

end ResidualBounds

end

end Papers.arxiv_2112_09027
