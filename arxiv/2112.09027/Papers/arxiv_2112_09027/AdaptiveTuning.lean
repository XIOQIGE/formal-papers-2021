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

public import Papers.arxiv_2112_09027.GlobalConvergence

/-!
# Global Iteration Complexity and Adaptive Parameter Tuning (Theorem 1, Remark 1, Algorithm 2)

Main-text global convergence complexity theorems (`algorithm.tex` §2.2), perturbation residuals
(`algorithm.tex` §2.3), and the adaptive parameter tuning scheme (`algorithm.tex` §2.4):

1. **Theorem 1 and Remark 1** (`BlockProblem.global_convergence_bounds`,
   `BlockProblem.global_convergence_complexity_of_lyapunovZero_le`,
   `BlockProblem.global_convergence_complexity_of_isFeasible_init`,
   `BlockProblem.penalized_stationarity_complexity_inv_sq`): finite-horizon primal/dual residual
   bounds, $O(\varepsilon^{-4})$ complexity for problem (1), and $O(\varepsilon^{-2})$ complexity
   for the quadratic-slack formulation (2).
2. **Primal and dual perturbation vectors** (`BlockProblem.primalPerturb`,
   `BlockProblem.dualPerturbX`, `dualPerturbZ`) and $\ell^\infty$-to-$\ell^2$ residual comparison
   (`norm_ofLp_le_norm`).
3. **Algorithm 2: Adaptive distributed proximal Jacobi scheme** (`AdaptiveTuningConfig`,
   `AdaptiveTuningState`, `AdaptiveTuningConfig.IsValid`, `AdaptiveTuningConfig.initState`,
   `AdaptiveTuningConfig.nextState`, `AdaptiveTuningConfig.ShouldStop`,
   `BlockProblem.IsAdaptiveJacobiSeq`) together with exact parameter invariants, cap/ratio
   identities (`etaX_at_cap`, `etaZ_at_omega_thirty_two`), finite parameter stabilization once
   $\theta$ stabilizes (`AdaptiveTuningConfig.eventually_const_state_of_theta_const`), and
   post-stabilization $O(\varepsilon^{-4})$ stationarity
   (`BlockProblem.exists_stationary_of_adaptive_stabilized`).

## Source correspondence

- Theorem 1 (`\label{theorem:global_convergence}`, `algorithm.tex:65-86`):
  `BlockProblem.global_convergence_bounds`,
  `BlockProblem.global_convergence_complexity_of_lyapunovZero_le`,
  `BlockProblem.global_convergence_complexity_of_isFeasible_init`.
- Remark 1 (`\label{rem:global_convergence}`, `algorithm.tex:91-94`):
  `BlockProblem.penalized_stationarity_complexity_inv_sq`.
- Perturbation definitions (15a)–(15c) (`\label{eq:perturbation}`, `algorithm.tex:150-156`):
  `BlockProblem.primalPerturb`, `BlockProblem.dualPerturbX`, `dualPerturbZ`.
- Algorithm 2 and adaptive tuning analysis (`\label{algo:tuning}`, `algorithm.tex:185-237`):
  `AdaptiveTuningConfig`, `AdaptiveTuningState`, `AdaptiveTuningConfig.initState`,
  `AdaptiveTuningConfig.nextState`, `AdaptiveTuningConfig.ShouldStop`,
  `BlockProblem.IsAdaptiveJacobiSeq`, `etaX_at_cap`, `etaZ_at_omega_thirty_two`,
  `BlockProblem.not_lyapunov_trigger_of_eta_nonneg`,
  `AdaptiveTuningConfig.eventually_const_state_of_theta_const`,
  `BlockProblem.exists_stationary_of_adaptive_stabilized`.

## Formalization notes

1. In the dual residual bound of Theorem 1 (`algorithm.tex:75`), summing $\Delta\Phi^k$ over
   $k \in \{1, \dots, K\}$ yields $\Phi^0 - \Phi^K$ rather than $\Phi^1 - \Phi^K$ (see
   `ErrataWitnesses.lean`).
2. In the second part of Theorem 1 (`algorithm.tex:77-86`), achieving $O(\varepsilon)$-stationarity
   in $K = O(\varepsilon^{-4})$ iterations requires an $\varepsilon$-uniform bound $\Phi^0 \le C_0$
   (which holds unconditionally whenever $A x^0 = b$, $z^0 = 0$, and $\|\lambda^0\| \le M_\lambda$;
   see `BlockProblem.global_convergence_complexity_of_isFeasible_init` and `ErrataWitnesses.lean`).
   At $T = 1$, $\tau_x = 256(T-1)\varepsilon^{-2} = 0$ and $\eta_x = 0$, and $O(\varepsilon^{-4})$
   complexity still holds.
3. Equation (15b) (`algorithm.tex:153`) prints $-\rho A_t^\top \Delta z^k$ where the derivation in
   `local_convergence.tex:65-69, 297, 314` requires $+\rho A_t^\top \Delta z^k$;
   `BlockProblem.dualPerturbX` uses the mathematically valid $+$ sign.
-/

public section

namespace Papers.arxiv_2112_09027

open Filter Set
open scoped Topology BigOperators Matrix InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Global Convergence Theorem (Theorem 1) and Penalty Complexity (Remark 1) -/

section MainGlobalConvergence

variable {T : ℕ} {n : Fin T → ℕ} {m : ℕ}

private lemma lyapunovSeq_anti_from_zero (P : BlockProblem T n m)
    (hP : P.HasStandingAssumptions) {ρ θ τ_x τ_z : ℝ}
    (hρ : 0 < ρ) (hθ : 0 < θ) (hτx : 0 ≤ τ_x) (hτz : 0 < τ_z)
    (hηx : 0 ≤ etaX T ρ τ_x) (hηz : 0 ≤ etaZ θ ρ τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    {a b : ℕ} (hab : a ≤ b) :
    P.lyapunovSeq ρ θ τ_x τ_z seq b ≤ P.lyapunovSeq ρ θ τ_x τ_z seq a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih =>
      have hstep := (P.lyapunovSeq_ge_lowerBound hP hρ hθ hτx hτz hηx hηz hseq (Nat.succ_pos r)).2
      simpa using hstep.trans ih

/-- **Theorem 1, Part 1: Finite-horizon global convergence bounds** (`algorithm.tex:65-76`),
establishing that a single iterate $j \in \{1, \dots, K\}$ simultaneously satisfies the literal
primal residual bound (in terms of $\Phi^1 - \hat\Phi$) and the repaired dual residual bound (in
terms of $\Phi^0 - \Phi^K$, both with the sharp factor $(T + 1)$ of Proposition 2 and the factor
$2(T + 1)$ of Theorem 1). -/
theorem BlockProblem.global_convergence_bounds (P : BlockProblem T n m)
    (hP : P.HasStandingAssumptions)
    {ρ θ τ_x τ_z : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hτx : 0 < τ_x) (hτz : 0 < τ_z)
    (hηx : 0 < etaX T ρ τ_x) (hηz : 0 < etaZ θ ρ τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧
      P.primalResidual (seq j).x ≤
        Real.sqrt ((2 * (P.lyapunovSeq ρ θ τ_x τ_z seq 1 - P.lyapunovLowerBound) / θ) *
          (1 + 2 * (θ + τ_z) ^ 2 / ((K : ℝ) * etaZ θ ρ τ_z * ρ))) ∧
      (∀ t : Fin T, P.dualResidual t ((seq j).x t) (seq j).lam ≤
        (ρ + τ_x) * ‖P.A t‖ *
          Real.sqrt (((T + 1 : ℝ) *
            (P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K)) /
              ((K : ℝ) * min (etaX T ρ τ_x) (etaZ θ ρ τ_z)))) ∧
      (∀ t : Fin T, P.dualResidual t ((seq j).x t) (seq j).lam ≤
        (ρ + τ_x) * ‖P.A t‖ *
          Real.sqrt ((2 * (T + 1 : ℝ) *
            (P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K)) /
              ((K : ℝ) * min (etaX T ρ τ_x) (etaZ θ ρ τ_z)))) := by
  obtain ⟨j, hj1, hjK, _, _, hjoint⟩ :=
    P.exists_delta_x_delta_z_bounds hP.one_le_blocks hρ hθ hτz hηx hηz hseq hK
  refine ⟨j, hj1, hjK, ?_, ?_, ?_⟩
  · have hpr := P.primalResidual_sq_le_lyapunovSeq hP hρ hθ hτx.le hτz hηz hseq hj1
    have hmono := lyapunovSeq_anti_from_zero P hP hρ hθ hτx.le hτz hηx.le hηz.le hseq hj1
    have hdiff_nonneg : 0 ≤ P.lyapunovSeq ρ θ τ_x τ_z seq 1 - P.lyapunovLowerBound :=
      sub_nonneg.2 (P.lyapunovSeq_ge_lowerBound hP hρ hθ hτx.le hτz hηx.le hηz.le hseq le_rfl).1
    have hsq_le : P.primalResidual (seq j).x ^ 2 ≤
        2 * (P.lyapunovSeq ρ θ τ_x τ_z seq 1 - P.lyapunovLowerBound) / θ := by
      rw [le_div_iff₀ hθ]; linarith
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
    have hextra_ge : 1 ≤ 1 + 2 * (θ + τ_z) ^ 2 / ((K : ℝ) * etaZ θ ρ τ_z * ρ) :=
      le_add_of_nonneg_right (by positivity)
    exact Real.le_sqrt_of_sq_le (hsq_le.trans
      (le_mul_of_one_le_right (by positivity) hextra_ge))
  · intro t
    have hd := (P.dualResidual_le_of_step (hP.contDiff_f t) hρ hτx.le hseq hj1).2
    refine hd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hjoint (by positivity)
  · intro t
    have hd := (P.dualResidual_le_of_step (hP.contDiff_f t) hρ hτx.le hseq hj1).2
    refine hd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    have hnonneg : 0 ≤ (P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K) /
        ((K : ℝ) * min (etaX T ρ τ_x) (etaZ θ ρ τ_z)) :=
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)).trans hjoint
    rw [mul_assoc 2, mul_div_assoc, mul_div_assoc]
    calc (T + 1 : ℝ) * ((∑ s : Fin T, ‖(P.A s).toEuclideanLin (deltaX seq j s)‖ ^ 2) +
          ‖deltaZ θ τ_z seq j‖ ^ 2)
        ≤ (T + 1 : ℝ) * ((P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K) /
            ((K : ℝ) * min (etaX T ρ τ_x) (etaZ θ ρ τ_z))) :=
          mul_le_mul_of_nonneg_left hjoint (by positivity)
      _ ≤ 2 * ((T + 1 : ℝ) *
            ((P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K) /
              ((K : ℝ) * min (etaX T ρ τ_x) (etaZ θ ρ τ_z)))) := by
          nlinarith [(by positivity : (0 : ℝ) ≤ T + 1)]

/-- **Theorem 1, Part 2: $O(\varepsilon^{-4})$ iteration complexity under bounded initial Lyapunov
energy** (`algorithm.tex:77-86`, valid for all $T \ge 1$ including $T = 1$ with $\tau_x = 0$):
for every $\varepsilon$-independent energy bound $C_0 \in \mathbb{R}$, there exists $C \ge 0$ such
that for every $\varepsilon \in (0, 1)$, under the paper's exact parameter schedule
$\theta = \varepsilon^{-2}$, $\rho = 64\varepsilon^{-2}$, $\tau_x = 256(T-1)\varepsilon^{-2}$,
$\tau_z = 2\varepsilon^{-2}$, every Jacobi sequence with $\Phi^0 \le C_0$ achieves
$\min_{1 \le j \le K} \max\{\pi^j, \max_t \delta_t^j\} \le C \varepsilon$ for all
$K \ge \lceil \varepsilon^{-4}\rceil$. -/
theorem BlockProblem.global_convergence_complexity_of_lyapunovZero_le (P : BlockProblem T n m)
    (hP : P.HasStandingAssumptions) (C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      let θ : ℝ := 1 / ε ^ 2
      let ρ : ℝ := 64 / ε ^ 2
      let τ_x : ℝ := 256 * ((T : ℝ) - 1) / ε ^ 2
      let τ_z : ℝ := 2 / ε ^ 2
      ∀ seq : ℕ → BlockIterate T n m, P.IsJacobiSeq ρ θ τ_x τ_z seq →
        P.lyapunovSeq ρ θ τ_x τ_z seq 0 ≤ C₀ →
        ∀ K : ℕ, Nat.ceil (1 / ε ^ 4) ≤ K →
          ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧
            P.primalResidual (seq j).x ≤ C * ε ∧
            ∀ t : Fin T, P.dualResidual t ((seq j).x t) (seq j).lam ≤ C * ε := by
  let Δ₀ : ℝ := max (C₀ - P.lyapunovLowerBound) 0
  let normA : ℝ := ∑ s : Fin T, ‖P.A s‖
  let C_pr : ℝ := Real.sqrt (2 * Δ₀)
  let C_du : ℝ := 256 * (T : ℝ) * normA * Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / 7)
  refine ⟨max C_pr C_du, le_max_of_le_left (Real.sqrt_nonneg _), ?_⟩
  intro ε hε hε1 θ ρ τ_x τ_z seq hseq hPhi0 K hK_ceil
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε4 : 0 < ε ^ 4 := by positivity
  have hθ : 0 < θ := div_pos one_pos hε2
  have hρ : 0 < ρ := div_pos (by norm_num) hε2
  have hT_ge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hP.one_le_blocks
  have hτx : 0 ≤ τ_x := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hT_ge1)) hε2.le
  have hτz : 0 < τ_z := div_pos (by norm_num) hε2
  have hηx_eq : etaX T ρ τ_x = 32 * ((T : ℝ) - 1) / ε ^ 2 := by
    simp only [etaX_apply, τ_x, ρ]; field_simp [hε2.ne']; ring
  have hηx_nonneg : 0 ≤ etaX T ρ τ_x := by
    rw [hηx_eq]; exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hT_ge1)) hε2.le
  have hηz_eq : etaZ θ ρ τ_z = (7 / 32 : ℝ) / ε ^ 2 := by
    simp only [etaZ_apply, θ, ρ, τ_z]; field_simp [hε2.ne']; ring
  have hηz_pos : 0 < etaZ θ ρ τ_z := by rw [hηz_eq]; positivity
  have hK1 : 1 ≤ K :=
    Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.ceil_pos.2 (div_pos one_pos hε4)) hK_ceil)
  have hK_real : 1 / ε ^ 4 ≤ (K : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hK_ceil)
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le (div_pos one_pos hε4) hK_real
  have hinv_sqrtK : 1 / (ε * Real.sqrt K) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hε (Real.sqrt_pos.2 hK_pos))]
    have h1 : 1 / ε ^ 2 ≤ Real.sqrt K := by
      rw [Real.le_sqrt (by positivity) hK_pos.le]
      exact (le_of_eq (by ring : ((1 : ℝ) / ε ^ 2) ^ 2 = 1 / ε ^ 4)).trans hK_real
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    have hlhs : ε ^ 2 * (1 / ε ^ 2) = 1 := by field_simp [hε2.ne']
    rw [hlhs] at h2; nlinarith
  have hPhiK_ge : P.lyapunovLowerBound ≤ P.lyapunovSeq ρ θ τ_x τ_z seq K :=
    (P.lyapunovSeq_ge_lowerBound hP hρ hθ hτx hτz hηx_nonneg hηz_pos.le hseq hK1).1
  have hdiff_le : P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K ≤ Δ₀ :=
    (by linarith : P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K ≤
      C₀ - P.lyapunovLowerBound).trans (le_max_left _ _)
  have hpr_all : ∀ j : ℕ, 1 ≤ j → P.primalResidual (seq j).x ≤ (max C_pr C_du) * ε :=
    fun j hj ↦ by
      have hpr_sq := P.primalResidual_sq_le_lyapunovSeq hP hρ hθ hτx hτz hηz_pos hseq hj
      have hmono0 :=
        lyapunovSeq_anti_from_zero P hP hρ hθ hτx hτz hηx_nonneg hηz_pos.le hseq (Nat.zero_le j)
      have hsq_le : P.primalResidual (seq j).x ^ 2 ≤ (C_pr * ε) ^ 2 := by
        dsimp only [C_pr]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (le_max_right _ _))]
        have h1 : P.lyapunovSeq ρ θ τ_x τ_z seq j - P.lyapunovLowerBound ≤ Δ₀ :=
          (by linarith : P.lyapunovSeq ρ θ τ_x τ_z seq j - P.lyapunovLowerBound ≤
            C₀ - P.lyapunovLowerBound).trans (le_max_left _ _)
        have hθ_eps : (θ / 2) * ε ^ 2 = 1 / 2 := by dsimp [θ]; field_simp [hε2.ne']
        have hmul := mul_le_mul_of_nonneg_right hpr_sq hε2.le
        nlinarith [hmul, hθ_eps, mul_le_mul_of_nonneg_right h1 hε2.le]
      exact ((abs_le_of_sq_le_sq' hsq_le (mul_nonneg (Real.sqrt_nonneg _) hε.le)).2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)
  have hnormA_le : ∀ t : Fin T, ‖P.A t‖ ≤ normA := fun t ↦
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ t)
  rcases eq_or_lt_of_le hP.one_le_blocks with hT_eq | hT_gt1
  · have hT1 : T = 1 := hT_eq.symm
    have hτx0 : τ_x = 0 := by simp [τ_x, hT1]
    obtain ⟨j, hj1, hjK, hdz_bound⟩ := P.exists_delta_z_bound_of_etaX_nonneg hP.one_le_blocks
      hρ hθ hτz hηx_nonneg hηz_pos hseq hK1
    refine ⟨j, hj1, hjK, hpr_all j hj1, fun t ↦ ?_⟩
    have hd1 := (P.dualResidual_le_of_step (hP.contDiff_f t) hρ hτx hseq hj1).1
    have hex0 : P.couplingMapExcept t (deltaX seq j) = 0 := by
      rw [BlockProblem.couplingMapExcept_apply]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      exfalso; apply Finset.ne_of_mem_erase hs; subst hT1; exact Subsingleton.elim s t
    rw [hex0, norm_zero, mul_zero, zero_add, hτx0, zero_mul, add_zero] at hd1
    have hdz_sq : ‖deltaZ θ τ_z seq j‖ ^ 2 ≤ (32 * Δ₀ * ε ^ 2) / (7 * (K : ℝ)) := by
      have h1 : ‖deltaZ θ τ_z seq j‖ ^ 2 ≤
          (P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K) /
            ((K : ℝ) * etaZ θ ρ τ_z) :=
        (le_add_of_nonneg_right (sq_nonneg _)).trans hdz_bound
      rw [hηz_eq] at h1
      refine h1.trans ((div_le_div_of_nonneg_right hdiff_le (by positivity)).trans (le_of_eq ?_))
      field_simp [hε2.ne', hK_pos.ne']
    have hdz_le : ‖deltaZ θ τ_z seq j‖ ≤
        Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / 7) * (ε / Real.sqrt K) := by
      have hsq' : ‖deltaZ θ τ_z seq j‖ ^ 2 ≤
          (Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / 7) * (ε / Real.sqrt K)) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hK_pos.le]
        refine hdz_sq.trans ?_
        rw [div_mul_div_comm]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hΔε : 0 ≤ Δ₀ * ε ^ 2 :=
          mul_nonneg (le_max_right (C₀ - P.lyapunovLowerBound) 0) hε2.le
        have hT0 : (0 : ℝ) ≤ T := by positivity
        nlinarith
      exact (abs_le_of_sq_le_sq' hsq' (by positivity)).2
    calc P.dualResidual t ((seq j).x t) (seq j).lam
        ≤ normA * ((64 / ε ^ 2) *
            (Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / 7) * (ε / Real.sqrt K))) :=
          hd1.trans (mul_le_mul (hnormA_le t) (mul_le_mul_of_nonneg_left hdz_le hρ.le)
            (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      _ = (64 * normA * Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / 7)) *
            (1 / (ε * Real.sqrt K)) := by field_simp [hε.ne', (Real.sqrt_pos.2 hK_pos).ne']
      _ ≤ C_du * ε := by
          have h64 : 64 * normA * Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / 7) ≤ C_du := by
            dsimp only [C_du]
            rw [hT1]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num)
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (Real.sqrt_nonneg _)
          exact mul_le_mul h64 hinv_sqrtK (by positivity) (by dsimp [C_du]; positivity)
      _ ≤ (max C_pr C_du) * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le
  · have hT_ge2 : (2 : ℝ) ≤ T := by exact_mod_cast hT_gt1
    have hηx_pos : 0 < etaX T ρ τ_x := by rw [hηx_eq]; exact div_pos (by linarith) hε2
    have hmin_eq : min (etaX T ρ τ_x) (etaZ θ ρ τ_z) = (7 / 32 : ℝ) / ε ^ 2 := by
      rw [hηx_eq, hηz_eq, min_eq_right]
      exact div_le_div_of_nonneg_right (by linarith) hε2.le
    obtain ⟨j, hj1, hjK, hdu⟩ :=
      P.exists_dual_residual_bound hP hρ hθ hτx hτz hηx_pos hηz_pos hseq hK1
    refine ⟨j, hj1, hjK, hpr_all j hj1, fun t ↦ ?_⟩
    have hρτ_le : ρ + τ_x ≤ 256 * (T : ℝ) / ε ^ 2 := by
      dsimp [ρ, τ_x]; rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hε2.le
    have hrad_le : ((T + 1 : ℝ) *
          (P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K)) /
            ((K : ℝ) * min (etaX T ρ τ_x) (etaZ θ ρ τ_z)) ≤
        (32 * ((T : ℝ) + 1) * Δ₀ / 7) * (ε / Real.sqrt K) ^ 2 := by
      rw [hmin_eq, div_pow, Real.sq_sqrt hK_pos.le]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiff_le (by positivity)) (by positivity)).trans (le_of_eq ?_)
      field_simp [hε2.ne', hK_pos.ne']
    have hsqrt_le : Real.sqrt (((T + 1 : ℝ) *
          (P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K)) /
            ((K : ℝ) * min (etaX T ρ τ_x) (etaZ θ ρ τ_z))) ≤
        Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / 7) * (ε / Real.sqrt K) := by
      refine (Real.sqrt_le_sqrt hrad_le).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc P.dualResidual t ((seq j).x t) (seq j).lam
        ≤ ((256 * (T : ℝ) / ε ^ 2) * normA) *
            (Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / 7) * (ε / Real.sqrt K)) :=
          (hdu t).trans (mul_le_mul
            (mul_le_mul hρτ_le (hnormA_le t) (norm_nonneg _) (by positivity))
            hsqrt_le (Real.sqrt_nonneg _) (by positivity))
      _ = C_du * (1 / (ε * Real.sqrt K)) := by
          dsimp [C_du]; field_simp [hε.ne', (Real.sqrt_pos.2 hK_pos).ne']
      _ ≤ C_du * ε := mul_le_mul_of_nonneg_left hinv_sqrtK (by dsimp [C_du]; positivity)
      _ ≤ (max C_pr C_du) * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le

/-- **Unconditional $O(\varepsilon^{-4})$ complexity from a coupling-feasible initialization**:
if $(x^0, z^0, \lambda^0)$ satisfies $x^0$ feasible ($A x^0 = b, x_t^0 \in X_t$), $z^0 = 0$, and
$\|\lambda^0\| \le M_\lambda$, then $\Phi^0$ is uniformly bounded independently of
$\varepsilon \in (0, 1)$, so the paper's schedule achieves $O(\varepsilon)$-stationarity in
$K \ge \lceil \varepsilon^{-4}\rceil$ iterations. -/
theorem BlockProblem.global_convergence_complexity_of_isFeasible_init (P : BlockProblem T n m)
    (hP : P.HasStandingAssumptions) {x₀ : BlockVec n} (hx₀ : P.IsFeasible x₀) (M_lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      let θ : ℝ := 1 / ε ^ 2
      let ρ : ℝ := 64 / ε ^ 2
      let τ_x : ℝ := 256 * ((T : ℝ) - 1) / ε ^ 2
      let τ_z : ℝ := 2 / ε ^ 2
      ∀ seq : ℕ → BlockIterate T n m, P.IsJacobiSeq ρ θ τ_x τ_z seq →
        (seq 0).x = x₀ → (seq 0).z = 0 → ‖(seq 0).lam‖ ≤ M_lam →
        ∀ K : ℕ, Nat.ceil (1 / ε ^ 4) ≤ K →
          ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧
            P.primalResidual (seq j).x ≤ C * ε ∧
            ∀ t : Fin T, P.dualResidual t ((seq j).x t) (seq j).lam ≤ C * ε := by
  let C₀ : ℝ := (∑ t : Fin T, P.f t (x₀ t)) + M_lam ^ 2 / 8
  obtain ⟨C, hC, hmain⟩ := P.global_convergence_complexity_of_lyapunovZero_le hP C₀
  refine ⟨C, hC, fun ε hε hε1 seq hseq hx hz hlam K hK ↦
    hmain ε hε hε1 seq hseq ?_ K hK⟩
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε2_le : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1.le
  have hτz_pos : (0 : ℝ) < 2 / ε ^ 2 := div_pos (by norm_num) hε2_pos
  have hcoup0 : P.couplingMap x₀ - P.b = 0 := sub_eq_zero.2 hx₀.2
  rw [BlockProblem.lyapunovSeq_zero, BlockProblem.augLag_apply, hx, hz, add_zero, hcoup0]
  simp only [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, inner_zero_right, smul_zero,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hτz_pos]
  have hterm : (2 / ε ^ 2 / 4) * ((2 / ε ^ 2)⁻¹ * ‖(seq 0).lam‖) ^ 2 =
      (ε ^ 2 / 8) * ‖(seq 0).lam‖ ^ 2 := by
    field_simp [hε2_pos.ne']; ring
  rw [hterm]
  have hlam_sq : ‖(seq 0).lam‖ ^ 2 ≤ M_lam ^ 2 := by
    simpa [sq] using mul_self_le_mul_self (norm_nonneg _) hlam
  dsimp only [C₀]
  nlinarith [sq_nonneg ‖(seq 0).lam‖]

/-- **Remark 1: $O(\varepsilon^{-2})$ iteration complexity for the penalized formulation**
(`algorithm.tex:91-94`): for any fixed penalty parameter $\theta > 0$ (when the problem already
has the quadratic-slack structure of formulation (2), avoiding $O(\varepsilon^{-2})$ penalty
weights), the $O(1)$ parameter choice $\rho = 64\theta$, $\tau_x = 256(T-1)\theta$,
$\tau_z = 2\theta$ yields an iterate $j \in \{1, \dots, K\}$ achieving $O(\varepsilon)$ penalized
KKT residuals ($\|A x^j + z^j - b\| \le C\varepsilon$,
$\|\theta z^j + \lambda^j\| \le C\varepsilon$, and $\delta_t(x_t^j, \lambda^j) \le C\varepsilon$)
in $K \ge \lceil \varepsilon^{-2}\rceil$ iterations. -/
theorem BlockProblem.penalized_stationarity_complexity_inv_sq (P : BlockProblem T n m)
    (hP : P.HasStandingAssumptions) {θ : ℝ} (hθ : 0 < θ) (C₀ : ℝ) :
    let ρ : ℝ := 64 * θ
    let τ_x : ℝ := 256 * ((T : ℝ) - 1) * θ
    let τ_z : ℝ := 2 * θ
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ seq : ℕ → BlockIterate T n m, P.IsJacobiSeq ρ θ τ_x τ_z seq →
        P.lyapunovSeq ρ θ τ_x τ_z seq 0 ≤ C₀ →
        ∀ K : ℕ, Nat.ceil (1 / ε ^ 2) ≤ K →
          ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧
            ‖P.couplingMap (seq j).x + (seq j).z - P.b‖ ≤ C * ε ∧
            ‖θ • (seq j).z + (seq j).lam‖ ≤ C * ε ∧
            ∀ t : Fin T, P.dualResidual t ((seq j).x t) (seq j).lam ≤ C * ε := by
  intro ρ τ_x τ_z
  let Δ₀ : ℝ := max (C₀ - P.lyapunovLowerBound) 0
  let normA : ℝ := ∑ s : Fin T, ‖P.A s‖
  let S_z : ℝ := Real.sqrt (32 * Δ₀ / (7 * θ))
  let C_p : ℝ := (3 / 32 : ℝ) * S_z
  let C_z : ℝ := 2 * θ * S_z
  let C_d : ℝ := 256 * (T : ℝ) * θ * normA * Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / (7 * θ))
  refine ⟨max C_p (max C_z C_d), le_max_of_le_left (by positivity), ?_⟩
  intro ε hε _ seq hseq hPhi0 K hK_ceil
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hT_ge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hP.one_le_blocks
  have hτx : 0 ≤ τ_x := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hT_ge1)) hθ.le
  have hτz : 0 < τ_z := by dsimp [τ_z]; positivity
  have hηx_eq : etaX T ρ τ_x = 32 * ((T : ℝ) - 1) * θ := by simp [etaX_apply, τ_x, ρ]; ring
  have hηx_nonneg : 0 ≤ etaX T ρ τ_x := by
    rw [hηx_eq]; exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hT_ge1)) hθ.le
  have hηz_eq : etaZ θ ρ τ_z = (7 / 32 : ℝ) * θ := by
    simp only [etaZ_apply, ρ, τ_z]; field_simp [hθ.ne']; ring
  have hηz_pos : 0 < etaZ θ ρ τ_z := by rw [hηz_eq]; positivity
  have hK1 : 1 ≤ K :=
    Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.ceil_pos.2 (div_pos one_pos hε2)) hK_ceil)
  have hK_real : 1 / ε ^ 2 ≤ (K : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hK_ceil)
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le (div_pos one_pos hε2) hK_real
  have hinv_sqrtK : 1 / Real.sqrt K ≤ ε := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hK_pos)]
    have h1 : 1 / ε ≤ Real.sqrt K := by
      rw [Real.le_sqrt (by positivity) hK_pos.le, div_pow, one_pow]
      exact hK_real
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    rw [mul_one_div_cancel hε.ne'] at h2; linarith
  have hPhiK_ge : P.lyapunovLowerBound ≤ P.lyapunovSeq ρ θ τ_x τ_z seq K :=
    (P.lyapunovSeq_ge_lowerBound hP hρ hθ hτx hτz hηx_nonneg hηz_pos.le hseq hK1).1
  have hdiff_le : P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K ≤ Δ₀ :=
    (by linarith : P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K ≤
      C₀ - P.lyapunovLowerBound).trans (le_max_left _ _)
  have hdenom : τ_z + ρ + θ ≠ 0 := by linarith
  have hpz_from_dz : ∀ j : ℕ, 1 ≤ j →
      ‖deltaZ θ τ_z seq j‖ ^ 2 + ‖deltaZ θ τ_z seq (j - 1)‖ ^ 2 ≤ S_z ^ 2 / (K : ℝ) →
      ‖P.couplingMap (seq j).x + (seq j).z - P.b‖ ≤ (max C_p (max C_z C_d)) * ε ∧
        ‖θ • (seq j).z + (seq j).lam‖ ≤ (max C_p (max C_z C_d)) * ε := by
    intro j hj hdz_sum
    have hsum_le : ‖deltaZ θ τ_z seq j‖ ^ 2 + ‖deltaZ θ τ_z seq (j - 1)‖ ^ 2 ≤
        (S_z / Real.sqrt K) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hK_pos.le]; exact hdz_sum
    have hdz_curr : ‖deltaZ θ τ_z seq j‖ ≤ S_z / Real.sqrt K :=
      (abs_le_of_sq_le_sq' ((le_add_of_nonneg_right (sq_nonneg _)).trans hsum_le)
        (by positivity)).2
    rcases j with _ | r
    · omega
    have hcoup_eq : P.couplingMap (seq (r + 1)).x + (seq (r + 1)).z - P.b =
        ρ⁻¹ • deltaLam seq (r + 1) := by
      have hd : deltaLam seq (r + 1) =
          ρ • (P.couplingMap (seq (r + 1)).x + (seq (r + 1)).z - P.b) := by
        simp [deltaLam_succ, (hseq.step r).lam_eq]
      rw [hd, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    have hdlam_eq := P.deltaLam_eq hτz.ne' hdenom hseq (Nat.succ_pos r)
    have hdlam_norm : ‖deltaLam seq (r + 1)‖ ≤ 6 * θ * (S_z / Real.sqrt K) := by
      have hdz_prev : ‖deltaZ θ τ_z seq (r + 1 - 1)‖ ≤ S_z / Real.sqrt K :=
        (abs_le_of_sq_le_sq' ((le_add_of_nonneg_left (sq_nonneg _)).trans hsum_le)
          (by positivity)).2
      calc ‖deltaLam seq (r + 1)‖
          ≤ (θ + τ_z) * ‖deltaZ θ τ_z seq (r + 1)‖ + τ_z * ‖deltaZ θ τ_z seq (r + 1 - 1)‖ := by
            rw [hdlam_eq]
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (by linarith), abs_of_pos hτz]
        _ ≤ (θ + τ_z) * (S_z / Real.sqrt K) + τ_z * (S_z / Real.sqrt K) :=
            add_le_add (mul_le_mul_of_nonneg_left hdz_curr (by linarith))
              (mul_le_mul_of_nonneg_left hdz_prev hτz.le)
        _ = 5 * θ * (S_z / Real.sqrt K) := by
            change (θ + 2 * θ) * _ + (2 * θ) * _ = _; ring
        _ ≤ 6 * θ * (S_z / Real.sqrt K) := by
            have hnn : 0 ≤ θ * (S_z / Real.sqrt K) := by positivity
            linarith
    have hp_le : ‖P.couplingMap (seq (r + 1)).x + (seq (r + 1)).z - P.b‖ ≤ C_p * ε := by
      rw [hcoup_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
      calc ρ⁻¹ * ‖deltaLam seq (r + 1)‖
          ≤ (64 * θ)⁻¹ * (6 * θ * (S_z / Real.sqrt K)) :=
            mul_le_mul_of_nonneg_left hdlam_norm (by positivity)
        _ = C_p * (1 / Real.sqrt K) := by
            dsimp [C_p]; field_simp [hθ.ne', (Real.sqrt_pos.2 hK_pos).ne']; ring
        _ ≤ C_p * ε := mul_le_mul_of_nonneg_left hinv_sqrtK (by dsimp [C_p, S_z]; positivity)
    have hz_eq : θ • (seq (r + 1)).z + (seq (r + 1)).lam = -(τ_z • deltaZ θ τ_z seq (r + 1)) := by
      rw [P.lam_eq_neg_theta_z_sub_tauZ_deltaZ hτz.ne' hdenom hseq (r + 1)]; abel
    have hz_le : ‖θ • (seq (r + 1)).z + (seq (r + 1)).lam‖ ≤ C_z * ε := by
      rw [hz_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hτz]
      calc τ_z * ‖deltaZ θ τ_z seq (r + 1)‖
          ≤ (2 * θ) * (S_z / Real.sqrt K) := mul_le_mul_of_nonneg_left hdz_curr hτz.le
        _ = C_z * (1 / Real.sqrt K) := by dsimp [C_z]; ring
        _ ≤ C_z * ε := mul_le_mul_of_nonneg_left hinv_sqrtK (by dsimp [C_z, S_z]; positivity)
    exact ⟨hp_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le),
      hz_le.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε.le)⟩
  have hSz_bound : (P.lyapunovSeq ρ θ τ_x τ_z seq 0 - P.lyapunovSeq ρ θ τ_x τ_z seq K) /
      ((K : ℝ) * etaZ θ ρ τ_z) ≤ S_z ^ 2 / (K : ℝ) := by
    rw [hηz_eq]; dsimp [S_z]; rw [Real.sq_sqrt (by positivity)]
    refine (div_le_div_of_nonneg_right hdiff_le (by positivity)).trans (le_of_eq ?_)
    field_simp [hθ.ne', hK_pos.ne']
  have hnormA_le : ∀ t : Fin T, ‖P.A t‖ ≤ normA := fun t ↦
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ t)
  rcases eq_or_lt_of_le hP.one_le_blocks with hT_eq | hT_gt1
  · have hT1 : T = 1 := hT_eq.symm
    have hτx0 : τ_x = 0 := by simp [τ_x, hT1]
    obtain ⟨j, hj1, hjK, hdz_b⟩ := P.exists_delta_z_bound_of_etaX_nonneg hP.one_le_blocks
      hρ hθ hτz hηx_nonneg hηz_pos hseq hK1
    have hpz := hpz_from_dz j hj1 (hdz_b.trans hSz_bound)
    refine ⟨j, hj1, hjK, hpz.1, hpz.2, fun t ↦ ?_⟩
    have hd1 := (P.dualResidual_le_of_step (hP.contDiff_f t) hρ hτx hseq hj1).1
    have hex0 : P.couplingMapExcept t (deltaX seq j) = 0 := by
      rw [BlockProblem.couplingMapExcept_apply]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      exfalso; apply Finset.ne_of_mem_erase hs; subst hT1; exact Subsingleton.elim s t
    rw [hex0, norm_zero, mul_zero, zero_add, hτx0, zero_mul, add_zero] at hd1
    have hdz_le : ‖deltaZ θ τ_z seq j‖ ≤
        Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / (7 * θ)) * (1 / Real.sqrt K) := by
      have hsq1 : ‖deltaZ θ τ_z seq j‖ ^ 2 ≤ S_z ^ 2 / (K : ℝ) :=
        (le_add_of_nonneg_right (sq_nonneg _)).trans (hdz_b.trans hSz_bound)
      have hsq2 : S_z ^ 2 / (K : ℝ) ≤
          (Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / (7 * θ)) * (1 / Real.sqrt K)) ^ 2 := by
        dsimp [S_z]
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), Real.sq_sqrt hK_pos.le, ← div_eq_mul_one_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
          hK_pos.le
        nlinarith [le_max_right (C₀ - P.lyapunovLowerBound) 0, (by positivity : (0 : ℝ) ≤ T)]
      exact (abs_le_of_sq_le_sq' (hsq1.trans hsq2) (by positivity)).2
    have hd_le : P.dualResidual t ((seq j).x t) (seq j).lam ≤ C_d * ε := by
      calc P.dualResidual t ((seq j).x t) (seq j).lam
          ≤ normA * ((64 * θ) *
              (Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / (7 * θ)) * (1 / Real.sqrt K))) :=
            hd1.trans (mul_le_mul (hnormA_le t) (mul_le_mul_of_nonneg_left hdz_le hρ.le)
              (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        _ ≤ C_d * (1 / Real.sqrt K) := by
            rw [← mul_assoc, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg zero_le_one (Real.sqrt_nonneg K))
            dsimp [C_d]; rw [hT1]; norm_num
            nlinarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦ norm_nonneg (P.A s),
              Real.sqrt_nonneg (32 * (1 + 1) * Δ₀ / (7 * θ)),
              mul_nonneg hθ.le (Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦
                norm_nonneg (P.A s))]
        _ ≤ C_d * ε := mul_le_mul_of_nonneg_left hinv_sqrtK (by dsimp [C_d]; positivity)
    exact hd_le.trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε.le)
  · have hT_ge2 : (2 : ℝ) ≤ T := by exact_mod_cast hT_gt1
    have hηx_pos : 0 < etaX T ρ τ_x := by rw [hηx_eq]; exact mul_pos (by linarith) hθ
    have hmin_eq : min (etaX T ρ τ_x) (etaZ θ ρ τ_z) = (7 / 32 : ℝ) * θ := by
      rw [hηx_eq, hηz_eq, min_eq_right]
      exact mul_le_mul_of_nonneg_right (by linarith) hθ.le
    obtain ⟨j, hj1, hjK, hdz_b, _, hjoint⟩ :=
      P.exists_delta_x_delta_z_bounds hP.one_le_blocks hρ hθ hτz hηx_pos hηz_pos hseq hK1
    have hpz := hpz_from_dz j hj1 (hdz_b.trans hSz_bound)
    refine ⟨j, hj1, hjK, hpz.1, hpz.2, fun t ↦ ?_⟩
    have hd2 := (P.dualResidual_le_of_step (hP.contDiff_f t) hρ hτx hseq hj1).2
    have hρτ_le : ρ + τ_x ≤ 256 * (T : ℝ) * θ := by dsimp [ρ, τ_x]; nlinarith
    have hsqrt_le : Real.sqrt ((T + 1 : ℝ) *
          ((∑ s : Fin T, ‖(P.A s).toEuclideanLin (deltaX seq j s)‖ ^ 2) +
            ‖deltaZ θ τ_z seq j‖ ^ 2)) ≤
        Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / (7 * θ)) * (1 / Real.sqrt K) := by
      have h1 : (T + 1 : ℝ) *
            ((∑ s : Fin T, ‖(P.A s).toEuclideanLin (deltaX seq j s)‖ ^ 2) +
              ‖deltaZ θ τ_z seq j‖ ^ 2) ≤
          (Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / (7 * θ)) * (1 / Real.sqrt K)) ^ 2 := by
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hK_pos.le,
          ← div_eq_mul_one_div]
        refine (mul_le_mul_of_nonneg_left hjoint (by positivity : (0 : ℝ) ≤ T + 1)).trans ?_
        rw [hmin_eq, ← mul_div_assoc]
        refine (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiff_le (by positivity)) (by positivity)).trans (le_of_eq ?_)
        field_simp [hθ.ne', hK_pos.ne']
      calc Real.sqrt ((T + 1 : ℝ) *
            ((∑ s : Fin T, ‖(P.A s).toEuclideanLin (deltaX seq j s)‖ ^ 2) +
              ‖deltaZ θ τ_z seq j‖ ^ 2))
          ≤ Real.sqrt ((Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / (7 * θ)) * (1 / Real.sqrt K)) ^ 2) :=
            Real.sqrt_le_sqrt h1
        _ = Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / (7 * θ)) * (1 / Real.sqrt K) :=
            Real.sqrt_sq (by positivity)
    have hd_le : P.dualResidual t ((seq j).x t) (seq j).lam ≤ C_d * ε := by
      calc P.dualResidual t ((seq j).x t) (seq j).lam
          ≤ ((256 * (T : ℝ) * θ) * normA) *
              (Real.sqrt (32 * ((T : ℝ) + 1) * Δ₀ / (7 * θ)) * (1 / Real.sqrt K)) :=
            hd2.trans (mul_le_mul (mul_le_mul hρτ_le (hnormA_le t) (norm_nonneg _) (by positivity))
              hsqrt_le (Real.sqrt_nonneg _) (by positivity))
        _ = C_d * (1 / Real.sqrt K) := by dsimp [C_d]; ring
        _ ≤ C_d * ε := mul_le_mul_of_nonneg_left hinv_sqrtK (by dsimp [C_d]; positivity)
    exact hd_le.trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε.le)

end MainGlobalConvergence

/-! ### 2. Perturbation Residuals (Equations (15a)–(15c)) and $\ell^\infty$ Dominance -/

section PerturbationResiduals

variable {T : ℕ} {n : Fin T → ℕ} {m : ℕ}

/-- Every coordinate supremum norm `‖v.ofLp‖` ($\ell^\infty$) is bounded by the Euclidean norm
`‖v‖` ($\ell^2$). -/
theorem norm_ofLp_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v.ofLp‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i ↦ PiLp.norm_apply_le v i

/-- Primal coupling perturbation $p^k = A x^k + z^k - b$ of the penalized formulation (2)
(Equation (15a), `algorithm.tex:152`). -/
@[expose] def BlockProblem.primalPerturb (P : BlockProblem T n m)
    (it : BlockIterate T n m) : DualVec m :=
  P.couplingMap it.x + it.z - P.b

/-- Definitional unfolding of `BlockProblem.primalPerturb`. -/
theorem BlockProblem.primalPerturb_def (P : BlockProblem T n m) :
    P.primalPerturb = fun it ↦ P.couplingMap it.x + it.z - P.b :=
  rfl

/-- Evaluation formula for `BlockProblem.primalPerturb`. -/
@[simp]
theorem BlockProblem.primalPerturb_apply (P : BlockProblem T n m) (it : BlockIterate T n m) :
    P.primalPerturb it = P.couplingMap it.x + it.z - P.b :=
  rfl

/-- Block-$x_t$ dual perturbation
$d_t^k = \rho A_t^\top A_{\neq t} \Delta x_{\neq t}^k + \rho A_t^\top \Delta z^k
- \tau_x A_t^\top A_t \Delta x_t^k$ (repaired Equation (15b), matching
`local_convergence.tex:65-69, 297, 314`). -/
@[expose] def BlockProblem.dualPerturbX (P : BlockProblem T n m) (ρ τ_x : ℝ) (t : Fin T)
    (dx : BlockVec n) (dz : DualVec m) : EuclideanSpace ℝ (Fin (n t)) :=
  ρ • adjointMulVec (P.A t) (P.couplingMapExcept t dx) +
    ρ • adjointMulVec (P.A t) dz -
    τ_x • adjointMulVec (P.A t) ((P.A t).toEuclideanLin (dx t))

/-- Definitional unfolding of `BlockProblem.dualPerturbX`. -/
theorem BlockProblem.dualPerturbX_def (P : BlockProblem T n m) (ρ τ_x : ℝ) (t : Fin T) :
    P.dualPerturbX ρ τ_x t = fun dx dz ↦
      ρ • adjointMulVec (P.A t) (P.couplingMapExcept t dx) +
        ρ • adjointMulVec (P.A t) dz -
        τ_x • adjointMulVec (P.A t) ((P.A t).toEuclideanLin (dx t)) :=
  rfl

/-- Evaluation formula for `BlockProblem.dualPerturbX`. -/
@[simp]
theorem BlockProblem.dualPerturbX_apply (P : BlockProblem T n m) (ρ τ_x : ℝ) (t : Fin T)
    (dx : BlockVec n) (dz : DualVec m) :
    P.dualPerturbX ρ τ_x t dx dz =
      ρ • adjointMulVec (P.A t) (P.couplingMapExcept t dx) +
        ρ • adjointMulVec (P.A t) dz -
        τ_x • adjointMulVec (P.A t) ((P.A t).toEuclideanLin (dx t)) :=
  rfl

/-- Slack-$z$ dual perturbation $d_z^k = -\tau_z \Delta z^k$ (Equation (15c),
`algorithm.tex:154`). -/
@[expose] def dualPerturbZ (τ_z : ℝ) (dz : DualVec m) : DualVec m :=
  -(τ_z • dz)

/-- Definitional unfolding of `dualPerturbZ`. -/
theorem dualPerturbZ_def {m : ℕ} (τ_z : ℝ) :
    dualPerturbZ (m := m) τ_z = fun dz : DualVec m ↦ -(τ_z • dz) :=
  rfl

/-- Evaluation formula for `dualPerturbZ`. -/
@[simp]
theorem dualPerturbZ_apply (τ_z : ℝ) (dz : DualVec m) :
    dualPerturbZ τ_z dz = -(τ_z • dz) :=
  rfl

/-- Joint $\ell^\infty$ norm $\|d^k\|_\infty = \max\{\max_t \|d_t^k\|_\infty, \|d_z^k\|_\infty\}$
of the dual perturbation vector $d^k = (d_1^k, \dots, d_T^k, d_z^k)$ used in Algorithm 2
(`algorithm.tex:203, 206, 211`). -/
@[expose] def BlockProblem.dualPerturbInfNorm (P : BlockProblem T n m) (ρ τ_x τ_z : ℝ)
    (dx : BlockVec n) (dz : DualVec m) : ℝ :=
  max ‖fun t : Fin T ↦ ‖(P.dualPerturbX ρ τ_x t dx dz).ofLp‖‖ ‖(dualPerturbZ τ_z dz).ofLp‖

/-- Definitional unfolding of `BlockProblem.dualPerturbInfNorm`. -/
theorem BlockProblem.dualPerturbInfNorm_def (P : BlockProblem T n m) (ρ τ_x τ_z : ℝ) :
    P.dualPerturbInfNorm ρ τ_x τ_z = fun dx dz ↦
      max ‖fun t : Fin T ↦ ‖(P.dualPerturbX ρ τ_x t dx dz).ofLp‖‖ ‖(dualPerturbZ τ_z dz).ofLp‖ :=
  rfl

/-- Evaluation formula for `BlockProblem.dualPerturbInfNorm`. -/
@[simp]
theorem BlockProblem.dualPerturbInfNorm_apply (P : BlockProblem T n m) (ρ τ_x τ_z : ℝ)
    (dx : BlockVec n) (dz : DualVec m) :
    P.dualPerturbInfNorm ρ τ_x τ_z dx dz =
      max ‖fun t : Fin T ↦ ‖(P.dualPerturbX ρ τ_x t dx dz).ofLp‖‖ ‖(dualPerturbZ τ_z dz).ofLp‖ :=
  rfl

end PerturbationResiduals

/-! ### 3. Algorithm 2: Adaptive Parameter Tuning Scheme and Stabilization Analysis -/

section AdaptiveTuning

/-- Hyperparameter configuration for Algorithm 2 (`\label{algo:tuning}`, `algorithm.tex:191`). -/
@[ext]
structure AdaptiveTuningConfig where
  /-- Target stationarity/feasibility tolerance $\varepsilon \in (0, 1)$. -/
  ε : ℝ
  /-- Initial augmented Lagrangian penalty $\rho_0 > 0$. -/
  ρ₀ : ℝ
  /-- Penalty cap ratio $\omega > 0$ (with $\rho \le \omega \theta$). -/
  ω : ℝ
  /-- Primal proximal scaling ratio $\kappa_x > 0$ ($\tau_x = \kappa_x \rho$ on $\rho$-updates). -/
  κ_x : ℝ
  /-- Slack proximal scaling ratio $\kappa_z > 0$ ($\tau_z = \kappa_z \rho$). -/
  κ_z : ℝ
  /-- Relative Lyapunov non-descent threshold $\zeta > 0$. -/
  ζ : ℝ
  /-- Maximum number $\Psi > 0$ of $\rho$-decrease steps. -/
  Ψ : ℕ
  /-- Multiplicative $\tau_x$-growth factor $\nu_x > 1$. -/
  ν_x : ℝ
  /-- Multiplicative $\rho$-adjustment factor $\nu_\rho > 1$. -/
  ν_ρ : ℝ
  /-- Multiplicative $\theta$-growth factor $\nu_\theta > 1$. -/
  ν_θ : ℝ
  /-- Primal/dual residual balance factor $\chi > 1$. -/
  χ : ℝ

/-- Validity conditions on Algorithm 2 hyperparameters (`algorithm.tex:191`). -/
@[expose] def AdaptiveTuningConfig.IsValid (cfg : AdaptiveTuningConfig) : Prop :=
  0 < cfg.ε ∧ cfg.ε < 1 ∧ 0 < cfg.ρ₀ ∧ 0 < cfg.ω ∧ 0 < cfg.κ_x ∧ 0 < cfg.κ_z ∧
    0 < cfg.ζ ∧ 0 < cfg.Ψ ∧ 1 < cfg.ν_x ∧ 1 < cfg.ν_ρ ∧ 1 < cfg.ν_θ ∧ 1 < cfg.χ

/-- Definitional unfolding of `AdaptiveTuningConfig.IsValid`. -/
theorem AdaptiveTuningConfig.isValid_def (cfg : AdaptiveTuningConfig) :
    cfg.IsValid = (0 < cfg.ε ∧ cfg.ε < 1 ∧ 0 < cfg.ρ₀ ∧ 0 < cfg.ω ∧ 0 < cfg.κ_x ∧ 0 < cfg.κ_z ∧
      0 < cfg.ζ ∧ 0 < cfg.Ψ ∧ 1 < cfg.ν_x ∧ 1 < cfg.ν_ρ ∧ 1 < cfg.ν_θ ∧ 1 < cfg.χ) :=
  rfl

/-- Logical characterization of `AdaptiveTuningConfig.IsValid`. -/
@[simp]
theorem AdaptiveTuningConfig.isValid_iff (cfg : AdaptiveTuningConfig) :
    cfg.IsValid ↔ 0 < cfg.ε ∧ cfg.ε < 1 ∧ 0 < cfg.ρ₀ ∧ 0 < cfg.ω ∧ 0 < cfg.κ_x ∧ 0 < cfg.κ_z ∧
      0 < cfg.ζ ∧ 0 < cfg.Ψ ∧ 1 < cfg.ν_x ∧ 1 < cfg.ν_ρ ∧ 1 < cfg.ν_θ ∧ 1 < cfg.χ :=
  Iff.rfl

/-- Mutable parameter state $(\theta, \rho, \tau_x, \tau_z, \psi)$ maintained across iterations of
Algorithm 2 (`algorithm.tex:192-197`). -/
@[ext]
structure AdaptiveTuningState where
  /-- Quadratic slack penalty $\theta$. -/
  θ : ℝ
  /-- Augmented Lagrangian penalty $\rho$. -/
  ρ : ℝ
  /-- Primal proximal weight $\tau_x$. -/
  τ_x : ℝ
  /-- Slack proximal weight $\tau_z$. -/
  τ_z : ℝ
  /-- Counter $\psi \in \mathbb{N}$ of $\rho$-decrease steps executed so far. -/
  ψ : ℕ

/-- Initial parameter state of Algorithm 2 (`algorithm.tex:192-197`). -/
@[expose] def AdaptiveTuningConfig.initState
    (cfg : AdaptiveTuningConfig) : AdaptiveTuningState where
  θ := 1 / cfg.ε ^ 2
  ρ := cfg.ρ₀
  τ_x := cfg.κ_x * cfg.ρ₀
  τ_z := cfg.κ_z * cfg.ρ₀
  ψ := 0

/-- Definitional unfolding of `AdaptiveTuningConfig.initState`. -/
theorem AdaptiveTuningConfig.initState_def (cfg : AdaptiveTuningConfig) :
    cfg.initState = ⟨1 / cfg.ε ^ 2, cfg.ρ₀, cfg.κ_x * cfg.ρ₀, cfg.κ_z * cfg.ρ₀, 0⟩ :=
  rfl

/-- Parameter update transition of Algorithm 2 (lines 4–17 of `algorithm.tex:200-217`), given block
count `T`, previous and current Lyapunov values `Φ_prev`, `Φ_curr`, and $\ell^\infty$ norms `pInf`
($\|p^k\|_\infty$), `dInf` ($\|d^k\|_\infty$), and `primInf` ($\|A x^k - b\|_\infty$). -/
@[expose] def AdaptiveTuningConfig.nextState (cfg : AdaptiveTuningConfig) (T : ℕ)
    (st : AdaptiveTuningState) (Φ_prev Φ_curr pInf dInf primInf : ℝ) : AdaptiveTuningState :=
  let τ_x₁ : ℝ :=
    if cfg.ζ * |Φ_curr| < Φ_curr - Φ_prev then
      min (cfg.ν_x * st.τ_x) ((2 * (T : ℝ) - 1) * st.ρ)
    else st.τ_x
  let θ₁ : ℝ :=
    if max pInf dInf ≤ cfg.ε ∧ cfg.ε < primInf then cfg.ν_θ * st.θ else st.θ
  if cfg.χ * dInf < pInf ∧ st.ρ < cfg.ω * θ₁ then
    let ρ₁ := min (cfg.ν_ρ * st.ρ) (cfg.ω * θ₁)
    ⟨θ₁, ρ₁, cfg.κ_x * ρ₁, cfg.κ_z * ρ₁, st.ψ⟩
  else if cfg.χ * pInf < dInf ∧ st.ψ < cfg.Ψ then
    let ρ₁ := st.ρ / cfg.ν_ρ
    ⟨θ₁, ρ₁, cfg.κ_x * ρ₁, cfg.κ_z * ρ₁, st.ψ + 1⟩
  else
    ⟨θ₁, st.ρ, τ_x₁, st.τ_z, st.ψ⟩

/-- Definitional unfolding of `AdaptiveTuningConfig.nextState`. -/
theorem AdaptiveTuningConfig.nextState_def (cfg : AdaptiveTuningConfig) (T : ℕ)
    (st : AdaptiveTuningState) (Φ_prev Φ_curr pInf dInf primInf : ℝ) :
    cfg.nextState T st Φ_prev Φ_curr pInf dInf primInf =
      (let τ_x₁ : ℝ :=
        if cfg.ζ * |Φ_curr| < Φ_curr - Φ_prev then
          min (cfg.ν_x * st.τ_x) ((2 * (T : ℝ) - 1) * st.ρ)
        else st.τ_x
      let θ₁ : ℝ :=
        if max pInf dInf ≤ cfg.ε ∧ cfg.ε < primInf then cfg.ν_θ * st.θ else st.θ
      if cfg.χ * dInf < pInf ∧ st.ρ < cfg.ω * θ₁ then
        let ρ₁ := min (cfg.ν_ρ * st.ρ) (cfg.ω * θ₁)
        ⟨θ₁, ρ₁, cfg.κ_x * ρ₁, cfg.κ_z * ρ₁, st.ψ⟩
      else if cfg.χ * pInf < dInf ∧ st.ψ < cfg.Ψ then
        let ρ₁ := st.ρ / cfg.ν_ρ
        ⟨θ₁, ρ₁, cfg.κ_x * ρ₁, cfg.κ_z * ρ₁, st.ψ + 1⟩
      else
        ⟨θ₁, st.ρ, τ_x₁, st.τ_z, st.ψ⟩) :=
  rfl

/-- Termination criterion $\|A x^k - b\|_\infty \le \varepsilon$ in line 18 of Algorithm 2
(`\label{algo:tuning:stop-condition}`, `algorithm.tex:218`). -/
@[expose] def AdaptiveTuningConfig.ShouldStop {T : ℕ} {n : Fin T → ℕ} {m : ℕ}
    (cfg : AdaptiveTuningConfig) (P : BlockProblem T n m) (x : BlockVec n) : Prop :=
  ‖(P.couplingMap x - P.b).ofLp‖ ≤ cfg.ε

/-- Definitional unfolding of `AdaptiveTuningConfig.ShouldStop`. -/
theorem AdaptiveTuningConfig.shouldStop_def {T : ℕ} {n : Fin T → ℕ} {m : ℕ}
    (cfg : AdaptiveTuningConfig) (P : BlockProblem T n m) (x : BlockVec n) :
    cfg.ShouldStop P x = (‖(P.couplingMap x - P.b).ofLp‖ ≤ cfg.ε) :=
  rfl

/-- Logical characterization of `AdaptiveTuningConfig.ShouldStop`. -/
@[simp]
theorem AdaptiveTuningConfig.shouldStop_iff {T : ℕ} {n : Fin T → ℕ} {m : ℕ}
    (cfg : AdaptiveTuningConfig) (P : BlockProblem T n m) (x : BlockVec n) :
    cfg.ShouldStop P x ↔ ‖(P.couplingMap x - P.b).ofLp‖ ≤ cfg.ε :=
  Iff.rfl

/-- Euclidean primal residual bound `P.primalResidual x ≤ ε` implies the $\ell^\infty$ termination
criterion `cfg.ShouldStop P x` of Algorithm 2. -/
theorem AdaptiveTuningConfig.shouldStop_of_primalResidual_le {T : ℕ} {n : Fin T → ℕ} {m : ℕ}
    (cfg : AdaptiveTuningConfig) (P : BlockProblem T n m) {x : BlockVec n}
    (h : P.primalResidual x ≤ cfg.ε) :
    cfg.ShouldStop P x :=
  (norm_ofLp_le_norm (P.couplingMap x - P.b)).trans h

/-- A coupled iterate-and-parameter trajectory `(seq, params)` generated by Algorithm 2
(`algorithm.tex:192-220`), where `params 0 = cfg.initState`, `(seq 0).x ∈ X`, and at each step
$k \ge 0$, `seq (k + 1)` is produced by Algorithm 1 under `params k` followed by the parameter
update `params (k + 1) = cfg.nextState T (params k) ...`. -/
@[expose] def BlockProblem.IsAdaptiveJacobiSeq {T : ℕ} {n : Fin T → ℕ} {m : ℕ}
    (P : BlockProblem T n m) (cfg : AdaptiveTuningConfig)
    (seq : ℕ → BlockIterate T n m) (params : ℕ → AdaptiveTuningState) : Prop :=
  (∀ t, (seq 0).x t ∈ P.X t) ∧
    params 0 = cfg.initState ∧
    ∀ k : ℕ,
      let st := params k
      P.IsJacobiStep st.ρ st.θ st.τ_x st.τ_z (seq k) (seq (k + 1)) ∧
      let Φ_prev : ℝ :=
        if k = 0 then
          P.augLag st.ρ st.θ (seq 0).x (seq 0).z (seq 0).lam +
            (st.τ_z / 4) * ‖-(st.τ_z⁻¹) • ((seq 0).lam + st.θ • (seq 0).z)‖ ^ 2
        else
          P.lyapunov st.ρ st.θ st.τ_x st.τ_z
            (seq k).x (seq k).z (seq k).lam (seq (k - 1)).x (seq (k - 1)).z
      let Φ_curr : ℝ :=
        P.lyapunov st.ρ st.θ st.τ_x st.τ_z
          (seq (k + 1)).x (seq (k + 1)).z (seq (k + 1)).lam (seq k).x (seq k).z
      let dx : BlockVec n := (seq (k + 1)).x - (seq k).x
      let dz : DualVec m := (seq (k + 1)).z - (seq k).z
      params (k + 1) = cfg.nextState T st Φ_prev Φ_curr
        ‖(P.primalPerturb (seq (k + 1))).ofLp‖
        (P.dualPerturbInfNorm st.ρ st.τ_x st.τ_z dx dz)
        ‖(P.couplingMap (seq (k + 1)).x - P.b).ofLp‖

/-- Definitional unfolding of `BlockProblem.IsAdaptiveJacobiSeq`. -/
theorem BlockProblem.isAdaptiveJacobiSeq_def {T : ℕ} {n : Fin T → ℕ} {m : ℕ}
    (P : BlockProblem T n m) (cfg : AdaptiveTuningConfig)
    (seq : ℕ → BlockIterate T n m) (params : ℕ → AdaptiveTuningState) :
    P.IsAdaptiveJacobiSeq cfg seq params =
      ((∀ t, (seq 0).x t ∈ P.X t) ∧
        params 0 = cfg.initState ∧
        ∀ k : ℕ,
          let st := params k
          P.IsJacobiStep st.ρ st.θ st.τ_x st.τ_z (seq k) (seq (k + 1)) ∧
          let Φ_prev : ℝ :=
            if k = 0 then
              P.augLag st.ρ st.θ (seq 0).x (seq 0).z (seq 0).lam +
                (st.τ_z / 4) * ‖-(st.τ_z⁻¹) • ((seq 0).lam + st.θ • (seq 0).z)‖ ^ 2
            else
              P.lyapunov st.ρ st.θ st.τ_x st.τ_z
                (seq k).x (seq k).z (seq k).lam (seq (k - 1)).x (seq (k - 1)).z
          let Φ_curr : ℝ :=
            P.lyapunov st.ρ st.θ st.τ_x st.τ_z
              (seq (k + 1)).x (seq (k + 1)).z (seq (k + 1)).lam (seq k).x (seq k).z
          let dx : BlockVec n := (seq (k + 1)).x - (seq k).x
          let dz : DualVec m := (seq (k + 1)).z - (seq k).z
          params (k + 1) = cfg.nextState T st Φ_prev Φ_curr
            ‖(P.primalPerturb (seq (k + 1))).ofLp‖
            (P.dualPerturbInfNorm st.ρ st.τ_x st.τ_z dx dz)
            ‖(P.couplingMap (seq (k + 1)).x - P.b).ofLp‖) :=
  rfl

/-- Structural invariants of Algorithm 2's parameter state: positivity of $(\theta, \rho, \tau_x,
\tau_z)$, fixed ratio $\tau_z = \kappa_z \rho$, $\theta \ge \varepsilon^{-2}$, and decrease-count
bound $\psi \le \Psi$. -/
@[expose] def AdaptiveTuningConfig.StateInvariant (cfg : AdaptiveTuningConfig)
    (st : AdaptiveTuningState) : Prop :=
  1 / cfg.ε ^ 2 ≤ st.θ ∧ 0 < st.ρ ∧ 0 < st.τ_x ∧ st.τ_z = cfg.κ_z * st.ρ ∧ st.ψ ≤ cfg.Ψ

/-- Definitional unfolding of `AdaptiveTuningConfig.StateInvariant`. -/
theorem AdaptiveTuningConfig.stateInvariant_def (cfg : AdaptiveTuningConfig)
    (st : AdaptiveTuningState) :
    cfg.StateInvariant st =
      (1 / cfg.ε ^ 2 ≤ st.θ ∧ 0 < st.ρ ∧ 0 < st.τ_x ∧ st.τ_z = cfg.κ_z * st.ρ ∧
        st.ψ ≤ cfg.Ψ) :=
  rfl

/-- Logical characterization of `AdaptiveTuningConfig.StateInvariant`. -/
@[simp]
theorem AdaptiveTuningConfig.stateInvariant_iff (cfg : AdaptiveTuningConfig)
    (st : AdaptiveTuningState) :
    cfg.StateInvariant st ↔
      1 / cfg.ε ^ 2 ≤ st.θ ∧ 0 < st.ρ ∧ 0 < st.τ_x ∧ st.τ_z = cfg.κ_z * st.ρ ∧
        st.ψ ≤ cfg.Ψ :=
  Iff.rfl

/-- `initState` satisfies `StateInvariant` whenever `cfg.IsValid`. -/
theorem AdaptiveTuningConfig.stateInvariant_initState {cfg : AdaptiveTuningConfig}
    (hcfg : cfg.IsValid) :
    cfg.StateInvariant cfg.initState := by
  obtain ⟨_, _, hρ₀, _, hκx, _, _, _, _, _, _, _⟩ := hcfg
  exact ⟨le_rfl, hρ₀, mul_pos hκx hρ₀, rfl, Nat.zero_le _⟩

/-- One step of `nextState` preserves `StateInvariant` (for $T \ge 1$) and ensures monotonicity of
$\theta$ and $\psi$, with $\psi$ strictly increasing whenever $\rho$ decreases
(`algorithm.tex:231-233`). -/
theorem AdaptiveTuningConfig.stateInvariant_nextState {cfg : AdaptiveTuningConfig}
    (hcfg : cfg.IsValid) {T : ℕ} (hT : 1 ≤ T) {st : AdaptiveTuningState}
    (hst : cfg.StateInvariant st) (Φ_prev Φ_curr pInf dInf primInf : ℝ) :
    let next := cfg.nextState T st Φ_prev Φ_curr pInf dInf primInf
    cfg.StateInvariant next ∧ st.θ ≤ next.θ ∧ st.ψ ≤ next.ψ ∧
      (next.ρ < st.ρ → st.ψ + 1 = next.ψ) := by
  obtain ⟨hε, _, _, hω, hκx, _, _, _, hνx, hνρ, hνθ, _⟩ := hcfg
  obtain ⟨hθ_lb, hρ, hτx, hτz, hψ⟩ := hst
  have hθ_pos : 0 < st.θ := lt_of_lt_of_le (div_pos one_pos (sq_pos_of_pos hε)) hθ_lb
  have hT_real : (1 : ℝ) ≤ 2 * (T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT; linarith
  dsimp only [AdaptiveTuningConfig.nextState]
  set τ_x₁ : ℝ := if cfg.ζ * |Φ_curr| < Φ_curr - Φ_prev then
    min (cfg.ν_x * st.τ_x) ((2 * (T : ℝ) - 1) * st.ρ) else st.τ_x
  set θ₁ : ℝ := if max pInf dInf ≤ cfg.ε ∧ cfg.ε < primInf then cfg.ν_θ * st.θ else st.θ
  have hθ₁_ge : st.θ ≤ θ₁ := by
    dsimp [θ₁]; split_ifs
    · nlinarith
    · exact le_rfl
  have hθ₁_pos : 0 < θ₁ := lt_of_lt_of_le hθ_pos hθ₁_ge
  have hτx₁_pos : 0 < τ_x₁ := by
    dsimp [τ_x₁]; split_ifs
    · exact lt_min (mul_pos (by linarith) hτx) (mul_pos (by linarith) hρ)
    · exact hτx
  split_ifs with hinc hdec
  · set ρ₁ := min (cfg.ν_ρ * st.ρ) (cfg.ω * θ₁)
    have hρ₁_pos : 0 < ρ₁ := lt_min (mul_pos (by linarith) hρ) (mul_pos hω hθ₁_pos)
    have hρ_le_ρ₁ : st.ρ ≤ ρ₁ := le_min (by nlinarith) hinc.2.le
    exact ⟨⟨hθ_lb.trans hθ₁_ge, hρ₁_pos, mul_pos hκx hρ₁_pos, rfl, hψ⟩, hθ₁_ge, le_rfl,
      fun hlt ↦ absurd hlt (not_lt.2 hρ_le_ρ₁)⟩
  · set ρ₁ := st.ρ / cfg.ν_ρ
    have hρ₁_pos : 0 < ρ₁ := div_pos hρ (by linarith)
    exact ⟨⟨hθ_lb.trans hθ₁_ge, hρ₁_pos, mul_pos hκx hρ₁_pos, rfl, Nat.succ_le_of_lt hdec.2⟩,
      hθ₁_ge, Nat.le_succ _, fun _ ↦ rfl⟩
  · exact ⟨⟨hθ_lb.trans hθ₁_ge, hρ, hτx₁_pos, hτz, hψ⟩, hθ₁_ge, le_rfl,
      fun hlt ↦ absurd hlt (lt_irrefl _)⟩

/-- **Cap identity for $\eta_x$** (`algorithm.tex:228`): at the upper cap
$\tau_x = (2T - 1)\rho$ in line 5 of Algorithm 2, $\eta_x = \rho / 4$ independently of $T$ (hence
$\eta_x > 0$ for all $\rho > 0$). -/
theorem etaX_at_cap (T : ℕ) (ρ : ℝ) :
    etaX T ρ ((2 * (T : ℝ) - 1) * ρ) = ρ / 4 := by
  rw [etaX_apply]; ring

/-- **Ratio identity and threshold for $\eta_z$** (`algorithm.tex:234-235`): when $\rho = \omega
\theta$ and $\tau_z = \frac{1}{32}\rho$ ($\kappa_z = 1/32$), we have
$\eta_z = \frac{\theta(\omega - 32)(3\omega + 32)}{512\,\omega}$, which is strictly positive if and
only if $\omega > 32$ (for $\theta, \omega > 0$). -/
theorem etaZ_at_omega_thirty_two {θ ω : ℝ} (hθ : 0 < θ) (hω : 0 < ω) :
    etaZ θ (ω * θ) ((1 / 32 : ℝ) * (ω * θ)) =
        θ * (ω - 32) * (3 * ω + 32) / (512 * ω) ∧
      (0 < etaZ θ (ω * θ) ((1 / 32 : ℝ) * (ω * θ)) ↔ 32 < ω) := by
  have heq : etaZ θ (ω * θ) ((1 / 32 : ℝ) * (ω * θ)) =
      θ * (ω - 32) * (3 * ω + 32) / (512 * ω) := by
    rw [etaZ_apply]; field_simp [hθ.ne', hω.ne']; ring
  refine ⟨heq, ?_⟩
  rw [heq, div_pos_iff_of_pos_right (by positivity)]
  have h3ω : 0 < 3 * ω + 32 := by positivity
  constructor
  · intro hp
    have hsub : 0 < θ * (ω - 32) := pos_of_mul_pos_left hp h3ω.le
    have : 0 < ω - 32 := pos_of_mul_pos_right hsub hθ.le
    linarith
  · intro hgt
    exact mul_pos (mul_pos hθ (sub_pos.2 hgt)) h3ω

/-- Once $\eta_x \ge 0$ and $\eta_z \ge 0$, Lemma 3 implies $\Phi^k - \Phi^{k-1} \le 0 \le
\zeta |\Phi^k|$ for $\zeta > 0$, so line 5 of Algorithm 2 ($\Phi^k - \Phi^{k-1} > \zeta |\Phi^k|$)
cannot trigger (`algorithm.tex:226-228`). -/
theorem BlockProblem.not_lyapunov_trigger_of_eta_nonneg {T : ℕ} {n : Fin T → ℕ} {m : ℕ}
    (P : BlockProblem T n m) (hP : P.HasStandingAssumptions)
    {ρ θ τ_x τ_z ζ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hτx : 0 ≤ τ_x) (hτz : 0 < τ_z)
    (hζ : 0 ≤ ζ) (hηx : 0 ≤ etaX T ρ τ_x) (hηz : 0 ≤ etaZ θ ρ τ_z)
    {seq : ℕ → BlockIterate T n m} (hseq : P.IsJacobiSeq ρ θ τ_x τ_z seq)
    {k : ℕ} (hk : 1 ≤ k) :
    ¬ (ζ * |P.lyapunovSeq ρ θ τ_x τ_z seq k| <
        P.lyapunovSeq ρ θ τ_x τ_z seq k - P.lyapunovSeq ρ θ τ_x τ_z seq (k - 1)) := by
  have hmono := (P.lyapunovSeq_ge_lowerBound hP hρ hθ hτx hτz hηx hηz hseq hk).2
  have hnonneg : 0 ≤ ζ * |P.lyapunovSeq ρ θ τ_x τ_z seq k| := mul_nonneg hζ (abs_nonneg _)
  linarith

private lemma eventually_const_nat_le {ψ : ℕ → ℕ} {Ψ : ℕ}
    (hmono : ∀ k, ψ k ≤ ψ (k + 1)) (hbd : ∀ k, ψ k ≤ Ψ) :
    ∃ K : ℕ, ∀ k ≥ K, ψ k = ψ K := by
  have mono_zero_le : ∀ {g : ℕ → ℕ}, (∀ r, g r ≤ g (r + 1)) → ∀ k, g 0 ≤ g k := fun hg k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ r ih => exact ih.trans (hg r)
  suffices ∀ (rem : ℕ) (g : ℕ → ℕ), (∀ k, g k ≤ g (k + 1)) → (∀ k, g k ≤ Ψ) →
      Ψ - g 0 ≤ rem → ∃ K : ℕ, ∀ k ≥ K, g k = g K from
    this (Ψ - ψ 0) ψ hmono hbd le_rfl
  intro rem
  induction rem with
  | zero =>
      intro g hg_mono hg_bd hrem
      refine ⟨0, fun k _ ↦ ?_⟩
      have hg0 : g 0 = Ψ := by have := hg_bd 0; omega
      have hge := mono_zero_le hg_mono k
      have hle := hg_bd k
      omega
  | succ rem ih =>
      intro g hg_mono hg_bd hrem
      by_cases hconst : ∀ k, g k = g 0
      · exact ⟨0, fun k _ ↦ hconst k⟩
      · push Not at hconst
        obtain ⟨k₁, hk₁⟩ := hconst
        have hlt : g 0 < g k₁ := lt_of_le_of_ne (mono_zero_le hg_mono k₁) (Ne.symm hk₁)
        have hbd1 := hg_bd k₁
        obtain ⟨K', hK'⟩ := ih (fun m ↦ g (k₁ + m))
          (fun m ↦ by simpa [Nat.add_assoc] using hg_mono (k₁ + m))
          (fun m ↦ hg_bd (k₁ + m)) (by dsimp; omega)
        refine ⟨k₁ + K', fun k hk ↦ ?_⟩
        have h1 := hK' (k - k₁) (by omega)
        simpa [Nat.add_sub_of_le (by omega : k₁ ≤ k)] using h1

private lemma eventually_const_capped_mul {u : ℕ → ℝ} {ν cap : ℝ}
    (hν : 1 < ν) (hcap : 0 < cap) (hu0 : 0 < u 0)
    (hstep : ∀ k, u (k + 1) = u k ∨ u (k + 1) = min (ν * u k) cap) :
    ∃ K : ℕ, ∀ k ≥ K, u k = u K := by
  have hu_pos : ∀ k, 0 < u k := fun k ↦ by
    induction k with
    | zero => exact hu0
    | succ r ih =>
        rcases hstep r with h1 | h2
        · rw [h1]; exact ih
        · rw [h2]; exact lt_min (mul_pos (by linarith) ih) hcap
  by_cases hex_cap : ∃ k₀, u k₀ = cap
  · obtain ⟨k₀, hk₀⟩ := hex_cap
    refine ⟨k₀, fun k hk ↦ ?_⟩
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ m _ ih =>
        rcases hstep m with h1 | h2
        · rw [h1, ih]
        · rw [h2, ih, hk₀, min_eq_right (by nlinarith)]
  · push Not at hex_cap
    have hjump : ∀ k, u (k + 1) ≠ u k → u (k + 1) = ν * u k ∧ u (k + 1) < cap := fun k hne ↦ by
      rcases hstep k with h1 | h2
      · exact absurd h1 hne
      · by_cases hle : ν * u k ≤ cap
        · have hu_eq : u (k + 1) = ν * u k := by rw [h2, min_eq_left hle]
          exact ⟨hu_eq, lt_of_le_of_ne (hu_eq ▸ hle) (hex_cap (k + 1))⟩
        · push Not at hle
          have hu_cap : u (k + 1) = cap := by rw [h2, min_eq_right hle.le]
          exact absurd hu_cap (hex_cap (k + 1))
    have hmono : ∀ k, u k ≤ u (k + 1) := fun k ↦ by
      by_cases hne : u (k + 1) = u k
      · exact hne.symm.le
      · rw [(hjump k hne).1]; nlinarith [hu_pos k]
    have hmono_le : ∀ a b, a ≤ b → u a ≤ u b := fun a b hab ↦ by
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ m _ ih => exact ih.trans (hmono m)
    by_contra hnot
    have hex_next : ∀ K : ℕ, ∃ k ≥ K, u (k + 1) ≠ u k := fun K ↦ by
      by_contra hall
      push Not at hall
      refine hnot ⟨K, fun k hk ↦ ?_⟩
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ m hm ih => rw [hall m hm, ih]
    let δ : ℝ := (ν - 1) * u 0
    have hδ : 0 < δ := mul_pos (sub_pos.2 hν) hu0
    let idx : ℕ → ℕ := fun r ↦ Nat.rec 0 (fun _ prev ↦ (hex_next prev).choose + 1) r
    have hidx_step : ∀ r, idx (r + 1) = (hex_next (idx r)).choose + 1 := fun _ ↦ rfl
    have hgrowth : ∀ r : ℕ, u 0 + (r : ℝ) * δ ≤ u (idx r) ∧ (1 ≤ r → u (idx r) < cap) := by
      intro r
      induction r with
      | zero => simp [idx]
      | succ r ih =>
          let k_r := (hex_next (idx r)).choose
          have hk_ge : idx r ≤ k_r := (hex_next (idx r)).choose_spec.1
          have hk_ne : u (k_r + 1) ≠ u k_r := (hex_next (idx r)).choose_spec.2
          obtain ⟨hmul, hlt_cap⟩ := hjump k_r hk_ne
          have hle1 : u (idx r) ≤ u k_r := hmono_le (idx r) k_r hk_ge
          have hu0_le : u 0 ≤ u k_r := hmono_le 0 k_r (Nat.zero_le _)
          have hinc : u k_r + δ ≤ u (k_r + 1) := by
            rw [hmul]; dsimp [δ]; nlinarith
          rw [hidx_step]
          refine ⟨?_, fun _ ↦ hlt_cap⟩
          push_cast
          linarith [ih.1]
    obtain ⟨R, hR⟩ := exists_nat_gt ((cap - u 0) / δ + 1)
    have hR1 : 1 ≤ R := by
      have hpos_val : (0 : ℝ) < (cap - u 0) / δ + 1 := by
        by_cases h : u 0 ≤ cap
        · positivity
        · obtain ⟨hj1, hj2⟩ := hgrowth 1
          push_cast at hj1
          have hlt1 := hj2 le_rfl
          linarith
      exact Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.ceil_pos.2 hpos_val) (Nat.ceil_le.2 hR.le))
    obtain ⟨hge_R, hlt_R⟩ := hgrowth R
    have hlt_cap : u (idx R) < cap := hlt_R hR1
    have hgt : cap - u 0 < (R : ℝ) * δ := by
      have : (cap - u 0) / δ < R := by linarith
      exact (div_lt_iff₀ hδ).1 this
    linarith

private lemma nextState_field_cases (cfg : AdaptiveTuningConfig) (T : ℕ)
    {st st' : AdaptiveTuningState} (hνρ : 1 < cfg.ν_ρ) (hρ : 0 < st.ρ)
    {Φ_prev Φ_curr pInf dInf primInf : ℝ}
    (hupd : st' = cfg.nextState T st Φ_prev Φ_curr pInf dInf primInf) :
    (st'.ψ = st.ψ → st'.ρ = st.ρ ∨ st'.ρ = min (cfg.ν_ρ * st.ρ) (cfg.ω * st'.θ)) ∧
      (st'.ψ = st.ψ → st'.ρ = st.ρ →
        st'.τ_x = st.τ_x ∨ st'.τ_x = min (cfg.ν_x * st.τ_x) ((2 * (T : ℝ) - 1) * st.ρ)) := by
  subst hupd
  dsimp only [AdaptiveTuningConfig.nextState]
  set τ_x₁ : ℝ := if cfg.ζ * |Φ_curr| < Φ_curr - Φ_prev then
    min (cfg.ν_x * st.τ_x) ((2 * (T : ℝ) - 1) * st.ρ) else st.τ_x with hτx1_def
  set θ₁ : ℝ := if max pInf dInf ≤ cfg.ε ∧ cfg.ε < primInf then
    cfg.ν_θ * st.θ else st.θ
  by_cases h1 : cfg.χ * dInf < pInf ∧ st.ρ < cfg.ω * θ₁
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    refine ⟨fun _ ↦ Or.inr rfl, fun _ hρ_eq ↦ ?_⟩
    exfalso
    dsimp only at hρ_eq
    have hgt : st.ρ < min (cfg.ν_ρ * st.ρ) (cfg.ω * θ₁) :=
      lt_min (by nlinarith) h1.2
    linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : cfg.χ * pInf < dInf ∧ st.ψ < cfg.Ψ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact ⟨fun hψ ↦ by dsimp only at hψ; omega, fun hψ _ ↦ by dsimp only at hψ; omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      refine ⟨fun _ ↦ Or.inl rfl, fun _ _ ↦ ?_⟩
      dsimp only
      rw [hτx1_def]
      split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- **Finite parameter stabilization of Algorithm 2** (`algorithm.tex:231-233`): along any
trajectory `(seq, params)` of Algorithm 2 (with $T \ge 1$), every state `params k` satisfies
`cfg.StateInvariant`, and once $\theta$ stabilizes (`∀ k ≥ K₀, (params k).θ = (params K₀).θ`),
the entire parameter state $(\theta, \rho, \tau_x, \tau_z, \psi)$ stabilizes after finitely many
additional iterations. -/
theorem AdaptiveTuningConfig.eventually_const_state_of_theta_const
    {T : ℕ} {n : Fin T → ℕ} {m : ℕ} {P : BlockProblem T n m}
    {cfg : AdaptiveTuningConfig} (hcfg : cfg.IsValid) (hT : 1 ≤ T)
    {seq : ℕ → BlockIterate T n m} {params : ℕ → AdaptiveTuningState}
    (hadapt : P.IsAdaptiveJacobiSeq cfg seq params) :
    (∀ k, cfg.StateInvariant (params k)) ∧
      ∀ K₀ : ℕ, (∀ k ≥ K₀, (params k).θ = (params K₀).θ) →
        ∃ K_stab ≥ K₀, ∀ k ≥ K_stab, params k = params K_stab := by
  have hinv_all : ∀ k, cfg.StateInvariant (params k) ∧
      (params k).ψ ≤ (params (k + 1)).ψ := by
    have hinv : ∀ k, cfg.StateInvariant (params k) := fun k ↦ by
      induction k with
      | zero => rw [hadapt.2.1]; exact cfg.stateInvariant_initState hcfg
      | succ r ih =>
          have hupd := (hadapt.2.2 r).2
          dsimp only at hupd
          rw [hupd]
          exact (cfg.stateInvariant_nextState hcfg hT ih _ _ _ _ _).1
    refine fun k ↦ ⟨hinv k, ?_⟩
    have hupd := (hadapt.2.2 k).2
    dsimp only at hupd
    rw [hupd]
    exact (cfg.stateInvariant_nextState hcfg hT (hinv k) _ _ _ _ _).2.2.1
  refine ⟨fun k ↦ (hinv_all k).1, fun K₀ hθ_const ↦ ?_⟩
  obtain ⟨hε, _, _, hω, _, _, _, _, hνx, hνρ, _, _⟩ := hcfg
  -- Step 1: `ψ` stabilizes at some `K₁ ≥ K₀`
  obtain ⟨d₁, hd₁⟩ := eventually_const_nat_le (Ψ := cfg.Ψ)
    (ψ := fun m ↦ (params (K₀ + m)).ψ)
    (fun m ↦ by simpa [Nat.add_assoc] using (hinv_all (K₀ + m)).2)
    (fun m ↦ (hinv_all (K₀ + m)).1.2.2.2.2)
  let K₁ := K₀ + d₁
  have hψ_const : ∀ k ≥ K₁, (params k).ψ = (params K₁).ψ := fun k hk ↦ by
    simpa [K₁, Nat.add_sub_of_le (by omega : K₀ ≤ k)] using hd₁ (k - K₀) (by omega)
  -- Step 2: For `k ≥ K₁`, `ρ` never decreases, so `ρ` evolves via capped multiplication and
  -- stabilizes at some `K₂ ≥ K₁`.
  let θ_inf := (params K₀).θ
  have hθ_pos : 0 < θ_inf :=
    lt_of_lt_of_le (div_pos one_pos (sq_pos_of_pos hε)) (hinv_all K₀).1.1
  have hρ_step : ∀ m : ℕ,
      (params (K₁ + (m + 1))).ρ = (params (K₁ + m)).ρ ∨
        (params (K₁ + (m + 1))).ρ = min (cfg.ν_ρ * (params (K₁ + m)).ρ) (cfg.ω * θ_inf) := by
    intro m
    let k := K₁ + m
    have hk0 : K₀ ≤ k := by omega
    have hk1 : K₁ ≤ k := by omega
    have hupd := (hadapt.2.2 k).2
    dsimp only at hupd
    have hθ_next : (params (k + 1)).θ = θ_inf := hθ_const (k + 1) (by omega)
    have hψ_next : (params (k + 1)).ψ = (params k).ψ := by
      rw [hψ_const (k + 1) (by omega), hψ_const k hk1]
    have hcases := (nextState_field_cases cfg T hνρ (hinv_all k).1.2.1 hupd).1
    rw [← hθ_next]
    exact hcases hψ_next
  obtain ⟨d₂, hd₂⟩ := eventually_const_capped_mul (u := fun r ↦ (params (K₁ + r)).ρ)
    hνρ (mul_pos hω hθ_pos) (hinv_all K₁).1.2.1 hρ_step
  let K₂ := K₁ + d₂
  have hρ_const : ∀ k ≥ K₂, (params k).ρ = (params K₂).ρ := fun k hk ↦ by
    simpa [K₂, Nat.add_sub_of_le (by omega : K₁ ≤ k)] using hd₂ (k - K₁) (by omega)
  -- Step 3: For `k ≥ K₂`, neither the `ρ`-increase nor `ρ`-decrease branch can fire, so `τ_x`
  -- evolves via capped multiplication and stabilizes at `K₃ ≥ K₂`.
  let ρ_inf := (params K₂).ρ
  have hρ_pos : 0 < ρ_inf := (hinv_all K₂).1.2.1
  have hcap_τx_pos : 0 < (2 * (T : ℝ) - 1) * ρ_inf := by
    have : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
    exact mul_pos (by linarith) hρ_pos
  have helse_branch : ∀ k ≥ K₂,
      (params (k + 1)).θ = θ_inf ∧ (params (k + 1)).ρ = ρ_inf ∧
        (params (k + 1)).τ_z = cfg.κ_z * ρ_inf ∧ (params (k + 1)).ψ = (params K₁).ψ ∧
        ((params (k + 1)).τ_x = (params k).τ_x ∨
          (params (k + 1)).τ_x =
            min (cfg.ν_x * (params k).τ_x) ((2 * (T : ℝ) - 1) * ρ_inf)) := by
    intro k hk2
    have hθ_k1 : (params (k + 1)).θ = θ_inf := hθ_const (k + 1) (by omega)
    have hρ_k : (params k).ρ = ρ_inf := hρ_const k hk2
    have hρ_k1 : (params (k + 1)).ρ = ρ_inf := hρ_const (k + 1) (by omega)
    have hτz_k1 : (params (k + 1)).τ_z = cfg.κ_z * ρ_inf := by
      rw [(hinv_all (k + 1)).1.2.2.2.1, hρ_k1]
    have hψ_k1 : (params (k + 1)).ψ = (params K₁).ψ := hψ_const (k + 1) (by omega)
    refine ⟨hθ_k1, hρ_k1, hτz_k1, hψ_k1, ?_⟩
    have hupd := (hadapt.2.2 k).2
    dsimp only at hupd
    have hψ_upd : (params (k + 1)).ψ = (params k).ψ := by
      rw [hψ_k1, hψ_const k (by omega)]
    have hρ_upd : (params (k + 1)).ρ = (params k).ρ := by rw [hρ_k1, hρ_k]
    have hcases := (nextState_field_cases cfg T hνρ (hinv_all k).1.2.1 hupd).2
    rw [← hρ_k]
    exact hcases hψ_upd hρ_upd
  obtain ⟨d₃, hd₃⟩ := eventually_const_capped_mul (u := fun r ↦ (params (K₂ + r)).τ_x)
    hνx hcap_τx_pos (hinv_all K₂).1.2.2.1
    (fun r ↦ by simpa [Nat.add_assoc] using (helse_branch (K₂ + r) (by omega)).2.2.2.2)
  let K₃ := K₂ + d₃
  refine ⟨K₃, by omega, fun k hk3 ↦ ?_⟩
  have hτx_k : (params k).τ_x = (params K₃).τ_x := by
    simpa [K₃, Nat.add_sub_of_le (by omega : K₂ ≤ k)] using hd₃ (k - K₂) (by omega)
  ext
  · rw [hθ_const k (by omega), hθ_const K₃ (by omega)]
  · rw [hρ_const k (by omega), hρ_const K₃ (by omega)]
  · exact hτx_k
  · rw [(hinv_all k).1.2.2.2.1, (hinv_all K₃).1.2.2.2.1,
      hρ_const k (by omega), hρ_const K₃ (by omega)]
  · rw [hψ_const k (by omega), hψ_const K₃ (by omega)]

/-- **Post-stabilization global convergence of Algorithm 2** (`algorithm.tex:236-237`): once
`params` stabilizes at `st = params K₀` with $\eta_x > 0$ and $\eta_z > 0$, the shifted iterate
sequence `m ↦ seq (K₀ + m)` is a valid Algorithm 1 sequence with fixed parameters `st`, so for
every horizon $K \ge 1$ there exists $j \in \{1, \dots, K\}$ satisfying the Theorem 1 primal and
dual residual bounds (and with $\theta \ge \varepsilon^{-2}$ from `StateInvariant`, the primal
bound scales as $O(\varepsilon)$). -/
theorem BlockProblem.exists_stationary_of_adaptive_stabilized {T : ℕ} {n : Fin T → ℕ} {m : ℕ}
    (P : BlockProblem T n m) (hP : P.HasStandingAssumptions)
    {cfg : AdaptiveTuningConfig} (hcfg : cfg.IsValid)
    {seq : ℕ → BlockIterate T n m} {params : ℕ → AdaptiveTuningState}
    (hadapt : P.IsAdaptiveJacobiSeq cfg seq params)
    {K₀ : ℕ} (hconst : ∀ k ≥ K₀, params k = params K₀)
    (hηx : 0 < etaX T (params K₀).ρ (params K₀).τ_x)
    (hηz : 0 < etaZ (params K₀).θ (params K₀).ρ (params K₀).τ_z)
    {K : ℕ} (hK : 1 ≤ K) :
    let st := params K₀
    let seq' : ℕ → BlockIterate T n m := fun r ↦ seq (K₀ + r)
    P.IsJacobiSeq st.ρ st.θ st.τ_x st.τ_z seq' ∧
      1 / cfg.ε ^ 2 ≤ st.θ ∧
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧
        P.primalResidual (seq (K₀ + j)).x ≤
          Real.sqrt (2 * (P.lyapunovSeq st.ρ st.θ st.τ_x st.τ_z seq' 1 - P.lyapunovLowerBound)) *
            cfg.ε ∧
        ∀ t : Fin T, P.dualResidual t ((seq (K₀ + j)).x t) (seq (K₀ + j)).lam ≤
          (st.ρ + st.τ_x) * ‖P.A t‖ *
            Real.sqrt (((T + 1 : ℝ) *
              (P.lyapunovSeq st.ρ st.θ st.τ_x st.τ_z seq' 0 -
                P.lyapunovSeq st.ρ st.θ st.τ_x st.τ_z seq' K)) /
                ((K : ℝ) * min (etaX T st.ρ st.τ_x) (etaZ st.θ st.ρ st.τ_z))) := by
  intro st seq'
  have hinv_all := (cfg.eventually_const_state_of_theta_const hcfg hP.one_le_blocks hadapt).1
  have hst_inv : cfg.StateInvariant st := hinv_all K₀
  obtain ⟨hε, _, _, _, _, hκz, _, _, _, _, _, _⟩ := hcfg
  obtain ⟨hθ_lb, hρ, hτx, hτz_eq, _⟩ := hst_inv
  have hθ : 0 < st.θ := lt_of_lt_of_le (div_pos one_pos (sq_pos_of_pos hε)) hθ_lb
  have hτz : 0 < st.τ_z := by rw [hτz_eq]; exact mul_pos hκz hρ
  have hmem_X : ∀ k, ∀ t, (seq k).x t ∈ P.X t := fun k ↦ by
    induction k with
    | zero => exact hadapt.1
    | succ r _ => exact (hadapt.2.2 r).1.mem_X
  have hseq' : P.IsJacobiSeq st.ρ st.θ st.τ_x st.τ_z seq' := by
    refine ⟨hmem_X K₀, fun r ↦ ?_⟩
    have hstep := (hadapt.2.2 (K₀ + r)).1
    have hp_eq : params (K₀ + r) = st := hconst (K₀ + r) (by omega)
    rw [hp_eq] at hstep
    simpa [seq', Nat.add_assoc] using hstep
  obtain ⟨j, hj1, hjK, _, hdu, _⟩ :=
    P.global_convergence_bounds hP hρ hθ hτx hτz hηx hηz hseq' hK
  refine ⟨hseq', hθ_lb, j, hj1, hjK, ?_, hdu⟩
  have hpr := P.primalResidual_sq_le_lyapunovSeq hP hρ hθ hτx.le hτz hηz hseq' hj1
  have hmono := lyapunovSeq_anti_from_zero P hP hρ hθ hτx.le hτz hηx.le hηz.le hseq' hj1
  have hdiff_nonneg : 0 ≤ P.lyapunovSeq st.ρ st.θ st.τ_x st.τ_z seq' 1 - P.lyapunovLowerBound :=
    sub_nonneg.2
      (P.lyapunovSeq_ge_lowerBound hP hρ hθ hτx.le hτz hηx.le hηz.le hseq' le_rfl).1
  have hsq1 : P.primalResidual (seq' j).x ^ 2 ≤
      2 * (P.lyapunovSeq st.ρ st.θ st.τ_x st.τ_z seq' 1 - P.lyapunovLowerBound) / st.θ := by
    rw [le_div_iff₀ hθ]; linarith
  have hsq2 : 2 * (P.lyapunovSeq st.ρ st.θ st.τ_x st.τ_z seq' 1 - P.lyapunovLowerBound) / st.θ ≤
      (Real.sqrt (2 * (P.lyapunovSeq st.ρ st.θ st.τ_x st.τ_z seq' 1 - P.lyapunovLowerBound)) *
        cfg.ε) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hdiff_nonneg)]
    have hinv_le : st.θ⁻¹ ≤ cfg.ε ^ 2 := by
      have h0 : 0 < 1 / cfg.ε ^ 2 := div_pos one_pos (sq_pos_of_pos hε)
      have := inv_anti₀ h0 hθ_lb
      simpa using this
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (by norm_num) hdiff_nonneg)
  exact (abs_le_of_sq_le_sq' (hsq1.trans hsq2) (by positivity)).2

end AdaptiveTuning

end

end Papers.arxiv_2112_09027
