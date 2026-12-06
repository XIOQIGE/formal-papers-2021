module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Chen, Andrew L. Liu, "Distributed and
   Asynchronous Algorithms for N-block Convex Optimization with Coupling Constraints",
   arXiv:2103.13560 (v1), https://arxiv.org/abs/2103.13560. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13560.Foundations

/-!
# Synchronous N-Block Predictor-Corrector Proximal Multiplier Method

This module formalizes the synchronous $N$-block and $2$-block PCPM algorithms, the dual proximal
characterization (Lemma 2.2), the one-step primal and dual distance inequalities (Proposition 2.3),
the combined Appendix A.2 distance estimate, and Lean counterexamples to the omitted-$-\mathbf{b}$
terms in Equations (16)–(17) of `arXiv:2103.13560v1`, in Lean with standard Lean axioms.

## Main declarations

- **Synchronous $N$-block and $2$-block PCPM algorithms**:
  - `Papers.arxiv_2103_13560.PCPMState`, `Papers.arxiv_2103_13560.pcpmPredictorGam`,
    `Papers.arxiv_2103_13560.pcpmPredictorNu`, `Papers.arxiv_2103_13560.pcpmPrimalBlockObj`,
    `Papers.arxiv_2103_13560.pcpmPrimalStep`, `Papers.arxiv_2103_13560.pcpmCorrectorLam`,
    `Papers.arxiv_2103_13560.pcpmCorrectorMu`, `Papers.arxiv_2103_13560.pcpmStep`,
    `Papers.arxiv_2103_13560.pcpmIter`,
    `Papers.arxiv_2103_13560.twoBlock_eq_pcpm`,
    `Papers.arxiv_2103_13560.twoBlockProxAugLagrangian`,
    `Papers.arxiv_2103_13560.twoBlockPrimalObj`,
    `Papers.arxiv_2103_13560.twoBlockPrimalObj_eq_sum_pcpmPrimalBlockObj`,
    `Papers.arxiv_2103_13560.isMinOn_twoBlockPrimalObj_iff`.
- **Dual proximal characterization, one-step distance estimates, and `b ≠ 0` counterexamples**:
  - `Papers.arxiv_2103_13560.dualProxObj`, `Papers.arxiv_2103_13560.dualFeasibleSet`,
    `Papers.arxiv_2103_13560.isMinOn_dualProxObj_predictor_iff`,
    `Papers.arxiv_2103_13560.isMinOn_dualProxObj_corrector_iff`.
  - `Papers.arxiv_2103_13560.pcpm_primal_dist_le`,
    `Papers.arxiv_2103_13560.pcpm_dual_dist_le`,
    `Papers.arxiv_2103_13560.pcpm_combined_dist_le`,
    `Papers.arxiv_2103_13560.pcpm_primal_dist_le_of_b_eq_zero`,
    `Papers.arxiv_2103_13560.pcpm_dual_dist_le_of_b_eq_zero`.
  - `Papers.arxiv_2103_13560.exists_counterexample_printed_primal_dist`,
    `Papers.arxiv_2103_13560.exists_counterexample_printed_dual_dist`.

## Source correspondence

- Two-block linearly constrained PCPM `sec: 2-PCPM` (`eq: 2_block CP Problem Form`,
  `eq: proximal point primal minimization`, `eq:PCPM_Predictor`,
  `eq: PCPM primal minimization`, `eq:PCPM_Corrector`):
  `twoBlockLagrangian`, `twoBlockProxAugLagrangian`, `twoBlockPredictor`, `twoBlockPrimalObj`,
  `twoBlockCorrector`, `twoBlock_eq_pcpm`, `twoBlockPrimalObj_eq_sum_pcpmPrimalBlockObj`,
  `isMinOn_twoBlockPrimalObj_iff`.
- Synchronous $N$-block PCPM `alg: N-PCPM` (`eq: N-block PCPM predictor update`,
  `eq: N-block PCPM primal minimization`, `eq: N-block PCPM corrector update`):
  `PCPMState`, `pcpmPredictorGam`, `pcpmPredictorNu`, `pcpmPrimalBlockObj`,
  `existsUnique_isMinOn_pcpmPrimalBlockObj`, `pcpmPrimalStep`, `pcpmCorrectorLam`,
  `pcpmCorrectorMu`, `pcpmStep`, `pcpmIter`.
- Dual proximal equivalence `lem: Dual`: `isMinOn_dualProxObj_predictor_iff`,
  `isMinOn_dualProxObj_corrector_iff`.
- One-step distance estimates `prop: distance` (`eq: N-PCPM Primal Distance`,
  `eq: N-PCPM Dual Distance`) and Appendix `app: N-PCPM Proof_1` / Equation (39)
  (`eq: substitution`): `pcpm_primal_dist_le`, `pcpm_dual_dist_le`, `pcpm_combined_dist_le`.

## Formalization Notes

- In Proposition 2.3 (`prop: distance`, Equations (16) and (17) in `arXiv:2103.13560v1`),
  expanding the Lagrangian inner products from Appendix A.1 omits the inhomogeneous right-hand side
  $- \mathbf{b}$, writing $\sum_{i=1}^N A_i \mathbf{x}_i^{k+1}$ and
  $\sum_{i=1}^N A_i \mathbf{x}_i^k$ where $\sum_{i=1}^N A_i \mathbf{x}_i^{k+1} - \mathbf{b}$ and
  $\sum_{i=1}^N A_i \mathbf{x}_i^k - \mathbf{b}$ are required when $\mathbf{b} \neq \mathbf{0}$.
  When Equations (16) and (17) are summed in Appendix A.2 Equation (39)
  (`eq: substitution`), the missing $- \mathbf{b}$ terms cancel identically, so Equation
  (39) and all downstream
  convergence results hold unchanged. We prove the repaired inequalities `pcpm_primal_dist_le` and
  `pcpm_dual_dist_le`, their `b = 0` specializations, the unconditional combined estimate
  `pcpm_combined_dist_le`, and the counterexamples `exists_counterexample_printed_primal_dist` and
  `exists_counterexample_printed_dual_dist` (satisfying Assumptions 2.1–2.3 and admissible step
  size).
-/

public section

open Filter Function Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2103_13560

/-! ### 1. Synchronous N-Block and 2-Block PCPM Algorithms -/

section SynchronousPCPMAlgorithm

/-- Primal-dual iterate state $(\mathbf{x}^k, \bm{\lambda}^k, \bm{\mu}^k)$ of synchronous
$N$-block PCPM (Algorithm 1, `alg: N-PCPM`, `main.tex:226-240`). -/
structure PCPMState (N m M : ℕ) (n : Fin N → ℕ) where
  /-- Block primal iterate $\mathbf{x}^k$. -/
  x : BlockVec n
  /-- Equality multiplier iterate $\bm{\lambda}^k \in \mathbb{R}^m$. -/
  lam : EuclideanSpace ℝ (Fin m)
  /-- Inequality multiplier iterate $\bm{\mu}^k \in \mathbb{R}^M$. -/
  mu : EuclideanSpace ℝ (Fin M)

attribute [nolint defsWithUnderscore] PCPMState.x PCPMState.lam PCPMState.mu

@[ext]
theorem PCPMState.ext {N m M : ℕ} {n : Fin N → ℕ} {s₁ s₂ : PCPMState N m M n}
    (hx : s₁.x = s₂.x) (hlam : s₁.lam = s₂.lam) (hmu : s₁.mu = s₂.mu) : s₁ = s₂ := by
  cases s₁; cases s₂; congr

variable {N m M : ℕ} {n : Fin N → ℕ}

/-- Equality multiplier predictor update (`eq: N-block PCPM predictor update`,
`main.tex:199-205`): $\bm{\gamma}^{k+1} = \bm{\lambda}^k +
\rho(\sum_{i=1}^N A_i \mathbf{x}_i^k - \mathbf{b})$. -/
@[expose] noncomputable def pcpmPredictorGam (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (x : BlockVec n)
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  lam + ρ • (linearCoupling A x - b)

theorem pcpmPredictorGam_def (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (x : BlockVec n) (lam : EuclideanSpace ℝ (Fin m)) :
    pcpmPredictorGam A b ρ x lam = lam + ρ • (linearCoupling A x - b) := rfl

/-- Inequality multiplier predictor update (`eq: N-block PCPM predictor update`,
`main.tex:199-205`): $\nu_j^{k+1} = \Pi_{\mathbb{R}_+}[\mu_j^k +
\rho \sum_{i=1}^N g_{ji}(\mathbf{x}_i^k)]$. -/
@[expose] noncomputable def pcpmPredictorNu
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (x : BlockVec n) (mu : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  projNonnegVec (mu + ρ • WithLp.toLp 2 (fun j ↦ ∑ i : Fin N, g j i (x i)))

theorem pcpmPredictorNu_def (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (x : BlockVec n) (mu : EuclideanSpace ℝ (Fin M)) :
    pcpmPredictorNu g ρ x mu =
      projNonnegVec (mu + ρ • WithLp.toLp 2 (fun j ↦ ∑ i : Fin N, g j i (x i))) := rfl

@[simp, grind =]
theorem ofLp_pcpmPredictorNu (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (x : BlockVec n) (mu : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    (pcpmPredictorNu g ρ x mu).ofLp j =
      projNonneg (mu.ofLp j + ρ * ∑ i : Fin N, g j i (x i)) := rfl

theorem pcpmPredictorNu_mem_nonnegOrthant
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (x : BlockVec n) (mu : EuclideanSpace ℝ (Fin M)) :
    pcpmPredictorNu g ρ x mu ∈ nonnegOrthant M := projNonnegVec_mem_nonnegOrthant _

/-- Blockwise primal proximal objective for block $i$ in synchronous $N$-block PCPM. -/
@[expose] noncomputable def pcpmPrimalBlockObj
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (gam : EuclideanSpace ℝ (Fin m)) (nu : EuclideanSpace ℝ (Fin M))
    (xk : BlockVec n) (i : Fin N) (xi : EuclideanSpace ℝ (Fin (n i))) : ℝ :=
  f i xi + ⟪gam, toEuclideanCLM (A i) xi⟫_ℝ +
    (∑ j : Fin M, nu.ofLp j * g j i xi) + (1 / (2 * ρ)) * ‖xi - xk i‖ ^ 2

theorem pcpmPrimalBlockObj_def
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (gam : EuclideanSpace ℝ (Fin m)) (nu : EuclideanSpace ℝ (Fin M))
    (xk : BlockVec n) (i : Fin N) (xi : EuclideanSpace ℝ (Fin (n i))) :
    pcpmPrimalBlockObj f A g ρ gam nu xk i xi =
      f i xi + ⟪gam, toEuclideanCLM (A i) xi⟫_ℝ +
        (∑ j : Fin M, nu.ofLp j * g j i xi) + (1 / (2 * ρ)) * ‖xi - xk i‖ ^ 2 := rfl

/-- Convexity of the non-proximal part of block $i$'s objective when $\bm{\nu} \in \mathbb{R}_+^M$.
-/
theorem convexOn_pcpmBlockNonProx
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (gam : EuclideanSpace ℝ (Fin m)) {nu : EuclideanSpace ℝ (Fin M)}
    (hnu : nu ∈ nonnegOrthant M) (i : Fin N)
    (hfi : ConvexOn ℝ (X i) (f i)) (hgi : ∀ j : Fin M, ConvexOn ℝ (X i) (g j i)) :
    ConvexOn ℝ (X i) (fun xi ↦ f i xi + ⟪gam, toEuclideanCLM (A i) xi⟫_ℝ +
      ∑ j : Fin M, nu.ofLp j * g j i xi) := by
  have hlin : ConvexOn ℝ (X i) (fun xi ↦ ⟪gam, toEuclideanCLM (A i) xi⟫_ℝ) :=
    ⟨hfi.1, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [map_add, map_smul, inner_add_right, real_inner_smul_right, smul_eq_mul]
      exact le_rfl⟩
  have hsum : ConvexOn ℝ (X i) (fun xi ↦ ∑ j : Fin M, nu.ofLp j * g j i xi) := by
    refine ⟨hfi.1, fun x hx y hy a c ha hc hac ↦ ?_⟩
    simp only [smul_eq_mul]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := (hgi j).2 hx hy ha hc hac; simp only [smul_eq_mul] at hj
    linarith [mul_le_mul_of_nonneg_left hj (hnu j)]
  exact (hfi.add hlin).add hsum

/-- Existence and uniqueness of the $i$-th primal block update. -/
theorem existsUnique_isMinOn_pcpmPrimalBlockObj
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {ρ : ℝ} (gam : EuclideanSpace ℝ (Fin m)) {nu : EuclideanSpace ℝ (Fin M)}
    (xk : BlockVec n) (i : Fin N)
    (hXi_ne : (X i).Nonempty) (hXi_closed : IsClosed (X i))
    (hfi_conv : ConvexOn ℝ (X i) (f i)) (hfi_cont : ContinuousOn (f i) (X i))
    (hgi_conv : ∀ j : Fin M, ConvexOn ℝ (X i) (g j i))
    (hgi_cont : ∀ j : Fin M, ContinuousOn (g j i) (X i))
    (hnu : nu ∈ nonnegOrthant M) (hρ : 0 < ρ) :
    ∃! xiHat : EuclideanSpace ℝ (Fin (n i)),
      xiHat ∈ X i ∧ IsMinOn (pcpmPrimalBlockObj f A g ρ gam nu xk i) (X i) xiHat := by
  have hconv := convexOn_pcpmBlockNonProx A gam hnu i hfi_conv hgi_conv
  have hcont_sum : ∀ s : Finset (Fin M),
      ContinuousOn (fun xi ↦ ∑ j ∈ s, nu.ofLp j * g j i xi) (X i) := by
    intro s; classical
    refine Finset.induction_on s (by simpa using continuousOn_const) fun j s hjs ih ↦ ?_
    simp_rw [Finset.sum_insert hjs]
    exact (continuousOn_const.mul (hgi_cont j)).add ih
  have hcont : ContinuousOn (fun xi ↦ f i xi + ⟪gam, toEuclideanCLM (A i) xi⟫_ℝ +
      ∑ j : Fin M, nu.ofLp j * g j i xi) (X i) :=
    (hfi_cont.add (Continuous.continuousOn (by fun_prop))).add (hcont_sum Finset.univ)
  exact existsUnique_isMinOn_prox hXi_ne hXi_closed hconv hcont hρ (xk i)

/-- Parallel primal minimization step $\mathbf{x}^{k+1}$ of synchronous $N$-block PCPM
(`eq: N-block PCPM primal minimization`, `main.tex:209-215`). -/
@[expose] noncomputable def pcpmPrimalStep
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (gam : EuclideanSpace ℝ (Fin m)) (nu : EuclideanSpace ℝ (Fin M))
    (xk : BlockVec n) : BlockVec n := fun i ↦ by
  classical
  exact if h : ∃ xi ∈ X i, IsMinOn (pcpmPrimalBlockObj f A g ρ gam nu xk i) (X i) xi
    then h.choose else xk i

/-- Under standing closed-convex block assumptions and $\rho > 0$, `pcpmPrimalStep` belongs to
$\mathcal{X}_i$ and minimizes `pcpmPrimalBlockObj` on each block $i$. -/
theorem pcpmPrimalStep_mem_and_isMinOn
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {ρ : ℝ} (gam : EuclideanSpace ℝ (Fin m)) {nu : EuclideanSpace ℝ (Fin M)} (xk : BlockVec n)
    (hX_ne : ∀ i : Fin N, (X i).Nonempty) (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i))
    (hg_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ (X i) (g j i))
    (hg_cont : ∀ (j : Fin M) (i : Fin N), ContinuousOn (g j i) (X i))
    (hnu : nu ∈ nonnegOrthant M) (hρ : 0 < ρ) (i : Fin N) :
    pcpmPrimalStep X f A g ρ gam nu xk i ∈ X i ∧
      IsMinOn (pcpmPrimalBlockObj f A g ρ gam nu xk i) (X i)
        (pcpmPrimalStep X f A g ρ gam nu xk i) := by
  classical
  obtain ⟨xiHat, hxiHat, _⟩ := existsUnique_isMinOn_pcpmPrimalBlockObj A gam xk i
    (hX_ne i) (hX_closed i) (hf_conv i) (hf_cont i) (fun j ↦ hg_conv j i) (fun j ↦ hg_cont j i)
    hnu hρ
  have hex : ∃ xi ∈ X i, IsMinOn (pcpmPrimalBlockObj f A g ρ gam nu xk i) (X i) xi :=
    ⟨xiHat, hxiHat.1, hxiHat.2⟩
  dsimp only [pcpmPrimalStep]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2⟩

/-- Block-separable minimization of the global proximal Lagrangian. -/
theorem isMinOn_lagrangian_add_prox_of_forall_isMinOn
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {ρ : ℝ} (gam : EuclideanSpace ℝ (Fin m)) (nu : EuclideanSpace ℝ (Fin M))
    (xk xNext : BlockVec n)
    (hmin : ∀ i : Fin N, IsMinOn (pcpmPrimalBlockObj f A g ρ gam nu xk i) (X i) (xNext i)) :
    IsMinOn (fun x : BlockVec n ↦
      lagrangian f A b g x gam nu + (1 / (2 * ρ)) * blockNormSq (x - xk))
      {x : BlockVec n | ∀ i : Fin N, x i ∈ X i} xNext := by
  have hdecomp : ∀ x : BlockVec n,
      lagrangian f A b g x gam nu + (1 / (2 * ρ)) * blockNormSq (x - xk) =
        (∑ i : Fin N, pcpmPrimalBlockObj f A g ρ gam nu xk i (x i)) - ⟪gam, b⟫_ℝ := fun x ↦ by
    rw [lagrangian_def, blockNormSq_def, linearCoupling_def, inner_sub_right, inner_sum,
      Finset.mul_sum]
    dsimp only [pcpmPrimalBlockObj]
    have hswap : (∑ j : Fin M, nu.ofLp j * ∑ i : Fin N, g j i (x i)) =
        ∑ i : Fin N, ∑ j : Fin M, nu.ofLp j * g j i (x i) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]; simp only [Pi.sub_apply, Finset.sum_add_distrib]; ring
  intro x hx
  change lagrangian f A b g xNext gam nu + (1 / (2 * ρ)) * blockNormSq (xNext - xk) ≤
    lagrangian f A b g x gam nu + (1 / (2 * ρ)) * blockNormSq (x - xk)
  rw [hdecomp xNext, hdecomp x]
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hmin i (hx i)]

/-- Equality multiplier corrector update $\bm{\lambda}^{k+1} = \bm{\lambda}^k +
\rho(\sum_{i=1}^N A_i \mathbf{x}_i^{k+1} - \mathbf{b})$. -/
@[expose] noncomputable def pcpmCorrectorLam (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (xNext : BlockVec n)
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  lam + ρ • (linearCoupling A xNext - b)

theorem pcpmCorrectorLam_def (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (xNext : BlockVec n)
    (lam : EuclideanSpace ℝ (Fin m)) :
    pcpmCorrectorLam A b ρ xNext lam = lam + ρ • (linearCoupling A xNext - b) := rfl

/-- Inequality multiplier corrector update $\mu_j^{k+1} = \Pi_{\mathbb{R}_+}[\mu_j^k +
\rho \sum_{i=1}^N g_{ji}(\mathbf{x}_i^{k+1})]$. -/
@[expose] noncomputable def pcpmCorrectorMu
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (xNext : BlockVec n) (mu : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  projNonnegVec (mu + ρ • WithLp.toLp 2 (fun j ↦ ∑ i : Fin N, g j i (xNext i)))

theorem pcpmCorrectorMu_def (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (xNext : BlockVec n) (mu : EuclideanSpace ℝ (Fin M)) :
    pcpmCorrectorMu g ρ xNext mu =
      projNonnegVec (mu + ρ • WithLp.toLp 2 (fun j ↦ ∑ i : Fin N, g j i (xNext i))) := rfl

@[simp, grind =]
theorem ofLp_pcpmCorrectorMu (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (xNext : BlockVec n) (mu : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    (pcpmCorrectorMu g ρ xNext mu).ofLp j =
      projNonneg (mu.ofLp j + ρ * ∑ i : Fin N, g j i (xNext i)) := rfl

theorem pcpmCorrectorMu_mem_nonnegOrthant
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (xNext : BlockVec n) (mu : EuclideanSpace ℝ (Fin M)) :
    pcpmCorrectorMu g ρ xNext mu ∈ nonnegOrthant M := projNonnegVec_mem_nonnegOrthant _

/-- One full predictor-primal-corrector iteration of synchronous $N$-block PCPM
(Algorithm 1, `alg: N-PCPM`, `main.tex:226-240`). -/
@[expose] noncomputable def pcpmStep
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (s : PCPMState N m M n) : PCPMState N m M n :=
  let gam := pcpmPredictorGam A b ρ s.x s.lam
  let nu := pcpmPredictorNu g ρ s.x s.mu
  let xNext := pcpmPrimalStep X f A g ρ gam nu s.x
  { x := xNext
    lam := pcpmCorrectorLam A b ρ xNext s.lam
    mu := pcpmCorrectorMu g ρ xNext s.mu }

theorem pcpmStep_def
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (s : PCPMState N m M n) :
    pcpmStep X f A b g ρ s =
      let gam := pcpmPredictorGam A b ρ s.x s.lam
      let nu := pcpmPredictorNu g ρ s.x s.mu
      let xNext := pcpmPrimalStep X f A g ρ gam nu s.x
      { x := xNext
        lam := pcpmCorrectorLam A b ρ xNext s.lam
        mu := pcpmCorrectorMu g ρ xNext s.mu } := rfl

/-- Trajectory $\{\mathbf{x}^k, \bm{\lambda}^k, \bm{\mu}^k\}_{k \ge 0}$ generated by synchronous
$N$-block PCPM (Algorithm 1, `alg: N-PCPM`, `main.tex:226-240`). -/
@[expose] noncomputable def pcpmIter
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (s₀ : PCPMState N m M n) : ℕ → PCPMState N m M n
  | 0 => s₀
  | k + 1 => pcpmStep X f A b g ρ (pcpmIter X f A b g ρ s₀ k)

@[simp, grind =]
theorem pcpmIter_zero
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (s₀ : PCPMState N m M n) : pcpmIter X f A b g ρ s₀ 0 = s₀ := rfl

@[simp, grind =]
theorem pcpmIter_succ
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (s₀ : PCPMState N m M n) (k : ℕ) :
    pcpmIter X f A b g ρ s₀ (k + 1) = pcpmStep X f A b g ρ (pcpmIter X f A b g ρ s₀ k) := rfl

attribute [nolint defsWithUnderscore] pcpmPredictorGam pcpmPredictorNu pcpmPrimalBlockObj
  pcpmPrimalStep pcpmCorrectorLam pcpmCorrectorMu pcpmStep pcpmIter

end SynchronousPCPMAlgorithm

section TwoBlockPCPM

/-- Block dimension map `![n₁, n₂]` for the $2$-block linearly constrained PCPM problem. -/
@[expose, nolint defsWithUnderscore] def twoBlockDim (n₁ n₂ : ℕ) : Fin 2 → ℕ := ![n₁, n₂]

@[simp] theorem twoBlockDim_zero (n₁ n₂ : ℕ) : twoBlockDim n₁ n₂ 0 = n₁ := rfl
@[simp] theorem twoBlockDim_one (n₁ n₂ : ℕ) : twoBlockDim n₁ n₂ 1 = n₂ := rfl

/-- Two-block coupling matrix family `(A₁, A₂)`. -/
@[expose] def twoBlockMatrices {m n₁ n₂ : ℕ} (A₁ : Matrix (Fin m) (Fin n₁) ℝ)
    (A₂ : Matrix (Fin m) (Fin n₂) ℝ) : ∀ i : Fin 2, Matrix (Fin m) (Fin (twoBlockDim n₁ n₂ i)) ℝ
  | 0 => A₁
  | 1 => A₂

/-- Two-block objective functions `(f₁, f₂)`. -/
@[expose] def twoBlockObjs {n₁ n₂ : ℕ} (f₁ : EuclideanSpace ℝ (Fin n₁) → ℝ)
    (f₂ : EuclideanSpace ℝ (Fin n₂) → ℝ) :
    ∀ i : Fin 2, EuclideanSpace ℝ (Fin (twoBlockDim n₁ n₂ i)) → ℝ
  | 0 => f₁
  | 1 => f₂

/-- Empty inequality family $M = 0$ for purely linearly constrained problems. -/
@[expose, nolint defsWithUnderscore] def emptyIneq {N : ℕ} (n : Fin N → ℕ) :
    Fin 0 → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ := fun j ↦ Fin.elim0 j

/-- Lagrangian of the $2$-block linearly constrained optimization problem. -/
@[expose] noncomputable def twoBlockLagrangian {m n₁ n₂ : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin n₁) → ℝ) (f₂ : EuclideanSpace ℝ (Fin n₂) → ℝ)
    (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₁ : EuclideanSpace ℝ (Fin n₁))
    (x₂ : EuclideanSpace ℝ (Fin n₂)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f₁ x₁ + f₂ x₂ + ⟪lam, toEuclideanCLM A₁ x₁ + toEuclideanCLM A₂ x₂ - b⟫_ℝ

/-- Two-block equality multiplier predictor update. -/
@[expose] noncomputable def twoBlockPredictor {m n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (x₁ : EuclideanSpace ℝ (Fin n₁))
    (x₂ : EuclideanSpace ℝ (Fin n₂)) (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  lam + ρ • (toEuclideanCLM A₁ x₁ + toEuclideanCLM A₂ x₂ - b)

/-- Two-block equality multiplier corrector update. -/
@[expose] noncomputable def twoBlockCorrector {m n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (x₁Next : EuclideanSpace ℝ (Fin n₁))
    (x₂Next : EuclideanSpace ℝ (Fin n₂)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  lam + ρ • (toEuclideanCLM A₁ x₁Next + toEuclideanCLM A₂ x₂Next - b)

/-- Exact specialization bridge from $N$-block PCPM ($N = 2, M = 0$) to $2$-block PCPM. -/
theorem twoBlock_eq_pcpm {m n₁ n₂ : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin n₁) → ℝ) (f₂ : EuclideanSpace ℝ (Fin n₂) → ℝ)
    (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (x : BlockVec (twoBlockDim n₁ n₂))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin 0)) :
    lagrangian (twoBlockObjs f₁ f₂) (twoBlockMatrices A₁ A₂) b
        (emptyIneq (twoBlockDim n₁ n₂)) x lam mu =
      twoBlockLagrangian f₁ f₂ A₁ A₂ b (x 0) (x 1) lam ∧
    pcpmPredictorGam (twoBlockMatrices A₁ A₂) b ρ x lam =
      twoBlockPredictor A₁ A₂ b ρ (x 0) (x 1) lam ∧
    pcpmCorrectorLam (twoBlockMatrices A₁ A₂) b ρ x lam =
      twoBlockCorrector A₁ A₂ b ρ (x 0) (x 1) lam := by
  rw [lagrangian_def, linearCoupling_def]
  dsimp only [twoBlockLagrangian, pcpmPredictorGam, twoBlockPredictor,
    pcpmCorrectorLam, twoBlockCorrector]
  rw [linearCoupling_def]
  simp only [Fin.sum_univ_two, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    twoBlockObjs, twoBlockMatrices]
  exact ⟨rfl, rfl, rfl⟩

/-- Two-block proximal augmented Lagrangian objective:
$\mathcal{L}_\rho(\mathbf{x}_1, \mathbf{x}_2, \bm{\lambda}^k) =
\mathcal{L}(\mathbf{x}_1, \mathbf{x}_2, \bm{\lambda}^k) + \frac{\rho}{2}\lVert A_1 \mathbf{x}_1 +
A_2 \mathbf{x}_2 - \mathbf{b}\rVert_2^2 + \frac{1}{2\rho}\lVert \mathbf{x}_1 - \mathbf{x}_1^k
\rVert_2^2 + \frac{1}{2\rho}\lVert \mathbf{x}_2 - \mathbf{x}_2^k \rVert_2^2$. -/
@[expose] noncomputable def twoBlockProxAugLagrangian {m n₁ n₂ : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin n₁) → ℝ) (f₂ : EuclideanSpace ℝ (Fin n₂) → ℝ)
    (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (x₁k : EuclideanSpace ℝ (Fin n₁)) (x₂k : EuclideanSpace ℝ (Fin n₂))
    (lamk : EuclideanSpace ℝ (Fin m))
    (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)) : ℝ :=
  twoBlockLagrangian f₁ f₂ A₁ A₂ b x₁ x₂ lamk +
    (ρ / 2) * ‖toEuclideanCLM A₁ x₁ + toEuclideanCLM A₂ x₂ - b‖ ^ 2 +
    (1 / (2 * ρ)) * ‖x₁ - x₁k‖ ^ 2 + (1 / (2 * ρ)) * ‖x₂ - x₂k‖ ^ 2

theorem twoBlockProxAugLagrangian_def {m n₁ n₂ : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin n₁) → ℝ) (f₂ : EuclideanSpace ℝ (Fin n₂) → ℝ)
    (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (x₁k : EuclideanSpace ℝ (Fin n₁)) (x₂k : EuclideanSpace ℝ (Fin n₂))
    (lamk : EuclideanSpace ℝ (Fin m))
    (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    twoBlockProxAugLagrangian f₁ f₂ A₁ A₂ b ρ x₁k x₂k lamk x₁ x₂ =
      twoBlockLagrangian f₁ f₂ A₁ A₂ b x₁ x₂ lamk +
        (ρ / 2) * ‖toEuclideanCLM A₁ x₁ + toEuclideanCLM A₂ x₂ - b‖ ^ 2 +
        (1 / (2 * ρ)) * ‖x₁ - x₁k‖ ^ 2 + (1 / (2 * ρ)) * ‖x₂ - x₂k‖ ^ 2 := rfl

/-- Two-block primal proximal minimization objective:
$f_1(\mathbf{x}_1) + f_2(\mathbf{x}_2) + \langle \bm{\mu}^{k+1}, A_1 \mathbf{x}_1 +
A_2 \mathbf{x}_2 - \mathbf{b} \rangle + \frac{1}{2\rho}\lVert \mathbf{x}_1 - \mathbf{x}_1^k
\rVert_2^2 + \frac{1}{2\rho}\lVert \mathbf{x}_2 - \mathbf{x}_2^k \rVert_2^2$. -/
@[expose] noncomputable def twoBlockPrimalObj {m n₁ n₂ : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin n₁) → ℝ) (f₂ : EuclideanSpace ℝ (Fin n₂) → ℝ)
    (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (x₁k : EuclideanSpace ℝ (Fin n₁)) (x₂k : EuclideanSpace ℝ (Fin n₂))
    (muNext : EuclideanSpace ℝ (Fin m))
    (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)) : ℝ :=
  f₁ x₁ + f₂ x₂ + ⟪muNext, toEuclideanCLM A₁ x₁ + toEuclideanCLM A₂ x₂ - b⟫_ℝ +
    (1 / (2 * ρ)) * ‖x₁ - x₁k‖ ^ 2 + (1 / (2 * ρ)) * ‖x₂ - x₂k‖ ^ 2

theorem twoBlockPrimalObj_def {m n₁ n₂ : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin n₁) → ℝ) (f₂ : EuclideanSpace ℝ (Fin n₂) → ℝ)
    (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (x₁k : EuclideanSpace ℝ (Fin n₁)) (x₂k : EuclideanSpace ℝ (Fin n₂))
    (muNext : EuclideanSpace ℝ (Fin m))
    (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ x₁k x₂k muNext x₁ x₂ =
      f₁ x₁ + f₂ x₂ + ⟪muNext, toEuclideanCLM A₁ x₁ + toEuclideanCLM A₂ x₂ - b⟫_ℝ +
        (1 / (2 * ρ)) * ‖x₁ - x₁k‖ ^ 2 + (1 / (2 * ρ)) * ‖x₂ - x₂k‖ ^ 2 := rfl

/-- Decomposition of `twoBlockPrimalObj` into the sum of the two block subproblem objectives
`pcpmPrimalBlockObj` at $N = 2, M = 0$ minus the constant $\langle \bm{\mu}^{k+1}, \mathbf{b}
\rangle$. -/
theorem twoBlockPrimalObj_eq_sum_pcpmPrimalBlockObj {m n₁ n₂ : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin n₁) → ℝ) (f₂ : EuclideanSpace ℝ (Fin n₂) → ℝ)
    (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (muNext : EuclideanSpace ℝ (Fin m)) (nu : EuclideanSpace ℝ (Fin 0))
    (xk x : BlockVec (twoBlockDim n₁ n₂)) :
    twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext (x 0) (x 1) =
      (∑ i : Fin 2, pcpmPrimalBlockObj (twoBlockObjs f₁ f₂) (twoBlockMatrices A₁ A₂)
        (emptyIneq (twoBlockDim n₁ n₂)) ρ muNext nu xk i (x i)) - ⟪muNext, b⟫_ℝ := by
  have hb0 : pcpmPrimalBlockObj (twoBlockObjs f₁ f₂) (twoBlockMatrices A₁ A₂)
      (emptyIneq (twoBlockDim n₁ n₂)) ρ muNext nu xk 0 (x 0) =
      f₁ (x 0) + ⟪muNext, toEuclideanCLM A₁ (x 0)⟫_ℝ +
        (1 / (2 * ρ)) * ‖(x 0 : EuclideanSpace ℝ (Fin n₁)) - xk 0‖ ^ 2 := by
    rw [pcpmPrimalBlockObj_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, twoBlockObjs, twoBlockMatrices]
    rfl
  have hb1 : pcpmPrimalBlockObj (twoBlockObjs f₁ f₂) (twoBlockMatrices A₁ A₂)
      (emptyIneq (twoBlockDim n₁ n₂)) ρ muNext nu xk 1 (x 1) =
      f₂ (x 1) + ⟪muNext, toEuclideanCLM A₂ (x 1)⟫_ℝ +
        (1 / (2 * ρ)) * ‖(x 1 : EuclideanSpace ℝ (Fin n₂)) - xk 1‖ ^ 2 := by
    rw [pcpmPrimalBlockObj_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, twoBlockObjs, twoBlockMatrices]
    rfl
  rw [Fin.sum_univ_two, hb0, hb1]
  have hdef : twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext (x 0) (x 1) =
      f₁ (x 0) + f₂ (x 1) + ⟪muNext, toEuclideanCLM A₁ (x 0) + toEuclideanCLM A₂ (x 1) - b⟫_ℝ +
        (1 / (2 * ρ)) * ‖(x 0 : EuclideanSpace ℝ (Fin n₁)) - xk 0‖ ^ 2 +
        (1 / (2 * ρ)) * ‖(x 1 : EuclideanSpace ℝ (Fin n₂)) - xk 1‖ ^ 2 := rfl
  rw [hdef, inner_sub_right, inner_add_right]
  ring

/-- Separability of `twoBlockPrimalObj`: joint minimization over $\mathbb{R}^{n_1} \times
\mathbb{R}^{n_2}$ is equivalent to parallel blockwise minimization of `pcpmPrimalBlockObj` at
$N = 2, M = 0$. -/
theorem isMinOn_twoBlockPrimalObj_iff {m n₁ n₂ : ℕ}
    (f₁ : EuclideanSpace ℝ (Fin n₁) → ℝ) (f₂ : EuclideanSpace ℝ (Fin n₂) → ℝ)
    (A₁ : Matrix (Fin m) (Fin n₁) ℝ) (A₂ : Matrix (Fin m) (Fin n₂) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (muNext : EuclideanSpace ℝ (Fin m)) (nu : EuclideanSpace ℝ (Fin 0))
    (xk xStar : BlockVec (twoBlockDim n₁ n₂)) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext p.1 p.2)
      Set.univ (xStar 0, xStar 1) ↔
      ∀ i : Fin 2, IsMinOn (pcpmPrimalBlockObj (twoBlockObjs f₁ f₂) (twoBlockMatrices A₁ A₂)
        (emptyIneq (twoBlockDim n₁ n₂)) ρ muNext nu xk i) Set.univ (xStar i) := by
  let obj := pcpmPrimalBlockObj (twoBlockObjs f₁ f₂) (twoBlockMatrices A₁ A₂)
    (emptyIneq (twoBlockDim n₁ n₂)) ρ muNext nu xk
  constructor
  · intro hmin
    refine Fin.forall_fin_two.mpr ⟨fun y _ ↦ ?_, fun y _ ↦ ?_⟩
    · have h := hmin (Set.mem_univ (y, xStar 1))
      change twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext (xStar 0) (xStar 1) ≤
        twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext y (xStar 1) at h
      let yVec : BlockVec (twoBlockDim n₁ n₂) := fun | 0 => y | 1 => xStar 1
      have h0 : twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext (xStar 0) (xStar 1) =
          obj 0 (xStar 0) + obj 1 (xStar 1) - ⟪muNext, b⟫_ℝ := by
        simpa only [Fin.sum_univ_two, obj] using
          twoBlockPrimalObj_eq_sum_pcpmPrimalBlockObj f₁ f₂ A₁ A₂ b ρ muNext nu xk xStar
      have h1 : twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext y (xStar 1) =
          obj 0 y + obj 1 (xStar 1) - ⟪muNext, b⟫_ℝ := by
        simpa only [Fin.sum_univ_two, obj, yVec] using
          twoBlockPrimalObj_eq_sum_pcpmPrimalBlockObj f₁ f₂ A₁ A₂ b ρ muNext nu xk yVec
      change obj 0 (xStar 0) ≤ obj 0 y
      linarith
    · have h := hmin (Set.mem_univ (xStar 0, y))
      change twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext (xStar 0) (xStar 1) ≤
        twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext (xStar 0) y at h
      let yVec : BlockVec (twoBlockDim n₁ n₂) := fun | 0 => xStar 0 | 1 => y
      have h0 : twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext (xStar 0) (xStar 1) =
          obj 0 (xStar 0) + obj 1 (xStar 1) - ⟪muNext, b⟫_ℝ := by
        simpa only [Fin.sum_univ_two, obj] using
          twoBlockPrimalObj_eq_sum_pcpmPrimalBlockObj f₁ f₂ A₁ A₂ b ρ muNext nu xk xStar
      have h1 : twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext (xStar 0) y =
          obj 0 (xStar 0) + obj 1 y - ⟪muNext, b⟫_ℝ := by
        simpa only [Fin.sum_univ_two, obj, yVec] using
          twoBlockPrimalObj_eq_sum_pcpmPrimalBlockObj f₁ f₂ A₁ A₂ b ρ muNext nu xk yVec
      change obj 1 (xStar 1) ≤ obj 1 y
      linarith
  · intro hmin p _
    let pVec : BlockVec (twoBlockDim n₁ n₂) := fun | 0 => p.1 | 1 => p.2
    change twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext (xStar 0) (xStar 1) ≤
      twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext p.1 p.2
    have h0 : twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext (xStar 0) (xStar 1) =
        obj 0 (xStar 0) + obj 1 (xStar 1) - ⟪muNext, b⟫_ℝ := by
      simpa only [Fin.sum_univ_two, obj] using
        twoBlockPrimalObj_eq_sum_pcpmPrimalBlockObj f₁ f₂ A₁ A₂ b ρ muNext nu xk xStar
    have h1 : twoBlockPrimalObj f₁ f₂ A₁ A₂ b ρ (xk 0) (xk 1) muNext p.1 p.2 =
        obj 0 p.1 + obj 1 p.2 - ⟪muNext, b⟫_ℝ := by
      simpa only [Fin.sum_univ_two, obj, pVec] using
        twoBlockPrimalObj_eq_sum_pcpmPrimalBlockObj f₁ f₂ A₁ A₂ b ρ muNext nu xk pVec
    have hm0 : obj 0 (xStar 0) ≤ obj 0 p.1 := hmin 0 (Set.mem_univ p.1)
    have hm1 : obj 1 (xStar 1) ≤ obj 1 p.2 := hmin 1 (Set.mem_univ p.2)
    linarith

attribute [nolint defsWithUnderscore] twoBlockMatrices twoBlockObjs twoBlockLagrangian
  twoBlockPredictor twoBlockCorrector twoBlockProxAugLagrangian twoBlockPrimalObj

end TwoBlockPCPM

/-! ### 2. Dual Proximal Equivalence, Distance Estimates, and `b ≠ 0` Counterexamples -/

section DualAndDistance

variable {N m M : ℕ} {n : Fin N → ℕ}

/-- Feasible dual domain $\mathbb{R}^m \times \mathbb{R}_+^M$. -/
@[expose, nolint defsWithUnderscore]
def dualFeasibleSet (m M : ℕ) : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin M)) :=
  {p | p.2 ∈ nonnegOrthant M}

@[simp, grind =]
theorem mem_dualFeasibleSet_iff {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin M)} :
    p ∈ dualFeasibleSet m M ↔ p.2 ∈ nonnegOrthant M := .rfl

theorem convex_dualFeasibleSet (m M : ℕ) : Convex ℝ (dualFeasibleSet m M) :=
  fun _ hx _ hy _ _ ha hc hac ↦ convex_nonnegOrthant M hx hy ha hc hac

/-- Dual proximal objective $-\mathcal{L}(\mathbf{x}, \bm{\lambda}, \bm{\mu}) +
\frac{1}{2\rho}\lVert \bm{\lambda} - \bm{\lambda}^k \rVert_2^2 +
\frac{1}{2\rho}\lVert \bm{\mu} - \bm{\mu}^k \rVert_2^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dualProxObj
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (x : BlockVec n) (lamk : EuclideanSpace ℝ (Fin m))
    (muk : EuclideanSpace ℝ (Fin M))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin M)) : ℝ :=
  -lagrangian f A b g x p.1 p.2 +
    (1 / (2 * ρ)) * ‖p.1 - lamk‖ ^ 2 + (1 / (2 * ρ)) * ‖p.2 - muk‖ ^ 2

theorem dualProxObj_def
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (ρ : ℝ) (x : BlockVec n) (lamk : EuclideanSpace ℝ (Fin m))
    (muk : EuclideanSpace ℝ (Fin M))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin M)) :
    dualProxObj f A b g ρ x lamk muk p =
      -lagrangian f A b g x p.1 p.2 +
        (1 / (2 * ρ)) * ‖p.1 - lamk‖ ^ 2 + (1 / (2 * ρ)) * ‖p.2 - muk‖ ^ 2 := rfl

private lemma dualProxObj_eq_norm_sq_add_const
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (x : BlockVec n)
    (lamk : EuclideanSpace ℝ (Fin m)) (muk : EuclideanSpace ℝ (Fin M))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin M)) :
    let vLam := lamk + ρ • (linearCoupling A x - b)
    let gVec : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun j ↦ ∑ i : Fin N, g j i (x i))
    let vMu := muk + ρ • gVec
    dualProxObj f A b g ρ x lamk muk p =
      (1 / (2 * ρ)) * ‖p.1 - vLam‖ ^ 2 + (1 / (2 * ρ)) * ‖p.2 - vMu‖ ^ 2 +
        (-(∑ i : Fin N, f i (x i)) - ⟪lamk, linearCoupling A x - b⟫_ℝ -
          (ρ / 2) * ‖linearCoupling A x - b‖ ^ 2 - ⟪muk, gVec⟫_ℝ - (ρ / 2) * ‖gVec‖ ^ 2) := by
  intro vLam gVec vMu
  have hne : ρ ≠ 0 := hρ.ne'
  have hlam_sq : ‖p.1 - vLam‖ ^ 2 =
      ‖p.1 - lamk‖ ^ 2 - 2 * (ρ * ⟪p.1 - lamk, linearCoupling A x - b⟫_ℝ) +
        (ρ * ‖linearCoupling A x - b‖) ^ 2 := by
    have heq : p.1 - vLam = (p.1 - lamk) - ρ • (linearCoupling A x - b) := by
      dsimp [vLam]; abel_nf
    rw [heq, norm_sub_sq_real (p.1 - lamk) (ρ • (linearCoupling A x - b)),
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg hρ.le]
  have hmu_sq : ‖p.2 - vMu‖ ^ 2 =
      ‖p.2 - muk‖ ^ 2 - 2 * (ρ * ⟪p.2 - muk, gVec⟫_ℝ) + (ρ * ‖gVec‖) ^ 2 := by
    have heq : p.2 - vMu = (p.2 - muk) - ρ • gVec := by dsimp [vMu]; abel_nf
    rw [heq, norm_sub_sq_real (p.2 - muk) (ρ • gVec),
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg hρ.le]
  rw [hlam_sq, hmu_sq]
  have hinner_lam : ⟪p.1 - lamk, linearCoupling A x - b⟫_ℝ =
      ⟪p.1, linearCoupling A x - b⟫_ℝ - ⟪lamk, linearCoupling A x - b⟫_ℝ := inner_sub_left _ _ _
  have hinner_mu : ⟪p.2 - muk, gVec⟫_ℝ =
      (∑ j : Fin M, p.2.ofLp j * ∑ i : Fin N, g j i (x i)) - ⟪muk, gVec⟫_ℝ := by
    rw [inner_sub_left]; congr 1
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; dsimp [gVec]; ring
  rw [hinner_lam, hinner_mu]
  dsimp only [dualProxObj]; rw [lagrangian_def]
  field_simp [hne]; ring

private lemma isMinOn_dualProxObj_iff
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (x : BlockVec n)
    (lamk : EuclideanSpace ℝ (Fin m)) (muk : EuclideanSpace ℝ (Fin M))
    (pHat : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin M)) :
    (pHat ∈ dualFeasibleSet m M ∧
      IsMinOn (dualProxObj f A b g ρ x lamk muk) (dualFeasibleSet m M) pHat) ↔
      pHat = (pcpmPredictorGam A b ρ x lamk, pcpmPredictorNu g ρ x muk) := by
  set vLam := lamk + ρ • (linearCoupling A x - b)
  set gVec : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun j ↦ ∑ i : Fin N, g j i (x i))
  set vMu := muk + ρ • gVec
  have hpos : 0 < 1 / (2 * ρ) := by positivity
  have hproj := isMinOn_norm_sub_sq_projNonnegVec vMu
  have hTarget_mem : (vLam, projNonnegVec vMu) ∈ dualFeasibleSet m M :=
    projNonnegVec_mem_nonnegOrthant vMu
  have hTarget_min : IsMinOn (dualProxObj f A b g ρ x lamk muk)
      (dualFeasibleSet m M) (vLam, projNonnegVec vMu) := by
    intro q hq
    change dualProxObj f A b g ρ x lamk muk (vLam, projNonnegVec vMu) ≤
      dualProxObj f A b g ρ x lamk muk q
    rw [dualProxObj_eq_norm_sq_add_const f A b g hρ x lamk muk (vLam, projNonnegVec vMu),
      dualProxObj_eq_norm_sq_add_const f A b g hρ x lamk muk q]
    have h1 : 0 ≤ (1 / (2 * ρ)) * ‖q.1 - vLam‖ ^ 2 := by positivity
    have h2 : (1 / (2 * ρ)) * ‖projNonnegVec vMu - vMu‖ ^ 2 ≤
        (1 / (2 * ρ)) * ‖q.2 - vMu‖ ^ 2 := mul_le_mul_of_nonneg_left (hproj.1 hq) hpos.le
    have hz : (1 / (2 * ρ)) * ‖(vLam, projNonnegVec vMu).1 - vLam‖ ^ 2 = 0 := by simp
    have hproj2 : ‖(vLam, projNonnegVec vMu).2 - vMu‖ ^ 2 = ‖projNonnegVec vMu - vMu‖ ^ 2 := rfl
    linarith
  constructor
  · rintro ⟨hp_mem, hp_min⟩
    have hle := hp_min hTarget_mem
    change dualProxObj f A b g ρ x lamk muk pHat ≤
      dualProxObj f A b g ρ x lamk muk (vLam, projNonnegVec vMu) at hle
    rw [dualProxObj_eq_norm_sq_add_const f A b g hρ x lamk muk pHat,
      dualProxObj_eq_norm_sq_add_const f A b g hρ x lamk muk (vLam, projNonnegVec vMu)] at hle
    have hz : (1 / (2 * ρ)) * ‖(vLam, projNonnegVec vMu).1 - vLam‖ ^ 2 = 0 := by simp
    have hproj2 : ‖(vLam, projNonnegVec vMu).2 - vMu‖ ^ 2 = ‖projNonnegVec vMu - vMu‖ ^ 2 := rfl
    have hsum_le : (1 / (2 * ρ)) * ‖pHat.1 - vLam‖ ^ 2 + (1 / (2 * ρ)) * ‖pHat.2 - vMu‖ ^ 2 ≤
        (1 / (2 * ρ)) * ‖projNonnegVec vMu - vMu‖ ^ 2 := by linarith
    have hmu_ge : ‖projNonnegVec vMu - vMu‖ ^ 2 ≤ ‖pHat.2 - vMu‖ ^ 2 := hproj.1 hp_mem
    have hmu_mul_ge : (1 / (2 * ρ)) * ‖projNonnegVec vMu - vMu‖ ^ 2 ≤
        (1 / (2 * ρ)) * ‖pHat.2 - vMu‖ ^ 2 := mul_le_mul_of_nonneg_left hmu_ge hpos.le
    have hlam_nn : 0 ≤ (1 / (2 * ρ)) * ‖pHat.1 - vLam‖ ^ 2 := by positivity
    have hlam_sq_le : ‖pHat.1 - vLam‖ ^ 2 ≤ 0 := by nlinarith
    have hp1 : pHat.1 = vLam :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hlam_sq_le (sq_nonneg _))))
    have hmu_sq_le : ‖pHat.2 - vMu‖ ^ 2 ≤ ‖projNonnegVec vMu - vMu‖ ^ 2 := by nlinarith
    have hp2 : pHat.2 = projNonnegVec vMu := hproj.2 pHat.2 hp_mem fun w hw ↦
      hmu_sq_le.trans (hproj.1 hw)
    exact Prod.ext hp1 hp2
  · rintro rfl
    exact ⟨hTarget_mem, hTarget_min⟩

/-- **Dual proximal characterization of the predictor step** (Lemma 2.2, `lem: Dual`,
`main.tex:270-280`): for $\rho > 0$, $(\bm{\gamma}^{k+1}, \bm{\nu}^{k+1})$ is the unique minimizer
of $-\mathcal{L}(\mathbf{x}^k, \bm{\lambda}, \bm{\mu}) +
\frac{1}{2\rho}\lVert \bm{\lambda} - \bm{\lambda}^k \rVert_2^2 +
\frac{1}{2\rho}\lVert \bm{\mu} - \bm{\mu}^k \rVert_2^2$ over
$(\bm{\lambda}, \bm{\mu}) \in \mathbb{R}^m \times \mathbb{R}_+^M$. -/
theorem isMinOn_dualProxObj_predictor_iff
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (xk : BlockVec n)
    (lamk : EuclideanSpace ℝ (Fin m)) (muk : EuclideanSpace ℝ (Fin M))
    (pHat : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin M)) :
    (pHat ∈ dualFeasibleSet m M ∧
      IsMinOn (dualProxObj f A b g ρ xk lamk muk) (dualFeasibleSet m M) pHat) ↔
      pHat = (pcpmPredictorGam A b ρ xk lamk, pcpmPredictorNu g ρ xk muk) :=
  isMinOn_dualProxObj_iff f A b g hρ xk lamk muk pHat

/-- **Dual proximal characterization of the corrector step** (Lemma 2.2, `lem: Dual`,
`main.tex:270-280`): for $\rho > 0$, $(\bm{\lambda}^{k+1}, \bm{\mu}^{k+1})$ is the unique minimizer
of $-\mathcal{L}(\mathbf{x}^{k+1}, \bm{\lambda}, \bm{\mu}) +
\frac{1}{2\rho}\lVert \bm{\lambda} - \bm{\lambda}^k \rVert_2^2 +
\frac{1}{2\rho}\lVert \bm{\mu} - \bm{\mu}^k \rVert_2^2$ over
$(\bm{\lambda}, \bm{\mu}) \in \mathbb{R}^m \times \mathbb{R}_+^M$. -/
theorem isMinOn_dualProxObj_corrector_iff
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (xNext : BlockVec n)
    (lamk : EuclideanSpace ℝ (Fin m)) (muk : EuclideanSpace ℝ (Fin M))
    (pHat : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin M)) :
    (pHat ∈ dualFeasibleSet m M ∧
      IsMinOn (dualProxObj f A b g ρ xNext lamk muk) (dualFeasibleSet m M) pHat) ↔
      pHat = (pcpmCorrectorLam A b ρ xNext lamk, pcpmCorrectorMu g ρ xNext muk) :=
  isMinOn_dualProxObj_iff f A b g hρ xNext lamk muk pHat

/-- Dual three-point inequality on $\mathbb{R}^m \times \mathbb{R}_+^M$ obtained by applying
`prox_min_three_point_le` coordinatewise to $\bm{\lambda}$ and $\bm{\mu}$. -/
theorem dual_prox_three_point_le
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (x : BlockVec n)
    (lamk : EuclideanSpace ℝ (Fin m)) (muk : EuclideanSpace ℝ (Fin M))
    (lam : EuclideanSpace ℝ (Fin m)) {mu : EuclideanSpace ℝ (Fin M)}
    (hmu : mu ∈ nonnegOrthant M) :
    let lamHat := pcpmPredictorGam A b ρ x lamk
    let muHat := pcpmPredictorNu g ρ x muk
    2 * ρ * (lagrangian f A b g x lam mu - lagrangian f A b g x lamHat muHat) ≤
      (‖lamk - lam‖ ^ 2 - ‖lamHat - lam‖ ^ 2 - ‖lamHat - lamk‖ ^ 2) +
        (‖muk - mu‖ ^ 2 - ‖muHat - mu‖ ^ 2 - ‖muHat - muk‖ ^ 2) := by
  intro lamHat muHat
  have hconv_lam : ConvexOn ℝ Set.univ
      (fun l : EuclideanSpace ℝ (Fin m) ↦ -⟪l, linearCoupling A x - b⟫_ℝ) :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]; linarith⟩
  have hmin_lam : IsMinOn (fun l : EuclideanSpace ℝ (Fin m) ↦
      -⟪l, linearCoupling A x - b⟫_ℝ + (1 / (2 * ρ)) * ‖l - lamk‖ ^ 2) Set.univ lamHat := by
    intro l _
    change -⟪lamHat, linearCoupling A x - b⟫_ℝ + (1 / (2 * ρ)) * ‖lamHat - lamk‖ ^ 2 ≤
      -⟪l, linearCoupling A x - b⟫_ℝ + (1 / (2 * ρ)) * ‖l - lamk‖ ^ 2
    have hdiff : (-⟪l, linearCoupling A x - b⟫_ℝ + (1 / (2 * ρ)) * ‖l - lamk‖ ^ 2) -
        (-⟪lamHat, linearCoupling A x - b⟫_ℝ + (1 / (2 * ρ)) * ‖lamHat - lamk‖ ^ 2) =
        (1 / (2 * ρ)) * ‖l - lamHat‖ ^ 2 := by
      have hl_norm : ‖l - lamHat‖ ^ 2 =
          ‖l - lamk‖ ^ 2 - 2 * (ρ * ⟪l - lamk, linearCoupling A x - b⟫_ℝ) +
            (ρ * ‖linearCoupling A x - b‖) ^ 2 := by
        have hl : l - lamHat = (l - lamk) - ρ • (linearCoupling A x - b) := by
          dsimp [lamHat, pcpmPredictorGam]; abel_nf
        rw [hl, norm_sub_sq_real (l - lamk) (ρ • (linearCoupling A x - b)),
          real_inner_smul_right, norm_smul, Real.norm_of_nonneg hρ.le]
      have hl_hat : ‖lamHat - lamk‖ ^ 2 = (ρ * ‖linearCoupling A x - b‖) ^ 2 := by
        have hh : lamHat - lamk = ρ • (linearCoupling A x - b) := by
          dsimp [lamHat, pcpmPredictorGam]; abel_nf
        rw [hh, norm_smul, Real.norm_of_nonneg hρ.le]
      have hin : ⟪lamHat, linearCoupling A x - b⟫_ℝ =
          ⟪lamk, linearCoupling A x - b⟫_ℝ + ρ * ‖linearCoupling A x - b‖ ^ 2 := by
        dsimp [lamHat, pcpmPredictorGam]
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [hl_norm, hl_hat, hin, inner_sub_left]
      field_simp [hρ.ne']; ring
    have hnn : 0 ≤ (1 / (2 * ρ)) * ‖l - lamHat‖ ^ 2 := by positivity
    linarith
  have h3_lam := prox_min_three_point_le hconv_lam hρ (mem_univ lamHat) hmin_lam (mem_univ lam)
  set gVec : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun j ↦ ∑ i : Fin N, g j i (x i))
  have hconv_mu : ConvexOn ℝ (nonnegOrthant M)
      (fun u : EuclideanSpace ℝ (Fin M) ↦ -⟪u, gVec⟫_ℝ) :=
    ⟨convex_nonnegOrthant M, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]; linarith⟩
  have hmin_mu : IsMinOn (fun u : EuclideanSpace ℝ (Fin M) ↦
      -⟪u, gVec⟫_ℝ + (1 / (2 * ρ)) * ‖u - muk‖ ^ 2) (nonnegOrthant M) muHat := by
    intro u hu
    change -⟪muHat, gVec⟫_ℝ + (1 / (2 * ρ)) * ‖muHat - muk‖ ^ 2 ≤
      -⟪u, gVec⟫_ℝ + (1 / (2 * ρ)) * ‖u - muk‖ ^ 2
    have hsq : ∀ w : EuclideanSpace ℝ (Fin M),
        -⟪w, gVec⟫_ℝ + (1 / (2 * ρ)) * ‖w - muk‖ ^ 2 =
          (1 / (2 * ρ)) * ‖w - (muk + ρ • gVec)‖ ^ 2 -
            ⟪muk, gVec⟫_ℝ - (ρ / 2) * ‖gVec‖ ^ 2 := fun w ↦ by
      have hw : ‖w - (muk + ρ • gVec)‖ ^ 2 =
          ‖w - muk‖ ^ 2 - 2 * (ρ * ⟪w - muk, gVec⟫_ℝ) + (ρ * ‖gVec‖) ^ 2 := by
        rw [show w - (muk + ρ • gVec) = (w - muk) - ρ • gVec by abel_nf,
          norm_sub_sq_real (w - muk) (ρ • gVec), real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg hρ.le]
      rw [hw, inner_sub_left]
      field_simp [hρ.ne']; ring
    rw [hsq muHat, hsq u]
    have hle := (isMinOn_norm_sub_sq_projNonnegVec (muk + ρ • gVec)).1 hu
    have hpos : 0 ≤ 1 / (2 * ρ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle hpos
    dsimp only [muHat, pcpmPredictorNu, gVec] at hmul ⊢
    linarith
  have h3_mu := prox_min_three_point_le hconv_mu hρ
    (pcpmPredictorNu_mem_nonnegOrthant g ρ x muk) hmin_mu hmu
  have hlag_diff : lagrangian f A b g x lam mu - lagrangian f A b g x lamHat muHat =
      ((-⟪lamHat, linearCoupling A x - b⟫_ℝ) - (-⟪lam, linearCoupling A x - b⟫_ℝ)) +
        ((-⟪muHat, gVec⟫_ℝ) - (-⟪mu, gVec⟫_ℝ)) := by
    have hmu_inner : ∀ w : EuclideanSpace ℝ (Fin M),
        ⟪w, gVec⟫_ℝ = ∑ j : Fin M, w.ofLp j * ∑ i : Fin N, g j i (x i) := fun w ↦ by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; dsimp [gVec]; ring
    rw [lagrangian_def, lagrangian_def, hmu_inner, hmu_inner]; ring
  rw [hlag_diff]
  linarith

/-- **Primal one-step distance inequality** (Proposition 2.3, `prop: distance`,
`eq: N-PCPM Primal Distance`, `main.tex:282-289`, with $-\mathbf{b}$ restored): for any
saddle point $(\mathbf{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$, arbitrary
$\mathbf{b} \in \mathbb{R}^m$, and $\rho > 0$,
$\sum_{i=1}^N \lVert \mathbf{x}_i^{k+1} - \mathbf{x}_i^* \rVert_2^2 \le
\sum_{i=1}^N \lVert \mathbf{x}_i^k - \mathbf{x}_i^* \rVert_2^2 -
\sum_{i=1}^N \lVert \mathbf{x}_i^{k+1} - \mathbf{x}_i^k \rVert_2^2 +
2\rho \langle \bm{\lambda}^* - \bm{\gamma}^{k+1}, \sum_{i=1}^N A_i \mathbf{x}_i^{k+1} - \mathbf{b}
\rangle + 2\rho \sum_{j=1}^M (\mu_j^* - \nu_j^{k+1}) \sum_{i=1}^N g_{ji}(\mathbf{x}_i^{k+1})$. -/
theorem pcpm_primal_dist_le
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)}
    (hs : IsSaddlePoint X f A b g xStar lamStar muStar)
    (hX_ne : ∀ i : Fin N, (X i).Nonempty) (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i))
    (hg_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ (X i) (g j i))
    (hg_cont : ∀ (j : Fin M) (i : Fin N), ContinuousOn (g j i) (X i))
    {ρ : ℝ} (hρ : 0 < ρ) (s : PCPMState N m M n) :
    let gam := pcpmPredictorGam A b ρ s.x s.lam
    let nu := pcpmPredictorNu g ρ s.x s.mu
    let sNext := pcpmStep X f A b g ρ s
    blockNormSq (sNext.x - xStar) ≤
      blockNormSq (s.x - xStar) - blockNormSq (sNext.x - s.x) +
        2 * ρ * ⟪lamStar - gam, linearCoupling A sNext.x - b⟫_ℝ +
        2 * ρ * ∑ j : Fin M, (muStar.ofLp j - nu.ofLp j) *
          ∑ i : Fin N, g j i (sNext.x i) := by
  intro gam nu sNext
  have hnu : nu ∈ nonnegOrthant M := pcpmPredictorNu_mem_nonnegOrthant g ρ s.x s.mu
  have hstep : ∀ i : Fin N, sNext.x i ∈ X i ∧
      IsMinOn (pcpmPrimalBlockObj f A g ρ gam nu s.x i) (X i) (sNext.x i) :=
    fun i ↦ pcpmPrimalStep_mem_and_isMinOn A gam s.x hX_ne hX_closed hf_conv hf_cont
      hg_conv hg_cont hnu hρ i
  have hblock_three : ∀ i : Fin N,
      2 * ρ * ((f i (sNext.x i) + ⟪gam, toEuclideanCLM (A i) (sNext.x i)⟫_ℝ +
          ∑ j : Fin M, nu.ofLp j * g j i (sNext.x i)) -
        (f i (xStar i) + ⟪gam, toEuclideanCLM (A i) (xStar i)⟫_ℝ +
          ∑ j : Fin M, nu.ofLp j * g j i (xStar i))) ≤
        ‖s.x i - xStar i‖ ^ 2 - ‖sNext.x i - xStar i‖ ^ 2 - ‖sNext.x i - s.x i‖ ^ 2 := by
    intro i
    have hconv_i := convexOn_pcpmBlockNonProx A gam hnu i (hf_conv i) (fun j ↦ hg_conv j i)
    exact prox_min_three_point_le hconv_i hρ (hstep i).1 (hstep i).2 (hs.1 i)
  have hsum_three := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hblock_three i
  rw [← Finset.mul_sum] at hsum_three
  have hsum_rhs : (∑ i : Fin N, (‖s.x i - xStar i‖ ^ 2 - ‖sNext.x i - xStar i‖ ^ 2 -
        ‖sNext.x i - s.x i‖ ^ 2)) =
      blockNormSq (s.x - xStar) - blockNormSq (sNext.x - xStar) - blockNormSq (sNext.x - s.x) := by
    simp only [blockNormSq_def, Pi.sub_apply, Finset.sum_sub_distrib]
  have hsum_lhs : (∑ i : Fin N, ((f i (sNext.x i) + ⟪gam, toEuclideanCLM (A i) (sNext.x i)⟫_ℝ +
        ∑ j : Fin M, nu.ofLp j * g j i (sNext.x i)) -
      (f i (xStar i) + ⟪gam, toEuclideanCLM (A i) (xStar i)⟫_ℝ +
        ∑ j : Fin M, nu.ofLp j * g j i (xStar i)))) =
      lagrangian f A b g sNext.x gam nu - lagrangian f A b g xStar gam nu := by
    have hswap : ∀ x : BlockVec n, (∑ i : Fin N, ∑ j : Fin M, nu.ofLp j * g j i (x i)) =
        ∑ j : Fin M, nu.ofLp j * ∑ i : Fin N, g j i (x i) := fun x ↦ by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_add_distrib, ← inner_sum, ← linearCoupling_def, hswap]
    rw [lagrangian_def, lagrangian_def, inner_sub_right, inner_sub_right]; ring
  rw [hsum_lhs, hsum_rhs] at hsum_three
  have hsad_max := hs.2.2.1 gam nu hnu
  have hsad_min := hs.2.2.2 sNext.x fun i ↦ (hstep i).1
  have hlag_ge : lagrangian f A b g sNext.x gam nu - lagrangian f A b g xStar gam nu ≥
      lagrangian f A b g sNext.x gam nu - lagrangian f A b g sNext.x lamStar muStar := by
    linarith
  have hlag_diff : lagrangian f A b g sNext.x gam nu -
      lagrangian f A b g sNext.x lamStar muStar =
      -⟪lamStar - gam, linearCoupling A sNext.x - b⟫_ℝ -
        ∑ j : Fin M, (muStar.ofLp j - nu.ofLp j) * ∑ i : Fin N, g j i (sNext.x i) := by
    rw [lagrangian_def, lagrangian_def, inner_sub_left]
    have hsum_sub : (∑ j : Fin M, (muStar.ofLp j - nu.ofLp j) * ∑ i : Fin N, g j i (sNext.x i)) =
        (∑ j : Fin M, muStar.ofLp j * ∑ i : Fin N, g j i (sNext.x i)) -
          ∑ j : Fin M, nu.ofLp j * ∑ i : Fin N, g j i (sNext.x i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_sub]; ring
  have hmul_lag : 2 * ρ * (lagrangian f A b g sNext.x gam nu -
      lagrangian f A b g sNext.x lamStar muStar) ≤
      2 * ρ * (lagrangian f A b g sNext.x gam nu - lagrangian f A b g xStar gam nu) :=
    mul_le_mul_of_nonneg_left hlag_ge (by positivity)
  nlinarith [hmul_lag, hsum_three, hlag_diff]

/-- Homogeneous $\mathbf{b} = \mathbf{0}$ specialization of `pcpm_primal_dist_le`. -/
theorem pcpm_primal_dist_le_of_b_eq_zero
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)}
    (hs : IsSaddlePoint X f A 0 g xStar lamStar muStar)
    (hX_ne : ∀ i : Fin N, (X i).Nonempty) (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i))
    (hg_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ (X i) (g j i))
    (hg_cont : ∀ (j : Fin M) (i : Fin N), ContinuousOn (g j i) (X i))
    {ρ : ℝ} (hρ : 0 < ρ) (s : PCPMState N m M n) :
    let gam := pcpmPredictorGam A 0 ρ s.x s.lam
    let nu := pcpmPredictorNu g ρ s.x s.mu
    let sNext := pcpmStep X f A 0 g ρ s
    blockNormSq (sNext.x - xStar) ≤
      blockNormSq (s.x - xStar) - blockNormSq (sNext.x - s.x) +
        2 * ρ * ⟪lamStar - gam, linearCoupling A sNext.x⟫_ℝ +
        2 * ρ * ∑ j : Fin M, (muStar.ofLp j - nu.ofLp j) *
          ∑ i : Fin N, g j i (sNext.x i) := by
  simpa only [sub_zero] using pcpm_primal_dist_le hs hX_ne hX_closed hf_conv hf_cont
    hg_conv hg_cont hρ s

/-- **Dual one-step distance inequality** (Proposition 2.3, `prop: distance`,
`eq: N-PCPM Dual Distance`, `main.tex:291-299`, with $-\mathbf{b}$ restored): for
$\rho > 0$, arbitrary $\mathbf{b} \in \mathbb{R}^m$, and any $\bm{\lambda}^* \in \mathbb{R}^m$,
$\bm{\mu}^* \in \mathbb{R}_+^M$,
$\lVert \bm{\lambda}^{k+1} - \bm{\lambda}^* \rVert_2^2 +
\lVert \bm{\mu}^{k+1} - \bm{\mu}^* \rVert_2^2 \le
\lVert \bm{\lambda}^k - \bm{\lambda}^* \rVert_2^2 +
\lVert \bm{\mu}^k - \bm{\mu}^* \rVert_2^2 -
\lVert \bm{\gamma}^{k+1} - \bm{\lambda}^k \rVert_2^2 -
\lVert \bm{\nu}^{k+1} - \bm{\mu}^k \rVert_2^2 -
\lVert \bm{\lambda}^{k+1} - \bm{\gamma}^{k+1} \rVert_2^2 -
\lVert \bm{\mu}^{k+1} - \bm{\nu}^{k+1} \rVert_2^2 +
2\rho \langle \bm{\gamma}^{k+1} - \bm{\lambda}^{k+1}, \sum_{i=1}^N A_i \mathbf{x}_i^k - \mathbf{b}
\rangle + 2\rho \langle \bm{\lambda}^{k+1} - \bm{\lambda}^*,
\sum_{i=1}^N A_i \mathbf{x}_i^{k+1} - \mathbf{b} \rangle +
2\rho \sum_{j=1}^M (\nu_j^{k+1} - \mu_j^{k+1}) \sum_{i=1}^N g_{ji}(\mathbf{x}_i^k) +
2\rho \sum_{j=1}^M (\mu_j^{k+1} - \mu_j^*) \sum_{i=1}^N g_{ji}(\mathbf{x}_i^{k+1})$. -/
theorem pcpm_dual_dist_le
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (lamStar : EuclideanSpace ℝ (Fin m)) {muStar : EuclideanSpace ℝ (Fin M)}
    (hmuStar : muStar ∈ nonnegOrthant M) {ρ : ℝ} (hρ : 0 < ρ) (s : PCPMState N m M n) :
    let gam := pcpmPredictorGam A b ρ s.x s.lam
    let nu := pcpmPredictorNu g ρ s.x s.mu
    let sNext := pcpmStep X f A b g ρ s
    ‖sNext.lam - lamStar‖ ^ 2 + ‖sNext.mu - muStar‖ ^ 2 ≤
      ‖s.lam - lamStar‖ ^ 2 + ‖s.mu - muStar‖ ^ 2 -
        ‖gam - s.lam‖ ^ 2 - ‖nu - s.mu‖ ^ 2 -
        ‖sNext.lam - gam‖ ^ 2 - ‖sNext.mu - nu‖ ^ 2 +
        2 * ρ * ⟪gam - sNext.lam, linearCoupling A s.x - b⟫_ℝ +
        2 * ρ * ⟪sNext.lam - lamStar, linearCoupling A sNext.x - b⟫_ℝ +
        2 * ρ * (∑ j : Fin M, (nu.ofLp j - sNext.mu.ofLp j) * ∑ i : Fin N, g j i (s.x i)) +
        2 * ρ * (∑ j : Fin M, (sNext.mu.ofLp j - muStar.ofLp j) *
          ∑ i : Fin N, g j i (sNext.x i)) := by
  intro gam nu sNext
  have hmuNext : sNext.mu ∈ nonnegOrthant M := pcpmCorrectorMu_mem_nonnegOrthant g ρ sNext.x s.mu
  have hpred := dual_prox_three_point_le f A b g hρ s.x s.lam s.mu sNext.lam hmuNext
  have hcorr := dual_prox_three_point_le f A b g hρ sNext.x s.lam s.mu lamStar hmuStar
  have hlag1 : lagrangian f A b g s.x sNext.lam sNext.mu - lagrangian f A b g s.x gam nu =
      -⟪gam - sNext.lam, linearCoupling A s.x - b⟫_ℝ -
        ∑ j : Fin M, (nu.ofLp j - sNext.mu.ofLp j) * ∑ i : Fin N, g j i (s.x i) := by
    rw [lagrangian_def, lagrangian_def, inner_sub_left]
    have hs : (∑ j : Fin M, (nu.ofLp j - sNext.mu.ofLp j) * ∑ i : Fin N, g j i (s.x i)) =
        (∑ j : Fin M, nu.ofLp j * ∑ i : Fin N, g j i (s.x i)) -
          ∑ j : Fin M, sNext.mu.ofLp j * ∑ i : Fin N, g j i (s.x i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring
  have hlag2 : lagrangian f A b g sNext.x lamStar muStar -
      lagrangian f A b g sNext.x sNext.lam sNext.mu =
      -⟪sNext.lam - lamStar, linearCoupling A sNext.x - b⟫_ℝ -
        ∑ j : Fin M, (sNext.mu.ofLp j - muStar.ofLp j) * ∑ i : Fin N, g j i (sNext.x i) := by
    rw [lagrangian_def, lagrangian_def, inner_sub_left]
    have hs : (∑ j : Fin M, (sNext.mu.ofLp j - muStar.ofLp j) * ∑ i : Fin N, g j i (sNext.x i)) =
        (∑ j : Fin M, sNext.mu.ofLp j * ∑ i : Fin N, g j i (sNext.x i)) -
          ∑ j : Fin M, muStar.ofLp j * ∑ i : Fin N, g j i (sNext.x i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring
  have hrev_lam : ‖gam - sNext.lam‖ ^ 2 = ‖sNext.lam - gam‖ ^ 2 := by rw [norm_sub_rev]
  have hrev_mu : ‖nu - sNext.mu‖ ^ 2 = ‖sNext.mu - nu‖ ^ 2 := by rw [norm_sub_rev]
  have heq_lam : pcpmPredictorGam A b ρ sNext.x s.lam = sNext.lam := rfl
  have heq_mu : pcpmPredictorNu g ρ sNext.x s.mu = sNext.mu := rfl
  dsimp only at hpred hcorr
  rw [heq_lam, heq_mu] at hcorr
  rw [hlag1] at hpred
  rw [hlag2] at hcorr
  have hrev_s_lam : ‖s.lam - sNext.lam‖ ^ 2 = ‖sNext.lam - s.lam‖ ^ 2 := by rw [norm_sub_rev]
  have hrev_s_mu : ‖s.mu - sNext.mu‖ ^ 2 = ‖sNext.mu - s.mu‖ ^ 2 := by rw [norm_sub_rev]
  have hnn1 : 0 ≤ ‖sNext.lam - s.lam‖ ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ ‖sNext.mu - s.mu‖ ^ 2 := sq_nonneg _
  linarith

/-- Homogeneous $\mathbf{b} = \mathbf{0}$ specialization of `pcpm_dual_dist_le`. -/
theorem pcpm_dual_dist_le_of_b_eq_zero
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (lamStar : EuclideanSpace ℝ (Fin m)) {muStar : EuclideanSpace ℝ (Fin M)}
    (hmuStar : muStar ∈ nonnegOrthant M) {ρ : ℝ} (hρ : 0 < ρ) (s : PCPMState N m M n) :
    let gam := pcpmPredictorGam A 0 ρ s.x s.lam
    let nu := pcpmPredictorNu g ρ s.x s.mu
    let sNext := pcpmStep X f A 0 g ρ s
    ‖sNext.lam - lamStar‖ ^ 2 + ‖sNext.mu - muStar‖ ^ 2 ≤
      ‖s.lam - lamStar‖ ^ 2 + ‖s.mu - muStar‖ ^ 2 -
        ‖gam - s.lam‖ ^ 2 - ‖nu - s.mu‖ ^ 2 -
        ‖sNext.lam - gam‖ ^ 2 - ‖sNext.mu - nu‖ ^ 2 +
        2 * ρ * ⟪gam - sNext.lam, linearCoupling A s.x⟫_ℝ +
        2 * ρ * ⟪sNext.lam - lamStar, linearCoupling A sNext.x⟫_ℝ +
        2 * ρ * (∑ j : Fin M, (nu.ofLp j - sNext.mu.ofLp j) * ∑ i : Fin N, g j i (s.x i)) +
        2 * ρ * (∑ j : Fin M, (sNext.mu.ofLp j - muStar.ofLp j) *
          ∑ i : Fin N, g j i (sNext.x i)) := by
  simpa only [sub_zero] using pcpm_dual_dist_le X f A 0 g lamStar hmuStar hρ s

/-- **Combined primal-dual one-step distance inequality** (`eq: substitution`,
`main.tex:772-777`): summing `pcpm_primal_dist_le` and `pcpm_dual_dist_le` cancels the
$-\mathbf{b}$ terms identically for every $\mathbf{b} \in \mathbb{R}^m$, showing that
$\sum_{i=1}^N \lVert \mathbf{x}_i^{k+1} - \mathbf{x}_i^* \rVert_2^2 +
\lVert \bm{\lambda}^{k+1} - \bm{\lambda}^* \rVert_2^2 +
\lVert \bm{\mu}^{k+1} - \bm{\mu}^* \rVert_2^2$ decreases up to the cross difference terms
$2\rho \langle \bm{\gamma}^{k+1} - \bm{\lambda}^{k+1},
\sum_{i=1}^N A_i(\mathbf{x}_i^k - \mathbf{x}_i^{k+1}) \rangle +
2\rho \sum_{j=1}^M (\nu_j^{k+1} - \mu_j^{k+1}) \sum_{i=1}^N (g_{ji}(\mathbf{x}_i^k) -
g_{ji}(\mathbf{x}_i^{k+1}))$. -/
theorem pcpm_combined_dist_le
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)}
    (hs : IsSaddlePoint X f A b g xStar lamStar muStar)
    (hX_ne : ∀ i : Fin N, (X i).Nonempty) (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i))
    (hg_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ (X i) (g j i))
    (hg_cont : ∀ (j : Fin M) (i : Fin N), ContinuousOn (g j i) (X i))
    {ρ : ℝ} (hρ : 0 < ρ) (s : PCPMState N m M n) :
    let gam := pcpmPredictorGam A b ρ s.x s.lam
    let nu := pcpmPredictorNu g ρ s.x s.mu
    let sNext := pcpmStep X f A b g ρ s
    blockNormSq (sNext.x - xStar) + ‖sNext.lam - lamStar‖ ^ 2 + ‖sNext.mu - muStar‖ ^ 2 ≤
      blockNormSq (s.x - xStar) + ‖s.lam - lamStar‖ ^ 2 + ‖s.mu - muStar‖ ^ 2 -
        blockNormSq (sNext.x - s.x) - ‖gam - s.lam‖ ^ 2 - ‖nu - s.mu‖ ^ 2 -
        ‖gam - sNext.lam‖ ^ 2 - ‖nu - sNext.mu‖ ^ 2 +
        2 * ρ * ⟪gam - sNext.lam, linearCoupling A (s.x - sNext.x)⟫_ℝ +
        2 * ρ * ∑ j : Fin M, (nu.ofLp j - sNext.mu.ofLp j) *
          ∑ i : Fin N, (g j i (s.x i) - g j i (sNext.x i)) := by
  intro gam nu sNext
  have hprim : blockNormSq (sNext.x - xStar) ≤
      blockNormSq (s.x - xStar) - blockNormSq (sNext.x - s.x) +
        2 * ρ * ⟪lamStar - gam, linearCoupling A sNext.x - b⟫_ℝ +
        2 * ρ * ∑ j : Fin M, (muStar.ofLp j - nu.ofLp j) * ∑ i : Fin N, g j i (sNext.x i) :=
    pcpm_primal_dist_le hs hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont hρ s
  have hdual : ‖sNext.lam - lamStar‖ ^ 2 + ‖sNext.mu - muStar‖ ^ 2 ≤
      ‖s.lam - lamStar‖ ^ 2 + ‖s.mu - muStar‖ ^ 2 -
        ‖gam - s.lam‖ ^ 2 - ‖nu - s.mu‖ ^ 2 -
        ‖sNext.lam - gam‖ ^ 2 - ‖sNext.mu - nu‖ ^ 2 +
        2 * ρ * ⟪gam - sNext.lam, linearCoupling A s.x - b⟫_ℝ +
        2 * ρ * ⟪sNext.lam - lamStar, linearCoupling A sNext.x - b⟫_ℝ +
        2 * ρ * (∑ j : Fin M, (nu.ofLp j - sNext.mu.ofLp j) * ∑ i : Fin N, g j i (s.x i)) +
        2 * ρ * (∑ j : Fin M, (sNext.mu.ofLp j - muStar.ofLp j) *
          ∑ i : Fin N, g j i (sNext.x i)) :=
    pcpm_dual_dist_le X f A b g lamStar hs.2.1 hρ s
  have hcancel_lam :
      ⟪lamStar - gam, linearCoupling A sNext.x - b⟫_ℝ +
        ⟪gam - sNext.lam, linearCoupling A s.x - b⟫_ℝ +
        ⟪sNext.lam - lamStar, linearCoupling A sNext.x - b⟫_ℝ =
      ⟪gam - sNext.lam, linearCoupling A (s.x - sNext.x)⟫_ℝ := by
    have hsum1 : ⟪lamStar - gam, linearCoupling A sNext.x - b⟫_ℝ +
        ⟪sNext.lam - lamStar, linearCoupling A sNext.x - b⟫_ℝ =
        -⟪gam - sNext.lam, linearCoupling A sNext.x - b⟫_ℝ := by
      rw [← inner_add_left, show (lamStar - gam) + (sNext.lam - lamStar) = -(gam - sNext.lam) by
        abel, inner_neg_left]
    have hsub : (linearCoupling A s.x - b) - (linearCoupling A sNext.x - b) =
        linearCoupling A (s.x - sNext.x) := by
      rw [linearCoupling_sub]; abel
    calc ⟪lamStar - gam, linearCoupling A sNext.x - b⟫_ℝ +
          ⟪gam - sNext.lam, linearCoupling A s.x - b⟫_ℝ +
          ⟪sNext.lam - lamStar, linearCoupling A sNext.x - b⟫_ℝ
        = ⟪gam - sNext.lam, linearCoupling A s.x - b⟫_ℝ +
            (⟪lamStar - gam, linearCoupling A sNext.x - b⟫_ℝ +
              ⟪sNext.lam - lamStar, linearCoupling A sNext.x - b⟫_ℝ) := by ring
      _ = ⟪gam - sNext.lam, linearCoupling A s.x - b⟫_ℝ -
            ⟪gam - sNext.lam, linearCoupling A sNext.x - b⟫_ℝ := by rw [hsum1]; ring
      _ = ⟪gam - sNext.lam, (linearCoupling A s.x - b) - (linearCoupling A sNext.x - b)⟫_ℝ :=
            (inner_sub_right _ _ _).symm
      _ = ⟪gam - sNext.lam, linearCoupling A (s.x - sNext.x)⟫_ℝ := by rw [hsub]
  have hcancel_mu :
      (∑ j : Fin M, (muStar.ofLp j - nu.ofLp j) * ∑ i : Fin N, g j i (sNext.x i)) +
        (∑ j : Fin M, (nu.ofLp j - sNext.mu.ofLp j) * ∑ i : Fin N, g j i (s.x i)) +
        (∑ j : Fin M, (sNext.mu.ofLp j - muStar.ofLp j) * ∑ i : Fin N, g j i (sNext.x i)) =
      ∑ j : Fin M, (nu.ofLp j - sNext.mu.ofLp j) *
        ∑ i : Fin N, (g j i (s.x i) - g j i (sNext.x i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_sub_distrib]; ring
  have hrev1 : ‖sNext.lam - gam‖ ^ 2 = ‖gam - sNext.lam‖ ^ 2 := by rw [norm_sub_rev]
  have hrev2 : ‖sNext.mu - nu‖ ^ 2 = ‖nu - sNext.mu‖ ^ 2 := by rw [norm_sub_rev]
  nlinarith

/-! #### Counterexamples to Literal Printed Equations (16) and (17) When `b ≠ 0` -/

private lemma convexOn_const_univ {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : ℝ) :
    ConvexOn ℝ (Set.univ : Set E) (fun _ ↦ c) :=
  ⟨convex_univ, fun _ _ _ _ a b _ _ hab ↦ by
    simp only [smul_eq_mul]
    calc c = 1 * c := (one_mul c).symm
      _ = (a + b) * c := by rw [hab]
      _ ≤ a * c + b * c := by ring_nf; exact le_rfl⟩

private lemma convexOn_half_sq_coord0 :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun xi ↦ (1 / 2 : ℝ) * (xi.ofLp 0) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  simp only [smul_eq_mul]
  have hc0 : (a • x + c • y).ofLp 0 = a * x.ofLp 0 + c * y.ofLp 0 := rfl
  rw [hc0]
  have hd : a * ((1 / 2) * x.ofLp 0 ^ 2) + c * ((1 / 2) * y.ofLp 0 ^ 2) -
      (1 / 2) * (a * x.ofLp 0 + c * y.ofLp 0) ^ 2 =
      (1 / 2) * a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
    calc a * ((1 / 2) * x.ofLp 0 ^ 2) + c * ((1 / 2) * y.ofLp 0 ^ 2) -
          (1 / 2) * (a * x.ofLp 0 + c * y.ofLp 0) ^ 2
        = (a + c) * (a * ((1 / 2) * x.ofLp 0 ^ 2) + c * ((1 / 2) * y.ofLp 0 ^ 2)) -
            (1 / 2) * (a * x.ofLp 0 + c * y.ofLp 0) ^ 2 := by rw [hac, one_mul]
      _ = (1 / 2) * a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by ring
  have hnn : 0 ≤ (1 / 2) * a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by positivity
  linarith

private lemma aMax_one_singleton :
    aMax (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
  apply le_antisymm
  · rw [aMax_def, NNReal.coe_le_one, Finset.sup_le_iff]
    intro i _
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, toEuclideanCLM_one]
    exact ContinuousLinearMap.norm_id_le
  · have h := opNorm_toEuclideanCLM_le_aMax (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
    rwa [toEuclideanCLM_one, ContinuousLinearMap.norm_id] at h

private lemma mem_intrinsicInterior_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : x ∈ intrinsicInterior ℝ (Set.univ : Set E) := by
  refine mem_intrinsicInterior.mpr ⟨⟨x, subset_affineSpan ℝ Set.univ (mem_univ x)⟩, ?_, rfl⟩
  have hpre : (Subtype.val ⁻¹' (Set.univ : Set E) : Set (affineSpan ℝ (Set.univ : Set E))) =
      Set.univ := rfl
  rw [hpre, interior_univ]
  trivial

/-- **Counterexample to the primal one-step distance inequality without $-\mathbf{b}$**:
there exists a 1-block smooth convex problem with $\mathbf{b} \neq \mathbf{0}$ satisfying nonempty
closed convex block domains, Slater's constraint qualification, saddle-point existence, zero
inequality Lipschitz modulus, and admissible step size $0 < \rho < 1 / A_{\max}$ on which omitting
$-\mathbf{b}$ from the equality-multiplier inner product in `pcpm_primal_dist_le` makes the
inequality false. -/
theorem exists_counterexample_printed_primal_dist :
    ∃ (X : ∀ _ : Fin 1, Set (EuclideanSpace ℝ (Fin 1)))
      (f : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → ℝ)
      (A : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 1))
      (g : Fin 1 → ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → ℝ)
      (xStar : BlockVec (fun _ : Fin 1 ↦ 1))
      (lamStar : EuclideanSpace ℝ (Fin 1))
      (muStar : EuclideanSpace ℝ (Fin 1))
      (ρ : ℝ) (s : PCPMState 1 1 1 (fun _ : Fin 1 ↦ 1)),
      (∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i)) ∧
      (∀ i, ConvexOn ℝ (X i) (f i) ∧ ContinuousOn (f i) (X i)) ∧
      (∀ j i, ConvexOn ℝ (X i) (g j i) ∧ ContinuousOn (g j i) (X i)) ∧
      HasSlaterCQ X A b g ∧
      IsSaddlePoint X f A b g xStar lamStar muStar ∧
      0 < ρ ∧ ρ * aMax A < 1 ∧ lMax (fun _ _ : Fin 1 ↦ (0 : ℝ)) = 0 ∧
      (let gam := pcpmPredictorGam A b ρ s.x s.lam
       let nu := pcpmPredictorNu g ρ s.x s.mu
       let sNext := pcpmStep X f A b g ρ s
       ¬ (blockNormSq (sNext.x - xStar) ≤
          blockNormSq (s.x - xStar) - blockNormSq (sNext.x - s.x) +
            2 * ρ * ⟪lamStar - gam, linearCoupling A sNext.x⟫_ℝ +
            2 * ρ * ∑ j : Fin 1, (muStar.ofLp j - nu.ofLp j) *
              ∑ i : Fin 1, g j i (sNext.x i))) := by
  let X : ∀ _ : Fin 1, Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Set.univ
  let f : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ xi ↦ (1 / 2 : ℝ) * (xi.ofLp 0) ^ 2
  let A : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let g : Fin 1 → ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ -1
  let xStar : BlockVec (fun _ : Fin 1 ↦ 1) := fun _ ↦ b
  let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let muStar : EuclideanSpace ℝ (Fin 1) := 0
  let ρ : ℝ := 1 / 2
  let s : PCPMState 1 1 1 (fun _ : Fin 1 ↦ 1) := { x := xStar, lam := 0, mu := 0 }
  have hlin_xStar : linearCoupling A xStar = b := by
    rw [linearCoupling_def]; simp [A, xStar]
  refine ⟨X, f, A, b, g, xStar, lamStar, muStar, ρ, s,
    fun _ ↦ ⟨⟨0, mem_univ _⟩, isClosed_univ, convex_univ⟩,
    fun _ ↦ ⟨convexOn_half_sq_coord0, Continuous.continuousOn (by fun_prop)⟩,
    fun _ _ ↦ ⟨convexOn_const_univ (-1), continuousOn_const⟩,
    ⟨xStar, fun i ↦ mem_intrinsicInterior_univ (xStar i), hlin_xStar, fun _ ↦ by simp [g]⟩, ?_,
    by norm_num [ρ], ?_, by rw [lMax_def]; simp, ?_⟩
  · refine ⟨fun _ ↦ mem_univ _, zero_mem_nonnegOrthant 1, ?_, ?_⟩
    · intro lam mu hmu
      rw [lagrangian_def, lagrangian_def, hlin_xStar, sub_self, inner_zero_right, inner_zero_right]
      dsimp only [muStar]
      have hmu0 : mu.ofLp 0 * (-1 : ℝ) ≤ 0 := by linarith [hmu 0]
      simp only [Fin.sum_univ_one, g, WithLp.ofLp_zero, Pi.zero_apply, zero_mul, add_zero]
      linarith
    · intro x _
      rw [lagrangian_def, lagrangian_def]
      have hlin_x : linearCoupling A x = x 0 := by rw [linearCoupling_def]; simp [A]
      rw [hlin_xStar, hlin_x, sub_self, inner_zero_right, add_zero]
      dsimp only [f, b, g, xStar, lamStar, muStar]
      simp only [Fin.sum_univ_one, WithLp.ofLp_zero, Pi.zero_apply, zero_mul, add_zero,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have hsub : (x 0 - WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))).ofLp 0 = (x 0).ofLp 0 - 1 := rfl
      rw [hsub]
      nlinarith [sq_nonneg ((x 0).ofLp 0 - 1)]
  · rw [aMax_one_singleton]; norm_num [ρ]
  · dsimp only
    set gam := pcpmPredictorGam A b ρ s.x s.lam
    set nu := pcpmPredictorNu g ρ s.x s.mu
    set sNext := pcpmStep X f A b g ρ s
    have hgam : gam = 0 := by
      simp [gam, pcpmPredictorGam, s, hlin_xStar]
    have hnu : nu = 0 := by
      ext j; fin_cases j
      change (pcpmPredictorNu g ρ s.x s.mu).ofLp 0 = 0
      rw [ofLp_pcpmPredictorNu]
      simp only [s, WithLp.ofLp_zero, Pi.zero_apply, ρ, Fin.sum_univ_one, g]
      exact projNonneg_of_nonpos (by norm_num)
    let zHat : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 / 3 : ℝ))
    have hzHat_min : IsMinOn (pcpmPrimalBlockObj f A g ρ gam nu s.x 0) (X 0) zHat := by
      intro z _
      change pcpmPrimalBlockObj f A g ρ gam nu s.x 0 zHat ≤
        pcpmPrimalBlockObj f A g ρ gam nu s.x 0 z
      dsimp only [pcpmPrimalBlockObj, f, A, g, ρ, s, xStar]
      rw [hgam, hnu]
      simp only [inner_zero_left, add_zero, Fin.sum_univ_one, WithLp.ofLp_zero, Pi.zero_apply,
        zero_mul, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hz0 : (z - b).ofLp 0 = z.ofLp 0 - 1 := rfl
      have hzh0 : (zHat - b).ofLp 0 = (2 / 3 : ℝ) - 1 := rfl
      have hzh : zHat.ofLp 0 = 2 / 3 := rfl
      rw [hz0, hzh0, hzh]
      nlinarith [sq_nonneg (z.ofLp 0 - 2 / 3)]
    have hsNext_x : sNext.x 0 = zHat := by
      have hnu_mem : nu ∈ nonnegOrthant 1 := pcpmPredictorNu_mem_nonnegOrthant g ρ s.x s.mu
      have hρ_pos : 0 < ρ := by norm_num [ρ]
      obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_pcpmPrimalBlockObj (X := X) (f := f) A
        (g := g) (ρ := ρ) gam (nu := nu) s.x 0 ⟨0, mem_univ _⟩ isClosed_univ
        convexOn_half_sq_coord0 (Continuous.continuousOn (by fun_prop))
        (fun _ ↦ convexOn_const_univ (-1)) (fun _ ↦ continuousOn_const) hnu_mem hρ_pos
      have hstep := pcpmPrimalStep_mem_and_isMinOn (X := X) (f := f) A (g := g) (ρ := ρ)
        gam (nu := nu) s.x (fun _ ↦ ⟨0, mem_univ _⟩) (fun _ ↦ isClosed_univ)
        (fun _ ↦ convexOn_half_sq_coord0) (fun _ ↦ Continuous.continuousOn (by fun_prop))
        (fun _ _ ↦ convexOn_const_univ (-1)) (fun _ _ ↦ continuousOn_const) hnu_mem hρ_pos 0
      exact (huniq (sNext.x 0) hstep).trans (huniq zHat ⟨mem_univ _, hzHat_min⟩).symm
    have hlhs : blockNormSq (sNext.x - xStar) = 1 / 9 := by
      rw [blockNormSq_def]
      simp only [Fin.sum_univ_one, Pi.sub_apply, hsNext_x,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have h0 : (zHat - xStar 0).ofLp 0 = (2 / 3 : ℝ) - 1 := rfl
      rw [h0]; norm_num
    have hrhs3 : 2 * ρ * ⟪lamStar - gam, linearCoupling A sNext.x⟫_ℝ = -(2 / 3) := by
      have hlin_sn : linearCoupling A sNext.x = zHat := by
        rw [linearCoupling_def]; simp [A, hsNext_x]
      rw [hgam, sub_zero, hlin_sn]
      simp only [ρ, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
      have hz0 : zHat.ofLp 0 = 2 / 3 := rfl
      have hl0 : lamStar.ofLp 0 = -1 := rfl
      rw [hz0, hl0]; norm_num
    have hrhs4 : (2 * ρ * ∑ j : Fin 1, (muStar.ofLp j - nu.ofLp j) *
        ∑ i : Fin 1, g j i (sNext.x i)) = 0 := by rw [hnu]; simp [muStar]
    intro hbad
    have hsx_eq : s.x = xStar := rfl
    rw [hsx_eq, sub_self, blockNormSq_zero, hlhs, hrhs3, hrhs4] at hbad
    norm_num at hbad

/-- **Counterexample to the dual one-step distance inequality without $-\mathbf{b}$**:
there exists a 1-block smooth convex problem with $\mathbf{b} \neq \mathbf{0}$ satisfying nonempty
closed convex block domains, Slater's constraint qualification, saddle-point existence, zero
inequality Lipschitz modulus, and admissible step size $0 < \rho < 1 / A_{\max}$ on which omitting
$-\mathbf{b}$ from the equality-multiplier inner products in `pcpm_dual_dist_le` makes the
inequality false. -/
theorem exists_counterexample_printed_dual_dist :
    ∃ (X : ∀ _ : Fin 1, Set (EuclideanSpace ℝ (Fin 1)))
      (f : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → ℝ)
      (A : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 1))
      (g : Fin 1 → ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → ℝ)
      (xStar : BlockVec (fun _ : Fin 1 ↦ 1))
      (lamStar : EuclideanSpace ℝ (Fin 1))
      (muStar : EuclideanSpace ℝ (Fin 1))
      (ρ : ℝ) (s : PCPMState 1 1 1 (fun _ : Fin 1 ↦ 1)),
      (∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i)) ∧
      (∀ i, ConvexOn ℝ (X i) (f i) ∧ ContinuousOn (f i) (X i)) ∧
      (∀ j i, ConvexOn ℝ (X i) (g j i) ∧ ContinuousOn (g j i) (X i)) ∧
      HasSlaterCQ X A b g ∧
      IsSaddlePoint X f A b g xStar lamStar muStar ∧
      0 < ρ ∧ ρ * aMax A < 1 ∧ lMax (fun _ _ : Fin 1 ↦ (0 : ℝ)) = 0 ∧
      (let gam := pcpmPredictorGam A b ρ s.x s.lam
       let nu := pcpmPredictorNu g ρ s.x s.mu
       let sNext := pcpmStep X f A b g ρ s
       ¬ (‖sNext.lam - lamStar‖ ^ 2 + ‖sNext.mu - muStar‖ ^ 2 ≤
          ‖s.lam - lamStar‖ ^ 2 + ‖s.mu - muStar‖ ^ 2 -
            ‖gam - s.lam‖ ^ 2 - ‖nu - s.mu‖ ^ 2 -
            ‖sNext.lam - gam‖ ^ 2 - ‖sNext.mu - nu‖ ^ 2 +
            2 * ρ * ⟪gam - sNext.lam, linearCoupling A s.x⟫_ℝ +
            2 * ρ * ⟪sNext.lam - lamStar, linearCoupling A sNext.x⟫_ℝ +
            2 * ρ * (∑ j : Fin 1, (nu.ofLp j - sNext.mu.ofLp j) * ∑ i : Fin 1, g j i (s.x i)) +
            2 * ρ * (∑ j : Fin 1, (sNext.mu.ofLp j - muStar.ofLp j) *
              ∑ i : Fin 1, g j i (sNext.x i)))) := by
  let X : ∀ _ : Fin 1, Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Set.univ
  let f : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let A : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let g : Fin 1 → ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ -1
  let xStar : BlockVec (fun _ : Fin 1 ↦ 1) := fun _ ↦ b
  let lamStar : EuclideanSpace ℝ (Fin 1) := 0
  let muStar : EuclideanSpace ℝ (Fin 1) := 0
  let ρ : ℝ := 1 / 2
  let s : PCPMState 1 1 1 (fun _ : Fin 1 ↦ 1) :=
    { x := xStar, lam := WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), mu := 0 }
  have hlin_xStar : linearCoupling A xStar = b := by
    rw [linearCoupling_def]; simp [A, xStar]
  refine ⟨X, f, A, b, g, xStar, lamStar, muStar, ρ, s,
    fun _ ↦ ⟨⟨0, mem_univ _⟩, isClosed_univ, convex_univ⟩,
    fun _ ↦ ⟨convexOn_const_univ 0, continuousOn_const⟩,
    fun _ _ ↦ ⟨convexOn_const_univ (-1), continuousOn_const⟩,
    ⟨xStar, fun i ↦ mem_intrinsicInterior_univ (xStar i), hlin_xStar, fun _ ↦ by simp [g]⟩, ?_,
    by norm_num [ρ], ?_, by rw [lMax_def]; simp, ?_⟩
  · refine ⟨fun _ ↦ mem_univ _, zero_mem_nonnegOrthant 1, ?_, ?_⟩
    · intro lam mu hmu
      rw [lagrangian_def, lagrangian_def, hlin_xStar, sub_self, inner_zero_right, inner_zero_right]
      dsimp only [f, g, muStar, lamStar]
      have hmu0 : mu.ofLp 0 * (-1 : ℝ) ≤ 0 := by linarith [hmu 0]
      simp only [Fin.sum_univ_one, WithLp.ofLp_zero, Pi.zero_apply, zero_mul, add_zero]
      linarith
    · intro x _
      rw [lagrangian_def, lagrangian_def]
      simp [f, muStar, lamStar]
  · rw [aMax_one_singleton]; norm_num [ρ]
  · dsimp only
    set gam := pcpmPredictorGam A b ρ s.x s.lam
    set nu := pcpmPredictorNu g ρ s.x s.mu
    set sNext := pcpmStep X f A b g ρ s
    have hgam : gam = s.lam := by simp [gam, pcpmPredictorGam, s, hlin_xStar]
    have hnu : nu = 0 := by
      ext j; fin_cases j
      change (pcpmPredictorNu g ρ s.x s.mu).ofLp 0 = 0
      rw [ofLp_pcpmPredictorNu]
      simp only [s, WithLp.ofLp_zero, Pi.zero_apply, ρ, Fin.sum_univ_one, g]
      exact projNonneg_of_nonpos (by norm_num)
    let zHat : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-3 / 2 : ℝ))
    have hzHat_min : IsMinOn (pcpmPrimalBlockObj f A g ρ gam nu s.x 0) (X 0) zHat := by
      intro z _
      change pcpmPrimalBlockObj f A g ρ gam nu s.x 0 zHat ≤
        pcpmPrimalBlockObj f A g ρ gam nu s.x 0 z
      dsimp only [pcpmPrimalBlockObj, f, A, g, ρ, s, xStar]
      rw [hgam, hnu]
      have hid1 : toEuclideanCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) zHat = zHat := by simp
      have hid2 : toEuclideanCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) z = z := by simp
      rw [hid1, hid2]
      simp only [zero_add, Fin.sum_univ_one, WithLp.ofLp_zero, Pi.zero_apply, zero_mul, add_zero,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
      have hz0 : (z - b).ofLp 0 = z.ofLp 0 - (-1) := rfl
      have hzh0 : (zHat - b).ofLp 0 = (-3 / 2 : ℝ) - (-1) := rfl
      have hzh : zHat.ofLp 0 = -3 / 2 := rfl
      have hsl : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))).ofLp 0 = 1 := rfl
      rw [hz0, hzh0, hzh, hsl]
      nlinarith [sq_nonneg (z.ofLp 0 + 3 / 2)]
    have hsNext_x : sNext.x 0 = zHat := by
      have hnu_mem : nu ∈ nonnegOrthant 1 := pcpmPredictorNu_mem_nonnegOrthant g ρ s.x s.mu
      have hρ_pos : 0 < ρ := by norm_num [ρ]
      obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_pcpmPrimalBlockObj (X := X) (f := f) A
        (g := g) (ρ := ρ) gam (nu := nu) s.x 0 ⟨0, mem_univ _⟩ isClosed_univ
        (convexOn_const_univ 0) continuousOn_const
        (fun _ ↦ convexOn_const_univ (-1)) (fun _ ↦ continuousOn_const) hnu_mem hρ_pos
      have hstep := pcpmPrimalStep_mem_and_isMinOn (X := X) (f := f) A (g := g) (ρ := ρ)
        gam (nu := nu) s.x (fun _ ↦ ⟨0, mem_univ _⟩) (fun _ ↦ isClosed_univ)
        (fun _ ↦ convexOn_const_univ 0) (fun _ ↦ continuousOn_const)
        (fun _ _ ↦ convexOn_const_univ (-1)) (fun _ _ ↦ continuousOn_const) hnu_mem hρ_pos 0
      exact (huniq (sNext.x 0) hstep).trans (huniq zHat ⟨mem_univ _, hzHat_min⟩).symm
    have hlin_snx : linearCoupling A sNext.x = zHat := by
      rw [linearCoupling_def]; simp [A, hsNext_x]
    have hsNext_lam : sNext.lam = WithLp.toLp 2 (fun _ ↦ (3 / 4 : ℝ)) := by
      ext j; fin_cases j
      change (s.lam + ρ • (linearCoupling A sNext.x - b)).ofLp 0 = 3 / 4
      rw [hlin_snx]
      change (1 : ℝ) + (1 / 2 : ℝ) * ((-3 / 2 : ℝ) - (-1)) = 3 / 4; norm_num
    have hsNext_mu : sNext.mu = 0 := by
      ext j; fin_cases j
      change (pcpmCorrectorMu g ρ sNext.x s.mu).ofLp 0 = 0
      rw [ofLp_pcpmCorrectorMu]
      simp only [s, WithLp.ofLp_zero, Pi.zero_apply, ρ, Fin.sum_univ_one, g]
      exact projNonneg_of_nonpos (by norm_num)
    have hlhs1 : ‖sNext.lam - lamStar‖ ^ 2 = 9 / 16 := by
      rw [hsNext_lam]
      simp only [lamStar, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    have hlhs2 : ‖sNext.mu - muStar‖ ^ 2 = 0 := by simp [hsNext_mu, muStar]
    have hrhs_sl : ‖s.lam - lamStar‖ ^ 2 = 1 := by
      simp only [s, lamStar, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    have hrhs_sm : ‖s.mu - muStar‖ ^ 2 = 0 := by simp [s, muStar]
    have hrhs_gl : ‖gam - s.lam‖ ^ 2 = 0 := by simp [hgam]
    have hrhs_nm : ‖nu - s.mu‖ ^ 2 = 0 := by simp [hnu, s]
    have hrhs_lg : ‖sNext.lam - gam‖ ^ 2 = 1 / 16 := by
      rw [hsNext_lam, hgam]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      change ((3 / 4 : ℝ) - 1) ^ 2 = 1 / 16; norm_num
    have hrhs_mn : ‖sNext.mu - nu‖ ^ 2 = 0 := by simp [hsNext_mu, hnu]
    have hrhs_i1 : 2 * ρ * ⟪gam - sNext.lam, linearCoupling A s.x⟫_ℝ = -(1 / 4) := by
      have hsx : linearCoupling A s.x = b := hlin_xStar
      rw [hgam, hsNext_lam, hsx]
      simp only [ρ, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
      change 2 * (1 / 2 : ℝ) * ((-1 : ℝ) * (1 - 3 / 4)) = -(1 / 4); norm_num
    have hrhs_i2 : 2 * ρ * ⟪sNext.lam - lamStar, linearCoupling A sNext.x⟫_ℝ = -(9 / 8) := by
      rw [hsNext_lam, hlin_snx]
      simp only [ρ, lamStar, sub_zero, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
        conj_trivial]
      change 2 * (1 / 2 : ℝ) * ((-3 / 2 : ℝ) * (3 / 4)) = -(9 / 8); norm_num
    have hrhs_g1 : (2 * ρ * ∑ j : Fin 1, (nu.ofLp j - sNext.mu.ofLp j) *
        ∑ i : Fin 1, g j i (s.x i)) = 0 := by simp [hnu, hsNext_mu]
    have hrhs_g2 : (2 * ρ * ∑ j : Fin 1, (sNext.mu.ofLp j - muStar.ofLp j) *
        ∑ i : Fin 1, g j i (sNext.x i)) = 0 := by simp [hsNext_mu, muStar]
    intro hbad
    rw [hlhs1, hlhs2, hrhs_sl, hrhs_sm, hrhs_gl, hrhs_nm, hrhs_lg, hrhs_mn,
      hrhs_i1, hrhs_i2, hrhs_g1, hrhs_g2] at hbad
    norm_num at hbad

end DualAndDistance

end Papers.arxiv_2103_13560
