module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Alfano, Patrick Rebeschini,
   "Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning",
   arXiv:2109.11692 (v1), https://arxiv.org/abs/2109.11692. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11692.KernelDecay

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exponential Spatial Decay of Action-Value and Value Functions

Formalization of Section 2.2 and Appendix B.2 (Proposition 6 `\label{prop:decay}` for local-state
policies, together with finite-horizon Bellman trajectory expansions, range bounds, and single-site
oscillation estimates) from Carlo Alfano and Patrick Rebeschini, *"Dimension-Free Rates for
Natural Policy Gradient in Multi-Agent Reinforcement Learning"* (`arXiv:2109.11692v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The general nonlocal-policy extension under single-site Dobrushin policy row-sum sensitivity and
the Proposition 6 errata counterexamples are formalized in
`Papers.arxiv_2109_11692.ValueDecayNonlocal`.

## Main declarations

- `Papers.arxiv_2109_11692.localValue_nonneg_and_le`,
  `Papers.arxiv_2109_11692.localQ_nonneg_and_le`: range bounds
  $0 \le V^\pi_k(s), Q^\pi_k(s, a) \le \frac{1}{1 - \gamma}$ for bounded per-agent rewards
  $r_k \in [0, 1]$ via Bellman contraction iterates.
- `Papers.arxiv_2109_11692.tendsto_randPolicyBellmanOp_iterate_zero`,
  `Papers.arxiv_2109_11692.bellmanActionVal_nonneg_and_le`,
  `Papers.arxiv_2109_11692.randPolicyBellmanOp_iterate_zero_nonneg_and_le`,
  `Papers.arxiv_2109_11692.abs_bellmanActionVal_sub_le_of_eq_outside`,
  `Papers.arxiv_2109_11692.sum_mul_siteOsc_le_of_tendsto`: Bellman iterate convergence,
  single-site Bellman action-value perturbation bounds, and weighted oscillation limits.
- `Papers.arxiv_2109_11692.qExpDecay_of_dobrushin`,
  `Papers.arxiv_2109_11692.vExpDecay_of_dobrushin`,
  `vExpDecay_of_dobrushin_of_one_le_xi` (**Proposition 6**): $(c, \psi)$-exponential decay for
  $Q^\pi_k$ and $(c', \phi)$-exponential
  decay for $V^\pi_k$ under `DobrushinDynamicsAssm`, `DobrushinPolicyAssm`, and local-state policy
  dependence $\pi_k(a_k \mid s) = \pi_k(a_k \mid s_k)$.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Section 2.2 and Appendix B.2 (proof of Proposition 6).

## Formalization Notes

Documents and resolves the statement/proof discrepancies in Proposition 6;
see `README.md#formalization-notes` and `Papers/arxiv_2109_11692/ValueDecayNonlocal.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Bellman Trajectory Expansion, Range Bounds, and Oscillation Helpers -/

section FinitePMFExpectationHelpers

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_pmf_pure_toReal_mul {α : Type*} [Fintype α] (x : α) (g : α → ℝ) :
    ∑ y : α, ((PMF.pure x) y).toReal * g y = g x := by
  classical
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma sum_pmf_map_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, ((μ.map f) b).toReal * g b = ∑ a : α, (μ a).toReal * g (f a) := by
  classical
  have hmap (b : β) : ((μ.map f) b).toReal =
      ∑ a : α, (if b = f a then (μ a).toReal else 0) := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ by
        split_ifs
        · exact PMF.apply_ne_top μ a
        · exact ENNReal.zero_ne_top]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [hb]
  · intro hfa; exact absurd (Finset.mem_univ (f a)) hfa

private lemma sum_pmf_bind_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (κ : α → PMF β) (g : β → ℝ) :
    ∑ b : β, ((μ.bind κ) b).toReal * g b =
      ∑ a : α, (μ a).toReal * ∑ b : β, (κ a b).toReal * g b := by
  have hbind (b : β) : ((μ.bind κ) b).toReal =
      ∑ a : α, (μ a).toReal * (κ a b).toReal := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top (κ a) b)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  simp_rw [hbind, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma geom_partial_sum_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, q ^ t ≤ 1 / (1 - q) := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq₁
  rw [geom_sum_eq hq₁.ne,
    show (q ^ T - 1) / (q - 1) = (1 - q ^ T) / (1 - q) by
      field_simp [h1mq.ne', sub_ne_zero.mpr hq₁.ne]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq₀ T]) h1mq.le

end FinitePMFExpectationHelpers

section ValueBellmanExpansion

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)]

/-- One-step state transition distribution $\sum_{a} \pi(a \mid s) P(\cdot \mid s, a)$ induced by
policy $\pi$. -/
private def stateStep (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k)) (s : GlobalState S) : PMF (GlobalState S) :=
  (globalPolicy π s).bind fun a ↦ globalTrans P s a

/-- $t$-step state transition distribution under policy $\pi$ starting from state $s$. -/
private def nStepStateDist (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k)) : ℕ → GlobalState S → PMF (GlobalState S)
  | 0, s => PMF.pure s
  | t + 1, s => (stateStep P π s).bind (nStepStateDist P π t)

private lemma randPolicyBellmanOp_iterate_zero_apply
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) (γ : ℝ)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K) :
    ∀ (T : ℕ) (s : GlobalState S),
      ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
        (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T] 0) s =
        ∑ t ∈ Finset.range T, γ ^ t *
          ∑ y : GlobalState S, (nStepStateDist P π t s y).toReal *
            ∑ a : GlobalAction A, (globalPolicy π y a).toReal * r_rew k (y k) (a k)
  | 0, _ => by simp
  | T + 1, s => by
    let bellOp := ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
      (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π)
    change (bellOp^[T + 1] 0) s = _
    rw [Function.iterate_succ_apply']
    dsimp only [bellOp]
    rw [randPolicyBellmanOp_apply, Finset.sum_range_succ']
    simp only [bellmanActionVal_def, mul_add, Finset.sum_add_distrib, pow_zero, one_mul]
    conv_rhs =>
      arg 2
      dsimp only [nStepStateDist]
      rw [sum_pmf_pure_toReal_mul s
        (fun y ↦ ∑ a : GlobalAction A, (globalPolicy π y a).toReal * r_rew k (y k) (a k))]
    conv_rhs => rw [add_comm]
    congr 1
    have hstep_sum :
        ∑ a : GlobalAction A, (globalPolicy π s a).toReal *
            (γ * ∑ y : GlobalState S, (globalTrans P s a y).toReal * (bellOp^[T] 0 y)) =
          γ * ∑ x : GlobalState S, (stateStep P π s x).toReal * (bellOp^[T] 0 x) := by
      dsimp only [stateStep]
      rw [sum_pmf_bind_toReal_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hstep_sum]
    dsimp only [bellOp]
    simp_rw [randPolicyBellmanOp_iterate_zero_apply P r_rew γ π k T]
    conv_lhs =>
      rw [Finset.mul_sum]
      arg 2; ext x
      rw [← mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [nStepStateDist]
    rw [sum_pmf_bind_toReal_mul, pow_succ', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise convergence of $T$-step Bellman policy evaluation iterates starting from $0$ to the
local value function $V^\pi_k(s)$. -/
lemma tendsto_randPolicyBellmanOp_iterate_zero
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K) (s : GlobalState S) :
    Filter.Tendsto
      (fun T : ℕ ↦
        ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
          (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T] 0) s)
      Filter.atTop (nhds (localValue P r_rew hγ₀ hγ₁ π k s)) := by
  rw [localValue_apply, ProbabilityTheory.randPolicyValue_def]
  exact ((continuous_apply s).tendsto _).comp
    ((ProbabilityTheory.contractingWith_randPolicyBellmanOp (globalTrans P)
      (fun s' a' ↦ r_rew k (s' k) (a' k)) hγ₀ hγ₁ (globalPolicy π)).tendsto_iterate_fixedPoint 0)

private def localQApprox
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) (γ : ℝ)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K) (T : ℕ)
    (s : GlobalState S) (a : GlobalAction A) : ℝ :=
  ProbabilityTheory.bellmanActionVal (globalTrans P)
    (fun s' a' ↦ r_rew k (s' k) (a' k)) γ
    ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
      (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T] 0) s a

private lemma tendsto_localQApprox
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K)
    (s : GlobalState S) (a : GlobalAction A) :
    Filter.Tendsto (fun T : ℕ ↦ localQApprox P r_rew γ π k T s a) Filter.atTop
      (nhds (localQ P r_rew hγ₀ hγ₁ π k s a)) := by
  rw [localQ_eq_add_sum]
  simp only [localQApprox, bellmanActionVal_def]
  refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
  exact tendsto_finset_sum_real Finset.univ fun s' _ ↦
    tendsto_const_nhds.mul (tendsto_randPolicyBellmanOp_iterate_zero P r_rew hγ₀ hγ₁ π k s')

private lemma localQApprox_eq_sum
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) (γ : ℝ)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K) (T : ℕ)
    (s : GlobalState S) (a : GlobalAction A) :
    localQApprox P r_rew γ π k T s a =
      r_rew k (s k) (a k) +
        ∑ t ∈ Finset.range T, γ ^ (t + 1) *
          ∑ x : GlobalState S, (globalTrans P s a x).toReal *
            ∑ y : GlobalState S, (nStepStateDist P π t x y).toReal *
              ∑ b : GlobalAction A, (globalPolicy π y b).toReal * r_rew k (y k) (b k) := by
  simp only [localQApprox, bellmanActionVal_def, randPolicyBellmanOp_iterate_zero_apply]
  congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [pow_succ']
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

omit [∀ k, Fintype (A k)] in
/-- The Bellman action-value operator preserves the interval $[0, \frac{1}{1 - \gamma}]$ whenever
per-agent rewards lie in $[0, 1]$. -/
lemma bellmanActionVal_nonneg_and_le
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    {v : GlobalState S → ℝ} (hv : ∀ s, 0 ≤ v s ∧ v s ≤ 1 / (1 - γ))
    (k : K) (s : GlobalState S) (a : GlobalAction A) :
    0 ≤ ProbabilityTheory.bellmanActionVal (globalTrans P)
      (fun s' a' ↦ r_rew k (s' k) (a' k)) γ v s a ∧
    ProbabilityTheory.bellmanActionVal (globalTrans P)
      (fun s' a' ↦ r_rew k (s' k) (a' k)) γ v s a ≤ 1 / (1 - γ) := by
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [bellmanActionVal_def]
  refine ⟨add_nonneg (hr k (s k) (a k)).1 (mul_nonneg hγ₀
      (Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hv s').1)), ?_⟩
  have hs' : ∑ s' : GlobalState S, (globalTrans P s a s').toReal * v s' ≤ 1 / (1 - γ) :=
    (Finset.sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (hv s').2 ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
  have hgeom : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp [h1mγ.ne']; ring
  nlinarith [(hr k (s k) (a k)).2]

/-- Every finite-horizon Bellman iterate starting from $0$ lies in $[0, \frac{1}{1 - \gamma}]$
when per-agent rewards lie in $[0, 1]$. -/
lemma randPolicyBellmanOp_iterate_zero_nonneg_and_le
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K) :
    ∀ (T : ℕ) (s : GlobalState S),
      0 ≤ ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
        (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T] 0) s ∧
      ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
        (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T] 0) s ≤ 1 / (1 - γ)
  | 0, _ => ⟨le_rfl, div_nonneg zero_le_one (sub_pos.mpr hγ₁).le⟩
  | T + 1, s => by
    have ih := randPolicyBellmanOp_iterate_zero_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k T
    let bellOp := ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
      (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π)
    change 0 ≤ (bellOp^[T + 1] 0) s ∧ (bellOp^[T + 1] 0) s ≤ 1 / (1 - γ)
    rw [Function.iterate_succ_apply']
    dsimp only [bellOp]
    rw [randPolicyBellmanOp_apply]
    have hact := bellmanActionVal_nonneg_and_le P r_rew hγ₀ hγ₁ hr ih k s
    refine ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hact a).1, ?_⟩
    exact (Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hact a).2 ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])

/-- When per-agent rewards satisfy $0 \le r_k(s_k, a_k) \le 1$, the local value function
$V^\pi_k(s)$ lies in $[0, \frac{1}{1 - \gamma}]$. -/
lemma localValue_nonneg_and_le
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K) (s : GlobalState S) :
    0 ≤ localValue P r_rew hγ₀ hγ₁ π k s ∧ localValue P r_rew hγ₀ hγ₁ π k s ≤ 1 / (1 - γ) :=
  ⟨ge_of_tendsto' (tendsto_randPolicyBellmanOp_iterate_zero P r_rew hγ₀ hγ₁ π k s)
      fun T ↦ (randPolicyBellmanOp_iterate_zero_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k T s).1,
    le_of_tendsto' (tendsto_randPolicyBellmanOp_iterate_zero P r_rew hγ₀ hγ₁ π k s)
      fun T ↦ (randPolicyBellmanOp_iterate_zero_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k T s).2⟩

/-- When per-agent rewards satisfy $0 \le r_k(s_k, a_k) \le 1$, the local action-value function
$Q^\pi_k(s, a)$ lies in $[0, \frac{1}{1 - \gamma}]$. -/
lemma localQ_nonneg_and_le
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K)
    (s : GlobalState S) (a : GlobalAction A) :
    0 ≤ localQ P r_rew hγ₀ hγ₁ π k s a ∧ localQ P r_rew hγ₀ hγ₁ π k s a ≤ 1 / (1 - γ) := by
  rw [localQ_def]
  exact bellmanActionVal_nonneg_and_le P r_rew hγ₀ hγ₁ hr
    (localValue_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k) k s a

omit [∀ k, Fintype (A k)] in
/-- Single-site perturbation bound for `bellmanActionVal` when both `(x, x')` and `(a, a')` agree
outside a single agent `l`. -/
lemma abs_bellmanActionVal_sub_le_of_eq_outside
    [∀ k, MeasurableSpace (S k)] [∀ k, MeasurableSingletonClass (S k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {C : K → K → ℝ}
    (hC : ∀ (i j : K) (s : GlobalState S) (a : GlobalAction A) (s'_j : S j) (a'_j : A j),
      ProbabilityTheory.probTvDist
        (P i s a).toMeasure
        (P i (ProbabilityTheory.updateCoord s j s'_j)
          (ProbabilityTheory.updateCoord a j a'_j)).toMeasure ≤ C i j)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    {v : GlobalState S → ℝ} {m₀ M₀ : ℝ} (hv : ∀ u, m₀ ≤ v u ∧ v u ≤ M₀)
    (k l : K) {x x' : GlobalState S} {a a' : GlobalAction A}
    (hxx' : ∀ m, m ≠ l → x m = x' m) (haa' : ∀ m, m ≠ l → a m = a' m) :
    |ProbabilityTheory.bellmanActionVal (globalTrans P)
        (fun s' b' ↦ r_rew k (s' k) (b' k)) γ v x a -
      ProbabilityTheory.bellmanActionVal (globalTrans P)
        (fun s' b' ↦ r_rew k (s' k) (b' k)) γ v x' a'| ≤
      (if l = k then (1 : ℝ) else 0) +
        γ * ∑ m : K, C m l * ProbabilityTheory.siteOsc v m := by
  rw [bellmanActionVal_def, bellmanActionVal_def]
  have hr_diff : |r_rew k (x k) (a k) - r_rew k (x' k) (a' k)| ≤
      if l = k then (1 : ℝ) else 0 := by
    by_cases hlk : l = k
    · subst hlk; simp only [↓reduceIte]; rw [abs_le]
      constructor <;> linarith [(hr l (x l) (a l)).1, (hr l (x l) (a l)).2,
        (hr l (x' l) (a' l)).1, (hr l (x' l) (a' l)).2]
    · simp only [hlk, ↓reduceIte, hxx' k (Ne.symm hlk), haa' k (Ne.symm hlk), sub_self,
        abs_zero, le_rfl]
  have htrans_diff :
      |∑ u : GlobalState S, (globalTrans P x a u).toReal * v u -
        ∑ u : GlobalState S, (globalTrans P x' a' u).toReal * v u| ≤
        ∑ m : K, C m l * ProbabilityTheory.siteOsc v m := by
    rw [globalTrans_def, globalTrans_def]
    refine (abs_expectation_prodPMF_sub_le (fun m ↦ P m x a) (fun m ↦ P m x' a') hv).trans ?_
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hx' : x' = ProbabilityTheory.updateCoord x l (x' l) :=
      ProbabilityTheory.eq_updateCoord_of_eq_outside fun r hr_ne ↦ (hxx' r hr_ne).symm
    have ha' : a' = ProbabilityTheory.updateCoord a l (a' l) :=
      ProbabilityTheory.eq_updateCoord_of_eq_outside fun r hr_ne ↦ (haa' r hr_ne).symm
    have htv_m : ProbabilityTheory.probTvDist (P m x a).toMeasure (P m x' a').toMeasure ≤
        C m l := by
      rw [hx', ha']; exact hC m l x a (x' l) (a' l)
    exact mul_le_mul_of_nonneg_right htv_m (ProbabilityTheory.siteOsc_nonneg v m)
  have hrew :
      (r_rew k (x k) (a k) + γ * ∑ u, (globalTrans P x a u).toReal * v u) -
        (r_rew k (x' k) (a' k) + γ * ∑ u, (globalTrans P x' a' u).toReal * v u) =
        (r_rew k (x k) (a k) - r_rew k (x' k) (a' k)) +
          γ * (∑ u, (globalTrans P x a u).toReal * v u -
            ∑ u, (globalTrans P x' a' u).toReal * v u) := by ring
  rw [hrew]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hγ₀]
  exact add_le_add hr_diff (mul_le_mul_of_nonneg_left htrans_diff hγ₀)

omit [DecidableEq K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] in
/-- Passage to the pointwise limit for weighted `siteOsc` sums on a product state space. -/
lemma sum_mul_siteOsc_le_of_tendsto
    {v_seq : ℕ → GlobalState S → ℝ} {v : GlobalState S → ℝ}
    (htend : ∀ s : GlobalState S, Filter.Tendsto (fun T ↦ v_seq T s) Filter.atTop (nhds (v s)))
    (hbdd : ∀ T : ℕ, ∃ B : ℝ, ∀ s : GlobalState S, |v_seq T s| ≤ B)
    {w : K → ℝ} (hw : ∀ j : K, 0 ≤ w j) {M : ℝ}
    (hT_le : ∀ T : ℕ, ∑ j : K, w j * ProbabilityTheory.siteOsc (v_seq T) j ≤ M) :
    ∑ j : K, w j * ProbabilityTheory.siteOsc v j ≤ M := by
  rcases isEmpty_or_nonempty (GlobalState S) with hemp | hne
  · have hosc_empty (g : GlobalState S → ℝ) (j : K) : ProbabilityTheory.siteOsc g j = 0 :=
      le_antisymm
        (ProbabilityTheory.siteOsc_le_of_forall le_rfl fun η _ _ ↦ hemp.elim η)
        (ProbabilityTheory.siteOsc_nonneg g j)
    have h0 := hT_le 0
    simp only [hosc_empty, mul_zero, Finset.sum_const_zero] at h0 ⊢
    exact h0
  · obtain ⟨s₀⟩ := hne
    have hpairs_le : ∀ (x x' : K → GlobalState S),
        (∀ j : K, ∀ m : K, m ≠ j → x j m = x' j m) →
        ∑ j : K, w j * |v (x j) - v (x' j)| ≤ M := by
      intro x x' hxx'
      have hT : ∀ T : ℕ, ∑ j : K, w j * |v_seq T (x j) - v_seq T (x' j)| ≤ M := fun T ↦
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (ProbabilityTheory.abs_sub_le_siteOsc (hbdd T) (hxx' j)) (hw j)).trans (hT_le T)
      exact le_of_tendsto' (tendsto_finset_sum_real Finset.univ fun j _ ↦ tendsto_const_nhds.mul
        ((htend (x j)).sub (htend (x' j))).abs) hT
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let W : ℝ := ∑ j : K, w j
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun j _ ↦ hw j
    let δ : ℝ := ε / (W + 1)
    have hδ_pos : 0 < δ := div_pos hε (by linarith)
    have hex : ∀ j : K, ∃ (p : GlobalState S × GlobalState S),
        (∀ m : K, m ≠ j → p.1 m = p.2 m) ∧
        ProbabilityTheory.siteOsc v j - δ ≤ |v p.1 - v p.2| := by
      intro j; by_contra hnot; push Not at hnot
      have h00 := hnot (s₀, s₀) (fun _ _ ↦ rfl)
      simp only [sub_self, abs_zero] at h00
      have hle : ProbabilityTheory.siteOsc v j ≤ max 0 (ProbabilityTheory.siteOsc v j - δ) :=
        ProbabilityTheory.siteOsc_le_of_forall (le_max_left _ _) fun η ζ heq ↦
          (hnot (η, ζ) heq).le.trans (le_max_right _ _)
      rw [max_eq_right h00.le] at hle
      linarith
    choose p hp_eq hp_ge using hex
    calc
      ∑ j : K, w j * ProbabilityTheory.siteOsc v j
          ≤ ∑ j : K, w j * (|v (p j).1 - v (p j).2| + δ) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by linarith [hp_ge j]) (hw j)
      _ = (∑ j : K, w j * |v (p j).1 - v (p j).2|) + W * δ := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, W]
      _ ≤ M + ε := by
          have hWδ : W * δ ≤ ε := by
            dsimp only [δ]
            rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < W + 1)]
            nlinarith
          linarith [hpairs_le (fun j ↦ (p j).1) (fun j ↦ (p j).2) hp_eq]

end ValueBellmanExpansion

/-! ### Proposition 6: Local-State Policy Exponential Decay -/

section LocalPolicyDecay

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)]

/-- Joint single-site state-action transition kernel
$P_k(s'_k, a'_k \mid s, a) = P_k(s'_k \mid s, a)\,\pi_k(a'_k \mid s_{\mathrm{base}}^{k \leftarrow
s'_k})$, which coincides with the exact joint transition
$P_k(s'_k \mid s, a)\,\pi_k(a'_k \mid s')$ whenever each local policy $\pi_k$ depends only on
agent $k$'s local state $s'_k$. -/
private def jointChainKernel (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k)) (s_base : GlobalState S)
    (k : K) (z : ∀ j, S j × A j) : PMF (S k × A k) :=
  (P k (fun j ↦ (z j).1) (fun j ↦ (z j).2)).bind fun s'_k ↦
    (π k (ProbabilityTheory.updateCoord s_base k s'_k)).map fun a'_k ↦ (s'_k, a'_k)

omit [DecidableEq K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] in
private lemma jointChainKernel_sens_le
    {G : SimpleGraph K} {P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)}
    {γ : ℝ} {C : K → K → ℝ} {β ρ : ℝ}
    [∀ k, Finite (S k)] [∀ k, Finite (A k)]
    [∀ k, MeasurableSpace (S k)] [∀ k, MeasurableSingletonClass (S k)]
    [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSingletonClass (A k)]
    (hdyn : DobrushinDynamicsAssm G P γ C β ρ)
    (π : ∀ k, GlobalState S → PMF (A k)) (s_base : GlobalState S)
    (i j : K) (z : ∀ m, S m × A m) (z'_j : S j × A j) :
    ProbabilityTheory.probTvDist
      (jointChainKernel P π s_base i z).toMeasure
      (jointChainKernel P π s_base i (ProbabilityTheory.updateCoord z j z'_j)).toMeasure ≤
      C i j := by
  rw [dobrushinDynamicsAssm_def] at hdyn
  rcases hdyn with ⟨_, _, _, _, hC, _⟩
  let K_i : S i → PMF (S i × A i) := fun s'_i ↦
    (π i (ProbabilityTheory.updateCoord s_base i s'_i)).map fun a'_i ↦ (s'_i, a'_i)
  have hs_eq : (fun m ↦ (ProbabilityTheory.updateCoord z j z'_j m).1) =
      ProbabilityTheory.updateCoord (fun m ↦ (z m).1) j z'_j.1 := by
    ext m
    by_cases hmj : m = j
    · subst hmj; simp [ProbabilityTheory.updateCoord_same]
    · simp [ProbabilityTheory.updateCoord_of_ne hmj]
  have ha_eq : (fun m ↦ (ProbabilityTheory.updateCoord z j z'_j m).2) =
      ProbabilityTheory.updateCoord (fun m ↦ (z m).2) j z'_j.2 := by
    ext m
    by_cases hmj : m = j
    · subst hmj; simp [ProbabilityTheory.updateCoord_same]
    · simp [ProbabilityTheory.updateCoord_of_ne hmj]
  have h1 : jointChainKernel P π s_base i z =
      (P i (fun m ↦ (z m).1) (fun m ↦ (z m).2)).bind K_i := rfl
  have h2 : jointChainKernel P π s_base i (ProbabilityTheory.updateCoord z j z'_j) =
      (P i (ProbabilityTheory.updateCoord (fun m ↦ (z m).1) j z'_j.1)
        (ProbabilityTheory.updateCoord (fun m ↦ (z m).2) j z'_j.2)).bind K_i := by
    dsimp only [jointChainKernel, K_i]; rw [hs_eq, ha_eq]
  rw [h1, h2]
  exact (probTvDist_pmf_bind_le _ _ K_i).trans (hC i j _ _ _ _)

private lemma prodPMF_jointChainKernel_expectation
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (hπ_local : ∀ (k : K) (s s' : GlobalState S), s k = s' k → π k s = π k s')
    (s_base s₀ : GlobalState S) (a₀ : GlobalAction A)
    (g : (∀ j, S j × A j) → ℝ) :
    ∑ z' : ∀ j, S j × A j,
        (ProbabilityTheory.prodPMF
          (fun m ↦ jointChainKernel P π s_base m (fun j ↦ (s₀ j, a₀ j))) z').toReal *
          g z' =
      ∑ x : GlobalState S, (globalTrans P s₀ a₀ x).toReal *
        ∑ b : GlobalAction A, (globalPolicy π x b).toReal * g (fun j ↦ (x j, b j)) := by
  let e : (∀ j, S j × A j) ≃ GlobalState S × GlobalAction A :=
    { toFun := fun z ↦ (fun j ↦ (z j).1, fun j ↦ (z j).2)
      invFun := fun p j ↦ (p.1 j, p.2 j)
      left_inv := fun z ↦ funext fun j ↦ Prod.eta (z j)
      right_inv := fun _ ↦ rfl }
  have hfactor (z' : ∀ j, S j × A j) :
      (ProbabilityTheory.prodPMF
          (fun m ↦ jointChainKernel P π s_base m (fun j ↦ (s₀ j, a₀ j))) z').toReal =
        (globalTrans P s₀ a₀ (fun j ↦ (z' j).1)).toReal *
          (globalPolicy π (fun j ↦ (z' j).1) (fun j ↦ (z' j).2)).toReal := by
    rw [ProbabilityTheory.toReal_prodPMF_apply, globalTrans_toReal_apply,
      globalPolicy_toReal_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hlocal : π m (ProbabilityTheory.updateCoord s_base m (z' m).1) =
        π m (fun j ↦ (z' j).1) :=
      hπ_local m _ _ (ProbabilityTheory.updateCoord_same s_base m (z' m).1)
    have hpoint : jointChainKernel P π s_base m (fun j ↦ (s₀ j, a₀ j)) (z' m) =
        P m s₀ a₀ (z' m).1 * π m (fun j ↦ (z' j).1) (z' m).2 := by
      simp only [jointChainKernel, PMF.bind_apply, PMF.map_apply, tsum_fintype]
      rw [Finset.sum_eq_single (z' m).1]
      · rw [Finset.sum_eq_single (z' m).2]
        · split_ifs with h
          · rw [hlocal]
          · exact absurd (Prod.eta (z' m)).symm h
        · intro b _ hb
          split_ifs with h
          · exact absurd (congrArg Prod.snd h).symm hb
          · rfl
        · intro hb; exact absurd (Finset.mem_univ _) hb
      · intro y _ hy
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a'_m _ ↦ ?_)
        split_ifs with h
        · exact absurd (congrArg Prod.fst h).symm hy
        · rfl
      · intro hy; exact absurd (Finset.mem_univ _) hy
    rw [hpoint, ENNReal.toReal_mul]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have he : e.symm (x, b) = fun j ↦ (x j, b j) := rfl
  rw [he, hfactor, mul_assoc]

private lemma nStepMarginal_jointChain_expectation
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (hπ_local : ∀ (k : K) (s s' : GlobalState S), s k = s' k → π k s = π k s')
    (s_base : GlobalState S) (k : K) (r_rew_k : S k → A k → ℝ) :
    ∀ (t : ℕ) (s₀ : GlobalState S) (a₀ : GlobalAction A),
      ∑ w : S k × A k,
          (nStepMarginal (jointChainKernel P π s_base) (t + 1) k
            (fun j ↦ (s₀ j, a₀ j)) w).toReal * r_rew_k w.1 w.2 =
        ∑ x : GlobalState S, (globalTrans P s₀ a₀ x).toReal *
          ∑ y : GlobalState S, (nStepStateDist P π t x y).toReal *
            ∑ b : GlobalAction A, (globalPolicy π y b).toReal * r_rew_k (y k) (b k)
  | 0, s₀, a₀ => by
    rw [nStepMarginal_def, nStepTrans_succ, nStepTrans_zero, PMF.pure_bind,
      sum_pmf_map_toReal_mul, prodPMF_jointChainKernel_expectation P π hπ_local s_base s₀ a₀]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 1
    dsimp only [nStepStateDist]
    exact (sum_pmf_pure_toReal_mul x
      (fun y ↦ ∑ b : GlobalAction A, (globalPolicy π y b).toReal * r_rew_k (y k) (b k))).symm
  | t + 1, s₀, a₀ => by
    rw [nStepMarginal_def, nStepTrans_succ_eq_bind_prodPMF, PMF.map_bind, sum_pmf_bind_toReal_mul]
    simp_rw [← nStepMarginal_def]
    rw [prodPMF_jointChainKernel_expectation P π hπ_local s_base s₀ a₀]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 1
    simp_rw [nStepMarginal_jointChain_expectation P π hπ_local s_base k r_rew_k t]
    dsimp only [nStepStateDist, stateStep]
    rw [sum_pmf_bind_toReal_mul, sum_pmf_bind_toReal_mul]

private lemma siteOsc_randPolicyBellmanOp_iterate_succ_le
    {G : SimpleGraph K}
    [∀ k, MeasurableSpace (S k)] [∀ k, MeasurableSingletonClass (S k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {C : K → K → ℝ} {β ρ : ℝ}
    (hdyn : DobrushinDynamicsAssm G P γ C β ρ)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (hπ_local : ∀ (k : K) (s s' : GlobalState S), s k = s' k → π k s = π k s')
    (k : K) (T : ℕ) (j : K) :
    ProbabilityTheory.siteOsc
        ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
          (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T + 1] 0) j ≤
      (if j = k then (1 : ℝ) else 0) +
        γ * ∑ m : K, C m j * ProbabilityTheory.siteOsc
          ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
            (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T] 0) m := by
  rw [dobrushinDynamicsAssm_def] at hdyn
  obtain ⟨hC_nn, _, _, _, hC, _⟩ := hdyn
  let v_T : ℕ → GlobalState S → ℝ := fun n x ↦
    ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
      (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[n] 0) x
  let bVal := ProbabilityTheory.bellmanActionVal (globalTrans P)
    (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (v_T T)
  have hnonneg_rhs :
      0 ≤ (if j = k then (1 : ℝ) else 0) +
        γ * ∑ m : K, C m j * ProbabilityTheory.siteOsc (v_T T) m :=
    add_nonneg (by split_ifs <;> norm_num) (mul_nonneg hγ₀
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hC_nn m j) (ProbabilityTheory.siteOsc_nonneg _ m)))
  refine ProbabilityTheory.siteOsc_le_of_forall hnonneg_rhs fun x x' hxx' ↦ ?_
  have hq_diff (a a' : GlobalAction A) (haa' : ∀ m, m ≠ j → a m = a' m) :
      |bVal x a - bVal x' a'| ≤
        (if j = k then (1 : ℝ) else 0) +
          γ * ∑ m : K, C m j * ProbabilityTheory.siteOsc (v_T T) m :=
    abs_bellmanActionVal_sub_le_of_eq_outside P r_rew hγ₀ hC hr
      (randPolicyBellmanOp_iterate_zero_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k T) k j hxx' haa'
  let eA : GlobalAction A ≃ A j × (∀ m : {m : K // m ≠ j}, A m.1) := Equiv.piSplitAt j A
  let embedA (a_rest : ∀ m : {m : K // m ≠ j}, A m.1) (b_j : A j) : GlobalAction A :=
    eA.symm (b_j, a_rest)
  have hpol_factor (y : GlobalState S) (a_rest : ∀ m : {m : K // m ≠ j}, A m.1) (b_j : A j) :
      (globalPolicy π y (embedA a_rest b_j)).toReal =
        (π j y b_j).toReal * ∏ m : {m : K // m ≠ j}, (π m.1 y (a_rest m)).toReal := by
    rw [globalPolicy_toReal_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [embedA, eA, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
    congr 1
    refine (Finset.prod_bij (fun (m : {m : K // m ≠ j}) _ ↦ m.1)
      (fun m _ ↦ Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_erase.mp hm).1⟩, Finset.mem_univ _, rfl⟩)
      (fun m _ ↦ ?_)).symm
    simp [m.2]
  have hsumA (y : GlobalState S) :
      v_T (T + 1) y =
        ∑ a_rest : ∀ m : {m : K // m ≠ j}, A m.1,
          (∏ m : {m : K // m ≠ j}, (π m.1 y (a_rest m)).toReal) *
            ∑ b_j : A j, (π j y b_j).toReal * bVal y (embedA a_rest b_j) := by
    change ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
      (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T + 1] 0) y = _
    rw [Function.iterate_succ_apply', randPolicyBellmanOp_apply, ← Equiv.sum_comp eA.symm,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a_rest _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b_j _ ↦ ?_
    change (globalPolicy π y (embedA a_rest b_j)).toReal * bVal y (embedA a_rest b_j) = _
    rw [hpol_factor]; ring
  change |v_T (T + 1) x - v_T (T + 1) x'| ≤ _
  rw [hsumA x, hsumA x', ← Finset.sum_sub_distrib]
  have hweights :
      ∑ a_rest : ∀ m : {m : K // m ≠ j}, A m.1,
        ∏ m : {m : K // m ≠ j}, (π m.1 x (a_rest m)).toReal = 1 := by
    rw [← Fintype.prod_sum (fun (m : {m : K // m ≠ j}) b ↦ (π m.1 x b).toReal)]
    exact Finset.prod_eq_one fun m _ ↦ PMF.sum_toReal_eq_one (π m.1 x)
  calc
    |∑ a_rest : ∀ m : {m : K // m ≠ j}, A m.1,
        ((∏ m : {m : K // m ≠ j}, (π m.1 x (a_rest m)).toReal) *
            ∑ b_j : A j, (π j x b_j).toReal * bVal x (embedA a_rest b_j) -
          (∏ m : {m : K // m ≠ j}, (π m.1 x' (a_rest m)).toReal) *
            ∑ b_j : A j, (π j x' b_j).toReal * bVal x' (embedA a_rest b_j))|
        ≤ ∑ a_rest : ∀ m : {m : K // m ≠ j}, A m.1,
            (∏ m : {m : K // m ≠ j}, (π m.1 x (a_rest m)).toReal) *
              |∑ b_j : A j, (π j x b_j).toReal * bVal x (embedA a_rest b_j) -
                ∑ b_j : A j, (π j x' b_j).toReal * bVal x' (embedA a_rest b_j)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a_rest _ ↦ ?_)
          have hprod_eq : (∏ m : {m : K // m ≠ j}, (π m.1 x' (a_rest m)).toReal) =
              ∏ m : {m : K // m ≠ j}, (π m.1 x (a_rest m)).toReal :=
            Finset.prod_congr rfl fun m _ ↦ by rw [hπ_local m.1 x x' (hxx' m.1 m.2)]
          rw [hprod_eq, ← mul_sub, abs_mul,
            abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
    _ ≤ ∑ a_rest : ∀ m : {m : K // m ≠ j}, A m.1,
          (∏ m : {m : K // m ≠ j}, (π m.1 x (a_rest m)).toReal) *
            ((if j = k then (1 : ℝ) else 0) +
              γ * ∑ m : K, C m j * ProbabilityTheory.siteOsc (v_T T) m) := by
        refine Finset.sum_le_sum fun a_rest _ ↦
          mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        have hsum_j :
            ∑ b_j : A j, (π j x b_j).toReal * bVal x (embedA a_rest b_j) -
              ∑ b_j : A j, (π j x' b_j).toReal * bVal x' (embedA a_rest b_j) =
              ∑ b_j : A j, ∑ b'_j : A j, (π j x b_j).toReal * (π j x' b'_j).toReal *
                (bVal x (embedA a_rest b_j) - bVal x' (embedA a_rest b'_j)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun b_j _ ↦ ?_
            have h1 : ∑ b'_j : A j, (π j x' b'_j).toReal = 1 := PMF.sum_toReal_eq_one (π j x')
            calc
              (π j x b_j).toReal * bVal x (embedA a_rest b_j)
                  = ((π j x b_j).toReal * bVal x (embedA a_rest b_j)) *
                      ∑ b'_j : A j, (π j x' b'_j).toReal := by rw [h1, mul_one]
              _ = ∑ b'_j : A j, (π j x b_j).toReal * (π j x' b'_j).toReal *
                      bVal x (embedA a_rest b_j) := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b'_j _ ↦ ?_
            have h1 : ∑ b_j : A j, (π j x b_j).toReal = 1 := PMF.sum_toReal_eq_one (π j x)
            calc
              (π j x' b'_j).toReal * bVal x' (embedA a_rest b'_j)
                  = ((π j x' b'_j).toReal * bVal x' (embedA a_rest b'_j)) *
                      ∑ b_j : A j, (π j x b_j).toReal := by rw [h1, mul_one]
              _ = ∑ b_j : A j, (π j x b_j).toReal * (π j x' b'_j).toReal *
                      bVal x' (embedA a_rest b'_j) := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum_j]
        calc
          |∑ b_j : A j, ∑ b'_j : A j, (π j x b_j).toReal * (π j x' b'_j).toReal *
              (bVal x (embedA a_rest b_j) - bVal x' (embedA a_rest b'_j))|
              ≤ ∑ b_j : A j, ∑ b'_j : A j, (π j x b_j).toReal * (π j x' b'_j).toReal *
                  |bVal x (embedA a_rest b_j) - bVal x' (embedA a_rest b'_j)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
                rw [abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
          _ ≤ ∑ b_j : A j, ∑ b'_j : A j, (π j x b_j).toReal * (π j x' b'_j).toReal *
                ((if j = k then (1 : ℝ) else 0) +
                  γ * ∑ m : K, C m j * ProbabilityTheory.siteOsc (v_T T) m) :=
              Finset.sum_le_sum fun b_j _ ↦ Finset.sum_le_sum fun b'_j _ ↦
                mul_le_mul_of_nonneg_left
                  (hq_diff (embedA a_rest b_j) (embedA a_rest b'_j) fun m hm ↦ by
                    simp [embedA, eA, hm, Equiv.piSplitAt_symm_apply])
                  (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          _ = (if j = k then (1 : ℝ) else 0) +
                γ * ∑ m : K, C m j * ProbabilityTheory.siteOsc (v_T T) m := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one,
                PMF.sum_toReal_eq_one, one_mul]
    _ = (if j = k then (1 : ℝ) else 0) +
          γ * ∑ m : K, C m j * ProbabilityTheory.siteOsc (v_T T) m := by
        rw [← Finset.sum_mul, hweights, one_mul]

private lemma sum_exp_mul_siteOsc_localValue_le
    {G : SimpleGraph K} (hconn : G.Connected)
    [∀ k, MeasurableSpace (S k)] [∀ k, MeasurableSingletonClass (S k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {C : K → K → ℝ} {β ρ : ℝ}
    (hdyn : DobrushinDynamicsAssm G P γ C β ρ)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (hπ_local : ∀ (k : K) (s s' : GlobalState S), s k = s' k → π k s = π k s')
    (k : K) :
    ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) *
      ProbabilityTheory.siteOsc (localValue P r_rew hγ₀ hγ₁ π k) j ≤ 1 / (1 - γ * ρ) := by
  have hdyn' := hdyn
  rw [dobrushinDynamicsAssm_def] at hdyn'
  obtain ⟨hC_nn, hβ, hρ, hργ, _, hrow⟩ := hdyn'
  have hργ_lt : γ * ρ < 1 := by linarith [mul_comm ρ γ]
  have h1mργ : 0 < 1 - γ * ρ := sub_pos.mpr hργ_lt
  have hv_T_weighted : ∀ T : ℕ,
      ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) *
        ProbabilityTheory.siteOsc
          ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
            (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T] 0) j ≤
        1 / (1 - γ * ρ) := by
    intro T
    induction T with
    | zero =>
      have hzero : ∀ j : K,
          ProbabilityTheory.siteOsc
            ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
              (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[0] 0) j = 0 := fun j ↦
        le_antisymm (ProbabilityTheory.siteOsc_le_of_forall le_rfl fun _ _ _ ↦ by simp)
          (ProbabilityTheory.siteOsc_nonneg _ j)
      simp only [hzero, mul_zero, Finset.sum_const_zero]
      exact div_nonneg zero_le_one h1mργ.le
    | succ T ihT =>
      let v_T := (ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
        (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T] 0
      calc
        ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) *
            ProbabilityTheory.siteOsc
              ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
                (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T + 1] 0) j
            ≤ ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) *
                ((if j = k then (1 : ℝ) else 0) +
                  γ * ∑ m : K, C m j * ProbabilityTheory.siteOsc v_T m) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                (siteOsc_randPolicyBellmanOp_iterate_succ_le P r_rew hγ₀ hγ₁ hdyn hr π hπ_local
                  k T j)
                (Real.exp_nonneg _)
        _ = 1 + γ * ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) *
              ∑ m : K, C m j * ProbabilityTheory.siteOsc v_T m := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
                (fun hk ↦ absurd (Finset.mem_univ k) hk)]
              simp [SimpleGraph.dist_self]
            · rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 1 + γ * ((∑ m : K, Real.exp (β * (G.dist k m : ℝ)) *
              ProbabilityTheory.siteOsc v_T m) * ρ) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (weighted_dobrushin_step hconn hβ hC_nn hrow (ProbabilityTheory.siteOsc v_T)
                (fun m ↦ ProbabilityTheory.siteOsc_nonneg v_T m) k) hγ₀)
        _ ≤ 1 + γ * ((1 / (1 - γ * ρ)) * ρ) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ihT hρ) hγ₀)
        _ = 1 / (1 - γ * ρ) := by field_simp [h1mργ.ne']; ring
  exact sum_mul_siteOsc_le_of_tendsto
    (tendsto_randPolicyBellmanOp_iterate_zero P r_rew hγ₀ hγ₁ π k)
    (fun T ↦ ⟨1 / (1 - γ), fun y ↦ by
      have hb := randPolicyBellmanOp_iterate_zero_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k T y
      rw [abs_of_nonneg hb.1]; exact hb.2⟩)
    (fun _ ↦ Real.exp_nonneg _) hv_T_weighted

/-- **Proposition 6 (`\label{prop:decay}`, Q-function)** — Under `DobrushinDynamicsAssm`, bounded
rewards $r_k(s_k, a_k) \in [0, 1]$, and local-state policy dependence
$\pi_k(a_k \mid s) = \pi_k(a_k \mid s_k)$ (under which the joint state-action transition kernel
factorizes across agents as in Appendix B.2), the Q-functions $Q^\pi_k$ satisfy the
$(c, \psi)$-exponential decay property with
$$c = \frac{\gamma \rho e^\beta}{1 - \gamma \rho}, \qquad \psi = e^{-\beta}.$$ -/
theorem qExpDecay_of_dobrushin
    {G : SimpleGraph K} (hconn : G.Connected)
    [∀ k, MeasurableSpace (S k)] [∀ k, MeasurableSingletonClass (S k)]
    [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSingletonClass (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {C : K → K → ℝ} {β ρ : ℝ}
    (hdyn : DobrushinDynamicsAssm G P γ C β ρ)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (hπ_local : ∀ (k : K) (s s' : GlobalState S), s k = s' k → π k s = π k s') :
    QExpDecayProp G P r_rew hγ₀ hγ₁ π
      (γ * ρ * Real.exp β / (1 - γ * ρ)) (Real.exp (-β)) := by
  have hdyn' := hdyn
  rw [dobrushinDynamicsAssm_def] at hdyn'
  obtain ⟨hC_nn, hβ, hρ, hργ, _, hrow⟩ := hdyn'
  have hργ_nn : 0 ≤ γ * ρ := mul_nonneg hγ₀ hρ
  have hργ_lt : γ * ρ < 1 := by linarith [mul_comm ρ γ]
  rw [qExpDecayProp_def]
  intro k rad s s' a a' hs ha
  have hsk : s k = s' k := hs k (self_mem_ball G k rad)
  have hak : a k = a' k := ha k (self_mem_ball G k rad)
  let J_ker := jointChainKernel P π s
  have hJ_sens := jointChainKernel_sens_le hdyn π s
  let z_start : ∀ j, S j × A j := fun j ↦ (s j, a j)
  let z'_start : ∀ j, S j × A j := fun j ↦ (s' j, a' j)
  have hz_ball : ∀ j ∈ ball G k rad, z_start j = z'_start j := fun j hj ↦
    Prod.ext (hs j hj) (ha j hj)
  have hstep_bound : ∀ t : ℕ,
      |∑ w : S k × A k, (nStepMarginal J_ker (t + 1) k z_start w).toReal * r_rew k w.1 w.2 -
        ∑ w : S k × A k, (nStepMarginal J_ker (t + 1) k z'_start w).toReal * r_rew k w.1 w.2| ≤
        ρ ^ (t + 1) * Real.exp (-β * (rad : ℝ)) := fun t ↦ by
    have hexp_sub := abs_expectation_pmf_sub_le
      (nStepMarginal J_ker (t + 1) k z_start) (nStepMarginal J_ker (t + 1) k z'_start)
      (fun w : S k × A k ↦ hr k w.1 w.2)
    rw [sub_zero, mul_one] at hexp_sub
    exact hexp_sub.trans
      (probTvDist_nStepMarginal_ball_le hconn J_ker C hβ hρ hC_nn hJ_sens hrow
        (t + 1) k rad z_start z'_start hz_ball)
  have happrox : ∀ T : ℕ,
      |localQApprox P r_rew γ π k T s a - localQApprox P r_rew γ π k T s' a'| ≤
        (γ * ρ * Real.exp β / (1 - γ * ρ)) * Real.exp (-β) ^ (rad + 1) := by
    intro T
    rw [localQApprox_eq_sum, localQApprox_eq_sum, hsk, hak, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ t ∈ Finset.range T,
          |γ ^ (t + 1) *
              (∑ x : GlobalState S, (globalTrans P s a x).toReal *
                ∑ y : GlobalState S, (nStepStateDist P π t x y).toReal *
                  ∑ b : GlobalAction A, (globalPolicy π y b).toReal * r_rew k (y k) (b k)) -
            γ ^ (t + 1) *
              (∑ x : GlobalState S, (globalTrans P s' a' x).toReal *
                ∑ y : GlobalState S, (nStepStateDist P π t x y).toReal *
                  ∑ b : GlobalAction A, (globalPolicy π y b).toReal * r_rew k (y k) (b k))|
          ≤ ∑ t ∈ Finset.range T, γ ^ (t + 1) * (ρ ^ (t + 1) * Real.exp (-β * (rad : ℝ))) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ (t + 1)),
              ← nStepMarginal_jointChain_expectation P π hπ_local s k (r_rew k) t s a,
              ← nStepMarginal_jointChain_expectation P π hπ_local s k (r_rew k) t s' a']
            exact mul_le_mul_of_nonneg_left (hstep_bound t) (pow_nonneg hγ₀ (t + 1))
      _ = ((γ * ρ) * Real.exp (-β * (rad : ℝ))) * ∑ t ∈ Finset.range T, (γ * ρ) ^ t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [pow_succ', pow_succ', mul_pow]; ring
      _ ≤ ((γ * ρ) * Real.exp (-β * (rad : ℝ))) * (1 / (1 - γ * ρ)) :=
          mul_le_mul_of_nonneg_left (geom_partial_sum_le hργ_nn hργ_lt T)
            (mul_nonneg hργ_nn (Real.exp_nonneg _))
      _ = (γ * ρ * Real.exp β / (1 - γ * ρ)) * Real.exp (-β) ^ (rad + 1) := by
          have hexp : Real.exp (-β * (rad : ℝ)) = Real.exp β * Real.exp (-β) ^ (rad + 1) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
          rw [hexp]; ring
  exact le_of_tendsto' (((tendsto_localQApprox P r_rew hγ₀ hγ₁ π k s a).sub
    (tendsto_localQApprox P r_rew hγ₀ hγ₁ π k s' a')).abs) happrox

/-- **Proposition 6 (`\label{prop:decay}`, value function)** — Under `DobrushinDynamicsAssm`,
bounded rewards $r_k(s_k, a_k) \in [0, 1]$, `DobrushinPolicyAssm`, and local-state policy
dependence $\pi_k(a_k \mid s) = \pi_k(a_k \mid s_k)$, the value functions $V^\pi_k$ satisfy the
$(c', \phi)$-exponential decay property with
$$c' = \frac{(\gamma \rho + \max(1, \xi)) e^\beta}{1 - \gamma \rho}, \qquad \phi = e^{-\beta}.$$ -/
theorem vExpDecay_of_dobrushin
    {G : SimpleGraph K} (hconn : G.Connected)
    [∀ k, MeasurableSpace (S k)] [∀ k, MeasurableSingletonClass (S k)]
    [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSingletonClass (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {C : K → K → ℝ} {β ρ ξ : ℝ}
    (hdyn : DobrushinDynamicsAssm G P γ C β ρ)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (hpol : DobrushinPolicyAssm G π β ξ)
    (hπ_local : ∀ (k : K) (s s' : GlobalState S), s k = s' k → π k s = π k s') :
    VExpDecayProp G P r_rew hγ₀ hγ₁ π
      ((γ * ρ + max 1 ξ) * Real.exp β / (1 - γ * ρ)) (Real.exp (-β)) := by
  have hdyn' := hdyn
  rw [dobrushinDynamicsAssm_def] at hdyn'
  obtain ⟨hC_nn, hβ, hρ, hργ, hC, hrow⟩ := hdyn'
  rw [dobrushinPolicyAssm_def] at hpol
  obtain ⟨_, _, hπ_tv⟩ := hpol
  have hργ_lt : γ * ρ < 1 := by linarith [mul_comm ρ γ]
  have h1mργ : 0 < 1 - γ * ρ := sub_pos.mpr hργ_lt
  have hq_decay := qExpDecay_of_dobrushin hconn P r_rew hγ₀ hγ₁ hdyn hr π hπ_local
  rw [qExpDecayProp_def] at hq_decay
  rw [vExpDecayProp_def]
  intro k rad s s' hs
  have hV_osc := sum_exp_mul_siteOsc_localValue_le hconn P r_rew hγ₀ hγ₁ hdyn hr π hπ_local k
  have hq_osc : ∀ i : K,
      ProbabilityTheory.siteOsc (fun a ↦ localQ P r_rew hγ₀ hγ₁ π k s a) i ≤
        (if i = k then (1 : ℝ) else 0) +
          γ * ∑ j : K, C j i * ProbabilityTheory.siteOsc (localValue P r_rew hγ₀ hγ₁ π k) j := by
    intro i
    have hnonneg_rhs : 0 ≤ (if i = k then (1 : ℝ) else 0) +
        γ * ∑ j : K, C j i * ProbabilityTheory.siteOsc (localValue P r_rew hγ₀ hγ₁ π k) j :=
      add_nonneg (by split_ifs <;> norm_num) (mul_nonneg hγ₀
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC_nn j i) (ProbabilityTheory.siteOsc_nonneg _ j)))
    refine ProbabilityTheory.siteOsc_le_of_forall hnonneg_rhs fun a a' haa' ↦ ?_
    rw [localQ_def, localQ_def]
    exact abs_bellmanActionVal_sub_le_of_eq_outside P r_rew hγ₀ hC hr
      (localValue_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k) k i (fun _ _ ↦ rfl) haa'
  have hq_osc_weighted :
      ∑ i : K, Real.exp (β * (G.dist k i : ℝ)) *
        ProbabilityTheory.siteOsc (fun a ↦ localQ P r_rew hγ₀ hγ₁ π k s a) i ≤
        1 / (1 - γ * ρ) := by
    calc
      ∑ i : K, Real.exp (β * (G.dist k i : ℝ)) *
          ProbabilityTheory.siteOsc (fun a ↦ localQ P r_rew hγ₀ hγ₁ π k s a) i
          ≤ ∑ i : K, Real.exp (β * (G.dist k i : ℝ)) *
              ((if i = k then (1 : ℝ) else 0) +
                γ * ∑ j : K, C j i *
                  ProbabilityTheory.siteOsc (localValue P r_rew hγ₀ hγ₁ π k) j) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hq_osc i) (Real.exp_nonneg _)
      _ = 1 + γ * ∑ i : K, Real.exp (β * (G.dist k i : ℝ)) *
            ∑ j : K, C j i * ProbabilityTheory.siteOsc (localValue P r_rew hγ₀ hγ₁ π k) j := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
              (fun hk ↦ absurd (Finset.mem_univ k) hk)]
            simp [SimpleGraph.dist_self]
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 1 + γ * ((∑ j : K, Real.exp (β * (G.dist k j : ℝ)) *
            ProbabilityTheory.siteOsc (localValue P r_rew hγ₀ hγ₁ π k) j) * ρ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (weighted_dobrushin_step hconn hβ hC_nn hrow
              (ProbabilityTheory.siteOsc (localValue P r_rew hγ₀ hγ₁ π k))
              (fun j ↦ ProbabilityTheory.siteOsc_nonneg _ j) k) hγ₀)
      _ ≤ 1 + γ * ((1 / (1 - γ * ρ)) * ρ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV_osc hρ) hγ₀)
      _ = 1 / (1 - γ * ρ) := by field_simp [h1mργ.ne']; ring
  have hpol_i : ∀ i : K,
      ProbabilityTheory.probTvDist (π i s).toMeasure (π i s').toMeasure ≤
        max 1 ξ * Real.exp (-β * (rad : ℝ)) * Real.exp (β * (G.dist k i : ℝ)) := by
    intro i; by_cases hdi : G.dist k i ≤ rad
    · have h1 := hπ_tv i (rad - G.dist k i) s s' fun j hj ↦ by
        rw [mem_ball_iff] at hj; apply hs j; rw [mem_ball_iff]
        have htri : G.dist k j ≤ G.dist k i + G.dist i j := hconn.dist_triangle
        omega
      have hexp : Real.exp (-β * ((rad - G.dist k i : ℕ) : ℝ)) =
          Real.exp (-β * (rad : ℝ)) * Real.exp (β * (G.dist k i : ℝ)) := by
        rw [Nat.cast_sub hdi, ← Real.exp_add]; congr 1; ring
      rw [hexp] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 ξ)
        (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).trans_eq (by ring))
    · push Not at hdi
      have hr_le : (rad : ℝ) ≤ (G.dist k i : ℝ) := by exact_mod_cast hdi.le
      have hexp : 1 ≤ Real.exp (-β * (rad : ℝ)) * Real.exp (β * (G.dist k i : ℝ)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have h1 : ProbabilityTheory.probTvDist (π i s).toMeasure (π i s').toMeasure ≤ 1 :=
        ProbabilityTheory.probTvDist_le_one _ _
      have hmax : (1 : ℝ) ≤ max 1 ξ := le_max_left 1 ξ
      nlinarith [ProbabilityTheory.probTvDist_nonneg (π i s).toMeasure (π i s').toMeasure]
  rw [localValue_eq_sum_localQ, localValue_eq_sum_localQ]
  have hsplit :
      ∑ a : GlobalAction A, (globalPolicy π s a).toReal * localQ P r_rew hγ₀ hγ₁ π k s a -
        ∑ a : GlobalAction A, (globalPolicy π s' a).toReal * localQ P r_rew hγ₀ hγ₁ π k s' a =
      (∑ a : GlobalAction A, (globalPolicy π s a).toReal * localQ P r_rew hγ₀ hγ₁ π k s a -
        ∑ a : GlobalAction A, (globalPolicy π s' a).toReal * localQ P r_rew hγ₀ hγ₁ π k s a) +
      ∑ a : GlobalAction A, (globalPolicy π s' a).toReal *
        (localQ P r_rew hγ₀ hγ₁ π k s a - localQ P r_rew hγ₀ hγ₁ π k s' a) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have hterm1 :
      |∑ a : GlobalAction A, (globalPolicy π s a).toReal * localQ P r_rew hγ₀ hγ₁ π k s a -
          ∑ a : GlobalAction A, (globalPolicy π s' a).toReal * localQ P r_rew hγ₀ hγ₁ π k s a| ≤
        max 1 ξ * Real.exp (-β * (rad : ℝ)) * (1 / (1 - γ * ρ)) := by
    rw [globalPolicy_def, globalPolicy_def]
    refine (abs_expectation_prodPMF_sub_le (fun i ↦ π i s) (fun i ↦ π i s')
      (fun a ↦ localQ_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k s a)).trans ?_
    calc
      ∑ i : K, ProbabilityTheory.probTvDist (π i s).toMeasure (π i s').toMeasure *
          ProbabilityTheory.siteOsc (fun a ↦ localQ P r_rew hγ₀ hγ₁ π k s a) i
          ≤ (max 1 ξ * Real.exp (-β * (rad : ℝ))) *
              ∑ i : K, Real.exp (β * (G.dist k i : ℝ)) *
                ProbabilityTheory.siteOsc (fun a ↦ localQ P r_rew hγ₀ hγ₁ π k s a) i := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right (hpol_i i)
              (ProbabilityTheory.siteOsc_nonneg _ i)).trans_eq (by ring)
      _ ≤ max 1 ξ * Real.exp (-β * (rad : ℝ)) * (1 / (1 - γ * ρ)) :=
          mul_le_mul_of_nonneg_left hq_osc_weighted
            (mul_nonneg (le_trans zero_le_one (le_max_left 1 ξ)) (Real.exp_nonneg _))
  have hterm2 :
      |∑ a : GlobalAction A, (globalPolicy π s' a).toReal *
          (localQ P r_rew hγ₀ hγ₁ π k s a - localQ P r_rew hγ₀ hγ₁ π k s' a)| ≤
        (γ * ρ * Real.exp β / (1 - γ * ρ)) * Real.exp (-β) ^ (rad + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ a : GlobalAction A,
          |(globalPolicy π s' a).toReal *
            (localQ P r_rew hγ₀ hγ₁ π k s a - localQ P r_rew hγ₀ hγ₁ π k s' a)|
          ≤ ∑ a : GlobalAction A, (globalPolicy π s' a).toReal *
              ((γ * ρ * Real.exp β / (1 - γ * ρ)) * Real.exp (-β) ^ (rad + 1)) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hq_decay k rad s s' a a hs (fun _ _ ↦ rfl))
              ENNReal.toReal_nonneg
      _ = (γ * ρ * Real.exp β / (1 - γ * ρ)) * Real.exp (-β) ^ (rad + 1) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hexp_shift : Real.exp (-β * (rad : ℝ)) = Real.exp β * Real.exp (-β) ^ (rad + 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add hterm1 hterm2).trans_eq ?_
  rw [hexp_shift]; ring

/-- Specialization of `vExpDecay_of_dobrushin` when `1 ≤ ξ`, simplifying `max 1 ξ = ξ`. -/
theorem vExpDecay_of_dobrushin_of_one_le_xi
    {G : SimpleGraph K} (hconn : G.Connected)
    [∀ k, MeasurableSpace (S k)] [∀ k, MeasurableSingletonClass (S k)]
    [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSingletonClass (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {C : K → K → ℝ} {β ρ ξ : ℝ} (hξ : 1 ≤ ξ)
    (hdyn : DobrushinDynamicsAssm G P γ C β ρ)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (hpol : DobrushinPolicyAssm G π β ξ)
    (hπ_local : ∀ (k : K) (s s' : GlobalState S), s k = s' k → π k s = π k s') :
    VExpDecayProp G P r_rew hγ₀ hγ₁ π
      ((γ * ρ + ξ) * Real.exp β / (1 - γ * ρ)) (Real.exp (-β)) := by
  have h := vExpDecay_of_dobrushin hconn P r_rew hγ₀ hγ₁ hdyn hr π hpol hπ_local
  rwa [max_eq_right hξ] at h

end LocalPolicyDecay

end Papers.arxiv_2109_11692
