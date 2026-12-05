module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Bertsekas, "On-Line Policy
   Iteration for Infinite Horizon Dynamic Programming", arXiv:2106.00746 (v1),
   https://arxiv.org/abs/2106.00746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00746.OnlinePolicyIteration

/-!
# Counterexample to Global Optimality and Exploration-Augmented On-Line Policy Iteration

This module formalizes Subsections 2.2 and 2.3 of Dimitri Bertsekas, *On-Line Policy Iteration for
Infinite Horizon Dynamic Programming* (`arXiv:2106.00746v1`):

1. **Counterexample to global optimality (Subsection 2.2)**: A 3-state deterministic discounted
   MDP (`Fin 3`, binary controls `Bool`, discount factor $\alpha = 9/10$) exhibiting a strictly
   suboptimal policy $\overline{\mu}$ with costs $(100/19, 90/19, 100)$ versus optimal costs
   $J^* = 0$, such that $\overline{\mu}$ is locally optimal over $\overline{X} = \{0, 1\}$,
   $\overline{X}$ is invariant under $\overline{\mu}$, and the on-line PI algorithm initialized at
   $(0, \overline{\mu})$ oscillates between states $0$ and $1$ while leaving the policy
   unchanged.
2. **Exploration-augmented on-line policy iteration (Subsection 2.3)**: An enhanced algorithm
   performing policy improvement at both the system state $x_k$ and an exploration state
   $\overline{x}_k$ at each stage $k$. It preserves monotonic cost descent
   $J_{\mu^{k+1}} \le J_{\mu^k}$, converges finitely to a limiting policy $\overline{\mu}$, and
   achieves global optimality whenever every state is explored infinitely often.
3. **Probabilistic global optimality with positive-probability exploration**: Under a Markov chain
   generating exploration states $\overline{x}_k$ with uniformly positive conditional probability
   across all states, almost surely every state is explored infinitely often and the algorithm
   converges finitely to a globally optimal policy.

## Main declarations

* `Papers.arxiv_2106_00746.counterexampleTrans`,
  `Papers.arxiv_2106_00746.counterexampleCost`,
  `Papers.arxiv_2106_00746.counterexampleAlpha`,
  `Papers.arxiv_2106_00746.counterexampleOptPolicy`,
  `Papers.arxiv_2106_00746.counterexampleSuboptPolicy`: 3-state deterministic MDP of Subsection
  2.2.
* `Papers.arxiv_2106_00746.counterexample_subopt_cost`,
  `Papers.arxiv_2106_00746.counterexample_strictly_suboptimal`,
  `Papers.arxiv_2106_00746.counterexample_locally_optimal_and_invariant`,
  `Papers.arxiv_2106_00746.counterexample_onlinePI_oscillates`: complete verification of the
  counterexample in Subsection 2.2.
* `Papers.arxiv_2106_00746.IsExplorationPIUpdate`,
  `Papers.arxiv_2106_00746.IsExplorationPISequence`,
  `Papers.arxiv_2106_00746.IsExplorationPISequence.antitone_policyCost`,
  `Papers.arxiv_2106_00746.IsExplorationPISequence.finite_convergence_optimal_of_infVisited_univ`:
  deterministic monotone descent, finite convergence, and global optimality under infinitely often
  exploration (Subsection 2.3).
* `Papers.arxiv_2106_00746.ExplorationState`,
  `Papers.arxiv_2106_00746.explorationPILaw`,
  `Papers.arxiv_2106_00746.ae_exploration_finite_convergence_optimal`: probabilistic Markov
  chain formulation of Subsection 2.3 proving almost-sure finite convergence to a globally optimal
  policy.

## Source correspondence

* `Simplified_Rollout_and_Pi.tex` (`arXiv:2106.00746v1`):
  * Subsection 2.2 ("A Counterexample to Global Optimality"):
    `Papers.arxiv_2106_00746.counterexampleTrans`,
    `Papers.arxiv_2106_00746.counterexampleCost`,
    `Papers.arxiv_2106_00746.counterexample_optCost_eq_zero`,
    `Papers.arxiv_2106_00746.counterexample_subopt_cost`,
    `Papers.arxiv_2106_00746.counterexample_strictly_suboptimal`,
    `Papers.arxiv_2106_00746.counterexample_locally_optimal_and_invariant`,
    `Papers.arxiv_2106_00746.counterexample_onlinePI_oscillates`.
  * Subsection 2.3 ("On-Line Variants of Policy Iteration with Global Optimality Properties"):
    `Papers.arxiv_2106_00746.IsExplorationPIUpdate`,
    `Papers.arxiv_2106_00746.IsExplorationPISequence`,
    `Papers.arxiv_2106_00746.IsExplorationPISequence.policyCost_succ_le`,
    `Papers.arxiv_2106_00746.IsExplorationPISequence.antitone_policyCost`,
    `Papers.arxiv_2106_00746.IsExplorationPISequence.finite_convergence_and_local_optimality`,
    `Papers.arxiv_2106_00746.explorationPILaw`,
    `Papers.arxiv_2106_00746.ae_exploration_finite_convergence_optimal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_00746

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Topology ENNReal NNReal

section Counterexample

/-- Deterministic next state for the 3-state counterexample of Subsection 2.2
(indexing paper states `1, 2, 3` as `0, 1, 2 : Fin 3`, and binary controls `Bool`):
from state `0`, `false` goes to `1` and `true` goes to `2`;
from state `1`, `false` goes to `0` and `true` goes to `2`;
from state `2`, `false` stays at `2` and `true` goes to `1`. -/
def counterexampleNext (x : Fin 3) (u : Bool) : Fin 3 :=
  match x, u with
  | 0, false => 1
  | 0, true => 2
  | 1, false => 0
  | 1, true => 2
  | 2, false => 2
  | 2, true => 1

/-- Transition probabilities for the 3-state deterministic counterexample. -/
def counterexampleTrans (x : Fin 3) (u : Bool) (y : Fin 3) : ℝ :=
  if y = counterexampleNext x u then 1 else 0

/-- Stage costs for the 3-state counterexample: `(0, false) ↦ 1`, `(2, false) ↦ 10`, and `0`
elsewhere. -/
def counterexampleCost (x : Fin 3) (u : Bool) (_ : Fin 3) : ℝ :=
  match x, u with
  | 0, false => 1
  | 2, false => 10
  | _, _ => 0

/-- Discount factor $\alpha = 9/10$ in Subsection 2.2. -/
noncomputable def counterexampleAlpha : ℝ := 9 / 10

/-- Optimal stationary policy $\mu^*$ in Subsection 2.2 (`0 → 2`, `1 → 2`, `2 → 1`). -/
def counterexampleOptPolicy (x : Fin 3) : Bool :=
  match x with
  | 0 => true
  | 1 => true
  | 2 => true

/-- Strictly suboptimal locally optimal policy $\overline{\mu}$ in Subsection 2.2
(`0 → 1`, `1 → 0`, `2 → 2`). -/
def counterexampleSuboptPolicy (x : Fin 3) : Bool :=
  match x with
  | 0 => false
  | 1 => false
  | 2 => false

lemma counterexampleAlpha_nonneg : 0 ≤ counterexampleAlpha := by
  norm_num [counterexampleAlpha]

lemma counterexampleAlpha_lt_one : counterexampleAlpha < 1 := by
  norm_num [counterexampleAlpha]

lemma isTransitionProb_counterexampleTrans :
    IsTransitionProb counterexampleTrans := by
  rw [isTransitionProb_iff]
  intro x u
  constructor
  · intro y
    simp only [counterexampleTrans]
    split_ifs <;> norm_num
  · simp only [counterexampleTrans, Fin.sum_univ_three]
    fin_cases x <;> cases u <;> norm_num [counterexampleNext]

private lemma sum_counterexampleTrans_mul (x : Fin 3) (u : Bool) (f : Fin 3 → ℝ) :
    ∑ y : Fin 3, counterexampleTrans x u y * f y = f (counterexampleNext x u) := by
  simp only [counterexampleTrans, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma univ_inf'_bool (f : Bool → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f true) (f false) := by
  apply le_antisymm
  · exact le_min
      (Finset.inf'_le f (Finset.mem_univ true))
      (Finset.inf'_le f (Finset.mem_univ false))
  · refine Finset.le_inf' Finset.univ_nonempty f fun b _ ↦ ?_
    cases b <;> simp

/-- Policy cost of $\mu^*$ is identically $0$. -/
theorem counterexample_optPolicy_cost (x : Fin 3) :
    policyCost counterexampleTrans counterexampleCost counterexampleAlpha
      counterexampleOptPolicy x = 0 := by
  have hfp : policyBellmanOp counterexampleTrans counterexampleCost counterexampleAlpha
      counterexampleOptPolicy (fun _ ↦ 0) = (fun _ ↦ 0) := by
    ext z
    rw [policyBellmanOp_apply, sum_counterexampleTrans_mul]
    fin_cases z <;> norm_num [counterexampleOptPolicy, counterexampleCost, counterexampleNext]
  have h := (eq_policyCost_of_fixedPt isTransitionProb_counterexampleTrans
    counterexampleCost counterexampleAlpha_nonneg counterexampleAlpha_lt_one
    counterexampleOptPolicy hfp).symm
  exact congr_fun h x

/-- Optimal cost vector $J^*$ is identically $0$, and $\mu^*$ is optimal. -/
theorem counterexample_optCost_eq_zero :
    optCost counterexampleTrans counterexampleCost counterexampleAlpha = (fun _ ↦ 0) ∧
      IsOptimalPolicy counterexampleTrans counterexampleCost counterexampleAlpha
        counterexampleOptPolicy := by
  have hfp : optBellmanOp counterexampleTrans counterexampleCost counterexampleAlpha
      (fun _ ↦ 0) = (fun _ ↦ 0) := by
    ext z
    rw [optBellmanOp_apply]
    simp_rw [sum_counterexampleTrans_mul]
    rw [univ_inf'_bool]
    fin_cases z <;>
      norm_num [counterexampleCost, counterexampleNext, counterexampleAlpha]
  have hopt := (eq_optCost_of_fixedPt isTransitionProb_counterexampleTrans
    counterexampleCost counterexampleAlpha_nonneg counterexampleAlpha_lt_one hfp).symm
  refine ⟨hopt, ?_⟩
  rw [isOptimalPolicy_iff, hopt]
  exact funext counterexample_optPolicy_cost

/-- Exact cost vector of the suboptimal policy $\overline{\mu}$:
$J_{\overline{\mu}}(0) = 100/19$, $J_{\overline{\mu}}(1) = 90/19$, $J_{\overline{\mu}}(2) = 100$. -/
theorem counterexample_subopt_cost :
    policyCost counterexampleTrans counterexampleCost counterexampleAlpha
        counterexampleSuboptPolicy 0 = 100 / 19 ∧
      policyCost counterexampleTrans counterexampleCost counterexampleAlpha
        counterexampleSuboptPolicy 1 = 90 / 19 ∧
      policyCost counterexampleTrans counterexampleCost counterexampleAlpha
        counterexampleSuboptPolicy 2 = 100 := by
  let Jbar : Fin 3 → ℝ := fun z ↦ match z with
    | 0 => 100 / 19
    | 1 => 90 / 19
    | 2 => 100
  have hfp : policyBellmanOp counterexampleTrans counterexampleCost counterexampleAlpha
      counterexampleSuboptPolicy Jbar = Jbar := by
    ext z
    rw [policyBellmanOp_apply, sum_counterexampleTrans_mul]
    fin_cases z <;>
      norm_num [counterexampleSuboptPolicy, counterexampleCost, counterexampleNext,
        counterexampleAlpha, Jbar]
  have heq := (eq_policyCost_of_fixedPt isTransitionProb_counterexampleTrans
    counterexampleCost counterexampleAlpha_nonneg counterexampleAlpha_lt_one
    counterexampleSuboptPolicy hfp).symm
  refine ⟨congr_fun heq 0, congr_fun heq 1, congr_fun heq 2⟩

/-- The policy $\overline{\mu}$ is strictly suboptimal at every state. -/
theorem counterexample_strictly_suboptimal (x : Fin 3) :
    optCost counterexampleTrans counterexampleCost counterexampleAlpha x <
      policyCost counterexampleTrans counterexampleCost counterexampleAlpha
        counterexampleSuboptPolicy x := by
  rw [counterexample_optCost_eq_zero.1]
  obtain ⟨hc0, hc1, hc2⟩ := counterexample_subopt_cost
  fin_cases x
  · change 0 < policyCost _ _ _ _ 0; rw [hc0]; norm_num
  · change 0 < policyCost _ _ _ _ 1; rw [hc1]; norm_num
  · change 0 < policyCost _ _ _ _ 2; rw [hc2]; norm_num

/-- Invariant locally optimal subset $\overline{X} = \{0, 1\}$ (paper states $\{1, 2\}$). -/
def counterexampleInvariantSet : Set (Fin 3) := {0, 1}

/-- The suboptimal policy $\overline{\mu}$ is locally optimal over $\overline{X} = \{0, 1\}$, and
$\overline{X}$ is invariant under $\overline{\mu}$. -/
theorem counterexample_locally_optimal_and_invariant :
    IsLocallyOptimalOver counterexampleTrans counterexampleCost counterexampleAlpha
        counterexampleInvariantSet counterexampleSuboptPolicy ∧
      IsInvariantSet counterexampleTrans counterexampleInvariantSet counterexampleSuboptPolicy := by
  obtain ⟨hc0, hc1, hc2⟩ := counterexample_subopt_cost
  constructor
  · rw [isLocallyOptimalOver_iff_bellman isTransitionProb_counterexampleTrans
      counterexampleCost counterexampleAlpha_nonneg counterexampleAlpha_lt_one]
    intro x hx
    rw [policyBellmanOp_policyCost isTransitionProb_counterexampleTrans
      counterexampleCost counterexampleAlpha_nonneg counterexampleAlpha_lt_one,
      optBellmanOp_apply]
    simp_rw [sum_counterexampleTrans_mul]
    rw [univ_inf'_bool]
    rcases hx with rfl | hx
    · dsimp only [counterexampleCost, counterexampleNext]
      rw [hc0, hc1, hc2]
      norm_num [counterexampleAlpha]
    · simp only [Set.mem_singleton_iff] at hx
      subst hx
      dsimp only [counterexampleCost, counterexampleNext]
      rw [hc0, hc1, hc2]
      norm_num [counterexampleAlpha]
  · intro x hx y hy
    rcases hx with rfl | hx
    · have hy2 : y = 2 := by fin_cases y <;> simp_all [counterexampleInvariantSet]
      subst hy2
      norm_num [counterexampleTrans, counterexampleSuboptPolicy, counterexampleNext]
    · simp only [Set.mem_singleton_iff] at hx
      subst hx
      have hy2 : y = 2 := by fin_cases y <;> simp_all [counterexampleInvariantSet]
      subst hy2
      norm_num [counterexampleTrans, counterexampleSuboptPolicy, counterexampleNext]

/-- Deterministic oscillating state trajectory $0, 1, 0, 1, \ldots$ starting at state $0$ under
$\overline{\mu}$. -/
def counterexampleOscSeq (k : ℕ) : Fin 3 :=
  if k % 2 = 0 then 0 else 1

/-- Starting from $(0, \overline{\mu})$, the oscillating trajectory with constant policy
$\overline{\mu}$ satisfies the transition dynamics, the on-line PI update rule
`IsOnlinePISequence`, and has infinitely visited set $\overline{X} = \{0, 1\}$. -/
theorem counterexample_onlinePI_oscillates :
    counterexampleOscSeq 0 = 0 ∧
      (∀ k : ℕ,
        counterexampleTrans (counterexampleOscSeq k)
          (counterexampleSuboptPolicy (counterexampleOscSeq k))
          (counterexampleOscSeq (k + 1)) = 1) ∧
      IsOnlinePISequence counterexampleTrans counterexampleCost counterexampleAlpha
        counterexampleOscSeq (fun _ ↦ counterexampleSuboptPolicy) ∧
      infVisited counterexampleOscSeq = counterexampleInvariantSet := by
  obtain ⟨hc0, hc1, hc2⟩ := counterexample_subopt_cost
  refine ⟨by simp [counterexampleOscSeq], ?_, ?_, ?_⟩
  · intro k
    simp only [counterexampleOscSeq, counterexampleSuboptPolicy, counterexampleTrans]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1, counterexampleNext]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1, counterexampleNext]
  · intro k
    refine ⟨fun _ _ ↦ rfl, ?_⟩
    have hnot_lt : ¬ (Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ qFactor counterexampleTrans counterexampleCost counterexampleAlpha
          counterexampleSuboptPolicy (counterexampleOscSeq k) u) <
        policyCost counterexampleTrans counterexampleCost counterexampleAlpha
          counterexampleSuboptPolicy (counterexampleOscSeq k)) := by
      rw [not_lt]
      simp_rw [qFactor_apply, sum_counterexampleTrans_mul]
      rw [univ_inf'_bool]
      by_cases hk : k % 2 = 0
      · simp only [counterexampleOscSeq, hk, ↓reduceIte, counterexampleCost, counterexampleNext]
        rw [hc0, hc1, hc2]
        norm_num [counterexampleAlpha]
      · simp only [counterexampleOscSeq, hk, ↓reduceIte, counterexampleCost, counterexampleNext]
        rw [hc0, hc1, hc2]
        norm_num [counterexampleAlpha]
    simp only [hnot_lt, ↓reduceIte]
  · ext x
    rw [mem_infVisited_iff]
    fin_cases x
    · change {k : ℕ | counterexampleOscSeq k = 0}.Infinite ↔
          (0 : Fin 3) ∈ counterexampleInvariantSet
      have hmem : (0 : Fin 3) ∈ counterexampleInvariantSet := by
        simp [counterexampleInvariantSet]
      rw [iff_true_intro hmem, iff_true]
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n)
        (fun a b hab ↦ by dsimp only at hab; omega) (fun n ↦ ?_)
      simp [counterexampleOscSeq]
    · change {k : ℕ | counterexampleOscSeq k = 1}.Infinite ↔
          (1 : Fin 3) ∈ counterexampleInvariantSet
      have hmem : (1 : Fin 3) ∈ counterexampleInvariantSet := by
        simp [counterexampleInvariantSet]
      rw [iff_true_intro hmem, iff_true]
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n + 1)
        (fun a b hab ↦ by dsimp only at hab; omega) (fun n ↦ ?_)
      simp [counterexampleOscSeq]
    · change {k : ℕ | counterexampleOscSeq k = 2}.Infinite ↔
          (2 : Fin 3) ∈ counterexampleInvariantSet
      have hnmem : (2 : Fin 3) ∉ counterexampleInvariantSet := by
        simp [counterexampleInvariantSet]
      rw [iff_false_intro hnmem, iff_false, Set.not_infinite]
      have hsub : {k : ℕ | counterexampleOscSeq k = (2 : Fin 3)} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        by_cases hk : k % 2 = 0
        · simp [counterexampleOscSeq, hk]
        · simp [counterexampleOscSeq, hk]
      rw [hsub]
      exact Set.finite_empty

end Counterexample

section ExplorationDeterministic

variable {X : Type*} {U : X → Type*} [Fintype X] [DecidableEq X]
  [∀ x, Fintype (U x)] [∀ x, Nonempty (U x)]

/-- Single-step Q-factor policy improvement condition at state $s$:
if $\min_{u \in U(s)} Q_\mu(s, u) < J_\mu(s)$ then $Q_\mu(s, u') < J_\mu(s)$,
otherwise $u' = \mu(s)$. -/
def IsImprovedControlAt (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) (s : X) (u' : U s) : Prop :=
  if Finset.univ.inf' Finset.univ_nonempty (fun u ↦ qFactor p g α μ s u) <
      policyCost p g α μ s
  then qFactor p g α μ s u' < policyCost p g α μ s
  else u' = μ s

/-- Every state $s$ admits a control $u' \in U(s)$ satisfying `IsImprovedControlAt`. -/
lemma exists_isImprovedControlAt (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) (s : X) :
    ∃ u' : U s, IsImprovedControlAt p g α μ s u' := by
  by_cases hlt : Finset.univ.inf' Finset.univ_nonempty (fun u ↦ qFactor p g α μ s u) <
      policyCost p g α μ s
  · obtain ⟨u₀, _, hu₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u ↦ qFactor p g α μ s u)
    exact ⟨u₀, by simp only [IsImprovedControlAt, hlt, ↓reduceIte, ← hu₀]⟩
  · exact ⟨μ s, by simp only [IsImprovedControlAt, hlt, ↓reduceIte]⟩

/-- Exploration-augmented on-line policy iteration update rule at state pair $(x, \overline{x})$:
$\mu'$ agrees with $\mu$ outside $\{x, \overline{x}\}$ and performs strict Q-factor improvement
(when possible, else retains $\mu$) at both $x$ and $\overline{x}$ (Subsection 2.3). -/
def IsExplorationPIUpdate (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (x xbar : X) (μ μ' : (x : X) → U x) : Prop :=
  (∀ y : X, y ≠ x → y ≠ xbar → μ' y = μ y) ∧
    IsImprovedControlAt p g α μ x (μ' x) ∧
    IsImprovedControlAt p g α μ xbar (μ' xbar)

/-- Every `(x, xbar, μ)` admits an updated policy `μ'` satisfying `IsExplorationPIUpdate`. -/
theorem IsExplorationPIUpdate.exists_next
    (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (x xbar : X) (μ : (x : X) → U x) :
    ∃ μ' : (x : X) → U x, IsExplorationPIUpdate p g α x xbar μ μ' := by
  obtain ⟨u₁, hu₁⟩ := exists_isImprovedControlAt p g α μ x
  obtain ⟨u₂, hu₂⟩ := exists_isImprovedControlAt p g α μ xbar
  by_cases heq : x = xbar
  · subst heq
    refine ⟨Function.update μ x u₁, ?_, ?_, ?_⟩
    · intro y hy _; exact Function.update_of_ne hy u₁ μ
    · simpa [Function.update_self]
    · simpa [Function.update_self]
  · let μ' := Function.update (Function.update μ x u₁) xbar u₂
    refine ⟨μ', ?_, ?_, ?_⟩
    · intro y hy1 hy2
      dsimp only [μ']
      rw [Function.update_of_ne hy2, Function.update_of_ne hy1]
    · have hμ'x : μ' x = u₁ := by
        dsimp only [μ']
        rw [Function.update_of_ne heq, Function.update_self]
      simpa [hμ'x]
    · have hμ'xbar : μ' xbar = u₂ := Function.update_self xbar u₂ (Function.update μ x u₁)
      simpa [hμ'xbar]

/-- Q-factor sequential improvement $Q_\mu(s, u') \le J_\mu(s)$ at $s \in \{x, \overline{x}\}$. -/
lemma IsImprovedControlAt.le {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {μ : (x : X) → U x} {s : X} {u' : U s} (himp : IsImprovedControlAt p g α μ s u') :
    qFactor p g α μ s u' ≤ policyCost p g α μ s := by
  dsimp only [IsImprovedControlAt] at himp
  split_ifs at himp
  · exact le_of_lt himp
  · rw [himp, qFactor_policy_self hp g hα₀ hα₁ μ s]

/-- One-step Bellman descent $T_{\mu'} J_\mu \le J_\mu$ for an exploration-augmented update. -/
lemma IsExplorationPIUpdate.policyBellmanOp_le {p : (x : X) → U x → X → ℝ}
    (hp : IsTransitionProb p) {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x xbar : X} {μ μ' : (x : X) → U x} (hupd : IsExplorationPIUpdate p g α x xbar μ μ') :
    policyBellmanOp p g α μ' (policyCost p g α μ) ≤ policyCost p g α μ := by
  intro y
  by_cases hy1 : y = x
  · subst hy1
    exact hupd.2.1.le hp hα₀ hα₁
  · by_cases hy2 : y = xbar
    · subst hy2
      exact hupd.2.2.le hp hα₀ hα₁
    · rw [policyBellmanOp_apply, hupd.1 y hy1 hy2, ← policyBellmanOp_apply,
        policyBellmanOp_policyCost hp g hα₀ hα₁ μ]

/-- An exploration-augmented on-line policy iteration trajectory $\{(x_k, \overline{x}_k,
\mu^k)\}_{k \ge 0}$. -/
def IsExplorationPISequence (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (x xbar : ℕ → X) (μ : ℕ → (x : X) → U x) : Prop :=
  ∀ k : ℕ, IsExplorationPIUpdate p g α (x k) (xbar k) (μ k) (μ (k + 1))

/-- Monotonic cost descent $J_{\mu^{k+1}}(y) \le J_{\mu^k}(y)$ under exploration-augmented PI. -/
theorem IsExplorationPISequence.policyCost_succ_le {p : (x : X) → U x → X → ℝ}
    (hp : IsTransitionProb p) {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x xbar : ℕ → X} {μ : ℕ → (x : X) → U x}
    (hseq : IsExplorationPISequence p g α x xbar μ) (k : ℕ) (y : X) :
    policyCost p g α (μ (k + 1)) y ≤ policyCost p g α (μ k) y :=
  policyCost_le_of_bellman_le hp g hα₀ hα₁ (μ (k + 1))
    ((hseq k).policyBellmanOp_le hp hα₀ hα₁) y

/-- Antitonicity $k \le m \implies J_{\mu^m} \le J_{\mu^k}$ along an exploration PI sequence. -/
theorem IsExplorationPISequence.antitone_policyCost {p : (x : X) → U x → X → ℝ}
    (hp : IsTransitionProb p) {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x xbar : ℕ → X} {μ : ℕ → (x : X) → U x}
    (hseq : IsExplorationPISequence p g α x xbar μ) :
    Antitone (fun k ↦ policyCost p g α (μ k)) :=
  antitone_nat_of_succ_le fun k y ↦ hseq.policyCost_succ_le hp hα₀ hα₁ k y

/-- Strict improvement at `s ∈ {x k, xbar k}` whenever `min_u Q_{μ^k}(s, u) < J_{μ^k}(s)`. -/
lemma IsExplorationPISequence.policyCost_succ_lt_at {p : (x : X) → U x → X → ℝ}
    (hp : IsTransitionProb p) {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x xbar : ℕ → X} {μ : ℕ → (x : X) → U x}
    (hseq : IsExplorationPISequence p g α x xbar μ) (k : ℕ) {s : X}
    (hs : s = x k ∨ s = xbar k)
    (hlt : Finset.univ.inf' Finset.univ_nonempty (fun u ↦ qFactor p g α (μ k) s u) <
      policyCost p g α (μ k) s) :
    policyCost p g α (μ (k + 1)) s < policyCost p g α (μ k) s := by
  have hbell_le := (hseq k).policyBellmanOp_le hp hα₀ hα₁
  have hcost_le : policyCost p g α (μ (k + 1)) ≤
      policyBellmanOp p g α (μ (k + 1)) (policyCost p g α (μ k)) :=
    policyCost_le_of_bellman_le hp g hα₀ hα₁ (μ (k + 1))
      (policyBellmanOp_mono hp g hα₀ (μ (k + 1)) hbell_le)
  have himp : IsImprovedControlAt p g α (μ k) s (μ (k + 1) s) := by
    rcases hs with rfl | rfl
    · exact (hseq k).2.1
    · exact (hseq k).2.2
  dsimp only [IsImprovedControlAt] at himp
  simp only [hlt, ↓reduceIte] at himp
  calc
    policyCost p g α (μ (k + 1)) s ≤
        policyBellmanOp p g α (μ (k + 1)) (policyCost p g α (μ k)) s := hcost_le s
    _ = qFactor p g α (μ k) s (μ (k + 1) s) := rfl
    _ < policyCost p g α (μ k) s := himp

/-- Finite convergence and local optimality over `infVisited x ∪ infVisited xbar` for
exploration-augmented on-line policy iteration. -/
theorem IsExplorationPISequence.finite_convergence_and_local_optimality
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x xbar : ℕ → X} {μ : ℕ → (x : X) → U x}
    (hseq : IsExplorationPISequence p g α x xbar μ) :
    ∃ k₀ : ℕ, (∀ k ≥ k₀, μ k = μ k₀) ∧
      IsLocallyOptimalOver p g α (infVisited x ∪ infVisited xbar) (μ k₀) := by
  have hanti := hseq.antitone_policyCost hp hα₀ hα₁
  have hfin : (Set.range (fun k : ℕ ↦ policyCost p g α (μ k))).Finite :=
    (Set.finite_range (policyCost p g α)).subset
      (Set.range_comp_subset_range μ (policyCost p g α))
  obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ := hfin.exists_minimal (Set.range_nonempty _)
  have hcost_const : ∀ k ≥ k₀, policyCost p g α (μ k) = policyCost p g α (μ k₀) := fun k hk ↦
    le_antisymm (hanti hk) (hk₀ ⟨k, rfl⟩ (hanti hk))
  have hno_lt : ∀ k ≥ k₀, ∀ s, (s = x k ∨ s = xbar k) →
      ¬ (Finset.univ.inf' Finset.univ_nonempty (fun u ↦ qFactor p g α (μ k) s u) <
        policyCost p g α (μ k) s) := by
    intro k hk s hs hlt
    have hlt_cost := hseq.policyCost_succ_lt_at hp hα₀ hα₁ k hs hlt
    rw [hcost_const (k + 1) (Nat.le_succ_of_le hk), hcost_const k hk] at hlt_cost
    exact lt_irrefl _ hlt_cost
  have hstep_eq : ∀ k ≥ k₀, μ (k + 1) = μ k := by
    intro k hk
    ext y
    by_cases hy1 : y = x k
    · subst hy1
      have himp := (hseq k).2.1
      dsimp only [IsImprovedControlAt] at himp
      simp only [hno_lt k hk (x k) (Or.inl rfl), ↓reduceIte] at himp
      exact himp
    · by_cases hy2 : y = xbar k
      · subst hy2
        have himp := (hseq k).2.2
        dsimp only [IsImprovedControlAt] at himp
        simp only [hno_lt k hk (xbar k) (Or.inr rfl), ↓reduceIte] at himp
        exact himp
      · exact (hseq k).1 y hy1 hy2
  have hμ_const : ∀ k ≥ k₀, μ k = μ k₀ := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, hstep_eq (k₀ + m) (Nat.le_add_right k₀ m), ih (Nat.le_add_right k₀ m)]
  refine ⟨k₀, hμ_const, ?_⟩
  rw [isLocallyOptimalOver_iff_bellman hp g hα₀ hα₁]
  intro s hs
  have hex_k : ∃ k > k₀, s = x k ∨ s = xbar k := by
    rcases hs with hs1 | hs2
    · obtain ⟨k, hxk, hk⟩ := (mem_infVisited_iff.mp hs1).exists_gt k₀
      exact ⟨k, hk, Or.inl hxk.symm⟩
    · obtain ⟨k, hxbar, hk⟩ := (mem_infVisited_iff.mp hs2).exists_gt k₀
      exact ⟨k, hk, Or.inr hxbar.symm⟩
  obtain ⟨k, hk, hsk⟩ := hex_k
  have hnot_lt := hno_lt k (le_of_lt hk) s hsk
  rw [hμ_const k (le_of_lt hk), not_lt] at hnot_lt
  apply le_antisymm
  · rw [policyBellmanOp_policyCost hp g hα₀ hα₁ (μ k₀)]
    exact hnot_lt
  · exact optBellmanOp_le_policyBellmanOp_apply p g α (μ k₀) (policyCost p g α (μ k₀)) s

/-- **Global Optimality under Infinitely Often Exploration (Subsection 2.3)**: If every state
$s \in X$ occurs infinitely often in the exploration sequence $\{\overline{x}_k\}$, then
$\{\mu^k\}$ converges finitely to a globally optimal policy $\overline{\mu}$. -/
theorem IsExplorationPISequence.finite_convergence_optimal_of_infVisited_univ
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x xbar : ℕ → X} {μ : ℕ → (x : X) → U x}
    (hseq : IsExplorationPISequence p g α x xbar μ)
    (huniv : infVisited xbar = Set.univ) :
    ∃ k₀ : ℕ, (∀ k ≥ k₀, μ k = μ k₀) ∧ IsOptimalPolicy p g α (μ k₀) := by
  obtain ⟨k₀, hconst, hloc⟩ := hseq.finite_convergence_and_local_optimality hp hα₀ hα₁
  rw [huniv, Set.union_univ, isLocallyOptimalOver_univ_iff hp g hα₀ hα₁] at hloc
  exact ⟨k₀, hconst, hloc⟩

end ExplorationDeterministic

section ExplorationProbabilistic

/-- Joint state `(x_k, xbar_k, μ^k)` of the exploration-augmented on-line PI Markov chain, where
`x_k` is the system state, `xbar_k` is the randomly chosen exploration state, and `μ^k` is the
current policy. -/
abbrev ExplorationState (X : Type*) (U : X → Type*) :=
  X × X × ((x : X) → U x)

/-- One-step transition probability for `(x, xbar, μ) ↦ (y, ybar, μ')` under transition kernel
`p`, exploration distribution `q : ExplorationState X U → X → ℝ`, and exploration policy update
`step : X → X → ((x : X) → U x) → ((x : X) → U x)`. -/
noncomputable def explorationTransProb {X : Type*} {U : X → Type*}
    (p : (x : X) → U x → X → ℝ)
    (q : ExplorationState X U → X → ℝ)
    (step : X → X → ((x : X) → U x) → ((x : X) → U x))
    (z z' : ExplorationState X U) : ℝ := by
  classical
  exact if z'.2.2 = step z.1 z.2.1 z.2.2 then
    p z.1 (z'.2.2 z.1) z'.1 * q z z'.2.1
  else 0

lemma explorationTransProb_nonneg {X : Type*} {U : X → Type*} [Fintype X]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    {q : ExplorationState X U → X → ℝ} (hq_nn : ∀ z s, 0 ≤ q z s)
    (step : X → X → ((x : X) → U x) → ((x : X) → U x)) (z z' : ExplorationState X U) :
    0 ≤ explorationTransProb p q step z z' := by
  classical
  simp only [explorationTransProb]
  split_ifs
  · exact mul_nonneg (hp.nonneg z.1 (z'.2.2 z.1) z'.1) (hq_nn z z'.2.1)
  · exact le_rfl

variable {X : Type*} {U : X → Type*} [Fintype X] [DecidableEq X] [∀ x, Fintype (U x)]

lemma sum_explorationTransProb
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    {q : ExplorationState X U → X → ℝ} (hq_sum : ∀ z, ∑ s : X, q z s = 1)
    (step : X → X → ((x : X) → U x) → ((x : X) → U x)) (z : ExplorationState X U) :
    ∑ z' : ExplorationState X U, explorationTransProb p q step z z' = 1 := by
  classical
  rw [Fintype.sum_prod_type]
  have hmid : ∀ y : X,
      ∑ p2 : X × ((x : X) → U x), explorationTransProb p q step z (y, p2) =
        p z.1 (step z.1 z.2.1 z.2.2 z.1) y := by
    intro y
    rw [Fintype.sum_prod_type]
    have hinner : ∀ ybar : X,
        ∑ μ' : (x : X) → U x, explorationTransProb p q step z (y, ybar, μ') =
          p z.1 (step z.1 z.2.1 z.2.2 z.1) y * q z ybar := by
      intro ybar
      simp only [explorationTransProb]
      rw [Finset.sum_ite_eq' Finset.univ (step z.1 z.2.1 z.2.2)]
      simp
    simp_rw [hinner, ← Finset.mul_sum, hq_sum z, mul_one]
  simp_rw [hmid]
  exact hp.sum_eq_one z.1 (step z.1 z.2.1 z.2.2 z.1)

section ExplorationKernelAndLaw

variable [MeasurableSpace (ExplorationState X U)] [DiscreteMeasurableSpace (ExplorationState X U)]

private lemma finset_sum_measure_apply_expl {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (f : α → Measure β) (A : Set β) :
    (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, Finset.sum_insert ha, ih]

/-- Markov transition kernel on `ExplorationState X U`. -/
noncomputable def explorationPIKernel
    (p : (x : X) → U x → X → ℝ)
    (q : ExplorationState X U → X → ℝ)
    (step : X → X → ((x : X) → U x) → ((x : X) → U x)) :
    Kernel (ExplorationState X U) (ExplorationState X U) where
  toFun z := ∑ z' : ExplorationState X U,
    ENNReal.ofReal (explorationTransProb p q step z z') • Measure.dirac z'
  measurable' := Measurable.of_discrete

lemma isMarkovKernel_explorationPIKernel
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    {q : ExplorationState X U → X → ℝ} (hq_nn : ∀ z s, 0 ≤ q z s)
    (hq_sum : ∀ z, ∑ s : X, q z s = 1)
    (step : X → X → ((x : X) → U x) → ((x : X) → U x)) :
    IsMarkovKernel (explorationPIKernel p q step) :=
  ⟨fun z ↦ ⟨by
    simp only [explorationPIKernel, Kernel.coe_mk, finset_sum_measure_apply_expl, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg
        (fun z' _ ↦ explorationTransProb_nonneg hp hq_nn step z z'),
      sum_explorationTransProb hp hq_sum step, ENNReal.ofReal_one]⟩⟩

lemma explorationPIKernel_apply_singleton
    (p : (x : X) → U x → X → ℝ)
    (q : ExplorationState X U → X → ℝ)
    (step : X → X → ((x : X) → U x) → ((x : X) → U x))
    (z z' : ExplorationState X U) :
    explorationPIKernel p q step z {z'} =
      ENNReal.ofReal (explorationTransProb p q step z z') := by
  simp only [explorationPIKernel, Kernel.coe_mk, finset_sum_measure_apply_expl, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton z'), smul_eq_mul]
  rw [Finset.sum_eq_single z']
  · simp
  · intro w _ hw
    simp [hw]
  · intro h
    exact absurd (Finset.mem_univ z') h

/-- Canonical probability law on exploration-augmented on-line PI trajectories
`ℕ → X × X × (∀ x, U x)` starting from `(x₀, xbar₀, μ0)`. -/
noncomputable def explorationPILaw
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    {q : ExplorationState X U → X → ℝ} (hq_nn : ∀ z s, 0 ≤ q z s)
    (hq_sum : ∀ z, ∑ s : X, q z s = 1)
    (step : X → X → ((x : X) → U x) → ((x : X) → U x))
    (x₀ xbar₀ : X) (μ0 : (x : X) → U x) :
    Measure (ℕ → ExplorationState X U) :=
  have := isMarkovKernel_explorationPIKernel hp hq_nn hq_sum step
  markovChainLaw (Measure.dirac (x₀, xbar₀, μ0)) (explorationPIKernel p q step)

private lemma ae_isExplorationPISequence
    [∀ x, Nonempty (U x)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) (α : ℝ)
    {q : ExplorationState X U → X → ℝ} (hq_nn : ∀ z s, 0 ≤ q z s)
    (hq_sum : ∀ z, ∑ s : X, q z s = 1)
    {step : X → X → ((x : X) → U x) → ((x : X) → U x)}
    (hstep : ∀ x xbar μ, IsExplorationPIUpdate p g α x xbar μ (step x xbar μ))
    (x₀ xbar₀ : X) (μ0 : (x : X) → U x) :
    ∀ᵐ ω ∂(explorationPILaw hp hq_nn hq_sum step x₀ xbar₀ μ0),
      IsExplorationPISequence p g α (fun k ↦ (ω k).1) (fun k ↦ (ω k).2.1)
        (fun k ↦ (ω k).2.2) := by
  classical
  have := isMarkovKernel_explorationPIKernel hp hq_nn hq_sum step
  change ∀ᵐ ω ∂(explorationPILaw hp hq_nn hq_sum step x₀ xbar₀ μ0),
    ∀ k : ℕ, IsExplorationPIUpdate p g α (ω k).1 (ω k).2.1 (ω k).2.2 (ω (k + 1)).2.2
  rw [ae_all_iff]
  intro k
  have hsingle : ∀ z z' : ExplorationState X U, z'.2.2 ≠ step z.1 z.2.1 z.2.2 →
      (explorationPILaw hp hq_nn hq_sum step x₀ xbar₀ μ0)
        {ω | ω k = z ∧ ω (k + 1) = z'} = 0 := by
    intro z z' hne
    have hsub : {ω : ℕ → ExplorationState X U | ω k = z ∧ ω (k + 1) = z'} ⊆
        (fun ω ↦ (ω k, ω (k + 1))) ⁻¹' ({z} ×ˢ {z'}) := fun _ h ↦ by simp [h.1, h.2]
    refine measure_mono_null hsub ?_
    have hmap : Measure.map (fun ω : ℕ → ExplorationState X U ↦ (ω k, ω (k + 1)))
        (explorationPILaw hp hq_nn hq_sum step x₀ xbar₀ μ0) ({z} ×ˢ {z'}) = 0 := by
      rw [explorationPILaw, markovChainLaw_map_pair_succ,
        Measure.compProd_apply (measurableSet_singleton z |>.prod (measurableSet_singleton z'))]
      have hzero : ∀ a : ExplorationState X U,
          (explorationPIKernel p q step a) (Prod.mk a ⁻¹' ({z} ×ˢ {z'})) = 0 := by
        intro a
        by_cases ha : a = z
        · subst ha
          have hset : Prod.mk a ⁻¹' ({a} ×ˢ {z'}) = {z'} := by ext b; simp
          rw [hset, explorationPIKernel_apply_singleton]
          simp only [explorationTransProb, hne, ↓reduceIte, ENNReal.ofReal_zero]
        · have hset : Prod.mk a ⁻¹' ({z} ×ˢ {z'}) = ∅ := by ext b; simp [ha]
          rw [hset, measure_empty]
      rw [lintegral_congr hzero, lintegral_zero]
    rw [← Measure.map_apply
      (Measurable.prodMk (measurable_pi_apply k) (measurable_pi_apply (k + 1)))
      ((measurableSet_singleton z).prod (measurableSet_singleton z')), hmap]
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_)
    (measure_iUnion_null fun z ↦ measure_iUnion_null fun z' ↦
      measure_iUnion_null fun hne ↦ hsingle z z' hne)
  simp only [Set.mem_ofPred_eq] at hω
  refine Set.mem_iUnion.mpr ⟨ω k, Set.mem_iUnion.mpr ⟨ω (k + 1), ?_⟩⟩
  have hne : (ω (k + 1)).2.2 ≠ step (ω k).1 (ω k).2.1 (ω k).2.2 := fun heq ↦
    hω (heq ▸ hstep (ω k).1 (ω k).2.1 (ω k).2.2)
  exact Set.mem_iUnion.mpr ⟨hne, rfl, rfl⟩

private lemma measure_avoidsExploration_le
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    {q : ExplorationState X U → X → ℝ} (hq_nn : ∀ z s, 0 ≤ q z s)
    (hq_sum : ∀ z, ∑ s : X, q z s = 1)
    {δ : ℝ} (hδ₁ : δ ≤ 1) (hq_lb : ∀ z s, δ ≤ q z s)
    (step : X → X → ((x : X) → U x) → ((x : X) → U x))
    (ν : Measure (ExplorationState X U)) [IsProbabilityMeasure ν]
    (K : ℕ) (s : X) :
    ∀ M : ℕ,
      (have := isMarkovKernel_explorationPIKernel hp hq_nn hq_sum step
       markovChainLaw ν (explorationPIKernel p q step))
        {ω | ∀ k : ℕ, K ≤ k → k < K + M → (ω (k + 1)).2.1 ≠ s} ≤
        ENNReal.ofReal ((1 - δ) ^ M) := by
  classical
  have := isMarkovKernel_explorationPIKernel hp hq_nn hq_sum step
  let law := markovChainLaw ν (explorationPIKernel p q step)
  intro M
  induction M with
  | zero =>
    simp only [pow_zero, ENNReal.ofReal_one]
    exact prob_le_one
  | succ M ih =>
    let j := K + M
    let pref (ω : ℕ → ExplorationState X U) (i : Fin (j + 1)) : ExplorationState X U := ω i.1
    let S_A : Set (Fin (j + 1) → ExplorationState X U) :=
      {w | ∀ k : Fin j, K ≤ (k : ℕ) → (k : ℕ) < j → (w k.succ).2.1 ≠ s}
    let C : Set (ExplorationState X U) := {z | z.2.1 ≠ s}
    let E : Set (ℕ → ExplorationState X U) :=
      {ω | ∀ k : ℕ, K ≤ k → k < K + (M + 1) → (ω (k + 1)).2.1 ≠ s}
    let A : Set (ℕ → ExplorationState X U) :=
      {ω | ∀ k : ℕ, K ≤ k → k < K + M → (ω (k + 1)).2.1 ≠ s}
    have hE_sub : E ⊆ (fun ω ↦ (pref ω, ω (j + 1))) ⁻¹' (S_A ×ˢ C) := by
      intro ω hω
      simp only [E, S_A, C, pref, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq] at hω ⊢
      exact ⟨fun k hk _ ↦ hω (k : ℕ) hk (Nat.lt_trans k.isLt (Nat.lt_succ_self j)),
        hω j (Nat.le_add_right K M) (Nat.lt_succ_self j)⟩
    have hSA_eq : pref ⁻¹' S_A = A := by
      ext ω
      simp only [S_A, A, pref, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h k hk1 hk2
        exact h ⟨k, hk2⟩ hk1 hk2
      · intro h k hk1 _
        exact h (k : ℕ) hk1 k.isLt
    have hpref_meas : Measurable pref :=
      Measurable.of_eval fun i : Fin (j + 1) ↦ measurable_pi_apply i.1
    have hSA_meas : MeasurableSet S_A := MeasurableSet.of_discrete
    have hC_meas : MeasurableSet C := MeasurableSet.of_discrete
    have hbound : ∀ w : Fin (j + 1) → ExplorationState X U,
        (explorationPIKernel p q step).comap
          (fun w : Fin (j + 1) → ExplorationState X U ↦ w (Fin.last j)) (by fun_prop) w C ≤
          ENNReal.ofReal (1 - δ) := by
      intro w
      rw [Kernel.comap_apply]
      let z := w (Fin.last j)
      simp only [explorationPIKernel, Kernel.coe_mk, finset_sum_measure_apply_expl, smul_apply,
        Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      change (∑ z' : ExplorationState X U,
        if z' ∈ C then ENNReal.ofReal (explorationTransProb p q step z z') else 0) ≤
        ENNReal.ofReal (1 - δ)
      rw [Fintype.sum_prod_type]
      have h1 : ∀ y : X,
          ∑ p2 : X × ((x : X) → U x),
            (if (y, p2) ∈ C then ENNReal.ofReal (explorationTransProb p q step z (y, p2))
            else 0) =
            ENNReal.ofReal (p z.1 (step z.1 z.2.1 z.2.2 z.1) y) *
              (∑ ybar ∈ Finset.univ.erase s, ENNReal.ofReal (q z ybar)) := by
        intro y
        rw [Fintype.sum_prod_type]
        have hinner : ∀ ybar : X,
            ∑ μ' : (x : X) → U x,
              (if (y, ybar, μ') ∈ C then
                ENNReal.ofReal (explorationTransProb p q step z (y, ybar, μ'))
              else 0) =
              if ybar ≠ s then
                ENNReal.ofReal (p z.1 (step z.1 z.2.1 z.2.2 z.1) y) * ENNReal.ofReal (q z ybar)
              else 0 := by
          intro ybar
          by_cases hybar : ybar ≠ s
          · have hmem : ∀ μ' : (x : X) → U x, (y, ybar, μ') ∈ C := fun _ ↦ hybar
            simp only [hmem, ↓reduceIte, explorationTransProb]
            rw [Finset.sum_eq_single (step z.1 z.2.1 z.2.2)]
            · simp [hybar, ENNReal.ofReal_mul (hp.nonneg z.1 (step z.1 z.2.1 z.2.2 z.1) y)]
            · intro μ' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hnmem : ∀ μ' : (x : X) → U x, (y, ybar, μ') ∉ C := fun _ ↦ hybar
            simp [hnmem, hybar]
        simp_rw [hinner, ← Finset.sum_filter]
        have hfilter : Finset.univ.filter (fun ybar : X ↦ ybar ≠ s) = Finset.univ.erase s := by
          ext ybar; simp [ne_comm]
        rw [hfilter, Finset.mul_sum]
      simp_rw [h1, ← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hp.nonneg z.1 (step z.1 z.2.1 z.2.2 z.1) y),
        hp.sum_eq_one, ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_sum_of_nonneg (fun ybar _ ↦ hq_nn z ybar)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hadd := Finset.add_sum_erase Finset.univ (fun ybar ↦ q z ybar) (Finset.mem_univ s)
      rw [hq_sum z] at hadd
      linarith [hq_lb z s]
    have h1sub : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
    calc
      law E ≤ law ((fun ω ↦ (pref ω, ω (j + 1))) ⁻¹' (S_A ×ˢ C)) := measure_mono hE_sub
      _ = (law.map (fun ω ↦ (pref ω, ω (j + 1)))) (S_A ×ˢ C) :=
          (Measure.map_apply (Measurable.prodMk hpref_meas (measurable_pi_apply (j + 1)))
            (hSA_meas.prod hC_meas)).symm
      _ = ∫⁻ w in S_A,
            ((explorationPIKernel p q step).comap
              (fun w : Fin (j + 1) → ExplorationState X U ↦ w (Fin.last j)) (by fun_prop) w C)
            ∂(law.map pref) := by
          rw [markovChainLaw_map_prefix_succ_eq_compProd (ν := ν)
            (κ := explorationPIKernel p q step) j,
            Measure.compProd_apply_prod hSA_meas hC_meas]
      _ ≤ ∫⁻ _ in S_A, ENNReal.ofReal (1 - δ) ∂(law.map pref) :=
          setLIntegral_mono' hSA_meas fun w _ ↦ hbound w
      _ = (law.map pref) S_A * ENNReal.ofReal (1 - δ) := by
          rw [setLIntegral_const, mul_comm]
      _ = law A * ENNReal.ofReal (1 - δ) := by
          rw [Measure.map_apply hpref_meas hSA_meas, hSA_eq]
      _ ≤ ENNReal.ofReal ((1 - δ) ^ M) * ENNReal.ofReal (1 - δ) :=
          mul_le_mul_of_nonneg_right ih zero_le
      _ = ENNReal.ofReal ((1 - δ) ^ (M + 1)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg h1sub M), pow_succ]

/-- **Probabilistic Global Optimality under Exploration-Augmented On-Line PI (Subsection 2.3)**:
If the exploration mechanism selects every state $s \in X$ with probability at least $\delta > 0$,
then almost surely under `explorationPILaw`, every state is explored infinitely often and the
policy sequence $\{\mu^k\}$ converges finitely to a globally optimal policy $\overline{\mu}$. -/
theorem ae_exploration_finite_convergence_optimal
    [∀ x, Nonempty (U x)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {q : ExplorationState X U → X → ℝ} (hq_nn : ∀ z s, 0 ≤ q z s)
    (hq_sum : ∀ z, ∑ s : X, q z s = 1)
    {δ : ℝ} (hδ₀ : 0 < δ) (hq_lb : ∀ z s, δ ≤ q z s)
    {step : X → X → ((x : X) → U x) → ((x : X) → U x)}
    (hstep : ∀ x xbar μ, IsExplorationPIUpdate p g α x xbar μ (step x xbar μ))
    (x₀ xbar₀ : X) (μ0 : (x : X) → U x) :
    ∀ᵐ ω ∂(explorationPILaw hp hq_nn hq_sum step x₀ xbar₀ μ0),
      ∃ k₀ : ℕ, (∀ k ≥ k₀, (ω k).2.2 = (ω k₀).2.2) ∧
        IsOptimalPolicy p g α (ω k₀).2.2 := by
  classical
  have := isMarkovKernel_explorationPIKernel hp hq_nn hq_sum step
  have hae_seq := ae_isExplorationPISequence hp g α hq_nn hq_sum hstep x₀ xbar₀ μ0
  have hae_inf : ∀ᵐ ω ∂(explorationPILaw hp hq_nn hq_sum step x₀ xbar₀ μ0),
      infVisited (fun k ↦ (ω k).2.1) = Set.univ := by
    have hae_all : ∀ᵐ ω ∂(explorationPILaw hp hq_nn hq_sum step x₀ xbar₀ μ0),
        ∀ (K : ℕ) (s : X), ∃ k ≥ K, (ω (k + 1)).2.1 = s := by
      rw [ae_all_iff]; intro K
      rw [ae_all_iff]; intro s
      rw [ae_iff]
      let bad : Set (ℕ → ExplorationState X U) :=
        {ω | ∀ k ≥ K, (ω (k + 1)).2.1 ≠ s}
      have hbad_null : (explorationPILaw hp hq_nn hq_sum step x₀ xbar₀ μ0) bad = 0 := by
        have hle1 : q (x₀, xbar₀, μ0) s ≤ 1 := by
          rw [← hq_sum (x₀, xbar₀, μ0)]
          exact Finset.single_le_sum (fun r _ ↦ hq_nn _ r) (Finset.mem_univ s)
        have hδ₁ : δ ≤ 1 := (hq_lb (x₀, xbar₀, μ0) s).trans hle1
        have h1sub_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
        have htend : Tendsto (fun M : ℕ ↦ ENNReal.ofReal ((1 - δ) ^ M)) atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          exact ENNReal.continuous_ofReal.tendsto 0 |>.comp
            (tendsto_pow_atTop_nhds_zero_of_lt_one h1sub_nn (by linarith))
        refine le_antisymm (ge_of_tendsto' htend fun M ↦ ?_) zero_le
        have hsub_M : bad ⊆ {ω | ∀ k : ℕ, K ≤ k → k < K + M → (ω (k + 1)).2.1 ≠ s} := by
          intro ω hω k hk _
          exact hω k hk
        exact (measure_mono hsub_M).trans
          (measure_avoidsExploration_le hp hq_nn hq_sum hδ₁ hq_lb step _ K s M)
      convert hbad_null using 2
      ext ω
      simp [bad]
    filter_upwards [hae_all] with ω hω
    ext s
    simp only [Set.mem_univ, iff_true, mem_infVisited_iff]
    refine Set.infinite_of_not_bddAbove fun hbdd ↦ ?_
    obtain ⟨K, hK⟩ := hbdd
    obtain ⟨k, hk, hks⟩ := hω K s
    have hle := hK hks
    omega
  filter_upwards [hae_seq, hae_inf] with ω hseq huniv
  exact hseq.finite_convergence_optimal_of_infVisited_univ hp hα₀ hα₁ huniv

end ExplorationKernelAndLaw

end ExplorationProbabilistic

end Papers.arxiv_2106_00746
