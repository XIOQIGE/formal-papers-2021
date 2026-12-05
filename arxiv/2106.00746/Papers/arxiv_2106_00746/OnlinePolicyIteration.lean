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

public import Papers.arxiv_2106_00746.BellmanOperators
public import TauCeti.Probability.Process.MarkovChain

/-!
# On-Line Policy Iteration: Monotone Cost Improvement and Local Optimality Convergence

This module formalizes Section 2 (through Subsection 2.1) of Dimitri Bertsekas, *On-Line Policy
Iteration for Infinite Horizon Dynamic Programming* (`arXiv:2106.00746v1`):

1. **Q-factors and on-line policy updates**: Q-factor function $Q_\mu(x, u)$ (Equation 2.1) and
   the sequential/strict policy improvement update rule at the current state $x_k$ (Equations
   2.2–2.3).
2. **Monotonic cost improvement (Proposition 2.1)**: $J_{\mu^{k+1}}(x) \le J_{\mu^k}(x)$ for all
   states $x$ and stages $k$, with strict improvement $J_{\mu^{k+1}}(x_k) < J_{\mu^k}(x_k)$
   whenever $\min_{u \in U(x_k)} Q_{\mu^k}(x_k, u) < J_{\mu^k}(x_k)$.
3. **Local optimality over a state subset (Definition 2.1 & Equation 2.5)**: equivalence between
   optimality on the restricted control problem over $S \subseteq X$ and the Bellman condition
   $(T_\mu J_\mu)(x) = (T J_\mu)(x)$ for all $x \in S$.
4. **Finite convergence, local optimality, and invariance (Proposition 2.2)**: finite
   convergence of $\{\mu^k\}$ to a limiting policy $\overline{\mu}$, local optimality of
   $\overline{\mu}$ over the infinitely visited state set $\overline{X}$, almost-sure invariance
   of $\overline{X}$ under $\overline{\mu}$ along the canonical Markov chain trajectory law, and
   global optimality when no policy admits a proper invariant subset.

## Main declarations

* `Papers.arxiv_2106_00746.qFactor`: Q-factor $Q_\mu(x, u)$ (Equation 2.1).
* `Papers.arxiv_2106_00746.IsOnlinePIUpdate`, `Papers.arxiv_2106_00746.IsOnlinePISequence`:
  on-line single-state policy improvement update rule and trajectories (Equations 2.2–2.3).
* `Papers.arxiv_2106_00746.IsOnlinePISequence.policyCost_succ_le`,
  `Papers.arxiv_2106_00746.IsOnlinePISequence.policyCost_succ_lt`: Proposition 2.1.
* `Papers.arxiv_2106_00746.IsLocallyOptimalOver`,
  `Papers.arxiv_2106_00746.isLocallyOptimalOver_iff_bellman`: Definition 2.1 and Equation 2.5.
* `Papers.arxiv_2106_00746.infVisited`, `Papers.arxiv_2106_00746.IsInvariantSet`,
  `Papers.arxiv_2106_00746.IsOnlinePISequence.finite_convergence_and_local_optimality`,
  `Papers.arxiv_2106_00746.onlinePILaw`,
  `Papers.arxiv_2106_00746.ae_locally_optimal_and_invariant`: Proposition 2.2 and global
  optimality corollary.

## Source correspondence

* `Simplified_Rollout_and_Pi.tex` (`arXiv:2106.00746v1`):
  * Section 2, `\qfactork` (Eq. 2.1): `Papers.arxiv_2106_00746.qFactor`.
  * Section 2, `\seqcondsimpl`–`\strictcondsimpl` (Eqs. 2.2–2.3):
    `Papers.arxiv_2106_00746.IsOnlinePIUpdate`,
    `Papers.arxiv_2106_00746.IsOnlinePISequence`.
  * Section 2, Proposition 2.1 (`\propone`):
    `Papers.arxiv_2106_00746.IsOnlinePISequence.policyCost_succ_le`,
    `Papers.arxiv_2106_00746.IsOnlinePISequence.policyCost_succ_lt`.
  * Section 2.1, Definition 2.1 & `\localoptimality` (Eq. 2.5):
    `Papers.arxiv_2106_00746.IsLocallyOptimalOver`,
    `Papers.arxiv_2106_00746.isLocallyOptimalOver_iff_bellman`.
  * Section 2.1, Proposition 2.2 (`\proptwo`):
    `Papers.arxiv_2106_00746.IsOnlinePISequence.finite_convergence_and_local_optimality`,
    `Papers.arxiv_2106_00746.ae_locally_optimal_and_invariant`,
    `Papers.arxiv_2106_00746.ae_isOptimalPolicy_of_no_proper_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_00746

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Topology ENNReal NNReal

section QFactorsAndUpdates

variable {X : Type*} {U : X → Type*} [Fintype X] [DecidableEq X] [∀ x, Fintype (U x)]

/-- Policy Q-factor $Q_\mu(x, u) = \sum_{y=1}^n p_{xy}(u)(g(x, u, y) + \alpha J_\mu(y))$
(Equation 2.1). -/
noncomputable def qFactor (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) (x : X) (u : U x) : ℝ :=
  ∑ y, p x u y * (g x u y + α * policyCost p g α μ y)

/-- Unfolding lemma for `qFactor`. -/
lemma qFactor_def (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) :
    qFactor p g α μ = fun x u ↦ ∑ y, p x u y * (g x u y + α * policyCost p g α μ y) :=
  rfl

/-- Evaluation lemma for `qFactor`. -/
@[simp, grind =]
lemma qFactor_apply (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) (x : X) (u : U x) :
    qFactor p g α μ x u = ∑ y, p x u y * (g x u y + α * policyCost p g α μ y) :=
  rfl

/-- Evaluating $Q_\mu(x, \mu(x))$ recovers $J_\mu(x)$ via $T_\mu J_\mu = J_\mu$. -/
lemma qFactor_policy_self {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : (x : X) → U x) (x : X) :
    qFactor p g α μ x (μ x) = policyCost p g α μ x := by
  rw [qFactor_apply, ← policyBellmanOp_apply, policyBellmanOp_policyCost hp g hα₀ hα₁ μ]

/-- Updating $\mu$ at a single state $x_0$ gives $(T_{\mu'} J_\mu)(x_0) = Q_\mu(x_0, \mu'(x_0))$
and $(T_{\mu'} J_\mu)(y) = J_\mu(y)$ for $y \ne x_0$. -/
lemma policyBellmanOp_of_eq_outside {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {μ μ' : (x : X) → U x} {x₀ : X} (hout : ∀ y ≠ x₀, μ' y = μ y) (y : X) :
    policyBellmanOp p g α μ' (policyCost p g α μ) y =
      if y = x₀ then qFactor p g α μ x₀ (μ' x₀) else policyCost p g α μ y := by
  split_ifs with hy
  · subst hy
    rfl
  · rw [policyBellmanOp_apply, hout y hy, ← policyBellmanOp_apply,
      policyBellmanOp_policyCost hp g hα₀ hα₁ μ]

variable [∀ x, Nonempty (U x)]

/-- Minimum Q-factor $\min_{u \in U(x)} Q_\mu(x, u)$ equals $(T J_\mu)(x)$. -/
lemma inf'_qFactor_eq_optBellmanOp (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) (x : X) :
    Finset.univ.inf' Finset.univ_nonempty (fun u ↦ qFactor p g α μ x u) =
      optBellmanOp p g α (policyCost p g α μ) x :=
  rfl

/-- Single-step on-line policy iteration update rule at state $x$: $\mu'$ agrees with $\mu$ off
$x$, selects a control $\mu'(x)$ with $Q_\mu(x, \mu'(x)) < J_\mu(x)$ whenever
$\min_{u \in U(x)} Q_\mu(x, u) < J_\mu(x)$, and keeps $\mu'(x) = \mu(x)$ otherwise
(Equations 2.2–2.3). -/
def IsOnlinePIUpdate (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (x : X) (μ μ' : (x : X) → U x) : Prop :=
  (∀ y ≠ x, μ' y = μ y) ∧
    if Finset.univ.inf' Finset.univ_nonempty (fun u ↦ qFactor p g α μ x u) <
        policyCost p g α μ x
    then qFactor p g α μ x (μ' x) < policyCost p g α μ x
    else μ' x = μ x

/-- Every state-policy pair $(x, \mu)$ admits a successor policy $\mu'$ satisfying
`IsOnlinePIUpdate`. -/
theorem IsOnlinePIUpdate.exists_next
    (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (x : X) (μ : (x : X) → U x) :
    ∃ μ' : (x : X) → U x, IsOnlinePIUpdate p g α x μ μ' := by
  by_cases hlt : Finset.univ.inf' Finset.univ_nonempty (fun u ↦ qFactor p g α μ x u) <
      policyCost p g α μ x
  · obtain ⟨u₀, _, hu₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u ↦ qFactor p g α μ x u)
    refine ⟨Function.update μ x u₀, ?_, ?_⟩
    · intro y hy
      exact Function.update_of_ne hy u₀ μ
    · simp only [hlt, ↓reduceIte, Function.update_self, ← hu₀]
  · refine ⟨μ, fun _ _ ↦ rfl, ?_⟩
    simp only [hlt, ↓reduceIte]

/-- Sequential improvement inequality $Q_\mu(x, \mu'(x)) \le J_\mu(x)$ (Equation 2.2). -/
lemma IsOnlinePIUpdate.seq_improvement {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x : X} {μ μ' : (x : X) → U x} (hupd : IsOnlinePIUpdate p g α x μ μ') :
    qFactor p g α μ x (μ' x) ≤ policyCost p g α μ x := by
  have h2 := hupd.2
  split_ifs at h2 with hlt
  · exact le_of_lt h2
  · rw [h2, qFactor_policy_self hp g hα₀ hα₁ μ x]

/-- One-step Bellman descent $T_{\mu'} J_\mu \le J_\mu$ for an on-line PI update. -/
lemma IsOnlinePIUpdate.policyBellmanOp_le {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x : X} {μ μ' : (x : X) → U x} (hupd : IsOnlinePIUpdate p g α x μ μ') :
    policyBellmanOp p g α μ' (policyCost p g α μ) ≤ policyCost p g α μ := by
  intro y
  rw [policyBellmanOp_of_eq_outside hp g hα₀ hα₁ hupd.1 y]
  split_ifs with hy
  · subst hy
    exact hupd.seq_improvement hp hα₀ hα₁
  · exact le_rfl

/-- An on-line policy iteration trajectory $\{(x_k, \mu^k)\}_{k \ge 0}$ obeying the single-state
policy improvement rule at every stage $k$ (Equations 2.2–2.3). -/
def IsOnlinePISequence (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (x : ℕ → X) (μ : ℕ → (x : X) → U x) : Prop :=
  ∀ k : ℕ, IsOnlinePIUpdate p g α (x k) (μ k) (μ (k + 1))

/-- **Proposition 2.1 (Part 1)**: On-line policy iteration generates a monotonically nonincreasing
sequence of cost vectors $J_{\mu^{k+1}}(y) \le J_{\mu^k}(y)$ for all states $y$ and stages $k$.
-/
theorem IsOnlinePISequence.policyCost_succ_le {p : (x : X) → U x → X → ℝ}
    (hp : IsTransitionProb p) {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x : ℕ → X} {μ : ℕ → (x : X) → U x} (hseq : IsOnlinePISequence p g α x μ)
    (k : ℕ) (y : X) :
    policyCost p g α (μ (k + 1)) y ≤ policyCost p g α (μ k) y :=
  policyCost_le_of_bellman_le hp g hα₀ hα₁ (μ (k + 1))
    ((hseq k).policyBellmanOp_le hp hα₀ hα₁) y

/-- Antitonicity $k \le m \implies J_{\mu^m} \le J_{\mu^k}$ along an on-line PI sequence. -/
theorem IsOnlinePISequence.antitone_policyCost {p : (x : X) → U x → X → ℝ}
    (hp : IsTransitionProb p) {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x : ℕ → X} {μ : ℕ → (x : X) → U x} (hseq : IsOnlinePISequence p g α x μ) :
    Antitone (fun k ↦ policyCost p g α (μ k)) :=
  antitone_nat_of_succ_le fun k y ↦ hseq.policyCost_succ_le hp hα₀ hα₁ k y

/-- **Proposition 2.1 (Part 2)**: Strict improvement $J_{\mu^{k+1}}(x_k) < J_{\mu^k}(x_k)$ at the
current state $x_k$ whenever $\min_{u \in U(x_k)} Q_{\mu^k}(x_k, u) < J_{\mu^k}(x_k)$. -/
theorem IsOnlinePISequence.policyCost_succ_lt {p : (x : X) → U x → X → ℝ}
    (hp : IsTransitionProb p) {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x : ℕ → X} {μ : ℕ → (x : X) → U x} (hseq : IsOnlinePISequence p g α x μ) (k : ℕ)
    (hlt : Finset.univ.inf' Finset.univ_nonempty (fun u ↦ qFactor p g α (μ k) (x k) u) <
      policyCost p g α (μ k) (x k)) :
    policyCost p g α (μ (k + 1)) (x k) < policyCost p g α (μ k) (x k) := by
  have hbell_le : policyBellmanOp p g α (μ (k + 1)) (policyCost p g α (μ k)) ≤
      policyCost p g α (μ k) :=
    (hseq k).policyBellmanOp_le hp hα₀ hα₁
  have hcost_le : policyCost p g α (μ (k + 1)) ≤
      policyBellmanOp p g α (μ (k + 1)) (policyCost p g α (μ k)) :=
    policyCost_le_of_bellman_le hp g hα₀ hα₁ (μ (k + 1))
      (policyBellmanOp_mono hp g hα₀ (μ (k + 1)) hbell_le)
  have h2 := (hseq k).2
  simp only [hlt, ↓reduceIte] at h2
  calc
    policyCost p g α (μ (k + 1)) (x k) ≤
        policyBellmanOp p g α (μ (k + 1)) (policyCost p g α (μ k)) (x k) := hcost_le (x k)
    _ = qFactor p g α (μ k) (x k) (μ (k + 1) (x k)) := rfl
    _ < policyCost p g α (μ k) (x k) := h2

end QFactorsAndUpdates

section LocalOptimality

variable {X : Type*} {U : X → Type*} [Fintype X] [DecidableEq X]
  [∀ x, Fintype (U x)] [∀ x, Nonempty (U x)]

/-- **Definition 2.1**: A stationary policy $\mu$ is *locally optimal over a subset $S \subseteq X$*
if $\mu$ minimizes $J_\nu$ among all stationary policies $\nu$ constrained to satisfy
$\nu(x) = \mu(x)$ for all $x \notin S$. -/
def IsLocallyOptimalOver (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (S : Set X) (μ : (x : X) → U x) : Prop :=
  ∀ ν : (x : X) → U x, (∀ x ∉ S, ν x = μ x) → policyCost p g α μ ≤ policyCost p g α ν

/-- **Equation 2.5**: A policy $\mu$ is locally optimal over $S$ if and only if
$(T_\mu J_\mu)(x) = (T J_\mu)(x)$ for every state $x \in S$. -/
theorem isLocallyOptimalOver_iff_bellman {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {S : Set X} {μ : (x : X) → U x} :
    IsLocallyOptimalOver p g α S μ ↔
      ∀ x ∈ S, policyBellmanOp p g α μ (policyCost p g α μ) x =
        optBellmanOp p g α (policyCost p g α μ) x := by
  constructor
  · intro hloc x₀ hx₀
    apply le_antisymm
    · obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun u ↦ ∑ y, p x₀ u y * (g x₀ u y + α * policyCost p g α μ y))
      let ν : (x : X) → U x := Function.update μ x₀ u₀
      have hν_out : ∀ x ∉ S, ν x = μ x := fun x hx ↦
        Function.update_of_ne (fun (h : x = x₀) ↦ hx (h ▸ hx₀)) u₀ μ
      have hbell_le : policyBellmanOp p g α ν (policyCost p g α μ) ≤ policyCost p g α μ := by
        intro y
        rw [policyBellmanOp_of_eq_outside hp g hα₀ hα₁ (fun y hy ↦ Function.update_of_ne hy u₀ μ) y]
        split_ifs with hy
        · rw [hy, qFactor_apply, Function.update_self, ← hu₀, ← optBellmanOp_apply]
          calc
            optBellmanOp p g α (policyCost p g α μ) x₀ ≤
                policyBellmanOp p g α μ (policyCost p g α μ) x₀ :=
              optBellmanOp_le_policyBellmanOp_apply p g α μ (policyCost p g α μ) x₀
            _ = policyCost p g α μ x₀ :=
              congr_fun (policyBellmanOp_policyCost hp g hα₀ hα₁ μ) x₀
        · exact le_rfl
      have hcost_le : policyCost p g α ν ≤
          policyBellmanOp p g α ν (policyCost p g α μ) :=
        policyCost_le_of_bellman_le hp g hα₀ hα₁ ν
          (policyBellmanOp_mono hp g hα₀ ν hbell_le)
      have hopt_le : policyCost p g α μ x₀ ≤ policyCost p g α ν x₀ := hloc ν hν_out x₀
      calc
        policyBellmanOp p g α μ (policyCost p g α μ) x₀ =
            policyCost p g α μ x₀ := congr_fun (policyBellmanOp_policyCost hp g hα₀ hα₁ μ) x₀
        _ ≤ policyCost p g α ν x₀ := hopt_le
        _ ≤ policyBellmanOp p g α ν (policyCost p g α μ) x₀ := hcost_le x₀
        _ = optBellmanOp p g α (policyCost p g α μ) x₀ := by
            dsimp only [ν]
            rw [policyBellmanOp_apply, Function.update_self, ← hu₀, optBellmanOp_apply]
    · exact optBellmanOp_le_policyBellmanOp_apply p g α μ (policyCost p g α μ) x₀
  · intro hbell ν hν
    refine le_policyCost_of_le_bellman hp g hα₀ hα₁ ν ?_
    intro x
    by_cases hx : x ∈ S
    · calc
        policyCost p g α μ x = policyBellmanOp p g α μ (policyCost p g α μ) x :=
          (congr_fun (policyBellmanOp_policyCost hp g hα₀ hα₁ μ) x).symm
        _ = optBellmanOp p g α (policyCost p g α μ) x := hbell x hx
        _ ≤ policyBellmanOp p g α ν (policyCost p g α μ) x :=
          optBellmanOp_le_policyBellmanOp_apply p g α ν (policyCost p g α μ) x
    · rw [← congr_fun (policyBellmanOp_policyCost hp g hα₀ hα₁ μ) x]
      simp only [policyBellmanOp_apply, hν x hx]
      exact le_rfl

/-- Every globally optimal policy is locally optimal over every subset $S \subseteq X$. -/
theorem IsOptimalPolicy.isLocallyOptimalOver {p : (x : X) → U x → X → ℝ}
    (hp : IsTransitionProb p) {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {μ : (x : X) → U x} (hopt : IsOptimalPolicy p g α μ) (S : Set X) :
    IsLocallyOptimalOver p g α S μ := by
  rw [isLocallyOptimalOver_iff_bellman hp g hα₀ hα₁]
  intro x _
  exact congr_fun ((optBellmanOp_policyCost_iff hp g hα₀ hα₁ μ).mpr hopt) x

/-- Local optimality over the entire state space `Set.univ` coincides with global optimality. -/
theorem isLocallyOptimalOver_univ_iff {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {μ : (x : X) → U x} :
    IsLocallyOptimalOver p g α Set.univ μ ↔ IsOptimalPolicy p g α μ := by
  rw [isLocallyOptimalOver_iff_bellman hp g hα₀ hα₁,
    ← optBellmanOp_policyCost_iff hp g hα₀ hα₁ μ, funext_iff]
  simp only [Set.mem_univ, forall_true_left]

end LocalOptimality

section InvarianceAndVisited

/-- A subset of states $S \subseteq X$ is *invariant under $\mu$* if $p_{xy}(\mu(x)) = 0$ for all
$x \in S$ and $y \notin S$. -/
def IsInvariantSet {X : Type*} {U : X → Type*}
    (p : (x : X) → U x → X → ℝ) (S : Set X) (μ : (x : X) → U x) : Prop :=
  ∀ x ∈ S, ∀ y ∉ S, p x (μ x) y = 0

/-- Characterization of `IsInvariantSet`. -/
@[simp, grind =]
lemma isInvariantSet_iff {X : Type*} {U : X → Type*}
    {p : (x : X) → U x → X → ℝ} {S : Set X} {μ : (x : X) → U x} :
    IsInvariantSet p S μ ↔ ∀ x ∈ S, ∀ y ∉ S, p x (μ x) y = 0 :=
  Iff.rfl

/-- **Corollary to Proposition 2.2**: If $\mu$ is locally optimal over a nonempty invariant set
$S$ and no policy admits a nonempty proper invariant subset, then $\mu$ is globally optimal. -/
theorem isOptimalPolicy_of_no_proper_invariant {X : Type*} {U : X → Type*}
    [Fintype X] [DecidableEq X] [∀ x, Fintype (U x)] [∀ x, Nonempty (U x)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p) (g : (x : X) → U x → X → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {S : Set X} (hSne : S.Nonempty) {μ : (x : X) → U x}
    (hloc : IsLocallyOptimalOver p g α S μ) (hinv : IsInvariantSet p S μ)
    (hirred : ∀ (ν : (x : X) → U x) (T : Set X), T.Nonempty → IsInvariantSet p T ν →
      T = Set.univ) :
    IsOptimalPolicy p g α μ := by
  have hSuniv : S = Set.univ := hirred μ S hSne hinv
  rw [hSuniv] at hloc
  exact (isLocallyOptimalOver_univ_iff hp g hα₀ hα₁).mp hloc

/-- The subset $\overline{X}$ of states repeated infinitely often within a sequence $\{x_k\}$. -/
def infVisited {X : Type*} (x : ℕ → X) : Set X :=
  {s : X | {k : ℕ | x k = s}.Infinite}

/-- Membership characterization of `infVisited`. -/
@[simp, grind =]
lemma mem_infVisited_iff {X : Type*} {x : ℕ → X} {s : X} :
    s ∈ infVisited x ↔ {k : ℕ | x k = s}.Infinite :=
  Iff.rfl

/-- Since $X$ is finite, `infVisited x` is always nonempty. -/
theorem nonempty_infVisited {X : Type*} [Finite X] (x : ℕ → X) : (infVisited x).Nonempty := by
  obtain ⟨s, hs⟩ := Finite.exists_infinite_fiber x
  exact ⟨s, Set.infinite_coe_iff.mp hs⟩

/-- **Proposition 2.2 (Finite Convergence & Local Optimality)**: Along any on-line PI sequence
$\{(x_k, \mu^k)\}$, $\{\mu^k\}$ converges finitely to some $\overline{\mu}$
($\mu^k = \overline{\mu}$ for all $k \ge \overline{k}$), and $\overline{\mu}$ is locally
optimal over $\overline{X} = \mathrm{infVisited}(x)$. -/
theorem IsOnlinePISequence.finite_convergence_and_local_optimality
    {X : Type*} {U : X → Type*} [Fintype X] [DecidableEq X]
    [∀ x, Fintype (U x)] [∀ x, Nonempty (U x)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x : ℕ → X} {μ : ℕ → (x : X) → U x} (hseq : IsOnlinePISequence p g α x μ) :
    ∃ k₀ : ℕ, (∀ k ≥ k₀, μ k = μ k₀) ∧
      IsLocallyOptimalOver p g α (infVisited x) (μ k₀) := by
  have hanti := hseq.antitone_policyCost hp hα₀ hα₁
  have hfin : (Set.range (fun k : ℕ ↦ policyCost p g α (μ k))).Finite :=
    (Set.finite_range (policyCost p g α)).subset
      (Set.range_comp_subset_range μ (policyCost p g α))
  obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ := hfin.exists_minimal (Set.range_nonempty _)
  have hcost_const : ∀ k ≥ k₀, policyCost p g α (μ k) = policyCost p g α (μ k₀) := fun k hk ↦
    le_antisymm (hanti hk) (hk₀ ⟨k, rfl⟩ (hanti hk))
  have hstep_eq : ∀ k ≥ k₀, μ (k + 1) = μ k := by
    intro k hk
    ext y
    by_cases hy : y = x k
    · subst hy
      have h2 := (hseq k).2
      split_ifs at h2 with hlt
      · exfalso
        have hlt_cost := hseq.policyCost_succ_lt hp hα₀ hα₁ k hlt
        rw [hcost_const (k + 1) (Nat.le_succ_of_le hk), hcost_const k hk] at hlt_cost
        exact lt_irrefl _ hlt_cost
      · exact h2
    · exact (hseq k).1 y hy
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
  obtain ⟨k, hxk, hk⟩ := (mem_infVisited_iff.mp hs).exists_gt k₀
  have hk_ge : k ≥ k₀ := le_of_lt hk
  have hμk : μ k = μ k₀ := hμ_const k hk_ge
  have hμk1 : μ (k + 1) = μ k₀ := hμ_const (k + 1) (Nat.le_succ_of_le hk_ge)
  have h2 := (hseq k).2
  rw [hxk, hμk, hμk1] at h2
  have hnot_lt : ¬ (Finset.univ.inf' Finset.univ_nonempty (fun u ↦ qFactor p g α (μ k₀) s u) <
      policyCost p g α (μ k₀) s) := by
    intro hlt
    simp only [hlt, ↓reduceIte, qFactor_policy_self hp g hα₀ hα₁ (μ k₀) s] at h2
    exact lt_irrefl _ h2
  rw [not_lt] at hnot_lt
  apply le_antisymm
  · rw [policyBellmanOp_policyCost hp g hα₀ hα₁ (μ k₀)]
    exact hnot_lt
  · exact optBellmanOp_le_policyBellmanOp_apply p g α (μ k₀) (policyCost p g α (μ k₀)) s

end InvarianceAndVisited

section ProbabilisticInvariance

/-- State-policy pair `(x_k, μ^k)` of the on-line PI Markov chain. -/
abbrev StatePolicy (X : Type*) (U : X → Type*) :=
  X × ((x : X) → U x)

/-- One-step transition probability for `(x, μ) ↦ (y, μ')` under a policy update rule `step`
and state transition kernel `p`. -/
noncomputable def onlinePITransProb {X : Type*} {U : X → Type*}
    (p : (x : X) → U x → X → ℝ)
    (step : X → ((x : X) → U x) → ((x : X) → U x))
    (z z' : StatePolicy X U) : ℝ := by
  classical
  exact if z'.2 = step z.1 z.2 then p z.1 (z'.2 z.1) z'.1 else 0

lemma onlinePITransProb_nonneg {X : Type*} {U : X → Type*} [Fintype X]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (step : X → ((x : X) → U x) → ((x : X) → U x)) (z z' : StatePolicy X U) :
    0 ≤ onlinePITransProb p step z z' := by
  classical
  simp only [onlinePITransProb]
  split_ifs
  · exact hp.nonneg z.1 (z'.2 z.1) z'.1
  · exact le_rfl

lemma sum_onlinePITransProb {X : Type*} {U : X → Type*}
    [Fintype X] [DecidableEq X] [∀ x, Fintype (U x)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (step : X → ((x : X) → U x) → ((x : X) → U x)) (z : StatePolicy X U) :
    ∑ z' : StatePolicy X U, onlinePITransProb p step z z' = 1 := by
  classical
  rw [Fintype.sum_prod_type]
  have hinner : ∀ y : X,
      ∑ μ' : (x : X) → U x, onlinePITransProb p step z (y, μ') = p z.1 (step z.1 z.2 z.1) y := by
    intro y
    simp only [onlinePITransProb]
    rw [Finset.sum_ite_eq' Finset.univ (step z.1 z.2)]
    simp
  simp_rw [hinner]
  exact hp.sum_eq_one z.1 (step z.1 z.2 z.1)

section KernelAndLaw

variable {X : Type*} {U : X → Type*} [Fintype X] [DecidableEq X] [∀ x, Fintype (U x)]

/-- Markov transition kernel on `X × (∀ x, U x)` induced by `step` and `p`. -/
noncomputable def onlinePIKernel
    [MeasurableSpace (StatePolicy X U)] [DiscreteMeasurableSpace (StatePolicy X U)]
    (p : (x : X) → U x → X → ℝ)
    (step : X → ((x : X) → U x) → ((x : X) → U x)) :
    Kernel (StatePolicy X U) (StatePolicy X U) where
  toFun z := ∑ z' : StatePolicy X U,
    ENNReal.ofReal (onlinePITransProb p step z z') • Measure.dirac z'
  measurable' := Measurable.of_discrete

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (f : α → Measure β) (A : Set β) :
    (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, Finset.sum_insert ha, ih]

lemma isMarkovKernel_onlinePIKernel
    [MeasurableSpace (StatePolicy X U)] [DiscreteMeasurableSpace (StatePolicy X U)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (step : X → ((x : X) → U x) → ((x : X) → U x)) :
    IsMarkovKernel (onlinePIKernel p step) :=
  ⟨fun z ↦ ⟨by
    simp only [onlinePIKernel, Kernel.coe_mk, finset_sum_measure_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg
        (fun z' _ ↦ onlinePITransProb_nonneg hp step z z'),
      sum_onlinePITransProb hp step, ENNReal.ofReal_one]⟩⟩

lemma onlinePIKernel_apply_singleton
    [MeasurableSpace (StatePolicy X U)] [DiscreteMeasurableSpace (StatePolicy X U)]
    (p : (x : X) → U x → X → ℝ)
    (step : X → ((x : X) → U x) → ((x : X) → U x))
    (z z' : StatePolicy X U) :
    onlinePIKernel p step z {z'} = ENNReal.ofReal (onlinePITransProb p step z z') := by
  simp only [onlinePIKernel, Kernel.coe_mk, finset_sum_measure_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton z'), smul_eq_mul]
  rw [Finset.sum_eq_single z']
  · simp
  · intro w _ hw
    simp [hw]
  · intro h
    exact absurd (Finset.mem_univ z') h

/-- Canonical probability law on trajectories `ℕ → X × (∀ x, U x)` of on-line policy iteration
starting from `(x₀, μ0)`. -/
noncomputable def onlinePILaw
    [MeasurableSpace (StatePolicy X U)] [DiscreteMeasurableSpace (StatePolicy X U)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (step : X → ((x : X) → U x) → ((x : X) → U x))
    (x₀ : X) (μ0 : (x : X) → U x) :
    Measure (ℕ → StatePolicy X U) :=
  have := isMarkovKernel_onlinePIKernel hp step
  markovChainLaw (Measure.dirac (x₀, μ0)) (onlinePIKernel p step)

private lemma ae_step_eq_onlinePILaw
    [MeasurableSpace (StatePolicy X U)] [DiscreteMeasurableSpace (StatePolicy X U)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (step : X → ((x : X) → U x) → ((x : X) → U x))
    (x₀ : X) (μ0 : (x : X) → U x) :
    ∀ᵐ ω ∂(onlinePILaw hp step x₀ μ0),
      ∀ k : ℕ, (ω (k + 1)).2 = step (ω k).1 (ω k).2 := by
  classical
  have := isMarkovKernel_onlinePIKernel hp step
  rw [ae_all_iff]
  intro k
  have hsingle : ∀ z z' : StatePolicy X U, z'.2 ≠ step z.1 z.2 →
      (onlinePILaw hp step x₀ μ0) {ω | ω k = z ∧ ω (k + 1) = z'} = 0 := by
    intro z z' hne
    have hsub : {ω : ℕ → StatePolicy X U | ω k = z ∧ ω (k + 1) = z'} ⊆
        (fun ω ↦ (ω k, ω (k + 1))) ⁻¹' ({z} ×ˢ {z'}) := fun _ h ↦ by simp [h.1, h.2]
    refine measure_mono_null hsub ?_
    have hmap : Measure.map (fun ω : ℕ → StatePolicy X U ↦ (ω k, ω (k + 1)))
        (onlinePILaw hp step x₀ μ0) ({z} ×ˢ {z'}) = 0 := by
      rw [onlinePILaw, markovChainLaw_map_pair_succ,
        Measure.compProd_apply (measurableSet_singleton z |>.prod (measurableSet_singleton z'))]
      have hzero : ∀ a : StatePolicy X U,
          (onlinePIKernel p step a) (Prod.mk a ⁻¹' ({z} ×ˢ {z'})) = 0 := by
        intro a
        by_cases ha : a = z
        · subst ha
          have hset : Prod.mk a ⁻¹' ({a} ×ˢ {z'}) = {z'} := by ext b; simp
          rw [hset, onlinePIKernel_apply_singleton]
          simp only [onlinePITransProb, hne, ↓reduceIte, ENNReal.ofReal_zero]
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
  exact Set.mem_iUnion.mpr ⟨ω k, Set.mem_iUnion.mpr ⟨ω (k + 1), Set.mem_iUnion.mpr ⟨hω, rfl, rfl⟩⟩⟩

/-- Almost surely under `onlinePILaw`, the state-policy trajectory satisfies
`IsOnlinePISequence` whenever `step` implements `IsOnlinePIUpdate`. -/
theorem ae_isOnlinePISequence
    [∀ x, Nonempty (U x)]
    [MeasurableSpace (StatePolicy X U)] [DiscreteMeasurableSpace (StatePolicy X U)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) (α : ℝ)
    {step : X → ((x : X) → U x) → ((x : X) → U x)}
    (hstep : ∀ x μ, IsOnlinePIUpdate p g α x μ (step x μ))
    (x₀ : X) (μ0 : (x : X) → U x) :
    ∀ᵐ ω ∂(onlinePILaw hp step x₀ μ0),
      IsOnlinePISequence p g α (fun k ↦ (ω k).1) (fun k ↦ (ω k).2) := by
  filter_upwards [ae_step_eq_onlinePILaw hp step x₀ μ0] with ω hω k
  dsimp only
  rw [hω k]
  exact hstep (ω k).1 (ω k).2

private noncomputable def visitCountIn (K L : ℕ) (x : X) (μbar : (z : X) → U z)
    (ω : ℕ → StatePolicy X U) : ℕ := by
  classical
  exact ((Finset.Ico K L).filter fun k ↦ (ω k).1 = x ∧ (ω k).2 = μbar).card

private def avoidsFirstM (K L M : ℕ) (x y : X) (μbar : (z : X) → U z)
    (ω : ℕ → StatePolicy X U) : Prop :=
  ∀ k ∈ Finset.Ico K L, (ω k).1 = x → (ω k).2 = μbar →
    visitCountIn K k x μbar ω < M → (ω (k + 1)).1 ≠ y

private lemma measure_avoidsFirstM_le
    [MeasurableSpace (StatePolicy X U)] [DiscreteMeasurableSpace (StatePolicy X U)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (step : X → ((x : X) → U x) → ((x : X) → U x))
    (ν : Measure (StatePolicy X U)) [IsProbabilityMeasure ν]
    (K L : ℕ) (x y : X) (μbar : (z : X) → U z) (hfix : step x μbar = μbar) :
    ∀ M : ℕ,
      (have := isMarkovKernel_onlinePIKernel hp step
       markovChainLaw ν (onlinePIKernel p step))
        {ω | avoidsFirstM K L M x y μbar ω ∧ M ≤ visitCountIn K L x μbar ω} ≤
        ENNReal.ofReal ((1 - p x (μbar x) y) ^ M) := by
  classical
  have := isMarkovKernel_onlinePIKernel hp step
  let law := markovChainLaw ν (onlinePIKernel p step)
  intro M
  induction M with
  | zero =>
    simp only [pow_zero, ENNReal.ofReal_one]
    exact prob_le_one
  | succ M ih =>
    let E_j (j : ℕ) : Set (ℕ → StatePolicy X U) :=
      {ω | avoidsFirstM K j M x y μbar ω ∧ visitCountIn K j x μbar ω = M ∧
        (ω j).1 = x ∧ (ω j).2 = μbar ∧ (ω (j + 1)).1 ≠ y}
    let B_j (j : ℕ) : Set (ℕ → StatePolicy X U) :=
      {ω | avoidsFirstM K j M x y μbar ω ∧ visitCountIn K j x μbar ω = M ∧
        (ω j).1 = x ∧ (ω j).2 = μbar}
    have hsub : {ω | avoidsFirstM K L (M + 1) x y μbar ω ∧ M + 1 ≤ visitCountIn K L x μbar ω} ⊆
        ⋃ j ∈ Finset.Ico K L, E_j j := by
      intro ω ⟨hav, hcnt⟩
      have hex : ∃ j ∈ Finset.Ico K L,
          visitCountIn K j x μbar ω = M ∧ (ω j).1 = x ∧ (ω j).2 = μbar := by
        clear hav ih
        induction L with
        | zero =>
          have h0 : visitCountIn K 0 x μbar ω = 0 := by simp [visitCountIn]
          omega
        | succ L ihL =>
          by_cases hKL : K ≤ L
          · by_cases hhit : (ω L).1 = x ∧ (ω L).2 = μbar
            · have hcard_succ :
                  visitCountIn K (L + 1) x μbar ω = visitCountIn K L x μbar ω + 1 := by
                have hnotmem : L ∉ (Finset.Ico K L).filter
                    (fun k ↦ (ω k).1 = x ∧ (ω k).2 = μbar) := by simp
                have hfeq : (Finset.Ico K (L + 1)).filter
                    (fun k ↦ (ω k).1 = x ∧ (ω k).2 = μbar) =
                    insert L ((Finset.Ico K L).filter
                      (fun k ↦ (ω k).1 = x ∧ (ω k).2 = μbar)) := by
                  ext k; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
                  constructor
                  · rintro ⟨⟨hk1, hk2⟩, hpred⟩
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | hk_eq
                    · exact Or.inr ⟨⟨hk1, hlt⟩, hpred⟩
                    · exact Or.inl hk_eq
                  · rintro (hk_eq | ⟨⟨hk1, hlt⟩, hpred⟩)
                    · rw [hk_eq]
                      exact ⟨⟨hKL, Nat.lt_succ_self L⟩, hhit⟩
                    · exact ⟨⟨hk1, Nat.lt_succ_of_lt hlt⟩, hpred⟩
                change ((Finset.Ico K (L + 1)).filter _).card =
                  ((Finset.Ico K L).filter _).card + 1
                rw [hfeq, Finset.card_insert_of_notMem hnotmem]
              by_cases heqM : visitCountIn K L x μbar ω = M
              · exact ⟨L, Finset.mem_Ico.mpr ⟨hKL, Nat.lt_succ_self L⟩, heqM, hhit.1, hhit.2⟩
              · have hltM : M + 1 ≤ visitCountIn K L x μbar ω := by omega
                obtain ⟨j, hj, h1, h2, h3⟩ := ihL hltM
                exact ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
                  Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2⟩, h1, h2, h3⟩
            · have hcard_same : visitCountIn K (L + 1) x μbar ω = visitCountIn K L x μbar ω := by
                have hfeq : (Finset.Ico K (L + 1)).filter
                    (fun k ↦ (ω k).1 = x ∧ (ω k).2 = μbar) =
                    (Finset.Ico K L).filter (fun k ↦ (ω k).1 = x ∧ (ω k).2 = μbar) := by
                  ext k; simp only [Finset.mem_filter, Finset.mem_Ico]
                  constructor
                  · rintro ⟨⟨hk1, hk2⟩, hpred⟩
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | hk_eq
                    · exact ⟨⟨hk1, hlt⟩, hpred⟩
                    · rw [hk_eq] at hpred
                      exact absurd hpred hhit
                  · rintro ⟨⟨hk1, hlt⟩, hpred⟩
                    exact ⟨⟨hk1, Nat.lt_succ_of_lt hlt⟩, hpred⟩
                change ((Finset.Ico K (L + 1)).filter _).card =
                  ((Finset.Ico K L).filter _).card
                rw [hfeq]
              obtain ⟨j, hj, h1, h2, h3⟩ := ihL (hcard_same ▸ hcnt)
              exact ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
                Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2⟩, h1, h2, h3⟩
          · have hempty : Finset.Ico K (L + 1) = ∅ := Finset.Ico_eq_empty (by omega)
            have h0 : visitCountIn K (L + 1) x μbar ω = 0 := by
              change ((Finset.Ico K (L + 1)).filter _).card = 0
              rw [hempty, Finset.filter_empty, Finset.card_empty]
            omega
      obtain ⟨j, hj, hcnt_j, hx_j, hμ_j⟩ := hex
      refine Set.mem_biUnion hj
        ⟨?_, hcnt_j, hx_j, hμ_j, hav j hj hx_j hμ_j (hcnt_j ▸ Nat.lt_succ_self M)⟩
      intro k hk hxk hμk hcnt_k
      have hkL : k ∈ Finset.Ico K L := Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hk).1, lt_trans (Finset.mem_Ico.mp hk).2 (Finset.mem_Ico.mp hj).2⟩
      exact hav k hkL hxk hμk (Nat.lt_succ_of_lt hcnt_k)
    have hdisj : (Finset.Ico K L : Set ℕ).PairwiseDisjoint B_j := by
      intro j₁ hj₁ j₂ hj₂ hne
      simp only [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      have hmono_cnt : ∀ a b : ℕ, K ≤ a → a < b → (ω a).1 = x → (ω a).2 = μbar →
          visitCountIn K a x μbar ω < visitCountIn K b x μbar ω := by
        intro a b hKa hab hxa hμa
        refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hnot ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
          exact ⟨⟨hk.1.1, lt_trans hk.1.2 hab⟩, hk.2⟩
        · have hmem : a ∈ (Finset.Ico K b).filter (fun k ↦ (ω k).1 = x ∧ (ω k).2 = μbar) := by
            simp only [Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨hKa, hab⟩, hxa, hμa⟩
          have := hnot hmem
          simp at this
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have := hmono_cnt j₁ j₂ (Finset.mem_Ico.mp hj₁).1 hlt h1.2.2.1 h1.2.2.2
        have hc1 := h1.2.1; have hc2 := h2.2.1
        omega
      · exact hne rfl
      · have := hmono_cnt j₂ j₁ (Finset.mem_Ico.mp hj₂).1 hgt h2.2.2.1 h2.2.2.2
        have hc1 := h1.2.1; have hc2 := h2.2.1
        omega
    let pref (j : ℕ) (ω : ℕ → StatePolicy X U) (i : Fin (j + 1)) : StatePolicy X U := ω i.1
    let S_B (j : ℕ) : Set (Fin (j + 1) → StatePolicy X U) :=
      {w | (∀ k : Fin j, K ≤ (k : ℕ) → (w k.castSucc).1 = x → (w k.castSucc).2 = μbar →
          ((Finset.univ.filter fun m : Fin j ↦
            K ≤ (m : ℕ) ∧ (m : ℕ) < (k : ℕ) ∧
              (w m.castSucc).1 = x ∧ (w m.castSucc).2 = μbar).card < M) →
          (w k.succ).1 ≠ y) ∧
        ((Finset.univ.filter fun m : Fin j ↦
          K ≤ (m : ℕ) ∧ (w m.castSucc).1 = x ∧ (w m.castSucc).2 = μbar).card = M) ∧
        (w (Fin.last j)).1 = x ∧ (w (Fin.last j)).2 = μbar}
    have hB_eq : ∀ j : ℕ, B_j j = pref j ⁻¹' S_B j := by
      intro j
      ext ω
      simp only [B_j, S_B, pref, avoidsFirstM, visitCountIn, Set.mem_preimage, Set.mem_ofPred_eq,
        Fin.val_last]
      have hcard_j : ((Finset.Ico K j).filter fun k ↦ (ω k).1 = x ∧ (ω k).2 = μbar).card =
          (Finset.univ.filter fun m : Fin j ↦
            K ≤ (m : ℕ) ∧ (ω (m : ℕ)).1 = x ∧ (ω (m : ℕ)).2 = μbar).card := by
        symm
        refine Finset.card_bij (i := fun (m : Fin j) _ ↦ (m : ℕ)) ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hm ⊢
          exact ⟨⟨hm.1, m.isLt⟩, hm.2⟩
        · intro m₁ _ m₂ _ h
          exact Fin.ext h
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_univ, true_and] at hk ⊢
          exact ⟨⟨k, hk.1.2⟩, ⟨hk.1.1, hk.2⟩, rfl⟩
      have hforall_j :
          (∀ k ∈ Finset.Ico K j, (ω k).1 = x → (ω k).2 = μbar →
            ((Finset.Ico K k).filter fun m ↦ (ω m).1 = x ∧ (ω m).2 = μbar).card < M →
            (ω (k + 1)).1 ≠ y) ↔
          (∀ k : Fin j, K ≤ (k : ℕ) → (ω (k : ℕ)).1 = x → (ω (k : ℕ)).2 = μbar →
            ((Finset.univ.filter fun m : Fin j ↦
              K ≤ (m : ℕ) ∧ (m : ℕ) < (k : ℕ) ∧
                (ω (m : ℕ)).1 = x ∧ (ω (m : ℕ)).2 = μbar).card < M) →
            (ω ((k : ℕ) + 1)).1 ≠ y) := by
        constructor
        · intro h k hk hxk hμk hcnt_k
          have hcard_k : ((Finset.Ico K (k : ℕ)).filter fun m ↦
                (ω m).1 = x ∧ (ω m).2 = μbar).card =
              (Finset.univ.filter fun m : Fin j ↦
                K ≤ (m : ℕ) ∧ (m : ℕ) < (k : ℕ) ∧
                  (ω (m : ℕ)).1 = x ∧ (ω (m : ℕ)).2 = μbar).card := by
            symm
            refine Finset.card_bij (i := fun (m : Fin j) _ ↦ (m : ℕ)) ?_ ?_ ?_
            · intro m hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hm ⊢
              exact ⟨⟨hm.1, hm.2.1⟩, hm.2.2⟩
            · intro m₁ _ m₂ _ h
              exact Fin.ext h
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_univ, true_and] at hr ⊢
              exact ⟨⟨r, lt_trans hr.1.2 k.isLt⟩, ⟨hr.1.1, hr.1.2, hr.2⟩, rfl⟩
          exact h (k : ℕ) (Finset.mem_Ico.mpr ⟨hk, k.isLt⟩) hxk hμk (hcard_k ▸ hcnt_k)
        · intro h k hk hxk hμk hcnt_k
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          have hcard_k : ((Finset.Ico K k).filter fun m ↦ (ω m).1 = x ∧ (ω m).2 = μbar).card =
              (Finset.univ.filter fun m : Fin j ↦
                K ≤ (m : ℕ) ∧ (m : ℕ) < k ∧ (ω (m : ℕ)).1 = x ∧ (ω (m : ℕ)).2 = μbar).card := by
            symm
            refine Finset.card_bij (i := fun (m : Fin j) _ ↦ (m : ℕ)) ?_ ?_ ?_
            · intro m hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hm ⊢
              exact ⟨⟨hm.1, hm.2.1⟩, hm.2.2⟩
            · intro m₁ _ m₂ _ h
              exact Fin.ext h
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_univ, true_and] at hr ⊢
              exact ⟨⟨r, lt_trans hr.1.2 hk2⟩, ⟨hr.1.1, hr.1.2, hr.2⟩, rfl⟩
          exact h ⟨k, hk2⟩ hk1 hxk hμk (hcard_k ▸ hcnt_k)
      simp only [hcard_j, hforall_j, Fin.val_castSucc, Fin.val_succ]
    have hB_meas : ∀ j : ℕ, MeasurableSet (B_j j) := fun j ↦ by
      rw [hB_eq j]
      exact (Measurable.of_eval fun i : Fin (j + 1) ↦ measurable_pi_apply i.1)
        MeasurableSet.of_discrete
    have hE_eq : ∀ j : ℕ,
        law (E_j j) = law (B_j j) * ENNReal.ofReal (1 - p x (μbar x) y) := by
      intro j
      have hpref_meas : Measurable (pref j) :=
        Measurable.of_eval fun i : Fin (j + 1) ↦ measurable_pi_apply i.1
      let C : Set (StatePolicy X U) := {z | z.1 ≠ y}
      have hE_eq_inter : E_j j = (fun ω ↦ (pref j ω, ω (j + 1))) ⁻¹' (S_B j ×ˢ C) := by
        ext ω
        have hB_mem : ω ∈ B_j j ↔ pref j ω ∈ S_B j := by rw [hB_eq j]; rfl
        simp only [E_j, B_j, C, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq] at hB_mem ⊢
        tauto
      have hSB_meas : MeasurableSet (S_B j) := MeasurableSet.of_discrete
      have hC_meas : MeasurableSet C := MeasurableSet.of_discrete
      rw [hE_eq_inter, hB_eq j,
        ← Measure.map_apply (Measurable.prodMk hpref_meas (measurable_pi_apply (j + 1)))
          (hSB_meas.prod hC_meas),
        ← Measure.map_apply hpref_meas hSB_meas]
      change (law.map (fun ω ↦ (pref j ω, ω (j + 1)))) (S_B j ×ˢ C) =
        (law.map (pref j)) (S_B j) * ENNReal.ofReal (1 - p x (μbar x) y)
      rw [markovChainLaw_map_prefix_succ_eq_compProd (ν := ν) (κ := onlinePIKernel p step) j,
        Measure.compProd_apply_prod hSB_meas hC_meas]
      have hconst : ∀ w ∈ S_B j,
          (onlinePIKernel p step).comap (fun w : Fin (j + 1) → StatePolicy X U ↦ w (Fin.last j))
            (by fun_prop) w C = ENNReal.ofReal (1 - p x (μbar x) y) := by
        intro w hw
        rw [Kernel.comap_apply]
        have hw_last : w (Fin.last j) = (x, μbar) := Prod.ext hw.2.2.1 hw.2.2.2
        rw [hw_last]
        simp only [onlinePIKernel, Kernel.coe_mk, finset_sum_measure_apply, smul_apply,
          Measure.dirac_apply, Set.indicator_apply, Pi.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        change (∑ z' : StatePolicy X U,
          if z' ∈ C then ENNReal.ofReal (onlinePITransProb p step (x, μbar) z') else 0) =
          ENNReal.ofReal (1 - p x (μbar x) y)
        rw [Fintype.sum_prod_type]
        have hinner : ∀ s : X,
            ∑ μ' : (z : X) → U z,
              (if (s, μ') ∈ C then ENNReal.ofReal (onlinePITransProb p step (x, μbar) (s, μ'))
              else 0) =
            if s ≠ y then ENNReal.ofReal (p x (μbar x) s) else 0 := by
          intro s
          by_cases hs : s ≠ y
          · have hmemC : ∀ μ' : (z : X) → U z, (s, μ') ∈ C := fun _ ↦ hs
            simp only [hmemC, ↓reduceIte, onlinePITransProb, hfix]
            rw [Finset.sum_eq_single μbar]
            · simp [hs]
            · intro μ' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ μbar) h
          · have hnmemC : ∀ μ' : (z : X) → U z, (s, μ') ∉ C := fun _ ↦ hs
            simp [hnmemC, hs]
        simp_rw [hinner, ← Finset.sum_filter]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hp.nonneg x (μbar x) s)]
        congr 1
        have hadd := Finset.add_sum_erase Finset.univ (fun s ↦ p x (μbar x) s) (Finset.mem_univ y)
        rw [hp.sum_eq_one] at hadd
        have hfilter : Finset.univ.filter (fun s : X ↦ s ≠ y) = Finset.univ.erase y := by
          ext s; simp [ne_comm]
        rw [hfilter]
        linarith
      rw [setLIntegral_congr_fun hSB_meas hconst, setLIntegral_const, mul_comm]
    have hB_union_sub : (⋃ j ∈ Finset.Ico K L, B_j j) ⊆
        {ω | avoidsFirstM K L M x y μbar ω ∧ M ≤ visitCountIn K L x μbar ω} := by
      intro ω hω
      obtain ⟨j, hj, hBj⟩ := Set.mem_iUnion₂.mp hω
      have hcnt_j := hBj.2.1
      refine ⟨?_, ?_⟩
      · intro k hk hxk hμk hcnt_k
        have hkj : k < j := by
          by_contra hge
          have hle : j ≤ k := Nat.le_of_not_gt hge
          have hsub_f : (Finset.Ico K j).filter (fun m ↦ (ω m).1 = x ∧ (ω m).2 = μbar) ⊆
              (Finset.Ico K k).filter (fun m ↦ (ω m).1 = x ∧ (ω m).2 = μbar) := by
            intro m hm
            simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
            exact ⟨⟨hm.1.1, lt_of_lt_of_le hm.1.2 hle⟩, hm.2⟩
          have hle_card := Finset.card_le_card hsub_f
          change visitCountIn K j x μbar ω ≤ visitCountIn K k x μbar ω at hle_card
          omega
        exact hBj.1 k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, hkj⟩) hxk hμk hcnt_k
      · have hsub_f : (Finset.Ico K j).filter (fun m ↦ (ω m).1 = x ∧ (ω m).2 = μbar) ⊆
            (Finset.Ico K L).filter (fun m ↦ (ω m).1 = x ∧ (ω m).2 = μbar) := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
          exact ⟨⟨hm.1.1, lt_trans hm.1.2 (Finset.mem_Ico.mp hj).2⟩, hm.2⟩
        have hle_card := Finset.card_le_card hsub_f
        change visitCountIn K j x μbar ω ≤ visitCountIn K L x μbar ω at hle_card
        omega
    have h1sub : 0 ≤ 1 - p x (μbar x) y := by
      have hle1 : p x (μbar x) y ≤ 1 := by
        rw [← hp.sum_eq_one x (μbar x)]
        exact Finset.single_le_sum (fun s _ ↦ hp.nonneg x (μbar x) s) (Finset.mem_univ y)
      linarith
    calc
      law {ω | avoidsFirstM K L (M + 1) x y μbar ω ∧ M + 1 ≤ visitCountIn K L x μbar ω}
        ≤ law (⋃ j ∈ Finset.Ico K L, E_j j) := measure_mono hsub
      _ ≤ ∑ j ∈ Finset.Ico K L, law (E_j j) := measure_biUnion_finset_le _ _
      _ = (∑ j ∈ Finset.Ico K L, law (B_j j)) * ENNReal.ofReal (1 - p x (μbar x) y) := by
          simp_rw [hE_eq, ← Finset.sum_mul]
      _ = law (⋃ j ∈ Finset.Ico K L, B_j j) * ENNReal.ofReal (1 - p x (μbar x) y) := by
          rw [measure_biUnion_finset hdisj (fun j _ ↦ hB_meas j)]
      _ ≤ law {ω | avoidsFirstM K L M x y μbar ω ∧ M ≤ visitCountIn K L x μbar ω} *
            ENNReal.ofReal (1 - p x (μbar x) y) :=
          mul_le_mul_of_nonneg_right (measure_mono hB_union_sub) zero_le
      _ ≤ ENNReal.ofReal ((1 - p x (μbar x) y) ^ M) * ENNReal.ofReal (1 - p x (μbar x) y) :=
          mul_le_mul_of_nonneg_right ih zero_le
      _ = ENNReal.ofReal ((1 - p x (μbar x) y) ^ (M + 1)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg h1sub M), pow_succ]

/-- **Proposition 2.2 (Almost-Sure Invariance & Local Optimality)**: Almost surely under the
canonical on-line PI Markov chain law `onlinePILaw`, the policy sequence $\{\mu^k\}$ converges
finitely to a policy $\overline{\mu}$ that is locally optimal over $\overline{X} =
\mathrm{infVisited}(x)$, and $\overline{X}$ is invariant under $\overline{\mu}$
($p_{xy}(\overline{\mu}(x)) = 0$ for all $x \in \overline{X}$ and $y \notin \overline{X}$). -/
theorem ae_locally_optimal_and_invariant
    [∀ x, Nonempty (U x)]
    [MeasurableSpace (StatePolicy X U)] [DiscreteMeasurableSpace (StatePolicy X U)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {step : X → ((x : X) → U x) → ((x : X) → U x)}
    (hstep : ∀ x μ, IsOnlinePIUpdate p g α x μ (step x μ))
    (x₀ : X) (μ0 : (x : X) → U x) :
    ∀ᵐ ω ∂(onlinePILaw hp step x₀ μ0),
      ∃ k₀ : ℕ, (∀ k ≥ k₀, (ω k).2 = (ω k₀).2) ∧
        IsLocallyOptimalOver p g α (infVisited (fun k ↦ (ω k).1)) (ω k₀).2 ∧
        IsInvariantSet p (infVisited (fun k ↦ (ω k).1)) (ω k₀).2 := by
  classical
  have := isMarkovKernel_onlinePIKernel hp step
  have hae_seq := ae_isOnlinePISequence hp g α hstep x₀ μ0
  have hae_step := ae_step_eq_onlinePILaw hp step x₀ μ0
  have hae_bc : ∀ᵐ ω ∂(onlinePILaw hp step x₀ μ0),
      ∀ (K : ℕ) (x y : X) (μbar : (z : X) → U z),
        step x μbar = μbar → 0 < p x (μbar x) y →
        (∀ k ≥ K, (ω k).1 = x → (ω k).2 = μbar → (ω (k + 1)).1 ≠ y) →
        ¬ {k : ℕ | (ω k).1 = x ∧ (ω k).2 = μbar}.Infinite := by
    rw [ae_all_iff]; intro K
    rw [ae_all_iff]; intro x
    rw [ae_all_iff]; intro y
    rw [ae_all_iff]; intro μbar
    rw [ae_all_iff]; intro hfix
    rw [ae_all_iff]; intro hpos
    let bad : Set (ℕ → StatePolicy X U) :=
      {ω | (∀ k ≥ K, (ω k).1 = x → (ω k).2 = μbar → (ω (k + 1)).1 ≠ y) ∧
        {k : ℕ | (ω k).1 = x ∧ (ω k).2 = μbar}.Infinite}
    have hbad_null : (onlinePILaw hp step x₀ μ0) bad = 0 := by
      let A : Set (ℕ → StatePolicy X U) :=
        {ω | ∀ k ≥ K, (ω k).1 = x → (ω k).2 = μbar → (ω (k + 1)).1 ≠ y}
      let B (L M : ℕ) : Set (ℕ → StatePolicy X U) :=
        {ω | M ≤ visitCountIn K L x μbar ω}
      have hsub_inter : bad ⊆ ⋂ M : ℕ, (A ∩ ⋃ L : ℕ, B L M) := by
        intro ω ⟨hA, hinf⟩
        rw [Set.mem_iInter]
        intro M
        refine ⟨hA, ?_⟩
        have hinf_ge : ({k : ℕ | (ω k).1 = x ∧ (ω k).2 = μbar} \ {i | i < K}).Infinite :=
          hinf.sdiff (Set.finite_lt_nat K)
        obtain ⟨S, hSsub, hScard⟩ := hinf_ge.exists_subset_card_eq M
        let L := S.sup id + 1
        refine Set.mem_iUnion.mpr ⟨L, ?_⟩
        have hS_sub_ico : S ⊆ (Finset.Ico K L).filter (fun k ↦ (ω k).1 = x ∧ (ω k).2 = μbar) := by
          intro k hk
          have hk' := hSsub hk
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt] at hk'
          simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨hk'.2, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩, hk'.1⟩
        simp only [B, visitCountIn, Set.mem_ofPred_eq]
        rw [← hScard]
        exact Finset.card_le_card hS_sub_ico
      have hmeas_M : ∀ M : ℕ,
          (onlinePILaw hp step x₀ μ0) (A ∩ ⋃ L : ℕ, B L M) ≤
            ENNReal.ofReal ((1 - p x (μbar x) y) ^ M) := by
        intro M
        have hrew : A ∩ ⋃ L : ℕ, B L M = ⋃ L : ℕ, (A ∩ B L M) := Set.inter_iUnion _ _
        rw [hrew]
        have hmono : Monotone (fun L : ℕ ↦ A ∩ B L M) := by
          intro L₁ L₂ hL ω ⟨hA, hB⟩
          refine ⟨hA, ?_⟩
          simp only [B, visitCountIn, Set.mem_ofPred_eq] at hB ⊢
          have hsub_f : (Finset.Ico K L₁).filter (fun k ↦ (ω k).1 = x ∧ (ω k).2 = μbar) ⊆
              (Finset.Ico K L₂).filter (fun k ↦ (ω k).1 = x ∧ (ω k).2 = μbar) := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
            exact ⟨⟨hk.1.1, lt_of_lt_of_le hk.1.2 hL⟩, hk.2⟩
          exact le_trans hB (Finset.card_le_card hsub_f)
        rw [hmono.measure_iUnion]
        refine iSup_le fun L ↦ ?_
        have hsubL : A ∩ B L M ⊆
            {ω | avoidsFirstM K L M x y μbar ω ∧ M ≤ visitCountIn K L x μbar ω} := by
          intro ω ⟨hA, hB⟩
          exact ⟨fun k hk hxk hμk _ ↦ hA k (Finset.mem_Ico.mp hk).1 hxk hμk, hB⟩
        exact (measure_mono hsubL).trans
          (measure_avoidsFirstM_le hp step _ K L x y μbar hfix M)
      have h0 : 0 ≤ 1 - p x (μbar x) y := by
        have hle1 : p x (μbar x) y ≤ 1 := by
          rw [← hp.sum_eq_one x (μbar x)]
          exact Finset.single_le_sum (fun s _ ↦ hp.nonneg x (μbar x) s) (Finset.mem_univ y)
        linarith
      have hlt1 : 1 - p x (μbar x) y < 1 := by linarith
      have htend : Tendsto (fun M : ℕ ↦ ENNReal.ofReal ((1 - p x (μbar x) y) ^ M)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.tendsto 0 |>.comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt1)
      exact le_antisymm
        (ge_of_tendsto' htend fun M ↦ (measure_mono hsub_inter).trans
          ((measure_mono (Set.iInter_subset _ M)).trans (hmeas_M M)))
        zero_le
    rw [ae_iff]
    convert hbad_null using 2
    ext ω
    simp only [bad, Set.mem_ofPred_eq, not_forall, not_not]
    tauto
  filter_upwards [hae_seq, hae_step, hae_bc] with ω hseq hst hbc
  obtain ⟨k₀, hconst, hloc⟩ := hseq.finite_convergence_and_local_optimality hp hα₀ hα₁
  refine ⟨k₀, hconst, hloc, ?_⟩
  intro x hx y hy
  by_contra hne
  have hpos : 0 < p x ((ω k₀).2 x) y :=
    lt_of_le_of_ne (hp.nonneg x ((ω k₀).2 x) y) (Ne.symm hne)
  have hfix : step x (ω k₀).2 = (ω k₀).2 := by
    obtain ⟨k, hxk, hk⟩ := (mem_infVisited_iff.mp hx).exists_gt k₀
    have hk_ge : k ≥ k₀ := le_of_lt hk
    calc
      step x (ω k₀).2 = step (ω k).1 (ω k).2 := by rw [hxk, hconst k hk_ge]
      _ = (ω (k + 1)).2 := (hst k).symm
      _ = (ω k₀).2 := hconst (k + 1) (Nat.le_succ_of_le hk_ge)
  have hinf_both : {k : ℕ | (ω k).1 = x ∧ (ω k).2 = (ω k₀).2}.Infinite := by
    have hsub : {k : ℕ | (ω k).1 = x} \ ↑(Finset.range k₀) ⊆
        {k : ℕ | (ω k).1 = x ∧ (ω k).2 = (ω k₀).2} := by
      intro k hk
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, not_lt] at hk ⊢
      exact ⟨hk.1, hconst k hk.2⟩
    exact ((mem_infVisited_iff.mp hx).sdiff (Finset.finite_toSet _)).mono hsub
  have hev_not_y : ∃ K : ℕ, ∀ k ≥ K, (ω (k + 1)).1 ≠ y := by
    have hfin_y : {k : ℕ | (ω k).1 = y}.Finite := Set.not_infinite.mp hy
    refine ⟨hfin_y.toFinset.sup id + 1, fun k hk hyk ↦ ?_⟩
    have hmem : k + 1 ∈ hfin_y.toFinset := hfin_y.mem_toFinset.mpr hyk
    have hle := Finset.le_sup (f := id) hmem
    simp only [id_eq] at hle
    omega
  obtain ⟨K, hK⟩ := hev_not_y
  exact hbc K x y (ω k₀).2 hfix hpos (fun k hk _ _ ↦ hK k hk) hinf_both

/-- **Corollary to Proposition 2.2 (Almost-Sure Global Optimality)**: If no policy admits a
nonempty proper invariant subset, then almost surely under `onlinePILaw`, the limiting policy
$\overline{\mu}$ is globally optimal. -/
theorem ae_isOptimalPolicy_of_no_proper_invariant
    [∀ x, Nonempty (U x)]
    [MeasurableSpace (StatePolicy X U)] [DiscreteMeasurableSpace (StatePolicy X U)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {step : X → ((x : X) → U x) → ((x : X) → U x)}
    (hstep : ∀ x μ, IsOnlinePIUpdate p g α x μ (step x μ))
    (hirred : ∀ (ν : (x : X) → U x) (T : Set X), T.Nonempty → IsInvariantSet p T ν →
      T = Set.univ)
    (x₀ : X) (μ0 : (x : X) → U x) :
    ∀ᵐ ω ∂(onlinePILaw hp step x₀ μ0),
      ∃ k₀ : ℕ, (∀ k ≥ k₀, (ω k).2 = (ω k₀).2) ∧ IsOptimalPolicy p g α (ω k₀).2 := by
  filter_upwards [ae_locally_optimal_and_invariant hp g hα₀ hα₁ hstep x₀ μ0] with ω
    ⟨k₀, hconst, hloc, hinv⟩
  exact ⟨k₀, hconst, isOptimalPolicy_of_no_proper_invariant hp g hα₀ hα₁
    (nonempty_infVisited _) hloc hinv hirred⟩

end KernelAndLaw

end ProbabilisticInvariance

end Papers.arxiv_2106_00746
