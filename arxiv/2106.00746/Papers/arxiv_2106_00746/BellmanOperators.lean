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

public import PaperLib.Probability.Control.BellmanDuality

/-!
# Discounted Bellman Operators, Optimality Conditions, and Classical Policy Iteration

This module formalizes Section 1 of Dimitri Bertsekas, *On-Line Policy Iteration for Infinite
Horizon Dynamic Programming* (`arXiv:2106.00746v1`), setting up finite-state infinite-horizon
discounted dynamic programming problems with state-dependent finite control spaces $U(x)$,
transition probabilities $p_{xy}(u)$, stage costs $g(x, u, y)$, and discount factor
$\alpha \in [0, 1)$, bridged directly to `ProbabilityTheory.mdpBellmanValueOp`,
`ProbabilityTheory.mdpPolicyBellmanOp`, `ProbabilityTheory.mdpOptimalValue`,
`ProbabilityTheory.mdpPolicyValue`, and `ProbabilityTheory.mdpStrategyValue`.

## Main declarations

* `Papers.arxiv_2106_00746.IsTransitionProb`: nonnegativity and unit row-sum condition on
  state-dependent transition probabilities $p_{xy}(u)$.
* `Papers.arxiv_2106_00746.policyBellmanOp`, `Papers.arxiv_2106_00746.optBellmanOp`: policy
  evaluation operator $T_\mu$ and optimal Bellman operator $T$ (Equations 1.1–1.2).
* `Papers.arxiv_2106_00746.policyCost`, `Papers.arxiv_2106_00746.nonstationaryCost`,
  `Papers.arxiv_2106_00746.optCost`: infinite-horizon discounted cost vectors $J_\mu$, $J_\pi$,
  and $J^*$, with fixed-point equations $J_\mu = T_\mu J_\mu$ and $J^* = T J^*$
  (Equations 1.3–1.4) and value iteration convergence.
* `Papers.arxiv_2106_00746.IsOptimalPolicy`,
  `Papers.arxiv_2106_00746.optBellmanOp_optCost_iff`,
  `Papers.arxiv_2106_00746.optBellmanOp_policyCost_iff`: characterizations of stationary policy
  optimality $T_\mu J^* = T J^*$ and $T_\mu J_\mu = T J_\mu$ (Equations 1.5–1.6).
* `Papers.arxiv_2106_00746.IsClassicalPI`,
  `Papers.arxiv_2106_00746.IsClassicalPI.antitone_policyCost`,
  `Papers.arxiv_2106_00746.IsClassicalPI.finite_convergence_optimal`: classical off-line policy
  iteration (Equations 1.7–1.8), monotonic cost improvement, and finite convergence to an optimal
  policy.

## Source correspondence

* `Simplified_Rollout_and_Pi.tex` (`arXiv:2106.00746v1`):
  * Section 1, `\discounttm` (Eq. 1.1): `Papers.arxiv_2106_00746.policyBellmanOp`.
  * Section 1, `\discountstar` (Eq. 1.2): `Papers.arxiv_2106_00746.optBellmanOp`.
  * Section 1, `\beleqmu` (Eq. 1.3): `Papers.arxiv_2106_00746.policyBellmanOp_policyCost`,
    `Papers.arxiv_2106_00746.eq_policyCost_of_fixedPt`.
  * Section 1, `\beleqstar` (Eq. 1.4): `Papers.arxiv_2106_00746.optBellmanOp_optCost`,
    `Papers.arxiv_2106_00746.eq_optCost_of_fixedPt`.
  * Section 1, `\optcondone` (Eq. 1.5): `Papers.arxiv_2106_00746.optBellmanOp_optCost_iff`.
  * Section 1, `\optcondtwo` (Eq. 1.6): `Papers.arxiv_2106_00746.optBellmanOp_policyCost_iff`.
  * Section 1, `\standardpi`–`\polimprovestandard` (Eqs. 1.7–1.8):
    `Papers.arxiv_2106_00746.IsClassicalPI`,
    `Papers.arxiv_2106_00746.IsClassicalPI.antitone_policyCost`,
    `Papers.arxiv_2106_00746.IsClassicalPI.finite_convergence_optimal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_00746

open Filter Finset ProbabilityTheory
open scoped Topology NNReal

section PureDefinitions

variable {X : Type*} {U : X → Type*}

/-- Lift a state-dependent transition family $p_{xy}(u)$ to a uniform-action MDP kernel indexed
by stationary policies $\mu \in \prod_x U(x)$. -/
def liftedKernel (p : (x : X) → U x → X → ℝ) (x : X) (μ : (x : X) → U x) (y : X) : ℝ :=
  p x (μ x) y

/-- Unfolding lemma for `liftedKernel`. -/
lemma liftedKernel_def (p : (x : X) → U x → X → ℝ) :
    liftedKernel p = fun x μ y ↦ p x (μ x) y :=
  rfl

/-- Evaluation lemma for `liftedKernel`. -/
@[simp, grind =]
lemma liftedKernel_apply (p : (x : X) → U x → X → ℝ) (x : X) (μ : (x : X) → U x) (y : X) :
    liftedKernel p x μ y = p x (μ x) y :=
  rfl

/-- Embed a nonstationary policy $\pi = \{\mu_0, \mu_1, \ldots\}$ as a Markov strategy on
stationary policies. -/
noncomputable def liftedStrategy (π : ℕ → (x : X) → U x) (k : ℕ) :
    Matrix X ((x : X) → U x) ℝ :=
  deterministicPolicyMatrix (fun _ ↦ π k)

/-- Every nonstationary policy induces a valid Markov strategy. -/
theorem isMarkovStrategy_liftedStrategy [Fintype ((x : X) → U x)] (π : ℕ → (x : X) → U x) :
    IsMarkovStrategy (liftedStrategy π) := by
  rw [isMarkovStrategy_iff]
  intro k
  exact isStochasticMatrix_deterministicPolicyMatrix _

end PureDefinitions

section FiniteStateDefinitions

variable {X : Type*} {U : X → Type*} [Fintype X]

/-- State-dependent transition probabilities $p_{xy}(u)$ are nonnegative and sum to $1$ over
successor states $y \in X$ for every state $x \in X$ and admissible control $u \in U(x)$. -/
def IsTransitionProb (p : (x : X) → U x → X → ℝ) : Prop :=
  ∀ x u, (∀ y, 0 ≤ p x u y) ∧ ∑ y, p x u y = 1

/-- Entrywise characterization of `IsTransitionProb`. -/
@[simp, grind =]
lemma isTransitionProb_iff {p : (x : X) → U x → X → ℝ} :
    IsTransitionProb p ↔ ∀ x u, (∀ y, 0 ≤ p x u y) ∧ ∑ y, p x u y = 1 :=
  Iff.rfl

/-- Nonnegativity of transition probabilities $p_{xy}(u) \ge 0$. -/
lemma IsTransitionProb.nonneg {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (x : X) (u : U x) (y : X) : 0 ≤ p x u y :=
  (hp x u).1 y

/-- Unit row-sum identity $\sum_y p_{xy}(u) = 1$. -/
lemma IsTransitionProb.sum_eq_one {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (x : X) (u : U x) : ∑ y, p x u y = 1 :=
  (hp x u).2

/-- Expected single-stage cost $\sum_y p_{xy}(\mu(x)) g(x, \mu(x), y)$ for the lifted kernel. -/
def liftedStageCost (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (x : X) (μ : (x : X) → U x) : ℝ :=
  ∑ y, p x (μ x) y * g x (μ x) y

/-- Unfolding lemma for `liftedStageCost`. -/
lemma liftedStageCost_def (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ) :
    liftedStageCost p g = fun x μ ↦ ∑ y, p x (μ x) y * g x (μ x) y :=
  rfl

/-- Evaluation lemma for `liftedStageCost`. -/
@[simp, grind =]
lemma liftedStageCost_apply (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (x : X) (μ : (x : X) → U x) :
    liftedStageCost p g x μ = ∑ y, p x (μ x) y * g x (μ x) y :=
  rfl

/-- The lifted transition family is an `IsMDPTransitionKernel` whenever `p` satisfies
`IsTransitionProb`. -/
theorem isMDPTransitionKernel_liftedKernel {p : (x : X) → U x → X → ℝ}
    (hp : IsTransitionProb p) : IsMDPTransitionKernel (liftedKernel p) := by
  rw [isMDPTransitionKernel_iff]
  intro μ
  exact ⟨fun x y ↦ hp.nonneg x (μ x) y, fun x ↦ hp.sum_eq_one x (μ x)⟩

/-- Bellman policy evaluation operator $(T_\mu J)(x) = \sum_y p_{xy}(\mu(x))(g(x, \mu(x), y) +
\alpha J(y))$ (Equation 1.1). -/
def policyBellmanOp (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) (J : X → ℝ) (x : X) : ℝ :=
  ∑ y, p x (μ x) y * (g x (μ x) y + α * J y)

/-- Unfolding lemma for `policyBellmanOp`. -/
lemma policyBellmanOp_def (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) (J : X → ℝ) :
    policyBellmanOp p g α μ J = fun x ↦ ∑ y, p x (μ x) y * (g x (μ x) y + α * J y) :=
  rfl

/-- Evaluation lemma for `policyBellmanOp`. -/
@[simp, grind =]
lemma policyBellmanOp_apply (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) (J : X → ℝ) (x : X) :
    policyBellmanOp p g α μ J x = ∑ y, p x (μ x) y * (g x (μ x) y + α * J y) :=
  rfl

/-- Optimal Bellman operator $(T J)(x) = \min_{u \in U(x)} \sum_y p_{xy}(u)(g(x, u, y) +
\alpha J(y))$ (Equation 1.2). -/
def optBellmanOp [∀ x, Fintype (U x)] [∀ x, Nonempty (U x)]
    (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (J : X → ℝ) (x : X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun u ↦ ∑ y, p x u y * (g x u y + α * J y))

/-- Unfolding lemma for `optBellmanOp`. -/
lemma optBellmanOp_def [∀ x, Fintype (U x)] [∀ x, Nonempty (U x)]
    (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (J : X → ℝ) :
    optBellmanOp p g α J =
      fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun u ↦ ∑ y, p x u y * (g x u y + α * J y)) :=
  rfl

/-- Evaluation lemma for `optBellmanOp`. -/
@[simp, grind =]
lemma optBellmanOp_apply [∀ x, Fintype (U x)] [∀ x, Nonempty (U x)]
    (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (J : X → ℝ) (x : X) :
    optBellmanOp p g α J x =
      Finset.univ.inf' Finset.univ_nonempty (fun u ↦ ∑ y, p x u y * (g x u y + α * J y)) :=
  rfl

/-- Infinite-horizon discounted cost vector $J_\mu$ of a stationary policy $\mu$. -/
noncomputable def policyCost [Fintype ((x : X) → U x)]
    (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) : X → ℝ :=
  mdpPolicyValue (liftedKernel p) (liftedStageCost p g) α
    (deterministicPolicyMatrix (fun _ ↦ μ))

/-- Infinite-horizon discounted cost vector $J_\pi$ of a nonstationary policy
$\pi = \{\mu_0, \mu_1, \ldots\}$. -/
noncomputable def nonstationaryCost [Fintype ((x : X) → U x)]
    (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (π : ℕ → (x : X) → U x) : X → ℝ :=
  mdpStrategyValue (liftedKernel p) (liftedStageCost p g) α (liftedStrategy π)

/-- Optimal infinite-horizon discounted cost vector $J^*$. -/
noncomputable def optCost [Fintype ((x : X) → U x)] [Nonempty ((x : X) → U x)]
    (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) : X → ℝ :=
  mdpOptimalValue (liftedKernel p) (liftedStageCost p g) α

/-- A stationary policy $\mu$ is optimal if $J_\mu = J^*$. -/
def IsOptimalPolicy [Fintype ((x : X) → U x)] [Nonempty ((x : X) → U x)]
    (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) : Prop :=
  policyCost p g α μ = optCost p g α

/-- Characterization of `IsOptimalPolicy`. -/
@[simp, grind =]
lemma isOptimalPolicy_iff [Fintype ((x : X) → U x)] [Nonempty ((x : X) → U x)]
    {p : (x : X) → U x → X → ℝ} {g : (x : X) → U x → X → ℝ}
    {α : ℝ} {μ : (x : X) → U x} :
    IsOptimalPolicy p g α μ ↔ policyCost p g α μ = optCost p g α :=
  Iff.rfl

end FiniteStateDefinitions

section OperatorProperties

variable {X : Type*} {U : X → Type*} [Fintype X]

/-- Bridge between `policyBellmanOp` and `ProbabilityTheory.mdpPolicyBellmanOp`. -/
lemma policyBellmanOp_eq_mdpPolicyBellmanOp [Fintype ((x : X) → U x)]
    (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) (J : X → ℝ) :
    policyBellmanOp p g α μ J =
      mdpPolicyBellmanOp (liftedKernel p) (liftedStageCost p g) α
        (deterministicPolicyMatrix (fun _ ↦ μ)) J := by
  ext x
  simp only [policyBellmanOp_apply, mdpPolicyBellmanOp_apply,
    mdpPolicyCost_deterministicPolicyMatrix, liftedStageCost_apply,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix, liftedKernel_apply,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Bridge between `optBellmanOp` and `ProbabilityTheory.mdpBellmanValueOp`. -/
lemma optBellmanOp_eq_mdpBellmanValueOp [DecidableEq X]
    [∀ x, Fintype (U x)] [∀ x, Nonempty (U x)]
    (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (J : X → ℝ) :
    optBellmanOp p g α J =
      mdpBellmanValueOp (liftedKernel p) (liftedStageCost p g) α J := by
  ext x
  apply le_antisymm
  · refine Finset.le_inf' Finset.univ_nonempty _ fun μ _ ↦ ?_
    have hle : optBellmanOp p g α J x ≤
        ∑ y, p x (μ x) y * (g x (μ x) y + α * J y) :=
      Finset.inf'_le (fun u ↦ ∑ y, p x u y * (g x u y + α * J y)) (Finset.mem_univ (μ x))
    convert hle using 1
    simp only [liftedStageCost_apply, liftedKernel_apply, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  · refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
    let μ₀ : (x : X) → U x := fun z ↦ if h : z = x then h ▸ u else Classical.arbitrary (U z)
    have hμ₀ : μ₀ x = u := by simp [μ₀]
    have hle : mdpBellmanValueOp (liftedKernel p) (liftedStageCost p g) α J x ≤
        liftedStageCost p g x μ₀ + α * ∑ y, liftedKernel p x μ₀ y * J y :=
      Finset.inf'_le _ (Finset.mem_univ μ₀)
    convert hle using 1
    simp only [liftedStageCost_apply, liftedKernel_apply, hμ₀, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Monotonicity of $T_\mu$ for $\alpha \ge 0$. -/
theorem policyBellmanOp_mono {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (μ : (x : X) → U x) :
    Monotone (policyBellmanOp p g α μ) := by
  intro J J' hJJ x
  simp only [policyBellmanOp_apply]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg x (μ x) y)
  linarith [mul_le_mul_of_nonneg_left (hJJ y) hα₀]

/-- Monotonicity of $T$ for $\alpha \ge 0$. -/
theorem optBellmanOp_mono [∀ x, Fintype (U x)] [∀ x, Nonempty (U x)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) :
    Monotone (optBellmanOp p g α) := by
  intro J J' hJJ x
  simp only [optBellmanOp_apply]
  refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
  calc
    Finset.univ.inf' Finset.univ_nonempty (fun v ↦ ∑ y, p x v y * (g x v y + α * J y)) ≤
        ∑ y, p x u y * (g x u y + α * J y) :=
      Finset.inf'_le _ (Finset.mem_univ u)
    _ ≤ ∑ y, p x u y * (g x u y + α * J' y) := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg x u y)
      linarith [mul_le_mul_of_nonneg_left (hJJ y) hα₀]

/-- Pointwise dominance $(T J)(x) \le (T_\mu J)(x)$ for every policy $\mu$. -/
lemma optBellmanOp_le_policyBellmanOp_apply [∀ x, Fintype (U x)] [∀ x, Nonempty (U x)]
    (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) (J : X → ℝ) (x : X) :
    optBellmanOp p g α J x ≤ policyBellmanOp p g α μ J x :=
  Finset.inf'_le (fun u ↦ ∑ y, p x u y * (g x u y + α * J y)) (Finset.mem_univ (μ x))

/-- Vector dominance $T J \le T_\mu J$ for every policy $\mu$. -/
lemma optBellmanOp_le_policyBellmanOp [∀ x, Fintype (U x)] [∀ x, Nonempty (U x)]
    (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : (x : X) → U x) (J : X → ℝ) :
    optBellmanOp p g α J ≤ policyBellmanOp p g α μ J :=
  fun x ↦ optBellmanOp_le_policyBellmanOp_apply p g α μ J x

/-- Sup-norm contraction of $T_\mu$ for $0 \le \alpha < 1$. -/
theorem contractingWith_policyBellmanOp
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : (x : X) → U x) :
    ContractingWith ⟨α, hα₀⟩ (policyBellmanOp p g α μ) := by
  let P' : X → Unit → X → ℝ := fun x _ y ↦ p x (μ x) y
  let c' : X → Unit → ℝ := fun x _ ↦ ∑ y, p x (μ x) y * g x (μ x) y
  have hP' : IsMDPTransitionKernel P' := by
    rw [isMDPTransitionKernel_iff]
    intro _
    exact ⟨fun x y ↦ hp.nonneg x (μ x) y, fun x ↦ hp.sum_eq_one x (μ x)⟩
  have h := contractingWith_mdpPolicyBellmanOp hP' c' hα₀ hα₁
    (isStochasticMatrix_deterministicPolicyMatrix (fun _ : X ↦ ()))
  have heq : mdpPolicyBellmanOp P' c' α (deterministicPolicyMatrix (fun _ : X ↦ ())) =
      policyBellmanOp p g α μ := by
    ext J x
    simp only [mdpPolicyBellmanOp_apply, mdpPolicyCost_deterministicPolicyMatrix,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix, policyBellmanOp_apply,
      P', c', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rwa [← heq]

/-- Sup-norm contraction of $T$ for $0 \le \alpha < 1$. -/
theorem contractingWith_optBellmanOp
    [∀ x, Fintype (U x)] [∀ x, Nonempty (U x)]
    {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ContractingWith ⟨α, hα₀⟩ (optBellmanOp p g α) := by
  classical
  have h := contractingWith_mdpBellmanValueOp (isMDPTransitionKernel_liftedKernel hp)
    (liftedStageCost p g) hα₀ hα₁
  have heq : mdpBellmanValueOp (liftedKernel p) (liftedStageCost p g) α =
      optBellmanOp p g α := by
    ext J x
    exact congr_fun (optBellmanOp_eq_mdpBellmanValueOp p g α J).symm x
  rwa [← heq]

end OperatorProperties

section BellmanEquationsAndOptimality

variable {X : Type*} {U : X → Type*} [Fintype X] [DecidableEq X]
  [∀ x, Fintype (U x)]

/-- Bellman equation $T_\mu J_\mu = J_\mu$ for a stationary policy $\mu$ (Equation 1.3). -/
theorem policyBellmanOp_policyCost {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : (x : X) → U x) :
    policyBellmanOp p g α μ (policyCost p g α μ) = policyCost p g α μ := by
  rw [policyBellmanOp_eq_mdpPolicyBellmanOp, policyCost]
  exact mdpPolicyBellmanOp_mdpPolicyValue (isMDPTransitionKernel_liftedKernel hp)
    (liftedStageCost p g) hα₀ hα₁ (isStochasticMatrix_deterministicPolicyMatrix _)

/-- Uniqueness of the solution to $T_\mu J = J$ (Equation 1.3). -/
theorem eq_policyCost_of_fixedPt {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : (x : X) → U x) {J : X → ℝ} (hJ : policyBellmanOp p g α μ J = J) :
    J = policyCost p g α μ := by
  rw [policyBellmanOp_eq_mdpPolicyBellmanOp] at hJ
  exact eq_mdpPolicyValue_of_fixedPt (isMDPTransitionKernel_liftedKernel hp)
    (liftedStageCost p g) hα₀ hα₁ (isStochasticMatrix_deterministicPolicyMatrix _) hJ

/-- Convergence of policy value iteration $T_\mu^k J_0 \to J_\mu$ from any $J_0 \in \mathbb{R}^n$.
-/
theorem tendsto_iterate_policyBellmanOp {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : (x : X) → U x) (J₀ : X → ℝ) :
    Tendsto (fun k : ℕ ↦ (policyBellmanOp p g α μ)^[k] J₀) atTop
      (𝓝 (policyCost p g α μ)) := by
  have hcontr := contractingWith_policyBellmanOp hp g hα₀ hα₁ μ
  have hfp := hcontr.fixedPoint_unique (policyBellmanOp_policyCost hp g hα₀ hα₁ μ)
  rw [hfp]
  exact hcontr.tendsto_iterate_fixedPoint J₀

/-- Monotone descent bound: $T_\mu J \le J \implies J_\mu \le J$. -/
theorem policyCost_le_of_bellman_le {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : (x : X) → U x) {J : X → ℝ} (hJ : policyBellmanOp p g α μ J ≤ J) :
    policyCost p g α μ ≤ J := by
  have hmono := policyBellmanOp_mono hp g hα₀ μ
  have hanti : ∀ k : ℕ, (policyBellmanOp p g α μ)^[k] J ≤ J := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hmono ih).trans hJ
  intro x
  have ht := (continuous_apply x).continuousAt.tendsto.comp
    (tendsto_iterate_policyBellmanOp hp g hα₀ hα₁ μ J)
  exact le_of_tendsto' ht fun k ↦ hanti k x

/-- Monotone ascent bound: $J \le T_\mu J \implies J \le J_\mu$. -/
theorem le_policyCost_of_le_bellman {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : (x : X) → U x) {J : X → ℝ} (hJ : J ≤ policyBellmanOp p g α μ J) :
    J ≤ policyCost p g α μ := by
  have hmono := policyBellmanOp_mono hp g hα₀ μ
  have hinc : ∀ k : ℕ, J ≤ (policyBellmanOp p g α μ)^[k] J := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hJ.trans (hmono ih)
  intro x
  have ht := (continuous_apply x).continuousAt.tendsto.comp
    (tendsto_iterate_policyBellmanOp hp g hα₀ hα₁ μ J)
  exact ge_of_tendsto' ht fun k ↦ hinc k x

variable [∀ x, Nonempty (U x)]

/-- Bellman optimality equation $T J^* = J^*$ (Equation 1.4). -/
theorem optBellmanOp_optCost {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    optBellmanOp p g α (optCost p g α) = optCost p g α := by
  rw [optBellmanOp_eq_mdpBellmanValueOp, optCost]
  exact mdpBellmanValueOp_mdpOptimalValue (isMDPTransitionKernel_liftedKernel hp)
    (liftedStageCost p g) hα₀ hα₁

/-- Uniqueness of the solution to $T J = J$ (Equation 1.4). -/
theorem eq_optCost_of_fixedPt {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {J : X → ℝ} (hJ : optBellmanOp p g α J = J) :
    J = optCost p g α := by
  rw [optBellmanOp_eq_mdpBellmanValueOp] at hJ
  exact eq_mdpOptimalValue_of_fixedPt (isMDPTransitionKernel_liftedKernel hp)
    (liftedStageCost p g) hα₀ hα₁ hJ

/-- Convergence of value iteration $T^k J_0 \to J^*$ from any $J_0 \in \mathbb{R}^n$. -/
theorem tendsto_iterate_optBellmanOp {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (J₀ : X → ℝ) :
    Tendsto (fun k : ℕ ↦ (optBellmanOp p g α)^[k] J₀) atTop (𝓝 (optCost p g α)) := by
  have hiter : ∀ k : ℕ, (optBellmanOp p g α)^[k] J₀ =
      (mdpBellmanValueOp (liftedKernel p) (liftedStageCost p g) α)^[k] J₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih, optBellmanOp_eq_mdpBellmanValueOp]
  simp_rw [hiter]
  exact tendsto_iterate_mdpBellmanValueOp (isMDPTransitionKernel_liftedKernel hp)
    (liftedStageCost p g) hα₀ hα₁ J₀

/-- Optimality lower bound $J^*(x) \le J_\mu(x)$ over all stationary policies $\mu$. -/
theorem optCost_le_policyCost {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : (x : X) → U x) (x : X) :
    optCost p g α x ≤ policyCost p g α μ x :=
  mdpOptimalValue_le_mdpPolicyValue (isMDPTransitionKernel_liftedKernel hp)
    (liftedStageCost p g) hα₀ hα₁ (isStochasticMatrix_deterministicPolicyMatrix _) x

/-- Optimality lower bound $J^*(x) \le J_\pi(x)$ over all nonstationary policies $\pi$. -/
theorem optCost_le_nonstationaryCost {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (π : ℕ → (x : X) → U x) (x : X) :
    optCost p g α x ≤ nonstationaryCost p g α π x :=
  mdpOptimalValue_le_mdpStrategyValue (isMDPTransitionKernel_liftedKernel hp)
    (liftedStageCost p g) hα₀ hα₁ (isMarkovStrategy_liftedStrategy π) x

/-- Existence of an optimal stationary policy attaining $J_\mu = J^*$. -/
theorem exists_optimal_policy {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∃ μ : (x : X) → U x, IsOptimalPolicy p g α μ := by
  have hex : ∀ x : X, ∃ u : U x,
      ∑ y, p x u y * (g x u y + α * optCost p g α y) = optBellmanOp p g α (optCost p g α) x := by
    intro x
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u ↦ ∑ y, p x u y * (g x u y + α * optCost p g α y))
    exact ⟨u, hu.symm⟩
  choose μ hμ using hex
  refine ⟨μ, ?_⟩
  rw [isOptimalPolicy_iff]
  refine (eq_policyCost_of_fixedPt hp g hα₀ hα₁ μ ?_).symm
  ext x
  rw [policyBellmanOp_apply, hμ x, optBellmanOp_optCost hp g hα₀ hα₁]

/-- Stationary policy optimality characterization $T_\mu J^* = T J^* \iff \mu$ is optimal
(Equation 1.5). -/
theorem optBellmanOp_optCost_iff {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : (x : X) → U x) :
    policyBellmanOp p g α μ (optCost p g α) = optBellmanOp p g α (optCost p g α) ↔
      IsOptimalPolicy p g α μ := by
  rw [isOptimalPolicy_iff]
  constructor
  · intro h
    rw [optBellmanOp_optCost hp g hα₀ hα₁] at h
    exact (eq_policyCost_of_fixedPt hp g hα₀ hα₁ μ h).symm
  · intro hopt
    rw [← hopt, policyBellmanOp_policyCost hp g hα₀ hα₁ μ, hopt, optBellmanOp_optCost hp g hα₀ hα₁]

/-- Stationary policy optimality characterization $T_\mu J_\mu = T J_\mu \iff \mu$ is optimal
(Equation 1.6). -/
theorem optBellmanOp_policyCost_iff {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    (g : (x : X) → U x → X → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : (x : X) → U x) :
    policyBellmanOp p g α μ (policyCost p g α μ) = optBellmanOp p g α (policyCost p g α μ) ↔
      IsOptimalPolicy p g α μ := by
  rw [isOptimalPolicy_iff]
  constructor
  · intro h
    rw [policyBellmanOp_policyCost hp g hα₀ hα₁ μ] at h
    exact eq_optCost_of_fixedPt hp g hα₀ hα₁ h.symm
  · intro hopt
    rw [policyBellmanOp_policyCost hp g hα₀ hα₁ μ, hopt, optBellmanOp_optCost hp g hα₀ hα₁]

/-- Classical off-line policy iteration sequence $\{\mu^k\}$ satisfying
$T_{\mu^{k+1}} J_{\mu^k} = T J_{\mu^k}$ at every iteration $k$ (Equations 1.7–1.8). -/
def IsClassicalPI (p : (x : X) → U x → X → ℝ) (g : (x : X) → U x → X → ℝ)
    (α : ℝ) (μ : ℕ → (x : X) → U x) : Prop :=
  ∀ k : ℕ, policyBellmanOp p g α (μ (k + 1)) (policyCost p g α (μ k)) =
    optBellmanOp p g α (policyCost p g α (μ k))

/-- Classical policy iteration produces a monotonically nonincreasing sequence of cost vectors
$J_{\mu^{k+1}} \le J_{\mu^k}$. -/
theorem IsClassicalPI.antitone_policyCost {p : (x : X) → U x → X → ℝ} (hp : IsTransitionProb p)
    {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {μ : ℕ → (x : X) → U x} (hpi : IsClassicalPI p g α μ) :
    Antitone (fun k ↦ policyCost p g α (μ k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  refine policyCost_le_of_bellman_le hp g hα₀ hα₁ (μ (k + 1)) ?_
  rw [hpi k]
  calc
    optBellmanOp p g α (policyCost p g α (μ k)) ≤
        policyBellmanOp p g α (μ k) (policyCost p g α (μ k)) :=
      optBellmanOp_le_policyBellmanOp p g α (μ k) (policyCost p g α (μ k))
    _ = policyCost p g α (μ k) :=
      policyBellmanOp_policyCost hp g hα₀ hα₁ (μ k)

/-- Classical policy iteration converges in finitely many iterations to an optimal policy. -/
theorem IsClassicalPI.finite_convergence_optimal {p : (x : X) → U x → X → ℝ}
    (hp : IsTransitionProb p) {g : (x : X) → U x → X → ℝ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {μ : ℕ → (x : X) → U x} (hpi : IsClassicalPI p g α μ) :
    ∃ k₀ : ℕ, (∀ k ≥ k₀, policyCost p g α (μ k) = policyCost p g α (μ k₀)) ∧
      IsOptimalPolicy p g α (μ k₀) := by
  have hanti := hpi.antitone_policyCost hp hα₀ hα₁
  have hfin : (Set.range (fun k : ℕ ↦ policyCost p g α (μ k))).Finite :=
    (Set.finite_range (policyCost p g α)).subset
      (Set.range_comp_subset_range μ (policyCost p g α))
  obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ := hfin.exists_minimal (Set.range_nonempty _)
  have hconst : ∀ k ≥ k₀, policyCost p g α (μ k) = policyCost p g α (μ k₀) := fun k hk ↦
    le_antisymm (hanti hk) (hk₀ ⟨k, rfl⟩ (hanti hk))
  refine ⟨k₀, hconst, ?_⟩
  rw [← optBellmanOp_policyCost_iff hp g hα₀ hα₁ (μ k₀)]
  have hcost_eq : policyCost p g α (μ (k₀ + 1)) = policyCost p g α (μ k₀) :=
    hconst (k₀ + 1) (Nat.le_succ k₀)
  calc
    policyBellmanOp p g α (μ k₀) (policyCost p g α (μ k₀)) =
        policyCost p g α (μ k₀) := policyBellmanOp_policyCost hp g hα₀ hα₁ (μ k₀)
    _ = policyCost p g α (μ (k₀ + 1)) := hcost_eq.symm
    _ = policyBellmanOp p g α (μ (k₀ + 1)) (policyCost p g α (μ (k₀ + 1))) :=
        (policyBellmanOp_policyCost hp g hα₀ hα₁ (μ (k₀ + 1))).symm
    _ = policyBellmanOp p g α (μ (k₀ + 1)) (policyCost p g α (μ k₀)) := by rw [hcost_eq]
    _ = optBellmanOp p g α (policyCost p g α (μ k₀)) := hpi k₀

end BellmanEquationsAndOptimality

end Papers.arxiv_2106_00746
