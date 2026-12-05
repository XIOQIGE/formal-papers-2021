module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Gangqiang Li,
   Shengli Zhang, and Xiaohui Lin, "Detection of Insider Attacks in Distributed Projected
   Subgradient Algorithms", arXiv:2101.06917 (v1), https://arxiv.org/abs/2101.06917. Original
   paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Core Definitions for Distributed Projected Subgradient Insider-Attack Detection

Shared structures and core predicates for Wu, Li, Zhang, and Lin,
*"Detection of Insider Attacks in Distributed Projected Subgradient Algorithms"*
(`arXiv:2101.06917v1`).
-/

public section

open Filter Finset
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2101_06917

/-! ### 1. Time-Varying Multi-Agent Networks and DPS Dynamics (Section II) -/

/-- A time-varying undirected communication network on vertex set `V`, pairing a
time-indexed simple graph `adj t` (`t ≥ 1`) with a weighted adjacency matrix `weight t` whose
off-diagonal entries vanish outside `adj t`. -/
@[ext]
structure TimeVaryingNetwork (V : Type*) where
  /-- Undirected communication graph `𝒢(t) = (𝒱, ℰ(t))` at iteration `t`. -/
  adj : ℕ → SimpleGraph V
  /-- Weighted adjacency matrix `A(t) ∈ ℝ^{n × n}` at iteration `t`. -/
  weight : ℕ → Matrix V V ℝ
  /-- Off-diagonal entries vanish outside `(adj t).Adj`. -/
  weight_eq_zero_of_not_adj : ∀ t : ℕ, 1 ≤ t → ∀ i j : V, i ≠ j → ¬ (adj t).Adj i j →
    weight t i j = 0

/-- Union simple graph `(𝒱, ⋃_{ℓ=1}^{B} ℰ(t + ℓ))` over a `B`-step window starting after `t`. -/
@[expose] def unionGraphFrom {V : Type*} (G : ℕ → SimpleGraph V) (t B : ℕ) : SimpleGraph V where
  Adj u v := ∃ l ∈ Finset.Icc 1 B, (G (t + l)).Adj u v
  symm := ⟨fun _ _ ⟨l, hl, hadj⟩ ↦ ⟨l, hl, (G (t + l)).symm.symm _ _ hadj⟩⟩
  loopless := ⟨fun _ ⟨l, _, hadj⟩ ↦ (G (t + l)).loopless.irrefl _ hadj⟩

/-- Definitional unfolding of `unionGraphFrom`. -/
theorem unionGraphFrom_def {V : Type*} (G : ℕ → SimpleGraph V) (t B : ℕ) :
    unionGraphFrom G t B =
      { Adj := fun u v ↦ ∃ l ∈ Finset.Icc 1 B, (G (t + l)).Adj u v
        symm := ⟨fun _ _ ⟨l, hl, hadj⟩ ↦ ⟨l, hl, (G (t + l)).symm.symm _ _ hadj⟩⟩
        loopless := ⟨fun _ ⟨l, _, hadj⟩ ↦ (G (t + l)).loopless.irrefl _ hadj⟩ } := rfl

@[simp, grind =]
theorem unionGraphFrom_adj {V : Type*} (G : ℕ → SimpleGraph V) (t B : ℕ) (u v : V) :
    (unionGraphFrom G t B).Adj u v ↔ ∃ l ∈ Finset.Icc 1 B, (G (t + l)).Adj u v := Iff.rfl

/-- Assumption 1: uniform positive edge weight `ζ ∈ (0, 1)`, symmetric
doubly stochastic weight matrices `A(t)`, and `B₀`-periodic connectivity for all `t ≥ 1`. -/
def IsPeriodicNetwork {V : Type*} [Fintype V] [DecidableEq V]
    (net : TimeVaryingNetwork V) (ζ : ℝ) (B₀ : ℕ) : Prop :=
  (0 < ζ ∧ ζ < 1) ∧ 1 ≤ B₀ ∧
    (∀ t : ℕ, 1 ≤ t → ∀ i j : V, (net.adj t).Adj i j → ζ ≤ net.weight t i j) ∧
    (∀ t : ℕ, 1 ≤ t → net.weight t ∈ doublyStochastic ℝ V) ∧
    (∀ t : ℕ, 1 ≤ t → (net.weight t).IsSymm) ∧
    (∀ t : ℕ, 1 ≤ t → (unionGraphFrom net.adj t B₀).Connected)

/-- Definitional unfolding of `IsPeriodicNetwork`. -/
theorem isPeriodicNetwork_def {V : Type*} [Fintype V] [DecidableEq V]
    (net : TimeVaryingNetwork V) (ζ : ℝ) (B₀ : ℕ) :
    IsPeriodicNetwork net ζ B₀ =
      ((0 < ζ ∧ ζ < 1) ∧ 1 ≤ B₀ ∧
        (∀ t : ℕ, 1 ≤ t → ∀ i j : V, (net.adj t).Adj i j → ζ ≤ net.weight t i j) ∧
        (∀ t : ℕ, 1 ≤ t → net.weight t ∈ doublyStochastic ℝ V) ∧
        (∀ t : ℕ, 1 ≤ t → (net.weight t).IsSymm) ∧
        (∀ t : ℕ, 1 ≤ t → (unionGraphFrom net.adj t B₀).Connected)) := by
  unfold IsPeriodicNetwork; rfl

/-- Repaired Assumption 1: `IsPeriodicNetwork` augmented with the uniform self-loop lower bound
`ζ ≤ net.weight t i i` for all `t ≥ 1` and `i : V`. -/
def IsPeriodicNetworkWithSelfLoops {V : Type*} [Fintype V] [DecidableEq V]
    (net : TimeVaryingNetwork V) (ζ : ℝ) (B₀ : ℕ) : Prop :=
  IsPeriodicNetwork net ζ B₀ ∧ ∀ t : ℕ, 1 ≤ t → ∀ i : V, ζ ≤ net.weight t i i

/-- Definitional unfolding of `IsPeriodicNetworkWithSelfLoops`. -/
theorem isPeriodicNetworkWithSelfLoops_def {V : Type*} [Fintype V] [DecidableEq V]
    (net : TimeVaryingNetwork V) (ζ : ℝ) (B₀ : ℕ) :
    IsPeriodicNetworkWithSelfLoops net ζ B₀ =
      (IsPeriodicNetwork net ζ B₀ ∧ ∀ t : ℕ, 1 ≤ t → ∀ i : V, ζ ≤ net.weight t i i) := by
  unfold IsPeriodicNetworkWithSelfLoops; rfl

/-- Cooperative constrained convex optimization problem:
minimize `f(x) = (1 / n) * ∑ i, f_i(x)` subject to `x ∈ X ⊆ ℝ^d`. -/
@[ext]
structure DistributedConvexProblem (V : Type*) (d : ℕ) where
  /-- Common nonempty closed convex constraint set `X ⊆ ℝ^d`. -/
  constraintSet : Set (EuclideanSpace ℝ (Fin d))
  /-- Local convex objective function `f_i : ℝ^d → ℝ` known to agent `i`. -/
  localObj : V → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Nonemptiness of the feasible set `X`. -/
  nonempty_constraint : constraintSet.Nonempty
  /-- Closedness of the feasible set `X`. -/
  isClosed_constraint : IsClosed constraintSet
  /-- Convexity of the feasible set `X`. -/
  convex_constraint : Convex ℝ constraintSet
  /-- Global convexity of each local objective `f_i` on `ℝ^d`. -/
  convexOn_localObj : ∀ i : V, ConvexOn ℝ Set.univ (localObj i)

/-- Global objective function `f(x) = (1 / n) * ∑ i, f_i(x)`. -/
noncomputable def globalObj {V : Type*} [Fintype V] {d : ℕ}
    (prob : DistributedConvexProblem V d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, prob.localObj i x

/-- Definitional unfolding of `globalObj`. -/
theorem globalObj_def {V : Type*} [Fintype V] {d : ℕ}
    (prob : DistributedConvexProblem V d) (x : EuclideanSpace ℝ (Fin d)) :
    globalObj prob x = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, prob.localObj i x := by
  unfold globalObj; rfl

/-- Optimal objective value `f^\star = \inf_{x ∈ X} f(x)` of `\label{eq:opt}`. -/
noncomputable def optimalValue {V : Type*} [Fintype V] {d : ℕ}
    (prob : DistributedConvexProblem V d) : ℝ :=
  sInf (globalObj prob '' prob.constraintSet)

/-- Definitional unfolding of `optimalValue`. -/
theorem optimalValue_def {V : Type*} [Fintype V] {d : ℕ}
    (prob : DistributedConvexProblem V d) :
    optimalValue prob = sInf (globalObj prob '' prob.constraintSet) := by
  unfold optimalValue; rfl

/-- Neighbor fusion step `\bar{x}_i(t) = ∑_j A_{ij}(t) x_j(t)`. -/
noncomputable def neighborFusion {V : Type*} [Fintype V] {d : ℕ} (A : Matrix V V ℝ)
    (x : V → EuclideanSpace ℝ (Fin d)) (i : V) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : V, A i j • x j

/-- Definitional unfolding of `neighborFusion`. -/
theorem neighborFusion_def {V : Type*} [Fintype V] {d : ℕ} (A : Matrix V V ℝ)
    (x : V → EuclideanSpace ℝ (Fin d)) (i : V) :
    neighborFusion A x i = ∑ j : V, A i j • x j := by
  unfold neighborFusion; rfl

@[simp, grind =]
theorem neighborFusion_apply {V : Type*} [Fintype V] {d : ℕ} (A : Matrix V V ℝ)
    (x : V → EuclideanSpace ℝ (Fin d)) (i : V) :
    neighborFusion A x i = ∑ j : V, A i j • x j := by
  unfold neighborFusion; rfl

/-- Single projected subgradient step `P_X[\bar{x}_i(t) - γ(t) g_i(t)]`. -/
noncomputable def dpsStep {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (g xbar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Optimization.metricProj X (xbar - γ • g)

/-- Definitional unfolding of `dpsStep`. -/
theorem dpsStep_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (g xbar : EuclideanSpace ℝ (Fin d)) :
    dpsStep X γ g xbar = Optimization.metricProj X (xbar - γ • g) := by
  unfold dpsStep; rfl

@[simp, grind =]
theorem dpsStep_apply {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (g xbar : EuclideanSpace ℝ (Fin d)) :
    dpsStep X γ g xbar = Optimization.metricProj X (xbar - γ • g) := by
  unfold dpsStep; rfl

/-- A trajectory `(x, g)` follows the Distributed Projected Subgradient (DPS) protocol on `net`
for `prob` with step sizes `γ` if `x 1 i ∈ X` and for all `t ≥ 1`,
`g t i ∈ ∂ f_i(\bar{x}_i(t))` and `x (t + 1) i = P_X[\bar{x}_i(t) - γ(t) g_i(t)]`. -/
def IsDPSTrajectory {V : Type*} [Fintype V] {d : ℕ}
    (net : TimeVaryingNetwork V) (prob : DistributedConvexProblem V d)
    (γ : ℕ → ℝ) (x g : ℕ → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : V, x 1 i ∈ prob.constraintSet) ∧
    (∀ t : ℕ, 1 ≤ t → ∀ i : V,
      g t i ∈ Optimization.hilbertSubdiff (prob.localObj i)
        (neighborFusion (net.weight t) (x t) i)) ∧
    (∀ t : ℕ, 1 ≤ t → ∀ i : V,
      x (t + 1) i = dpsStep prob.constraintSet (γ t) (g t i)
        (neighborFusion (net.weight t) (x t) i))

/-- Definitional unfolding of `IsDPSTrajectory`. -/
theorem isDPSTrajectory_def {V : Type*} [Fintype V] {d : ℕ}
    (net : TimeVaryingNetwork V) (prob : DistributedConvexProblem V d)
    (γ : ℕ → ℝ) (x g : ℕ → V → EuclideanSpace ℝ (Fin d)) :
    IsDPSTrajectory net prob γ x g =
      ((∀ i : V, x 1 i ∈ prob.constraintSet) ∧
        (∀ t : ℕ, 1 ≤ t → ∀ i : V,
          g t i ∈ Optimization.hilbertSubdiff (prob.localObj i)
            (neighborFusion (net.weight t) (x t) i)) ∧
        (∀ t : ℕ, 1 ≤ t → ∀ i : V,
          x (t + 1) i = dpsStep prob.constraintSet (γ t) (g t i)
            (neighborFusion (net.weight t) (x t) i))) := by
  unfold IsDPSTrajectory; rfl

/-! ### 2. Insider Data-Injection Attack Structures (Section II-A) -/

/-- Bipartition `𝒱 = 𝒱_t ⊔ 𝒱_m` of the agent set into trustworthy agents `trustworthy` and
malicious attackers `malicious`. -/
@[ext]
structure AgentPartition (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Set `𝒱_t` of trustworthy agents. -/
  trustworthy : Finset V
  /-- Set `𝒱_m` of malicious agents (attackers). -/
  malicious : Finset V
  /-- Disjointness of `𝒱_t` and `𝒱_m`. -/
  disjoint : Disjoint trustworthy malicious
  /-- Covering property `𝒱_t ∪ 𝒱_m = 𝒱`. -/
  union_eq : trustworthy ∪ malicious = Finset.univ

/-- Joint trajectory predicate for the DPS protocol under an insider data-injection attack: for
all `t ≥ 1`, every trustworthy agent `i ∈ 𝒱_t`
performs the projected subgradient step with `g t i ∈ ∂ f_i(\bar{x}_i(t))`, while every malicious
agent `j ∈ 𝒱_m` broadcasts `x_j(t) = α + r_j(t)`. -/
def IsAttackTrajectory {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (net : TimeVaryingNetwork V) (prob : DistributedConvexProblem V d)
    (part : AgentPartition V) (γ : ℕ → ℝ)
    (α : EuclideanSpace ℝ (Fin d)) (r x g : ℕ → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t : ℕ, 1 ≤ t → ∀ i ∈ part.trustworthy,
    g t i ∈ Optimization.hilbertSubdiff (prob.localObj i)
      (neighborFusion (net.weight t) (x t) i)) ∧
  (∀ t : ℕ, 1 ≤ t → ∀ i ∈ part.trustworthy,
    x (t + 1) i = dpsStep prob.constraintSet (γ t) (g t i)
      (neighborFusion (net.weight t) (x t) i)) ∧
  (∀ t : ℕ, 1 ≤ t → ∀ j ∈ part.malicious,
    x t j = α + r t j)

/-- Definitional unfolding of `IsAttackTrajectory`. -/
theorem isAttackTrajectory_def {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (net : TimeVaryingNetwork V) (prob : DistributedConvexProblem V d)
    (part : AgentPartition V) (γ : ℕ → ℝ)
    (α : EuclideanSpace ℝ (Fin d)) (r x g : ℕ → V → EuclideanSpace ℝ (Fin d)) :
    IsAttackTrajectory net prob part γ α r x g =
      ((∀ t : ℕ, 1 ≤ t → ∀ i ∈ part.trustworthy,
        g t i ∈ Optimization.hilbertSubdiff (prob.localObj i)
          (neighborFusion (net.weight t) (x t) i)) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ i ∈ part.trustworthy,
        x (t + 1) i = dpsStep prob.constraintSet (γ t) (g t i)
          (neighborFusion (net.weight t) (x t) i)) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ j ∈ part.malicious,
        x t j = α + r t j)) := by
  unfold IsAttackTrajectory; rfl

/-- Assumption 2: there exist `1 ≤ B₁, B₂` such that for all `t ≥ 1`,
(1) the composite induced subgraph `(𝒱_t, ⋃_{ℓ=t+1}^{t+B₁} ℰ(𝒱_t; ℓ))` is connected, and
(2) some edge in `⋃_{ℓ=0}^{B₂-1} ℰ(t + ℓ)` connects `𝒱_t` to `𝒱_m`. -/
def IsAttackConnected {V : Type*} [Fintype V] [DecidableEq V]
    (net : TimeVaryingNetwork V) (part : AgentPartition V) (B₁ B₂ : ℕ) : Prop :=
  1 ≤ B₁ ∧ 1 ≤ B₂ ∧
    (∀ t : ℕ, 1 ≤ t →
      (unionGraphFrom (fun s ↦ (net.adj s).induce (part.trustworthy : Set V)) t B₁).Connected) ∧
    (∀ t : ℕ, 1 ≤ t →
      ∃ l ∈ Finset.range B₂, ∃ i ∈ part.trustworthy, ∃ j ∈ part.malicious,
        (net.adj (t + l)).Adj i j)

/-- Definitional unfolding of `IsAttackConnected`. -/
theorem isAttackConnected_def {V : Type*} [Fintype V] [DecidableEq V]
    (net : TimeVaryingNetwork V) (part : AgentPartition V) (B₁ B₂ : ℕ) :
    IsAttackConnected net part B₁ B₂ =
      (1 ≤ B₁ ∧ 1 ≤ B₂ ∧
        (∀ t : ℕ, 1 ≤ t →
          (unionGraphFrom (fun s ↦ (net.adj s).induce (part.trustworthy : Set V)) t B₁).Connected) ∧
        (∀ t : ℕ, 1 ≤ t →
          ∃ l ∈ Finset.range B₂, ∃ i ∈ part.trustworthy, ∃ j ∈ part.malicious,
            (net.adj (t + l)).Adj i j)) := by
  unfold IsAttackConnected; rfl

/-! ### 3. Mismatched Prior Test Scenarios (Table 1) -/

/-- Uniform hypercube prior distribution `\boldsymbol{\beta} \sim \mathcal{U}[\mathrm{low},
\mathrm{high}]^d`. -/
@[ext]
structure UniformBoxScenario where
  /-- Lower endpoint of each coordinate's uniform interval. -/
  low : ℝ
  /-- Upper endpoint of each coordinate's uniform interval. -/
  high : ℝ
  /-- Non-degeneracy condition `low < high`. -/
  low_lt_high : low < high

end Papers.arxiv_2101_06917
