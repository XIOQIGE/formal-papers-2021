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

public import Papers.arxiv_2101_06917.Defs

import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Asynchronous Gossip Matrices and Insider Attack Block-Contraction Model

This module formalizes Section II-A (`\label{alg:1}`,
and the block-contraction machinery for `\label{fact:att}`) of Wu, Li, Zhang, and Lin,
*"Detection of Insider Attacks in Distributed Projected Subgradient Algorithms"*
(`arXiv:2101.06917v1`), using standard Lean axioms:

1. **Agent partition and pairwise gossip matrices (`AgentPartition`, `gossipMatrix`,
   `expectedGossipMatrix_eq_sum`)**:
   bipartition $\mathcal{V} = \mathcal{V}_t \sqcup \mathcal{V}_m$ into trustworthy and
   malicious agents, pairwise symmetric doubly stochastic gossip matrices $\mathbf{W}^{(i,j)}$,
   and the exact expected transition matrix identity
   $\mathbb{E}[\mathbf{A}(t)] = \mathbf{I} - \frac{1}{2n}\boldsymbol{\Sigma} +
   \frac{\mathbf{P} + \mathbf{P}^\top}{2n}$.
2. **Stubborn data-injection attack trajectory and connectivity API (`IsAttackTrajectory`,
   `IsAttackConnected`)**:
   feasibility of iterates $t \ge 2$ in $X$ and nonemptiness of $\mathcal{V}_t$ and
   $\mathcal{V}_m$.
3. **Block-contraction machinery (`tendsto_zero_of_block_contraction`,
   `row_sum_contraction_over_block`, `attack_convergence_of_subgrad_bound`)**:
   general multi-step contraction estimates for sub-stochastic weight families and uniform
   subgradient bounds used to prove state-steering convergence.
-/

public section

namespace Papers.arxiv_2101_06917

open Filter Finset Topology
open scoped BigOperators Matrix InnerProductSpace

/-! ### 1. Agent Partition API and Pairwise Gossip Matrices (Algorithm 1) -/

section AgentPartitionAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem AgentPartition.mem_trustworthy_iff_notMem_malicious (part : AgentPartition V) {i : V} :
    i ∈ part.trustworthy ↔ i ∉ part.malicious := by
  constructor
  · intro hi hm
    exact Finset.disjoint_left.mp part.disjoint hi hm
  · intro hm
    have huniv : i ∈ part.trustworthy ∪ part.malicious := by
      rw [part.union_eq]
      exact Finset.mem_univ i
    exact (Finset.mem_union.mp huniv).resolve_right hm

theorem AgentPartition.mem_malicious_iff_notMem_trustworthy (part : AgentPartition V) {i : V} :
    i ∈ part.malicious ↔ i ∉ part.trustworthy :=
  ⟨fun hm ht ↦ (part.mem_trustworthy_iff_notMem_malicious.mp ht) hm,
   fun ht ↦ by_contra fun hm ↦ ht (part.mem_trustworthy_iff_notMem_malicious.mpr hm)⟩

theorem AgentPartition.card_add_card (part : AgentPartition V) :
    part.trustworthy.card + part.malicious.card = Fintype.card V := by
  rw [← Finset.card_union_of_disjoint part.disjoint, part.union_eq, Finset.card_univ]

end AgentPartitionAPI

section GossipMatrix

variable {V : Type*} [DecidableEq V]

/-- Pairwise gossip averaging matrix `W^{(i,j)} ∈ ℝ^{V × V}` for an interaction between agents `i`
and `j`: equals `1` when `i = j`, and averages coordinates `{i, j}` with weight
`1 / 2` while fixing all `u ∉ {i, j}` when `i ≠ j`. -/
noncomputable def gossipMatrix (i j : V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    if i = j then
      if u = v then (1 : ℝ) else 0
    else if (u = i ∨ u = j) ∧ (v = i ∨ v = j) then
      (1 / 2 : ℝ)
    else if u = v then
      1
    else
      0

/-- Definitional unfolding of `gossipMatrix`. -/
theorem gossipMatrix_def (i j : V) :
    gossipMatrix i j =
      Matrix.of fun u v ↦
        if i = j then
          if u = v then (1 : ℝ) else 0
        else if (u = i ∨ u = j) ∧ (v = i ∨ v = j) then
          (1 / 2 : ℝ)
        else if u = v then
          1
        else
          0 := by
  unfold gossipMatrix; rfl

@[simp, grind =]
theorem gossipMatrix_apply (i j u v : V) :
    gossipMatrix i j u v =
      if i = j then
        if u = v then (1 : ℝ) else 0
      else if (u = i ∨ u = j) ∧ (v = i ∨ v = j) then
        (1 / 2 : ℝ)
      else if u = v then
        1
      else
        0 := by
  unfold gossipMatrix; rfl

@[simp]
theorem gossipMatrix_self (i : V) : gossipMatrix i i = 1 := by
  ext u v
  simp [Matrix.one_apply]

theorem gossipMatrix_symm (i j : V) : (gossipMatrix i j).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, gossipMatrix_apply]
  split_ifs <;> tauto

theorem gossipMatrix_nonneg (i j u v : V) : 0 ≤ gossipMatrix i j u v := by
  simp only [gossipMatrix_apply]
  split_ifs <;> norm_num

theorem gossipMatrix_diag_ge_half (i j u : V) : (1 / 2 : ℝ) ≤ gossipMatrix i j u u := by
  simp only [gossipMatrix_apply]
  split_ifs <;> norm_num

theorem gossipMatrix_pos_ge_half {i j u v : V} (h : 0 < gossipMatrix i j u v) :
    (1 / 2 : ℝ) ≤ gossipMatrix i j u v := by
  simp only [gossipMatrix_apply] at h ⊢
  split_ifs at h ⊢ <;> linarith

theorem sum_row_gossipMatrix [Fintype V] (i j u : V) :
    ∑ v : V, gossipMatrix i j u v = 1 := by
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hui : u = i
    · subst hui
      have hsum : ∑ v : V, gossipMatrix u j u v =
          gossipMatrix u j u u + gossipMatrix u j u j := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u, j} : Finset V)), Finset.sum_pair hij]
        intro v _ hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [gossipMatrix_apply, hij, hv.1, hv.2, Ne.symm hv.1]
      rw [hsum]
      simp [gossipMatrix_apply, hij]
      norm_num
    · by_cases huj : u = j
      · subst huj
        have hji : u ≠ i := Ne.symm hij
        have hsum : ∑ v : V, gossipMatrix i u u v =
            gossipMatrix i u u i + gossipMatrix i u u u := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i, u} : Finset V)), Finset.sum_pair hij]
          intro v _ hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          simp [gossipMatrix_apply, hij, hv.1, hv.2, Ne.symm hv.2]
        rw [hsum]
        simp [gossipMatrix_apply, hij, hji]
        norm_num
      · have hsum : ∑ v : V, gossipMatrix i j u v = gossipMatrix i j u u := by
          refine Finset.sum_eq_single u (fun v _ hvu ↦ ?_) (fun hu ↦ absurd (Finset.mem_univ u) hu)
          simp [gossipMatrix_apply, hij, hui, huj, hvu.symm]
        rw [hsum]
        simp [gossipMatrix_apply, hij, hui, huj]

theorem gossipMatrix_mem_doublyStochastic [Fintype V] (i j : V) :
    gossipMatrix i j ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨gossipMatrix_nonneg i j, sum_row_gossipMatrix i j, fun v ↦ ?_⟩
  simpa only [(gossipMatrix_symm i j).apply] using sum_row_gossipMatrix i j v

/-- **Expected gossip transition matrix (`\label{alg:1}`, Section V)**:
when agent `i ∈ V` wakes up uniformly with probability `1 / n` and selects `j ∈ V` with
probability `P_{ij}` (`P_{ii} = 0`, `∑_j P_{ij} = 1`), the expected pairwise gossip matrix equals
`I - (1 / (2n)) Σ + (1 / (2n)) (P + Pᵀ)` where `Σ = diag(∑_j (P_{ij} + P_{ji}))`. -/
theorem expectedGossipMatrix_eq_sum [Fintype V] (P : Matrix V V ℝ)
    (hdiag : ∀ i : V, P i i = 0) (hrow : ∀ i : V, ∑ j : V, P i j = 1) :
    (Fintype.card V : ℝ)⁻¹ • ∑ i : V, ∑ j : V, P i j • gossipMatrix i j =
      1 - (2 * (Fintype.card V : ℝ))⁻¹ •
          Matrix.diagonal (fun u : V ↦ ∑ v : V, (P u v + P v u)) +
        (2 * (Fintype.card V : ℝ))⁻¹ • (P + Pᵀ) := by
  ext u v
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (@Fintype.card_pos V _ ⟨u⟩)
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  rcases eq_or_ne u v with rfl | huv
  · have hterm : ∀ i j : V, P i j * gossipMatrix i j u u =
        P i j - (if i = u then (1 / 2 : ℝ) * P u j else 0) -
          (if j = u then (1 / 2 : ℝ) * P i u else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [hdiag i, zero_mul, zero_sub]
        split_ifs with hiu
        · subst hiu; simp [hdiag]
        · ring
      · simp only [gossipMatrix_apply, hij, ↓reduceIte]
        by_cases hiu : i = u
        · subst hiu
          have hju : j ≠ i := Ne.symm hij
          simp [hju]; ring
        · by_cases hju : j = u
          · rw [hju]
            simp only [hiu, ↓reduceIte, or_true, and_self]
            ring
          · simp [hiu, hju, Ne.symm hiu, Ne.symm hju]
    have hsum1 : ∑ i : V, ∑ j : V, P i j = (Fintype.card V : ℝ) := by simp [hrow]
    have hsum2 : ∑ i : V, ∑ j : V, (if i = u then (1 / 2 : ℝ) * P u j else 0) =
        (1 / 2 : ℝ) * ∑ j : V, P u j := by
      rw [Finset.sum_eq_single u]
      · simp [Finset.mul_sum]
      · intro i _ hiu; simp [hiu]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have hsum3 : ∑ i : V, ∑ j : V, (if j = u then (1 / 2 : ℝ) * P i u else 0) =
        (1 / 2 : ℝ) * ∑ i : V, P i u := by
      rw [Finset.sum_comm, Finset.sum_eq_single u]
      · simp [Finset.mul_sum]
      · intro j _ hju; simp [hju]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have htot : ∑ i : V, ∑ j : V, P i j * gossipMatrix i j u u =
        (Fintype.card V : ℝ) - (1 / 2 : ℝ) * ∑ w : V, (P u w + P w u) := by
      simp_rw [hterm, Finset.sum_sub_distrib, hsum1, hsum2, hsum3, Finset.sum_add_distrib]
      ring
    rw [htot]
    simp only [hdiag u, ↓reduceIte]
    field_simp [hn_pos.ne']
    ring
  · have hterm : ∀ i j : V, P i j * gossipMatrix i j u v =
        (if i = u ∧ j = v then (1 / 2 : ℝ) * P u v else 0) +
          (if i = v ∧ j = u then (1 / 2 : ℝ) * P v u else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [hdiag i, zero_mul]
        split_ifs with h1 h2 h2
        · exact absurd (h1.1.symm.trans h1.2) huv
        · exact absurd (h1.1.symm.trans h1.2) huv
        · exact absurd (h2.2.symm.trans h2.1) huv
        · ring
      · simp only [gossipMatrix_apply, hij, ↓reduceIte, huv, ↓reduceIte]
        by_cases h1 : i = u ∧ j = v
        · rcases h1 with ⟨rfl, rfl⟩; simp [huv.symm]; ring
        · by_cases h2 : i = v ∧ j = u
          · rcases h2 with ⟨rfl, rfl⟩; simp [huv]; ring
          · have hcond : ¬ ((u = i ∨ u = j) ∧ (v = i ∨ v = j)) := by
              rintro ⟨rfl | rfl, rfl | rfl⟩
              · exact huv rfl
              · exact h1 ⟨rfl, rfl⟩
              · exact h2 ⟨rfl, rfl⟩
              · exact huv rfl
            simp [hcond, h1, h2]
    have hsum1 : ∑ i : V, ∑ j : V, (if i = u ∧ j = v then (1 / 2 : ℝ) * P u v else 0) =
        (1 / 2 : ℝ) * P u v := by
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro j _ hjv; simp [hjv]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro i _ hiu; exact Finset.sum_eq_zero fun j _ ↦ by simp [hiu]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have hsum2 : ∑ i : V, ∑ j : V, (if i = v ∧ j = u then (1 / 2 : ℝ) * P v u else 0) =
        (1 / 2 : ℝ) * P v u := by
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro j _ hju; simp [hju]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      · intro i _ hiv; exact Finset.sum_eq_zero fun j _ ↦ by simp [hiv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    have htot : ∑ i : V, ∑ j : V, P i j * gossipMatrix i j u v =
        (1 / 2 : ℝ) * (P u v + P v u) := by
      simp_rw [hterm, Finset.sum_add_distrib, hsum1, hsum2]
      ring
    rw [htot]
    simp only [huv, ↓reduceIte]
    field_simp [hn_pos.ne']
    ring

end GossipMatrix

/-! ### 2. Insider Data-Injection Attack Trajectory and Connectivity API -/

section AttackAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Characterization of `IsAttackTrajectory`. -/
@[simp, grind =]
theorem isAttackTrajectory_iff {d : ℕ} (net : TimeVaryingNetwork V)
    (prob : DistributedConvexProblem V d) (part : AgentPartition V) (γ : ℕ → ℝ)
    (α : EuclideanSpace ℝ (Fin d)) (r x g : ℕ → V → EuclideanSpace ℝ (Fin d)) :
    IsAttackTrajectory net prob part γ α r x g ↔
      (∀ t : ℕ, 1 ≤ t → ∀ i ∈ part.trustworthy,
        g t i ∈ Optimization.hilbertSubdiff (prob.localObj i)
          (neighborFusion (net.weight t) (x t) i)) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ i ∈ part.trustworthy,
        x (t + 1) i = dpsStep prob.constraintSet (γ t) (g t i)
          (neighborFusion (net.weight t) (x t) i)) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ j ∈ part.malicious,
        x t j = α + r t j) := by
  rw [isAttackTrajectory_def]

theorem IsAttackTrajectory.subgrad {d : ℕ} {net : TimeVaryingNetwork V}
    {prob : DistributedConvexProblem V d} {part : AgentPartition V} {γ : ℕ → ℝ}
    {α : EuclideanSpace ℝ (Fin d)} {r x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAttackTrajectory net prob part γ α r x g) (t : ℕ) (ht : 1 ≤ t)
    (i : V) (hi : i ∈ part.trustworthy) :
    g t i ∈ Optimization.hilbertSubdiff (prob.localObj i)
      (neighborFusion (net.weight t) (x t) i) := by
  rw [isAttackTrajectory_iff] at htraj
  exact htraj.1 t ht i hi

theorem IsAttackTrajectory.step {d : ℕ} {net : TimeVaryingNetwork V}
    {prob : DistributedConvexProblem V d} {part : AgentPartition V} {γ : ℕ → ℝ}
    {α : EuclideanSpace ℝ (Fin d)} {r x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAttackTrajectory net prob part γ α r x g) (t : ℕ) (ht : 1 ≤ t)
    (i : V) (hi : i ∈ part.trustworthy) :
    x (t + 1) i = dpsStep prob.constraintSet (γ t) (g t i)
      (neighborFusion (net.weight t) (x t) i) := by
  rw [isAttackTrajectory_iff] at htraj
  exact htraj.2.1 t ht i hi

theorem IsAttackTrajectory.malicious_eq {d : ℕ} {net : TimeVaryingNetwork V}
    {prob : DistributedConvexProblem V d} {part : AgentPartition V} {γ : ℕ → ℝ}
    {α : EuclideanSpace ℝ (Fin d)} {r x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAttackTrajectory net prob part γ α r x g) (t : ℕ) (ht : 1 ≤ t)
    (j : V) (hj : j ∈ part.malicious) :
    x t j = α + r t j := by
  rw [isAttackTrajectory_iff] at htraj
  exact htraj.2.2 t ht j hj

/-- Every trustworthy iterate `x t i` for `t ≥ 2` lies in `prob.constraintSet`. -/
theorem IsAttackTrajectory.mem_constraintSet_of_two_le {d : ℕ} {net : TimeVaryingNetwork V}
    {prob : DistributedConvexProblem V d} {part : AgentPartition V} {γ : ℕ → ℝ}
    {α : EuclideanSpace ℝ (Fin d)} {r x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAttackTrajectory net prob part γ α r x g) {t : ℕ} (ht : 2 ≤ t)
    {i : V} (hi : i ∈ part.trustworthy) : x t i ∈ prob.constraintSet := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [show m + 2 = (m + 1) + 1 by omega, htraj.step (m + 1) (by omega) i hi, dpsStep_apply]
  exact Optimization.metricProj_mem prob.nonempty_constraint prob.isClosed_constraint
    prob.convex_constraint _

/-- Characterization of `IsAttackConnected`. -/
@[simp, grind =]
theorem isAttackConnected_iff (net : TimeVaryingNetwork V) (part : AgentPartition V)
    (B₁ B₂ : ℕ) :
    IsAttackConnected net part B₁ B₂ ↔
      1 ≤ B₁ ∧ 1 ≤ B₂ ∧
        (∀ t : ℕ, 1 ≤ t →
          (unionGraphFrom (fun s ↦ (net.adj s).induce (part.trustworthy : Set V)) t B₁).Connected) ∧
        (∀ t : ℕ, 1 ≤ t →
          ∃ l ∈ Finset.range B₂, ∃ i ∈ part.trustworthy, ∃ j ∈ part.malicious,
            (net.adj (t + l)).Adj i j) := by
  rw [isAttackConnected_def]

theorem IsAttackConnected.one_le_B₁ {net : TimeVaryingNetwork V} {part : AgentPartition V}
    {B₁ B₂ : ℕ} (h : IsAttackConnected net part B₁ B₂) : 1 ≤ B₁ := by
  rw [isAttackConnected_iff] at h
  exact h.1

theorem IsAttackConnected.one_le_B₂ {net : TimeVaryingNetwork V} {part : AgentPartition V}
    {B₁ B₂ : ℕ} (h : IsAttackConnected net part B₁ B₂) : 1 ≤ B₂ := by
  rw [isAttackConnected_iff] at h
  exact h.2.1

theorem IsAttackConnected.nonempty_trustworthy {net : TimeVaryingNetwork V}
    {part : AgentPartition V} {B₁ B₂ : ℕ} (h : IsAttackConnected net part B₁ B₂) :
    part.trustworthy.Nonempty := by
  rw [isAttackConnected_iff] at h
  obtain ⟨⟨i, hi⟩⟩ := (h.2.2.1 1 le_rfl).nonempty
  exact ⟨i, by simpa using hi⟩

theorem IsAttackConnected.nonempty_malicious {net : TimeVaryingNetwork V}
    {part : AgentPartition V} {B₁ B₂ : ℕ} (h : IsAttackConnected net part B₁ B₂) :
    part.malicious.Nonempty := by
  rw [isAttackConnected_iff] at h
  obtain ⟨_, _, _, _, j, hj, _⟩ := h.2.2.2 1 le_rfl
  exact ⟨j, hj⟩

end AttackAPI

/-! ### 3. Block-Contraction Machinery for State-Steering Convergence (Fact 2) -/

section BlockContraction

private lemma walk_exists_adj_crossing {W : Type*} {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) {P : W → Prop} (hu : P u) (hv : ¬ P v) :
    ∃ a b : W, G.Adj a b ∧ P a ∧ ¬ P b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab q ih =>
    by_cases hb : P b
    · exact ih hb hv
    · exact ⟨a, b, hab, hu, hb⟩

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Multi-step geometric contraction with vanishing additive perturbations forces convergence to
`0`. -/
theorem tendsto_zero_of_block_contraction {M δ : ℕ → ℝ} {L T₀ : ℕ} {θ : ℝ}
    (hL : 1 ≤ L) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hM_nn : ∀ t : ℕ, T₀ ≤ t → 0 ≤ M t)
    (hstep : ∀ t : ℕ, T₀ ≤ t → M (t + L) ≤ θ * M t + δ t)
    (hδ_lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto M atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hδ_lim ⊢
  intro η hη
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  obtain ⟨T₁, hT₁⟩ := hδ_lim ((1 - θ) * η / 2) (by positivity)
  let T₀' : ℕ := max T₁ T₀
  have hT₀'_geT₀ : T₀ ≤ T₀' := le_max_right T₁ T₀
  have hT₀'_geT₁ : T₁ ≤ T₀' := le_max_left T₁ T₀
  have hδ_small : ∀ t : ℕ, T₀' ≤ t → δ t ≤ (1 - θ) * η / 2 := fun t ht ↦ by
    have hd := hT₁ t (hT₀'_geT₁.trans ht)
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  let I₀ : Finset ℕ := Finset.Icc T₀' (T₀' + L - 1)
  have hI₀_ne : I₀.Nonempty := ⟨T₀', Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let M₀ : ℝ := I₀.sup' hI₀_ne M
  have hM₀_nn : 0 ≤ M₀ :=
    (hM_nn T₀' hT₀'_geT₀).trans (Finset.le_sup' M (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hblock : ∀ m r : ℕ, r < L → M (T₀' + m * L + r) ≤ θ ^ m * M₀ + η / 2 := by
    intro m
    induction m with
    | zero =>
      intro r hr
      simp only [zero_mul, add_zero, pow_zero, one_mul]
      have hmem : T₀' + r ∈ I₀ := Finset.mem_Icc.mpr ⟨Nat.le_add_right T₀' r, by omega⟩
      exact (Finset.le_sup' M hmem).trans (by linarith)
    | succ m ih =>
      intro r hr
      have heq : T₀' + (m + 1) * L + r = (T₀' + m * L + r) + L := by ring
      rw [heq]
      have hgeT₀ : T₀ ≤ T₀' + m * L + r := by omega
      have hgeT₀' : T₀' ≤ T₀' + m * L + r := by omega
      calc M ((T₀' + m * L + r) + L)
          ≤ θ * M (T₀' + m * L + r) + δ (T₀' + m * L + r) := hstep _ hgeT₀
        _ ≤ θ * (θ ^ m * M₀ + η / 2) + (1 - θ) * η / 2 :=
            add_le_add (mul_le_mul_of_nonneg_left (ih r hr) hθ0) (hδ_small _ hgeT₀')
        _ = θ ^ (m + 1) * M₀ + η / 2 := by rw [pow_succ']; ring
  have hpow_lim : Tendsto (fun m : ℕ ↦ θ ^ m * M₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const M₀
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hpow_lim (η / 2) (by positivity)
  refine ⟨T₀' + m₀ * L, fun t ht ↦ ?_⟩
  have hdiv_ge : m₀ ≤ (t - T₀') / L := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  have hrem_lt : (t - T₀') % L < L := Nat.mod_lt _ hL
  have hdecomp : t = T₀' + ((t - T₀') / L) * L + (t - T₀') % L := by
    have hdm := Nat.div_add_mod (t - T₀') L
    rw [mul_comm] at hdm
    omega
  have hpow_small : θ ^ ((t - T₀') / L) * M₀ < η / 2 := by
    have hd := hm₀ ((t - T₀') / L) hdiv_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hθ0 _) hM₀_nn)] at hd
    exact hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM_nn t (by omega)), hdecomp]
  linarith [hblock ((t - T₀') / L) ((t - T₀') % L) hrem_lt]

/-- Over a block of length `L = B₂ + |𝒱_t| (B₁ + 1)`, the recursive row-sum profile `u` of any
sub-stochastic weight family `W` with uniform self-loop and edge lower bounds `ζ'` and periodic
boundary leakage `≤ 1 - ζ'` contracts uniformly below `1 - ζ' ^ L` across `𝒱_t`. -/
theorem row_sum_contraction_over_block {V : Type*} [Fintype V] [DecidableEq V]
    {net : TimeVaryingNetwork V} {part : AgentPartition V} {B₁ B₂ : ℕ}
    (hB₁ : 1 ≤ B₁) (_hB₂ : 1 ≤ B₂)
    (hconn : ∀ t : ℕ, 1 ≤ t →
      (unionGraphFrom (fun s ↦ (net.adj s).induce (part.trustworthy : Set V)) t B₁).Connected)
    {ζ' : ℝ} (hζ'0 : 0 < ζ') (hζ'1 : ζ' < 1)
    {W : ℕ → V → V → ℝ}
    (hW_nn : ∀ {s : ℕ}, 1 ≤ s → ∀ i ∈ part.trustworthy, ∀ j ∈ part.trustworthy, 0 ≤ W s i j)
    (hW_row : ∀ {s : ℕ}, 1 ≤ s → ∀ i ∈ part.trustworthy, ∑ j ∈ part.trustworthy, W s i j ≤ 1)
    (hW_pos : ∀ {s : ℕ}, 1 ≤ s → ∀ i ∈ part.trustworthy, ∀ j ∈ part.trustworthy,
      (i = j ∨ (net.adj s).Adj i j) → ζ' ≤ W s i j)
    (hW_drop : ∀ {s : ℕ}, 1 ≤ s → ∃ l ∈ Finset.range B₂, ∃ i ∈ part.trustworthy,
      ∑ j ∈ part.trustworthy, W (s + l) i j ≤ 1 - ζ')
    (t₀ : ℕ) (ht₀ : 1 ≤ t₀) :
    let L : ℕ := B₂ + part.trustworthy.card * (B₁ + 1)
    ∃ u : ℕ → V → ℝ,
      (∀ i ∈ part.trustworthy, u 0 i = 1) ∧
      (∀ k : ℕ, ∀ i ∈ part.trustworthy,
        u (k + 1) i = ∑ j ∈ part.trustworthy, W (t₀ + k) i j * u k j) ∧
      (∀ k : ℕ, ∀ i ∈ part.trustworthy, 0 ≤ u k i ∧ u k i ≤ 1) ∧
      (∀ i ∈ part.trustworthy, u L i ≤ 1 - ζ' ^ L) := by
  classical
  intro L
  obtain ⟨u, hu0, hurec⟩ : ∃ u : ℕ → V → ℝ,
      (∀ i ∈ part.trustworthy, u 0 i = 1) ∧
      (∀ k : ℕ, ∀ i ∈ part.trustworthy,
        u (k + 1) i = ∑ j ∈ part.trustworthy, W (t₀ + k) i j * u k j) :=
    ⟨Nat.rec (fun _ ↦ 1) (fun k prev i ↦ ∑ j ∈ part.trustworthy, W (t₀ + k) i j * prev j),
      fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hubound : ∀ k : ℕ, ∀ i ∈ part.trustworthy, 0 ≤ u k i ∧ u k i ≤ 1 := by
    intro k
    induction k with
    | zero => intro i hi; simp [hu0 i hi]
    | succ k ih =>
      intro i hi
      rw [hurec k i hi]
      have htk : 1 ≤ t₀ + k := by omega
      refine ⟨Finset.sum_nonneg fun j hj ↦
        mul_nonneg (hW_nn htk i hi j hj) (ih j hj).1, ?_⟩
      calc ∑ j ∈ part.trustworthy, W (t₀ + k) i j * u k j
          ≤ ∑ j ∈ part.trustworthy, W (t₀ + k) i j * 1 :=
            Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_left (ih j hj).2 (hW_nn htk i hi j hj)
        _ = ∑ j ∈ part.trustworthy, W (t₀ + k) i j := by simp
        _ ≤ 1 := hW_row htk i hi
  have hstep_edge : ∀ k : ℕ, ∀ {i j : V}, i ∈ part.trustworthy → j ∈ part.trustworthy →
      ζ' ≤ W (t₀ + k) i j → u (k + 1) i ≤ 1 - ζ' * (1 - u k j) := by
    intro k i j hi hj hw
    have htk : 1 ≤ t₀ + k := by omega
    have hsplit : ∑ w ∈ part.trustworthy, W (t₀ + k) i w * u k w =
        W (t₀ + k) i j * u k j +
          ∑ w ∈ part.trustworthy.erase j, W (t₀ + k) i w * u k w :=
      (Finset.add_sum_erase _ _ hj).symm
    have herase_le : ∑ w ∈ part.trustworthy.erase j, W (t₀ + k) i w * u k w ≤
        (∑ w ∈ part.trustworthy, W (t₀ + k) i w) - W (t₀ + k) i j := by
      have herase_sum : ∑ w ∈ part.trustworthy.erase j, W (t₀ + k) i w =
          (∑ w ∈ part.trustworthy, W (t₀ + k) i w) - W (t₀ + k) i j :=
        eq_sub_of_add_eq' (Finset.add_sum_erase _ _ hj)
      rw [← herase_sum]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have hw_mem : w ∈ part.trustworthy := Finset.mem_of_mem_erase hw
      exact mul_le_of_le_one_right (hW_nn htk i hi w hw_mem) (hubound k w hw_mem).2
    have h1 : u (k + 1) i ≤ 1 - W (t₀ + k) i j * (1 - u k j) := by
      rw [hurec k i hi, hsplit]
      linarith [hW_row htk i hi]
    have h2 : ζ' * (1 - u k j) ≤ W (t₀ + k) i j * (1 - u k j) :=
      mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (hubound k j hj).2)
    linarith
  obtain ⟨S, hmemS⟩ : ∃ S : ℕ → Finset V,
      ∀ (k : ℕ) (i : V), i ∈ S k ↔ i ∈ part.trustworthy ∧ u k i ≤ 1 - ζ' ^ k :=
    ⟨fun k ↦ @Finset.filter V (fun i ↦ u k i ≤ 1 - ζ' ^ k)
      (Classical.decPred (fun i ↦ u k i ≤ 1 - ζ' ^ k)) part.trustworthy,
     fun k i ↦ @Finset.mem_filter V (fun i ↦ u k i ≤ 1 - ζ' ^ k)
      (Classical.decPred (fun i ↦ u k i ≤ 1 - ζ' ^ k)) part.trustworthy i⟩
  have hS_sub : ∀ k : ℕ, S k ⊆ part.trustworthy := fun k _ hi ↦ ((hmemS k _).mp hi).1
  have hS_step : ∀ k : ℕ, S k ⊆ S (k + 1) := by
    intro k i hi
    rw [hmemS k i] at hi
    rw [hmemS (k + 1) i]
    refine ⟨hi.1, ?_⟩
    have hself :=
      hstep_edge k hi.1 hi.1 (hW_pos (s := t₀ + k) (by omega) i hi.1 i hi.1 (Or.inl rfl))
    have hmul : ζ' ^ (k + 1) ≤ ζ' * (1 - u k i) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (by linarith [hi.2]) hζ'0.le
    linarith
  have hS_mono : Monotone S := monotone_nat_of_le_succ hS_step
  have hSB₂_ne : (S B₂).Nonempty := by
    obtain ⟨l, hlB₂, i₀, hi₀, hdrop⟩ := hW_drop ht₀
    have hl_lt : l < B₂ := Finset.mem_range.mp hlB₂
    have htl : 1 ≤ t₀ + l := by omega
    have hu_le : u (l + 1) i₀ ≤ 1 - ζ' := by
      rw [hurec l i₀ hi₀]
      calc ∑ j ∈ part.trustworthy, W (t₀ + l) i₀ j * u l j
          ≤ ∑ j ∈ part.trustworthy, W (t₀ + l) i₀ j * 1 :=
            Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_left (hubound l j hj).2 (hW_nn htl i₀ hi₀ j hj)
        _ = ∑ j ∈ part.trustworthy, W (t₀ + l) i₀ j := by simp
        _ ≤ 1 - ζ' := hdrop
    have hpow_le : ζ' ^ (l + 1) ≤ ζ' := by
      simpa using pow_le_pow_of_le_one hζ'0.le hζ'1.le (Nat.le_add_left 1 l)
    have hi₀_mem : i₀ ∈ S (l + 1) := (hmemS (l + 1) i₀).mpr ⟨hi₀, by linarith⟩
    exact ⟨i₀, hS_mono (by omega : l + 1 ≤ B₂) hi₀_mem⟩
  have hS_grow : ∀ k : ℕ, B₂ ≤ k → S k ≠ part.trustworthy →
      (S k).card < (S (k + (B₁ + 1))).card := by
    intro k hk hne
    have hsub_ne : (part.trustworthy \ S k).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hne
      exact Finset.Subset.antisymm (hS_sub k) (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    obtain ⟨u_out, hu_sdiff⟩ := hsub_ne
    obtain ⟨hu_Vt, hu_notS⟩ := Finset.mem_sdiff.mp hu_sdiff
    obtain ⟨v_in, hv_in⟩ := hSB₂_ne.mono (hS_mono hk)
    obtain ⟨p⟩ := (hconn (t₀ + k) (by omega)).preconnected ⟨u_out, hu_Vt⟩ ⟨v_in, hS_sub k hv_in⟩
    obtain ⟨a, b, hab, ha_not, hb_not⟩ :=
      walk_exists_adj_crossing p (P := fun w ↦ w.1 ∉ S k) hu_notS (not_not.mpr hv_in)
    have hb_in : b.1 ∈ S k := not_not.mp hb_not
    rw [unionGraphFrom_adj] at hab
    obtain ⟨l, hlIcc, hadj_ab⟩ := hab
    obtain ⟨_, hlB₁⟩ := Finset.mem_Icc.mp hlIcc
    have hb_u : u (k + l) b.1 ≤ 1 - ζ' ^ (k + l) :=
      ((hmemS (k + l) b.1).mp (hS_mono (Nat.le_add_right k l) hb_in)).2
    have hadj_raw : (net.adj (t₀ + k + l)).Adj a.1 b.1 := by
      simpa only [SimpleGraph.induce_adj, Nat.add_assoc] using hadj_ab
    have hw_ab : ζ' ≤ W (t₀ + (k + l)) a.1 b.1 := by
      simpa only [Nat.add_assoc] using
        hW_pos (s := t₀ + k + l) (by omega) a.1 a.2 b.1 b.2 (Or.inr hadj_raw)
    have ha_u : u (k + l + 1) a.1 ≤ 1 - ζ' ^ (k + l + 1) := by
      have h1 := hstep_edge (k + l) a.2 b.2 hw_ab
      have hmul : ζ' ^ (k + l + 1) ≤ ζ' * (1 - u (k + l) b.1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by linarith) hζ'0.le
      linarith
    have ha_in_end : a.1 ∈ S (k + (B₁ + 1)) :=
      hS_mono (by omega : k + l + 1 ≤ k + (B₁ + 1)) ((hmemS (k + l + 1) a.1).mpr ⟨a.2, ha_u⟩)
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (hS_mono (Nat.le_add_right k (B₁ + 1)))).mpr ⟨a.1, ha_in_end, ha_not⟩)
  have hS_full : S L = part.trustworthy := by
    by_contra hnot_full
    have hcard_ind : ∀ q : ℕ, q ≤ part.trustworthy.card →
        q + 1 ≤ (S (B₂ + q * (B₁ + 1))).card := by
      intro q
      induction q with
      | zero =>
        intro _
        simpa using Finset.card_pos.mpr hSB₂_ne
      | succ q ih =>
        intro hq
        have hprev_ne : S (B₂ + q * (B₁ + 1)) ≠ part.trustworthy := by
          intro heq
          apply hnot_full
          exact Finset.Subset.antisymm (hS_sub L)
            (heq ▸ hS_mono (by dsimp [L]; nlinarith [hB₁]))
        have hlt := hS_grow (B₂ + q * (B₁ + 1)) (Nat.le_add_right B₂ _) hprev_ne
        have heq_idx : B₂ + q * (B₁ + 1) + (B₁ + 1) = B₂ + (q + 1) * (B₁ + 1) := by ring
        rw [heq_idx] at hlt
        have hih := ih (by omega)
        omega
    have hcontra := hcard_ind part.trustworthy.card le_rfl
    have hle := Finset.card_le_card (hS_sub L)
    dsimp [L] at hle
    omega
  refine ⟨u, hu0, hurec, hubound, fun i hi ↦ ?_⟩
  exact ((hmemS L i).mp (hS_full ▸ hi)).2

private lemma dps_attack_step_norm_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {prob : DistributedConvexProblem V d}
    {part : AgentPartition V} {γ : ℕ → ℝ} {α : EuclideanSpace ℝ (Fin d)}
    {r x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (hds : ∀ t : ℕ, 1 ≤ t → net.weight t ∈ doublyStochastic ℝ V)
    (hα : α ∈ prob.constraintSet)
    (htraj : IsAttackTrajectory net prob part γ α r x g)
    {t : ℕ} (ht : 1 ≤ t) {i : V} (hi : i ∈ part.trustworthy)
    {C : ℝ} (hg : ‖g t i‖ ≤ C) :
    ‖x (t + 1) i - α‖ ≤
      (∑ j ∈ part.trustworthy, net.weight t i j * ‖x t j - α‖) +
        ((∑ m ∈ part.malicious, ‖r t m‖) + C * |γ t|) := by
  have hlip : ‖x (t + 1) i - α‖ ≤
      ‖neighborFusion (net.weight t) (x t) i - γ t • g t i - α‖ := by
    rw [htraj.step t ht i hi, dpsStep_apply]
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul,
      Optimization.metricProj_eq_self hα] using
      (Optimization.lipschitzWith_one_metricProj prob.constraintSet).dist_le_mul
        (neighborFusion (net.weight t) (x t) i - γ t • g t i) α
  have hg_le : ‖γ t • g t i‖ ≤ C * |γ t| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hg (abs_nonneg _)
  have htri : ‖neighborFusion (net.weight t) (x t) i - γ t • g t i - α‖ ≤
      ‖neighborFusion (net.weight t) (x t) i - α‖ + C * |γ t| := by
    rw [sub_right_comm]
    linarith [norm_sub_le (neighborFusion (net.weight t) (x t) i - α) (γ t • g t i)]
  have hfus_diff : neighborFusion (net.weight t) (x t) i - α =
      (∑ j ∈ part.trustworthy, net.weight t i j • (x t j - α)) +
        ∑ m ∈ part.malicious, net.weight t i m • r t m := by
    have hα_sum : α = ∑ j : V, net.weight t i j • α := by
      rw [← Finset.sum_smul, sum_row_of_mem_doublyStochastic (hds t ht) i, one_smul]
    conv_lhs =>
      rw [neighborFusion_apply, hα_sum, ← Finset.sum_sub_distrib, ← part.union_eq,
        Finset.sum_union part.disjoint]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm)
      (Finset.sum_congr rfl fun m hm ↦ ?_)
    rw [← smul_sub, htraj.malicious_eq t ht m hm, add_sub_cancel_left]
  have hfus_norm : ‖neighborFusion (net.weight t) (x t) i - α‖ ≤
      (∑ j ∈ part.trustworthy, net.weight t i j * ‖x t j - α‖) +
        ∑ m ∈ part.malicious, ‖r t m‖ := by
    rw [hfus_diff]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic (hds t ht))]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic (hds t ht))]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (le_one_of_mem_doublyStochastic (hds t ht))
  linarith

private lemma trustworthy_row_sum_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (part : AgentPartition V) {W : Matrix V V ℝ} (hW : W ∈ doublyStochastic ℝ V) (i : V) :
    ∑ j ∈ part.trustworthy, W i j ≤ 1 := by
  have hsplit : ∑ j ∈ part.trustworthy, W i j + ∑ m ∈ part.malicious, W i m = 1 := by
    rw [← Finset.sum_union part.disjoint, part.union_eq]
    exact sum_row_of_mem_doublyStochastic hW i
  have hm_nn : 0 ≤ ∑ m ∈ part.malicious, W i m :=
    Finset.sum_nonneg fun m _ ↦ nonneg_of_mem_doublyStochastic hW
  linarith

private lemma attack_block_contraction_step {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (hnet : IsPeriodicNetworkWithSelfLoops net ζ B₀)
    {part : AgentPartition V} {B₁ B₂ : ℕ} (hatt : IsAttackConnected net part B₁ B₂)
    {α : EuclideanSpace ℝ (Fin d)} {x : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {T₀ : ℕ} (hT₀ : 1 ≤ T₀) {ε : ℕ → ℝ} (hε_nn : ∀ t : ℕ, T₀ ≤ t → 0 ≤ ε t)
    (hstep : ∀ t : ℕ, T₀ ≤ t → ∀ i ∈ part.trustworthy,
      ‖x (t + 1) i - α‖ ≤
        (∑ j ∈ part.trustworthy, net.weight t i j * ‖x t j - α‖) + ε t) :
    let L : ℕ := B₂ + part.trustworthy.card * (B₁ + 1)
    ∀ t₀ : ℕ, T₀ ≤ t₀ →
      Finset.sup' part.trustworthy hatt.nonempty_trustworthy (fun i ↦ ‖x (t₀ + L) i - α‖) ≤
        (1 - ζ ^ L) *
          Finset.sup' part.trustworthy hatt.nonempty_trustworthy (fun i ↦ ‖x t₀ i - α‖) +
          ∑ r ∈ Finset.range L, ε (t₀ + r) := by
  rw [isPeriodicNetworkWithSelfLoops_def, isPeriodicNetwork_def] at hnet
  obtain ⟨⟨⟨hζ0, hζ1⟩, _, hadj_ge, hds, _, _⟩, hself⟩ := hnet
  obtain ⟨hB₁, hB₂, hconn_Vt, hcross⟩ := (isAttackConnected_iff net part B₁ B₂).mp hatt
  have hVt : part.trustworthy.Nonempty := hatt.nonempty_trustworthy
  have hdrop : ∀ {s : ℕ}, 1 ≤ s → ∃ l ∈ Finset.range B₂, ∃ i ∈ part.trustworthy,
      ∑ j ∈ part.trustworthy, net.weight (s + l) i j ≤ 1 - ζ := by
    intro s hs
    obtain ⟨l, hlB₂, i₀, hi₀, m₀, hm₀, hadj⟩ := hcross s hs
    have htl : 1 ≤ s + l := by omega
    have hrow_eq : ∑ j ∈ part.trustworthy, net.weight (s + l) i₀ j +
        ∑ m ∈ part.malicious, net.weight (s + l) i₀ m = 1 := by
      rw [← Finset.sum_union part.disjoint, part.union_eq]
      exact sum_row_of_mem_doublyStochastic (hds (s + l) htl) i₀
    have hm_ge : ζ ≤ ∑ m ∈ part.malicious, net.weight (s + l) i₀ m :=
      (hadj_ge (s + l) htl i₀ m₀ hadj).trans (Finset.single_le_sum
        (f := fun m ↦ net.weight (s + l) i₀ m)
        (fun m _ ↦ nonneg_of_mem_doublyStochastic (hds (s + l) htl)) hm₀)
    exact ⟨l, hlB₂, i₀, hi₀, by linarith⟩
  intro L t₀ ht₀
  obtain ⟨u, hu0, hurec, _, huL⟩ := row_sum_contraction_over_block hB₁ hB₂
    hconn_Vt hζ0 hζ1
    (fun hs i _ j _ ↦ nonneg_of_mem_doublyStochastic (hds _ hs))
    (fun hs i _ ↦ trustworthy_row_sum_le_one part (hds _ hs) i)
    (fun hs i _ j _ hij ↦ hij.elim (fun h ↦ h ▸ hself _ hs i)
      (fun hadj ↦ hadj_ge _ hs i j hadj))
    hdrop t₀ (hT₀.trans ht₀)
  let M : ℕ → ℝ := fun t ↦ Finset.sup' part.trustworthy hVt (fun i ↦ ‖x t i - α‖)
  have hM_nn : 0 ≤ M t₀ :=
    let ⟨i₀, hi₀⟩ := hVt; (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖x t₀ i - α‖) hi₀)
  have hind : ∀ k : ℕ, ∀ i ∈ part.trustworthy,
      ‖x (t₀ + k) i - α‖ ≤ u k i * M t₀ + ∑ r ∈ Finset.range k, ε (t₀ + r) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      simp only [add_zero, hu0 i hi, one_mul, Finset.range_zero, Finset.sum_empty]
      exact Finset.le_sup' (fun j ↦ ‖x t₀ j - α‖) hi
    | succ k ih =>
      intro i hi
      have htk_T₀ : T₀ ≤ t₀ + k := by omega
      have htk : 1 ≤ t₀ + k := hT₀.trans htk_T₀
      have hsum_step : ∑ j ∈ part.trustworthy, net.weight (t₀ + k) i j * ‖x (t₀ + k) j - α‖ ≤
          ∑ j ∈ part.trustworthy, net.weight (t₀ + k) i j *
            (u k j * M t₀ + ∑ r ∈ Finset.range k, ε (t₀ + r)) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (ih j hj)
          (nonneg_of_mem_doublyStochastic (hds (t₀ + k) htk))
      have hstep_k := hstep (t₀ + k) htk_T₀ i hi
      have hdist : ∑ j ∈ part.trustworthy, net.weight (t₀ + k) i j *
          (u k j * M t₀ + ∑ r ∈ Finset.range k, ε (t₀ + r)) =
          u (k + 1) i * M t₀ +
            (∑ j ∈ part.trustworthy, net.weight (t₀ + k) i j) *
              (∑ r ∈ Finset.range k, ε (t₀ + r)) := by
        simp_rw [mul_add, ← mul_assoc]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hurec k i hi]
      have hrow_mul : (∑ j ∈ part.trustworthy, net.weight (t₀ + k) i j) *
          (∑ r ∈ Finset.range k, ε (t₀ + r)) ≤ ∑ r ∈ Finset.range k, ε (t₀ + r) :=
        mul_le_of_le_one_left (Finset.sum_nonneg fun r _ ↦ hε_nn (t₀ + r) (by omega))
          (trustworthy_row_sum_le_one part (hds (t₀ + k) htk) i)
      rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega, Finset.sum_range_succ]
      linarith
  refine Finset.sup'_le hVt _ fun i hi ↦ ?_
  have hmul_L : u L i * M t₀ ≤ (1 - ζ ^ L) * M t₀ :=
    mul_le_mul_of_nonneg_right (huL i hi) hM_nn
  linarith [hind L i hi]

/-- State-steering convergence from uniform subgradient bounds `‖g t i‖ ≤ C₂` along an attack
trajectory. -/
theorem attack_convergence_of_subgrad_bound {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (hnet : IsPeriodicNetworkWithSelfLoops net ζ B₀)
    {prob : DistributedConvexProblem V d} {part : AgentPartition V}
    {B₁ B₂ : ℕ} (hatt : IsAttackConnected net part B₁ B₂)
    {γ : ℕ → ℝ} (hγ_lim : Tendsto γ atTop (𝓝 0))
    {α : EuclideanSpace ℝ (Fin d)} (hα : α ∈ prob.constraintSet)
    {r x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAttackTrajectory net prob part γ α r x g)
    (hr_lim : ∀ j ∈ part.malicious, Tendsto (fun t ↦ r t j) atTop (𝓝 0))
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hg_bound : ∀ t : ℕ, 1 ≤ t → ∀ i ∈ part.trustworthy, ‖g t i‖ ≤ C₂) :
    Tendsto (fun t ↦ Finset.sup' part.trustworthy hatt.nonempty_trustworthy
      (fun i ↦ ‖x t i - α‖)) atTop (𝓝 0) := by
  have hnet' := hnet
  rw [isPeriodicNetworkWithSelfLoops_def, isPeriodicNetwork_def] at hnet'
  obtain ⟨⟨⟨hζ0, hζ1⟩, _, _, hds, _, _⟩, _⟩ := hnet'
  have hB₂ : 1 ≤ B₂ := hatt.one_le_B₂
  have hVt : part.trustworthy.Nonempty := hatt.nonempty_trustworthy
  let M : ℕ → ℝ := fun t ↦ Finset.sup' part.trustworthy hVt (fun i ↦ ‖x t i - α‖)
  let ε : ℕ → ℝ := fun t ↦ (∑ m ∈ part.malicious, ‖r t m‖) + C₂ * |γ t|
  have hM_nn : ∀ t : ℕ, 1 ≤ t → 0 ≤ M t := fun t _ ↦
    let ⟨i₀, hi₀⟩ := hVt; (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖x t i - α‖) hi₀)
  have hε_nn : ∀ t : ℕ, 0 ≤ ε t := fun t ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (mul_nonneg hC₂ (abs_nonneg _))
  have hstep_i : ∀ t : ℕ, 1 ≤ t → ∀ i ∈ part.trustworthy,
      ‖x (t + 1) i - α‖ ≤ (∑ j ∈ part.trustworthy, net.weight t i j * ‖x t j - α‖) + ε t :=
    fun t ht i hi ↦ dps_attack_step_norm_le hds hα htraj ht hi (hg_bound t ht i hi)
  let L : ℕ := B₂ + part.trustworthy.card * (B₁ + 1)
  have hL_pos : 1 ≤ L := Nat.le_add_right_of_le hB₂
  let θ : ℝ := 1 - ζ ^ L
  have hθ0 : 0 ≤ θ := by have := pow_le_one₀ hζ0.le hζ1.le (n := L); dsimp [θ]; linarith
  have hθ1 : θ < 1 := by have := pow_pos hζ0 L; dsimp [θ]; linarith
  have hblock_M : ∀ t₀ : ℕ, 1 ≤ t₀ → M (t₀ + L) ≤ θ * M t₀ + ∑ r ∈ Finset.range L, ε (t₀ + r) :=
    attack_block_contraction_step hnet hatt le_rfl (fun t _ ↦ hε_nn t) hstep_i
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hr_sum_lim : Tendsto (fun t ↦ ∑ m ∈ part.malicious, ‖r t m‖) atTop (𝓝 0) :=
      tendsto_sum_finset part.malicious fun m hm ↦ by simpa using (hr_lim m hm).norm
    have hγ_abs_lim : Tendsto (fun t ↦ C₂ * |γ t|) atTop (𝓝 0) := by
      simpa using hγ_lim.abs.const_mul C₂
    simpa [ε] using hr_sum_lim.add hγ_abs_lim
  have hδ_lim : Tendsto (fun t ↦ ∑ r ∈ Finset.range L, ε (t + r)) atTop (𝓝 0) :=
    tendsto_sum_finset (Finset.range L) fun r _ ↦ hε_lim.comp (tendsto_add_atTop_nat r)
  exact tendsto_zero_of_block_contraction hL_pos hθ0 hθ1 hM_nn hblock_M hδ_lim

private lemma linear_subgrad_block_growth {M ε₀ : ℕ → ℝ} {A : ℝ} {γ : ℕ → ℝ} {L T₀ : ℕ}
    (hM_nn : ∀ t : ℕ, 0 ≤ M t) (hε₀_nn : ∀ t : ℕ, 0 ≤ ε₀ t)
    (hAγ1 : ∀ t : ℕ, T₀ ≤ t → A * |γ t| ≤ 1)
    (hM_step : ∀ t : ℕ, T₀ ≤ t → M (t + 1) ≤ (1 + A * |γ t|) * M t + ε₀ t)
    {t₀ k : ℕ} (ht₀ : T₀ ≤ t₀) (hk : k < L) :
    M (t₀ + k) ≤ (2 : ℝ) ^ L * M t₀ + (2 : ℝ) ^ L * ∑ s ∈ Finset.range L, ε₀ (t₀ + s) := by
  have hind2 : ∀ m : ℕ, M (t₀ + m) ≤
      (2 : ℝ) ^ m * M t₀ + (2 : ℝ) ^ m * ∑ s ∈ Finset.range m, ε₀ (t₀ + s) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have htm : T₀ ≤ t₀ + m := by omega
      have hstep2 := hM_step (t₀ + m) htm
      have hmulM := mul_le_mul_of_nonneg_right
        (by linarith [hAγ1 (t₀ + m) htm] : 1 + A * |γ (t₀ + m)| ≤ 2) (hM_nn (t₀ + m))
      have h2m : 2 * ((2 : ℝ) ^ m * M t₀ + (2 : ℝ) ^ m * ∑ s ∈ Finset.range m, ε₀ (t₀ + s)) +
          (2 : ℝ) ^ (m + 1) * ε₀ (t₀ + m) =
          (2 : ℝ) ^ (m + 1) * M t₀ +
            (2 : ℝ) ^ (m + 1) * ∑ s ∈ Finset.range (m + 1), ε₀ (t₀ + s) := by
        rw [Finset.sum_range_succ, pow_succ']; ring
      rw [show t₀ + (m + 1) = (t₀ + m) + 1 by omega]
      linarith [le_mul_of_one_le_left (hε₀_nn (t₀ + m))
        (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ (m + 1))]
  have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hk.le
  have hsum_le : ∑ s ∈ Finset.range k, ε₀ (t₀ + s) ≤ ∑ s ∈ Finset.range L, ε₀ (t₀ + s) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le) (fun _ _ _ ↦ hε₀_nn _)
  linarith [hind2 k, mul_le_mul_of_nonneg_right hpow_le (hM_nn t₀),
    mul_le_mul hpow_le hsum_le (Finset.sum_nonneg fun _ _ ↦ hε₀_nn _) (by positivity)]

private lemma linear_subgrad_block_contraction {M ε₀ : ℕ → ℝ} {A θ : ℝ} {γ : ℕ → ℝ} {L T₀ : ℕ}
    (hA : 0 ≤ A) (hθ0 : 0 ≤ θ) (hL : 1 ≤ L)
    (hM_nn : ∀ t : ℕ, 0 ≤ M t) (hε₀_nn : ∀ t : ℕ, 0 ≤ ε₀ t)
    (hAγ_small : ∀ t : ℕ, T₀ ≤ t → (2 : ℝ) ^ L * A * |γ t| ≤ (1 - θ) / (2 * (L : ℝ)))
    (hM_lt_L : ∀ t₀ k : ℕ, T₀ ≤ t₀ → k < L →
      M (t₀ + k) ≤ (2 : ℝ) ^ L * M t₀ + (2 : ℝ) ^ L * ∑ s ∈ Finset.range L, ε₀ (t₀ + s))
    (hblock_raw : ∀ t₀ : ℕ, T₀ ≤ t₀ → M (t₀ + L) ≤ θ * M t₀ +
      ∑ r ∈ Finset.range L, (ε₀ (t₀ + r) + A * |γ (t₀ + r)| * M (t₀ + r)))
    {t₀ : ℕ} (ht₀ : T₀ ≤ t₀) :
    M (t₀ + L) ≤ ((1 + θ) / 2) * M t₀ + 2 * ∑ r ∈ Finset.range L, ε₀ (t₀ + r) := by
  have hL_real : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h1θ_le : (1 - θ) / (2 * (L : ℝ)) ≤ 1 / (L : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hL_real]; nlinarith [hθ0, hL_real]
  have hterm : ∀ r ∈ Finset.range L, A * |γ (t₀ + r)| * M (t₀ + r) ≤
      ((1 - θ) / (2 * (L : ℝ))) * M t₀ +
        (1 / (L : ℝ)) * ∑ s ∈ Finset.range L, ε₀ (t₀ + s) := fun r hr ↦ by
    have hMr := hM_lt_L t₀ r ht₀ (Finset.mem_range.mp hr)
    have hc1 := hAγ_small (t₀ + r) (by omega)
    have h1 := mul_le_mul_of_nonneg_left hMr (mul_nonneg hA (abs_nonneg (γ (t₀ + r))))
    have h2 := mul_le_mul_of_nonneg_right hc1 (hM_nn t₀)
    have h3 := mul_le_mul_of_nonneg_right (hc1.trans h1θ_le)
      (Finset.sum_nonneg (s := Finset.range L) fun s _ ↦ hε₀_nn (t₀ + s))
    have hring : A * |γ (t₀ + r)| *
        ((2 : ℝ) ^ L * M t₀ + (2 : ℝ) ^ L * ∑ s ∈ Finset.range L, ε₀ (t₀ + s)) =
        ((2 : ℝ) ^ L * A * |γ (t₀ + r)|) * M t₀ +
          ((2 : ℝ) ^ L * A * |γ (t₀ + r)|) * ∑ s ∈ Finset.range L, ε₀ (t₀ + s) := by ring
    linarith
  have hconst : (L : ℝ) * (((1 - θ) / (2 * (L : ℝ))) * M t₀ +
      (1 / (L : ℝ)) * ∑ s ∈ Finset.range L, ε₀ (t₀ + s)) =
      ((1 - θ) / 2) * M t₀ + ∑ s ∈ Finset.range L, ε₀ (t₀ + s) := by field_simp [hL_real.ne']
  have hsum := (Finset.sum_le_sum hterm).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hconst])
  have hε_split : ∑ r ∈ Finset.range L, (ε₀ (t₀ + r) + A * |γ (t₀ + r)| * M (t₀ + r)) =
      (∑ r ∈ Finset.range L, ε₀ (t₀ + r)) +
        ∑ r ∈ Finset.range L, A * |γ (t₀ + r)| * M (t₀ + r) := Finset.sum_add_distrib
  linarith [hblock_raw t₀ ht₀]

/-- State-steering convergence when subgradient norms satisfy a linear growth bound
`‖g t i‖ ≤ A * max_{j ∈ 𝒱_t} ‖x_j(t) - α‖ + B` for `t ≥ 2` and `γ(t) → 0`. -/
theorem attack_convergence_of_linear_subgrad_bound {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {net : TimeVaryingNetwork V} {ζ : ℝ} {B₀ : ℕ}
    (hnet : IsPeriodicNetworkWithSelfLoops net ζ B₀)
    {prob : DistributedConvexProblem V d} {part : AgentPartition V}
    {B₁ B₂ : ℕ} (hatt : IsAttackConnected net part B₁ B₂)
    {γ : ℕ → ℝ} (hγ_lim : Tendsto γ atTop (𝓝 0))
    {α : EuclideanSpace ℝ (Fin d)} (hα : α ∈ prob.constraintSet)
    {r x g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (htraj : IsAttackTrajectory net prob part γ α r x g)
    (hr_lim : ∀ j ∈ part.malicious, Tendsto (fun t ↦ r t j) atTop (𝓝 0))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg_bound : ∀ t : ℕ, 2 ≤ t → ∀ i ∈ part.trustworthy,
      ‖g t i‖ ≤ A * Finset.sup' part.trustworthy hatt.nonempty_trustworthy
        (fun j ↦ ‖x t j - α‖) + B) :
    Tendsto (fun t ↦ Finset.sup' part.trustworthy hatt.nonempty_trustworthy
      (fun i ↦ ‖x t i - α‖)) atTop (𝓝 0) := by
  have hnet' := hnet
  rw [isPeriodicNetworkWithSelfLoops_def, isPeriodicNetwork_def] at hnet'
  obtain ⟨⟨⟨hζ0, hζ1⟩, _, _, hds, _, _⟩, _⟩ := hnet'
  have hB₂ : 1 ≤ B₂ := hatt.one_le_B₂
  have hVt : part.trustworthy.Nonempty := hatt.nonempty_trustworthy
  let M : ℕ → ℝ := fun t ↦ Finset.sup' part.trustworthy hVt (fun i ↦ ‖x t i - α‖)
  let ε₀ : ℕ → ℝ := fun t ↦ (∑ m ∈ part.malicious, ‖r t m‖) + B * |γ t|
  let ε : ℕ → ℝ := fun t ↦ ε₀ t + A * |γ t| * M t
  have hM_nn : ∀ t : ℕ, 0 ≤ M t := fun t ↦
    let ⟨i₀, hi₀⟩ := hVt; (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖x t i - α‖) hi₀)
  have hε₀_nn : ∀ t : ℕ, 0 ≤ ε₀ t := fun t ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (mul_nonneg hB (abs_nonneg _))
  have hε_nn : ∀ t : ℕ, 0 ≤ ε t := fun t ↦
    add_nonneg (hε₀_nn t) (mul_nonneg (mul_nonneg hA (abs_nonneg _)) (hM_nn t))
  have hstep_i : ∀ t : ℕ, 2 ≤ t → ∀ i ∈ part.trustworthy,
      ‖x (t + 1) i - α‖ ≤ (∑ j ∈ part.trustworthy, net.weight t i j * ‖x t j - α‖) + ε t :=
    fun t ht i hi ↦ by
      have := dps_attack_step_norm_le hds hα htraj (by omega) hi (hg_bound t ht i hi)
      dsimp [ε, ε₀]; linarith
  have hM_step : ∀ t : ℕ, 2 ≤ t → M (t + 1) ≤ (1 + A * |γ t|) * M t + ε₀ t := fun t ht ↦
    Finset.sup'_le hVt _ fun i hi ↦ by
      have h1 : ∑ j ∈ part.trustworthy, net.weight t i j * ‖x t j - α‖ ≤
          (∑ j ∈ part.trustworthy, net.weight t i j) * M t := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun w ↦ ‖x t w - α‖) hj)
          (nonneg_of_mem_doublyStochastic (hds t (by omega)))
      have h2 := mul_le_mul_of_nonneg_right
        (trustworthy_row_sum_le_one part (hds t (by omega)) i) (hM_nn t)
      have hi_le := hstep_i t ht i hi; dsimp [ε] at hi_le; linarith
  let L : ℕ := B₂ + part.trustworthy.card * (B₁ + 1)
  have hL_pos : 1 ≤ L := Nat.le_add_right_of_le hB₂
  let θ : ℝ := 1 - ζ ^ L
  have hθ0 : 0 ≤ θ := by have := pow_le_one₀ hζ0.le hζ1.le (n := L); dsimp [θ]; linarith
  have hθ1 : θ < 1 := by have := pow_pos hζ0 L; dsimp [θ]; linarith
  let η₀ : ℝ := min 1 ((1 - θ) / ((2 : ℝ) ^ L * (2 * (L : ℝ))))
  have hη₀ : 0 < η₀ := lt_min zero_lt_one (div_pos (sub_pos.mpr hθ1) (by positivity))
  have hAγ_lim : Tendsto (fun t ↦ A * |γ t|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using hγ_lim.abs.const_mul A
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hAγ_lim η₀ hη₀
  let T₀ : ℕ := max T₁ 2
  have hT₀_two : 2 ≤ T₀ := le_max_right T₁ 2
  have hAγ_le : ∀ t : ℕ, T₀ ≤ t → A * |γ t| ≤ η₀ := fun t ht ↦
    (by simpa only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hA, abs_abs] using
      hT₁ t ((le_max_left T₁ 2).trans ht) : A * |γ t| < η₀).le
  have hAγ_small : ∀ t : ℕ, T₀ ≤ t →
      (2 : ℝ) ^ L * A * |γ t| ≤ (1 - θ) / (2 * (L : ℝ)) := fun t ht ↦ by
    have hle := (hAγ_le t ht).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at hle ⊢; linarith
  have hM_lt_L : ∀ t₀ k : ℕ, T₀ ≤ t₀ → k < L →
      M (t₀ + k) ≤ (2 : ℝ) ^ L * M t₀ + (2 : ℝ) ^ L * ∑ s ∈ Finset.range L, ε₀ (t₀ + s) :=
    fun t₀ k ht₀ hk ↦ linear_subgrad_block_growth hM_nn hε₀_nn
      (fun t ht ↦ (hAγ_le t ht).trans (min_le_left _ _))
      (fun t ht ↦ hM_step t (by omega)) ht₀ hk
  have hblock_raw : ∀ t₀ : ℕ, T₀ ≤ t₀ →
      M (t₀ + L) ≤ θ * M t₀ + ∑ r ∈ Finset.range L, ε (t₀ + r) :=
    attack_block_contraction_step hnet hatt (T₀ := T₀) (by omega)
      (fun t _ ↦ hε_nn t) (fun t ht ↦ hstep_i t (by omega))
  have hblock_M : ∀ t₀ : ℕ, T₀ ≤ t₀ →
      M (t₀ + L) ≤ ((1 + θ) / 2) * M t₀ + 2 * ∑ r ∈ Finset.range L, ε₀ (t₀ + r) :=
    fun t₀ ht₀ ↦ linear_subgrad_block_contraction hA hθ0 hL_pos hM_nn hε₀_nn
      hAγ_small hM_lt_L hblock_raw ht₀
  let M' : ℕ → ℝ := fun s ↦ M (s + (T₀ - 1))
  let δ' : ℕ → ℝ := fun s ↦ 2 * ∑ r ∈ Finset.range L, ε₀ (s + (T₀ - 1) + r)
  have hε₀_lim : Tendsto ε₀ atTop (𝓝 0) := by
    have hr_sum_lim : Tendsto (fun t ↦ ∑ m ∈ part.malicious, ‖r t m‖) atTop (𝓝 0) :=
      tendsto_sum_finset part.malicious fun m hm ↦ by
        simpa only [norm_zero] using (hr_lim m hm).norm
    have hBγ_lim : Tendsto (fun t ↦ B * |γ t|) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using hγ_lim.abs.const_mul B
    simpa only [ε₀, add_zero] using hr_sum_lim.add hBγ_lim
  have hδ'_lim : Tendsto δ' atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun s ↦ ∑ r ∈ Finset.range L, ε₀ (s + (T₀ - 1) + r)) atTop (𝓝 0) :=
      tendsto_sum_finset (Finset.range L) fun r _ ↦ by
        have hcomp : (fun s ↦ ε₀ (s + (T₀ - 1) + r)) = fun s ↦ ε₀ (s + ((T₀ - 1) + r)) :=
          funext fun s ↦ by rw [Nat.add_assoc]
        rw [hcomp]
        exact hε₀_lim.comp (tendsto_add_atTop_nat ((T₀ - 1) + r))
    simpa only [δ', mul_zero] using hsum_lim.const_mul 2
  have hM'_lim : Tendsto M' atTop (𝓝 0) :=
    tendsto_zero_of_block_contraction (T₀ := 1) (θ := (1 + θ) / 2)
      hL_pos (by linarith) (by linarith) (fun s _ ↦ hM_nn _)
      (fun s hs ↦ by
        dsimp only [M', δ']
        rw [show s + L + (T₀ - 1) = s + (T₀ - 1) + L by omega]
        exact hblock_M (s + (T₀ - 1)) (by omega))
      hδ'_lim
  exact (tendsto_add_atTop_iff_nat (T₀ - 1)).mp hM'_lim

end BlockContraction

end Papers.arxiv_2101_06917
