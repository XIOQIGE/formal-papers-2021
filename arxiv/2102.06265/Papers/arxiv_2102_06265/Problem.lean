module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Malencia, Vijay Kumar, George
   Pappas, Amanda Prorok, "Fair Robust Assignment using Redundancy", arXiv:2102.06265v1,
   https://arxiv.org/abs/2102.06265v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2102_06265.Supermodularity
import Mathlib.Tactic.Linarith

/-!
# Fair Assignment, FSRA, and the Truncated Average Sub-Problem

Formalization of Section II Definition 1 (`\label{p_space}`, eq. `\label{full}`,
`main.tex:165-177`), Section III Problem 1 (`\label{FSRA}`, eq. `\label{redundant}`,
`main.tex:203-214`), and Section IV.A–B sub-problems and truncation transformation
(eqs. `\label{sub}`, `\label{relaxed}`, `\label{sub_trunc}`, `main.tex:226-270`) of
*Fair Robust Assignment using Redundancy* (`arXiv:2102.06265`).

## Main definitions

* `Papers.«arxiv-2102.06265».assignedTasks`: set of tasks assigned to an agent `i` by `A`.
* `Papers.«arxiv-2102.06265».IsFairAssignmentFeasible` and `IsFairAssignmentOptimal`:
  Definition 1 (`\label{p_space}`, eq. `\label{full}`).
* `Papers.«arxiv-2102.06265».IsInitialAssignment`, `groundSet`, `RespectsAgentCap`,
  `IsFSRAFeasible`, and `IsFSRAOptimal`: Problem 1 (`\label{FSRA}`, eq. `\label{redundant}`).
* `Papers.«arxiv-2102.06265».IsRelaxedFSRAFeasible`: relaxed FSRA feasibility
  (eq. `\label{relaxed}`).
* `Papers.«arxiv-2102.06265».truncatedCost` and `avgTruncatedCost`: truncated task cost
  `\hat{J}_j(A) = max {J_j(A), ξ}` and average `\bar{J}(A, ξ)` (`main.tex:262`,
  eq. `\label{sub_trunc}`).

## Main results

* `isFairAssignmentOptimal_iff_min_maxCost` and `isFSRAOptimal_iff_min_maxCost`: equivalence
  between the epigraph formulation and minimizing `max_j J_j(A)` (`main.tex:163`).
* `IsFSRAFeasible.union_initial_isFairAssignmentFeasible`: combining an FSRA-feasible redundant
  assignment with an initial non-redundant assignment `O` yields a feasible Fair Assignment
  (`main.tex:199-201`).
* `deployment_size_bound_iff`: algebraic equivalence of the deployment-size bound
  `α (N_d - M) ≤ N - M` and `N_d ≤ (N - M) / α + M` (`main.tex:254`).
* `isSupermodular_avgTruncatedCost`, `avgTruncatedCost_eq_iff`, and
  `isSubproblemFeasible_iff_truncated`: truncation and averaging preserve supermodularity and
  yield an exact reformulation of sub-problem (3) as sub-problem (5) (`main.tex:262-270`).
-/

public section

namespace Papers.arxiv_2102_06265

/-! ## Agent-side incidence and Definition 1 (Fair Assignment) -/

section FairAssignment

variable {α τ : Type*} [DecidableEq α] [DecidableEq τ]

/-- Tasks assigned to agent `i` by an edge set `A : Finset (α × τ)`. -/
def assignedTasks (A : Finset (α × τ)) (i : α) : Finset τ :=
  (A.filter fun e ↦ e.1 = i).image Prod.snd

/-- Membership characterization for `assignedTasks`. -/
theorem mem_assignedTasks_iff {A : Finset (α × τ)} {i : α} {j : τ} :
    j ∈ assignedTasks A i ↔ (i, j) ∈ A := by
  simp only [assignedTasks, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro h
    exact ⟨i, j, ⟨h, rfl⟩, rfl⟩

/-- `assignedTasks` is monotone in the edge set `A`. -/
theorem assignedTasks_mono {A B : Finset (α × τ)} (hAB : A ⊆ B) (i : α) :
    assignedTasks A i ⊆ assignedTasks B i := by
  intro j hj
  exact mem_assignedTasks_iff.mpr (hAB (mem_assignedTasks_iff.mp hj))

/-- `assignedTasks` distributes over finite unions. -/
theorem assignedTasks_union (A B : Finset (α × τ)) (i : α) :
    assignedTasks (A ∪ B) i = assignedTasks A i ∪ assignedTasks B i := by
  ext j
  simp only [Finset.mem_union, mem_assignedTasks_iff]

/-- `assignedTasks` distributes over inserting an edge `(a, j)`. -/
theorem assignedTasks_insert (A : Finset (α × τ)) (a i : α) (j : τ) :
    assignedTasks (insert (a, j) A) i =
      if a = i then insert j (assignedTasks A i) else assignedTasks A i := by
  split_ifs with hai
  · subst hai
    ext k
    simp only [mem_assignedTasks_iff, Finset.mem_insert, Prod.mk.injEq, true_and]
  · ext k
    simp only [mem_assignedTasks_iff, Finset.mem_insert, Prod.mk.injEq]
    constructor
    · rintro (⟨h, -⟩ | h)
      · exact absurd h.symm hai
      · exact h
    · exact Or.inr

/-- An agent has at most one assigned task iff any two edges incident to that agent share the
same task. -/
theorem card_assignedTasks_le_one_iff {A : Finset (α × τ)} {i : α} :
    (assignedTasks A i).card ≤ 1 ↔ ∀ j₁ j₂, (i, j₁) ∈ A → (i, j₂) ∈ A → j₁ = j₂ := by
  rw [Finset.card_le_one]
  constructor
  · intro h j₁ j₂ h₁ h₂
    exact h j₁ (mem_assignedTasks_iff.mpr h₁) j₂ (mem_assignedTasks_iff.mpr h₂)
  · intro h j₁ hj₁ j₂ hj₂
    exact h j₁ j₂ (mem_assignedTasks_iff.mp hj₁) (mem_assignedTasks_iff.mp hj₂)

/-- Feasibility for Definition 1 (*Fair Assignment*, `\label{p_space}`, eq. `\label{full}`,
`main.tex:165-177`): cardinality at most `N_d`, every agent assigned to at most one task, and
every task assigned at least one agent. -/
def IsFairAssignmentFeasible (N_d : ℕ) (A : Finset (α × τ)) : Prop :=
  A.card ≤ N_d ∧
    (∀ i : α, (assignedTasks A i).card ≤ 1) ∧
    (∀ j : τ, 1 ≤ (assignedAgents A j).card)

/-- Optimality of `(A_opt, ξ_opt)` for the epigraph formulation of Definition 1
(`main.tex:165-177`, eq. `\label{full}`). -/
def IsFairAssignmentOptimal (J : τ → Finset (α × τ) → ℝ) (N_d : ℕ)
    (A_opt : Finset (α × τ)) (ξ_opt : ℝ) : Prop :=
  IsFairAssignmentFeasible N_d A_opt ∧
    (∀ j : τ, J j A_opt ≤ ξ_opt) ∧
    ∀ A ξ, IsFairAssignmentFeasible N_d A → (∀ j : τ, J j A ≤ ξ) → ξ_opt ≤ ξ

/-- Equivalence between the epigraph formulation of Definition 1 (`main.tex:165-177`) and
minimizing `max_j J_j(A)` (`main.tex:163`). -/
theorem isFairAssignmentOptimal_iff_min_maxCost [Fintype τ] [Nonempty τ]
    (J : τ → Finset (α × τ) → ℝ) (N_d : ℕ) (A_opt : Finset (α × τ)) (ξ_opt : ℝ) :
    IsFairAssignmentOptimal J N_d A_opt ξ_opt ↔
      IsFairAssignmentFeasible N_d A_opt ∧
        ξ_opt = maxCost J A_opt ∧
        ∀ A, IsFairAssignmentFeasible N_d A → maxCost J A_opt ≤ maxCost J A := by
  constructor
  · rintro ⟨hfeas, hle, hmin⟩
    have hmax_le : maxCost J A_opt ≤ ξ_opt := (maxCost_le_iff J A_opt ξ_opt).mpr hle
    have hξ_le : ξ_opt ≤ maxCost J A_opt :=
      hmin A_opt (maxCost J A_opt) hfeas fun j ↦ le_maxCost J A_opt j
    have heq : ξ_opt = maxCost J A_opt := le_antisymm hξ_le hmax_le
    refine ⟨hfeas, heq, fun A hA ↦ ?_⟩
    rw [← heq]
    exact hmin A (maxCost J A) hA fun j ↦ le_maxCost J A j
  · rintro ⟨hfeas, rfl, hmin⟩
    refine ⟨hfeas, fun j ↦ le_maxCost J A_opt j, fun A ξ hA hAξ ↦ ?_⟩
    exact (hmin A hA).trans ((maxCost_le_iff J A ξ).mpr hAξ)

end FairAssignment

/-! ## Initial assignment and Problem 1 (Fair Supermodular Redundant Assignment) -/

section FSRA

variable {α τ : Type*} [DecidableEq α] [DecidableEq τ]

/-- An initial non-redundant assignment `O` (`main.tex:199`): every agent is assigned to at most
one task, and every task is assigned to exactly one agent. -/
structure IsInitialAssignment (O : Finset (α × τ)) : Prop where
  /-- Every agent is assigned to at most one task in `O`. -/
  agent_cap : ∀ i : α, (assignedTasks O i).card ≤ 1
  /-- Every task is assigned to exactly one agent in `O`. -/
  task_exact : ∀ j : τ, (assignedAgents O j).card = 1

/-- In an initial assignment, every task has a nonempty set of assigned agents. -/
theorem IsInitialAssignment.assignedAgents_nonempty {O : Finset (α × τ)}
    (hO : IsInitialAssignment O) (j : τ) :
    (assignedAgents O j).Nonempty :=
  Finset.card_pos.mp (hO.task_exact j ▸ Nat.zero_lt_one)

/-- Counting edges by task shows that an initial non-redundant assignment has cardinality equal
to the number of tasks `M`. -/
theorem IsInitialAssignment.card_eq [Fintype τ] {O : Finset (α × τ)}
    (hO : IsInitialAssignment O) :
    O.card = Fintype.card τ := by
  have hpart : O.card = ∑ j : τ, (O.filter fun e ↦ e.2 = j).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        exists_eq_right']
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
  have hcard_j : ∀ j : τ, (O.filter fun e ↦ e.2 = j).card = (assignedAgents O j).card := by
    intro j
    refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
    · intro ⟨i, k⟩ hik
      obtain ⟨hmem, rfl⟩ := Finset.mem_filter.mp hik
      exact mem_assignedAgents_iff.mpr hmem
    · intro ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ hfst
      have hk₁ := (Finset.mem_filter.mp h₁).2
      have hk₂ := (Finset.mem_filter.mp h₂).2
      exact Prod.ext hfst (hk₁.trans hk₂.symm)
    · intro i hi
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨mem_assignedAgents_iff.mp hi, rfl⟩, rfl⟩
  rw [hpart]
  simp_rw [hcard_j, hO.task_exact, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- Existence of an initial non-redundant assignment requires at least as many agents as tasks
(`M ≤ N`). -/
theorem IsInitialAssignment.card_tasks_le_agents [Fintype α] [Fintype τ]
    {O : Finset (α × τ)} (hO : IsInitialAssignment O) :
    Fintype.card τ ≤ Fintype.card α := by
  have hpart : O.card = ∑ i : α, (O.filter fun e ↦ e.1 = i).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        exists_eq_right']
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
  have hcard_i : ∀ i : α, (O.filter fun e ↦ e.1 = i).card = (assignedTasks O i).card := by
    intro i
    refine Finset.card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
    · intro ⟨a, j⟩ haj
      obtain ⟨hmem, rfl⟩ := Finset.mem_filter.mp haj
      exact mem_assignedTasks_iff.mpr hmem
    · intro ⟨a₁, j₁⟩ h₁ ⟨a₂, j₂⟩ h₂ hsnd
      have ha₁ := (Finset.mem_filter.mp h₁).2
      have ha₂ := (Finset.mem_filter.mp h₂).2
      exact Prod.ext (ha₁.trans ha₂.symm) hsnd
    · intro j hj
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨mem_assignedTasks_iff.mp hj, rfl⟩, rfl⟩
  rw [← hO.card_eq, hpart]
  calc ∑ i : α, (O.filter fun e ↦ e.1 = i).card
      = ∑ i : α, (assignedTasks O i).card := Finset.sum_congr rfl fun i _ ↦ hcard_i i
    _ ≤ ∑ _i : α, 1 := Finset.sum_le_sum fun i _ ↦ hO.agent_cap i
    _ = Fintype.card α := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- Reduced ground set `F_O = F \ O` of candidate redundant assignments (`main.tex:199`). -/
def groundSet [Fintype α] [Fintype τ] (O : Finset (α × τ)) : Finset (α × τ) :=
  Finset.univ \ O

/-- Membership characterization for `groundSet O`. -/
theorem mem_groundSet_iff [Fintype α] [Fintype τ] {O : Finset (α × τ)} {e : α × τ} :
    e ∈ groundSet O ↔ e ∉ O := by
  simp only [groundSet, Finset.mem_sdiff, Finset.mem_univ, true_and]

/-- Partition-matroid agent-exclusivity constraint of Problem 1 (`main.tex:211`): every agent is
assigned to at most one task in `A ∪ O`. -/
def RespectsAgentCap (O A : Finset (α × τ)) : Prop :=
  ∀ i : α, (assignedTasks (A ∪ O) i).card ≤ 1

/-- Semantic characterization of `RespectsAgentCap`. -/
theorem respectsAgentCap_iff {O A : Finset (α × τ)} :
    RespectsAgentCap O A ↔ ∀ i : α, (assignedTasks (A ∪ O) i).card ≤ 1 := by
  rfl

/-- Extract the per-agent task-count bound from `RespectsAgentCap`. -/
theorem RespectsAgentCap.card_le_one {O A : Finset (α × τ)} (h : RespectsAgentCap O A) (i : α) :
    (assignedTasks (A ∪ O) i).card ≤ 1 := by
  exact h i

/-- Computable boolean decision procedure for `RespectsAgentCap O A` over a finite agent set `α`. -/
def respectsAgentCapBool [Fintype α] (O A : Finset (α × τ)) : Bool :=
  decide (∀ i : α, (assignedTasks (A ∪ O) i).card ≤ 1)

/-- Correctness of `respectsAgentCapBool`. -/
theorem respectsAgentCapBool_eq_true_iff [Fintype α] {O A : Finset (α × τ)} :
    respectsAgentCapBool O A = true ↔ RespectsAgentCap O A := by
  simp only [respectsAgentCapBool, decide_eq_true_eq, respectsAgentCap_iff]

/-- The empty redundant assignment satisfies the agent-exclusivity constraint whenever `O` does. -/
theorem respectsAgentCap_empty {O : Finset (α × τ)} (hO : ∀ i, (assignedTasks O i).card ≤ 1) :
    RespectsAgentCap O ∅ := by
  intro i
  simpa only [Finset.empty_union] using hO i

/-- The agent-exclusivity constraint is downward closed (hereditary). -/
theorem RespectsAgentCap.subset {O A B : Finset (α × τ)} (hB : RespectsAgentCap O B)
    (hAB : A ⊆ B) :
    RespectsAgentCap O A := fun i ↦
  (Finset.card_le_card (assignedTasks_mono (Finset.union_subset_union_left hAB) i)).trans (hB i)

/-- Inserting `(i, j)` preserves `RespectsAgentCap O A` iff `A` satisfies it and agent `i` is
either already assigned to `j` in `A ∪ O` or unassigned in `A ∪ O`. -/
theorem respectsAgentCap_insert_iff {O A : Finset (α × τ)} {i : α} {j : τ} :
    RespectsAgentCap O (insert (i, j) A) ↔
      RespectsAgentCap O A ∧
        ((i, j) ∈ A ∪ O ∨ assignedTasks (A ∪ O) i = ∅) := by
  constructor
  · intro h
    refine ⟨h.subset (Finset.subset_insert _ _), ?_⟩
    by_cases hmem : (i, j) ∈ A ∪ O
    · exact Or.inl hmem
    · right
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      have hcard := h i
      simp only [Finset.insert_union, assignedTasks_insert, ↓reduceIte] at hcard
      have hjnot : j ∉ assignedTasks (A ∪ O) i := by
        rwa [mem_assignedTasks_iff]
      rw [Finset.card_insert_of_notMem hjnot] at hcard
      have hpos : 0 < (assignedTasks (A ∪ O) i).card := Finset.card_pos.mpr ⟨k, hk⟩
      omega
  · rintro ⟨hA, hmem | hempty⟩ a
    · rw [Finset.insert_union, Finset.insert_eq_of_mem hmem]
      exact hA a
    · rw [Finset.insert_union, assignedTasks_insert]
      split_ifs with hia
      · subst hia
        rw [hempty, Finset.card_insert_of_notMem (Finset.notMem_empty j), Finset.card_empty]
      · exact hA a

/-- Feasibility for Problem 1 (*Fair Supermodular Redundant Assignment*, `\label{FSRA}`,
eq. `\label{redundant}`, `main.tex:203-214`). -/
structure IsFSRAFeasible [Fintype α] [Fintype τ] (O : Finset (α × τ)) (N_d : ℕ)
    (A : Finset (α × τ)) : Prop where
  /-- Redundant edges are drawn from `F_O = F \ O`. -/
  subset_ground : A ⊆ groundSet O
  /-- At most `N_d - M` redundant edges are used. -/
  card_le : A.card ≤ N_d - Fintype.card τ
  /-- Every agent is assigned to at most one task across `A ∪ O`. -/
  respects_cap : RespectsAgentCap O A

/-- Any FSRA-feasible redundant assignment combined with a valid initial assignment `O` is
feasible for Definition 1 (*Fair Assignment*) with deployment size `N_d` (`main.tex:199-201`). -/
theorem IsFSRAFeasible.union_initial_isFairAssignmentFeasible [Fintype α] [Fintype τ]
    {O : Finset (α × τ)} (hO : IsInitialAssignment O) {N_d : ℕ} (hNd : Fintype.card τ ≤ N_d)
    {A : Finset (α × τ)} (hA : IsFSRAFeasible O N_d A) :
    IsFairAssignmentFeasible N_d (A ∪ O) := by
  have hdisj : Disjoint A O := by
    rw [Finset.disjoint_left]
    intro e heA
    exact mem_groundSet_iff.mp (hA.subset_ground heA)
  refine ⟨?_, hA.respects_cap, fun j ↦ ?_⟩
  · have hAcard : A.card ≤ N_d - Fintype.card τ := hA.card_le
    rw [Finset.card_union_of_disjoint hdisj, hO.card_eq]
    omega
  · have hsub : assignedAgents O j ⊆ assignedAgents (A ∪ O) j :=
      assignedAgents_mono Finset.subset_union_right j
    have hle := Finset.card_le_card hsub
    rw [hO.task_exact j] at hle
    exact hle

/-- Optimality of `(A_opt, ξ_opt)` for Problem 1 (`main.tex:203-214`, eq. `\label{redundant}`). -/
def IsFSRAOptimal [Fintype α] [Fintype τ] (J : τ → Finset (α × τ) → ℝ)
    (O : Finset (α × τ)) (N_d : ℕ) (A_opt : Finset (α × τ)) (ξ_opt : ℝ) : Prop :=
  IsFSRAFeasible O N_d A_opt ∧
    (∀ j : τ, J j A_opt ≤ ξ_opt) ∧
    ∀ A ξ, IsFSRAFeasible O N_d A → (∀ j : τ, J j A ≤ ξ) → ξ_opt ≤ ξ

/-- Equivalence between the epigraph formulation of Problem 1 and minimizing `max_j J_j(A)`. -/
theorem isFSRAOptimal_iff_min_maxCost [Fintype α] [Fintype τ] [Nonempty τ]
    (J : τ → Finset (α × τ) → ℝ) (O : Finset (α × τ)) (N_d : ℕ)
    (A_opt : Finset (α × τ)) (ξ_opt : ℝ) :
    IsFSRAOptimal J O N_d A_opt ξ_opt ↔
      IsFSRAFeasible O N_d A_opt ∧
        ξ_opt = maxCost J A_opt ∧
        ∀ A, IsFSRAFeasible O N_d A → maxCost J A_opt ≤ maxCost J A := by
  constructor
  · rintro ⟨hfeas, hle, hmin⟩
    have hmax_le : maxCost J A_opt ≤ ξ_opt := (maxCost_le_iff J A_opt ξ_opt).mpr hle
    have hξ_le : ξ_opt ≤ maxCost J A_opt :=
      hmin A_opt (maxCost J A_opt) hfeas fun j ↦ le_maxCost J A_opt j
    have heq : ξ_opt = maxCost J A_opt := le_antisymm hξ_le hmax_le
    refine ⟨hfeas, heq, fun A hA ↦ ?_⟩
    rw [← heq]
    exact hmin A (maxCost J A) hA fun j ↦ le_maxCost J A j
  · rintro ⟨hfeas, rfl, hmin⟩
    refine ⟨hfeas, fun j ↦ le_maxCost J A_opt j, fun A ξ hA hAξ ↦ ?_⟩
    exact (hmin A hA).trans ((maxCost_le_iff J A ξ).mpr hAξ)

/-- Feasibility for the relaxed FSRA problem (eq. `\label{relaxed}`, `main.tex:238-245`), where
the redundant cardinality budget is relaxed by a factor `r`. -/
structure IsRelaxedFSRAFeasible [Fintype α] [Fintype τ] (O : Finset (α × τ)) (N_d : ℕ) (r : ℝ)
    (A : Finset (α × τ)) : Prop where
  /-- Redundant edges are drawn from `F_O = F \ O`. -/
  subset_ground : A ⊆ groundSet O
  /-- At most `r * (N_d - M)` redundant edges are used. -/
  card_le : (A.card : ℝ) ≤ r * ((N_d - Fintype.card τ : ℕ) : ℝ)
  /-- Every agent is assigned to at most one task across `A ∪ O`. -/
  respects_cap : RespectsAgentCap O A

/-- Every FSRA-feasible assignment is feasible for the relaxed FSRA problem whenever `1 ≤ r`. -/
theorem IsFSRAFeasible.isRelaxedFSRAFeasible [Fintype α] [Fintype τ] {O : Finset (α × τ)}
    {N_d : ℕ} {r : ℝ} (hr : 1 ≤ r) {A : Finset (α × τ)} (hA : IsFSRAFeasible O N_d A) :
    IsRelaxedFSRAFeasible O N_d r A := by
  refine ⟨hA.subset_ground, ?_, hA.respects_cap⟩
  calc (A.card : ℝ) ≤ ((N_d - Fintype.card τ : ℕ) : ℝ) := by exact_mod_cast hA.card_le
    _ = 1 * ((N_d - Fintype.card τ : ℕ) : ℝ) := (one_mul _).symm
    _ ≤ r * ((N_d - Fintype.card τ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)

/-- Feasibility for sub-problem eq. `\label{sub}` (`main.tex:226-232`) at cost threshold `ξ`. -/
def IsSubproblemFeasible [Fintype α] [Fintype τ] (J : τ → Finset (α × τ) → ℝ)
    (O : Finset (α × τ)) (ξ : ℝ) (A : Finset (α × τ)) : Prop :=
  A ⊆ groundSet O ∧ (∀ j : τ, J j A ≤ ξ) ∧ RespectsAgentCap O A

end FSRA

/-- Deployment-size constraint (`main.tex:254`): for `r > 0`, the relaxed redundant budget
`r * (N_d - M)` does not exceed `N - M` iff `N_d ≤ (N - M) / r + M`. -/
theorem deployment_size_bound_iff {N M N_d : ℕ} {r : ℝ} (hr : 0 < r) :
    r * ((N_d : ℝ) - M) ≤ (N : ℝ) - M ↔ (N_d : ℝ) ≤ ((N : ℝ) - M) / r + M := by
  rw [← sub_le_iff_le_add, le_div_iff₀' hr]

/-! ## Truncation and average transformation (`main.tex:262-270`, eq. `\label{sub_trunc}`) -/

section Truncation

/-- Truncated task cost `\hat{J}_j(A) = max {J_j(A), ξ}` (`main.tex:262`). -/
def truncatedCost {E τ : Type*} (J : τ → Finset E → ℝ) (ξ : ℝ) (j : τ) (A : Finset E) : ℝ :=
  max (J j A) ξ

/-- Value equation for `truncatedCost`. -/
theorem truncatedCost_eq {E τ : Type*} (J : τ → Finset E → ℝ) (ξ : ℝ) (j : τ) (A : Finset E) :
    truncatedCost J ξ j A = max (J j A) ξ := by
  rfl

variable {E τ : Type*} [Fintype τ]

/-- Average truncated task cost `\bar{J}(A, ξ) = (1 / M) ∑_j max {J_j(A), ξ}`
(`main.tex:262`, eq. `\label{sub_trunc}`, Algorithm 1 line 1). -/
noncomputable def avgTruncatedCost (J : τ → Finset E → ℝ) (ξ : ℝ) (A : Finset E) : ℝ :=
  (∑ j : τ, truncatedCost J ξ j A) / Fintype.card τ

/-- Value equation for `avgTruncatedCost`. -/
theorem avgTruncatedCost_eq (J : τ → Finset E → ℝ) (ξ : ℝ) (A : Finset E) :
    avgTruncatedCost J ξ A = (∑ j : τ, max (J j A) ξ) / Fintype.card τ := by
  rfl

/-- `avgTruncatedCost J ξ` is antitone whenever every task cost `J j` is antitone. -/
theorem antitone_avgTruncatedCost {J : τ → Finset E → ℝ} (hanti : ∀ j, Antitone (J j)) (ξ : ℝ) :
    Antitone (avgTruncatedCost J ξ) := by
  intro A B hAB
  unfold avgTruncatedCost truncatedCost
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ max_le_max_right ξ (hanti j hAB))
    (Nat.cast_nonneg _)

/-- Truncation and averaging preserve supermodularity (`main.tex:262`): if every `J j` is
antitone and supermodular, then `avgTruncatedCost J ξ` is supermodular. -/
theorem isSupermodular_avgTruncatedCost [DecidableEq E] {J : τ → Finset E → ℝ}
    (hsup : ∀ j, IsSupermodular (J j)) (hanti : ∀ j, Antitone (J j)) (ξ : ℝ) :
    IsSupermodular (avgTruncatedCost J ξ) := by
  unfold avgTruncatedCost
  refine (isSupermodular_sum Finset.univ fun j _ ↦ ?_).div_nonneg_right (Nat.cast_nonneg _)
  exact (hsup j).max_const (hanti j) ξ

/-- The average truncated cost is always at least `ξ` when the task set is nonempty
(`main.tex:262`). -/
theorem le_avgTruncatedCost [Nonempty τ] (J : τ → Finset E → ℝ) (ξ : ℝ) (A : Finset E) :
    ξ ≤ avgTruncatedCost J ξ A := by
  unfold avgTruncatedCost truncatedCost
  have hM : (0 : ℝ) < Fintype.card τ := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hM]
  calc ξ * (Fintype.card τ : ℝ)
      = ∑ _j : τ, ξ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j : τ, max (J j A) ξ := Finset.sum_le_sum fun j _ ↦ le_max_right _ _

/-- Equivalence between `avgTruncatedCost J ξ A = ξ` and `∀ j, J j A ≤ ξ` (`main.tex:262`). -/
theorem avgTruncatedCost_eq_iff [Nonempty τ] (J : τ → Finset E → ℝ) (ξ : ℝ) (A : Finset E) :
    avgTruncatedCost J ξ A = ξ ↔ ∀ j : τ, J j A ≤ ξ := by
  have hM : (0 : ℝ) < Fintype.card τ := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro heq j
    unfold avgTruncatedCost truncatedCost at heq
    have hsum : ∑ k : τ, max (J k A) ξ = ∑ _k : τ, ξ := by
      rw [div_eq_iff hM.ne'] at heq
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using heq
    have hle : ∀ k ∈ (Finset.univ : Finset τ), ξ ≤ max (J k A) ξ :=
      fun k _ ↦ le_max_right _ _
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm
    have hj := hall j (Finset.mem_univ j)
    exact (le_max_left (J j A) ξ).trans hj.symm.le
  · intro hall
    unfold avgTruncatedCost truncatedCost
    have hsum : ∑ j : τ, max (J j A) ξ = ∑ _j : τ, ξ :=
      Finset.sum_congr rfl fun j _ ↦ max_eq_right (hall j)
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
      mul_div_cancel_right₀ ξ hM.ne']

/-- Equivalence between `avgTruncatedCost J ξ A ≤ ξ` and `∀ j, J j A ≤ ξ` (`main.tex:262`). -/
theorem avgTruncatedCost_le_iff [Nonempty τ] (J : τ → Finset E → ℝ) (ξ : ℝ) (A : Finset E) :
    avgTruncatedCost J ξ A ≤ ξ ↔ ∀ j : τ, J j A ≤ ξ := by
  constructor
  · intro hle
    exact (avgTruncatedCost_eq_iff J ξ A).mp (le_antisymm hle (le_avgTruncatedCost J ξ A))
  · intro hall
    exact ((avgTruncatedCost_eq_iff J ξ A).mpr hall).le

/-- Equivalence between `avgTruncatedCost J ξ A ≤ ξ` and `maxCost J A ≤ ξ`. -/
theorem avgTruncatedCost_le_iff_maxCost_le [Nonempty τ] (J : τ → Finset E → ℝ) (ξ : ℝ)
    (A : Finset E) :
    avgTruncatedCost J ξ A ≤ ξ ↔ maxCost J A ≤ ξ := by
  rw [avgTruncatedCost_le_iff, maxCost_le_iff]

/-- Upper bound `avgTruncatedCost J ξ A ≤ max (maxCost J A) ξ`. -/
theorem avgTruncatedCost_le_max_maxCost [Nonempty τ] (J : τ → Finset E → ℝ) (ξ : ℝ)
    (A : Finset E) :
    avgTruncatedCost J ξ A ≤ max (maxCost J A) ξ := by
  unfold avgTruncatedCost truncatedCost
  have hM : (0 : ℝ) < Fintype.card τ := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hM]
  calc ∑ j : τ, max (J j A) ξ
      ≤ ∑ _j : τ, max (maxCost J A) ξ :=
        Finset.sum_le_sum fun j _ ↦ max_le_max_right ξ (le_maxCost J A j)
    _ = max (maxCost J A) ξ * Fintype.card τ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Exact equivalence between sub-problem eq. `\label{sub}` (`main.tex:226-232`) and truncated
sub-problem eq. `\label{sub_trunc}` (`main.tex:264-270`). -/
theorem isSubproblemFeasible_iff_truncated {α : Type*} [DecidableEq α] [DecidableEq τ]
    [Fintype α] [Nonempty τ] (J : τ → Finset (α × τ) → ℝ) (O : Finset (α × τ))
    (ξ : ℝ) (A : Finset (α × τ)) :
    IsSubproblemFeasible J O ξ A ↔
      A ⊆ groundSet O ∧ avgTruncatedCost J ξ A = ξ ∧ RespectsAgentCap O A := by
  unfold IsSubproblemFeasible
  rw [avgTruncatedCost_eq_iff]

end Truncation

end Papers.arxiv_2102_06265
