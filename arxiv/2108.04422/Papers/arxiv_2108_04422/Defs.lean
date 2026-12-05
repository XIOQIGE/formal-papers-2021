module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy McMahan, "A $D$-competitive
   algorithm for the Multilevel Aggregation Problem with Deadlines", arXiv:2108.04422,
   https://arxiv.org/abs/2108.04422. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Multilevel Aggregation Problem with Deadlines (MLAPD): Core Definitions

This module formalizes the foundational definitions of Section 2 (Preliminaries,
`main.tex:98-112`) of Jeremy McMahan, *"A $D$-competitive algorithm for the Multilevel
Aggregation Problem with Deadlines"* (`arXiv:2108.04422`).

## Main definitions

- `WeightedRootedTree`: a rooted tree `graph : SimpleGraph V` (`graph.IsTree`) with chosen root
  and strictly positive node costs `cost : V → ℝ`.
- `WeightedRootedTree.level`, `WeightedRootedTree.depth`: node level `L_v` (number of vertices on
  the root-to-`v` path) and tree depth `D = max_v L_v`.
- `WeightedRootedTree.pathTo`, `WeightedRootedTree.subpath`, `WeightedRootedTree.subpathDiff`:
  root-to-node paths `P(r → v)`, subtree paths `P(v → w)`, and path differences `P(v → w | S)`.
- `Request`, `Service`, `Schedule`, `MLAPDInstance`: requests `(v, a, d)`, subtree services
  `(S, t)`, schedules, feasibility, and optimality.
- `MLAPDInstance.sortedReqs`: canonical listing of requests in strictly increasing deadline order.
- `MLAPDInstance.activeRequests`, `MLAPDInstance.activeSubtreeRequests`,
  `MLAPDInstance.nodeDeadline`, `nos`, `MLAPDInstance.IsLate`,
  `MLAPDInstance.IsCriticallyOverdue`: active requests `T_v^t`, urgency `d^t(v)`, next optimal
  service time `nos_v^t`, lateness, and critical overdueness.
-/

public section

namespace Papers.arxiv_2108_04422

open SimpleGraph

/-! ### Weighted Rooted Trees -/

/-- A node-weighted rooted tree `(T, r, c)` with strictly positive node costs
(`main.tex:101`). -/
@[ext]
structure WeightedRootedTree (V : Type*) where
  /-- Underlying simple graph of the tree. -/
  graph : SimpleGraph V
  /-- Proof that `graph` is a tree. -/
  isTree : graph.IsTree
  /-- Distinguished root vertex `r`. -/
  root : V
  /-- Node cost function `c : V → ℝ`. -/
  cost : V → ℝ
  /-- Every node has strictly positive cost. -/
  cost_pos : ∀ v : V, 0 < cost v

namespace WeightedRootedTree

variable {V : Type*} (T : WeightedRootedTree V)

/-- `T.IsAncestor u v` means `u` lies on the unique path from `T.root` to `v`. -/
def IsAncestor (u v : V) : Prop :=
  T.isTree.IsAncestor T.root u v

/-- `T.IsProperAncestor u v` means `u` is an ancestor of `v` with `u ≠ v`. -/
def IsProperAncestor (u v : V) : Prop :=
  T.IsAncestor u v ∧ u ≠ v

/-- `T.IsChild u v` means `v` is a child of `u` in the rooted tree `T`. -/
def IsChild (u v : V) : Prop :=
  T.isTree.IsChild T.root u v

/-- The level `L_v` of a node `v`: the number of nodes on the unique path from `T.root` to `v`
(`main.tex:101`). -/
noncomputable def level (v : V) : ℕ :=
  T.graph.vertexLength T.root v + 1

/-- The depth `D` of a finite rooted tree: the maximum level over all vertices
(`main.tex:101`). -/
noncomputable def depth [Fintype V] : ℕ :=
  Finset.univ.sup T.level

/-- The set of nodes `P(r → v)` on the unique path from the root to `v` (`main.tex:107`). -/
noncomputable def pathTo [DecidableEq V] (v : V) : Finset V :=
  T.isTree.ancestorFinset T.root v

/-- The set of nodes `P(v → w)` on the path from `v` to `w` in `T_v` (`main.tex:107`). -/
noncomputable def subpath [DecidableEq V] (v w : V) : Finset V := by
  classical
  exact (T.pathTo w).filter (fun u ↦ T.IsAncestor v u)

/-- The set of nodes `P(v → w | S) = P(v → w) \ S` not already in `S` (`main.tex:107`). -/
noncomputable def subpathDiff [DecidableEq V] (v w : V) (S : Finset V) : Finset V :=
  T.subpath v w \ S

/-- The total cost `c(S) = ∑ u ∈ S, c(u)` of a finite set of nodes (`main.tex:103`). -/
def nodeSetCost (S : Finset V) : ℝ :=
  ∑ u ∈ S, T.cost u

/-- The subtree property of a service node set `S`: it contains the root and is closed under
taking ancestors (`main.tex:103`). -/
def IsSubtree (S : Finset V) : Prop :=
  T.root ∈ S ∧ ∀ ⦃u v : V⦄, v ∈ S → T.IsAncestor u v → u ∈ S

theorem isAncestor_refl (v : V) : T.IsAncestor v v :=
  T.isTree.isAncestor_refl T.root v

theorem isAncestor_root (v : V) : T.IsAncestor T.root v :=
  T.isTree.isAncestor_root T.root v

theorem isAncestor_root_iff {u : V} : T.IsAncestor u T.root ↔ u = T.root :=
  T.isTree.isAncestor_root_iff

theorem isAncestor_antisymm {u v : V} (huv : T.IsAncestor u v) (hvu : T.IsAncestor v u) :
    u = v :=
  T.isTree.isAncestor_antisymm huv hvu

theorem isAncestor_trans {u v w : V} (huv : T.IsAncestor u v) (hvw : T.IsAncestor v w) :
    T.IsAncestor u w :=
  T.isTree.isAncestor_trans huv hvw

theorem isProperAncestor_iff {u v : V} :
    T.IsProperAncestor u v ↔ T.IsAncestor u v ∧ u ≠ v :=
  Iff.rfl

theorem isAncestor_iff_dist_add_dist_eq {u v : V} :
    T.IsAncestor u v ↔
      T.graph.dist T.root u + T.graph.dist u v = T.graph.dist T.root v :=
  T.isTree.isAncestor_iff_dist_add_dist_eq

theorem isChild_iff_adj_and_dist_eq {u v : V} :
    T.IsChild u v ↔ T.graph.Adj u v ∧ T.graph.dist T.root v = T.graph.dist T.root u + 1 :=
  T.isTree.isChild_iff_adj_and_dist_eq

/-- The parent of `v` in `T` (sending `T.root` to itself). -/
noncomputable def parent (v : V) : V :=
  T.isTree.treeParent T.root v

theorem isChild_parent {v : V} (hv : v ≠ T.root) : T.IsChild (T.parent v) v :=
  T.isTree.isChild_treeParent hv

theorem isAncestor_iff_eq_or_isAncestor_parent {u v : V} (hv : v ≠ T.root) :
    T.IsAncestor u v ↔ u = v ∨ T.IsAncestor u (T.parent v) :=
  T.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hv

theorem isAncestor_of_isChild {u v : V} (h : T.IsChild u v) : T.IsAncestor u v :=
  h.isAncestor

theorem isProperAncestor_of_isChild {u v : V} (h : T.IsChild u v) : T.IsProperAncestor u v :=
  ⟨h.isAncestor, h.ne⟩

theorem level_eq_dist_add_one (v : V) : T.level v = T.graph.dist T.root v + 1 := by
  simp [level, SimpleGraph.vertexLength_def]

theorem depth_le_iff [Fintype V] {k : ℕ} : T.depth ≤ k ↔ ∀ v : V, T.level v ≤ k := by
  simp [depth]

theorem level_root : T.level T.root = 1 := by
  simp [level, SimpleGraph.vertexLength_self]

theorem one_le_level (v : V) : 1 ≤ T.level v :=
  Nat.succ_le_succ (Nat.zero_le _)

theorem level_eq_one_iff {v : V} : T.level v = 1 ↔ v = T.root := by
  unfold level
  rw [Nat.add_eq_right, T.isTree.vertexLength_eq_zero_iff]

theorem level_le_of_isAncestor {u v : V} (h : T.IsAncestor u v) : T.level u ≤ T.level v :=
  Nat.succ_le_succ (T.isTree.vertexLength_le_of_isAncestor h)

theorem level_lt_of_isProperAncestor {u v : V} (h : T.IsProperAncestor u v) :
    T.level u < T.level v :=
  Nat.succ_lt_succ (T.isTree.vertexLength_lt_of_isAncestor_ne h.1 h.2)

theorem level_eq_succ_of_isChild {u v : V} (h : T.IsChild u v) :
    T.level v = T.level u + 1 := by
  unfold level
  rw [h.vertexLength_eq]

theorem level_le_depth [Fintype V] (v : V) : T.level v ≤ T.depth :=
  Finset.le_sup (f := T.level) (Finset.mem_univ v)

theorem one_le_depth [Fintype V] : 1 ≤ T.depth :=
  (T.one_le_level T.root).trans (T.level_le_depth T.root)

theorem depth_pos [Fintype V] : 0 < T.depth :=
  T.one_le_depth

theorem mem_pathTo_iff [DecidableEq V] {u v : V} : u ∈ T.pathTo v ↔ T.IsAncestor u v :=
  T.isTree.mem_ancestorFinset_iff

theorem card_pathTo [DecidableEq V] (v : V) : (T.pathTo v).card = T.level v :=
  T.isTree.card_ancestorFinset T.root v

theorem root_mem_pathTo [DecidableEq V] (v : V) : T.root ∈ T.pathTo v :=
  T.mem_pathTo_iff.mpr (T.isAncestor_root v)

theorem self_mem_pathTo [DecidableEq V] (v : V) : v ∈ T.pathTo v :=
  T.mem_pathTo_iff.mpr (T.isAncestor_refl v)

theorem pathTo_root [DecidableEq V] : T.pathTo T.root = {T.root} :=
  T.isTree.ancestorFinset_root T.root

theorem pathTo_subset_of_isAncestor [DecidableEq V] {u v : V} (h : T.IsAncestor u v) :
    T.pathTo u ⊆ T.pathTo v := by
  intro w hw
  exact T.mem_pathTo_iff.mpr (T.isAncestor_trans (T.mem_pathTo_iff.mp hw) h)

theorem mem_subpath_iff [DecidableEq V] {u v w : V} :
    u ∈ T.subpath v w ↔ T.IsAncestor v u ∧ T.IsAncestor u w := by
  classical
  simp [subpath, T.mem_pathTo_iff, and_comm]

theorem subpath_root [DecidableEq V] (w : V) : T.subpath T.root w = T.pathTo w := by
  ext u
  simp [T.mem_subpath_iff, T.mem_pathTo_iff, T.isAncestor_root]

theorem subpath_subset_pathTo [DecidableEq V] (v w : V) : T.subpath v w ⊆ T.pathTo w := by
  intro u hu
  exact T.mem_pathTo_iff.mpr (T.mem_subpath_iff.mp hu).2

theorem mem_subpathDiff_iff [DecidableEq V] {u v w : V} {S : Finset V} :
    u ∈ T.subpathDiff v w S ↔ T.IsAncestor v u ∧ T.IsAncestor u w ∧ u ∉ S := by
  simp [subpathDiff, T.mem_subpath_iff, and_assoc]

theorem subpathDiff_disjoint [DecidableEq V] (v w : V) (S : Finset V) :
    Disjoint S (T.subpathDiff v w S) :=
  Finset.disjoint_sdiff

theorem union_subpathDiff_eq [DecidableEq V] (v w : V) (S : Finset V) :
    S ∪ T.subpathDiff v w S = S ∪ T.subpath v w :=
  Finset.union_sdiff_self_eq_union

theorem subpathDiff_eq_empty_of_mem [DecidableEq V] {v w : V} {S : Finset V}
    (hS : T.IsSubtree S) (hw : w ∈ S) : T.subpathDiff v w S = ∅ := by
  ext u
  simp only [T.mem_subpathDiff_iff, Finset.notMem_empty, iff_false, not_and, not_not]
  intro _ huw
  exact hS.2 hw huw

theorem mem_subpathDiff_self [DecidableEq V] {v w : V} {S : Finset V}
    (hvw : T.IsAncestor v w) (hw : w ∉ S) : w ∈ T.subpathDiff v w S :=
  T.mem_subpathDiff_iff.mpr ⟨hvw, T.isAncestor_refl w, hw⟩

theorem isProperAncestor_of_mem_subpathDiff [DecidableEq V] {u v w : V} {S : Finset V}
    (hv : v ∈ S) (hu : u ∈ T.subpathDiff v w S) : T.IsProperAncestor v u := by
  rcases T.mem_subpathDiff_iff.mp hu with ⟨hvu, _, huS⟩
  exact ⟨hvu, fun heq ↦ huS (heq ▸ hv)⟩

theorem isSubtree_pathTo [DecidableEq V] (v : V) : T.IsSubtree (T.pathTo v) := by
  refine ⟨T.root_mem_pathTo v, ?_⟩
  intro u w hw huw
  exact T.mem_pathTo_iff.mpr (T.isAncestor_trans huw (T.mem_pathTo_iff.mp hw))

theorem pathTo_subset_of_mem [DecidableEq V] {S : Finset V} (hS : T.IsSubtree S) {v : V}
    (hv : v ∈ S) : T.pathTo v ⊆ S := by
  intro u hu
  exact hS.2 hv (T.mem_pathTo_iff.mp hu)

theorem isSubtree_union [DecidableEq V] {S₁ S₂ : Finset V}
    (h₁ : T.IsSubtree S₁) (h₂ : T.IsSubtree S₂) : T.IsSubtree (S₁ ∪ S₂) := by
  refine ⟨Finset.mem_union_left _ h₁.1, ?_⟩
  intro u v hv huv
  rcases Finset.mem_union.mp hv with hv₁ | hv₂
  · exact Finset.mem_union_left _ (h₁.2 hv₁ huv)
  · exact Finset.mem_union_right _ (h₂.2 hv₂ huv)

theorem isAncestor_or_isAncestor_of_common_descendant {u v w : V}
    (hu : T.IsAncestor u w) (hv : T.IsAncestor v w) :
    T.IsAncestor u v ∨ T.IsAncestor v u := by
  have hp := T.isTree.uniquePath_append_of_mem_support
    ((T.isTree.isAncestor_def T.root v w).mp hv)
  have hu_sup : u ∈ (T.isTree.uniquePath T.root w).support :=
    (T.isTree.isAncestor_def T.root u w).mp hu
  rw [← hp, SimpleGraph.Walk.support_append] at hu_sup
  rcases List.mem_append.mp hu_sup with hu1 | hu2
  · exact Or.inl ((T.isTree.isAncestor_def T.root u v).mpr hu1)
  · right
    have hu_vw : u ∈ (T.isTree.uniquePath v w).support := List.mem_of_mem_tail hu2
    have hlen := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hu_vw
    have hrvw := T.isTree.isAncestor_iff_dist_add_dist_eq.mp hv
    have hruw := T.isTree.isAncestor_iff_dist_add_dist_eq.mp hu
    have htri : T.graph.dist T.root u ≤ T.graph.dist T.root v + T.graph.dist v u := by
      have hwalk := T.graph.dist_le
        ((T.isTree.uniquePath T.root v).append (T.isTree.uniquePath v u))
      rw [SimpleGraph.Walk.length_append, T.isTree.uniquePath_length_eq_dist,
        T.isTree.uniquePath_length_eq_dist] at hwalk
      exact hwalk
    change T.isTree.IsAncestor T.root v u
    rw [T.isTree.isAncestor_iff_dist_add_dist_eq]
    omega

theorem isSubtree_union_subpath [DecidableEq V] {S : Finset V} (hS : T.IsSubtree S)
    {v w : V} (hv : v ∈ S) : T.IsSubtree (S ∪ T.subpath v w) := by
  refine ⟨Finset.mem_union_left _ hS.1, ?_⟩
  intro u x hx hux
  rcases Finset.mem_union.mp hx with hxS | hxP
  · exact Finset.mem_union_left _ (hS.2 hxS hux)
  · rcases T.mem_subpath_iff.mp hxP with ⟨hvx, hxw⟩
    have huw : T.IsAncestor u w := T.isAncestor_trans hux hxw
    rcases T.isAncestor_or_isAncestor_of_common_descendant hux hvx with huv | hvu
    · exact Finset.mem_union_left _ (hS.2 hv huv)
    · exact Finset.mem_union_right _ (T.mem_subpath_iff.mpr ⟨hvu, huw⟩)

theorem isSubtree_union_subpathDiff [DecidableEq V] {S : Finset V} (hS : T.IsSubtree S)
    {v w : V} (hv : v ∈ S) : T.IsSubtree (S ∪ T.subpathDiff v w S) := by
  rw [T.union_subpathDiff_eq]
  exact T.isSubtree_union_subpath hS hv

theorem isSubtree_iff {S : Finset V} :
    T.IsSubtree S ↔ T.root ∈ S ∧ ∀ ⦃u v : V⦄, v ∈ S → T.IsAncestor u v → u ∈ S :=
  Iff.rfl

theorem nodeSetCost_eq_sum (S : Finset V) : T.nodeSetCost S = ∑ u ∈ S, T.cost u := by
  rfl

theorem nodeSetCost_empty : T.nodeSetCost ∅ = 0 := by
  simp [nodeSetCost]

theorem nodeSetCost_singleton (v : V) : T.nodeSetCost {v} = T.cost v := by
  simp [nodeSetCost]

theorem nodeSetCost_nonneg (S : Finset V) : 0 ≤ T.nodeSetCost S :=
  Finset.sum_nonneg fun u _ ↦ (T.cost_pos u).le

theorem nodeSetCost_pos_of_nonempty {S : Finset V} (hS : S.Nonempty) : 0 < T.nodeSetCost S :=
  Finset.sum_pos (fun u _ ↦ T.cost_pos u) hS

@[gcongr]
theorem nodeSetCost_mono {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    T.nodeSetCost S₁ ≤ T.nodeSetCost S₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun u _ _ ↦ (T.cost_pos u).le

theorem nodeSetCost_lt_of_ssubset {S₁ S₂ : Finset V} (h : S₁ ⊂ S₂) :
    T.nodeSetCost S₁ < T.nodeSetCost S₂ := by
  classical
  have hsub : S₁ ⊆ S₂ := h.subset
  have hne : (S₂ \ S₁).Nonempty := Finset.sdiff_nonempty.mpr h.not_subset
  have hsum : T.nodeSetCost (S₂ \ S₁) + T.nodeSetCost S₁ = T.nodeSetCost S₂ :=
    Finset.sum_sdiff (f := T.cost) hsub
  have hpos : 0 < T.nodeSetCost (S₂ \ S₁) := T.nodeSetCost_pos_of_nonempty hne
  linarith

theorem nodeSetCost_union_disjoint [DecidableEq V] {S₁ S₂ : Finset V} (h : Disjoint S₁ S₂) :
    T.nodeSetCost (S₁ ∪ S₂) = T.nodeSetCost S₁ + T.nodeSetCost S₂ :=
  Finset.sum_union h

theorem nodeSetCost_sdiff [DecidableEq V] {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    T.nodeSetCost (S₂ \ S₁) = T.nodeSetCost S₂ - T.nodeSetCost S₁ := by
  have hsum : T.nodeSetCost (S₂ \ S₁) + T.nodeSetCost S₁ = T.nodeSetCost S₂ :=
    Finset.sum_sdiff (f := T.cost) h
  linarith

end WeightedRootedTree

/-! ### Requests, Services, Schedules, and MLAPD Instances -/

/-- A request `ρ = (v, a, d)` issued at node `v` with arrival time `a` and deadline `d`
(`main.tex:101`). -/
@[ext]
structure Request (V Time : Type*) [LinearOrder Time] where
  /-- The tree node at which the request is issued. -/
  node : V
  /-- The arrival time `a_ρ`. -/
  arrival : Time
  /-- The deadline `d_ρ`. -/
  deadline : Time
  /-- Feasibility of the request window `a_ρ ≤ d_ρ`. -/
  arrival_le_deadline : arrival ≤ deadline

instance Request.instDecidableEq {V Time : Type*} [DecidableEq V] [LinearOrder Time] :
    DecidableEq (Request V Time) := fun a b ↦
  if h1 : a.node = b.node then
    if h2 : a.arrival = b.arrival then
      if h3 : a.deadline = b.deadline then
        isTrue (Request.ext h1 h2 h3)
      else isFalse fun h ↦ h3 (congrArg Request.deadline h)
    else isFalse fun h ↦ h2 (congrArg Request.arrival h)
  else isFalse fun h ↦ h1 (congrArg Request.node h)

/-- A service `(S, t)` transmitting a subtree `S` containing the root at time `t`
(`main.tex:103`). -/
@[ext]
structure Service {V : Type*} (T : WeightedRootedTree V) (Time : Type*) where
  /-- The transmitted node set `S`. -/
  nodes : Finset V
  /-- Proof that `S` satisfies the subtree property (contains root, ancestor-closed). -/
  isSubtree : T.IsSubtree nodes
  /-- Transmission time `t`. -/
  time : Time

/-- A schedule is a finite list of services `(S_1, t_1), …, (S_k, t_k)` (`main.tex:103`). -/
abbrev Schedule {V : Type*} (T : WeightedRootedTree V) (Time : Type*) : Type _ :=
  List (Service T Time)

/-- A request `ρ = (v, a, d)` is satisfied by a service `(S, t)` iff `v ∈ S` and `a ≤ t ≤ d`
(`main.tex:103`). -/
def Request.IsSatisfiedBy {V Time : Type*} [LinearOrder Time] {T : WeightedRootedTree V}
    (ρ : Request V Time) (s : Service T Time) : Prop :=
  ρ.node ∈ s.nodes ∧ ρ.arrival ≤ s.time ∧ s.time ≤ ρ.deadline

theorem Request.isSatisfiedBy_iff {V Time : Type*} [LinearOrder Time] {T : WeightedRootedTree V}
    {ρ : Request V Time} {s : Service T Time} :
    ρ.IsSatisfiedBy s ↔ ρ.node ∈ s.nodes ∧ ρ.arrival ≤ s.time ∧ s.time ≤ ρ.deadline :=
  Iff.rfl

/-- A request is satisfied by a schedule if some service in the schedule satisfies it
(`main.tex:103`). -/
def IsSatisfiedBySchedule {V Time : Type*} [LinearOrder Time] {T : WeightedRootedTree V}
    (sched : Schedule T Time) (ρ : Request V Time) : Prop :=
  ∃ s ∈ sched, ρ.IsSatisfiedBy s

theorem isSatisfiedBySchedule_iff {V Time : Type*} [LinearOrder Time] {T : WeightedRootedTree V}
    {sched : Schedule T Time} {ρ : Request V Time} :
    IsSatisfiedBySchedule sched ρ ↔ ∃ s ∈ sched, ρ.IsSatisfiedBy s :=
  Iff.rfl

/-- The total cost `∑_i c(S_i)` of a schedule (`main.tex:103`). -/
def scheduleCost {V Time : Type*} {T : WeightedRootedTree V} (sched : Schedule T Time) : ℝ :=
  (sched.map fun s ↦ T.nodeSetCost s.nodes).sum

theorem scheduleCost_eq_sum {V Time : Type*} {T : WeightedRootedTree V} (sched : Schedule T Time) :
    scheduleCost sched = (sched.map fun s ↦ T.nodeSetCost s.nodes).sum := by
  rfl

theorem scheduleCost_nil {V Time : Type*} {T : WeightedRootedTree V} :
    scheduleCost ([] : Schedule T Time) = 0 := by
  simp [scheduleCost]

theorem scheduleCost_cons {V Time : Type*} {T : WeightedRootedTree V}
    (s : Service T Time) (sched : Schedule T Time) :
    scheduleCost (s :: sched) = T.nodeSetCost s.nodes + scheduleCost sched := by
  simp [scheduleCost]

theorem scheduleCost_append {V Time : Type*} {T : WeightedRootedTree V}
    (sched₁ sched₂ : Schedule T Time) :
    scheduleCost (sched₁ ++ sched₂) = scheduleCost sched₁ + scheduleCost sched₂ := by
  simp [scheduleCost]

theorem scheduleCost_nonneg {V Time : Type*} {T : WeightedRootedTree V}
    (sched : Schedule T Time) : 0 ≤ scheduleCost sched := by
  induction sched with
  | nil => simp [scheduleCost]
  | cons s rest ih =>
    rw [scheduleCost_cons]
    exact add_nonneg (T.nodeSetCost_nonneg s.nodes) ih

/-- An instance `(T, R)` of the Multilevel Aggregation Problem with Deadlines, with distinct
request deadlines (`main.tex:101`). -/
structure MLAPDInstance (V Time : Type*) [LinearOrder Time] where
  /-- The underlying weighted rooted tree `T`. -/
  tree : WeightedRootedTree V
  /-- The finite set of requests `R`. -/
  reqs : Finset (Request V Time)
  /-- Standing WLOG assumption that all requests have distinct deadlines (`main.tex:101`). -/
  distinctDeadlines : (reqs : Set (Request V Time)).InjOn Request.deadline

namespace MLAPDInstance

variable {V Time : Type*} [LinearOrder Time] (I : MLAPDInstance V Time)

/-- A schedule is feasible (a solution to MLAPD) if it satisfies every request in `I.reqs`
(`main.tex:103`). -/
def IsFeasibleSchedule (sched : Schedule I.tree Time) : Prop :=
  ∀ ρ ∈ I.reqs, IsSatisfiedBySchedule sched ρ

theorem isFeasibleSchedule_iff {sched : Schedule I.tree Time} :
    I.IsFeasibleSchedule sched ↔ ∀ ρ ∈ I.reqs, IsSatisfiedBySchedule sched ρ :=
  Iff.rfl

/-- A schedule is optimal if it is feasible and has minimum total cost among all feasible
schedules. -/
def IsOptimalSchedule (opt : Schedule I.tree Time) : Prop :=
  I.IsFeasibleSchedule opt ∧ ∀ sched, I.IsFeasibleSchedule sched →
    scheduleCost opt ≤ scheduleCost sched

theorem isOptimalSchedule_iff {opt : Schedule I.tree Time} :
    I.IsOptimalSchedule opt ↔
      I.IsFeasibleSchedule opt ∧
        ∀ sched, I.IsFeasibleSchedule sched → scheduleCost opt ≤ scheduleCost sched :=
  Iff.rfl

/-- Uniqueness of a request in `I.reqs` with a given deadline. -/
theorem eq_of_deadline_eq {ρ₁ ρ₂ : Request V Time} (h₁ : ρ₁ ∈ I.reqs) (h₂ : ρ₂ ∈ I.reqs)
    (hd : ρ₁.deadline = ρ₂.deadline) : ρ₁ = ρ₂ :=
  I.distinctDeadlines h₁ h₂ hd

/-- The finite set of deadlines of all requests in `I`. -/
noncomputable def deadlineSet : Finset Time := by
  classical
  exact I.reqs.image Request.deadline

theorem card_deadlineSet : I.deadlineSet.card = I.reqs.card := by
  classical
  exact Finset.card_image_of_injOn I.distinctDeadlines

/-- Canonical ordering of `I.reqs` in strictly increasing deadline order. -/
noncomputable def sortedReqs : List (Request V Time) := by
  classical
  let emb := I.deadlineSet.orderEmbOfFin rfl
  exact List.ofFn fun i : Fin I.deadlineSet.card ↦
    have hmem : emb i ∈ I.reqs.image Request.deadline :=
      Finset.orderEmbOfFin_mem I.deadlineSet rfl i
    (Finset.mem_image.mp hmem).choose

theorem length_sortedReqs : I.sortedReqs.length = I.reqs.card := by
  classical
  simp [sortedReqs, I.card_deadlineSet]

private theorem sortedReqs_getElem_mem_and_deadline (i : ℕ) (hi : i < I.sortedReqs.length) :
    I.sortedReqs[i] ∈ I.reqs ∧
      I.sortedReqs[i].deadline =
        I.deadlineSet.orderEmbOfFin rfl
          ⟨i, by rwa [I.length_sortedReqs, ← I.card_deadlineSet] at hi⟩ := by
  classical
  have hi' : i < I.deadlineSet.card := by
    rwa [I.length_sortedReqs, ← I.card_deadlineSet] at hi
  simp only [sortedReqs, List.getElem_ofFn]
  have hmem : I.deadlineSet.orderEmbOfFin rfl ⟨i, hi'⟩ ∈ I.reqs.image Request.deadline :=
    Finset.orderEmbOfFin_mem I.deadlineSet rfl ⟨i, hi'⟩
  exact (Finset.mem_image.mp hmem).choose_spec

theorem mem_sortedReqs_iff {ρ : Request V Time} : ρ ∈ I.sortedReqs ↔ ρ ∈ I.reqs := by
  classical
  constructor
  · intro h
    rcases List.mem_iff_getElem.mp h with ⟨i, hi, rfl⟩
    exact (I.sortedReqs_getElem_mem_and_deadline i hi).1
  · intro h
    have hd : ρ.deadline ∈ I.deadlineSet := Finset.mem_image_of_mem Request.deadline h
    have hsurj : ∃ i : Fin I.deadlineSet.card, I.deadlineSet.orderEmbOfFin rfl i = ρ.deadline := by
      have hrange := Finset.range_orderEmbOfFin I.deadlineSet (rfl : I.deadlineSet.card = _)
      have : ρ.deadline ∈ Set.range (I.deadlineSet.orderEmbOfFin rfl) := by
        rw [hrange]
        exact hd
      exact this
    rcases hsurj with ⟨⟨i, hi⟩, hdi⟩
    have hi' : i < I.sortedReqs.length := by
      rw [I.length_sortedReqs, ← I.card_deadlineSet]
      exact hi
    have hspec := I.sortedReqs_getElem_mem_and_deadline i hi'
    have heq : I.sortedReqs[i] = ρ := I.eq_of_deadline_eq hspec.1 h (hspec.2.trans hdi)
    rw [← heq]
    exact List.getElem_mem hi'

theorem sortedReqs_pairwise_lt :
    I.sortedReqs.Pairwise (fun ρ₁ ρ₂ ↦ ρ₁.deadline < ρ₂.deadline) := by
  classical
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [(I.sortedReqs_getElem_mem_and_deadline i hi).2,
    (I.sortedReqs_getElem_mem_and_deadline j hj).2]
  exact (I.deadlineSet.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)

theorem sortedReqs_nodup : I.sortedReqs.Nodup :=
  I.sortedReqs_pairwise_lt.imp fun h heq ↦ ne_of_lt h (congrArg Request.deadline heq)

/-! ### Active Requests, Urgency, Next/Previous Optimal Service, Lateness, Critical Overdueness -/

/-- The requests active at time `t` with respect to an algorithm's schedule `alg`: requests that
have arrived by time `t` and were not satisfied by any service of `alg` strictly before `t`
(`main.tex:105, 107`). -/
noncomputable def activeRequests (alg : Schedule I.tree Time) (t : Time) :
    Finset (Request V Time) := by
  classical
  exact I.reqs.filter fun ρ ↦
    ρ.arrival ≤ t ∧ ∀ s ∈ alg, s.time < t → ¬ ρ.IsSatisfiedBy s

/-- The active requests `T_v^t` issued in the subtree rooted at `v` at time `t`
(`main.tex:107`). -/
noncomputable def activeSubtreeRequests (alg : Schedule I.tree Time) (v : V) (t : Time) :
    Finset (Request V Time) := by
  classical
  exact (I.activeRequests alg t).filter fun ρ ↦ I.tree.IsAncestor v ρ.node

theorem mem_activeRequests_iff {alg : Schedule I.tree Time} {t : Time} {ρ : Request V Time} :
    ρ ∈ I.activeRequests alg t ↔
      ρ ∈ I.reqs ∧ ρ.arrival ≤ t ∧ ∀ s ∈ alg, s.time < t → ¬ ρ.IsSatisfiedBy s := by
  classical
  simp [activeRequests]

theorem mem_activeSubtreeRequests_iff {alg : Schedule I.tree Time} {v : V} {t : Time}
    {ρ : Request V Time} :
    ρ ∈ I.activeSubtreeRequests alg v t ↔
      ρ ∈ I.activeRequests alg t ∧ I.tree.IsAncestor v ρ.node := by
  classical
  simp [activeSubtreeRequests]

theorem activeSubtreeRequests_subset_of_isAncestor {alg : Schedule I.tree Time} {u v : V}
    {t : Time} (h : I.tree.IsAncestor u v) :
    I.activeSubtreeRequests alg v t ⊆ I.activeSubtreeRequests alg u t := by
  intro ρ hρ
  rcases I.mem_activeSubtreeRequests_iff.mp hρ with ⟨hact, hvρ⟩
  exact I.mem_activeSubtreeRequests_iff.mpr ⟨hact, I.tree.isAncestor_trans h hvρ⟩

/-- The deadline (urgency) `d^t(v) = min_{ρ ∈ T_v^t} d_ρ` of node `v` at time `t`, taking value
`⊤` (`∞`) when `T_v^t` is empty (`main.tex:111`). -/
noncomputable def nodeDeadline (alg : Schedule I.tree Time) (v : V) (t : Time) : WithTop Time := by
  classical
  exact ((I.activeSubtreeRequests alg v t).image Request.deadline).min

theorem nodeDeadline_le_of_mem {alg : Schedule I.tree Time} {v : V} {t : Time}
    {ρ : Request V Time} (hρ : ρ ∈ I.activeSubtreeRequests alg v t) :
    I.nodeDeadline alg v t ≤ (ρ.deadline : WithTop Time) := by
  classical
  exact Finset.min_le (Finset.mem_image_of_mem Request.deadline hρ)

theorem nodeDeadline_le_of_isAncestor {alg : Schedule I.tree Time} {u v : V} {t : Time}
    (h : I.tree.IsAncestor u v) :
    I.nodeDeadline alg u t ≤ I.nodeDeadline alg v t := by
  classical
  apply Finset.min_mono
  exact Finset.image_subset_image (I.activeSubtreeRequests_subset_of_isAncestor h)

theorem exists_earliest_of_nodeDeadline_lt {alg : Schedule I.tree Time} {v : V} {t : Time}
    {b : WithTop Time} (h : I.nodeDeadline alg v t < b) :
    ∃ ρ ∈ I.activeSubtreeRequests alg v t,
      I.nodeDeadline alg v t = (ρ.deadline : WithTop Time) ∧ (ρ.deadline : WithTop Time) < b := by
  classical
  have hne : ((I.activeSubtreeRequests alg v t).image Request.deadline).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have htop : I.nodeDeadline alg v t = ⊤ := by
      simp [nodeDeadline, hempty]
    rw [htop] at h
    exact not_top_lt h
  rcases Finset.min_of_nonempty hne with ⟨d, hd⟩
  have hmem : d ∈ (I.activeSubtreeRequests alg v t).image Request.deadline :=
    Finset.mem_of_min hd
  rcases Finset.mem_image.mp hmem with ⟨ρ, hρ, rfl⟩
  exact ⟨ρ, hρ, hd, hd ▸ h⟩

end MLAPDInstance

/-- The next optimal service time `nos_v^t`: the earliest transmission time strictly after `t`
of a service in `opt` that includes `v`, or `⊤` (`∞`) if none exists (`main.tex:111`). -/
noncomputable def nos {V Time : Type*} [LinearOrder Time] {T : WeightedRootedTree V}
    (opt : Schedule T Time) (v : V) (t : Time) : WithTop Time := by
  classical
  exact ((opt.filter fun s ↦ v ∈ s.nodes ∧ t < s.time).map Service.time).toFinset.min

theorem lt_nos_of_le {V Time : Type*} [LinearOrder Time] {T : WeightedRootedTree V}
    (opt : Schedule T Time) (v : V) (t : Time) :
    (t : WithTop Time) < nos opt v t := by
  classical
  unfold nos
  set S := ((opt.filter fun s ↦ v ∈ s.nodes ∧ t < s.time).map Service.time).toFinset
  by_cases hne : S.Nonempty
  · rcases Finset.min_of_nonempty hne with ⟨m, hm⟩
    rw [hm]
    have hmem : m ∈ S := Finset.mem_of_min hm
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
    rcases hmem with ⟨s, ⟨_, _, hts⟩, rfl⟩
    exact WithTop.coe_lt_coe.mpr hts
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.min_empty]
    exact WithTop.coe_lt_top t

theorem nos_le_of_mem {V Time : Type*} [LinearOrder Time] {T : WeightedRootedTree V}
    {opt : Schedule T Time} {v : V} {t : Time} {s : Service T Time}
    (hs : s ∈ opt) (hv : v ∈ s.nodes) (ht : t < s.time) :
    nos opt v t ≤ (s.time : WithTop Time) := by
  classical
  apply Finset.min_le
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨s, ⟨hs, hv, ht⟩, rfl⟩

theorem nos_le_of_isAncestor {V Time : Type*} [LinearOrder Time] {T : WeightedRootedTree V}
    (opt : Schedule T Time) {u v : V} (h : T.IsAncestor u v) (t : Time) :
    nos opt u t ≤ nos opt v t := by
  classical
  apply Finset.min_mono
  intro x hx
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx ⊢
  rcases hx with ⟨s, ⟨hs, hv, ht⟩, rfl⟩
  exact ⟨s, ⟨hs, s.isSubtree.2 hv h, ht⟩, rfl⟩

theorem nos_eq_of_lt_nos {V Time : Type*} [LinearOrder Time] {T : WeightedRootedTree V}
    (opt : Schedule T Time) (v : V) {t t' : Time}
    (htt' : t < t') (ht' : (t' : WithTop Time) < nos opt v t) :
    nos opt v t' = nos opt v t := by
  classical
  unfold nos
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨s, ⟨hs, hv, hst'⟩, rfl⟩
    exact ⟨s, ⟨hs, hv, htt'.trans hst'⟩, rfl⟩
  · rintro ⟨s, ⟨hs, hv, hst⟩, rfl⟩
    refine ⟨s, ⟨hs, hv, ?_⟩, rfl⟩
    have hle : nos opt v t ≤ (s.time : WithTop Time) := nos_le_of_mem hs hv hst
    exact WithTop.coe_lt_coe.mp (ht'.trans_le hle)

theorem nos_eq_top_of_forall_le {V Time : Type*} [LinearOrder Time] {T : WeightedRootedTree V}
    {opt : Schedule T Time} {v : V} {t : Time}
    (h : ∀ s ∈ opt, v ∈ s.nodes → s.time ≤ t) :
    nos opt v t = ⊤ := by
  classical
  unfold nos
  have hemp : ((opt.filter fun s ↦ v ∈ s.nodes ∧ t < s.time).map Service.time).toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    rcases hx with ⟨s, ⟨hs, hv, hlt⟩, _⟩
    exact not_le_of_gt hlt (h s hs hv)
  rw [hemp, Finset.min_empty]

/-- The previous optimal service time `pos_v^t`: the latest transmission time `≤ t` of a service
in `opt` that includes `v`, or `⊥` if none exists (`main.tex:320`). -/
noncomputable def pos {V Time : Type*} [LinearOrder Time] {T : WeightedRootedTree V}
    (opt : Schedule T Time) (v : V) (t : Time) : WithBot Time := by
  classical
  exact ((opt.filter fun s ↦ v ∈ s.nodes ∧ s.time ≤ t).map Service.time).toFinset.max

theorem le_pos_of_mem {V Time : Type*} [LinearOrder Time] {T : WeightedRootedTree V}
    {opt : Schedule T Time} {v : V} {t : Time} {s : Service T Time}
    (hs : s ∈ opt) (hv : v ∈ s.nodes) (ht : s.time ≤ t) :
    (s.time : WithBot Time) ≤ pos opt v t := by
  classical
  apply Finset.le_max
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨s, ⟨hs, hv, ht⟩, rfl⟩

theorem pos_le_time {V Time : Type*} [LinearOrder Time] {T : WeightedRootedTree V}
    (opt : Schedule T Time) (v : V) (t : Time) :
    pos opt v t ≤ (t : WithBot Time) := by
  classical
  unfold pos
  set S := ((opt.filter fun s ↦ v ∈ s.nodes ∧ s.time ≤ t).map Service.time).toFinset
  by_cases hne : S.Nonempty
  · rcases Finset.max_of_nonempty hne with ⟨m, hm⟩
    rw [hm]
    have hmem : m ∈ S := Finset.mem_of_max hm
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
    rcases hmem with ⟨s, ⟨_, _, hst⟩, rfl⟩
    exact WithBot.coe_le_coe.mpr hst
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.max_empty]
    exact bot_le

/-- A node `v` is late at time `t` if `d^t(v) < nos_v^t` (`main.tex:111`). -/
def MLAPDInstance.IsLate {V Time : Type*} [LinearOrder Time] (I : MLAPDInstance V Time)
    (alg opt : Schedule I.tree Time) (v : V) (t : Time) : Prop :=
  I.nodeDeadline alg v t < nos opt v t

theorem MLAPDInstance.isLate_iff {V Time : Type*} [LinearOrder Time] {I : MLAPDInstance V Time}
    {alg opt : Schedule I.tree Time} {v : V} {t : Time} :
    I.IsLate alg opt v t ↔ I.nodeDeadline alg v t < nos opt v t :=
  Iff.rfl

/-- A node `v` is critically overdue at time `t` if `v` is late at time `t` and at no later
algorithm service time `t' ∈ (t, nos_v^t)` including `v` is `v` late (`main.tex:325`). -/
def MLAPDInstance.IsCriticallyOverdue {V Time : Type*} [LinearOrder Time]
    (I : MLAPDInstance V Time) (alg opt : Schedule I.tree Time) (v : V) (t : Time) : Prop :=
  I.IsLate alg opt v t ∧
    ∀ s ∈ alg, v ∈ s.nodes → t < s.time → (s.time : WithTop Time) < nos opt v t →
      ¬ I.IsLate alg opt v s.time

theorem MLAPDInstance.isCriticallyOverdue_iff {V Time : Type*} [LinearOrder Time]
    {I : MLAPDInstance V Time} {alg opt : Schedule I.tree Time} {v : V} {t : Time} :
    I.IsCriticallyOverdue alg opt v t ↔
      I.IsLate alg opt v t ∧
        ∀ s ∈ alg, v ∈ s.nodes → t < s.time → (s.time : WithTop Time) < nos opt v t →
          ¬ I.IsLate alg opt v s.time :=
  Iff.rfl

theorem MLAPDInstance.exists_pos_of_isLate {V Time : Type*} [LinearOrder Time]
    {I : MLAPDInstance V Time} {alg opt : Schedule I.tree Time}
    (hopt : I.IsFeasibleSchedule opt) {v : V} {t : Time} (hlate : I.IsLate alg opt v t) :
    ∃ s ∈ opt, v ∈ s.nodes ∧ s.time ≤ t ∧ pos opt v t = (s.time : WithBot Time) := by
  classical
  rcases I.exists_earliest_of_nodeDeadline_lt hlate with ⟨ρ, hρ, _, hρlt⟩
  have hρreqs : ρ ∈ I.reqs := (I.mem_activeRequests_iff.mp
    (I.mem_activeSubtreeRequests_iff.mp hρ).1).1
  have hvρ : I.tree.IsAncestor v ρ.node := (I.mem_activeSubtreeRequests_iff.mp hρ).2
  rcases hopt ρ hρreqs with ⟨s₀, hs₀, hnode, _, hle_d⟩
  have hv₀ : v ∈ s₀.nodes := s₀.isSubtree.2 hnode hvρ
  have hts₀ : s₀.time ≤ t := by
    by_contra hgt
    push Not at hgt
    have hnos : nos opt v t ≤ (s₀.time : WithTop Time) := nos_le_of_mem hs₀ hv₀ hgt
    have hle' : (s₀.time : WithTop Time) ≤ (ρ.deadline : WithTop Time) :=
      WithTop.coe_le_coe.mpr hle_d
    exact not_lt_of_ge (hnos.trans hle') hρlt
  set S := ((opt.filter fun s ↦ v ∈ s.nodes ∧ s.time ≤ t).map Service.time).toFinset
  have hne : S.Nonempty := by
    refine ⟨s₀.time, ?_⟩
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨s₀, ⟨hs₀, hv₀, hts₀⟩, rfl⟩
  rcases Finset.max_of_nonempty hne with ⟨m, hm⟩
  have hmem : m ∈ S := Finset.mem_of_max hm
  simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
  rcases hmem with ⟨s, ⟨hs, hv, hst⟩, rfl⟩
  exact ⟨s, hs, hv, hst, hm⟩

theorem MLAPDInstance.pos_ne_of_criticallyOverdue_lt {V Time : Type*} [LinearOrder Time]
    {I : MLAPDInstance V Time} {alg opt : Schedule I.tree Time}
    {v : V} {t₁ t₂ : Time} {s₂ : Service I.tree Time}
    (hs₂ : s₂ ∈ alg) (hv₂ : v ∈ s₂.nodes) (ht₂ : s₂.time = t₂) (h12 : t₁ < t₂)
    (hco₁ : I.IsCriticallyOverdue alg opt v t₁) (hlate₂ : I.IsLate alg opt v t₂) :
    pos opt v t₁ ≠ pos opt v t₂ := by
  intro heq
  have hge : nos opt v t₁ ≤ (t₂ : WithTop Time) := by
    by_contra hlt
    push Not at hlt
    exact hco₁.2 s₂ hs₂ hv₂ (ht₂ ▸ h12) (ht₂ ▸ hlt) (ht₂ ▸ hlate₂)
  -- Since `nos opt v t₁ ≤ t₂ < ⊤`, there is an OPT service containing `v` in `(t₁, t₂]`.
  classical
  have hge_min :
      ((opt.filter fun s ↦ v ∈ s.nodes ∧ t₁ < s.time).map Service.time).toFinset.min ≤
        (t₂ : WithTop Time) := hge
  set S := ((opt.filter fun s ↦ v ∈ s.nodes ∧ t₁ < s.time).map Service.time).toFinset
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have htop : S.min = ⊤ := by rw [hempty, Finset.min_empty]
    rw [htop] at hge_min
    exact not_le_of_gt (WithTop.coe_lt_top t₂) hge_min
  rcases Finset.min_of_nonempty hne with ⟨m, hm⟩
  have hmem : m ∈ S := Finset.mem_of_min hm
  simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
  rcases hmem with ⟨s, ⟨hs, hv, ht₁s⟩, rfl⟩
  have hst₂ : s.time ≤ t₂ := WithTop.coe_le_coe.mp (hm ▸ hge_min)
  have h1 : pos opt v t₁ ≤ (t₁ : WithBot Time) := pos_le_time opt v t₁
  have h2 : (t₁ : WithBot Time) < (s.time : WithBot Time) := WithBot.coe_lt_coe.mpr ht₁s
  have h3 : (s.time : WithBot Time) ≤ pos opt v t₂ := le_pos_of_mem hs hv hst₂
  rw [heq] at h1
  exact not_lt_of_ge (h3.trans h1) h2

end Papers.arxiv_2108_04422
