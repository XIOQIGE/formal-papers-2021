module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Fedor V. Fomin, Petr
   A. Golovach, Nidhi Purohit, Kirill Simonov, "FPT Approximation for Fair Minimum-Load
   Clustering", arXiv:2107.09481, https://arxiv.org/abs/2107.09481. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries for Fair Minimum-Load Clustering

Core definitions and foundational properties from Section 2 (`sec:prelims`,
`definition:fair`) of Bandyapadhyay, Fomin, Golovach, Purohit, and Simonov,
*FPT Approximation for Fair Minimum-Load Clustering* (`arXiv:2107.09481`).

## Main definitions

* `clusterCost`: sum-of-distances load $\mathrm{cost}_c(O) = \sum_{x \in O} d(x, c)$.
* `clusteringCost` and `permClusteringCost`: minimum-load cost of a clustering
  and optimal permutation matching $\mathrm{cost}_C(\mathbb{O})$.
* `optClusterCostFin` and `optClusterCostEuclid`: optimal single-cluster cost
  $\mathrm{cost}(O)$ over a finite facility set $F$ or Euclidean space $\mathbb{R}^d$.
* `IsFairAssignment`: $(\alpha, \beta)$-fairness constraints (`definition:fair`).
* `assignLoad`, `assignCost`, `fairMedianCost`: load of a center, minimum-load
  assignment cost, and fair $k$-median assignment cost.
* `IsFeasibleFMLkC`: feasibility for $(\alpha, \beta)$-Fair Minimum-Load $k$-Clustering.
* `optFairAssignCost`, `optFairMedianCost`, `optFMLkCCost`: optimal objective values.

## Main results

* `exists_geometricMedian`: existence of an optimal Euclidean $1$-median in $\mathbb{R}^d$.
* `exists_opt_fairAssignment` and `exists_opt_fairMedianAssignment`: attainability of
  optimal fair minimum-load and fair $k$-median assignments for fixed centers.
* `optFairMedianCost_div_le_optFairAssignCost` and
  `optFairAssignCost_le_optFairMedianCost`: the sandwich $D / k \le \mathrm{OPT} \le D$
  used in Section 3.
-/

public section

namespace Papers.arxiv_2107_09481

section PartitionDefs

variable {X : Type*}

/-- A family `O : Fin k → Finset X` is a `k`-partition of `P` if its parts are pairwise disjoint
and their union equals `P`. -/
def IsPartitionOf {k : ℕ} (P : Finset X) (O : Fin k → Finset X) : Prop :=
  (∀ i j : Fin k, i ≠ j → Disjoint (O i) (O j)) ∧ ∀ x : X, x ∈ P ↔ ∃ i : Fin k, x ∈ O i

/-- Characterization of `IsPartitionOf`. -/
theorem isPartitionOf_iff {k : ℕ} {P : Finset X} {O : Fin k → Finset X} :
    IsPartitionOf P O ↔
      (∀ i j : Fin k, i ≠ j → Disjoint (O i) (O j)) ∧ ∀ x : X, x ∈ P ↔ ∃ i : Fin k, x ∈ O i :=
  Iff.rfl

/-- Distinct parts of a partition are disjoint. -/
theorem IsPartitionOf.disjoint {k : ℕ} {P : Finset X} {O : Fin k → Finset X}
    (hO : IsPartitionOf P O) {i j : Fin k} (hij : i ≠ j) : Disjoint (O i) (O j) :=
  hO.1 i j hij

/-- Every element of `P` belongs to some part of a partition of `P`. -/
theorem IsPartitionOf.mem_iff {k : ℕ} {P : Finset X} {O : Fin k → Finset X}
    (hO : IsPartitionOf P O) (x : X) : x ∈ P ↔ ∃ i : Fin k, x ∈ O i :=
  hO.2 x

/-- In a partition of `P`, every part is a subset of `P`. -/
theorem IsPartitionOf.subset {k : ℕ} {P : Finset X} {O : Fin k → Finset X}
    (hO : IsPartitionOf P O) (i : Fin k) : O i ⊆ P :=
  fun _ hx ↦ (hO.2 _).mpr ⟨i, hx⟩

/-- In a partition of `P`, `Finset.univ.biUnion O = P`. -/
theorem IsPartitionOf.biUnion_eq [DecidableEq X] {k : ℕ} {P : Finset X} {O : Fin k → Finset X}
    (hO : IsPartitionOf P O) : Finset.univ.biUnion O = P := by
  ext x
  simp [hO.2 x]

/-- In a partition of `P`, the sum of a function over `P` equals the sum over parts. -/
theorem IsPartitionOf.sum_eq {k : ℕ} {P : Finset X} {O : Fin k → Finset X}
    (hO : IsPartitionOf P O) {β : Type*} [AddCommMonoid β] (f : X → β) :
    ∑ x ∈ P, f x = ∑ i : Fin k, ∑ x ∈ O i, f x := by
  classical
  rw [← hO.biUnion_eq, Finset.sum_biUnion]
  intro i _ j _ hij
  exact hO.1 i j hij

/-- The subset $P_g = \{x \in P : \mathrm{group}(x) = g\}$ of points belonging to group `g`. -/
def groupPoints {ℓ : ℕ} (P : Finset X) (group : X → Fin ℓ) (g : Fin ℓ) : Finset X :=
  P.filter fun x ↦ group x = g

/-- The fiber $\{x \in P : \varphi(x) = c\}$ of points assigned to center `c`. -/
def assignedPoints [DecidableEq X] (P : Finset X) (φ : X → X) (c : X) : Finset X :=
  P.filter fun x ↦ φ x = c

/-- The group fiber $\{x \in P_g : \varphi(x) = c\}$ of points from group `g` assigned to `c`. -/
def assignedGroupPoints [DecidableEq X] {ℓ : ℕ} (P : Finset X) (group : X → Fin ℓ) (φ : X → X)
    (g : Fin ℓ) (c : X) : Finset X :=
  (groupPoints P group g).filter fun x ↦ φ x = c

/-- The sets `groupPoints P group g` are pairwise disjoint across distinct groups `g`. -/
theorem pairwiseDisjoint_groupPoints {ℓ : ℕ} (P : Finset X) (group : X → Fin ℓ) {g₁ g₂ : Fin ℓ}
    (hne : g₁ ≠ g₂) : Disjoint (groupPoints P group g₁) (groupPoints P group g₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [groupPoints, Finset.mem_filter] at hx₁ hx₂
  exact hne (hx₁.2.symm.trans hx₂.2)

/-- The disjoint union of `groupPoints P group g` over all `g : Fin ℓ` equals `P`. -/
theorem biUnion_groupPoints [DecidableEq X] {ℓ : ℕ} (P : Finset X) (group : X → Fin ℓ) :
    Finset.univ.biUnion (groupPoints P group) = P := by
  ext x
  simp [groupPoints]

/-- The assigned fibers `assignedPoints P φ c` are pairwise disjoint across distinct centers. -/
theorem pairwiseDisjoint_assignedPoints [DecidableEq X] (P : Finset X) (φ : X → X) {c₁ c₂ : X}
    (hne : c₁ ≠ c₂) : Disjoint (assignedPoints P φ c₁) (assignedPoints P φ c₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [assignedPoints, Finset.mem_filter] at hx₁ hx₂
  exact hne (hx₁.2.symm.trans hx₂.2)

/-- If `φ` maps `P` into `C`, then `assignedPoints P φ` partitions `P`. -/
theorem biUnion_assignedPoints [DecidableEq X] {P C : Finset X} {φ : X → X}
    (hmap : ∀ x ∈ P, φ x ∈ C) : C.biUnion (assignedPoints P φ) = P := by
  ext x
  simp only [Finset.mem_biUnion, assignedPoints, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hx, _⟩; exact hx
  · intro hx; exact ⟨φ x, hmap x hx, hx, rfl⟩

/-- The group fibers `assignedGroupPoints P group φ g c` partition `assignedPoints P φ c`. -/
theorem biUnion_assignedGroupPoints [DecidableEq X] {ℓ : ℕ} (P : Finset X) (group : X → Fin ℓ)
    (φ : X → X) (c : X) :
    Finset.univ.biUnion (fun g ↦ assignedGroupPoints P group φ g c) = assignedPoints P φ c := by
  ext x
  simp [assignedGroupPoints, groupPoints, assignedPoints]

/-- Sum of `assignedGroupPoints` cardinalities over `g` equals the cardinality of
`assignedPoints P φ c`. -/
theorem sum_card_assignedGroupPoints [DecidableEq X] {ℓ : ℕ} (P : Finset X) (group : X → Fin ℓ)
    (φ : X → X) (c : X) :
    ∑ g : Fin ℓ, (assignedGroupPoints P group φ g c).card = (assignedPoints P φ c).card := by
  rw [← Finset.card_biUnion, biUnion_assignedGroupPoints]
  intro g₁ _ g₂ _ hne
  exact (pairwiseDisjoint_groupPoints P group hne).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- **Definition (`definition:fair`, Section 2)**: An assignment `φ : P → C` is
$(\alpha, \beta)$-fair with respect to protected groups `group : X → Fin ℓ` and balance vectors
`α, β : Fin ℓ → ℝ` if it maps `P` into `C` and for every `c ∈ C` and `g : Fin ℓ`,
$\beta_g |\{x \in P : \varphi(x) = c\}| \le |\{x \in P_g : \varphi(x) = c\}| \le
\alpha_g |\{x \in P : \varphi(x) = c\}|$. -/
def IsFairAssignment [DecidableEq X] {ℓ : ℕ} (P C : Finset X) (group : X → Fin ℓ)
    (α β : Fin ℓ → ℝ) (φ : X → X) : Prop :=
  (∀ x ∈ P, φ x ∈ C) ∧
    ∀ c ∈ C, ∀ g : Fin ℓ,
      β g * ((assignedPoints P φ c).card : ℝ) ≤
        ((assignedGroupPoints P group φ g c).card : ℝ) ∧
      ((assignedGroupPoints P group φ g c).card : ℝ) ≤
        α g * ((assignedPoints P φ c).card : ℝ)

/-- Characterization of `IsFairAssignment`. -/
theorem isFairAssignment_iff [DecidableEq X] {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {φ : X → X} :
    IsFairAssignment P C group α β φ ↔
      (∀ x ∈ P, φ x ∈ C) ∧
        ∀ c ∈ C, ∀ g : Fin ℓ,
          β g * ((assignedPoints P φ c).card : ℝ) ≤
            ((assignedGroupPoints P group φ g c).card : ℝ) ∧
          ((assignedGroupPoints P group φ g c).card : ℝ) ≤
            α g * ((assignedPoints P φ c).card : ℝ) := Iff.rfl

/-- Characterization of `groupPoints` membership. -/
theorem mem_groupPoints_iff {ℓ : ℕ} {P : Finset X} {group : X → Fin ℓ} {g : Fin ℓ} {x : X} :
    x ∈ groupPoints P group g ↔ x ∈ P ∧ group x = g :=
  Finset.mem_filter

/-- Every protected group `groupPoints P group g` is a subset of `P`. -/
theorem groupPoints_subset {ℓ : ℕ} (P : Finset X) (group : X → Fin ℓ) (g : Fin ℓ) :
    groupPoints P group g ⊆ P :=
  Finset.filter_subset _ _

/-- Every assigned group fiber is a subset of its protected group. -/
theorem assignedGroupPoints_subset_groupPoints [DecidableEq X] {ℓ : ℕ} (P : Finset X)
    (group : X → Fin ℓ) (φ : X → X) (g : Fin ℓ) (c : X) :
    assignedGroupPoints P group φ g c ⊆ groupPoints P group g :=
  Finset.filter_subset _ _

/-- Characterization of `assignedPoints` membership. -/
theorem mem_assignedPoints_iff [DecidableEq X] {P : Finset X} {φ : X → X} {c x : X} :
    x ∈ assignedPoints P φ c ↔ x ∈ P ∧ φ x = c :=
  Finset.mem_filter

/-- Characterization of `assignedGroupPoints` membership. -/
theorem mem_assignedGroupPoints_iff [DecidableEq X] {ℓ : ℕ} {P : Finset X} {group : X → Fin ℓ}
    {φ : X → X} {g : Fin ℓ} {c x : X} :
    x ∈ assignedGroupPoints P group φ g c ↔ x ∈ P ∧ group x = g ∧ φ x = c := by
  simp [assignedGroupPoints, groupPoints, and_assoc]

/-- Two assignments agreeing on `P` have the same fibers. -/
theorem assignedPoints_congr [DecidableEq X] {P : Finset X} {φ ψ : X → X}
    (h : ∀ x ∈ P, φ x = ψ x) (c : X) :
    assignedPoints P φ c = assignedPoints P ψ c := by
  ext x
  simp only [assignedPoints, Finset.mem_filter]
  exact and_congr_right fun hx ↦ by rw [h x hx]

/-- Two assignments agreeing on `P` have the same group fibers. -/
theorem assignedGroupPoints_congr [DecidableEq X] {ℓ : ℕ} {P : Finset X} {group : X → Fin ℓ}
    {φ ψ : X → X} (h : ∀ x ∈ P, φ x = ψ x) (g : Fin ℓ) (c : X) :
    assignedGroupPoints P group φ g c = assignedGroupPoints P group ψ g c := by
  ext x
  simp only [assignedGroupPoints, groupPoints, Finset.mem_filter]
  exact and_congr_right fun hx ↦ by rw [h x hx.1]

/-- Two assignments agreeing on `P` have the same fairness status. -/
theorem isFairAssignment_congr [DecidableEq X] {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {φ ψ : X → X} (h : ∀ x ∈ P, φ x = ψ x) :
    IsFairAssignment P C group α β φ ↔ IsFairAssignment P C group α β ψ := by
  unfold IsFairAssignment
  constructor
  · rintro ⟨hmap, hfair⟩
    refine ⟨fun x hx ↦ h x hx ▸ hmap x hx, fun c hc g ↦ ?_⟩
    rw [← assignedPoints_congr h c, ← assignedGroupPoints_congr h g c]
    exact hfair c hc g
  · rintro ⟨hmap, hfair⟩
    refine ⟨fun x hx ↦ (h x hx).symm ▸ hmap x hx, fun c hc g ↦ ?_⟩
    rw [assignedPoints_congr h c, assignedGroupPoints_congr h g c]
    exact hfair c hc g

private theorem finite_fair_image [DecidableEq X] {ℓ : ℕ} (P C : Finset X) (group : X → Fin ℓ)
    (α β : Fin ℓ → ℝ) (Fcost : (X → X) → ℝ)
    (hcongr : ∀ φ ψ, (∀ x ∈ P, φ x = ψ x) → Fcost φ = Fcost ψ) :
    (Fcost '' {φ : X → X | IsFairAssignment P C group α β φ}).Finite := by
  classical
  let extend : (P → C) → (X → X) := fun f x ↦
    if hx : x ∈ P then (f ⟨x, hx⟩ : X) else x
  have hsub : Fcost '' {φ : X → X | IsFairAssignment P C group α β φ} ⊆
      Set.range (fun f : P → C ↦ Fcost (extend f)) := by
    rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨fun x ↦ ⟨φ x.1, hφ.1 x.1 x.2⟩, ?_⟩
    exact hcongr _ _ fun x hx ↦ by simp [extend, hx]
  exact (Set.finite_range _).subset hsub

private theorem csInf_mem_of_finite {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty) :
    sInf S ∈ S := by
  classical
  have hne' : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_inf' hne' id
  have hmS : m ∈ S := hfin.mem_toFinset.mp hm_mem
  have hleast : IsLeast S m := ⟨hmS, fun y hy ↦ by
    have hy' : y ∈ hfin.toFinset := hfin.mem_toFinset.mpr hy
    have hle : hfin.toFinset.inf' hne' id ≤ y := Finset.inf'_le (f := id) hy'
    rw [hm_eq] at hle
    exact hle⟩
  rwa [hleast.csInf_eq]

end PartitionDefs

section MetricClusterDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Sum-of-distances cost of cluster `O` with respect to center `c`:
$\mathrm{cost}_c(O) = \sum_{x \in O} d(x, c)$. -/
def clusterCost (c : X) (O : Finset X) : ℝ :=
  ∑ x ∈ O, dist x c

/-- Explicit sum formula for `clusterCost`. -/
theorem clusterCost_eq_sum (c : X) (O : Finset X) :
    clusterCost c O = ∑ x ∈ O, dist x c := by rfl

/-- `clusterCost` is always nonnegative. -/
theorem clusterCost_nonneg (c : X) (O : Finset X) : 0 ≤ clusterCost c O :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- The cost of an empty cluster is zero. -/
@[simp]
theorem clusterCost_empty (c : X) : clusterCost c ∅ = 0 := by
  simp [clusterCost]

/-- The cost of a singleton cluster `{x}` is `dist x c`. -/
@[simp]
theorem clusterCost_singleton (c x : X) : clusterCost c {x} = dist x c := by
  simp [clusterCost]

/-- `clusterCost` is additive over disjoint unions. -/
theorem clusterCost_union_disjoint [DecidableEq X] (c : X) {A B : Finset X} (h : Disjoint A B) :
    clusterCost c (A ∪ B) = clusterCost c A + clusterCost c B :=
  Finset.sum_union h

/-- `clusterCost` is monotone with respect to subset inclusion. -/
theorem clusterCost_mono (c : X) {A B : Finset X} (h : A ⊆ B) :
    clusterCost c A ≤ clusterCost c B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ dist_nonneg

/-- Triangle inequality for cluster costs: shifting center `c'` to `c` increases cost by at most
`|O| * dist c' c`. -/
theorem clusterCost_le_add_card_mul (c c' : X) (O : Finset X) :
    clusterCost c O ≤ clusterCost c' O + (O.card : ℝ) * dist c' c := by
  have h : ∑ x ∈ O, dist x c ≤ ∑ x ∈ O, (dist x c' + dist c' c) :=
    Finset.sum_le_sum fun x _ ↦ dist_triangle x c' c
  simpa [clusterCost, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using h

/-- Minimum-load cost of an indexed `k`-clustering `(c, O)`:
$\max_{i \in [k]} \mathrm{cost}_{c_i}(O_i)$ (and `0` when `k = 0`). -/
def clusteringCost {k : ℕ} (c : Fin k → X) (O : Fin k → Finset X) : ℝ :=
  if h : 0 < k then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) fun i ↦ clusterCost (c i) (O i)
  else
    0

/-- `clusteringCost` is nonnegative. -/
theorem clusteringCost_nonneg {k : ℕ} (c : Fin k → X) (O : Fin k → Finset X) :
    0 ≤ clusteringCost c O := by
  unfold clusteringCost
  split_ifs with h
  · exact le_trans (clusterCost_nonneg (c ⟨0, h⟩) (O ⟨0, h⟩))
      (Finset.le_sup' (f := fun i ↦ clusterCost (c i) (O i)) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Every cluster's load is bounded by `clusteringCost`. -/
theorem clusterCost_le_clusteringCost {k : ℕ} (c : Fin k → X) (O : Fin k → Finset X) (i : Fin k) :
    clusterCost (c i) (O i) ≤ clusteringCost c O := by
  have hk : 0 < k := Nat.pos_of_ne_zero (Fin.pos i).ne'
  simp only [clusteringCost, hk, ↓reduceDIte]
  exact Finset.le_sup' (f := fun j ↦ clusterCost (c j) (O j)) (Finset.mem_univ i)

/-- `clusteringCost` is bounded by `B` iff every cluster cost is bounded by `B` (for `0 < k`). -/
theorem clusteringCost_le_iff {k : ℕ} (hk : 0 < k) (c : Fin k → X) (O : Fin k → Finset X) {B : ℝ} :
    clusteringCost c O ≤ B ↔ ∀ i : Fin k, clusterCost (c i) (O i) ≤ B := by
  simp only [clusteringCost, hk, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- When `0 < k`, `clusteringCost` is attained by some cluster index `i`. -/
theorem exists_clusteringCost_eq {k : ℕ} (hk : 0 < k) (c : Fin k → X) (O : Fin k → Finset X) :
    ∃ i : Fin k, clusteringCost c O = clusterCost (c i) (O i) := by
  simp only [clusteringCost, hk, ↓reduceDIte]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
    (fun j ↦ clusterCost (c j) (O j))
  exact ⟨i, hi⟩

/-- Minimum-load cost of clustering `O` with respect to centers `c` up to a permutation:
$\mathrm{cost}_C(\mathbb{O}) = \min_{\pi \in S_k} \max_{j \in [k]} \mathrm{cost}_{c_j}(O_{\pi(j)})$.
-/
def permClusteringCost {k : ℕ} (c : Fin k → X) (O : Fin k → Finset X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun π : Equiv.Perm (Fin k) ↦ clusteringCost c (O ∘ π)

/-- `permClusteringCost` is bounded above by the cost under any specific permutation `π`. -/
theorem permClusteringCost_le {k : ℕ} (c : Fin k → X) (O : Fin k → Finset X)
    (π : Equiv.Perm (Fin k)) :
    permClusteringCost c O ≤ clusteringCost c (O ∘ π) :=
  Finset.inf'_le (f := fun σ : Equiv.Perm (Fin k) ↦ clusteringCost c (O ∘ σ)) (Finset.mem_univ π)

/-- `permClusteringCost` is nonnegative. -/
theorem permClusteringCost_nonneg {k : ℕ} (c : Fin k → X) (O : Fin k → Finset X) :
    0 ≤ permClusteringCost c O :=
  Finset.le_inf' Finset.univ_nonempty _ fun π _ ↦ clusteringCost_nonneg c (O ∘ π)

/-- `permClusteringCost` is attained by some permutation `π`. -/
theorem exists_perm_clusteringCost_eq {k : ℕ} (c : Fin k → X) (O : Fin k → Finset X) :
    ∃ π : Equiv.Perm (Fin k), permClusteringCost c O = clusteringCost c (O ∘ π) := by
  obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin k) ↦ clusteringCost c (O ∘ σ))
  exact ⟨π, hπ⟩

/-- `permClusteringCost c O ≤ B` iff some permutation `π` has `clusteringCost c (O ∘ π) ≤ B`. -/
theorem permClusteringCost_le_iff {k : ℕ} (c : Fin k → X) (O : Fin k → Finset X) {B : ℝ} :
    permClusteringCost c O ≤ B ↔ ∃ π : Equiv.Perm (Fin k), clusteringCost c (O ∘ π) ≤ B := by
  unfold permClusteringCost
  rw [Finset.inf'_le_iff]
  simp

/-- Optimal single-cluster cost over a finite nonempty facility set `F`:
$\mathrm{cost}(O) = \min_{c \in F} \mathrm{cost}_c(O)$. -/
def optClusterCostFin (F : Finset X) (hF : F.Nonempty) (O : Finset X) : ℝ :=
  F.inf' hF fun c ↦ clusterCost c O

/-- `optClusterCostFin` is bounded above by the cost at any facility `c ∈ F`. -/
theorem optClusterCostFin_le (F : Finset X) (hF : F.Nonempty) (O : Finset X) {c : X} (hc : c ∈ F) :
    optClusterCostFin F hF O ≤ clusterCost c O :=
  Finset.inf'_le (f := fun c' ↦ clusterCost c' O) hc

/-- `optClusterCostFin` is nonnegative. -/
theorem optClusterCostFin_nonneg (F : Finset X) (hF : F.Nonempty) (O : Finset X) :
    0 ≤ optClusterCostFin F hF O :=
  Finset.le_inf' hF _ fun c _ ↦ clusterCost_nonneg c O

/-- `optClusterCostFin` is attained at some facility `c ∈ F`. -/
theorem exists_mem_optClusterCostFin_eq (F : Finset X) (hF : F.Nonempty) (O : Finset X) :
    ∃ c ∈ F, optClusterCostFin F hF O = clusterCost c O :=
  Finset.exists_mem_eq_inf' hF fun c ↦ clusterCost c O

/-- Optimal clustering cost of `O` over all `k`-element subsets of `F`
(indexed by injections `c : Fin k → X` into `F`):
$\mathrm{cost}(\mathbb{O}) = \min_{C \subset F, |C| = k} \mathrm{cost}_C(\mathbb{O})$. -/
noncomputable def optClusteringCostFin {k : ℕ} (F : Finset X) (O : Fin k → Finset X) : ℝ :=
  sInf ((fun c : Fin k → X ↦ permClusteringCost c O) ''
    {c : Fin k → X | Function.Injective c ∧ ∀ i, c i ∈ F})

/-- The set of costs over injections `Fin k → F` is finite. -/
theorem finite_permClusteringCost_image {k : ℕ} (F : Finset X) (O : Fin k → Finset X) :
    ((fun c : Fin k → X ↦ permClusteringCost c O) ''
      {c : Fin k → X | Function.Injective c ∧ ∀ i, c i ∈ F}).Finite := by
  have hsub : {c : Fin k → X | Function.Injective c ∧ ∀ i, c i ∈ F} ⊆
      Set.pi Set.univ fun _ : Fin k ↦ (F : Set X) := fun c hc i _ ↦ hc.2 i
  exact ((Set.Finite.pi fun _ ↦ F.finite_toSet).subset hsub).image _

/-- `optClusteringCostFin` is bounded above by `permClusteringCost c O` for any injective `c`
into `F`. -/
theorem optClusteringCostFin_le {k : ℕ} (F : Finset X) (O : Fin k → Finset X) {c : Fin k → X}
    (hinj : Function.Injective c) (hc : ∀ i, c i ∈ F) :
    optClusteringCostFin F O ≤ permClusteringCost c O :=
  csInf_le (finite_permClusteringCost_image F O).bddBelow ⟨c, ⟨hinj, hc⟩, rfl⟩

end MetricClusterDefs

section EuclideanClusterDefs

/-- Optimal single-cluster cost in $d$-dimensional Euclidean space:
$\mathrm{cost}(O) = \inf_{c \in \mathbb{R}^d} \sum_{x \in O} \|x - c\|_2$. -/
noncomputable def optClusterCostEuclid {d : ℕ} (O : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ⨅ c : EuclideanSpace ℝ (Fin d), clusterCost c O

/-- Every finite point set in $\mathbb{R}^d$ admits an optimal Euclidean $1$-median
(geometric median). -/
theorem exists_geometricMedian {d : ℕ} (O : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ c : EuclideanSpace ℝ (Fin d), ∀ c' : EuclideanSpace ℝ (Fin d),
      clusterCost c O ≤ clusterCost c' O := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun _ ↦ by simp⟩
  · set R : ℝ := clusterCost x₀ O
    have hR : 0 ≤ R := clusterCost_nonneg x₀ O
    have hcomp : IsCompact (Metric.closedBall x₀ R) := isCompact_closedBall x₀ R
    have hne : (Metric.closedBall x₀ R).Nonempty := ⟨x₀, Metric.mem_closedBall_self hR⟩
    have hcont : Continuous fun c : EuclideanSpace ℝ (Fin d) ↦ clusterCost c O := by
      have hgen : ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
          Continuous fun c : EuclideanSpace ℝ (Fin d) ↦ ∑ x ∈ S, dist x c := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simpa using continuous_const
        | cons a s _ ih =>
          have h1 : Continuous fun c : EuclideanSpace ℝ (Fin d) ↦ dist a c := by fun_prop
          have h2 : Continuous fun c : EuclideanSpace ℝ (Fin d) ↦
              dist a c + ∑ x ∈ s, dist x c := by fun_prop
          simpa only [Finset.sum_cons] using h2
      exact hgen O
    obtain ⟨c, _, hcmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    refine ⟨c, fun c' ↦ ?_⟩
    by_cases hball : c' ∈ Metric.closedBall x₀ R
    · exact hcmin hball
    · have hgt : R < dist c' x₀ := by
        simpa [Metric.mem_closedBall, not_le] using hball
      have hx₀_le : dist x₀ c' ≤ clusterCost c' O :=
        Finset.single_le_sum (f := fun x ↦ dist x c') (fun _ _ ↦ dist_nonneg) hx₀
      have hc_le_R : clusterCost c O ≤ R := hcmin (Metric.mem_closedBall_self hR)
      rw [dist_comm] at hgt
      linarith

/-- `optClusterCostEuclid` is attained at a geometric median `c ∈ ℝ^d`. -/
theorem exists_optClusterCostEuclid_eq {d : ℕ} (O : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ c : EuclideanSpace ℝ (Fin d), optClusterCostEuclid O = clusterCost c O := by
  obtain ⟨c, hc⟩ := exists_geometricMedian O
  refine ⟨c, ?_⟩
  unfold optClusterCostEuclid
  apply le_antisymm
  · exact ciInf_le ⟨0, by rintro _ ⟨c', rfl⟩; exact clusterCost_nonneg c' O⟩ c
  · exact le_ciInf hc

/-- `optClusterCostEuclid` is bounded above by the cost at any center `c ∈ ℝ^d`. -/
theorem optClusterCostEuclid_le {d : ℕ} (O : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) :
    optClusterCostEuclid O ≤ clusterCost c O :=
  ciInf_le ⟨0, by rintro _ ⟨c', rfl⟩; exact clusterCost_nonneg c' O⟩ c

/-- `optClusterCostEuclid` is nonnegative. -/
theorem optClusterCostEuclid_nonneg {d : ℕ} (O : Finset (EuclideanSpace ℝ (Fin d))) :
    0 ≤ optClusterCostEuclid O :=
  le_ciInf fun c ↦ clusterCost_nonneg c O

end EuclideanClusterDefs

section FairAssignmentCostDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Load of a center `c` under assignment `φ`: $\sum_{x \in P : \varphi(x) = c} d(x, c)$. -/
def assignLoad [DecidableEq X] (P : Finset X) (φ : X → X) (c : X) : ℝ :=
  clusterCost c (assignedPoints P φ c)

/-- Explicit sum formula for `assignLoad`. -/
theorem assignLoad_eq_sum [DecidableEq X] (P : Finset X) (φ : X → X) (c : X) :
    assignLoad P φ c = ∑ x ∈ assignedPoints P φ c, dist x c := by rfl

/-- `assignLoad` is nonnegative. -/
theorem assignLoad_nonneg [DecidableEq X] (P : Finset X) (φ : X → X) (c : X) :
    0 ≤ assignLoad P φ c :=
  clusterCost_nonneg c (assignedPoints P φ c)

/-- Minimum-load cost of an assignment `φ` to centers `C`:
$\mathrm{cost}(\varphi) = \max_{c \in C} \sum_{x \in P : \varphi(x) = c} d(x, c)$. -/
def assignCost [DecidableEq X] (P C : Finset X) (φ : X → X) : ℝ :=
  if h : C.Nonempty then C.sup' h (assignLoad P φ) else 0

/-- `assignCost` for an empty center set is zero. -/
@[simp]
theorem assignCost_empty [DecidableEq X] (P : Finset X) (φ : X → X) :
    assignCost P ∅ φ = 0 := by
  simp [assignCost]

/-- `assignCost` is nonnegative. -/
theorem assignCost_nonneg [DecidableEq X] (P C : Finset X) (φ : X → X) :
    0 ≤ assignCost P C φ := by
  unfold assignCost
  split_ifs with h
  · obtain ⟨c, hc⟩ := h
    exact le_trans (assignLoad_nonneg P φ c) (Finset.le_sup' (f := assignLoad P φ) hc)
  · exact le_rfl

/-- Every center's load is bounded by `assignCost`. -/
theorem assignLoad_le_assignCost [DecidableEq X] (P C : Finset X) (φ : X → X) {c : X}
    (hc : c ∈ C) : assignLoad P φ c ≤ assignCost P C φ := by
  have hC : C.Nonempty := ⟨c, hc⟩
  simp only [assignCost, hC, ↓reduceDIte]
  exact Finset.le_sup' (f := assignLoad P φ) hc

/-- For nonempty `C`, `assignCost P C φ ≤ B` iff every center `c ∈ C` has load at most `B`. -/
theorem assignCost_le_iff [DecidableEq X] {P C : Finset X} (hC : C.Nonempty) (φ : X → X) {B : ℝ} :
    assignCost P C φ ≤ B ↔ ∀ c ∈ C, assignLoad P φ c ≤ B := by
  simp only [assignCost, hC, ↓reduceDIte, Finset.sup'_le_iff]

/-- Fair $k$-median cost of assignment `φ` to centers `C`:
$\sum_{c \in C} \sum_{x \in P : \varphi(x) = c} d(x, c)$. -/
def fairMedianCost [DecidableEq X] (P C : Finset X) (φ : X → X) : ℝ :=
  ∑ c ∈ C, assignLoad P φ c

/-- `fairMedianCost` equals the sum of `dist x (φ x)` over `x ∈ P` when `φ` maps `P` into `C`. -/
theorem fairMedianCost_eq_sum_dist [DecidableEq X] {P C : Finset X} {φ : X → X}
    (hmap : ∀ x ∈ P, φ x ∈ C) :
    fairMedianCost P C φ = ∑ x ∈ P, dist x (φ x) := by
  unfold fairMedianCost assignLoad clusterCost
  have hdisj : (C : Set X).PairwiseDisjoint (assignedPoints P φ) := fun c₁ _ c₂ _ hne ↦
    pairwiseDisjoint_assignedPoints P φ hne
  calc ∑ c ∈ C, ∑ x ∈ assignedPoints P φ c, dist x c
      = ∑ c ∈ C, ∑ x ∈ assignedPoints P φ c, dist x (φ x) := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
          simp only [assignedPoints, Finset.mem_filter] at hx
          rw [hx.2]
    _ = ∑ x ∈ C.biUnion (assignedPoints P φ), dist x (φ x) :=
          (Finset.sum_biUnion hdisj).symm
    _ = ∑ x ∈ P, dist x (φ x) := by rw [biUnion_assignedPoints hmap]

/-- `fairMedianCost` is nonnegative. -/
theorem fairMedianCost_nonneg [DecidableEq X] (P C : Finset X) (φ : X → X) :
    0 ≤ fairMedianCost P C φ :=
  Finset.sum_nonneg fun c _ ↦ assignLoad_nonneg P φ c

/-- Minimum-load cost is at most fair $k$-median cost: $\mathrm{cost}(\varphi) \le
\mathrm{medianCost}(\varphi)$. -/
theorem assignCost_le_fairMedianCost [DecidableEq X] (P C : Finset X) (φ : X → X) :
    assignCost P C φ ≤ fairMedianCost P C φ := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [assignCost, fairMedianCost]
  · rw [assignCost_le_iff hC]
    intro c hc
    exact Finset.single_le_sum (fun c' _ ↦ assignLoad_nonneg P φ c') hc

/-- Fair $k$-median cost is at most $|C|$ times minimum-load cost. -/
theorem fairMedianCost_le_card_mul_assignCost [DecidableEq X] (P C : Finset X) (φ : X → X) :
    fairMedianCost P C φ ≤ (C.card : ℝ) * assignCost P C φ := by
  calc fairMedianCost P C φ
      = ∑ c ∈ C, assignLoad P φ c := rfl
    _ ≤ ∑ _c ∈ C, assignCost P C φ := Finset.sum_le_sum fun c hc ↦ assignLoad_le_assignCost P C φ hc
    _ = (C.card : ℝ) * assignCost P C φ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Two assignments agreeing on `P` have the same minimum-load cost. -/
theorem assignCost_congr [DecidableEq X] {P C : Finset X} {φ ψ : X → X}
    (h : ∀ x ∈ P, φ x = ψ x) : assignCost P C φ = assignCost P C ψ := by
  unfold assignCost assignLoad
  split_ifs with hC
  · refine Finset.sup'_congr hC rfl fun c _ ↦ ?_
    rw [assignedPoints_congr h c]
  · rfl

/-- Two assignments agreeing on `P` have the same fair $k$-median cost. -/
theorem fairMedianCost_congr [DecidableEq X] {P C : Finset X} {φ ψ : X → X}
    (h : ∀ x ∈ P, φ x = ψ x) : fairMedianCost P C φ = fairMedianCost P C ψ := by
  unfold fairMedianCost assignLoad
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [assignedPoints_congr h c]

/-- Optimal $(\alpha, \beta)$-fair assignment minimum-load cost for fixed `(P, C)`. -/
noncomputable def optFairAssignCost [DecidableEq X] {ℓ : ℕ} (P C : Finset X) (group : X → Fin ℓ)
    (α β : Fin ℓ → ℝ) : ℝ :=
  sInf ((assignCost P C) '' {φ : X → X | IsFairAssignment P C group α β φ})

/-- Optimal $(\alpha, \beta)$-fair $k$-median assignment cost for fixed `(P, C)`. -/
noncomputable def optFairMedianCost [DecidableEq X] {ℓ : ℕ} (P C : Finset X) (group : X → Fin ℓ)
    (α β : Fin ℓ → ℝ) : ℝ :=
  sInf ((fairMedianCost P C) '' {φ : X → X | IsFairAssignment P C group α β φ})

/-- Whenever a fair assignment exists, `optFairAssignCost` is attained by some fair assignment. -/
theorem exists_opt_fairAssignment [DecidableEq X] {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} (hex : ∃ φ, IsFairAssignment P C group α β φ) :
    ∃ φ, IsFairAssignment P C group α β φ ∧
      assignCost P C φ = optFairAssignCost P C group α β := by
  have hfin := finite_fair_image P C group α β (assignCost P C) fun _ _ h ↦ assignCost_congr h
  obtain ⟨φ₀, hφ₀⟩ := hex
  have hne : ((assignCost P C) '' {φ | IsFairAssignment P C group α β φ}).Nonempty :=
    ⟨assignCost P C φ₀, φ₀, hφ₀, rfl⟩
  rcases csInf_mem_of_finite hfin hne with ⟨φ, hφ, hcost⟩
  exact ⟨φ, hφ, hcost⟩

/-- Whenever a fair assignment exists, `optFairMedianCost` is attained by some fair assignment. -/
theorem exists_opt_fairMedianAssignment [DecidableEq X] {ℓ : ℕ} {P C : Finset X}
    {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} (hex : ∃ φ, IsFairAssignment P C group α β φ) :
    ∃ φ, IsFairAssignment P C group α β φ ∧
      fairMedianCost P C φ = optFairMedianCost P C group α β := by
  have hfin := finite_fair_image P C group α β (fairMedianCost P C)
    fun _ _ h ↦ fairMedianCost_congr h
  obtain ⟨φ₀, hφ₀⟩ := hex
  have hne : ((fairMedianCost P C) '' {φ | IsFairAssignment P C group α β φ}).Nonempty :=
    ⟨fairMedianCost P C φ₀, φ₀, hφ₀, rfl⟩
  rcases csInf_mem_of_finite hfin hne with ⟨φ, hφ, hcost⟩
  exact ⟨φ, hφ, hcost⟩

/-- `optFairAssignCost` is bounded above by `assignCost P C φ` for every fair assignment `φ`. -/
theorem optFairAssignCost_le [DecidableEq X] {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {φ : X → X} (hφ : IsFairAssignment P C group α β φ) :
    optFairAssignCost P C group α β ≤ assignCost P C φ := by
  have hfin := finite_fair_image P C group α β (assignCost P C) fun _ _ h ↦ assignCost_congr h
  exact csInf_le hfin.bddBelow ⟨φ, hφ, rfl⟩

/-- `optFairMedianCost` is bounded above by `fairMedianCost P C φ` for every fair assignment `φ`. -/
theorem optFairMedianCost_le [DecidableEq X] {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {φ : X → X} (hφ : IsFairAssignment P C group α β φ) :
    optFairMedianCost P C group α β ≤ fairMedianCost P C φ := by
  have hfin := finite_fair_image P C group α β (fairMedianCost P C)
    fun _ _ h ↦ fairMedianCost_congr h
  exact csInf_le hfin.bddBelow ⟨φ, hφ, rfl⟩

/-- `optFairAssignCost` is nonnegative when a fair assignment exists. -/
theorem optFairAssignCost_nonneg [DecidableEq X] {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} (hex : ∃ φ, IsFairAssignment P C group α β φ) :
    0 ≤ optFairAssignCost P C group α β := by
  obtain ⟨φ, _, hφ⟩ := exists_opt_fairAssignment hex
  rw [← hφ]
  exact assignCost_nonneg P C φ

/-- `optFairMedianCost` is nonnegative when a fair assignment exists. -/
theorem optFairMedianCost_nonneg [DecidableEq X] {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} (hex : ∃ φ, IsFairAssignment P C group α β φ) :
    0 ≤ optFairMedianCost P C group α β := by
  obtain ⟨φ, _, hφ⟩ := exists_opt_fairMedianAssignment hex
  rw [← hφ]
  exact fairMedianCost_nonneg P C φ

/-- Section 3 (Lemma 1 proof): the optimal fair minimum-load cost is at most the optimal fair
$k$-median cost (`OPT ≤ D`). -/
theorem optFairAssignCost_le_optFairMedianCost [DecidableEq X] {ℓ : ℕ} {P C : Finset X}
    {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} (hex : ∃ φ, IsFairAssignment P C group α β φ) :
    optFairAssignCost P C group α β ≤ optFairMedianCost P C group α β := by
  obtain ⟨φ, hφ, hcost⟩ := exists_opt_fairMedianAssignment hex
  rw [← hcost]
  exact le_trans (optFairAssignCost_le hφ) (assignCost_le_fairMedianCost P C φ)

/-- Section 3 (Lemma 1 proof): the optimal fair $k$-median cost is at most `|C|` times the optimal
fair minimum-load cost (`D ≤ k * OPT`, hence `D / k ≤ OPT`). -/
theorem optFairMedianCost_le_card_mul_optFairAssignCost [DecidableEq X] {ℓ : ℕ} {P C : Finset X}
    {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} (hex : ∃ φ, IsFairAssignment P C group α β φ) :
    optFairMedianCost P C group α β ≤ (C.card : ℝ) * optFairAssignCost P C group α β := by
  obtain ⟨φ, hφ, hcost⟩ := exists_opt_fairAssignment hex
  rw [← hcost]
  exact le_trans (optFairMedianCost_le hφ) (fairMedianCost_le_card_mul_assignCost P C φ)

/-- Section 3 (Lemma 1 proof): for nonempty `C`, `D / |C| ≤ OPT`. -/
theorem optFairMedianCost_div_le_optFairAssignCost [DecidableEq X] {ℓ : ℕ} {P C : Finset X}
    {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} (hC : C.Nonempty)
    (hex : ∃ φ, IsFairAssignment P C group α β φ) :
    optFairMedianCost P C group α β / (C.card : ℝ) ≤ optFairAssignCost P C group α β := by
  have hpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  exact (div_le_iff₀ hpos).mpr (by
    rw [mul_comm]
    exact optFairMedianCost_le_card_mul_optFairAssignCost hex)

/-- **Definition (`definition:fair`, Section 2)**: Feasibility for $(\alpha, \beta)$-Fair
Minimum-Load $k$-Clustering (FMLkC): a center set `C ⊆ F` of size at most `k` together with an
$(\alpha, \beta)$-fair assignment `φ : P → C`. -/
def IsFeasibleFMLkC [DecidableEq X] {ℓ : ℕ} (P : Finset X) (F : Set X) (k : ℕ)
    (group : X → Fin ℓ) (α β : Fin ℓ → ℝ) (C : Finset X) (φ : X → X) : Prop :=
  (∀ c ∈ C, c ∈ F) ∧ C.card ≤ k ∧ IsFairAssignment P C group α β φ

omit [PseudoMetricSpace X] in
/-- Characterization of `IsFeasibleFMLkC`. -/
theorem isFeasibleFMLkC_iff [DecidableEq X] {ℓ : ℕ} {P : Finset X} {F : Set X} {k : ℕ}
    {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} {C : Finset X} {φ : X → X} :
    IsFeasibleFMLkC P F k group α β C φ ↔
      (∀ c ∈ C, c ∈ F) ∧ C.card ≤ k ∧ IsFairAssignment P C group α β φ := Iff.rfl

/-- Optimal cost of an $(\alpha, \beta)$-Fair Minimum-Load $k$-Clustering instance. -/
noncomputable def optFMLkCCost [DecidableEq X] {ℓ : ℕ} (P : Finset X) (F : Set X) (k : ℕ)
    (group : X → Fin ℓ) (α β : Fin ℓ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ C φ, IsFeasibleFMLkC P F k group α β C φ ∧ assignCost P C φ = r}

/-- `optFMLkCCost` is bounded above by the cost of any feasible FMLkC solution `(C, φ)`. -/
theorem optFMLkCCost_le [DecidableEq X] {ℓ : ℕ} {P : Finset X} {F : Set X} {k : ℕ}
    {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} {C : Finset X} {φ : X → X}
    (h : IsFeasibleFMLkC P F k group α β C φ) :
    optFMLkCCost P F k group α β ≤ assignCost P C φ := by
  refine csInf_le ⟨0, ?_⟩ ⟨C, φ, h, rfl⟩
  rintro _ ⟨C', φ', _, rfl⟩
  exact assignCost_nonneg P C' φ'

/-- Lower bound on `optFMLkCCost` from a uniform lower bound over all feasible solutions. -/
theorem le_optFMLkCCost [DecidableEq X] {ℓ : ℕ} {P : Finset X} {F : Set X} {k : ℕ}
    {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} {B : ℝ}
    (hfeas : ∃ C φ, IsFeasibleFMLkC P F k group α β C φ)
    (hle : ∀ C φ, IsFeasibleFMLkC P F k group α β C φ → B ≤ assignCost P C φ) :
    B ≤ optFMLkCCost P F k group α β := by
  rcases hfeas with ⟨C₀, φ₀, h₀⟩
  refine le_csInf ⟨assignCost P C₀ φ₀, C₀, φ₀, h₀, rfl⟩ ?_
  rintro _ ⟨C, φ, hCφ, rfl⟩
  exact hle C φ hCφ

/-- `optFMLkCCost` is nonnegative whenever a feasible FMLkC solution exists. -/
theorem optFMLkCCost_nonneg [DecidableEq X] {ℓ : ℕ} {P : Finset X} {F : Set X} {k : ℕ}
    {group : X → Fin ℓ} {α β : Fin ℓ → ℝ}
    (hfeas : ∃ C φ, IsFeasibleFMLkC P F k group α β C φ) :
    0 ≤ optFMLkCCost P F k group α β :=
  le_optFMLkCCost hfeas fun C φ _ ↦ assignCost_nonneg P C φ

/-- If `optFMLkCCost < r` on a feasible instance, some feasible solution has cost `< r`. -/
theorem exists_feasible_FMLkC_lt [DecidableEq X] {ℓ : ℕ} {P : Finset X} {F : Set X} {k : ℕ}
    {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} {r : ℝ}
    (hfeas : ∃ C φ, IsFeasibleFMLkC P F k group α β C φ)
    (hlt : optFMLkCCost P F k group α β < r) :
    ∃ C φ, IsFeasibleFMLkC P F k group α β C φ ∧ assignCost P C φ < r := by
  rcases hfeas with ⟨C₀, φ₀, h₀⟩
  have hbdd : BddBelow {v : ℝ |
      ∃ C φ, IsFeasibleFMLkC P F k group α β C φ ∧ assignCost P C φ = v} :=
    ⟨0, fun _ ⟨C, φ, _, hEq⟩ ↦ hEq ▸ assignCost_nonneg P C φ⟩
  have hne : {v : ℝ |
      ∃ C φ, IsFeasibleFMLkC P F k group α β C φ ∧ assignCost P C φ = v}.Nonempty :=
    ⟨assignCost P C₀ φ₀, C₀, φ₀, h₀, rfl⟩
  obtain ⟨_, ⟨C, φ, hCφ, rfl⟩, hlt'⟩ := (csInf_lt_iff hbdd hne).mp hlt
  exact ⟨C, φ, hCφ, hlt'⟩

/-- If a cluster partition `O` indexed by `Fin k` is fair and `c : Fin k → X` is injective, then
mapping each part `O (π j)` to `c j` yields a fair assignment to `Finset.univ.image c` whose cost
equals `clusteringCost c (O ∘ π)`. -/
theorem exists_fairAssignment_of_partition [DecidableEq X] {ℓ k : ℕ} {P : Finset X}
    {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} {O : Fin k → Finset X}
    (hpart : IsPartitionOf P O)
    (hfairO : ∀ i : Fin k, ∀ g : Fin ℓ,
      β g * ((O i).card : ℝ) ≤ (((O i).filter fun x ↦ group x = g).card : ℝ) ∧
      (((O i).filter fun x ↦ group x = g).card : ℝ) ≤ α g * ((O i).card : ℝ))
    {c : Fin k → X} (hinj : Function.Injective c) (π : Equiv.Perm (Fin k)) :
    ∃ φ : X → X,
      IsFairAssignment P (Finset.univ.image c) group α β φ ∧
      assignCost P (Finset.univ.image c) φ = clusteringCost c (O ∘ π) := by
  classical
  let φ : X → X := fun x ↦
    if h : ∃ j : Fin k, x ∈ O (π j) then c (Classical.choose h) else x
  have hφ_on : ∀ j : Fin k, ∀ x ∈ O (π j), φ x = c j := by
    intro j x hx
    have hex : ∃ j' : Fin k, x ∈ O (π j') := ⟨j, hx⟩
    simp only [φ, hex, ↓reduceDIte]
    have hch : x ∈ O (π (Classical.choose hex)) := Classical.choose_spec hex
    have hpeq : π (Classical.choose hex) = π j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hpart.1 _ _ hne) hch hx
    rw [π.injective hpeq]
  have hfiber : ∀ j : Fin k, assignedPoints P φ (c j) = O (π j) := by
    intro j
    ext x
    simp only [assignedPoints, Finset.mem_filter]
    constructor
    · rintro ⟨hxP, hxc⟩
      obtain ⟨i, hxi⟩ := (hpart.2 x).mp hxP
      have hxπ : x ∈ O (π (π.symm i)) := by simpa using hxi
      have heq : c (π.symm i) = c j := (hφ_on (π.symm i) x hxπ).symm.trans hxc
      have hidx : π.symm i = j := hinj heq
      rw [← hidx]
      exact hxπ
    · intro hx
      exact ⟨hpart.subset (π j) hx, hφ_on j x hx⟩
  have hmap : ∀ x ∈ P, φ x ∈ Finset.univ.image c := by
    intro x hxP
    obtain ⟨i, hxi⟩ := (hpart.2 x).mp hxP
    have hxπ : x ∈ O (π (π.symm i)) := by simpa using hxi
    rw [hφ_on (π.symm i) x hxπ]
    exact Finset.mem_image_of_mem c (Finset.mem_univ _)
  have hfair : IsFairAssignment P (Finset.univ.image c) group α β φ := by
    refine ⟨hmap, fun y hy g ↦ ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hgf : assignedGroupPoints P group φ g (c j) = (O (π j)).filter fun x ↦ group x = g := by
      ext x
      simp only [assignedGroupPoints, groupPoints, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxP, hgx⟩, hφx⟩
        have hmem : x ∈ assignedPoints P φ (c j) := Finset.mem_filter.mpr ⟨hxP, hφx⟩
        rw [hfiber j] at hmem
        exact ⟨hmem, hgx⟩
      · rintro ⟨hxO, hgx⟩
        exact ⟨⟨hpart.subset (π j) hxO, hgx⟩, hφ_on j x hxO⟩
    rw [hfiber j, hgf]
    exact hfairO (π j) g
  refine ⟨φ, hfair, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [assignCost, clusteringCost]
  · have hne : (Finset.univ.image c).Nonempty :=
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩).image c
    apply le_antisymm
    · rw [assignCost_le_iff hne]
      intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      rw [assignLoad, hfiber j]
      exact clusterCost_le_clusteringCost c (O ∘ π) j
    · rw [clusteringCost_le_iff hk]
      intro j
      change clusterCost (c j) (O (π j)) ≤ assignCost P (Finset.univ.image c) φ
      rw [← hfiber j]
      exact assignLoad_le_assignCost P (Finset.univ.image c) φ
        (Finset.mem_image_of_mem c (Finset.mem_univ j))

end FairAssignmentCostDefs

end Papers.arxiv_2107_09481
