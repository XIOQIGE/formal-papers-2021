module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Benati, Diego Ponce, Justo Puerto,
   Antonio M. Rodríguez-Chía, "A Branch-and-price procedure for clustering data that are graph
   connected", arXiv:2104.05454 (v1), https://arxiv.org/abs/2104.05454. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Graph-Connected Clique-Partitioning Problem

This module defines the combinatorial carriers, cluster cost functions, GCCP objective and
optimality predicates, and `MGCSC` pricing problem objective inside
`namespace Papers.arxiv_2104_05454`.

## Main declarations

- `connected_induce_singleton`, `connected_induce_union`, `connectedClusters`,
  `IsConnectedPartition`: connected vertex subsets `S` and connected partitions of `Finset.univ`.
- `clusterCost`, `orderedPairCost`, `symPairCost`, `crossClusterCost`: strictly-ordered pair
  cost `c_S`, full ordered-pair cost, symmetzed pair cost, and cross-cluster cost, with
  `orderedPairCost_eq_two_mul_clusterCost` and `clusterCost_union_disjoint`.
- `gccpCost`, `gccpOrderedCost`, `IsOptimalGCCPPartition`, `exists_isOptimalGCCPPartition`,
  `isOptimalGCCPPartition_iff_ordered_min`: GCCP partition cost, equivalence with ordered-pair
  minimization under symmetric zero-diagonal costs, and existence of optimal partitions.
- `mgcscObj`, `IsMGCSCOptimal`, `exists_isMGCSCOptimal`, `isMGCSCOptimal_top_iff`: the
  `MGCSC` pricing problem in minimization form and its complete-graph reduction.

## Source correspondence

- `main.tex` (`arXiv:2104.05454v1`):
  - Section 2 (``): GCCP problem definition (`IsConnectedPartition`,
    `orderedPairCost`, `gccpOrderedCost`, `isOptimalGCCPPartition_iff_ordered_min`).
  - Section 2.1 (``): connected cluster family `connectedClusters`,
    strictly-ordered cluster cost `clusterCost`, and GCCP optimality (`IsOptimalGCCPPartition`).
  - Section 3 intro (``): pricing problem `MGCSC` (`mgcscObj`,
    `IsMGCSCOptimal`, `isMGCSCOptimal_top_iff`).

## Formalization Notes

None in the definitions of this module; note that Section 2 writes the ordered-pair objective
`f(\Pi)` (`gccpOrderedCost`) while Section 2.1 writes `c_S` (`clusterCost`), which differ by the
exact factor `2` proved in `gccpOrderedCost_eq_two_mul_gccpCost`.
-/

public section

namespace Papers.arxiv_2104_05454

open SimpleGraph

section ConnectedClusters

variable {V : Type*}

/-- Every singleton vertex set induces a connected subgraph. -/
theorem connected_induce_singleton (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).Connected := by
  have : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, by simp⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  have ha' : a = v := by simpa using ha
  have hb' : b = v := by simpa using hb
  subst ha'
  subst hb'
  exact Reachable.refl _

/-- If `A` and `B` induce connected subgraphs of `G` and at least one edge of `G` joins `A` to `B`,
then `A ∪ B` induces a connected subgraph of `G`. -/
theorem connected_induce_union [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hA : (G.induce (A : Set V)).Connected) (hB : (G.induce (B : Set V)).Connected)
    (hAB : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) :
    (G.induce ((A ∪ B : Finset V) : Set V)).Connected := by
  obtain ⟨a, haA, b, hbB, hadj⟩ := hAB
  have hSubA : (A : Set V) ⊆ ((A ∪ B : Finset V) : Set V) := by
    intro x hx; exact Finset.mem_coe.2 (Finset.mem_union_left B hx)
  have hSubB : (B : Set V) ⊆ ((A ∪ B : Finset V) : Set V) := by
    intro x hx; exact Finset.mem_coe.2 (Finset.mem_union_right A hx)
  let incA : G.induce (A : Set V) →g G.induce ((A ∪ B : Finset V) : Set V) :=
    ⟨fun x ↦ ⟨x.1, hSubA x.2⟩, fun h ↦ h⟩
  let incB : G.induce (B : Set V) →g G.induce ((A ∪ B : Finset V) : Set V) :=
    ⟨fun x ↦ ⟨x.1, hSubB x.2⟩, fun h ↦ h⟩
  let aU : ((A ∪ B : Finset V) : Set V) := ⟨a, hSubA haA⟩
  let bU : ((A ∪ B : Finset V) : Set V) := ⟨b, hSubB hbB⟩
  have haUbU : (G.induce ((A ∪ B : Finset V) : Set V)).Reachable aU bU :=
    SimpleGraph.Adj.reachable hadj
  have hreachA : ∀ x : ((A ∪ B : Finset V) : Set V),
      (G.induce ((A ∪ B : Finset V) : Set V)).Reachable x aU := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ A ∨ x ∈ B := by simpa [Finset.mem_union] using hx
    rcases hx' with hxA | hxB
    · have hxa : (G.induce (A : Set V)).Reachable ⟨x, hxA⟩ ⟨a, haA⟩ := hA ⟨x, hxA⟩ ⟨a, haA⟩
      exact hxa.map incA
    · have hxb : (G.induce (B : Set V)).Reachable ⟨x, hxB⟩ ⟨b, hbB⟩ := hB ⟨x, hxB⟩ ⟨b, hbB⟩
      exact (hxb.map incB).trans haUbU.symm
  have : Nonempty ((A ∪ B : Finset V) : Set V) := ⟨aU⟩
  exact ⟨fun x y ↦ (hreachA x).trans (hreachA y).symm⟩

/-- In the complete graph `⊤`, a vertex subset induces a connected subgraph iff it is nonempty. -/
theorem connected_induce_top_iff (S : Finset V) :
    ((⊤ : SimpleGraph V).induce (S : Set V)).Connected ↔ S.Nonempty := by
  constructor
  · intro hS
    obtain ⟨⟨v, hv⟩⟩ := hS.nonempty
    exact ⟨v, hv⟩
  · rintro ⟨v₀, hv₀⟩
    have : Nonempty (S : Set V) := ⟨⟨v₀, hv₀⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; exact Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by simp [hab])

/-- The empty vertex set does not induce a connected subgraph. -/
@[scoped simp]
theorem not_connected_induce_empty (G : SimpleGraph V) :
    ¬(G.induce ((∅ : Finset V) : Set V)).Connected := by
  intro h
  obtain ⟨⟨v, hv⟩⟩ := h.nonempty
  simp at hv

variable [Fintype V]

/-- The finset of all vertex subsets `S : Finset V` whose induced subgraph `G.induce (S : Set V)`
is connected. -/
noncomputable def connectedClusters (G : SimpleGraph V) : Finset (Finset V) :=
  have := Classical.decEq V
  have := Classical.decPred fun S : Finset V ↦ (G.induce (S : Set V)).Connected
  Finset.univ.filter fun S ↦ (G.induce (S : Set V)).Connected

/-- Definitional characterization of `connectedClusters` for any decidability instance on
induced connectedness. -/
theorem connectedClusters_def (G : SimpleGraph V)
    [hdec : DecidablePred fun S : Finset V ↦ (G.induce (S : Set V)).Connected] :
    connectedClusters G = @Finset.filter (Finset V)
      (fun S : Finset V ↦ (G.induce (S : Set V)).Connected) hdec Finset.univ := by
  ext S
  simp only [connectedClusters, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in `connectedClusters G` holds iff `G.induce (S : Set V)` is connected. -/
@[simp, grind =]
theorem mem_connectedClusters_iff (G : SimpleGraph V) (S : Finset V) :
    S ∈ connectedClusters G ↔ (G.induce (S : Set V)).Connected := by
  simp only [connectedClusters, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every member of `connectedClusters G` is nonempty. -/
theorem nonempty_of_mem_connectedClusters {G : SimpleGraph V} {S : Finset V}
    (hS : S ∈ connectedClusters G) : S.Nonempty := by
  rw [mem_connectedClusters_iff] at hS
  obtain ⟨⟨v, hv⟩⟩ := hS.nonempty
  exact ⟨v, hv⟩

/-- The empty vertex set does not belong to `connectedClusters G`. -/
theorem empty_notMem_connectedClusters (G : SimpleGraph V) : ∅ ∉ connectedClusters G := by
  intro h
  exact (nonempty_of_mem_connectedClusters h).ne_empty rfl

/-- Every singleton vertex set belongs to `connectedClusters G`. -/
theorem singleton_mem_connectedClusters (G : SimpleGraph V) (v : V) :
    ({v} : Finset V) ∈ connectedClusters G :=
  (mem_connectedClusters_iff G {v}).2 (connected_induce_singleton G v)

/-- Membership in `connectedClusters G` from connectedness of the induced subgraph. -/
theorem mem_connectedClusters_of_connected {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) : S ∈ connectedClusters G :=
  (mem_connectedClusters_iff G S).2 hS

/-- For any nonempty finite vertex set, `connectedClusters G` is nonempty. -/
theorem connectedClusters_nonempty [Nonempty V] (G : SimpleGraph V) :
    (connectedClusters G).Nonempty :=
  let ⟨v⟩ := ‹Nonempty V›
  ⟨{v}, singleton_mem_connectedClusters G v⟩

/-- In the complete graph `⊤`, `connectedClusters ⊤` consists of all nonempty subsets of `V`. -/
theorem mem_connectedClusters_top_iff (S : Finset V) :
    S ∈ connectedClusters (⊤ : SimpleGraph V) ↔ S.Nonempty :=
  (mem_connectedClusters_iff ⊤ S).trans (connected_induce_top_iff S)

end ConnectedClusters

section ConnectedPartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A partition `P` of `Finset.univ` is a connected partition of `G` if every part of `P` induces
a connected subgraph of `G`. -/
def IsConnectedPartition (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ S ∈ P.parts, (G.induce (S : Set V)).Connected

/-- Definitional unfolding of `IsConnectedPartition`. -/
theorem isConnectedPartition_def (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V)) :
    IsConnectedPartition G P = ∀ S ∈ P.parts, (G.induce (S : Set V)).Connected := by
  rw [IsConnectedPartition]

/-- Logical characterization of `IsConnectedPartition`. -/
@[simp, grind =]
theorem isConnectedPartition_iff (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V)) :
    IsConnectedPartition G P ↔ ∀ S ∈ P.parts, (G.induce (S : Set V)).Connected := by
  rw [isConnectedPartition_def]

/-- Every part of a connected partition belongs to `connectedClusters G`. -/
theorem IsConnectedPartition.mem_connectedClusters {G : SimpleGraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsConnectedPartition G P) {S : Finset V}
    (hS : S ∈ P.parts) : S ∈ connectedClusters G :=
  (mem_connectedClusters_iff G S).2 (hP S hS)

/-- The discrete singleton partition `⊥` is always a connected partition of `G`. -/
theorem isConnectedPartition_bot (G : SimpleGraph V) :
    IsConnectedPartition G (⊥ : Finpartition (Finset.univ : Finset V)) := by
  intro S hS
  rw [Finpartition.mem_bot_iff] at hS
  obtain ⟨v, -, rfl⟩ := hS
  exact connected_induce_singleton G v

/-- Every finite graph admits at least one connected partition of its vertex set. -/
theorem exists_isConnectedPartition (G : SimpleGraph V) :
    ∃ P : Finpartition (Finset.univ : Finset V), IsConnectedPartition G P :=
  ⟨⊥, isConnectedPartition_bot G⟩

/-- Every partition of `Finset.univ` is a connected partition of the complete graph `⊤`. -/
theorem isConnectedPartition_top (P : Finpartition (Finset.univ : Finset V)) :
    IsConnectedPartition (⊤ : SimpleGraph V) P := fun S hS ↦
  (connected_induce_top_iff S).2 (P.nonempty_of_mem_parts hS)

end ConnectedPartition

section ClusterCosts

variable {V : Type*}

/-- The cluster cost `c_S = ∑ i ∈ S, ∑ j ∈ S with i < j, c i j` summing over strictly ordered
pairs in `S`. -/
def clusterCost [LinearOrder V] (c : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S with i < j, c i j

/-- Definitional unfolding of `clusterCost`. -/
theorem clusterCost_def [LinearOrder V] (c : V → V → ℝ) (S : Finset V) :
    clusterCost c S = ∑ i ∈ S, ∑ j ∈ S with i < j, c i j := by
  rw [clusterCost]

/-- The cluster cost of the empty set is `0`. -/
@[simp]
theorem clusterCost_empty [LinearOrder V] (c : V → V → ℝ) : clusterCost c ∅ = 0 := by
  simp [clusterCost]

/-- The cluster cost of any singleton set is `0`. -/
@[simp]
theorem clusterCost_singleton [LinearOrder V] (c : V → V → ℝ) (v : V) :
    clusterCost c {v} = 0 := by
  rw [clusterCost_def, Finset.sum_singleton, Finset.sum_filter, Finset.sum_singleton]
  simp

/-- The cluster cost of a two-element set `{u, v}` with `u < v` is `c u v`. -/
theorem clusterCost_pair [LinearOrder V] (c : V → V → ℝ) {u v : V} (huv : u < v) :
    clusterCost c {u, v} = c u v := by
  have hne : u ≠ v := huv.ne
  have hnotlt : ¬v < u := not_lt_of_gt huv
  rw [clusterCost_def, Finset.sum_pair hne]
  have h1 : (∑ j ∈ ({u, v} : Finset V) with u < j, c u j) = c u v := by
    rw [Finset.sum_filter, Finset.sum_pair hne]
    simp [huv]
  have h2 : (∑ j ∈ ({u, v} : Finset V) with v < j, c v j) = 0 := by
    rw [Finset.sum_filter, Finset.sum_pair hne]
    simp [hnotlt]
  rw [h1, h2, add_zero]

/-- The full ordered-pair cost `∑ i ∈ S, ∑ j ∈ S, c i j` on a cluster `S`. -/
def orderedPairCost (c : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, c i j

/-- Definitional unfolding of `orderedPairCost`. -/
theorem orderedPairCost_def (c : V → V → ℝ) (S : Finset V) :
    orderedPairCost c S = ∑ i ∈ S, ∑ j ∈ S, c i j := by
  rw [orderedPairCost]

/-- The ordered-pair cost of the empty set is `0`. -/
@[simp]
theorem orderedPairCost_empty (c : V → V → ℝ) : orderedPairCost c ∅ = 0 := by
  simp [orderedPairCost]

/-- For a symmetric cost matrix with zero diagonal, the ordered-pair cluster cost equals twice
the strictly-ordered cluster cost. -/
theorem orderedPairCost_eq_two_mul_clusterCost [LinearOrder V] (c : V → V → ℝ) (S : Finset V)
    (hdiag : ∀ i, c i i = 0) (hsym : ∀ i j, c i j = c j i) :
    orderedPairCost c S = 2 * clusterCost c S := by
  have hsplit : ∀ i ∈ S, ∑ j ∈ S, c i j =
      (∑ j ∈ S, if i < j then c i j else 0) + ∑ j ∈ S, if j < i then c i j else 0 := by
    intro i _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt_of_gt hij]
    · simp [hdiag i]
    · simp [hji, not_lt_of_gt hji]
  have hsum : orderedPairCost c S =
      (∑ i ∈ S, ∑ j ∈ S, if i < j then c i j else 0) +
        ∑ i ∈ S, ∑ j ∈ S, if j < i then c i j else 0 := by
    rw [orderedPairCost_def, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i ∈ S, ∑ j ∈ S, if j < i then c i j else 0) =
      ∑ i ∈ S, ∑ j ∈ S, if i < j then c i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j i]
  have hfilter : clusterCost c S = ∑ i ∈ S, ∑ j ∈ S, if i < j then c i j else 0 := by
    rw [clusterCost_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_filter _ _
  rw [hsum, hswap, ← hfilter]
  ring

/-- Symmetrized unordered pair cost induced by `c` on strictly ordered pairs, vanishing on the
diagonal. -/
def symPairCost [LinearOrder V] (c : V → V → ℝ) (i j : V) : ℝ :=
  if i < j then c i j else if j < i then c j i else 0

/-- Definitional unfolding of `symPairCost`. -/
theorem symPairCost_def [LinearOrder V] (c : V → V → ℝ) (i j : V) :
    symPairCost c i j = if i < j then c i j else if j < i then c j i else 0 := by
  rw [symPairCost]

/-- `symPairCost` is symmetric in its two vertex arguments. -/
theorem symPairCost_comm [LinearOrder V] (c : V → V → ℝ) (i j : V) :
    symPairCost c i j = symPairCost c j i := by
  rw [symPairCost_def, symPairCost_def]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_gt hij]
  · simp
  · simp [hji, not_lt_of_gt hji]

/-- Diagonal evaluation of `symPairCost` is `0`. -/
@[simp]
theorem symPairCost_self [LinearOrder V] (c : V → V → ℝ) (i : V) :
    symPairCost c i i = 0 := by
  simp [symPairCost]

/-- Evaluation of `symPairCost` when `i < j`. -/
theorem symPairCost_of_lt [LinearOrder V] (c : V → V → ℝ) {i j : V} (hij : i < j) :
    symPairCost c i j = c i j := by
  simp [symPairCost, hij]

/-- Evaluation of `symPairCost` when `j < i`. -/
theorem symPairCost_of_gt [LinearOrder V] (c : V → V → ℝ) {i j : V} (hji : j < i) :
    symPairCost c i j = c j i := by
  simp [symPairCost, not_lt_of_gt hji, hji]

private theorem symPairCost_eq_add [LinearOrder V] (c : V → V → ℝ) (i j : V) :
    symPairCost c i j = (if i < j then c i j else 0) + if j < i then c j i else 0 := by
  rw [symPairCost_def]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_gt hij]
  · simp
  · simp [hji, not_lt_of_gt hji]

/-- Cross-cluster merge cost between two vertex sets `A` and `B` using `symPairCost`. -/
def crossClusterCost [LinearOrder V] (c : V → V → ℝ) (A B : Finset V) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, symPairCost c a b

/-- Definitional unfolding of `crossClusterCost`. -/
theorem crossClusterCost_def [LinearOrder V] (c : V → V → ℝ) (A B : Finset V) :
    crossClusterCost c A B = ∑ a ∈ A, ∑ b ∈ B, symPairCost c a b := by
  rw [crossClusterCost]

/-- `crossClusterCost` is symmetric in `A` and `B`. -/
theorem crossClusterCost_comm [LinearOrder V] (c : V → V → ℝ) (A B : Finset V) :
    crossClusterCost c A B = crossClusterCost c B A := by
  rw [crossClusterCost_def, crossClusterCost_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ symPairCost_comm c a b

/-- `crossClusterCost` is additive over disjoint unions in the first argument. -/
theorem crossClusterCost_union_left [LinearOrder V] (c : V → V → ℝ) {A₁ A₂ B : Finset V}
    (hA : Disjoint A₁ A₂) :
    crossClusterCost c (A₁ ∪ A₂) B = crossClusterCost c A₁ B + crossClusterCost c A₂ B := by
  simp only [crossClusterCost_def]
  exact Finset.sum_union hA

/-- `crossClusterCost` is additive over disjoint unions in the second argument. -/
theorem crossClusterCost_union_right [LinearOrder V] (c : V → V → ℝ) {A B₁ B₂ : Finset V}
    (hB : Disjoint B₁ B₂) :
    crossClusterCost c A (B₁ ∪ B₂) = crossClusterCost c A B₁ + crossClusterCost c A B₂ := by
  rw [crossClusterCost_comm, crossClusterCost_union_left c hB,
    crossClusterCost_comm c B₁ A, crossClusterCost_comm c B₂ A]

/-- Merging two disjoint vertex sets `A` and `B` adds their individual cluster costs plus
`crossClusterCost c A B`. -/
theorem clusterCost_union_disjoint [LinearOrder V] (c : V → V → ℝ) {A B : Finset V}
    (hAB : Disjoint A B) :
    clusterCost c (A ∪ B) = clusterCost c A + clusterCost c B + crossClusterCost c A B := by
  have hrewrite : ∀ S : Finset V, clusterCost c S =
      ∑ i ∈ S, ∑ j ∈ S, if i < j then c i j else 0 := fun S ↦ by
    rw [clusterCost_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_filter _ _
  rw [hrewrite (A ∪ B), hrewrite A, hrewrite B, crossClusterCost_def, Finset.sum_union hAB]
  have hA : (∑ i ∈ A, ∑ j ∈ A ∪ B, if i < j then c i j else 0) =
      (∑ i ∈ A, ∑ j ∈ A, if i < j then c i j else 0) +
        ∑ i ∈ A, ∑ j ∈ B, if i < j then c i j else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_union hAB
  have hB : (∑ i ∈ B, ∑ j ∈ A ∪ B, if i < j then c i j else 0) =
      (∑ i ∈ B, ∑ j ∈ A, if i < j then c i j else 0) +
        ∑ i ∈ B, ∑ j ∈ B, if i < j then c i j else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_union hAB
  have hcross : (∑ i ∈ A, ∑ j ∈ B, if i < j then c i j else 0) +
      (∑ i ∈ B, ∑ j ∈ A, if i < j then c i j else 0) =
      ∑ a ∈ A, ∑ b ∈ B, symPairCost c a b := by
    rw [Finset.sum_comm (s := B) (t := A), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ (symPairCost_eq_add c a b).symm
  rw [hA, hB]
  linarith [hcross]

/-- Merging two disjoint vertex sets `A` and `B` under a symmetric cost matrix adds their
cluster costs plus the cross-cluster sum of `c a b`. -/
theorem clusterCost_union_disjoint_of_symm [LinearOrder V] (c : V → V → ℝ)
    (hsym : ∀ i j, c i j = c j i) {A B : Finset V} (hAB : Disjoint A B) :
    clusterCost c (A ∪ B) =
      clusterCost c A + clusterCost c B + ∑ a ∈ A, ∑ b ∈ B, c a b := by
  rw [clusterCost_union_disjoint c hAB, crossClusterCost_def]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have hne : a ≠ b := Finset.disjoint_left.1 hAB ha |> fun hnb hab ↦ hnb (hab ▸ hb)
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact symPairCost_of_lt c hab
  · rw [symPairCost_of_gt c hba, hsym b a]

end ClusterCosts

section GCCPOrdered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full ordered-pair objective `f(\Pi) = \sum_{k=1}^p \sum_{i,j \in V_k} c_{ij}` from Section 2.
-/
def gccpOrderedCost (c : V → V → ℝ) (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  ∑ S ∈ P.parts, orderedPairCost c S

/-- Definitional unfolding of `gccpOrderedCost`. -/
theorem gccpOrderedCost_def (c : V → V → ℝ) (P : Finpartition (Finset.univ : Finset V)) :
    gccpOrderedCost c P = ∑ S ∈ P.parts, orderedPairCost c S := by
  rw [gccpOrderedCost]

end GCCPOrdered

section GCCP

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Total GCCP objective value of a partition `P` of `Finset.univ`, defined as the sum of
`clusterCost` over its parts. -/
def gccpCost (c : V → V → ℝ) (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  ∑ S ∈ P.parts, clusterCost c S

/-- Definitional unfolding of `gccpCost`. -/
theorem gccpCost_def (c : V → V → ℝ) (P : Finpartition (Finset.univ : Finset V)) :
    gccpCost c P = ∑ S ∈ P.parts, clusterCost c S := by
  rw [gccpCost]

/-- The GCCP cost of the discrete singleton partition `⊥` is `0`. -/
@[simp]
theorem gccpCost_bot (c : V → V → ℝ) :
    gccpCost c (⊥ : Finpartition (Finset.univ : Finset V)) = 0 := by
  rw [gccpCost_def]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [Finpartition.mem_bot_iff] at hS
  obtain ⟨v, -, rfl⟩ := hS
  exact clusterCost_singleton c v

/-- Under zero diagonal and symmetry, the Section 2 ordered-pair objective equals twice the
Section 2.1 strictly-ordered `gccpCost`. -/
theorem gccpOrderedCost_eq_two_mul_gccpCost (c : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) (hdiag : ∀ i, c i i = 0)
    (hsym : ∀ i j, c i j = c j i) :
    gccpOrderedCost c P = 2 * gccpCost c P := by
  rw [gccpOrderedCost_def, gccpCost_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ orderedPairCost_eq_two_mul_clusterCost c S hdiag hsym

/-- A partition `P` is optimal for the GCCP instance `(G, c)` if it is a connected partition of `G`
and minimizes `gccpCost` among all connected partitions. -/
def IsOptimalGCCPPartition (G : SimpleGraph V) (c : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  IsConnectedPartition G P ∧ ∀ Q, IsConnectedPartition G Q → gccpCost c P ≤ gccpCost c Q

/-- Definitional unfolding of `IsOptimalGCCPPartition`. -/
theorem isOptimalGCCPPartition_def (G : SimpleGraph V) (c : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    IsOptimalGCCPPartition G c P =
      (IsConnectedPartition G P ∧ ∀ Q, IsConnectedPartition G Q → gccpCost c P ≤ gccpCost c Q) := by
  rw [IsOptimalGCCPPartition]

/-- Logical characterization of `IsOptimalGCCPPartition`. -/
@[simp, grind =]
theorem isOptimalGCCPPartition_iff (G : SimpleGraph V) (c : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    IsOptimalGCCPPartition G c P ↔
      IsConnectedPartition G P ∧ ∀ Q, IsConnectedPartition G Q → gccpCost c P ≤ gccpCost c Q := by
  rw [isOptimalGCCPPartition_def]

/-- Projection to connected-partition feasibility. -/
theorem IsOptimalGCCPPartition.isConnectedPartition {G : SimpleGraph V} {c : V → V → ℝ}
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalGCCPPartition G c P) :
    IsConnectedPartition G P :=
  hP.1

/-- Projection to GCCP objective optimality. -/
theorem IsOptimalGCCPPartition.le_gccpCost {G : SimpleGraph V} {c : V → V → ℝ}
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalGCCPPartition G c P)
    {Q : Finpartition (Finset.univ : Finset V)} (hQ : IsConnectedPartition G Q) :
    gccpCost c P ≤ gccpCost c Q :=
  hP.2 Q hQ

/-- Under zero diagonal and symmetry, minimizing `gccpCost` is equivalent to minimizing the
Section 2 ordered-pair objective `gccpOrderedCost`. -/
theorem isOptimalGCCPPartition_iff_ordered_min (G : SimpleGraph V) (c : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) (hdiag : ∀ i, c i i = 0)
    (hsym : ∀ i j, c i j = c j i) :
    IsOptimalGCCPPartition G c P ↔
      IsConnectedPartition G P ∧
        ∀ Q, IsConnectedPartition G Q → gccpOrderedCost c P ≤ gccpOrderedCost c Q := by
  rw [isOptimalGCCPPartition_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun Q ↦ imp_congr_right fun _ ↦ ?_
  rw [gccpOrderedCost_eq_two_mul_gccpCost c P hdiag hsym,
    gccpOrderedCost_eq_two_mul_gccpCost c Q hdiag hsym]
  constructor <;> intro h <;> linarith

/-- Every finite GCCP instance `(G, c)` admits an optimal connected partition. -/
theorem exists_isOptimalGCCPPartition (G : SimpleGraph V) (c : V → V → ℝ) :
    ∃ P : Finpartition (Finset.univ : Finset V), IsOptimalGCCPPartition G c P := by
  classical
  let feas : Finset (Finpartition (Finset.univ : Finset V)) :=
    Finset.univ.filter fun P ↦ IsConnectedPartition G P
  have hne : feas.Nonempty :=
    ⟨⊥, Finset.mem_filter.2 ⟨Finset.mem_univ _, isConnectedPartition_bot G⟩⟩
  obtain ⟨P, hPmem, hPmin⟩ := Finset.exists_min_image feas (gccpCost c) hne
  refine ⟨P, (Finset.mem_filter.1 hPmem).2, fun Q hQ ↦ ?_⟩
  exact hPmin Q (Finset.mem_filter.2 ⟨Finset.mem_univ Q, hQ⟩)

end GCCP

section PricingProblem

variable {V : Type*}

/-- Objective value of the `MGCSC` pricing problem for cluster `S` and dual multipliers `γ`:
`clusterCost c S - ∑ i ∈ S, γ i`. -/
def mgcscObj [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ) (S : Finset V) : ℝ :=
  clusterCost c S - ∑ i ∈ S, γ i

/-- Definitional unfolding of `mgcscObj`. -/
theorem mgcscObj_def [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ) (S : Finset V) :
    mgcscObj c γ S = clusterCost c S - ∑ i ∈ S, γ i := by
  rw [mgcscObj]

/-- `mgcscObj` vanishes on the empty cluster. -/
@[simp]
theorem mgcscObj_empty [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ) :
    mgcscObj c γ ∅ = 0 := by
  simp [mgcscObj]

/-- `mgcscObj` on a singleton `{v}` equals `-γ v`. -/
@[simp]
theorem mgcscObj_singleton [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ) (v : V) :
    mgcscObj c γ {v} = -γ v := by
  simp [mgcscObj]

/-- Merging two disjoint clusters `A` and `B` changes `mgcscObj` by `crossClusterCost c A B` added
to the sum of individual `mgcscObj` values. -/
theorem mgcscObj_union_disjoint [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ) {A B : Finset V}
    (hAB : Disjoint A B) :
    mgcscObj c γ (A ∪ B) = mgcscObj c γ A + mgcscObj c γ B + crossClusterCost c A B := by
  rw [mgcscObj_def, mgcscObj_def, mgcscObj_def, clusterCost_union_disjoint c hAB,
    Finset.sum_union hAB]
  ring

/-- Optimality predicate for the Maximum-weighted Graph-Connected Single-Clique (`MGCSC`) pricing
problem in minimization form. -/
def IsMGCSCOptimal [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ) (γ : V → ℝ)
    (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected ∧
    ∀ T : Finset V, (G.induce (T : Set V)).Connected → mgcscObj c γ S ≤ mgcscObj c γ T

/-- Definitional unfolding of `IsMGCSCOptimal`. -/
theorem isMGCSCOptimal_def [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ)
    (γ : V → ℝ) (S : Finset V) :
    IsMGCSCOptimal G c γ S =
      ((G.induce (S : Set V)).Connected ∧
        ∀ T : Finset V, (G.induce (T : Set V)).Connected → mgcscObj c γ S ≤ mgcscObj c γ T) := by
  rw [IsMGCSCOptimal]

/-- Logical characterization of `IsMGCSCOptimal`. -/
@[simp, grind =]
theorem isMGCSCOptimal_iff [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ)
    (γ : V → ℝ) (S : Finset V) :
    IsMGCSCOptimal G c γ S ↔
      (G.induce (S : Set V)).Connected ∧
        ∀ T : Finset V, (G.induce (T : Set V)).Connected → mgcscObj c γ S ≤ mgcscObj c γ T := by
  rw [isMGCSCOptimal_def]

/-- Projection to connectedness of an optimal `MGCSC` cluster. -/
theorem IsMGCSCOptimal.connected [LinearOrder V] {G : SimpleGraph V} {c : V → V → ℝ}
    {γ : V → ℝ} {S : Finset V} (hS : IsMGCSCOptimal G c γ S) :
    (G.induce (S : Set V)).Connected :=
  hS.1

/-- Projection to `MGCSC` objective optimality. -/
theorem IsMGCSCOptimal.le_mgcscObj [LinearOrder V] {G : SimpleGraph V} {c : V → V → ℝ}
    {γ : V → ℝ} {S : Finset V} (hS : IsMGCSCOptimal G c γ S) {T : Finset V}
    (hT : (G.induce (T : Set V)).Connected) :
    mgcscObj c γ S ≤ mgcscObj c γ T :=
  hS.2 T hT

/-- Every nonempty finite `MGCSC` instance admits an optimal connected cluster. -/
theorem exists_isMGCSCOptimal [Finite V] [LinearOrder V] [Nonempty V] (G : SimpleGraph V)
    (c : V → V → ℝ) (γ : V → ℝ) :
    ∃ S : Finset V, IsMGCSCOptimal G c γ S := by
  let _ := Fintype.ofFinite V
  obtain ⟨v⟩ := ‹Nonempty V›
  have hne : (connectedClusters G).Nonempty := ⟨{v}, singleton_mem_connectedClusters G v⟩
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image (connectedClusters G) (mgcscObj c γ) hne
  refine ⟨S, (mem_connectedClusters_iff G S).1 hSmem, fun T hT ↦ ?_⟩
  exact hSmin T ((mem_connectedClusters_iff G T).2 hT)

/-- When `G` is the complete graph `⊤`, `MGCSC` reduces to unconstrained minimization of
`mgcscObj c γ` over all nonempty subsets `S : Finset V` (equivalently maximum-weight clique). -/
theorem isMGCSCOptimal_top_iff [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ)
    (S : Finset V) :
    IsMGCSCOptimal (⊤ : SimpleGraph V) c γ S ↔
      S.Nonempty ∧ ∀ T : Finset V, T.Nonempty → mgcscObj c γ S ≤ mgcscObj c γ T := by
  rw [isMGCSCOptimal_iff, connected_induce_top_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun T ↦ ?_
  rw [connected_induce_top_iff]

end PricingProblem

end Papers.arxiv_2104_05454
