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

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2104_05454.Defs

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Set Partitioning Master Problem, LP Relaxation, Duality, and Column Generation

This module formalizes the integral set partitioning formulation `(MP)` (Section 2.1), the
relaxed restricted master problem `(Relaxed MP)_S` and its dual `(DP)_S` (Section 2.2) using
canonical `LinearProgramming` carriers, strong LP duality, the column-generation optimality
certificate, and the root-node lower bound remark from Section 6.2.

## Main declarations

- `IsMPFeasible`, `mpObj`, `IsMPOptimal`, `partitionToMP`, `mpToPartition`,
  `isOptimalGCCPPartition_iff_isMPOptimal`, `exists_isMPOptimal`: exact correspondence between
  connected partitions and integral `(MP)` solutions.
- `mpIncidenceMatrix`, `mpCostVec`, `IsRelaxedMPFeasible`, `IsRelaxedMPOptimal`, `IsDPFeasible`,
  `IsDPOptimal`: `(Relaxed MP)_S` and `(DP)_S` over `LinearProgramming`.
- `IsRelaxedMPFeasible.le_one`, `relaxedMP_weak_duality`, `exists_isDPFeasible`,
  `exists_isRelaxedMPOptimal_and_isDPOptimal`: upper-bound redundancy, weak duality, unconditional
  dual feasibility, and strong LP duality for `(Relaxed MP)_S`.
- `reducedCost`, `isRelaxedMPOptimal_univ_of_nonneg_reducedCost`,
  `notMem_of_reducedCost_neg`: reduced cost and column-generation optimality certification.
- `rootLowerBound`, `rootLowerBound_le_relaxedMPObj`, `rootLowerBound_le_gccpCost`: root-node
  dual lower bound during column generation (Section 6.2 Remark).

## Source correspondence

- `main.tex` (`arXiv:2104.05454v1`):
  - Section 2.1 (``): `(MP)` and equivalence with GCCP.
  - Section 2.2 (`Relaxed restricted master problem`): `(Relaxed MP)_S`, `(DP)_S`, redundancy
    of `y_S <= 1`, reduced cost `\bar{c}(y_S)`, and optimality termination criterion.
  - Section 6.2 Remark: lower bound
    `LB = \sum_i \gamma^*_i + n \min_{S \in \mathcal{S}} \bar{c}(y_S)`.

## Formalization Notes

None; note in the Section 6.2 Remark that `\min_{S \in \mathcal{S}} \bar{c}(y_S) \le 0` holds
automatically at any optimal dual `\gamma^*` of a feasible `(Relaxed MP)_S`, ensuring validity of
`rootLowerBound` without an explicit `\min(0, \cdot)` clamp.
-/

public section

namespace Papers.arxiv_2104_05454

open Matrix SimpleGraph

section MasterProblem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility predicate for the integral set partitioning master problem `(MP)`: every cluster
variable `y S` is binary (`0` or `1`) and every vertex `i` is covered by clusters whose variables
sum to `1`. -/
def IsMPFeasible (G : SimpleGraph V) (y : connectedClusters G → ℝ) : Prop :=
  (∀ S, y S = 0 ∨ y S = 1) ∧
    ∀ i : V, ∑ S ∈ Finset.univ.filter (fun S : connectedClusters G ↦ i ∈ S.1), y S = 1

/-- Definitional unfolding of `IsMPFeasible`. -/
theorem isMPFeasible_def (G : SimpleGraph V) (y : connectedClusters G → ℝ) :
    IsMPFeasible G y =
      ((∀ S, y S = 0 ∨ y S = 1) ∧
        ∀ i : V, ∑ S ∈ Finset.univ.filter (fun S : connectedClusters G ↦ i ∈ S.1), y S = 1) := by
  rw [IsMPFeasible]

/-- Logical characterization of `IsMPFeasible`. -/
@[simp, grind =]
theorem isMPFeasible_iff (G : SimpleGraph V) (y : connectedClusters G → ℝ) :
    IsMPFeasible G y ↔
      (∀ S, y S = 0 ∨ y S = 1) ∧
        ∀ i : V, ∑ S ∈ Finset.univ.filter (fun S : connectedClusters G ↦ i ∈ S.1), y S = 1 := by
  rw [isMPFeasible_def]

/-- Every coordinate of a feasible `(MP)` vector is `0` or `1`. -/
theorem IsMPFeasible.zero_or_one {G : SimpleGraph V} {y : connectedClusters G → ℝ}
    (hy : IsMPFeasible G y) (S : connectedClusters G) : y S = 0 ∨ y S = 1 :=
  hy.1 S

/-- Every coordinate of a feasible `(MP)` vector is nonnegative. -/
theorem IsMPFeasible.nonneg {G : SimpleGraph V} {y : connectedClusters G → ℝ}
    (hy : IsMPFeasible G y) (S : connectedClusters G) : 0 ≤ y S := by
  rcases hy.zero_or_one S with h | h <;> linarith

/-- Every coordinate of a feasible `(MP)` vector is at most `1`. -/
theorem IsMPFeasible.le_one {G : SimpleGraph V} {y : connectedClusters G → ℝ}
    (hy : IsMPFeasible G y) (S : connectedClusters G) : y S ≤ 1 := by
  rcases hy.zero_or_one S with h | h <;> linarith

/-- For every vertex `i`, the variables of connected clusters containing `i` sum to `1`. -/
theorem IsMPFeasible.sum_eq_one {G : SimpleGraph V} {y : connectedClusters G → ℝ}
    (hy : IsMPFeasible G y) (i : V) :
    ∑ S ∈ Finset.univ.filter (fun S : connectedClusters G ↦ i ∈ S.1), y S = 1 :=
  hy.2 i

/-- Distinct clusters selected (`y S = 1`) in a feasible `(MP)` solution are pairwise disjoint. -/
theorem IsMPFeasible.disjoint_of_eq_one {G : SimpleGraph V} {y : connectedClusters G → ℝ}
    (hy : IsMPFeasible G y) {S T : connectedClusters G} (hS : y S = 1) (hT : y T = 1)
    (hST : S ≠ T) : Disjoint S.1 T.1 := by
  rw [Finset.disjoint_left]
  intro i hiS hiT
  let F : Finset (connectedClusters G) :=
    Finset.univ.filter fun U : connectedClusters G ↦ i ∈ U.1
  have hsub : ({S, T} : Finset (connectedClusters G)) ⊆ F := by
    intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hiS⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hiT⟩
  have hle : ∑ U ∈ ({S, T} : Finset (connectedClusters G)), y U ≤ ∑ U ∈ F, y U :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun U _ _ ↦ hy.nonneg U
  rw [Finset.sum_pair hST, hS, hT, hy.sum_eq_one i] at hle
  linarith

/-- Indicator vector in `(MP)` associated with a partition `P` of `Finset.univ`. -/
noncomputable def partitionToMP (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V))
    (S : connectedClusters G) : ℝ :=
  if S.1 ∈ P.parts then 1 else 0

/-- Definitional unfolding of `partitionToMP`. -/
theorem partitionToMP_def (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V))
    (S : connectedClusters G) :
    partitionToMP G P S = if S.1 ∈ P.parts then 1 else 0 := by
  rw [partitionToMP]

/-- Converting a connected partition `P` to its indicator vector yields a feasible `(MP)`
solution. -/
theorem partitionToMP_isMPFeasible (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V))
    (hP : IsConnectedPartition G P) : IsMPFeasible G (partitionToMP G P) := by
  refine ⟨fun S ↦ ?_, fun i ↦ ?_⟩
  · by_cases hS : S.1 ∈ P.parts
    · right; simp [partitionToMP_def, hS]
    · left; simp [partitionToMP_def, hS]
  · obtain ⟨T, hTparts, hiT⟩ := P.exists_mem (Finset.mem_univ i)
    let T' : connectedClusters G := ⟨T, hP.mem_connectedClusters hTparts⟩
    have hT'mem : T' ∈ Finset.univ.filter (fun S : connectedClusters G ↦ i ∈ S.1) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hiT⟩
    rw [Finset.sum_eq_single T']
    · simp [partitionToMP_def, T', hTparts]
    · intro S hS hne
      have hiS : i ∈ S.1 := (Finset.mem_filter.1 hS).2
      have hnotmem : S.1 ∉ P.parts := by
        intro hSparts
        have hEq : S.1 = T := P.eq_of_mem_parts hSparts hTparts hiS hiT
        exact hne (Subtype.ext hEq)
      simp [partitionToMP_def, hnotmem]
    · intro hnotmem
      exact absurd hT'mem hnotmem

/-- A partition `P` yields a feasible `(MP)` vector if and only if `P` is a connected partition
of `G`. -/
theorem isMPFeasible_partitionToMP_iff (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    IsMPFeasible G (partitionToMP G P) ↔ IsConnectedPartition G P := by
  refine ⟨fun hy ↦ (isConnectedPartition_iff G P).2 fun S hS ↦ ?_,
    partitionToMP_isMPFeasible G P⟩
  obtain ⟨i, hiS⟩ := P.nonempty_of_mem_parts hS
  have hsum := hy.sum_eq_one i
  have hne0 : (∑ T ∈ Finset.univ.filter (fun T : connectedClusters G ↦ i ∈ T.1),
      partitionToMP G P T) ≠ 0 := by
    rw [hsum]
    norm_num
  obtain ⟨T, hTmem, hTne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  have hiT : i ∈ T.1 := (Finset.mem_filter.1 hTmem).2
  have hTparts : T.1 ∈ P.parts := by
    by_contra hnot
    exact hTne (by simp [partitionToMP_def, hnot])
  have hEq : S = T.1 := P.eq_of_mem_parts hS hTparts hiS hiT
  rw [hEq]
  exact (mem_connectedClusters_iff G T.1).1 T.2

/-- Partition of `Finset.univ` reconstructed from a feasible `(MP)` solution `y`. -/
noncomputable def mpToPartition (G : SimpleGraph V) (y : connectedClusters G → ℝ)
    (hy : IsMPFeasible G y) : Finpartition (Finset.univ : Finset V) :=
  have := Classical.decPred fun S : connectedClusters G ↦ y S = 1
  Finpartition.ofExistsUnique
    ((Finset.univ.filter fun S : connectedClusters G ↦ y S = 1).image Subtype.val)
    (fun _ _ ↦ Finset.subset_univ _)
    (fun i _ ↦ by
      have hne0 : (∑ S ∈ Finset.univ.filter (fun S : connectedClusters G ↦ i ∈ S.1), y S) ≠ 0 := by
        rw [hy.sum_eq_one i]
        norm_num
      obtain ⟨S, hSmem, hSne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
      have hiS : i ∈ S.1 := (Finset.mem_filter.1 hSmem).2
      have hyS : y S = 1 := (hy.zero_or_one S).resolve_left hSne
      refine ⟨S.1, ⟨Finset.mem_image.2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyS⟩, rfl⟩,
        hiS⟩, ?_⟩
      rintro T ⟨hTmem, hiT⟩
      obtain ⟨T', hT'mem, rfl⟩ := Finset.mem_image.1 hTmem
      have hyT' : y T' = 1 := (Finset.mem_filter.1 hT'mem).2
      by_contra hne
      have hne' : T' ≠ S := fun h ↦ hne (congrArg Subtype.val h)
      exact Finset.disjoint_left.1 (hy.disjoint_of_eq_one hyT' hyS hne') hiT hiS)
    (by
      intro hempty
      obtain ⟨S, -, hS⟩ := Finset.mem_image.1 hempty
      exact (nonempty_of_mem_connectedClusters S.2).ne_empty hS)

/-- Characterization of the parts of `mpToPartition`. -/
@[simp]
theorem mem_mpToPartition_parts_iff (G : SimpleGraph V) (y : connectedClusters G → ℝ)
    (hy : IsMPFeasible G y) (S : Finset V) :
    S ∈ (mpToPartition G y hy).parts ↔ ∃ hS : S ∈ connectedClusters G, y ⟨S, hS⟩ = 1 := by
  classical
  simp only [mpToPartition, Finpartition.ofExistsUnique_parts, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨T, hyT, rfl⟩
    exact ⟨T.2, hyT⟩
  · rintro ⟨hS, hyS⟩
    exact ⟨⟨S, hS⟩, hyS, rfl⟩

/-- The partition reconstructed by `mpToPartition` is always a connected partition. -/
theorem mpToPartition_isConnectedPartition (G : SimpleGraph V) (y : connectedClusters G → ℝ)
    (hy : IsMPFeasible G y) : IsConnectedPartition G (mpToPartition G y hy) := by
  rw [isConnectedPartition_iff]
  intro S hS
  obtain ⟨hSconn, -⟩ := (mem_mpToPartition_parts_iff G y hy S).1 hS
  exact (mem_connectedClusters_iff G S).1 hSconn

/-- Round-trip identity: `mpToPartition` inverts `partitionToMP` on connected partitions. -/
theorem mpToPartition_partitionToMP (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V))
    (hP : IsConnectedPartition G P) :
    mpToPartition G (partitionToMP G P) (partitionToMP_isMPFeasible G P hP) = P := by
  ext S
  rw [mem_mpToPartition_parts_iff]
  constructor
  · rintro ⟨hSconn, hEq⟩
    by_contra hnot
    have h0 : partitionToMP G P ⟨S, hSconn⟩ = 0 := by simp [partitionToMP_def, hnot]
    linarith
  · intro hS
    refine ⟨hP.mem_connectedClusters hS, ?_⟩
    simp [partitionToMP_def, hS]

/-- Round-trip identity: `partitionToMP` inverts `mpToPartition` on feasible `(MP)` vectors. -/
theorem partitionToMP_mpToPartition (G : SimpleGraph V) (y : connectedClusters G → ℝ)
    (hy : IsMPFeasible G y) : partitionToMP G (mpToPartition G y hy) = y := by
  ext S
  rw [partitionToMP_def]
  by_cases hS : S.1 ∈ (mpToPartition G y hy).parts
  · simp only [hS, ↓reduceIte]
    obtain ⟨hSconn, hyS⟩ := (mem_mpToPartition_parts_iff G y hy S.1).1 hS
    have hEq : (⟨S.1, hSconn⟩ : connectedClusters G) = S := Subtype.ext rfl
    rw [hEq] at hyS
    exact hyS.symm
  · simp only [hS, ↓reduceIte]
    rcases hy.zero_or_one S with h0 | h1
    · exact h0.symm
    · exact absurd ((mem_mpToPartition_parts_iff G y hy S.1).2 ⟨S.2, h1⟩) hS

end MasterProblem

section MPObj

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Objective function of the set partitioning master problem `(MP)`:
`∑ S : connectedClusters G, clusterCost c S.1 * y S`. -/
noncomputable def mpObj (G : SimpleGraph V) (c : V → V → ℝ) (y : connectedClusters G → ℝ) : ℝ :=
  ∑ S : connectedClusters G, clusterCost c S.1 * y S

/-- Definitional unfolding of `mpObj`. -/
theorem mpObj_def (G : SimpleGraph V) (c : V → V → ℝ) (y : connectedClusters G → ℝ) :
    mpObj G c y = ∑ S : connectedClusters G, clusterCost c S.1 * y S := by
  rw [mpObj]

end MPObj

section MPOptimality

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Optimality predicate for an integral solution `y` of the set partitioning master problem
`(MP)`. -/
def IsMPOptimal (G : SimpleGraph V) (c : V → V → ℝ) (y : connectedClusters G → ℝ) : Prop :=
  IsMPFeasible G y ∧ ∀ y', IsMPFeasible G y' → mpObj G c y ≤ mpObj G c y'

/-- Definitional unfolding of `IsMPOptimal`. -/
theorem isMPOptimal_def (G : SimpleGraph V) (c : V → V → ℝ) (y : connectedClusters G → ℝ) :
    IsMPOptimal G c y =
      (IsMPFeasible G y ∧ ∀ y', IsMPFeasible G y' → mpObj G c y ≤ mpObj G c y') := by
  rw [IsMPOptimal]

/-- Logical characterization of `IsMPOptimal`. -/
@[simp, grind =]
theorem isMPOptimal_iff (G : SimpleGraph V) (c : V → V → ℝ) (y : connectedClusters G → ℝ) :
    IsMPOptimal G c y ↔
      IsMPFeasible G y ∧ ∀ y', IsMPFeasible G y' → mpObj G c y ≤ mpObj G c y' := by
  rw [isMPOptimal_def]

/-- The `(MP)` objective of `partitionToMP G P` equals `gccpCost c P` for any connected partition
`P`. -/
theorem mpObj_partitionToMP (G : SimpleGraph V) (c : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) (hP : IsConnectedPartition G P) :
    mpObj G c (partitionToMP G P) = gccpCost c P := by
  rw [mpObj_def, gccpCost_def]
  have h1 : (∑ S : connectedClusters G, clusterCost c S.1 * partitionToMP G P S) =
      ∑ S ∈ Finset.univ.filter (fun S : connectedClusters G ↦ S.1 ∈ P.parts),
        clusterCost c S.1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : S.1 ∈ P.parts
    · simp [partitionToMP_def, hS]
    · simp [partitionToMP_def, hS]
  rw [h1]
  refine Finset.sum_bij (fun S _ ↦ S.1) (fun S hS ↦ (Finset.mem_filter.1 hS).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun T hT ↦ ?_) (fun _ _ ↦ rfl)
  exact ⟨⟨T, hP.mem_connectedClusters hT⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩, rfl⟩

/-- The GCCP cost of `mpToPartition G y hy` equals the `(MP)` objective of `y`. -/
theorem gccpCost_mpToPartition (G : SimpleGraph V) (c : V → V → ℝ)
    (y : connectedClusters G → ℝ) (hy : IsMPFeasible G y) :
    gccpCost c (mpToPartition G y hy) = mpObj G c y := by
  have hconn := mpToPartition_isConnectedPartition G y hy
  have h := mpObj_partitionToMP G c (mpToPartition G y hy) hconn
  rw [partitionToMP_mpToPartition G y hy] at h
  exact h.symm

/-- Exact equivalence between GCCP partition optimality and integral `(MP)` optimality. -/
theorem isOptimalGCCPPartition_iff_isMPOptimal (G : SimpleGraph V) (c : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    IsOptimalGCCPPartition G c P ↔ IsMPOptimal G c (partitionToMP G P) := by
  rw [isOptimalGCCPPartition_iff, isMPOptimal_iff]
  constructor
  · rintro ⟨hP, hmin⟩
    refine ⟨partitionToMP_isMPFeasible G P hP, fun y' hy' ↦ ?_⟩
    rw [mpObj_partitionToMP G c P hP, ← gccpCost_mpToPartition G c y' hy']
    exact hmin (mpToPartition G y' hy') (mpToPartition_isConnectedPartition G y' hy')
  · rintro ⟨hy, hmin⟩
    have hP : IsConnectedPartition G P := (isMPFeasible_partitionToMP_iff G P).1 hy
    refine ⟨hP, fun Q hQ ↦ ?_⟩
    rw [← mpObj_partitionToMP G c P hP, ← mpObj_partitionToMP G c Q hQ]
    exact hmin (partitionToMP G Q) (partitionToMP_isMPFeasible G Q hQ)

/-- Every finite `(MP)` instance `(G, c)` admits an optimal integral solution. -/
theorem exists_isMPOptimal (G : SimpleGraph V) (c : V → V → ℝ) :
    ∃ y : connectedClusters G → ℝ, IsMPOptimal G c y := by
  obtain ⟨P, hP⟩ := exists_isOptimalGCCPPartition G c
  exact ⟨partitionToMP G P, (isOptimalGCCPPartition_iff_isMPOptimal G c P).1 hP⟩

end MPOptimality

section RelaxedMasterCost

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Cluster cost vector `c_S` restricted to `Sset : Finset (connectedClusters G)`. -/
def mpCostVec {G : SimpleGraph V} (c : V → V → ℝ) (Sset : Finset (connectedClusters G)) :
    Sset → ℝ :=
  fun S ↦ clusterCost c S.1.1

/-- Definitional entry formula for `mpCostVec`. -/
@[simp]
theorem mpCostVec_apply {G : SimpleGraph V} (c : V → V → ℝ)
    (Sset : Finset (connectedClusters G)) (S : Sset) :
    mpCostVec c Sset S = clusterCost c S.1.1 := by
  rw [mpCostVec]

/-- Objective function of `(Relaxed MP)_S`: `∑ S : Sset, clusterCost c S.1.1 * y S`. -/
def relaxedMPObj {G : SimpleGraph V} (c : V → V → ℝ) (Sset : Finset (connectedClusters G))
    (y : Sset → ℝ) : ℝ :=
  ∑ S : Sset, clusterCost c S.1.1 * y S

/-- `relaxedMPObj` equals `mpCostVec c Sset ⬝ᵥ y`. -/
theorem relaxedMPObj_eq_dotProduct {G : SimpleGraph V} (c : V → V → ℝ)
    (Sset : Finset (connectedClusters G)) (y : Sset → ℝ) :
    relaxedMPObj c Sset y = mpCostVec c Sset ⬝ᵥ y := by
  simp [relaxedMPObj, dotProduct]

end RelaxedMasterCost

section ReducedCostDef

variable {V : Type*} [LinearOrder V]

/-- Reduced cost `\bar{c}(y_S) = c_S - \sum_{i \in S} \gamma_i` of cluster `S` at dual `γ`. -/
def reducedCost (c : V → V → ℝ) (γ : V → ℝ) (S : Finset V) : ℝ :=
  clusterCost c S - ∑ i ∈ S, γ i

/-- Definitional unfolding of `reducedCost`. -/
theorem reducedCost_def (c : V → V → ℝ) (γ : V → ℝ) (S : Finset V) :
    reducedCost c γ S = clusterCost c S - ∑ i ∈ S, γ i := by
  rw [reducedCost]

/-- `reducedCost c γ S` coincides with the `MGCSC` objective `mgcscObj c γ S`. -/
theorem reducedCost_eq_mgcscObj (c : V → V → ℝ) (γ : V → ℝ) (S : Finset V) :
    reducedCost c γ S = mgcscObj c γ S := by
  rw [reducedCost_def, mgcscObj_def]

end ReducedCostDef

section RelaxedMasterAndDuality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Incidence matrix `A_{i, S}` (`1` if `i ∈ S`, `0` otherwise) for a restricted cluster pool
`Sset : Finset (connectedClusters G)`. -/
noncomputable def mpIncidenceMatrix (G : SimpleGraph V) (Sset : Finset (connectedClusters G)) :
    Matrix V Sset ℝ :=
  Matrix.of fun i S ↦ if i ∈ S.1.1 then 1 else 0

/-- Definitional entry formula for `mpIncidenceMatrix`. -/
@[simp]
theorem mpIncidenceMatrix_apply (G : SimpleGraph V) (Sset : Finset (connectedClusters G))
    (i : V) (S : Sset) :
    mpIncidenceMatrix G Sset i S = if i ∈ S.1.1 then 1 else 0 := by
  rw [mpIncidenceMatrix, Matrix.of_apply]

/-- Feasibility predicate for the relaxed restricted master problem `(Relaxed MP)_S`, expressed
via `LinearProgramming.IsPrimalFeasible`. -/
def IsRelaxedMPFeasible (G : SimpleGraph V) (Sset : Finset (connectedClusters G))
    (y : Sset → ℝ) : Prop :=
  LinearProgramming.IsPrimalFeasible (mpIncidenceMatrix G Sset) (fun _ ↦ 1) y

/-- Definitional unfolding of `IsRelaxedMPFeasible`. -/
theorem isRelaxedMPFeasible_def (G : SimpleGraph V) (Sset : Finset (connectedClusters G))
    (y : Sset → ℝ) :
    IsRelaxedMPFeasible G Sset y =
      LinearProgramming.IsPrimalFeasible (mpIncidenceMatrix G Sset) (fun _ ↦ 1) y := by
  rw [IsRelaxedMPFeasible]

/-- Explicit summation characterization of `IsRelaxedMPFeasible`. -/
@[simp, grind =]
theorem isRelaxedMPFeasible_iff (G : SimpleGraph V) (Sset : Finset (connectedClusters G))
    (y : Sset → ℝ) :
    IsRelaxedMPFeasible G Sset y ↔
      (∀ i : V, ∑ S : Sset with i ∈ S.1.1, y S = 1) ∧ ∀ S : Sset, 0 ≤ y S := by
  rw [isRelaxedMPFeasible_def, LinearProgramming.isPrimalFeasible_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i
    have hi := congrFun h i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_filter] using hi
  · intro h
    ext i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_filter] using h i

/-- Every variable `y S` in a feasible `(Relaxed MP)_S` solution automatically satisfies `y S ≤ 1`
(justifying omitting explicit upper bounds `y_S ≤ 1`). -/
theorem IsRelaxedMPFeasible.le_one {G : SimpleGraph V} {Sset : Finset (connectedClusters G)}
    {y : Sset → ℝ} (hy : IsRelaxedMPFeasible G Sset y) (S : Sset) : y S ≤ 1 := by
  have hy' := (isRelaxedMPFeasible_iff G Sset y).1 hy
  obtain ⟨i, hi⟩ := nonempty_of_mem_connectedClusters S.1.2
  have hle : y S ≤ ∑ T : Sset with i ∈ T.1.1, y T :=
    Finset.single_le_sum (fun T _ ↦ hy'.2 T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  linarith [hy'.1 i]

/-- Optimality predicate for `(Relaxed MP)_S`, expressed via `LinearProgramming.IsPrimalOptimal`. -/
def IsRelaxedMPOptimal [LinearOrder V] (G : SimpleGraph V) (Sset : Finset (connectedClusters G))
    (c : V → V → ℝ) (y : Sset → ℝ) : Prop :=
  LinearProgramming.IsPrimalOptimal (mpIncidenceMatrix G Sset) (fun _ ↦ 1) (mpCostVec c Sset) y

/-- Logical characterization of `IsRelaxedMPOptimal`. -/
@[simp, grind =]
theorem isRelaxedMPOptimal_iff [LinearOrder V] (G : SimpleGraph V)
    (Sset : Finset (connectedClusters G)) (c : V → V → ℝ) (y : Sset → ℝ) :
    IsRelaxedMPOptimal G Sset c y ↔
      IsRelaxedMPFeasible G Sset y ∧
        ∀ y', IsRelaxedMPFeasible G Sset y' → relaxedMPObj c Sset y ≤ relaxedMPObj c Sset y' := by
  rw [IsRelaxedMPOptimal, LinearProgramming.isPrimalOptimal_iff, isRelaxedMPFeasible_def]
  refine and_congr_right fun _ ↦ forall_congr' fun y' ↦ imp_congr_right fun _ ↦ ?_
  rw [relaxedMPObj_eq_dotProduct, relaxedMPObj_eq_dotProduct]

/-- Feasibility predicate for the dual `(DP)_S`, via `LinearProgramming.IsDualFeasible`. -/
def IsDPFeasible [LinearOrder V] (G : SimpleGraph V) (Sset : Finset (connectedClusters G))
    (c : V → V → ℝ) (γ : V → ℝ) : Prop :=
  LinearProgramming.IsDualFeasible (mpIncidenceMatrix G Sset) (mpCostVec c Sset) γ

/-- Explicit summation characterization of `IsDPFeasible`. -/
@[simp, grind =]
theorem isDPFeasible_iff [LinearOrder V] (G : SimpleGraph V) (Sset : Finset (connectedClusters G))
    (c : V → V → ℝ) (γ : V → ℝ) :
    IsDPFeasible G Sset c γ ↔ ∀ S : Sset, ∑ i ∈ S.1.1, γ i ≤ clusterCost c S.1.1 := by
  rw [IsDPFeasible, LinearProgramming.isDualFeasible_iff]
  refine forall_congr' fun S ↦ ?_
  have hEq : ((mpIncidenceMatrix G Sset)ᵀ *ᵥ γ) S = ∑ i ∈ S.1.1, γ i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mpIncidenceMatrix_apply,
      ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [hEq, mpCostVec_apply]

/-- Optimality predicate for `(DP)_S`, via `LinearProgramming.IsDualOptimal`. -/
def IsDPOptimal [LinearOrder V] (G : SimpleGraph V) (Sset : Finset (connectedClusters G))
    (c : V → V → ℝ) (γ : V → ℝ) : Prop :=
  LinearProgramming.IsDualOptimal (mpIncidenceMatrix G Sset) (fun _ ↦ 1) (mpCostVec c Sset) γ

/-- Logical characterization of `IsDPOptimal`. -/
@[simp, grind =]
theorem isDPOptimal_iff [LinearOrder V] (G : SimpleGraph V) (Sset : Finset (connectedClusters G))
    (c : V → V → ℝ) (γ : V → ℝ) :
    IsDPOptimal G Sset c γ ↔
      IsDPFeasible G Sset c γ ∧ ∀ γ', IsDPFeasible G Sset c γ' → ∑ i : V, γ' i ≤ ∑ i : V, γ i := by
  rw [IsDPOptimal, LinearProgramming.isDualOptimal_iff, IsDPFeasible]
  refine and_congr_right fun _ ↦ forall_congr' fun γ' ↦ imp_congr_right fun _ ↦ ?_
  simp [dotProduct]

/-- **Weak LP duality** between `(DP)_S` and `(Relaxed MP)_S`. -/
theorem relaxedMP_weak_duality [LinearOrder V] {G : SimpleGraph V}
    {Sset : Finset (connectedClusters G)} {c : V → V → ℝ} {y : Sset → ℝ} {γ : V → ℝ}
    (hy : IsRelaxedMPFeasible G Sset y) (hγ : IsDPFeasible G Sset c γ) :
    ∑ i : V, γ i ≤ relaxedMPObj c Sset y := by
  have h := LinearProgramming.weak_duality hy hγ
  simpa [relaxedMPObj_eq_dotProduct, dotProduct] using h

/-- `(DP)_S` is always dual feasible for any cluster pool `Sset`. -/
theorem exists_isDPFeasible [LinearOrder V] (G : SimpleGraph V)
    (Sset : Finset (connectedClusters G)) (c : V → V → ℝ) :
    ∃ γ : V → ℝ, IsDPFeasible G Sset c γ := by
  let M : ℝ := ∑ S : Sset, |clusterCost c S.1.1|
  refine ⟨fun _ ↦ -M, (isDPFeasible_iff G Sset c _).2 fun S ↦ ?_⟩
  have hM : 0 ≤ M := Finset.sum_nonneg fun T _ ↦ abs_nonneg _
  obtain ⟨i₀, hi₀⟩ := nonempty_of_mem_connectedClusters S.1.2
  have hsum : ∑ _i ∈ S.1.1, (-M) ≤ -M := by
    have hle : M ≤ (S.1.1.card : ℝ) * M := by
      have hcard : (1 : ℝ) ≤ (S.1.1.card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 ⟨i₀, hi₀⟩
      nlinarith
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg]
    linarith
  have hcost : -M ≤ clusterCost c S.1.1 := by
    have h1 : |clusterCost c S.1.1| ≤ M :=
      Finset.single_le_sum (f := fun T : Sset ↦ |clusterCost c T.1.1|)
        (fun T _ ↦ abs_nonneg _) (Finset.mem_univ S)
    linarith [neg_abs_le (clusterCost c S.1.1)]
  exact hsum.trans hcost

/-- If `Sset` contains all singleton clusters `{v}`, then `(Relaxed MP)_S` is primal feasible. -/
theorem singletonPool_isRelaxedMPFeasible (G : SimpleGraph V) {Sset : Finset (connectedClusters G)}
    (hsingle : ∀ v : V, (⟨{v}, singleton_mem_connectedClusters G v⟩ : connectedClusters G) ∈ Sset) :
    ∃ y : Sset → ℝ, IsRelaxedMPFeasible G Sset y := by
  classical
  refine ⟨fun S ↦ if S.1.1.card = 1 then 1 else 0, (isRelaxedMPFeasible_iff G Sset _).2 ⟨?_, ?_⟩⟩
  · intro i
    let s : Sset := ⟨⟨{i}, singleton_mem_connectedClusters G i⟩, hsingle i⟩
    have hs : s ∈ Finset.univ.filter fun S : Sset ↦ i ∈ S.1.1 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩
    rw [Finset.sum_eq_single s]
    · simp [s]
    · intro T hT hne
      have hiT : i ∈ T.1.1 := (Finset.mem_filter.1 hT).2
      have hcard : T.1.1.card ≠ 1 := by
        intro hc
        obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc
        have hxi : x = i := by
          rw [hx, Finset.mem_singleton] at hiT
          exact hiT.symm
        subst hxi
        exact hne (Subtype.ext (Subtype.ext hx))
      simp [hcard]
    · intro hnot; exact absurd hs hnot
  · intro S
    split_ifs <;> norm_num

/-- **Strong LP duality** for `(Relaxed MP)_S` and `(DP)_S`: whenever `(Relaxed MP)_S` is primal
feasible, both `(Relaxed MP)_S` and `(DP)_S` attain optimal solutions with equal objective values.
-/
theorem exists_isRelaxedMPOptimal_and_isDPOptimal [LinearOrder V] (G : SimpleGraph V)
    (Sset : Finset (connectedClusters G)) (c : V → V → ℝ)
    (hfeas : ∃ y : Sset → ℝ, IsRelaxedMPFeasible G Sset y) :
    ∃ (y : Sset → ℝ) (γ : V → ℝ),
      IsRelaxedMPOptimal G Sset c y ∧ IsDPOptimal G Sset c γ ∧
        relaxedMPObj c Sset y = ∑ i : V, γ i := by
  obtain ⟨y, γ, hy, hγ, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
      hfeas (exists_isDPFeasible G Sset c)
  refine ⟨y, γ, hy, hγ, ?_⟩
  rw [relaxedMPObj_eq_dotProduct, hEq]
  simp [dotProduct]

/-- `reducedCost` matches `LinearProgramming.dualSlack` on `(mpIncidenceMatrix, mpCostVec)`. -/
theorem dualSlack_eq_reducedCost [LinearOrder V] (G : SimpleGraph V)
    (Sset : Finset (connectedClusters G)) (c : V → V → ℝ) (γ : V → ℝ) (S : Sset) :
    LinearProgramming.dualSlack (mpIncidenceMatrix G Sset) (mpCostVec c Sset) γ S =
      reducedCost c γ S.1.1 := by
  rw [LinearProgramming.dualSlack_apply, reducedCost_def, mpCostVec_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mpIncidenceMatrix_apply,
    ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- Any cluster `S` with strictly negative reduced cost cannot belong to a dual-feasible pool
`Sset`. -/
theorem notMem_of_reducedCost_neg [LinearOrder V] {G : SimpleGraph V}
    {Sset : Finset (connectedClusters G)} {c : V → V → ℝ} {γ : V → ℝ}
    (hγ : IsDPFeasible G Sset c γ) {S : connectedClusters G} (hneg : reducedCost c γ S.1 < 0) :
    S ∉ Sset := by
  intro hmem
  have hle := (isDPFeasible_iff G Sset c γ).1 hγ ⟨S, hmem⟩
  rw [reducedCost_def] at hneg
  linarith

/-- Extending a restricted `(Relaxed MP)_S` vector `y` by `0` to the full cluster set
`Finset.univ`. -/
noncomputable def extendMP (G : SimpleGraph V) (Sset : Finset (connectedClusters G))
    (y : Sset → ℝ) (S : ↥(Finset.univ : Finset (connectedClusters G))) : ℝ :=
  by classical exact if h : S.1 ∈ Sset then y ⟨S.1, h⟩ else 0

private lemma sum_extendMP_univ (G : SimpleGraph V) (Sset : Finset (connectedClusters G))
    (y : Sset → ℝ) (w : connectedClusters G → ℝ) :
    (∑ S : ↥(Finset.univ : Finset (connectedClusters G)), w S.1 * extendMP G Sset y S) =
      ∑ S : Sset, w S.1 * y S := by
  classical
  have hsub : (∑ S : ↥(Finset.univ : Finset (connectedClusters G)),
      w S.1 * extendMP G Sset y S) =
      ∑ S ∈ Finset.univ.filter (fun S : ↥(Finset.univ : Finset (connectedClusters G)) ↦
        S.1 ∈ Sset), w S.1 * extendMP G Sset y S := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : S.1 ∈ Sset
    · simp [hS]
    · simp [extendMP, hS]
  rw [hsub]
  refine Finset.sum_bij (fun S hS ↦ ⟨S.1, (Finset.mem_filter.1 hS).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a b _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Sset → connectedClusters G) h))
    (fun b _ ↦ ⟨⟨b.1, Finset.mem_univ _⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun a ha ↦ by
      have haS : a.1 ∈ Sset := (Finset.mem_filter.1 ha).2
      simp [extendMP, haS])

/-- **Column generation optimality criterion** (Section 2.2): if `y*` is feasible for
`(Relaxed MP)_S`, `γ*` achieves equal objective `∑ i, γ* i = relaxedMPObj c Sset y*`, and all
clusters `S ∈ connectedClusters G` have nonnegative reduced cost `0 ≤ reducedCost c γ* S`, then
extending `y*` by `0` solves the full relaxed master problem `(Relaxed MP)_univ`. -/
theorem isRelaxedMPOptimal_univ_of_nonneg_reducedCost [LinearOrder V] {G : SimpleGraph V}
    {Sset : Finset (connectedClusters G)} {c : V → V → ℝ}
    {y : Sset → ℝ} {γ : V → ℝ}
    (hy : IsRelaxedMPFeasible G Sset y) (hEq : ∑ i : V, γ i = relaxedMPObj c Sset y)
    (hrc : ∀ S ∈ connectedClusters G, 0 ≤ reducedCost c γ S) :
    IsRelaxedMPOptimal G Finset.univ c (extendMP G Sset y) := by
  classical
  have hy_univ : IsRelaxedMPFeasible G Finset.univ (extendMP G Sset y) := by
    rw [isRelaxedMPFeasible_iff]
    have hy' := (isRelaxedMPFeasible_iff G Sset y).1 hy
    refine ⟨fun i ↦ ?_, fun S ↦ ?_⟩
    · have hbij := sum_extendMP_univ G Sset y (fun S ↦ if i ∈ S.1 then 1 else 0)
      simp only [ite_mul, one_mul, zero_mul] at hbij
      rw [Finset.sum_filter, hbij, ← Finset.sum_filter, hy'.1 i]
    · dsimp [extendMP]
      split_ifs
      · exact hy'.2 _
      · exact le_rfl
  have hγ_univ : IsDPFeasible G Finset.univ c γ := by
    rw [isDPFeasible_iff]
    intro S
    have h0 := hrc S.1.1 S.1.2
    rw [reducedCost_def] at h0
    linarith
  have hobj_eq : relaxedMPObj c Finset.univ (extendMP G Sset y) = ∑ i : V, γ i := by
    rw [hEq, relaxedMPObj, relaxedMPObj]
    exact sum_extendMP_univ G Sset y (fun S ↦ clusterCost c S.1)
  rw [isRelaxedMPOptimal_iff]
  refine ⟨hy_univ, fun y' hy' ↦ ?_⟩
  rw [hobj_eq]
  exact relaxedMP_weak_duality hy' hγ_univ

/-- Embedding an integral `(MP)` solution `y` into `(Relaxed MP)_univ`. -/
theorem isRelaxedMPFeasible_univ_of_isMPFeasible {G : SimpleGraph V}
    {y : connectedClusters G → ℝ} (hy : IsMPFeasible G y) :
    IsRelaxedMPFeasible G Finset.univ (fun S ↦ y S.1) := by
  rw [isRelaxedMPFeasible_iff]
  refine ⟨fun i ↦ ?_, fun S ↦ hy.nonneg S.1⟩
  have hbij : (∑ S : ↥(Finset.univ : Finset (connectedClusters G)) with i ∈ S.1.1, y S.1) =
      ∑ S ∈ Finset.univ.filter (fun S : connectedClusters G ↦ i ∈ S.1), y S := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_bij (fun S _ ↦ S.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun b _ ↦ ⟨⟨b, Finset.mem_univ _⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, hy.sum_eq_one i]

/-- Any `(Relaxed MP)_univ`-optimal solution provides a valid lower bound on every connected
partition's `gccpCost`. -/
theorem relaxedMPObj_le_gccpCost_of_isRelaxedMPOptimal [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {y : ↥(Finset.univ : Finset (connectedClusters G)) → ℝ}
    (hy : IsRelaxedMPOptimal G Finset.univ c y)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsConnectedPartition G P) :
    relaxedMPObj c Finset.univ y ≤ gccpCost c P := by
  have hfeas := isRelaxedMPFeasible_univ_of_isMPFeasible (partitionToMP_isMPFeasible G P hP)
  have hle := ((isRelaxedMPOptimal_iff G Finset.univ c y).1 hy).2 _ hfeas
  refine hle.trans_eq ?_
  rw [← mpObj_partitionToMP G c P hP, mpObj_def, relaxedMPObj]
  exact Finset.sum_bij (fun S _ ↦ S.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun b _ ↦ ⟨⟨b, Finset.mem_univ _⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Lower bound `LB = ∑ i, γ i + n * min_{S ∈ connectedClusters G} reducedCost c γ S` from the
Section 6.2 Remark. -/
noncomputable def rootLowerBound [LinearOrder V] [Nonempty V] (G : SimpleGraph V) (c : V → V → ℝ)
    (γ : V → ℝ) : ℝ :=
  (∑ i : V, γ i) +
    (Fintype.card V : ℝ) * (connectedClusters G).inf' (connectedClusters_nonempty G)
      (reducedCost c γ)

/-- At an optimal dual solution `γ` of a primal-feasible `(Relaxed MP)_S`, some cluster in `Sset`
has zero reduced cost, so the minimum reduced cost over `connectedClusters G` is nonpositive. -/
theorem inf'_reducedCost_nonpos_of_optimal [LinearOrder V] [Nonempty V] {G : SimpleGraph V}
    {Sset : Finset (connectedClusters G)} {c : V → V → ℝ} {y : Sset → ℝ} {γ : V → ℝ}
    (hy : IsRelaxedMPOptimal G Sset c y) (hγ : IsDPOptimal G Sset c γ)
    (hEq : relaxedMPObj c Sset y = ∑ i : V, γ i) :
    (connectedClusters G).inf' (connectedClusters_nonempty G) (reducedCost c γ) ≤ 0 := by
  have hcs := (LinearProgramming.complementary_slackness_iff hy.1 hγ.1).1 (by
    rw [← relaxedMPObj_eq_dotProduct, hEq]; simp [dotProduct])
  obtain ⟨v⟩ := ‹Nonempty V›
  have hy_feas := (isRelaxedMPFeasible_iff G Sset y).1 hy.1
  have hne0 : (∑ S : Sset with v ∈ S.1.1, y S) ≠ 0 := by
    rw [hy_feas.1 v]
    norm_num
  obtain ⟨S, _, hSne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  have hzero :
      LinearProgramming.dualSlack (mpIncidenceMatrix G Sset) (mpCostVec c Sset) γ S = 0 := by
    rcases mul_eq_zero.1 (hcs S) with h | h
    · exact h
    · exact absurd h hSne
  rw [dualSlack_eq_reducedCost] at hzero
  exact (Finset.inf'_le (reducedCost c γ) S.1.2).trans_eq hzero

private lemma sum_mul_filter_eq_sum_cluster {G : SimpleGraph V}
    (y : ↥(Finset.univ : Finset (connectedClusters G)) → ℝ) (g : V → ℝ) :
    (∑ i : V, g i * ∑ S : ↥(Finset.univ : Finset (connectedClusters G)) with i ∈ S.1.1, y S) =
      ∑ S : ↥(Finset.univ : Finset (connectedClusters G)), (∑ i ∈ S.1.1, g i) * y S := by
  calc
    ∑ i : V, g i * ∑ S : ↥(Finset.univ : Finset (connectedClusters G)) with i ∈ S.1.1, y S =
        ∑ i : V, ∑ S : ↥(Finset.univ : Finset (connectedClusters G)),
          if i ∈ S.1.1 then g i * y S else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
    _ = ∑ S : ↥(Finset.univ : Finset (connectedClusters G)),
        ∑ i : V, if i ∈ S.1.1 then g i * y S else 0 := Finset.sum_comm
    _ = ∑ S : ↥(Finset.univ : Finset (connectedClusters G)), (∑ i ∈ S.1.1, g i) * y S := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp

/-- **Root-node lower bound (Section 6.2 Remark)**: whenever the minimum reduced cost is
nonpositive, `rootLowerBound G c γ` bounds every `(Relaxed MP)_univ`-feasible objective from below.
-/
theorem rootLowerBound_le_relaxedMPObj [LinearOrder V] [Nonempty V] {G : SimpleGraph V}
    {c : V → V → ℝ} {γ : V → ℝ}
    (hmin : (connectedClusters G).inf' (connectedClusters_nonempty G) (reducedCost c γ) ≤ 0)
    {y : ↥(Finset.univ : Finset (connectedClusters G)) → ℝ}
    (hy : IsRelaxedMPFeasible G Finset.univ y) :
    rootLowerBound G c γ ≤ relaxedMPObj c Finset.univ y := by
  let m : ℝ := (connectedClusters G).inf' (connectedClusters_nonempty G) (reducedCost c γ)
  have hy' := (isRelaxedMPFeasible_iff G Finset.univ y).1 hy
  have hdiff : relaxedMPObj c Finset.univ y - ∑ i : V, γ i =
      ∑ S : ↥(Finset.univ : Finset (connectedClusters G)), reducedCost c γ S.1.1 * y S := by
    have hgamma : ∑ i : V, γ i =
        ∑ S : ↥(Finset.univ : Finset (connectedClusters G)), (∑ i ∈ S.1.1, γ i) * y S := by
      rw [← sum_mul_filter_eq_sum_cluster y γ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hy'.1 i, mul_one]
    rw [relaxedMPObj, hgamma, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [reducedCost_def]
    ring
  have hsum_y_le : (∑ S : ↥(Finset.univ : Finset (connectedClusters G)), y S) ≤
      (Fintype.card V : ℝ) := by
    have hcard : ∀ S : ↥(Finset.univ : Finset (connectedClusters G)),
        y S ≤ (S.1.1.card : ℝ) * y S := fun S ↦ by
      have h1 : (1 : ℝ) ≤ (S.1.1.card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 (nonempty_of_mem_connectedClusters S.1.2)
      nlinarith [hy'.2 S]
    have hsum_card : (∑ S : ↥(Finset.univ : Finset (connectedClusters G)),
        (S.1.1.card : ℝ) * y S) = (Fintype.card V : ℝ) := by
      have h1 := sum_mul_filter_eq_sum_cluster y (fun _ ↦ 1)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h1
      rw [← h1, Finset.sum_congr rfl fun i _ ↦ hy'.1 i]
      simp
    exact (Finset.sum_le_sum fun S _ ↦ hcard S).trans_eq hsum_card
  have hbound : (Fintype.card V : ℝ) * m ≤
      ∑ S : ↥(Finset.univ : Finset (connectedClusters G)), reducedCost c γ S.1.1 * y S := by
    have h1 : (Fintype.card V : ℝ) * m ≤
        m * ∑ S : ↥(Finset.univ : Finset (connectedClusters G)), y S := by
      nlinarith
    have h2 : m * ∑ S : ↥(Finset.univ : Finset (connectedClusters G)), y S ≤
        ∑ S : ↥(Finset.univ : Finset (connectedClusters G)), reducedCost c γ S.1.1 * y S := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      have hmS : m ≤ reducedCost c γ S.1.1 := Finset.inf'_le (reducedCost c γ) S.1.2
      exact mul_le_mul_of_nonneg_right hmS (hy'.2 S)
    exact h1.trans h2
  rw [rootLowerBound]
  change (∑ i : V, γ i) + (Fintype.card V : ℝ) * m ≤ relaxedMPObj c Finset.univ y
  linarith [hdiff, hbound]

/-- `rootLowerBound G c γ` bounds the GCCP cost of every connected partition from below. -/
theorem rootLowerBound_le_gccpCost [LinearOrder V] [Nonempty V] {G : SimpleGraph V}
    {c : V → V → ℝ} {γ : V → ℝ}
    (hmin : (connectedClusters G).inf' (connectedClusters_nonempty G) (reducedCost c γ) ≤ 0)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsConnectedPartition G P) :
    rootLowerBound G c γ ≤ gccpCost c P := by
  have hfeas := isRelaxedMPFeasible_univ_of_isMPFeasible (partitionToMP_isMPFeasible G P hP)
  have hle := rootLowerBound_le_relaxedMPObj hmin hfeas
  refine hle.trans_eq ?_
  rw [← mpObj_partitionToMP G c P hP, mpObj_def, relaxedMPObj]
  exact Finset.sum_bij (fun S _ ↦ S.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun b _ ↦ ⟨⟨b, Finset.mem_univ _⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

end RelaxedMasterAndDuality

end Papers.arxiv_2104_05454
