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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2104_05454.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Random Shrink Heuristic, Cost Invariants, and Initialization

Formalization of `SHRINK` (`Algorithm 3`), the greedy descent loop of `Random Shrink`
(`Algorithm 4`), and `(MP)` column initialization (`Section 5.1`, ``) inside
`namespace Papers.arxiv_2104_05454`.

## Main declarations

- `ShrinkGraph`, `initShrinkGCCP`, `initShrinkMGCSC`, `shrinkGCCPObj`, `shrinkMGCSCObj`,
  `IsGCCPConsistent`, `IsMGCSCConsistent`: contraction graph `G^h = ⟨V^h, E^h, c^h, π^h⟩`.
- `mergeParts`, `card_mergeParts`, `mergeParts_isConnectedPartition`: partition part merging.
- `shrinkStepOrig`, `shrinkStepOrig_fin3_counterexample`: literal Step 4 of Algorithm 3 and
  its `Fin 3` counterexample.
- `shrinkStep`, `shrinkStep_isConnectedPartition`, `shrinkStep_isGCCPConsistent`,
  `shrinkStep_gccpCost`, `shrinkStep_isMGCSCConsistent`,
  `le_shrinkMGCSCObj_shrinkStep_of_isMGCSCOptimal`: repaired contraction invariants.
- `adjacentPairs`, `greedyOneStep`, `greedyShrink`: greedy descent loop, `≤ Fintype.card V`
  termination, monotone `gccpCost` descent, local optimality, and valid `(MP)` columns.

## Source correspondence

- `main.tex` (`arXiv:2104.05454v1`):
  - Section 4.1 (``), Algorithm 3 (``) and Algorithm 4
    (``): contraction subroutine `SHRINK` and greedy descent phase of
    `Random Shrink`.
  - Section 5.1 (``): valid `(MP)` starting columns from contraction local optima.

## Formalization Notes

Algorithm 3 (``) Step 4 omits `+ \pi^h_j` (`\pi^{h+1}_i \gets \pi^h_i +
c^h_{ij}`), breaking `∑ K, π_K = gccpCost c P` at Step 2 (`shrinkStepOrig_fin3_counterexample`);
`shrinkStep` repairs Step 4 and restricts Step 6 edge updates to `K ≠ A ∪ B`.
-/

public section

namespace Papers.arxiv_2104_05454

open SimpleGraph

section ShrinkCarrier

/-- Contraction graph `G^h = ⟨V^h, E^h, c^h, π^h⟩` for `SHRINK` (Section 4.1). -/
@[ext] structure ShrinkGraph (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Current active vertex partition `V^h` of `Finset.univ`. -/
  partition : Finpartition (Finset.univ : Finset V)
  /-- Active cluster cost `π^h_K` assigned to each part `K`. -/
  nodeCost : Finset V → ℝ
  /-- Active inter-cluster shrinking cost `c^h_{XY}` between parts `X` and `Y`. -/
  edgeCost : Finset V → Finset V → ℝ

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every partition of `Finset.univ` on a nonempty finite type has at least one part. -/
theorem parts_nonempty [Nonempty V] (P : Finpartition (Finset.univ : Finset V)) :
    P.parts.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨K, hK, -⟩ := P.exists_mem (Finset.mem_univ v); exact ⟨K, hK⟩

/-- `GCCP` objective value `f(V^h) = ∑ K ∈ V^h, π^h_K` of a `ShrinkGraph`. -/
def shrinkGCCPObj (sg : ShrinkGraph V) : ℝ := ∑ K ∈ sg.partition.parts, sg.nodeCost K
/-- Definitional unfolding of `shrinkGCCPObj`. -/
theorem shrinkGCCPObj_def (sg : ShrinkGraph V) :
    shrinkGCCPObj sg = ∑ K ∈ sg.partition.parts, sg.nodeCost K := by rw [shrinkGCCPObj]

/-- `MGCSC` objective value `f(V^h) = min_{K ∈ V^h} π^h_K` of a `ShrinkGraph` (line 621). -/
def shrinkMGCSCObj [Nonempty V] (sg : ShrinkGraph V) : ℝ :=
  sg.partition.parts.inf' (parts_nonempty sg.partition) sg.nodeCost
/-- Definitional unfolding of `shrinkMGCSCObj`. -/
theorem shrinkMGCSCObj_def [Nonempty V] (sg : ShrinkGraph V) :
    shrinkMGCSCObj sg =
      sg.partition.parts.inf' (parts_nonempty sg.partition) sg.nodeCost := by rw [shrinkMGCSCObj]

/-- Initial discrete `ShrinkGraph` for `GCCP`: `⊥`, `π^0 = 0`, and `crossClusterCost c`. -/
def initShrinkGCCP [LinearOrder V] (c : V → V → ℝ) : ShrinkGraph V :=
  ⟨⊥, fun _ ↦ 0, crossClusterCost c⟩
/-- Definitional unfolding of `initShrinkGCCP`. -/
theorem initShrinkGCCP_def [LinearOrder V] (c : V → V → ℝ) :
    initShrinkGCCP c = ⟨⊥, fun _ ↦ 0, crossClusterCost c⟩ := by rw [initShrinkGCCP]
/-- Partition component of `initShrinkGCCP`. -/
@[simp, grind =] theorem initShrinkGCCP_partition [LinearOrder V] (c : V → V → ℝ) :
    (initShrinkGCCP c).partition = ⊥ := by rw [initShrinkGCCP_def]
/-- Node cost of `initShrinkGCCP` is `0`. -/
@[simp, grind =] theorem initShrinkGCCP_nodeCost [LinearOrder V] (c : V → V → ℝ) (K : Finset V) :
    (initShrinkGCCP c).nodeCost K = 0 := by rw [initShrinkGCCP_def]
/-- Edge cost of `initShrinkGCCP` equals `crossClusterCost c`. -/
@[simp, grind =] theorem initShrinkGCCP_edgeCost [LinearOrder V] (c : V → V → ℝ)
    (A B : Finset V) : (initShrinkGCCP c).edgeCost A B = crossClusterCost c A B := by
  rw [initShrinkGCCP_def]
/-- Initial `GCCP` objective of `initShrinkGCCP` is `0`. -/
@[simp] theorem shrinkGCCPObj_initShrinkGCCP [LinearOrder V] (c : V → V → ℝ) :
    shrinkGCCPObj (initShrinkGCCP c) = 0 := by simp [shrinkGCCPObj_def]

/-- Initial discrete `ShrinkGraph` for `MGCSC`: `⊥`, `K ↦ -∑ v ∈ K, γ v`, `crossClusterCost c`.
-/
def initShrinkMGCSC [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ) : ShrinkGraph V :=
  ⟨⊥, fun K ↦ -∑ v ∈ K, γ v, crossClusterCost c⟩
/-- Definitional unfolding of `initShrinkMGCSC`. -/
theorem initShrinkMGCSC_def [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ) :
    initShrinkMGCSC c γ = ⟨⊥, fun K ↦ -∑ v ∈ K, γ v, crossClusterCost c⟩ := by
  rw [initShrinkMGCSC]
/-- Partition component of `initShrinkMGCSC`. -/
@[simp, grind =] theorem initShrinkMGCSC_partition [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ) :
    (initShrinkMGCSC c γ).partition = ⊥ := by rw [initShrinkMGCSC_def]
/-- Node cost of `initShrinkMGCSC`. -/
@[simp, grind =] theorem initShrinkMGCSC_nodeCost [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ)
    (K : Finset V) : (initShrinkMGCSC c γ).nodeCost K = -∑ v ∈ K, γ v := by
  rw [initShrinkMGCSC_def]
/-- On any singleton `{v}`, `initShrinkMGCSC` sets node cost to `-γ v`. -/
theorem initShrinkMGCSC_nodeCost_singleton [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ) (v : V) :
    (initShrinkMGCSC c γ).nodeCost {v} = -γ v := by simp
/-- Edge cost of `initShrinkMGCSC` equals `crossClusterCost c`. -/
@[simp, grind =] theorem initShrinkMGCSC_edgeCost [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ)
    (A B : Finset V) : (initShrinkMGCSC c γ).edgeCost A B = crossClusterCost c A B := by
  rw [initShrinkMGCSC_def]

/-- `GCCP` cost-consistency: `nodeCost K = clusterCost c K` and `edgeCost = crossClusterCost`. -/
def IsGCCPConsistent [LinearOrder V] (c : V → V → ℝ) (sg : ShrinkGraph V) : Prop :=
  (∀ K ∈ sg.partition.parts, sg.nodeCost K = clusterCost c K) ∧
    ∀ A ∈ sg.partition.parts, ∀ B ∈ sg.partition.parts, A ≠ B →
      sg.edgeCost A B = crossClusterCost c A B
/-- Logical characterization of `IsGCCPConsistent`. -/
@[simp, grind =] theorem isGCCPConsistent_iff [LinearOrder V] (c : V → V → ℝ)
    (sg : ShrinkGraph V) :
    IsGCCPConsistent c sg ↔
      (∀ K ∈ sg.partition.parts, sg.nodeCost K = clusterCost c K) ∧
        ∀ A ∈ sg.partition.parts, ∀ B ∈ sg.partition.parts, A ≠ B →
          sg.edgeCost A B = crossClusterCost c A B := by rw [IsGCCPConsistent]
/-- Under `IsGCCPConsistent`, `shrinkGCCPObj sg` equals `gccpCost c sg.partition`. -/
theorem IsGCCPConsistent.shrinkGCCPObj_eq [LinearOrder V] {c : V → V → ℝ} {sg : ShrinkGraph V}
    (hsg : IsGCCPConsistent c sg) : shrinkGCCPObj sg = gccpCost c sg.partition := by
  rw [shrinkGCCPObj_def, gccpCost_def]; exact Finset.sum_congr rfl fun K hK ↦ hsg.1 K hK
/-- `initShrinkGCCP c` satisfies `IsGCCPConsistent c`. -/
theorem initShrinkGCCP_isGCCPConsistent [LinearOrder V] (c : V → V → ℝ) :
    IsGCCPConsistent c (initShrinkGCCP c) := by
  rw [isGCCPConsistent_iff]
  refine ⟨fun K hK ↦ ?_, fun _ _ _ _ _ ↦ by rw [initShrinkGCCP_edgeCost]⟩
  rw [initShrinkGCCP_partition, Finpartition.mem_bot_iff] at hK
  obtain ⟨v, -, rfl⟩ := hK; simp [clusterCost_singleton]

/-- `MGCSC` cost-consistency: `nodeCost K = mgcscObj c γ K` and `edgeCost = crossClusterCost`. -/
def IsMGCSCConsistent [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ) (sg : ShrinkGraph V) : Prop :=
  (∀ K ∈ sg.partition.parts, sg.nodeCost K = mgcscObj c γ K) ∧
    ∀ A ∈ sg.partition.parts, ∀ B ∈ sg.partition.parts, A ≠ B →
      sg.edgeCost A B = crossClusterCost c A B
/-- Logical characterization of `IsMGCSCConsistent`. -/
@[simp, grind =] theorem isMGCSCConsistent_iff [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ)
    (sg : ShrinkGraph V) :
    IsMGCSCConsistent c γ sg ↔
      (∀ K ∈ sg.partition.parts, sg.nodeCost K = mgcscObj c γ K) ∧
        ∀ A ∈ sg.partition.parts, ∀ B ∈ sg.partition.parts, A ≠ B →
          sg.edgeCost A B = crossClusterCost c A B := by rw [IsMGCSCConsistent]
/-- `initShrinkMGCSC c γ` satisfies `IsMGCSCConsistent c γ`. -/
theorem initShrinkMGCSC_isMGCSCConsistent [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ) :
    IsMGCSCConsistent c γ (initShrinkMGCSC c γ) := by
  rw [isMGCSCConsistent_iff]
  refine ⟨fun K hK ↦ ?_, fun _ _ _ _ _ ↦ by rw [initShrinkMGCSC_edgeCost]⟩
  rw [initShrinkMGCSC_partition, Finpartition.mem_bot_iff] at hK
  obtain ⟨v, -, rfl⟩ := hK; simp [mgcscObj_singleton]

end ShrinkCarrier

section MergeAndShrink

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Merging two distinct parts `A, B ∈ P.parts` replaces `A` and `B` with `A ∪ B`. -/
def mergeParts (P : Finpartition (Finset.univ : Finset V)) {A B : Finset V}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) (_hne : A ≠ B) :
    Finpartition (Finset.univ : Finset V) :=
  Finpartition.ofExistsUnique (insert (A ∪ B) ((P.parts.erase A).erase B))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ by
      obtain ⟨K, hK, haK⟩ := P.exists_mem (Finset.mem_univ a)
      have huniq : ∀ T ∈ insert (A ∪ B) ((P.parts.erase A).erase B), a ∈ T →
          (K = A ∨ K = B) → T = A ∪ B := fun T hT haT hKAB ↦ by
        rcases Finset.mem_insert.1 hT with rfl | hTd
        · rfl
        · have h1 := Finset.mem_erase.1 hTd; have h2 := Finset.mem_erase.1 h1.2
          rcases hKAB with rfl | rfl <;>
            exact absurd (P.eq_of_mem_parts h2.2 hK haT haK) (by first | exact h2.1 | exact h1.1)
      by_cases hKA : K = A
      · exact ⟨A ∪ B, ⟨Finset.mem_insert_self _ _, Finset.mem_union_left B (hKA ▸ haK)⟩,
          fun T ⟨hT, haT⟩ ↦ huniq T hT haT (Or.inl hKA)⟩
      · by_cases hKB : K = B
        · exact ⟨A ∪ B, ⟨Finset.mem_insert_self _ _, Finset.mem_union_right A (hKB ▸ haK)⟩,
            fun T ⟨hT, haT⟩ ↦ huniq T hT haT (Or.inr hKB)⟩
        · refine ⟨K, ⟨Finset.mem_insert_of_mem
            (Finset.mem_erase.2 ⟨hKB, Finset.mem_erase.2 ⟨hKA, hK⟩⟩), haK⟩, fun T ⟨hT, haT⟩ ↦ ?_⟩
          rcases Finset.mem_insert.1 hT with rfl | hTd
          · exact (Finset.mem_union.1 haT).elim
              (fun h ↦ absurd (P.eq_of_mem_parts hK hA haK h) hKA)
              (fun h ↦ absurd (P.eq_of_mem_parts hK hB haK h) hKB)
          · exact P.eq_of_mem_parts (Finset.mem_erase.1 (Finset.mem_erase.1 hTd).2).2 hK haT haK)
    (fun he ↦ by
      rcases Finset.mem_insert.1 he with hAB | hdel
      · exact P.ne_empty hA (Finset.union_eq_empty.1 hAB.symm).1
      · exact P.empty_notMem_parts (Finset.mem_erase.1 (Finset.mem_erase.1 hdel).2).2)

/-- Definitional characterization of the parts of `mergeParts`. -/
theorem mergeParts_parts (P : Finpartition (Finset.univ : Finset V)) {A B : Finset V}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hne : A ≠ B) :
    (mergeParts P hA hB hne).parts = insert (A ∪ B) ((P.parts.erase A).erase B) := by
  simp [mergeParts]
/-- Membership characterization for `mergeParts`. -/
@[simp, grind =] theorem mem_mergeParts_parts_iff (P : Finpartition (Finset.univ : Finset V))
    {A B : Finset V} (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hne : A ≠ B) (K : Finset V) :
    K ∈ (mergeParts P hA hB hne).parts ↔ K = A ∪ B ∨ (K ∈ P.parts ∧ K ≠ A ∧ K ≠ B) := by
  rw [mergeParts_parts, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase]; tauto

/-- The union `A ∪ B` of two distinct parts `A, B ∈ P.parts` is not already in `P.parts`. -/
theorem union_notMem_parts (P : Finpartition (Finset.univ : Finset V)) {A B : Finset V}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hne : A ≠ B) : A ∪ B ∉ P.parts := by
  intro hmem; obtain ⟨b, hb⟩ := P.nonempty_of_mem_parts hB
  obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hA
  exact hne ((P.eq_of_mem_parts hA hmem ha (Finset.mem_union_left B ha)).trans
    (P.eq_of_mem_parts hB hmem hb (Finset.mem_union_right A hb)).symm)

private lemma two_le_card_of_mem_ne {α : Type*} {s : Finset α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) : 2 ≤ s.card := by
  classical
  have hsub : ({a, b} : Finset α) ⊆ s := by simp [Finset.insert_subset_iff, ha, hb]
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

/-- Merging two distinct parts decreases `parts.card` by `1`. -/
theorem card_mergeParts (P : Finpartition (Finset.univ : Finset V)) {A B : Finset V}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hne : A ≠ B) :
    (mergeParts P hA hB hne).parts.card = P.parts.card - 1 := by
  rw [mergeParts_parts]
  have hnot : A ∪ B ∉ (P.parts.erase A).erase B := fun h ↦
    union_notMem_parts P hA hB hne (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
  rw [Finset.card_insert_of_notMem hnot,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, hB⟩), Finset.card_erase_of_mem hA]
  have h2 := two_le_card_of_mem_ne hA hB hne; omega

/-- Merging two adjacent parts of a connected partition yields a connected partition. -/
theorem mergeParts_isConnectedPartition {G : SimpleGraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsConnectedPartition G P)
    {A B : Finset V} (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hne : A ≠ B)
    (hAB : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) : IsConnectedPartition G (mergeParts P hA hB hne) := by
  rw [isConnectedPartition_iff] at hP ⊢; intro K hK; rw [mem_mergeParts_parts_iff] at hK
  rcases hK with rfl | ⟨hKP, -, -⟩
  · exact connected_induce_union (hP A hA) (hP B hB) hAB
  · exact hP K hKP

/-- Summation identity over `mergeParts`. -/
theorem sum_mergeParts_parts (P : Finpartition (Finset.univ : Finset V)) {A B : Finset V}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hne : A ≠ B) (f : Finset V → ℝ) :
    (∑ K ∈ (mergeParts P hA hB hne).parts, f K) + f A + f B =
      f (A ∪ B) + ∑ K ∈ P.parts, f K := by
  rw [mergeParts_parts]
  have hnot : A ∪ B ∉ (P.parts.erase A).erase B := fun h ↦
    union_notMem_parts P hA hB hne (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
  rw [Finset.sum_insert hnot]
  have hsumB := Finset.add_sum_erase (P.parts.erase A) f (Finset.mem_erase.2 ⟨hne.symm, hB⟩)
  have hsumA := Finset.add_sum_erase P.parts f hA; linarith

private def shrinkWith (sg : ShrinkGraph V) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) (w : ℝ) :
    ShrinkGraph V where
  partition := mergeParts sg.partition hA hB hne
  nodeCost := fun K ↦ if K = A ∪ B then w else sg.nodeCost K
  edgeCost := fun X Y ↦
    if X = A ∪ B then if Y = A ∪ B then 0 else sg.edgeCost A Y + sg.edgeCost B Y
    else if Y = A ∪ B then sg.edgeCost X A + sg.edgeCost X B else sg.edgeCost X Y

private lemma shrinkGCCPObj_shrinkWith (sg : ShrinkGraph V) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) (w : ℝ) :
    shrinkGCCPObj (shrinkWith sg hA hB hne w) =
      shrinkGCCPObj sg + w - sg.nodeCost A - sg.nodeCost B := by
  rw [shrinkGCCPObj_def, shrinkGCCPObj_def]
  change (∑ K ∈ (mergeParts sg.partition hA hB hne).parts, _) = _
  have hsum := sum_mergeParts_parts sg.partition hA hB hne (shrinkWith sg hA hB hne w).nodeCost
  have hnot := union_notMem_parts sg.partition hA hB hne
  have hne_c : ∀ K, K ≠ A ∪ B → (shrinkWith sg hA hB hne w).nodeCost K = sg.nodeCost K :=
    fun K hK ↦ by dsimp [shrinkWith]; simp [hK]
  have hun : (shrinkWith sg hA hB hne w).nodeCost (A ∪ B) = w := by dsimp [shrinkWith]; simp
  have hcongr : (∑ K ∈ sg.partition.parts, (shrinkWith sg hA hB hne w).nodeCost K) =
      ∑ K ∈ sg.partition.parts, sg.nodeCost K :=
    Finset.sum_congr rfl fun K hK ↦ hne_c K fun h ↦ hnot (h ▸ hK)
  rw [hun, hne_c A (fun h ↦ hnot (h ▸ hA)), hne_c B (fun h ↦ hnot (h ▸ hB)), hcongr] at hsum
  linarith

/-- Literal Algorithm 3 (``) contraction step: `\pi^{h+1}_{A ∪ B} = \pi^h_A +
c^h_{AB}` without `+ \pi^h_B`. -/
def shrinkStepOrig (sg : ShrinkGraph V) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) : ShrinkGraph V :=
  shrinkWith sg hA hB hne (sg.nodeCost A + sg.edgeCost A B)
/-- Definitional unfolding of `shrinkStepOrig`. -/
theorem shrinkStepOrig_def (sg : ShrinkGraph V) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    shrinkStepOrig sg hA hB hne =
      ⟨mergeParts sg.partition hA hB hne,
        fun K ↦ if K = A ∪ B then sg.nodeCost A + sg.edgeCost A B else sg.nodeCost K,
        fun X Y ↦ if X = A ∪ B then if Y = A ∪ B then 0 else sg.edgeCost A Y + sg.edgeCost B Y
          else if Y = A ∪ B then sg.edgeCost X A + sg.edgeCost X B else sg.edgeCost X Y⟩ := by
  rw [shrinkStepOrig, shrinkWith]
/-- Partition component of `shrinkStepOrig`. -/
@[simp, grind =] theorem shrinkStepOrig_partition (sg : ShrinkGraph V) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    (shrinkStepOrig sg hA hB hne).partition = mergeParts sg.partition hA hB hne := by
  rw [shrinkStepOrig_def]
/-- Node cost of `A ∪ B` in `shrinkStepOrig`. -/
@[simp, grind =] theorem shrinkStepOrig_nodeCost_union (sg : ShrinkGraph V) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    (shrinkStepOrig sg hA hB hne).nodeCost (A ∪ B) = sg.nodeCost A + sg.edgeCost A B := by
  rw [shrinkStepOrig_def]; simp
/-- Node cost of any unmerged part in `shrinkStepOrig`. -/
theorem shrinkStepOrig_nodeCost_ne (sg : ShrinkGraph V) {A B K : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B)
    (hK : K ≠ A ∪ B) : (shrinkStepOrig sg hA hB hne).nodeCost K = sg.nodeCost K := by
  rw [shrinkStepOrig_def]; simp [hK]
/-- Exact objective change under `shrinkStepOrig`, showing the missing `- sg.nodeCost B` term. -/
theorem shrinkGCCPObj_shrinkStepOrig (sg : ShrinkGraph V) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    shrinkGCCPObj (shrinkStepOrig sg hA hB hne) =
      shrinkGCCPObj sg + sg.edgeCost A B - sg.nodeCost B := by
  rw [shrinkStepOrig, shrinkGCCPObj_shrinkWith]; linarith

/-- Concrete `Fin 3` counterexample to literal Algorithm 3 Step 4 (`shrinkStepOrig`): starting from
`initShrinkGCCP` on `⊤` with symmetric zero-diagonal off-diagonal cost `-1`, merging `{1}` with
`{2}` and then `{0}` with `{1, 2}` yields `∑ K ∈ P₂.parts, π₂ K = -2 ≠ -3 = gccpCost c P₂`. -/
theorem shrinkStepOrig_fin3_counterexample :
    let c : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 0 else -1
    let sg0 := initShrinkGCCP c
    (∀ i, c i i = 0) ∧ (∀ i j, c i j = c j i) ∧
    ∃ (A1 B1 : Finset (Fin 3)) (hA1 : A1 ∈ sg0.partition.parts) (hB1 : B1 ∈ sg0.partition.parts)
      (hne1 : A1 ≠ B1), let sg1 := shrinkStepOrig sg0 hA1 hB1 hne1
      ∃ (A2 B2 : Finset (Fin 3)) (hA2 : A2 ∈ sg1.partition.parts)
        (hB2 : B2 ∈ sg1.partition.parts) (hne2 : A2 ≠ B2),
        let sg2 := shrinkStepOrig sg1 hA2 hB2 hne2
        (∃ a ∈ A1, ∃ b ∈ B1, (⊤ : SimpleGraph (Fin 3)).Adj a b) ∧
          (∃ a ∈ A2, ∃ b ∈ B2, (⊤ : SimpleGraph (Fin 3)).Adj a b) ∧
          (∑ K ∈ sg2.partition.parts, sg2.nodeCost K) = -2 ∧ gccpCost c sg2.partition = -3 ∧
          (∑ K ∈ sg2.partition.parts, sg2.nodeCost K) ≠ gccpCost c sg2.partition := by
  intro c sg0
  have hdiag : ∀ i : Fin 3, c i i = 0 := fun i ↦ by simp [c]
  have hsym : ∀ i j : Fin 3, c i j = c j i := fun i j ↦ by simp [c, eq_comm]
  have hmem0 : ∀ v : Fin 3, ({v} : Finset (Fin 3)) ∈ sg0.partition.parts := fun v ↦ by
    rw [initShrinkGCCP_partition, Finpartition.mem_bot_iff]; exact ⟨v, Finset.mem_univ _, rfl⟩
  have he0 : ∀ a b : Fin 3, a < b → sg0.edgeCost {a} {b} = -1 := fun a b hab ↦ by
    simp [sg0, crossClusterCost_def, symPairCost_of_lt c hab, c, hab.ne]
  have hA1 := hmem0 1; have hB1 := hmem0 2; have hne1 : ({1} : Finset (Fin 3)) ≠ {2} := by decide
  let sg1 := shrinkStepOrig sg0 hA1 hB1 hne1
  have hA2 : ({0} : Finset (Fin 3)) ∈ sg1.partition.parts := by
    rw [shrinkStepOrig_partition, mem_mergeParts_parts_iff]; exact Or.inr ⟨hmem0 0, by decide⟩
  have hB2 : ({1, 2} : Finset (Fin 3)) ∈ sg1.partition.parts := by
    rw [shrinkStepOrig_partition, mem_mergeParts_parts_iff]; exact Or.inl (by decide)
  let sg2 := shrinkStepOrig sg1 hA2 hB2 (by decide)
  refine ⟨hdiag, hsym, {1}, {2}, hA1, hB1, hne1, {0}, {1, 2}, hA2, hB2, by decide, ?_⟩
  have hB2_eq : ({1} : Finset (Fin 3)) ∪ {2} = {1, 2} := by decide
  have he_sg1 : sg1.edgeCost {0} {1, 2} = -2 := by
    change (shrinkStepOrig sg0 hA1 hB1 hne1).edgeCost {0} {1, 2} = -2
    rw [shrinkStepOrig_def]; dsimp only; split_ifs with h1 _ h3
    · exact absurd (h1.trans hB2_eq) (by decide)
    · exact absurd (h1.trans hB2_eq) (by decide)
    · rw [he0 0 1 (by decide), he0 0 2 (by decide)]; norm_num
    · exact absurd hB2_eq.symm h3
  have hsum2 : (∑ K ∈ sg2.partition.parts, sg2.nodeCost K) = -2 := by
    have hobj1 : shrinkGCCPObj sg1 = -1 := by
      rw [shrinkGCCPObj_shrinkStepOrig sg0 hA1 hB1 hne1, shrinkGCCPObj_initShrinkGCCP,
        initShrinkGCCP_nodeCost, he0 1 2 (by decide)]; norm_num
    have hnB2 : sg1.nodeCost {1, 2} = -1 := by
      rw [← hB2_eq]; change (shrinkStepOrig sg0 hA1 hB1 hne1).nodeCost ({1} ∪ {2}) = -1
      rw [shrinkStepOrig_nodeCost_union, initShrinkGCCP_nodeCost, he0 1 2 (by decide)]; norm_num
    rw [← shrinkGCCPObj_def, shrinkGCCPObj_shrinkStepOrig sg1 hA2 hB2 _, hobj1, he_sg1, hnB2]
    norm_num
  have hparts2 : sg2.partition.parts = {Finset.univ} := by
    ext K; rw [shrinkStepOrig_partition, mem_mergeParts_parts_iff, Finset.mem_singleton,
      show ({0} : Finset (Fin 3)) ∪ {1, 2} = Finset.univ by decide]
    refine ⟨?_, fun h ↦ Or.inl h⟩; rintro (rfl | ⟨hK1, hK0, hK12⟩)
    · rfl
    · rw [shrinkStepOrig_partition, mem_mergeParts_parts_iff] at hK1
      rcases hK1 with rfl | ⟨hK0', hK1', hK2'⟩
      · exact absurd hB2_eq hK12
      · rw [initShrinkGCCP_partition, Finpartition.mem_bot_iff] at hK0'
        obtain ⟨v, -, rfl⟩ := hK0'; fin_cases v <;> simp at hK0 hK1' hK2'
  have hgccp2 : gccpCost c sg2.partition = -3 := by
    have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    have h0 : (({0, 1, 2} : Finset (Fin 3)).filter (0 < ·)) = {1, 2} := by decide
    have h1 : (({0, 1, 2} : Finset (Fin 3)).filter (1 < ·)) = {2} := by decide
    have h2 : (({0, 1, 2} : Finset (Fin 3)).filter (2 < ·)) = ∅ := by decide
    rw [gccpCost_def, hparts2, Finset.sum_singleton, clusterCost_def]
    simp only [hu, Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    rw [h0, h1, h2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton,
      Finset.sum_empty]
    norm_num [c]
  exact ⟨⟨1, Finset.mem_singleton_self 1, 2, Finset.mem_singleton_self 2, by decide⟩,
    ⟨0, Finset.mem_singleton_self 0, 1, by simp, by decide⟩, hsum2, hgccp2, by linarith⟩

/-- Repaired Algorithm 3 (``) contraction step, setting
`nodeCost (A ∪ B) = nodeCost A + nodeCost B + edgeCost A B` and updating `edgeCost` for
`K ≠ A ∪ B`. -/
def shrinkStep (sg : ShrinkGraph V) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) : ShrinkGraph V :=
  shrinkWith sg hA hB hne (sg.nodeCost A + sg.nodeCost B + sg.edgeCost A B)
/-- Definitional unfolding of `shrinkStep`. -/
theorem shrinkStep_def (sg : ShrinkGraph V) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    shrinkStep sg hA hB hne =
      ⟨mergeParts sg.partition hA hB hne, fun K ↦
          if K = A ∪ B then sg.nodeCost A + sg.nodeCost B + sg.edgeCost A B else sg.nodeCost K,
        fun X Y ↦ if X = A ∪ B then if Y = A ∪ B then 0 else sg.edgeCost A Y + sg.edgeCost B Y
          else if Y = A ∪ B then sg.edgeCost X A + sg.edgeCost X B else sg.edgeCost X Y⟩ := by
  rw [shrinkStep, shrinkWith]
/-- Partition component of `shrinkStep`. -/
@[simp, grind =] theorem shrinkStep_partition (sg : ShrinkGraph V) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    (shrinkStep sg hA hB hne).partition = mergeParts sg.partition hA hB hne := by
  rw [shrinkStep_def]
/-- Node cost of `A ∪ B` in `shrinkStep`. -/
@[simp, grind =] theorem shrinkStep_nodeCost_union (sg : ShrinkGraph V) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    (shrinkStep sg hA hB hne).nodeCost (A ∪ B) =
      sg.nodeCost A + sg.nodeCost B + sg.edgeCost A B := by rw [shrinkStep_def]; simp
/-- Node cost of any unmerged part in `shrinkStep`. -/
theorem shrinkStep_nodeCost_ne (sg : ShrinkGraph V) {A B K : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B)
    (hK : K ≠ A ∪ B) : (shrinkStep sg hA hB hne).nodeCost K = sg.nodeCost K := by
  rw [shrinkStep_def]; simp [hK]
/-- Left-merged edge cost in `shrinkStep`. -/
theorem shrinkStep_edgeCost_union_left (sg : ShrinkGraph V) {A B K : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) (hK : K ≠ A ∪ B) :
    (shrinkStep sg hA hB hne).edgeCost (A ∪ B) K = sg.edgeCost A K + sg.edgeCost B K := by
  rw [shrinkStep_def]; simp [hK]
/-- Right-merged edge cost in `shrinkStep`. -/
theorem shrinkStep_edgeCost_union_right (sg : ShrinkGraph V) {A B K : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) (hK : K ≠ A ∪ B) :
    (shrinkStep sg hA hB hne).edgeCost K (A ∪ B) = sg.edgeCost K A + sg.edgeCost K B := by
  rw [shrinkStep_def]; simp [hK]
/-- Unmerged edge cost in `shrinkStep`. -/
theorem shrinkStep_edgeCost_ne (sg : ShrinkGraph V) {A B X Y : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B)
    (hX : X ≠ A ∪ B) (hY : Y ≠ A ∪ B) :
    (shrinkStep sg hA hB hne).edgeCost X Y = sg.edgeCost X Y := by
  rw [shrinkStep_def]; simp [hX, hY]
/-- `shrinkStep` decreases the number of active parts by `1`. -/
theorem shrinkStep_parts_card (sg : ShrinkGraph V) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    (shrinkStep sg hA hB hne).partition.parts.card = sg.partition.parts.card - 1 := by
  rw [shrinkStep_partition]; exact card_mergeParts sg.partition hA hB hne
/-- `shrinkStep` preserves `IsConnectedPartition` when merging two adjacent clusters. -/
theorem shrinkStep_isConnectedPartition {G : SimpleGraph V} {sg : ShrinkGraph V}
    (hP : IsConnectedPartition G sg.partition) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B)
    (hAB : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) :
    IsConnectedPartition G (shrinkStep sg hA hB hne).partition := by
  rw [shrinkStep_partition]; exact mergeParts_isConnectedPartition hP hA hB hne hAB

private lemma shrinkStep_edgeCost_preserves [LinearOrder V] {c : V → V → ℝ} {sg : ShrinkGraph V}
    (hEdge : ∀ X ∈ sg.partition.parts, ∀ Y ∈ sg.partition.parts, X ≠ Y →
      sg.edgeCost X Y = crossClusterCost c X Y)
    {A B : Finset V} (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    ∀ X ∈ (shrinkStep sg hA hB hne).partition.parts,
      ∀ Y ∈ (shrinkStep sg hA hB hne).partition.parts, X ≠ Y →
        (shrinkStep sg hA hB hne).edgeCost X Y = crossClusterCost c X Y := by
  have hdisj : Disjoint A B := sg.partition.disjoint hA hB hne
  intro X hX Y hY hXY; rw [shrinkStep_partition, mem_mergeParts_parts_iff] at hX hY
  rcases hX with rfl | ⟨hXP, hXA, hXB⟩
  · rcases hY with hY_eq | ⟨hYP, hYA, hYB⟩
    · exact absurd hY_eq.symm hXY
    · rw [shrinkStep_edgeCost_union_left sg hA hB hne hXY.symm, hEdge A hA Y hYP hYA.symm,
        hEdge B hB Y hYP hYB.symm, ← crossClusterCost_union_left c hdisj]
      congr 1; exact Finset.ext fun _ ↦ by simp
  · rcases hY with rfl | ⟨hYP, -, -⟩
    · rw [shrinkStep_edgeCost_union_right sg hA hB hne hXY, hEdge X hXP A hA hXA,
        hEdge X hXP B hB hXB, ← crossClusterCost_union_right c hdisj]
      congr 1; exact Finset.ext fun _ ↦ by simp
    · have hnot := union_notMem_parts sg.partition hA hB hne
      rw [shrinkStep_edgeCost_ne sg hA hB hne (fun h ↦ hnot (h ▸ hXP)) (fun h ↦ hnot (h ▸ hYP))]
      exact hEdge X hXP Y hYP hXY

private lemma shrinkStep_nodeCost_preserves [LinearOrder V] {c : V → V → ℝ} (f : Finset V → ℝ)
    (hfunion : ∀ {X Y : Finset V}, Disjoint X Y → f (X ∪ Y) = f X + f Y + crossClusterCost c X Y)
    {sg : ShrinkGraph V} (hNode : ∀ K ∈ sg.partition.parts, sg.nodeCost K = f K)
    (hEdge : ∀ X ∈ sg.partition.parts, ∀ Y ∈ sg.partition.parts, X ≠ Y →
      sg.edgeCost X Y = crossClusterCost c X Y)
    {A B : Finset V} (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    ∀ K ∈ (shrinkStep sg hA hB hne).partition.parts,
      (shrinkStep sg hA hB hne).nodeCost K = f K := by
  have hdisj : Disjoint A B := sg.partition.disjoint hA hB hne
  intro K hK; rw [shrinkStep_partition, mem_mergeParts_parts_iff] at hK
  rcases hK with rfl | ⟨hKP, -, -⟩
  · rw [shrinkStep_nodeCost_union, hNode A hA, hNode B hB, hEdge A hA B hB hne, ← hfunion hdisj]
  · rw [shrinkStep_nodeCost_ne sg hA hB hne
      (fun h ↦ union_notMem_parts sg.partition hA hB hne (h ▸ hKP)), hNode K hKP]

/-- `shrinkStep` preserves `IsGCCPConsistent c`. -/
theorem shrinkStep_isGCCPConsistent [LinearOrder V] {c : V → V → ℝ} {sg : ShrinkGraph V}
    (hsg : IsGCCPConsistent c sg) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    IsGCCPConsistent c (shrinkStep sg hA hB hne) :=
  ⟨shrinkStep_nodeCost_preserves (clusterCost c) (fun h ↦ by
      rw [← clusterCost_union_disjoint c h]; congr 1; exact Finset.ext fun _ ↦ by simp)
    hsg.1 hsg.2 hA hB hne, shrinkStep_edgeCost_preserves hsg.2 hA hB hne⟩

/-- Exact objective update for `shrinkStep`: `shrinkGCCPObj` shifts by `sg.edgeCost A B`. -/
theorem shrinkGCCPObj_shrinkStep (sg : ShrinkGraph V) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    shrinkGCCPObj (shrinkStep sg hA hB hne) = shrinkGCCPObj sg + sg.edgeCost A B := by
  rw [shrinkStep, shrinkGCCPObj_shrinkWith]; linarith

/-- Under `IsGCCPConsistent`, `shrinkStep` maintains `∑ K, nodeCost K = gccpCost c P'` and
shifts `gccpCost` by `sg.edgeCost A B`. -/
theorem shrinkStep_gccpCost [LinearOrder V] {c : V → V → ℝ} {sg : ShrinkGraph V}
    (hsg : IsGCCPConsistent c sg) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    let sg' := shrinkStep sg hA hB hne
    (∑ K ∈ sg'.partition.parts, sg'.nodeCost K) = gccpCost c sg'.partition ∧
      gccpCost c sg'.partition = (∑ K ∈ sg.partition.parts, sg.nodeCost K) + sg.edgeCost A B := by
  have h1 : (∑ K ∈ (shrinkStep sg hA hB hne).partition.parts,
      (shrinkStep sg hA hB hne).nodeCost K) = gccpCost c (shrinkStep sg hA hB hne).partition := by
    rw [← shrinkGCCPObj_def]; exact (shrinkStep_isGCCPConsistent hsg hA hB hne).shrinkGCCPObj_eq
  have h2 := shrinkGCCPObj_shrinkStep sg hA hB hne; rw [shrinkGCCPObj_def, shrinkGCCPObj_def] at h2
  exact ⟨h1, h1.symm.trans h2⟩

/-- `shrinkStep` preserves `IsMGCSCConsistent c γ`. -/
theorem shrinkStep_isMGCSCConsistent [LinearOrder V] {c : V → V → ℝ} {γ : V → ℝ}
    {sg : ShrinkGraph V} (hsg : IsMGCSCConsistent c γ sg) {A B : Finset V}
    (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B) :
    IsMGCSCConsistent c γ (shrinkStep sg hA hB hne) :=
  ⟨shrinkStep_nodeCost_preserves (mgcscObj c γ) (fun h ↦ by
      rw [← mgcscObj_union_disjoint c γ h]; congr 1; exact Finset.ext fun _ ↦ by simp)
    hsg.1 hsg.2 hA hB hne, shrinkStep_edgeCost_preserves hsg.2 hA hB hne⟩

/-- Under `IsConnectedPartition` and `IsMGCSCConsistent`, `shrinkMGCSCObj sg` upper-bounds every
optimal `MGCSC` value (Section 4.1 line 621). -/
theorem le_shrinkMGCSCObj_of_isMGCSCOptimal [Nonempty V] [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {γ : V → ℝ} {sg : ShrinkGraph V}
    (hP : IsConnectedPartition G sg.partition) (hsg : IsMGCSCConsistent c γ sg)
    {Sopt : Finset V} (hopt : IsMGCSCOptimal G c γ Sopt) :
    mgcscObj c γ Sopt ≤ shrinkMGCSCObj sg := by
  rw [isConnectedPartition_iff] at hP; rw [shrinkMGCSCObj_def, Finset.le_inf'_iff]
  intro K hK; rw [hsg.1 K hK]; exact hopt.le_mgcscObj (hP K hK)

/-- Applying `shrinkStep` along an edge preserves the `MGCSC` upper-bound property. -/
theorem le_shrinkMGCSCObj_shrinkStep_of_isMGCSCOptimal [Nonempty V] [LinearOrder V]
    {G : SimpleGraph V} {c : V → V → ℝ} {γ : V → ℝ} {sg : ShrinkGraph V}
    (hP : IsConnectedPartition G sg.partition) (hsg : IsMGCSCConsistent c γ sg)
    {A B : Finset V} (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B)
    (hAB : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) {Sopt : Finset V} (hopt : IsMGCSCOptimal G c γ Sopt) :
    mgcscObj c γ Sopt ≤ shrinkMGCSCObj (shrinkStep sg hA hB hne) :=
  le_shrinkMGCSCObj_of_isMGCSCOptimal (shrinkStep_isConnectedPartition hP hA hB hne hAB)
    (shrinkStep_isMGCSCConsistent hsg hA hB hne) hopt

/-- Whenever `shrinkMGCSCObj sg < 0`, some active connected cluster `S` has `mgcscObj c γ S < 0`.
-/
theorem exists_neg_mgcscObj_of_shrinkMGCSCObj_neg [Nonempty V] [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {γ : V → ℝ} {sg : ShrinkGraph V}
    (hP : IsConnectedPartition G sg.partition) (hsg : IsMGCSCConsistent c γ sg)
    (hneg : shrinkMGCSCObj sg < 0) :
    ∃ S ∈ sg.partition.parts, S ∈ connectedClusters G ∧ mgcscObj c γ S < 0 := by
  rw [shrinkMGCSCObj_def] at hneg
  obtain ⟨S, hSmem, hSeq⟩ := Finset.exists_mem_eq_inf' (parts_nonempty sg.partition) sg.nodeCost
  refine ⟨S, hSmem, hP.mem_connectedClusters hSmem, ?_⟩; rw [← hsg.1 S hSmem, ← hSeq]; exact hneg

end MergeAndShrink

section GreedyShrink

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Active adjacent cluster pairs `(A, B)` in `P` with `A ≠ B` and an edge of `G` joining them.
-/
noncomputable def adjacentPairs (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V)) :
    Finset (Finset V × Finset V) := by
  classical
  exact (P.parts ×ˢ P.parts).filter fun p ↦ p.1 ≠ p.2 ∧ ∃ a ∈ p.1, ∃ b ∈ p.2, G.Adj a b
/-- Definitional unfolding of `adjacentPairs`. -/
theorem adjacentPairs_def (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V)) :
    adjacentPairs G P = (by
      classical
      exact (P.parts ×ˢ P.parts).filter fun p ↦ p.1 ≠ p.2 ∧ ∃ a ∈ p.1, ∃ b ∈ p.2, G.Adj a b) := by
  rw [adjacentPairs]
/-- Membership characterization for `adjacentPairs`. -/
@[simp, grind =] theorem mem_adjacentPairs_iff (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) (p : Finset V × Finset V) :
    p ∈ adjacentPairs G P ↔
      p.1 ∈ P.parts ∧ p.2 ∈ P.parts ∧ p.1 ≠ p.2 ∧ ∃ a ∈ p.1, ∃ b ∈ p.2, G.Adj a b := by
  rw [adjacentPairs_def]; simp [and_assoc]

/-- One iteration of Algorithm 4 (``): merges a minimum-cost adjacent pair `(A, B)`
if `sg.edgeCost A B < 0`, leaving `sg` unchanged otherwise. -/
noncomputable def greedyOneStep (G : SimpleGraph V) (sg : ShrinkGraph V) : ShrinkGraph V := by
  classical
  exact if hne : (adjacentPairs G sg.partition).Nonempty then
    let ex := Finset.exists_min_image (adjacentPairs G sg.partition)
      (fun q ↦ sg.edgeCost q.1 q.2) hne
    if sg.edgeCost (Classical.choose ex).1 (Classical.choose ex).2 < 0 then
      have hp' := (mem_adjacentPairs_iff G sg.partition _).1 (Classical.choose_spec ex).1
      shrinkStep sg hp'.1 hp'.2.1 hp'.2.2.1
    else sg
  else sg
/-- Definitional unfolding of `greedyOneStep`. -/
theorem greedyOneStep_def (G : SimpleGraph V) (sg : ShrinkGraph V) :
    greedyOneStep G sg = (by
      classical
      exact if hne : (adjacentPairs G sg.partition).Nonempty then
        let ex := Finset.exists_min_image (adjacentPairs G sg.partition)
          (fun q ↦ sg.edgeCost q.1 q.2) hne
        if sg.edgeCost (Classical.choose ex).1 (Classical.choose ex).2 < 0 then
          have hp' := (mem_adjacentPairs_iff G sg.partition _).1 (Classical.choose_spec ex).1
          shrinkStep sg hp'.1 hp'.2.1 hp'.2.2.1
        else sg
      else sg) := by rw [greedyOneStep]

private lemma greedyOneStep_cases (G : SimpleGraph V) (sg : ShrinkGraph V) :
    (greedyOneStep G sg = sg ∧
      ∀ A ∈ sg.partition.parts, ∀ B ∈ sg.partition.parts, A ≠ B →
        (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) → 0 ≤ sg.edgeCost A B) ∨
    ∃ (A B : Finset V) (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B),
      (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) ∧ sg.edgeCost A B < 0 ∧
        greedyOneStep G sg = shrinkStep sg hA hB hne := by
  classical
  rw [greedyOneStep_def]; dsimp only; split_ifs with hne hlt
  · right
    let ex := Finset.exists_min_image (adjacentPairs G sg.partition)
      (fun q ↦ sg.edgeCost q.1 q.2) hne
    have hp' := (mem_adjacentPairs_iff G sg.partition _).1 (Classical.choose_spec ex).1
    exact ⟨_, _, hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2, hlt, rfl⟩
  · left; refine ⟨rfl, fun A hA B hB hneAB hAB ↦ ?_⟩
    let ex := Finset.exists_min_image (adjacentPairs G sg.partition)
      (fun q ↦ sg.edgeCost q.1 q.2) hne
    have hmin := (Classical.choose_spec ex).2 (A, B)
      ((mem_adjacentPairs_iff G sg.partition (A, B)).2 ⟨hA, hB, hneAB, hAB⟩)
    linarith [not_lt.1 hlt]
  · left; exact ⟨rfl, fun A hA B hB hneAB hAB ↦
      absurd ⟨(A, B), (mem_adjacentPairs_iff G sg.partition (A, B)).2 ⟨hA, hB, hneAB, hAB⟩⟩ hne⟩

/-- `greedyOneStep` preserves `IsConnectedPartition`. -/
theorem greedyOneStep_isConnectedPartition {G : SimpleGraph V} {sg : ShrinkGraph V}
    (hP : IsConnectedPartition G sg.partition) :
    IsConnectedPartition G (greedyOneStep G sg).partition := by
  rcases greedyOneStep_cases G sg with ⟨heq, -⟩ | ⟨_, _, hA, hB, hne, hAB, -, heq⟩
  · rwa [heq]
  · rw [heq]; exact shrinkStep_isConnectedPartition hP hA hB hne hAB
/-- `greedyOneStep` preserves `IsGCCPConsistent`. -/
theorem greedyOneStep_isGCCPConsistent [LinearOrder V] {G : SimpleGraph V} {c : V → V → ℝ}
    {sg : ShrinkGraph V} (hsg : IsGCCPConsistent c sg) :
    IsGCCPConsistent c (greedyOneStep G sg) := by
  rcases greedyOneStep_cases G sg with ⟨heq, -⟩ | ⟨_, _, hA, hB, hne, -, -, heq⟩
  · rwa [heq]
  · rw [heq]; exact shrinkStep_isGCCPConsistent hsg hA hB hne
/-- Whenever `greedyOneStep` makes progress, `partition.parts.card` strictly decreases by `1`. -/
theorem greedyOneStep_parts_card_lt_of_ne {G : SimpleGraph V} {sg : ShrinkGraph V}
    (hne : greedyOneStep G sg ≠ sg) :
    (greedyOneStep G sg).partition.parts.card + 1 = sg.partition.parts.card ∧
      2 ≤ sg.partition.parts.card := by
  rcases greedyOneStep_cases G sg with ⟨heq, -⟩ | ⟨_, _, hA, hB, hneAB, -, -, heq⟩
  · exact absurd heq hne
  · rw [heq, shrinkStep_parts_card]
    have h2 := two_le_card_of_mem_ne hA hB hneAB; exact ⟨by omega, h2⟩
/-- `greedyOneStep` monotonically decreases `shrinkGCCPObj`. -/
theorem greedyOneStep_shrinkGCCPObj_le (G : SimpleGraph V) (sg : ShrinkGraph V) :
    shrinkGCCPObj (greedyOneStep G sg) ≤ shrinkGCCPObj sg := by
  rcases greedyOneStep_cases G sg with ⟨heq, -⟩ | ⟨_, _, hA, hB, hne, -, hlt, heq⟩
  · rw [heq]
  · rw [heq, shrinkGCCPObj_shrinkStep]; linarith
/-- Under `IsGCCPConsistent`, `greedyOneStep` monotonically decreases `gccpCost`. -/
theorem greedyOneStep_gccpCost_le [LinearOrder V] (G : SimpleGraph V) {c : V → V → ℝ}
    {sg : ShrinkGraph V} (hsg : IsGCCPConsistent c sg) :
    gccpCost c (greedyOneStep G sg).partition ≤ gccpCost c sg.partition := by
  rw [← hsg.shrinkGCCPObj_eq, ← (greedyOneStep_isGCCPConsistent hsg).shrinkGCCPObj_eq]
  exact greedyOneStep_shrinkGCCPObj_le G sg
/-- Fixed-point characterization of `greedyOneStep`. -/
theorem greedyOneStep_eq_self_iff (G : SimpleGraph V) (sg : ShrinkGraph V) :
    greedyOneStep G sg = sg ↔
      ∀ A ∈ sg.partition.parts, ∀ B ∈ sg.partition.parts, A ≠ B →
        (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) → 0 ≤ sg.edgeCost A B := by
  constructor
  · intro heq A hA B hB hneAB hAB
    rcases greedyOneStep_cases G sg with ⟨-, hmin⟩ | ⟨_, _, hX, hY, hneXY, -, -, hstep⟩
    · exact hmin A hA B hB hneAB hAB
    · exfalso
      have hc : (greedyOneStep G sg).partition.parts.card = sg.partition.parts.card := by rw [heq]
      rw [hstep, shrinkStep_parts_card] at hc
      have h2 := two_le_card_of_mem_ne hX hY hneXY; omega
  · intro hnonneg
    rcases greedyOneStep_cases G sg with ⟨heq, -⟩ | ⟨A, B, hA, hB, hne, hAB, hlt, -⟩
    · exact heq
    · exact absurd (hnonneg A hA B hB hne hAB) (not_le.2 hlt)

/-- Greedy `SHRINK` descent loop (`Algorithm 4` lines 9–17) starting from `initShrinkGCCP c`,
iterated `Fintype.card V` times. -/
noncomputable def greedyShrink [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ) :
    ShrinkGraph V := (greedyOneStep G)^[Fintype.card V] (initShrinkGCCP c)
/-- Definitional unfolding of `greedyShrink`. -/
theorem greedyShrink_def [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ) :
    greedyShrink G c = (greedyOneStep G)^[Fintype.card V] (initShrinkGCCP c) := by rw [greedyShrink]

private lemma iterate_greedyOneStep_preserves (G : SimpleGraph V) (P : ShrinkGraph V → Prop)
    (hstep : ∀ s, P s → P (greedyOneStep G s)) {sg : ShrinkGraph V} (h : P sg) :
    ∀ k : ℕ, P ((greedyOneStep G)^[k] sg)
  | 0 => h
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact hstep _ (iterate_greedyOneStep_preserves G P hstep h k)

private lemma greedyOneStep_iterate_invariant (G : SimpleGraph V) (sg : ShrinkGraph V) :
    ∀ k : ℕ, greedyOneStep G ((greedyOneStep G)^[k] sg) = (greedyOneStep G)^[k] sg ∨
      ((greedyOneStep G)^[k] sg).partition.parts.card + k ≤ sg.partition.parts.card
  | 0 => Or.inr le_rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      rcases greedyOneStep_iterate_invariant G sg k with hfix | hle
      · rw [hfix]; exact Or.inl hfix
      · by_cases hstep : greedyOneStep G ((greedyOneStep G)^[k] sg) = (greedyOneStep G)^[k] sg
        · rw [hstep]; exact Or.inl hstep
        · have hlt := (greedyOneStep_parts_card_lt_of_ne hstep).1; exact Or.inr (by omega)

/-- **Termination in `≤ sg.partition.parts.card` steps**: for `k ≥ sg.partition.parts.card`,
`(greedyOneStep G)^[k] sg` is a fixed point of `greedyOneStep G`. -/
theorem greedyOneStep_iterate_stabilizes (G : SimpleGraph V) (sg : ShrinkGraph V)
    {k : ℕ} (hk : sg.partition.parts.card ≤ k) :
    greedyOneStep G ((greedyOneStep G)^[k] sg) = (greedyOneStep G)^[k] sg ∧
      (greedyOneStep G)^[k] sg = (greedyOneStep G)^[sg.partition.parts.card] sg := by
  have hfix : greedyOneStep G ((greedyOneStep G)^[sg.partition.parts.card] sg) =
      (greedyOneStep G)^[sg.partition.parts.card] sg := by
    rcases greedyOneStep_iterate_invariant G sg sg.partition.parts.card with h | hle
    · exact h
    · have h0 :
          ((greedyOneStep G)^[sg.partition.parts.card] sg).partition.parts.card = 0 := by omega
      rw [greedyOneStep_eq_self_iff]
      intro A hA; rw [Finset.card_eq_zero.1 h0] at hA; exact absurd hA (Finset.notMem_empty _)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply, Function.iterate_fixed hfix m]; exact ⟨hfix, rfl⟩

/-- **`greedyShrink` termination in `≤ Fintype.card V` steps**. -/
theorem greedyShrink_terminates_le_card [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    (greedyOneStep G)^[k] (initShrinkGCCP c) = greedyShrink G c ∧
      greedyOneStep G (greedyShrink G c) = greedyShrink G c := by
  have hcard : (initShrinkGCCP c).partition.parts.card ≤ Fintype.card V :=
    Finpartition.card_parts_le_card _
  obtain ⟨-, heqk⟩ := greedyOneStep_iterate_stabilizes G (initShrinkGCCP c) (hcard.trans hk)
  obtain ⟨hfixN, heqN⟩ := greedyOneStep_iterate_stabilizes G (initShrinkGCCP c) hcard
  rw [greedyShrink_def]; exact ⟨heqk.trans heqN.symm, hfixN⟩

/-- `greedyShrink` always outputs a connected partition of `G`. -/
theorem greedyShrink_isConnectedPartition [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ) :
    IsConnectedPartition G (greedyShrink G c).partition := by
  rw [greedyShrink_def]
  exact iterate_greedyOneStep_preserves G (fun s ↦ IsConnectedPartition G s.partition)
    (fun _ ↦ greedyOneStep_isConnectedPartition) (isConnectedPartition_bot G) _
/-- `greedyShrink` satisfies `IsGCCPConsistent c`. -/
theorem greedyShrink_isGCCPConsistent [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ) :
    IsGCCPConsistent c (greedyShrink G c) := by
  rw [greedyShrink_def]
  exact iterate_greedyOneStep_preserves G (IsGCCPConsistent c)
    (fun _ ↦ greedyOneStep_isGCCPConsistent) (initShrinkGCCP_isGCCPConsistent c) _
/-- **Monotone descent of `gccpCost`** along `greedyShrink` iterations from `⊥` (`0`). -/
theorem greedyShrink_gccpCost_antitone [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ) :
    Antitone fun k : ℕ ↦ gccpCost c ((greedyOneStep G)^[k] (initShrinkGCCP c)).partition :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact greedyOneStep_gccpCost_le G (iterate_greedyOneStep_preserves G (IsGCCPConsistent c)
      (fun _ ↦ greedyOneStep_isGCCPConsistent) (initShrinkGCCP_isGCCPConsistent c) k)
/-- `greedyShrink` yields a partition of cost at most `0`. -/
theorem greedyShrink_gccpCost_le_zero [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ) :
    gccpCost c (greedyShrink G c).partition ≤ 0 := by
  have h := (greedyShrink_gccpCost_antitone G c) (Nat.zero_le (Fintype.card V))
  simpa [greedyShrink_def, gccpCost_bot] using h
/-- **Local optimality of `greedyShrink`**: no distinct adjacent clusters in `(greedyShrink G c)`
have strictly negative `crossClusterCost c A B`. -/
theorem greedyShrink_locally_optimal [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ) :
    ∀ A ∈ (greedyShrink G c).partition.parts, ∀ B ∈ (greedyShrink G c).partition.parts,
      A ≠ B → (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) → 0 ≤ crossClusterCost c A B := by
  have hfix := (greedyShrink_terminates_le_card G c le_rfl).2
  have hnonneg := (greedyOneStep_eq_self_iff G (greedyShrink G c)).1 hfix
  have hcons := greedyShrink_isGCCPConsistent G c
  intro A hA B hB hne hAB; rw [← hcons.2 A hA B hB hne]; exact hnonneg A hA B hB hne hAB
/-- **Initial `(MP)` column pool validity (Section 5.1 ``)**: the parts produced
by `greedyShrink G c` are connected clusters in `connectedClusters G` partitioning `V`. -/
theorem greedyShrink_valid_mp_columns [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ) :
    (greedyShrink G c).partition.parts ⊆ connectedClusters G ∧
      ∀ v : V, ∃! S ∈ (greedyShrink G c).partition.parts, v ∈ S := by
  have hconn := greedyShrink_isConnectedPartition G c
  exact ⟨fun S hS ↦ hconn.mem_connectedClusters hS,
    fun v ↦ (greedyShrink G c).partition.existsUnique_mem (Finset.mem_univ v)⟩

end GreedyShrink

end Papers.arxiv_2104_05454
