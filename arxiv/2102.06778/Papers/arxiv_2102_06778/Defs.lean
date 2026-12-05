module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Themistoklis
   Charalambous, Karl H. Johansson, Christoforos N. Hadjicostis, "Distributed Event-Triggered
   Algorithms for Finite-Time Privacy-Preserving Quantized Average Consensus", arXiv:2102.06778
   (v1), https://arxiv.org/abs/2102.06778. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.RotorRouter
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp

/-!
# Protocol Definitions and Privacy Predicates for Quantized Average Consensus (`arXiv:2102.06778v1`)

This module formalizes the network setup, deterministic event-triggered quantized mass summation
dynamics, Algorithms 1 and 2, quantized average consensus, and possible-innocence privacy
predicates from Rikos, Charalambous, Johansson, and Hadjicostis (`arXiv:2102.06778v1`), using
canonical `Digraph` carriers and standard Lean axioms.

## Source correspondence

- Section II-B (`\label{sec:preliminaries}`): round-robin out-neighbor ordering
  `Digraph.OutNeighborOrdering` (`PaperLib/Combinatorics/Digraph/RotorRouter.lean`).
- Section II-C/D (`\label{Prel_Aver_YZ}`, `\label{State_Prel_Aver_YZ}`): discrete node snapshot
  `ConsensusIter`, initialization `initIter`, incoming packet predicates/sums `hasRx`, `rxY`,
  `rxZ`, event-triggering conditions `(C1)`/`(C2)` (`triggersCond`), transition `stepIter`, and
  iterated run `runIter`, together with the non-privacy baseline `baselineRun`.
- Definition 1 (`\label{Definition_Quant_Av}`): `ConsensusAtStep`,
  `AchievesQuantizedConsensus`, `AchievesQuantizedConsensusWithin`, and rational state identity
  `ConsensusAtStep.rat_eq`.
- Section III (`\label{sec:probForm}`): three-way partition `IsNodePartition` into
  privacy-preserving (`Vp`), curious (`Vc`), and ordinary (`Vn`) nodes.
- Section IV (`\label{sec:distr_algo}`, `\label{Offset_value_1}`, `\label{algorithm1}`):
  `IsValidAlg1Offsets`, `IsStrictAlg1Offsets`, `alg1UInit`, `alg1YInit`, `alg1StepOffset`, and
  `alg1Run`.
- Section V (`\label{sec:distr_algo2}`, `\label{Offset_value_2}`, `\label{algorithm2}`):
  `IsValidAlg2Offsets`, `alg2UInit`, `alg2YInit`, and `alg2Run`.
- Definition 2 and Remark 1 (`\label{Definition_Quant_Privacy}`): curious flight observation filter
  `curiousFlight`, indistinguishability relations `SameCuriousObsAlg1` and `SameCuriousObsAlg2`,
  and privacy predicates `PreservesPrivacyAlg1`, `PreservesPrivacyAlg1Strict`, and
  `PreservesPrivacyAlg2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_06778

/-! ### Round-Robin Port Ordering and Node Partition -/

section NetworkSetup

/-- Three-way partition of the vertex set into privacy-preserving nodes `Vp`, curious nodes `Vc`,
and ordinary nodes `Vn`. -/
def IsNodePartition {V : Type*} (Vp Vc Vn : Set V) : Prop :=
  Disjoint Vp Vc ∧ Disjoint Vp Vn ∧ Disjoint Vc Vn ∧ Vp ∪ Vc ∪ Vn = Set.univ

/-- Definitional equality for `IsNodePartition`. -/
theorem isNodePartition_def {V : Type*} (Vp Vc Vn : Set V) :
    IsNodePartition Vp Vc Vn =
      (Disjoint Vp Vc ∧ Disjoint Vp Vn ∧ Disjoint Vc Vn ∧ Vp ∪ Vc ∪ Vn = Set.univ) := by
  rfl

/-- Characterization of `IsNodePartition` by pairwise disjointness and full coverage. -/
theorem isNodePartition_iff {V : Type*} (Vp Vc Vn : Set V) :
    IsNodePartition Vp Vc Vn ↔
      Disjoint Vp Vc ∧ Disjoint Vp Vn ∧ Disjoint Vc Vn ∧ Vp ∪ Vc ∪ Vn = Set.univ :=
  .rfl

/-- Every vertex belongs to at least one part of a three-way node partition. -/
theorem IsNodePartition.mem_or_mem_or_mem {V : Type*} {Vp Vc Vn : Set V}
    (h : IsNodePartition Vp Vc Vn) (v : V) : v ∈ Vp ∨ v ∈ Vc ∨ v ∈ Vn := by
  have hv : v ∈ Vp ∪ Vc ∪ Vn := h.2.2.2 ▸ Set.mem_univ v
  rcases hv with (hv | hv) | hv
  · exact .inl hv
  · exact .inr (.inl hv)
  · exact .inr (.inr hv)

/-- Privacy-preserving nodes are not curious. -/
theorem IsNodePartition.notMem_vc_of_mem_vp {V : Type*} {Vp Vc Vn : Set V}
    (h : IsNodePartition Vp Vc Vn) {v : V} (hv : v ∈ Vp) : v ∉ Vc :=
  Set.disjoint_left.mp h.1 hv

/-- Curious nodes are not in `Vp`. -/
theorem IsNodePartition.notMem_vp_of_mem_vc {V : Type*} {Vp Vc Vn : Set V}
    (h : IsNodePartition Vp Vc Vn) {v : V} (hv : v ∈ Vc) : v ∉ Vp :=
  Set.disjoint_right.mp h.1 hv

/-- Privacy-preserving nodes are not in `Vn`. -/
theorem IsNodePartition.notMem_vn_of_mem_vp {V : Type*} {Vp Vc Vn : Set V}
    (h : IsNodePartition Vp Vc Vn) {v : V} (hv : v ∈ Vp) : v ∉ Vn :=
  Set.disjoint_left.mp h.2.1 hv

/-- Ordinary nodes in `Vn` are not in `Vp`. -/
theorem IsNodePartition.notMem_vp_of_mem_vn {V : Type*} {Vp Vc Vn : Set V}
    (h : IsNodePartition Vp Vc Vn) {v : V} (hv : v ∈ Vn) : v ∉ Vp :=
  Set.disjoint_right.mp h.2.1 hv

/-- Curious nodes are not in `Vn`. -/
theorem IsNodePartition.notMem_vn_of_mem_vc {V : Type*} {Vp Vc Vn : Set V}
    (h : IsNodePartition Vp Vc Vn) {v : V} (hv : v ∈ Vc) : v ∉ Vn :=
  Set.disjoint_left.mp h.2.2.1 hv

/-- Ordinary nodes in `Vn` are not curious. -/
theorem IsNodePartition.notMem_vc_of_mem_vn {V : Type*} {Vp Vc Vn : Set V}
    (h : IsNodePartition Vp Vc Vn) {v : V} (hv : v ∈ Vn) : v ∉ Vc :=
  Set.disjoint_right.mp h.2.2.1 hv

end NetworkSetup

/-! ### Protocol State and Deterministic Event-Triggered Transitions -/

section ProtocolDynamics

/-- Snapshot of the distributed quantized consensus protocol at a discrete iteration. -/
@[ext]
structure ConsensusIter (V : Type*) where
  /-- Integer mass variable stored in the node buffer after the previous step. -/
  bufY : V → ℤ
  /-- Nonnegative integer weight variable stored in the node buffer after the previous step. -/
  bufZ : V → ℕ
  /-- Integer state numerator held by each node. -/
  stateY : V → ℤ
  /-- Positive integer state denominator held by each node. -/
  stateZ : V → ℕ
  /-- Cumulative transmission counter for round-robin port selection. -/
  txCount : V → ℕ
  /-- Cumulative event-trigger counter indexing Algorithm 1 step offsets. -/
  offsetIdx : V → ℕ
  /-- Optional packet `(dest, y, z)` in flight from each node, to be delivered on the next step. -/
  flight : V → Option (V × ℤ × ℕ)

/-- Initial snapshot after the initialization transmission from every node to its port-0 neighbor.
-/
def initIter {V : Type*} [Fintype V] (D : Digraph V) (P : D.OutNeighborOrdering)
    (hpos : ∀ v, 0 < D.outDegree v) (yInit : V → ℤ) : ConsensusIter V where
  bufY := fun _ ↦ 0
  bufZ := fun _ ↦ 0
  stateY := yInit
  stateZ := fun _ ↦ 1
  txCount := fun _ ↦ 1
  offsetIdx := fun _ ↦ 0
  flight := fun v ↦ some ((P v ⟨0, hpos v⟩).1, yInit v, 1)

@[simp] theorem initIter_bufY {V : Type*} [Fintype V] (D : Digraph V) (P : D.OutNeighborOrdering)
    (hpos : ∀ v, 0 < D.outDegree v) (yInit : V → ℤ) (v : V) :
    (initIter D P hpos yInit).bufY v = 0 := by
  rfl

@[simp] theorem initIter_bufZ {V : Type*} [Fintype V] (D : Digraph V) (P : D.OutNeighborOrdering)
    (hpos : ∀ v, 0 < D.outDegree v) (yInit : V → ℤ) (v : V) :
    (initIter D P hpos yInit).bufZ v = 0 := by
  rfl

@[simp] theorem initIter_stateY {V : Type*} [Fintype V] (D : Digraph V) (P : D.OutNeighborOrdering)
    (hpos : ∀ v, 0 < D.outDegree v) (yInit : V → ℤ) (v : V) :
    (initIter D P hpos yInit).stateY v = yInit v := by
  rfl

@[simp] theorem initIter_stateZ {V : Type*} [Fintype V] (D : Digraph V) (P : D.OutNeighborOrdering)
    (hpos : ∀ v, 0 < D.outDegree v) (yInit : V → ℤ) (v : V) :
    (initIter D P hpos yInit).stateZ v = 1 := by
  rfl

@[simp] theorem initIter_txCount {V : Type*} [Fintype V] (D : Digraph V) (P : D.OutNeighborOrdering)
    (hpos : ∀ v, 0 < D.outDegree v) (yInit : V → ℤ) (v : V) :
    (initIter D P hpos yInit).txCount v = 1 := by
  rfl

@[simp] theorem initIter_offsetIdx {V : Type*} [Fintype V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (yInit : V → ℤ) (v : V) :
    (initIter D P hpos yInit).offsetIdx v = 0 := by
  rfl

@[simp] theorem initIter_flight {V : Type*} [Fintype V] (D : Digraph V) (P : D.OutNeighborOrdering)
    (hpos : ∀ v, 0 < D.outDegree v) (yInit : V → ℤ) (v : V) :
    (initIter D P hpos yInit).flight v = some ((P v ⟨0, hpos v⟩).1, yInit v, 1) := by
  rfl

/-- Predicate expressing that node `j` receives at least one packet in flight at snapshot `s`. -/
def hasRx {V : Type*} (s : ConsensusIter V) (j : V) : Prop :=
  ∃ i : V, ∃ y z, s.flight i = some (j, y, z)

/-- Characterization of `hasRx` by existence of an incoming in-flight packet addressed to `j`. -/
theorem hasRx_iff {V : Type*} (s : ConsensusIter V) (j : V) :
    hasRx s j ↔ ∃ i : V, ∃ y z, s.flight i = some (j, y, z) :=
  .rfl

/-- Decidability of incoming packet receipt at node `j`. -/
instance instDecidableHasRx {V : Type*} [Fintype V] [DecidableEq V]
    (s : ConsensusIter V) (j : V) : Decidable (hasRx s j) :=
  decidable_of_iff
    (∃ i : V, (match s.flight i with | some (d, _, _) => decide (d = j) | none => false) = true)
    ⟨fun ⟨i, hi⟩ ↦ by
        cases hfi : s.flight i with
        | none => simp [hfi] at hi
        | some p =>
          rcases p with ⟨d, y, z⟩
          simp only [hfi, decide_eq_true_eq] at hi
          exact (hasRx_iff s j).mpr ⟨i, y, z, hi ▸ hfi⟩,
      fun h ↦ by
        obtain ⟨i, y, z, hfi⟩ := (hasRx_iff s j).mp h
        exact ⟨i, by simp [hfi]⟩⟩

/-- Total integer mass numerator received by node `j` from in-flight packets at snapshot `s`. -/
def rxY {V : Type*} [Fintype V] [DecidableEq V] (s : ConsensusIter V) (j : V) : ℤ :=
  ∑ i : V, match s.flight i with
    | some (d, y, _) => if d = j then y else 0
    | none => 0

/-- Definitional expansion of `rxY`. -/
theorem rxY_def {V : Type*} [Fintype V] [DecidableEq V] (s : ConsensusIter V) (j : V) :
    rxY s j = ∑ i : V, match s.flight i with
      | some (d, y, _) => if d = j then y else 0
      | none => 0 := by
  rfl

/-- Total integer weight denominator received by node `j` from in-flight packets at snapshot `s`.
-/
def rxZ {V : Type*} [Fintype V] [DecidableEq V] (s : ConsensusIter V) (j : V) : ℕ :=
  ∑ i : V, match s.flight i with
    | some (d, _, z) => if d = j then z else 0
    | none => 0

/-- Definitional expansion of `rxZ`. -/
theorem rxZ_def {V : Type*} [Fintype V] [DecidableEq V] (s : ConsensusIter V) (j : V) :
    rxZ s j = ∑ i : V, match s.flight i with
      | some (d, _, z) => if d = j then z else 0
      | none => 0 := by
  rfl

/-- If node `j` receives no packet at snapshot `s`, then `rxY s j = 0`. -/
theorem rxY_eq_zero_of_not_hasRx {V : Type*} [Fintype V] [DecidableEq V]
    {s : ConsensusIter V} {j : V} (h : ¬ hasRx s j) : rxY s j = 0 := by
  rw [rxY_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  cases hfi : s.flight i with
  | none => rfl
  | some p =>
    rcases p with ⟨d, y, z⟩
    dsimp only
    rw [ite_eq_right_iff]
    exact fun hd ↦ absurd ⟨i, y, z, hd ▸ hfi⟩ h

/-- If node `j` receives no packet at snapshot `s`, then `rxZ s j = 0`. -/
theorem rxZ_eq_zero_of_not_hasRx {V : Type*} [Fintype V] [DecidableEq V]
    {s : ConsensusIter V} {j : V} (h : ¬ hasRx s j) : rxZ s j = 0 := by
  rw [rxZ_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  cases hfi : s.flight i with
  | none => rfl
  | some p =>
    rcases p with ⟨d, y, z⟩
    dsimp only
    rw [ite_eq_right_iff]
    exact fun hd ↦ absurd ⟨i, y, z, hd ▸ hfi⟩ h

/-- Positive received weight implies receipt of at least one packet. -/
theorem hasRx_of_rxZ_pos {V : Type*} [Fintype V] [DecidableEq V]
    {s : ConsensusIter V} {j : V} (h : 0 < rxZ s j) : hasRx s j := by
  by_contra hnot
  rw [rxZ_eq_zero_of_not_hasRx hnot] at h
  exact Nat.lt_irrefl 0 h

/-- When every packet in flight carries positive weight, receiving a packet yields `0 < rxZ s j`.
-/
theorem rxZ_pos_of_hasRx {V : Type*} [Fintype V] [DecidableEq V]
    {s : ConsensusIter V} {j : V}
    (hpos : ∀ i d y z, s.flight i = some (d, y, z) → 0 < z) (hrx : hasRx s j) :
    0 < rxZ s j := by
  obtain ⟨i, y, z, hfi⟩ := hrx
  have hz : 0 < z := hpos i j y z hfi
  rw [rxZ_def]
  refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i, ?_⟩
  simp [hfi, hz]

/-- Sum of received `rxY` masses across all nodes equals the sum of in-flight `y` masses. -/
theorem sum_rxY {V : Type*} [Fintype V] [DecidableEq V] (s : ConsensusIter V) :
    ∑ j : V, rxY s j = ∑ i : V, match s.flight i with | some (_, y, _) => y | none => 0 := by
  simp_rw [rxY_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hfi : s.flight i with
  | none => simp
  | some p =>
    rcases p with ⟨d, y, z⟩
    simp

/-- Sum of received `rxZ` weights across all nodes equals the sum of in-flight `z` weights. -/
theorem sum_rxZ {V : Type*} [Fintype V] [DecidableEq V] (s : ConsensusIter V) :
    ∑ j : V, rxZ s j = ∑ i : V, match s.flight i with | some (_, _, z) => z | none => 0 := by
  simp_rw [rxZ_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hfi : s.flight i with
  | none => simp
  | some p =>
    rcases p with ⟨d, y, z⟩
    simp

/-- Event-triggering conditions `(C1)` and `(C2)` comparing candidate mass `(newY, newZ)` against
node `j`'s stored state `(stateY j, stateZ j)`. -/
def triggersCond {V : Type*} (s : ConsensusIter V) (j : V) (newY : ℤ) (newZ : ℕ) : Prop :=
  s.stateZ j < newZ ∨ (newZ = s.stateZ j ∧ s.stateY j ≤ newY)

/-- Characterization of the event-triggering conditions `(C1)` and `(C2)`. -/
@[simp] theorem triggersCond_iff {V : Type*} (s : ConsensusIter V) (j : V)
    (newY : ℤ) (newZ : ℕ) :
    triggersCond s j newY newZ ↔
      s.stateZ j < newZ ∨ (newZ = s.stateZ j ∧ s.stateY j ≤ newY) :=
  .rfl

/-- Decidability of the event-triggering conditions `(C1)` and `(C2)`. -/
instance instDecidableTriggersCond {V : Type*} (s : ConsensusIter V) (j : V)
    (newY : ℤ) (newZ : ℕ) : Decidable (triggersCond s j newY newZ) :=
  decidable_of_iff (s.stateZ j < newZ ∨ (newZ = s.stateZ j ∧ s.stateY j ≤ newY))
    (triggersCond_iff s j newY newZ).symm

/-- One synchronous iteration step of the event-triggered quantized mass summation protocol with
node- and event-indexed step offset function `stepOffset`. -/
noncomputable def stepIter {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (s : ConsensusIter V) : ConsensusIter V where
  bufY j :=
    if hasRx s j then
      if triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then 0
      else s.bufY j + rxY s j
    else s.bufY j
  bufZ j :=
    if hasRx s j then
      if triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then 0
      else s.bufZ j + rxZ s j
    else s.bufZ j
  stateY j :=
    if hasRx s j ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then
      s.bufY j + rxY s j + stepOffset j (s.offsetIdx j)
    else s.stateY j
  stateZ j :=
    if hasRx s j ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then
      s.bufZ j + rxZ s j
    else s.stateZ j
  txCount j :=
    if hasRx s j ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then
      s.txCount j + 1
    else s.txCount j
  offsetIdx j :=
    if hasRx s j ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then
      s.offsetIdx j + 1
    else s.offsetIdx j
  flight j :=
    if hasRx s j ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then
      some ((P j ⟨s.txCount j % D.outDegree j, Nat.mod_lt _ (hpos j)⟩).1,
        s.bufY j + rxY s j + stepOffset j (s.offsetIdx j),
        s.bufZ j + rxZ s j)
    else none

section StepIterAPI

/-- General projection of `bufY` after one protocol step. -/
theorem stepIter_bufY {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (s : ConsensusIter V) (j : V) :
    (stepIter D P hpos stepOffset s).bufY j =
      if hasRx s j then
        if triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then 0
        else s.bufY j + rxY s j
      else s.bufY j := by
  rfl

/-- General projection of `bufZ` after one protocol step. -/
theorem stepIter_bufZ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (s : ConsensusIter V) (j : V) :
    (stepIter D P hpos stepOffset s).bufZ j =
      if hasRx s j then
        if triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then 0
        else s.bufZ j + rxZ s j
      else s.bufZ j := by
  rfl

/-- General projection of `stateY` after one protocol step. -/
theorem stepIter_stateY {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (s : ConsensusIter V) (j : V) :
    (stepIter D P hpos stepOffset s).stateY j =
      if hasRx s j ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then
        s.bufY j + rxY s j + stepOffset j (s.offsetIdx j)
      else s.stateY j := by
  rfl

/-- General projection of `stateZ` after one protocol step. -/
theorem stepIter_stateZ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (s : ConsensusIter V) (j : V) :
    (stepIter D P hpos stepOffset s).stateZ j =
      if hasRx s j ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then
        s.bufZ j + rxZ s j
      else s.stateZ j := by
  rfl

/-- General projection of `txCount` after one protocol step. -/
theorem stepIter_txCount {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (s : ConsensusIter V) (j : V) :
    (stepIter D P hpos stepOffset s).txCount j =
      if hasRx s j ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then
        s.txCount j + 1
      else s.txCount j := by
  rfl

/-- General projection of `offsetIdx` after one protocol step. -/
theorem stepIter_offsetIdx {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (s : ConsensusIter V) (j : V) :
    (stepIter D P hpos stepOffset s).offsetIdx j =
      if hasRx s j ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then
        s.offsetIdx j + 1
      else s.offsetIdx j := by
  rfl

/-- General projection of `flight` after one protocol step. -/
theorem stepIter_flight {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (s : ConsensusIter V) (j : V) :
    (stepIter D P hpos stepOffset s).flight j =
      if hasRx s j ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then
        some ((P j ⟨s.txCount j % D.outDegree j, Nat.mod_lt _ (hpos j)⟩).1,
          s.bufY j + rxY s j + stepOffset j (s.offsetIdx j),
          s.bufZ j + rxZ s j)
      else none := by
  rfl

end StepIterAPI

section StepIterCases

theorem stepIter_bufY_of_rx_trigger {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hrx : hasRx s j)
    (htrig : triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).bufY j = 0 := by
  simp only [stepIter_bufY, hrx, htrig, ↓reduceIte]

theorem stepIter_bufZ_of_rx_trigger {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hrx : hasRx s j)
    (htrig : triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).bufZ j = 0 := by
  simp only [stepIter_bufZ, hrx, htrig, ↓reduceIte]

theorem stepIter_stateY_of_rx_trigger {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hrx : hasRx s j)
    (htrig : triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).stateY j =
      s.bufY j + rxY s j + stepOffset j (s.offsetIdx j) := by
  simp only [stepIter_stateY, hrx, htrig, and_self, ↓reduceIte]

theorem stepIter_stateZ_of_rx_trigger {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hrx : hasRx s j)
    (htrig : triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).stateZ j = s.bufZ j + rxZ s j := by
  simp only [stepIter_stateZ, hrx, htrig, and_self, ↓reduceIte]

theorem stepIter_txCount_of_rx_trigger {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hrx : hasRx s j)
    (htrig : triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).txCount j = s.txCount j + 1 := by
  simp only [stepIter_txCount, hrx, htrig, and_self, ↓reduceIte]

theorem stepIter_offsetIdx_of_rx_trigger {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hrx : hasRx s j)
    (htrig : triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).offsetIdx j = s.offsetIdx j + 1 := by
  simp only [stepIter_offsetIdx, hrx, htrig, and_self, ↓reduceIte]

theorem stepIter_flight_of_rx_trigger {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hrx : hasRx s j)
    (htrig : triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).flight j =
      some ((P j ⟨s.txCount j % D.outDegree j, Nat.mod_lt _ (hpos j)⟩).1,
        s.bufY j + rxY s j + stepOffset j (s.offsetIdx j),
        s.bufZ j + rxZ s j) := by
  simp only [stepIter_flight, hrx, htrig, and_self, ↓reduceIte]

theorem stepIter_bufY_of_rx_not_trigger {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hrx : hasRx s j)
    (hnot : ¬ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).bufY j = s.bufY j + rxY s j := by
  simp only [stepIter_bufY, hrx, hnot, ↓reduceIte]

theorem stepIter_bufZ_of_rx_not_trigger {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hrx : hasRx s j)
    (hnot : ¬ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).bufZ j = s.bufZ j + rxZ s j := by
  simp only [stepIter_bufZ, hrx, hnot, ↓reduceIte]

theorem stepIter_stateY_of_rx_not_trigger {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V}
    (hnot : ¬ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).stateY j = s.stateY j := by
  simp only [stepIter_stateY, hnot, and_false, ↓reduceIte]

theorem stepIter_stateZ_of_rx_not_trigger {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V}
    (hnot : ¬ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).stateZ j = s.stateZ j := by
  simp only [stepIter_stateZ, hnot, and_false, ↓reduceIte]

theorem stepIter_txCount_of_rx_not_trigger {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v)
    (stepOffset : V → ℕ → ℤ) {s : ConsensusIter V} {j : V}
    (hnot : ¬ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).txCount j = s.txCount j := by
  simp only [stepIter_txCount, hnot, and_false, ↓reduceIte]

theorem stepIter_offsetIdx_of_rx_not_trigger {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v)
    (stepOffset : V → ℕ → ℤ) {s : ConsensusIter V} {j : V}
    (hnot : ¬ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).offsetIdx j = s.offsetIdx j := by
  simp only [stepIter_offsetIdx, hnot, and_false, ↓reduceIte]

theorem stepIter_flight_of_rx_not_trigger {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V}
    (hnot : ¬ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)) :
    (stepIter D P hpos stepOffset s).flight j = none := by
  simp only [stepIter_flight, hnot, and_false, ↓reduceIte]

theorem stepIter_bufY_of_not_rx {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hnot : ¬ hasRx s j) :
    (stepIter D P hpos stepOffset s).bufY j = s.bufY j := by
  simp only [stepIter_bufY, hnot, ↓reduceIte]

theorem stepIter_bufZ_of_not_rx {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hnot : ¬ hasRx s j) :
    (stepIter D P hpos stepOffset s).bufZ j = s.bufZ j := by
  simp only [stepIter_bufZ, hnot, ↓reduceIte]

theorem stepIter_stateY_of_not_rx {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hnot : ¬ hasRx s j) :
    (stepIter D P hpos stepOffset s).stateY j = s.stateY j := by
  simp only [stepIter_stateY, hnot, false_and, ↓reduceIte]

theorem stepIter_stateZ_of_not_rx {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hnot : ¬ hasRx s j) :
    (stepIter D P hpos stepOffset s).stateZ j = s.stateZ j := by
  simp only [stepIter_stateZ, hnot, false_and, ↓reduceIte]

theorem stepIter_txCount_of_not_rx {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hnot : ¬ hasRx s j) :
    (stepIter D P hpos stepOffset s).txCount j = s.txCount j := by
  simp only [stepIter_txCount, hnot, false_and, ↓reduceIte]

theorem stepIter_offsetIdx_of_not_rx {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hnot : ¬ hasRx s j) :
    (stepIter D P hpos stepOffset s).offsetIdx j = s.offsetIdx j := by
  simp only [stepIter_offsetIdx, hnot, false_and, ↓reduceIte]

theorem stepIter_flight_of_not_rx {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} {j : V} (hnot : ¬ hasRx s j) :
    (stepIter D P hpos stepOffset s).flight j = none := by
  simp only [stepIter_flight, hnot, false_and, ↓reduceIte]

end StepIterCases

/-- Execution trace of the protocol at discrete step `k` with initial values `yInit` and step
offsets `stepOffset`. -/
noncomputable def runIter {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (k : ℕ) : ConsensusIter V :=
  (stepIter D P hpos stepOffset)^[k] (initIter D P hpos yInit)

theorem runIter_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (k : ℕ) :
    runIter D P hpos stepOffset yInit k =
      (stepIter D P hpos stepOffset)^[k] (initIter D P hpos yInit) := by
  rfl

@[simp] theorem runIter_zero {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) :
    runIter D P hpos stepOffset yInit 0 = initIter D P hpos yInit := by
  rfl

@[simp] theorem runIter_succ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (k : ℕ) :
    runIter D P hpos stepOffset yInit (k + 1) =
      stepIter D P hpos stepOffset (runIter D P hpos stepOffset yInit k) :=
  Function.iterate_succ_apply' _ k _

theorem runIter_add {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (k₁ k₂ : ℕ) :
    runIter D P hpos stepOffset yInit (k₁ + k₂) =
      (stepIter D P hpos stepOffset)^[k₁] (runIter D P hpos stepOffset yInit k₂) :=
  Function.iterate_add_apply _ k₁ k₂ _

end ProtocolDynamics

/-! ### Quantized Average Consensus and Non-Privacy Baseline -/

section ConsensusDefinition

/-- Quantized average consensus holds at snapshot `s` if every node's state `(stateY j, stateZ j)`
scales by some positive integer `α` to `(∑ l, y₀ l, Fintype.card V)`. -/
def ConsensusAtStep {V : Type*} [Fintype V] (y₀ : V → ℤ) (s : ConsensusIter V) : Prop :=
  ∀ j : V, ∃ α : ℕ, 0 < α ∧ s.stateY j * (α : ℤ) = ∑ l : V, y₀ l ∧
    s.stateZ j * α = Fintype.card V

theorem consensusAtStep_iff {V : Type*} [Fintype V] (y₀ : V → ℤ) (s : ConsensusIter V) :
    ConsensusAtStep y₀ s ↔
      ∀ j : V, ∃ α : ℕ, 0 < α ∧ s.stateY j * (α : ℤ) = ∑ l : V, y₀ l ∧
        s.stateZ j * α = Fintype.card V :=
  .rfl

/-- At a consensus snapshot, every node's state denominator is positive. -/
theorem ConsensusAtStep.stateZ_pos {V : Type*} [Fintype V] {y₀ : V → ℤ}
    {s : ConsensusIter V} (h : ConsensusAtStep y₀ s) (j : V) : 0 < s.stateZ j := by
  obtain ⟨α, _, _, hZ⟩ := h j
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [← hZ] at hcard
  exact Nat.pos_of_mul_pos_right hcard

/-- Rational state ratio equals the exact average of initial states whenever `ConsensusAtStep`
holds. -/
theorem ConsensusAtStep.rat_eq {V : Type*} [Fintype V] {y₀ : V → ℤ} {s : ConsensusIter V}
    (h : ConsensusAtStep y₀ s) (j : V) :
    (s.stateY j : ℚ) / (s.stateZ j : ℚ) = ((∑ l : V, y₀ l : ℤ) : ℚ) / (Fintype.card V : ℚ) := by
  obtain ⟨α, hα, hY, hZ⟩ := h j
  have hZpos : 0 < s.stateZ j := h.stateZ_pos j
  have hαq : (α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  have hZq : (s.stateZ j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hZpos.ne'
  have hcard : (Fintype.card V : ℚ) ≠ 0 := by
    rw [← hZ, Nat.cast_mul]
    exact mul_ne_zero hZq hαq
  have hYq : (s.stateY j : ℚ) * (α : ℚ) = ((∑ l : V, y₀ l : ℤ) : ℚ) := by
    exact_mod_cast hY
  have hZq' : (s.stateZ j : ℚ) * (α : ℚ) = (Fintype.card V : ℚ) := by
    exact_mod_cast hZ
  rw [div_eq_div_iff hZq hcard, ← hZq', ← hYq]
  ring

/-- A protocol run achieves quantized average consensus if `ConsensusAtStep y₀ (run k)` holds for
all `k ≥ k₀` from some finite time `k₀`. -/
def AchievesQuantizedConsensus {V : Type*} [Fintype V] (y₀ : V → ℤ)
    (run : ℕ → ConsensusIter V) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, ConsensusAtStep y₀ (run k)

theorem achievesQuantizedConsensus_iff {V : Type*} [Fintype V] (y₀ : V → ℤ)
    (run : ℕ → ConsensusIter V) :
    AchievesQuantizedConsensus y₀ run ↔ ∃ k₀ : ℕ, ∀ k ≥ k₀, ConsensusAtStep y₀ (run k) :=
  .rfl

/-- A protocol run achieves quantized average consensus within `bound` steps if `ConsensusAtStep`
holds from some `k₀ ≤ bound` onward. -/
def AchievesQuantizedConsensusWithin {V : Type*} [Fintype V] (y₀ : V → ℤ)
    (run : ℕ → ConsensusIter V) (bound : ℕ) : Prop :=
  ∃ k₀ ≤ bound, ∀ k ≥ k₀, ConsensusAtStep y₀ (run k)

theorem achievesQuantizedConsensusWithin_iff {V : Type*} [Fintype V] (y₀ : V → ℤ)
    (run : ℕ → ConsensusIter V) (bound : ℕ) :
    AchievesQuantizedConsensusWithin y₀ run bound ↔
      ∃ k₀ ≤ bound, ∀ k ≥ k₀, ConsensusAtStep y₀ (run k) :=
  .rfl

/-- Bounded-time quantized average consensus implies eventual quantized average consensus. -/
theorem AchievesQuantizedConsensusWithin.achievesQuantizedConsensus {V : Type*} [Fintype V]
    {y₀ : V → ℤ} {run : ℕ → ConsensusIter V} {bound : ℕ}
    (h : AchievesQuantizedConsensusWithin y₀ run bound) :
    AchievesQuantizedConsensus y₀ run :=
  let ⟨k₀, _, hk⟩ := h
  ⟨k₀, hk⟩

/-- Underlying non-privacy-preserving deterministic mass summation run (`stepOffset := 0`). -/
noncomputable def baselineRun {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (y₀ : V → ℤ) (k : ℕ) :
    ConsensusIter V :=
  runIter D P hpos (fun _ _ ↦ 0) y₀ k

theorem baselineRun_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (y₀ : V → ℤ) (k : ℕ) :
    baselineRun D P hpos y₀ k = runIter D P hpos (fun _ _ ↦ 0) y₀ k := by
  rfl

end ConsensusDefinition

/-! ### Algorithm 1: Event-Based Offset Privacy-Preserving Protocol -/

section Algorithm1

/-- Admissibility of Algorithm 1 offset schedules `(L, uSeq)` for nodes in `Vp`. -/
def IsValidAlg1Offsets {V : Type*} [Fintype V] (D : Digraph V) (Vp : Set V)
    (L : V → ℕ) (uSeq : V → ℕ → ℤ) : Prop :=
  ∀ j ∈ Vp,
    D.outDegree j ≤ L j ∧
      (∀ l ≤ L j, 0 ≤ uSeq j l) ∧
      (∀ l, L j < l → uSeq j l = 0) ∧
      0 < ∑ l ∈ Finset.range (L j + 1), uSeq j l

theorem isValidAlg1Offsets_iff {V : Type*} [Fintype V] (D : Digraph V) (Vp : Set V)
    (L : V → ℕ) (uSeq : V → ℕ → ℤ) :
    IsValidAlg1Offsets D Vp L uSeq ↔
      ∀ j ∈ Vp,
        D.outDegree j ≤ L j ∧
          (∀ l ≤ L j, 0 ≤ uSeq j l) ∧
          (∀ l, L j < l → uSeq j l = 0) ∧
          0 < ∑ l ∈ Finset.range (L j + 1), uSeq j l :=
  .rfl

/-- Strict admissibility of Algorithm 1 offset schedules requiring strictly positive offsets on
`0, ..., L j`. -/
def IsStrictAlg1Offsets {V : Type*} [Fintype V] (D : Digraph V) (Vp : Set V)
    (L : V → ℕ) (uSeq : V → ℕ → ℤ) : Prop :=
  ∀ j ∈ Vp,
    D.outDegree j ≤ L j ∧
      (∀ l ≤ L j, 0 < uSeq j l) ∧
      (∀ l, L j < l → uSeq j l = 0)

theorem isStrictAlg1Offsets_iff {V : Type*} [Fintype V] (D : Digraph V) (Vp : Set V)
    (L : V → ℕ) (uSeq : V → ℕ → ℤ) :
    IsStrictAlg1Offsets D Vp L uSeq ↔
      ∀ j ∈ Vp,
        D.outDegree j ≤ L j ∧
          (∀ l ≤ L j, 0 < uSeq j l) ∧
          (∀ l, L j < l → uSeq j l = 0) :=
  .rfl

/-- Strict Algorithm 1 offset admissibility implies weak admissibility. -/
theorem IsStrictAlg1Offsets.isValid {V : Type*} [Fintype V] {D : Digraph V} {Vp : Set V}
    {L : V → ℕ} {uSeq : V → ℕ → ℤ} (h : IsStrictAlg1Offsets D Vp L uSeq) :
    IsValidAlg1Offsets D Vp L uSeq := by
  intro j hj
  obtain ⟨hL, hpos, hzero⟩ := h j hj
  refine ⟨hL, fun l hl ↦ (hpos l hl).le, hzero, ?_⟩
  refine Finset.sum_pos' (fun l hl ↦ (hpos l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).le)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), hpos 0 (Nat.zero_le _)⟩

/-- Initial negative offset `u_j = - ∑_{l=0}^{L_j} u_j[l]` injected by node `j` in Algorithm 1.
-/
def alg1UInit {V : Type*} (L : V → ℕ) (uSeq : V → ℕ → ℤ) (j : V) : ℤ :=
  - ∑ l ∈ Finset.range (L j + 1), uSeq j l

theorem alg1UInit_def {V : Type*} (L : V → ℕ) (uSeq : V → ℕ → ℤ) (j : V) :
    alg1UInit L uSeq j = - ∑ l ∈ Finset.range (L j + 1), uSeq j l := by
  rfl

/-- Under valid Algorithm 1 offsets, every node `j ∈ Vp` chooses initial offset `u_j ≤ -1`. -/
theorem alg1UInit_le_neg_one {V : Type*} [Fintype V] {D : Digraph V} {Vp : Set V}
    {L : V → ℕ} {uSeq : V → ℕ → ℤ} (h : IsValidAlg1Offsets D Vp L uSeq)
    {j : V} (hj : j ∈ Vp) : alg1UInit L uSeq j ≤ -1 := by
  have hsum := (h j hj).2.2.2
  rw [alg1UInit_def]
  omega

/-- Under strict Algorithm 1 offsets, `alg1UInit L uSeq j ≤ -(L j + 1)`. -/
theorem IsStrictAlg1Offsets.alg1UInit_le_neg_add_one {V : Type*} [Fintype V] {D : Digraph V}
    {Vp : Set V} {L : V → ℕ} {uSeq : V → ℕ → ℤ} (h : IsStrictAlg1Offsets D Vp L uSeq)
    {j : V} (hj : j ∈ Vp) : alg1UInit L uSeq j ≤ -((L j : ℤ) + 1) := by
  have hpos := (h j hj).2.1
  have hle : ∑ l ∈ Finset.range (L j + 1), (1 : ℤ) ≤ ∑ l ∈ Finset.range (L j + 1), uSeq j l :=
    Finset.sum_le_sum fun l hl ↦ hpos l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hle
  rw [alg1UInit_def]
  omega

/-- Under strict Algorithm 1 offsets, every node `j ∈ Vp` satisfies `u_j ≤ -D.outDegree j`. -/
theorem IsStrictAlg1Offsets.alg1UInit_le {V : Type*} [Fintype V] {D : Digraph V}
    {Vp : Set V} {L : V → ℕ} {uSeq : V → ℕ → ℤ} (h : IsStrictAlg1Offsets D Vp L uSeq)
    {j : V} (hj : j ∈ Vp) : alg1UInit L uSeq j ≤ -(D.outDegree j : ℤ) := by
  have hL : D.outDegree j ≤ L j := (h j hj).1
  have h1 := h.alg1UInit_le_neg_add_one hj
  omega

/-- Initial distorted mass `y_j[0] + u_j` for `j ∈ Vp` (and `y_j[0]` otherwise) in Algorithm 1. -/
noncomputable def alg1YInit {V : Type*} (Vp : Set V) (L : V → ℕ) (uSeq : V → ℕ → ℤ)
    (y₀ : V → ℤ) (j : V) : ℤ := by
  classical
  exact if j ∈ Vp then y₀ j + alg1UInit L uSeq j else y₀ j

theorem alg1YInit_mem {V : Type*} (Vp : Set V) (L : V → ℕ) (uSeq : V → ℕ → ℤ)
    (y₀ : V → ℤ) {j : V} (hj : j ∈ Vp) :
    alg1YInit Vp L uSeq y₀ j = y₀ j + alg1UInit L uSeq j := by
  classical simp only [alg1YInit, hj, ↓reduceIte]

theorem alg1YInit_notMem {V : Type*} (Vp : Set V) (L : V → ℕ) (uSeq : V → ℕ → ℤ)
    (y₀ : V → ℤ) {j : V} (hj : j ∉ Vp) :
    alg1YInit Vp L uSeq y₀ j = y₀ j := by
  classical simp only [alg1YInit, hj, ↓reduceIte]

/-- Event-triggered step offset added at trigger index `idx` in Algorithm 1 (`uSeq j idx` for
`j ∈ Vp`, and `0` otherwise). -/
noncomputable def alg1StepOffset {V : Type*} (Vp : Set V) (uSeq : V → ℕ → ℤ)
    (j : V) (idx : ℕ) : ℤ := by
  classical
  exact if j ∈ Vp then uSeq j idx else 0

theorem alg1StepOffset_mem {V : Type*} (Vp : Set V) (uSeq : V → ℕ → ℤ)
    {j : V} (hj : j ∈ Vp) (idx : ℕ) :
    alg1StepOffset Vp uSeq j idx = uSeq j idx := by
  classical simp only [alg1StepOffset, hj, ↓reduceIte]

theorem alg1StepOffset_notMem {V : Type*} (Vp : Set V) (uSeq : V → ℕ → ℤ)
    {j : V} (hj : j ∉ Vp) (idx : ℕ) :
    alg1StepOffset Vp uSeq j idx = 0 := by
  classical simp only [alg1StepOffset, hj, ↓reduceIte]

/-- Execution trace of Algorithm 1 at step `k`. -/
noncomputable def alg1Run {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (Vp : Set V)
    (L : V → ℕ) (uSeq : V → ℕ → ℤ) (y₀ : V → ℤ) (k : ℕ) : ConsensusIter V :=
  runIter D P hpos (alg1StepOffset Vp uSeq) (alg1YInit Vp L uSeq y₀) k

theorem alg1Run_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (Vp : Set V)
    (L : V → ℕ) (uSeq : V → ℕ → ℤ) (y₀ : V → ℤ) (k : ℕ) :
    alg1Run D P hpos Vp L uSeq y₀ k =
      runIter D P hpos (alg1StepOffset Vp uSeq) (alg1YInit Vp L uSeq y₀) k := by
  rfl

end Algorithm1

/-! ### Algorithm 2: Initial Zero-Sum Offset Privacy-Preserving Protocol -/

section Algorithm2

/-- Admissibility of Algorithm 2 edge-offset choices: ordinary nodes (neither in `Vp` nor `Vc`)
inject zero offsets on all outgoing edges, while nodes in `Vp` and curious nodes in `Vc` may
follow Algorithm 2 with arbitrary integer offsets. -/
def IsValidAlg2Offsets {V : Type*} (Vp Vc : Set V) (uEdge : V → V → ℤ) : Prop :=
  ∀ i ∉ Vp ∪ Vc, ∀ j, uEdge i j = 0

theorem isValidAlg2Offsets_iff {V : Type*} (Vp Vc : Set V) (uEdge : V → V → ℤ) :
    IsValidAlg2Offsets Vp Vc uEdge ↔ ∀ i ∉ Vp ∪ Vc, ∀ j, uEdge i j = 0 :=
  .rfl

/-- Initial outgoing zero-sum balancing offset `u_j = - ∑_{l ∈ N_j^+} u_j^{(l)}` in Algorithm 2.
-/
noncomputable def alg2UInit {V : Type*} [Fintype V] (D : Digraph V) (uEdge : V → V → ℤ)
    (j : V) : ℤ := by
  classical
  exact - ∑ l : V, if D.Adj j l then uEdge j l else 0

section Alg2UInitAPI

theorem alg2UInit_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (uEdge : V → V → ℤ) (j : V) :
    alg2UInit D uEdge j = - ∑ l : V, if D.Adj j l then uEdge j l else 0 := by
  classical
  dsimp only [alg2UInit]
  refine neg_inj.mpr (Finset.sum_congr rfl fun l _ ↦ ?_)
  by_cases h : D.Adj j l <;> simp [h]

end Alg2UInitAPI

/-- Initial distorted mass `\tilde{y}_j[0] = y_j[0] + u_j + ∑_{i ∈ N_j^-} u_i^{(j)}` in
Algorithm 2. -/
noncomputable def alg2YInit {V : Type*} [Fintype V] (D : Digraph V) (uEdge : V → V → ℤ)
    (y₀ : V → ℤ) (j : V) : ℤ := by
  classical
  exact y₀ j + alg2UInit D uEdge j + ∑ i : V, if D.Adj i j then uEdge i j else 0

section Alg2YInitAPI

theorem alg2YInit_def {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (uEdge : V → V → ℤ) (y₀ : V → ℤ) (j : V) :
    alg2YInit D uEdge y₀ j =
      y₀ j + alg2UInit D uEdge j + ∑ i : V, if D.Adj i j then uEdge i j else 0 := by
  classical
  dsimp only [alg2YInit]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : D.Adj i j <;> simp [h]

end Alg2YInitAPI

/-- Execution trace of Algorithm 2 at step `k`. -/
noncomputable def alg2Run {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (uEdge : V → V → ℤ)
    (y₀ : V → ℤ) (k : ℕ) : ConsensusIter V :=
  runIter D P hpos (fun _ _ ↦ 0) (alg2YInit D uEdge y₀) k

theorem alg2Run_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (uEdge : V → V → ℤ)
    (y₀ : V → ℤ) (k : ℕ) :
    alg2Run D P hpos uEdge y₀ k = runIter D P hpos (fun _ _ ↦ 0) (alg2YInit D uEdge y₀) k := by
  rfl

end Algorithm2

/-! ### Curious-Node Observations and Privacy Preservation -/

section PrivacyPredicates

/-- Packet transmission from node `i` visible to the colluding curious set `Vc`, recording
`(d, y, z)` iff either the sender `i ∈ Vc` or receiver `d ∈ Vc`. -/
noncomputable def curiousFlight {V : Type*} (Vc : Set V) (i : V) :
    Option (V × ℤ × ℕ) → Option (V × ℤ × ℕ)
  | none => none
  | some (d, y, z) => by
    classical
    exact if i ∈ Vc ∨ d ∈ Vc then some (d, y, z) else none

@[simp] theorem curiousFlight_none {V : Type*} (Vc : Set V) (i : V) :
    curiousFlight Vc i none = none := by
  rfl

section CuriousFlightAPI

theorem curiousFlight_some {V : Type*} (Vc : Set V) (i d : V) (y : ℤ) (z : ℕ)
    [Decidable (i ∈ Vc ∨ d ∈ Vc)] :
    curiousFlight Vc i (some (d, y, z)) =
      if i ∈ Vc ∨ d ∈ Vc then some (d, y, z) else none := by
  classical
  dsimp only [curiousFlight]
  by_cases h : i ∈ Vc ∨ d ∈ Vc <;> simp [h]

end CuriousFlightAPI

theorem curiousFlight_some_of_mem {V : Type*} (Vc : Set V) {i d : V} (y : ℤ) (z : ℕ)
    (h : i ∈ Vc ∨ d ∈ Vc) :
    curiousFlight Vc i (some (d, y, z)) = some (d, y, z) := by
  classical simp only [curiousFlight_some, h, ↓reduceIte]

theorem curiousFlight_some_of_notMem {V : Type*} (Vc : Set V) {i d : V} (y : ℤ) (z : ℕ)
    (h : i ∉ Vc ∧ d ∉ Vc) :
    curiousFlight Vc i (some (d, y, z)) = none := by
  classical simp only [curiousFlight_some, not_or.mpr h, ↓reduceIte]

/-- Indistinguishability of two Algorithm 1 parameter configurations to colluding curious nodes `Vc`
(matching curious initial values, global sum, and all curious-visible packets at every step). -/
def SameCuriousObsAlg1 {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (Vp Vc : Set V)
    (L : V → ℕ) (uSeq : V → ℕ → ℤ) (y₀ : V → ℤ)
    (L' : V → ℕ) (uSeq' : V → ℕ → ℤ) (y₀' : V → ℤ) : Prop :=
  (∀ c ∈ Vc, y₀' c = y₀ c) ∧
    (∑ v : V, y₀' v = ∑ v : V, y₀ v) ∧
    (∀ k i, curiousFlight Vc i ((alg1Run D P hpos Vp L' uSeq' y₀' k).flight i) =
      curiousFlight Vc i ((alg1Run D P hpos Vp L uSeq y₀ k).flight i))

theorem sameCuriousObsAlg1_iff {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (Vp Vc : Set V)
    (L : V → ℕ) (uSeq : V → ℕ → ℤ) (y₀ : V → ℤ)
    (L' : V → ℕ) (uSeq' : V → ℕ → ℤ) (y₀' : V → ℤ) :
    SameCuriousObsAlg1 D P hpos Vp Vc L uSeq y₀ L' uSeq' y₀' ↔
      (∀ c ∈ Vc, y₀' c = y₀ c) ∧
        (∑ v : V, y₀' v = ∑ v : V, y₀ v) ∧
        (∀ k i, curiousFlight Vc i ((alg1Run D P hpos Vp L' uSeq' y₀' k).flight i) =
          curiousFlight Vc i ((alg1Run D P hpos Vp L uSeq y₀ k).flight i)) :=
  .rfl

/-- Privacy preservation for node `j` under Algorithm 1 with admissible offset schedules. -/
def PreservesPrivacyAlg1 {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (Vp Vc : Set V)
    (L : V → ℕ) (uSeq : V → ℕ → ℤ) (y₀ : V → ℤ) (j : V) : Prop :=
  ∃ L' uSeq' y₀',
    IsValidAlg1Offsets D Vp L' uSeq' ∧
    SameCuriousObsAlg1 D P hpos Vp Vc L uSeq y₀ L' uSeq' y₀' ∧
    y₀' j ≠ y₀ j

theorem preservesPrivacyAlg1_iff {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (Vp Vc : Set V)
    (L : V → ℕ) (uSeq : V → ℕ → ℤ) (y₀ : V → ℤ) (j : V) :
    PreservesPrivacyAlg1 D P hpos Vp Vc L uSeq y₀ j ↔
      ∃ L' uSeq' y₀',
        IsValidAlg1Offsets D Vp L' uSeq' ∧
        SameCuriousObsAlg1 D P hpos Vp Vc L uSeq y₀ L' uSeq' y₀' ∧
        y₀' j ≠ y₀ j :=
  .rfl

/-- Privacy preservation for node `j` under Algorithm 1 with strictly positive step offsets. -/
def PreservesPrivacyAlg1Strict {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (Vp Vc : Set V)
    (L : V → ℕ) (uSeq : V → ℕ → ℤ) (y₀ : V → ℤ) (j : V) : Prop :=
  ∃ L' uSeq' y₀',
    IsStrictAlg1Offsets D Vp L' uSeq' ∧
    SameCuriousObsAlg1 D P hpos Vp Vc L uSeq y₀ L' uSeq' y₀' ∧
    y₀' j ≠ y₀ j

theorem preservesPrivacyAlg1Strict_iff {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (Vp Vc : Set V)
    (L : V → ℕ) (uSeq : V → ℕ → ℤ) (y₀ : V → ℤ) (j : V) :
    PreservesPrivacyAlg1Strict D P hpos Vp Vc L uSeq y₀ j ↔
      ∃ L' uSeq' y₀',
        IsStrictAlg1Offsets D Vp L' uSeq' ∧
        SameCuriousObsAlg1 D P hpos Vp Vc L uSeq y₀ L' uSeq' y₀' ∧
        y₀' j ≠ y₀ j :=
  .rfl

/-- Strict Algorithm 1 privacy preservation implies weak Algorithm 1 privacy preservation. -/
theorem PreservesPrivacyAlg1Strict.preservesPrivacyAlg1 {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {P : D.OutNeighborOrdering} {hpos : ∀ v, 0 < D.outDegree v} {Vp Vc : Set V}
    {L : V → ℕ} {uSeq : V → ℕ → ℤ} {y₀ : V → ℤ} {j : V}
    (h : PreservesPrivacyAlg1Strict D P hpos Vp Vc L uSeq y₀ j) :
    PreservesPrivacyAlg1 D P hpos Vp Vc L uSeq y₀ j :=
  let ⟨L', uSeq', y₀', hS, hObs, hne⟩ := h
  ⟨L', uSeq', y₀', hS.isValid, hObs, hne⟩

/-- Indistinguishability of two Algorithm 2 configurations to colluding curious nodes `Vc`. -/
def SameCuriousObsAlg2 {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (Vc : Set V)
    (uEdge : V → V → ℤ) (y₀ : V → ℤ) (uEdge' : V → V → ℤ) (y₀' : V → ℤ) : Prop :=
  (∀ c ∈ Vc, y₀' c = y₀ c) ∧
    (∑ v : V, y₀' v = ∑ v : V, y₀ v) ∧
    (∀ i l, (i ∈ Vc ∨ l ∈ Vc) → uEdge' i l = uEdge i l) ∧
    (∀ k i, curiousFlight Vc i ((alg2Run D P hpos uEdge' y₀' k).flight i) =
      curiousFlight Vc i ((alg2Run D P hpos uEdge y₀ k).flight i))

theorem sameCuriousObsAlg2_iff {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (Vc : Set V)
    (uEdge : V → V → ℤ) (y₀ : V → ℤ) (uEdge' : V → V → ℤ) (y₀' : V → ℤ) :
    SameCuriousObsAlg2 D P hpos Vc uEdge y₀ uEdge' y₀' ↔
      (∀ c ∈ Vc, y₀' c = y₀ c) ∧
        (∑ v : V, y₀' v = ∑ v : V, y₀ v) ∧
        (∀ i l, (i ∈ Vc ∨ l ∈ Vc) → uEdge' i l = uEdge i l) ∧
        (∀ k i, curiousFlight Vc i ((alg2Run D P hpos uEdge' y₀' k).flight i) =
          curiousFlight Vc i ((alg2Run D P hpos uEdge y₀ k).flight i)) :=
  .rfl

/-- Privacy preservation for node `j` under Algorithm 2. -/
def PreservesPrivacyAlg2 {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (Vp Vc : Set V)
    (uEdge : V → V → ℤ) (y₀ : V → ℤ) (j : V) : Prop :=
  ∃ uEdge' y₀',
    IsValidAlg2Offsets Vp Vc uEdge' ∧
    SameCuriousObsAlg2 D P hpos Vc uEdge y₀ uEdge' y₀' ∧
    y₀' j ≠ y₀ j

theorem preservesPrivacyAlg2_iff {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (Vp Vc : Set V)
    (uEdge : V → V → ℤ) (y₀ : V → ℤ) (j : V) :
    PreservesPrivacyAlg2 D P hpos Vp Vc uEdge y₀ j ↔
      ∃ uEdge' y₀',
        IsValidAlg2Offsets Vp Vc uEdge' ∧
        SameCuriousObsAlg2 D P hpos Vc uEdge y₀ uEdge' y₀' ∧
        y₀' j ≠ y₀ j :=
  .rfl

end PrivacyPredicates

end Papers.arxiv_2102_06778
