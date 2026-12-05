module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Cassez, Joanne Fuller, Aditya
   Asgaonkar, "Formal Verification of the Ethereum 2.0 Beacon Chain", arXiv:2110.12909,
   https://arxiv.org/abs/2110.12909. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import CslibFrontier.DataStructure.StateTransition
public import CslibFrontier.DataStructure.StateTransition.Hoare
public import CslibFrontier.DataStructure.StateTransition.Refinement
public import Papers.arxiv_2110_12909.Defs

/-!
# Beacon Chain State Transition and Functional Refinement (`arXiv:2110.12909`, §3)

This module formalizes the Beacon Chain state transition machine (`eq-st`, `main.tex:534`), the
defensive exception semantics `[S1]` (`main.tex:459, 576-589`), the Python reference implementation
(Listing `algo-state`, `main.tex:550-567`), and the synthesized functional specification and Dafny
verification contract (Listing `algo-dafny1`, `main.tex:690-738`).

## Main definitions

* `nextSlot`, `forwardStateToSlot`, `updateBlock`, `stateTransitionSpecFn`: synthesized functional
  decomposition (`main.tex:709, 735-737`).
* `processSlotChecked`, `processSlotsChecked`, `processBlockChecked`, `stateTransitionChecked`,
  `stateTransitionDefensive`: checked stepwise implementation with explicit `[S1]` error handling.
* `IsValidBlock`: Dafny block-compatibility precondition `isValidBlock(s, b)` (`main.tex:707`).
* `beaconLTS`: `Cslib.LTS` model of `eq-st` (`s_0 →^{b_0} s_1 →^{b_1} ...`).
* `beaconFuncSpec`, `beaconImplSpec`: `Cslib.DataStructure.StateTransitionSpec` models of the
  functional specification and imperative implementation.

## Main results

* `stateTransitionChecked_ok`: absence of runtime errors (no failed assertions, `uint64`
  overflow/underflow, or out-of-bounds accesses) and functional equivalence with
  `updateBlock (forwardStateToSlot (nextSlot s) b.slot) b` (`main.tex:709`).
* `stateTransition_slot_eq`, `stateTransition_parentRoot_eq`,
  `stateTransition_validators_balances_eq`, `stateTransition_preserves_valid`,
  `stateTransition_stateRoot_eq`: all postconditions and assertions of Listing `algo-dafny1`
  (`main.tex:712-728`).
* `beaconLTS_deterministic`, `beaconLTS_mtrInv_valid`, `beaconLTS_mtr_slot_mono`: deterministic
  trace semantics and multi-step invariant preservation for `eq-st`.
* `beaconStateTransition_hoare` and `beaconImplRefinesFunc`: `CslibFrontier` Hoare contract and
  `Refinement` transferring functional specification properties to the imperative implementation
  (`main.tex:673, 737`).
-/

public section

namespace Papers.arxiv_2110_12909

universe u v

/-! ## Functional specification decomposition (`nextSlot`, `forwardStateToSlot`, `updateBlock`) -/

/-- Single-slot functional specification `nextSlot(s)` (`main.tex:709, 736`): fills an unfilled
`latestBlockHeader.stateRoot` with `H.hashState s`, increments `slot` by `1`, and rotates epoch
attestations on epoch boundaries `(s.slot + 1) % SLOTS_PER_EPOCH = 0`. -/
def nextSlot {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) : BeaconState Root :=
  let hdr :=
    if s.latestBlockHeader.stateRoot = H.zeroRoot then
      { s.latestBlockHeader with stateRoot := H.hashState s }
    else
      s.latestBlockHeader
  let next := s.slot + 1
  if next % slotsPerEpoch = 0 then
    { s with
      slot := next
      latestBlockHeader := hdr
      previousEpochAttestations := s.currentEpochAttestations
      currentEpochAttestations := [] }
  else
    { s with
      slot := next
      latestBlockHeader := hdr }

/-- `nextSlot` advances `slot` by exactly `1`. -/
@[simp]
theorem nextSlot_slot {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) :
    (nextSlot H s).slot = s.slot + 1 := by
  unfold nextSlot
  dsimp only
  split_ifs <;> rfl

/-- `nextSlot` leaves the validator registry unchanged. -/
@[simp]
theorem nextSlot_validators {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) :
    (nextSlot H s).validators = s.validators := by
  unfold nextSlot
  dsimp only
  split_ifs <;> rfl

/-- `nextSlot` leaves the balances list unchanged. -/
@[simp]
theorem nextSlot_balances {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) :
    (nextSlot H s).balances = s.balances := by
  unfold nextSlot
  dsimp only
  split_ifs <;> rfl

/-- When `latestBlockHeader.stateRoot = zeroRoot`, `nextSlot` caches `H.hashState s` into it. -/
theorem nextSlot_latestBlockHeader_of_eq_zero {Root : Type u} [DecidableEq Root]
    (H : HashConfig Root) (s : BeaconState Root)
    (hz : s.latestBlockHeader.stateRoot = H.zeroRoot) :
    (nextSlot H s).latestBlockHeader =
      { s.latestBlockHeader with stateRoot := H.hashState s } := by
  unfold nextSlot
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
  split_ifs <;> rfl

/-- When `latestBlockHeader.stateRoot ≠ zeroRoot`, `nextSlot` leaves `latestBlockHeader`
unchanged. -/
theorem nextSlot_latestBlockHeader_of_ne_zero {Root : Type u} [DecidableEq Root]
    (H : HashConfig Root) (s : BeaconState Root)
    (hnz : s.latestBlockHeader.stateRoot ≠ H.zeroRoot) :
    (nextSlot H s).latestBlockHeader = s.latestBlockHeader := by
  unfold nextSlot
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnz)]
  split_ifs <;> rfl

/-- After `nextSlot`, `latestBlockHeader.stateRoot` is always distinct from `zeroRoot`. -/
theorem nextSlot_latestBlockHeader_stateRoot_ne_zero {Root : Type u} [DecidableEq Root]
    (H : HashConfig Root) (s : BeaconState Root) :
    (nextSlot H s).latestBlockHeader.stateRoot ≠ H.zeroRoot := by
  by_cases hz : s.latestBlockHeader.stateRoot = H.zeroRoot
  · rw [nextSlot_latestBlockHeader_of_eq_zero H s hz]
    exact H.hashState_ne_zero s
  · rw [nextSlot_latestBlockHeader_of_ne_zero H s hz]
    exact hz

/-- `nextSlot` preserves `latestBlockHeader.slot`. -/
@[simp]
theorem nextSlot_latestBlockHeader_slot {Root : Type u} [DecidableEq Root]
    (H : HashConfig Root) (s : BeaconState Root) :
    (nextSlot H s).latestBlockHeader.slot = s.latestBlockHeader.slot := by
  by_cases hz : s.latestBlockHeader.stateRoot = H.zeroRoot
  · rw [nextSlot_latestBlockHeader_of_eq_zero H s hz]
  · rw [nextSlot_latestBlockHeader_of_ne_zero H s hz]

/-- `nextSlot` preserves `IsValidStateEpochAttestations`. -/
theorem nextSlot_preserves_epoch_attestations {Root : Type u} [DecidableEq Root]
    (H : HashConfig Root) {s : BeaconState Root} (h : IsValidStateEpochAttestations s) :
    IsValidStateEpochAttestations (nextSlot H s) := by
  unfold nextSlot
  dsimp only
  by_cases hbd : (s.slot + 1) % slotsPerEpoch = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbd)]
    have hepoch : computeEpochAtSlot (s.slot + 1) = computeEpochAtSlot s.slot + 1 :=
      computeEpochAtSlot_succ_of_eq_zero hbd
    refine ⟨?_, ?_, ?_⟩
    · intro att hatt
      simp at hatt
    · intro hzero
      dsimp only at hzero
      omega
    · intro _ att hatt
      have hcur := h.current_valid att hatt
      have hsub : computeEpochAtSlot (s.slot + 1) - 1 = computeEpochAtSlot s.slot := by omega
      rw [hsub]
      exact hcur.mono_slot (Nat.le_succ s.slot)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbd)]
    have hepoch : computeEpochAtSlot (s.slot + 1) = computeEpochAtSlot s.slot :=
      computeEpochAtSlot_succ_of_ne_zero hbd
    refine ⟨?_, ?_, ?_⟩
    · intro att hatt
      rw [hepoch]
      exact (h.current_valid att hatt).mono_slot (Nat.le_succ s.slot)
    · intro hzero
      rw [hepoch] at hzero
      exact h.prev_empty_at_zero hzero
    · intro hpos att hatt
      rw [hepoch] at hpos ⊢
      exact (h.prev_valid hpos att hatt).mono_slot (Nat.le_succ s.slot)

/-- `nextSlot` preserves `ValidBeaconState` provided `s.slot + 1 < uint64Size`. -/
theorem nextSlot_preserves_valid {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    {s : BeaconState Root} (h : ValidBeaconState s) (hslot : s.slot + 1 < uint64Size) :
    ValidBeaconState (nextSlot H s) where
  validators_balances_eq := by
    rw [nextSlot_validators, nextSlot_balances]
    exact h.validators_balances_eq
  epoch_attestations_valid := nextSlot_preserves_epoch_attestations H h.epoch_attestations_valid
  slot_lt_uint64 := by
    rw [nextSlot_slot]
    exact hslot
  balances_lt_uint64 := by
    rw [nextSlot_balances]
    exact h.balances_lt_uint64
  latestHeader_slot_le := by
    rw [nextSlot_latestBlockHeader_slot, nextSlot_slot]
    exact Nat.le_trans h.latestHeader_slot_le (Nat.le_succ s.slot)

/-- Functional slot-forwarding specification `forwardStateToSlot(s, targetSlot)` (`main.tex:709,
736`), proved terminating via the strictly decreasing variant `targetSlot - s.slot`. -/
def forwardStateToSlot {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (targetSlot : ℕ) : BeaconState Root :=
  if _h : s.slot < targetSlot then
    forwardStateToSlot H (nextSlot H s) targetSlot
  else
    s
termination_by targetSlot - s.slot
decreasing_by
  rw [nextSlot_slot]
  omega

/-- Unfolding equation when `targetSlot ≤ s.slot`. -/
theorem forwardStateToSlot_of_le {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) {targetSlot : ℕ} (hle : targetSlot ≤ s.slot) :
    forwardStateToSlot H s targetSlot = s := by
  rw [forwardStateToSlot]
  simp only [Nat.not_lt.mpr hle, ↓reduceDIte]

/-- Unfolding equation when `s.slot < targetSlot`. -/
theorem forwardStateToSlot_of_lt {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) {targetSlot : ℕ} (hlt : s.slot < targetSlot) :
    forwardStateToSlot H s targetSlot = forwardStateToSlot H (nextSlot H s) targetSlot := by
  rw [forwardStateToSlot]
  simp only [hlt, ↓reduceDIte]

/-- `forwardStateToSlot` equals `targetSlot - s.slot` iterations of `nextSlot`. -/
theorem forwardStateToSlot_eq_iterate {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (targetSlot : ℕ) :
    forwardStateToSlot H s targetSlot = (nextSlot H)^[targetSlot - s.slot] s := by
  induction hd : targetSlot - s.slot generalizing s with
  | zero =>
    have hle : targetSlot ≤ s.slot := Nat.sub_eq_zero_iff_le.mp hd
    rw [forwardStateToSlot_of_le H s hle]
    rfl
  | succ k ih =>
    have hlt : s.slot < targetSlot := by omega
    rw [forwardStateToSlot_of_lt H s hlt]
    have hnext : targetSlot - (nextSlot H s).slot = k := by
      rw [nextSlot_slot]
      omega
    rw [ih (nextSlot H s) hnext, Function.iterate_succ_apply]

/-- `forwardStateToSlot` reaches `targetSlot` whenever `s.slot ≤ targetSlot`. -/
theorem forwardStateToSlot_slot {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) {targetSlot : ℕ} (hle : s.slot ≤ targetSlot) :
    (forwardStateToSlot H s targetSlot).slot = targetSlot := by
  induction hd : targetSlot - s.slot generalizing s with
  | zero =>
    have heq : s.slot = targetSlot := by omega
    rw [forwardStateToSlot_of_le H s (by omega), heq]
  | succ k ih =>
    have hlt : s.slot < targetSlot := by omega
    rw [forwardStateToSlot_of_lt H s hlt]
    exact ih (nextSlot H s) (by rw [nextSlot_slot]; omega) (by rw [nextSlot_slot]; omega)

/-- `forwardStateToSlot` preserves `validators`. -/
theorem forwardStateToSlot_validators {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (targetSlot : ℕ) :
    (forwardStateToSlot H s targetSlot).validators = s.validators := by
  induction hd : targetSlot - s.slot generalizing s with
  | zero =>
    rw [forwardStateToSlot_of_le H s (Nat.sub_eq_zero_iff_le.mp hd)]
  | succ k ih =>
    have hlt : s.slot < targetSlot := by omega
    rw [forwardStateToSlot_of_lt H s hlt,
      ih (nextSlot H s) (by rw [nextSlot_slot]; omega), nextSlot_validators]

/-- `forwardStateToSlot` preserves `balances`. -/
theorem forwardStateToSlot_balances {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (targetSlot : ℕ) :
    (forwardStateToSlot H s targetSlot).balances = s.balances := by
  induction hd : targetSlot - s.slot generalizing s with
  | zero =>
    rw [forwardStateToSlot_of_le H s (Nat.sub_eq_zero_iff_le.mp hd)]
  | succ k ih =>
    have hlt : s.slot < targetSlot := by omega
    rw [forwardStateToSlot_of_lt H s hlt,
      ih (nextSlot H s) (by rw [nextSlot_slot]; omega), nextSlot_balances]

/-- Once `latestBlockHeader.stateRoot ≠ zeroRoot`, `forwardStateToSlot` leaves `latestBlockHeader`
invariant across arbitrarily many skipped slots. -/
theorem forwardStateToSlot_latestBlockHeader_of_ne_zero {Root : Type u} [DecidableEq Root]
    (H : HashConfig Root) (s : BeaconState Root) (targetSlot : ℕ)
    (hnz : s.latestBlockHeader.stateRoot ≠ H.zeroRoot) :
    (forwardStateToSlot H s targetSlot).latestBlockHeader = s.latestBlockHeader := by
  induction hd : targetSlot - s.slot generalizing s with
  | zero =>
    rw [forwardStateToSlot_of_le H s (Nat.sub_eq_zero_iff_le.mp hd)]
  | succ k ih =>
    have hlt : s.slot < targetSlot := by omega
    rw [forwardStateToSlot_of_lt H s hlt]
    have hhdr : (nextSlot H s).latestBlockHeader = s.latestBlockHeader :=
      nextSlot_latestBlockHeader_of_ne_zero H s hnz
    have hnz' : (nextSlot H s).latestBlockHeader.stateRoot ≠ H.zeroRoot := by
      rw [hhdr]; exact hnz
    rw [ih (nextSlot H s) hnz' (by rw [nextSlot_slot]; omega), hhdr]

/-- Forwarding after `nextSlot` preserves the filled block header created by `nextSlot`. -/
theorem forwardStateToSlot_nextSlot_latestBlockHeader_of_eq_zero {Root : Type u} [DecidableEq Root]
    (H : HashConfig Root) (s : BeaconState Root) (targetSlot : ℕ)
    (hz : s.latestBlockHeader.stateRoot = H.zeroRoot) :
    (forwardStateToSlot H (nextSlot H s) targetSlot).latestBlockHeader =
      { s.latestBlockHeader with stateRoot := H.hashState s } := by
  rw [forwardStateToSlot_latestBlockHeader_of_ne_zero H (nextSlot H s) targetSlot
      (nextSlot_latestBlockHeader_stateRoot_ne_zero H s),
    nextSlot_latestBlockHeader_of_eq_zero H s hz]

/-- `forwardStateToSlot` preserves `IsValidStateEpochAttestations`. -/
theorem forwardStateToSlot_preserves_epoch_attestations {Root : Type u} [DecidableEq Root]
    (H : HashConfig Root) {s : BeaconState Root} (targetSlot : ℕ)
    (h : IsValidStateEpochAttestations s) :
    IsValidStateEpochAttestations (forwardStateToSlot H s targetSlot) := by
  induction hd : targetSlot - s.slot generalizing s with
  | zero =>
    rw [forwardStateToSlot_of_le H s (Nat.sub_eq_zero_iff_le.mp hd)]
    exact h
  | succ k ih =>
    have hlt : s.slot < targetSlot := by omega
    rw [forwardStateToSlot_of_lt H s hlt]
    exact ih (nextSlot_preserves_epoch_attestations H h) (by rw [nextSlot_slot]; omega)

/-- `forwardStateToSlot` preserves `ValidBeaconState` whenever `targetSlot < uint64Size`. -/
theorem forwardStateToSlot_preserves_valid {Root : Type u} [DecidableEq Root]
    (H : HashConfig Root) {s : BeaconState Root} {targetSlot : ℕ}
    (h : ValidBeaconState s) (htarget : targetSlot < uint64Size) :
    ValidBeaconState (forwardStateToSlot H s targetSlot) := by
  induction hd : targetSlot - s.slot generalizing s with
  | zero =>
    rw [forwardStateToSlot_of_le H s (Nat.sub_eq_zero_iff_le.mp hd)]
    exact h
  | succ k ih =>
    have hlt : s.slot < targetSlot := by omega
    rw [forwardStateToSlot_of_lt H s hlt]
    have hnext_lt : s.slot + 1 < uint64Size := by omega
    exact ih (nextSlot_preserves_valid H h hnext_lt) (by rw [nextSlot_slot]; omega)

/-- Functional routing of a single pending attestation into either current- or previous-epoch
attestation lists. -/
def appendPendingAttestation {Root : Type u} (s : BeaconState Root)
    (att : PendingAttestation Root) : BeaconState Root :=
  if computeEpochAtSlot att.data.slot = computeEpochAtSlot s.slot then
    { s with currentEpochAttestations := s.currentEpochAttestations ++ [att] }
  else
    { s with previousEpochAttestations := s.previousEpochAttestations ++ [att] }

/-- Functional specification `updateBlock(s, b)` (`main.tex:709, 736`): installs `b`'s unfilled
block header in `latestBlockHeader` and incorporates all block attestations. -/
def updateBlock {Root : Type u} (H : HashConfig Root) (s : BeaconState Root)
    (b : BeaconBlock Root) : BeaconState Root :=
  let s₁ := { s with latestBlockHeader := b.toUnfilledHeader H }
  b.body.attestations.foldl appendPendingAttestation s₁

/-- Functional specification of `state_transition` (`main.tex:709`):
`updateBlock (forwardStateToSlot (nextSlot s) b.slot) b`. -/
def stateTransitionSpecFn {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (b : BeaconBlock Root) : BeaconState Root :=
  updateBlock H (forwardStateToSlot H (nextSlot H s) b.slot) b

private theorem foldl_appendPendingAttestation_slot {Root : Type u} (s : BeaconState Root)
    (atts : List (PendingAttestation Root)) :
    (atts.foldl appendPendingAttestation s).slot = s.slot := by
  induction atts generalizing s with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    unfold appendPendingAttestation
    split_ifs <;> rfl

private theorem foldl_appendPendingAttestation_validators {Root : Type u} (s : BeaconState Root)
    (atts : List (PendingAttestation Root)) :
    (atts.foldl appendPendingAttestation s).validators = s.validators := by
  induction atts generalizing s with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    unfold appendPendingAttestation
    split_ifs <;> rfl

private theorem foldl_appendPendingAttestation_balances {Root : Type u} (s : BeaconState Root)
    (atts : List (PendingAttestation Root)) :
    (atts.foldl appendPendingAttestation s).balances = s.balances := by
  induction atts generalizing s with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    unfold appendPendingAttestation
    split_ifs <;> rfl

private theorem foldl_appendPendingAttestation_latestBlockHeader {Root : Type u}
    (s : BeaconState Root) (atts : List (PendingAttestation Root)) :
    (atts.foldl appendPendingAttestation s).latestBlockHeader = s.latestBlockHeader := by
  induction atts generalizing s with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    unfold appendPendingAttestation
    split_ifs <;> rfl

/-- `updateBlock` preserves `slot`. -/
@[simp]
theorem updateBlock_slot {Root : Type u} (H : HashConfig Root) (s : BeaconState Root)
    (b : BeaconBlock Root) :
    (updateBlock H s b).slot = s.slot :=
  foldl_appendPendingAttestation_slot _ _

/-- `updateBlock` preserves `validators`. -/
@[simp]
theorem updateBlock_validators {Root : Type u} (H : HashConfig Root) (s : BeaconState Root)
    (b : BeaconBlock Root) :
    (updateBlock H s b).validators = s.validators :=
  foldl_appendPendingAttestation_validators _ _

/-- `updateBlock` preserves `balances`. -/
@[simp]
theorem updateBlock_balances {Root : Type u} (H : HashConfig Root) (s : BeaconState Root)
    (b : BeaconBlock Root) :
    (updateBlock H s b).balances = s.balances :=
  foldl_appendPendingAttestation_balances _ _

/-- `updateBlock` sets `latestBlockHeader` to `b.toUnfilledHeader H`. -/
@[simp]
theorem updateBlock_latestBlockHeader {Root : Type u} (H : HashConfig Root)
    (s : BeaconState Root) (b : BeaconBlock Root) :
    (updateBlock H s b).latestBlockHeader = b.toUnfilledHeader H :=
  foldl_appendPendingAttestation_latestBlockHeader _ _

/-! ## Stepwise checked implementation (Listing `algo-state` + `[S1]`, `main.tex:459, 550-567`) -/

/-- Checked single-slot transition (`process_slot`), failing with `.uint64Overflow` if
`s.slot + 1 ≥ 2 ^ 64`. -/
def processSlotChecked {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) : Except TransitionError (BeaconState Root) :=
  if s.slot + 1 < uint64Size then
    .ok (nextSlot H s)
  else
    .error .uint64Overflow

/-- Checked slot-advancement loop (`while state.slot < target_slot`), proved terminating via the
decreasing measure `targetSlot - s.slot` (`main.tex:691, 1090`). -/
def processSlotsLoopChecked {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (targetSlot : ℕ) : Except TransitionError (BeaconState Root) :=
  if _h : s.slot < targetSlot then
    match hstep : processSlotChecked H s with
    | .error e => .error e
    | .ok s₁ =>
        have hslot : s₁.slot = s.slot + 1 := by
          unfold processSlotChecked at hstep
          split_ifs at hstep
          cases hstep
          exact nextSlot_slot H s
        processSlotsLoopChecked H s₁ targetSlot
  else
    .ok s
termination_by targetSlot - s.slot
decreasing_by
  rw [hslot]
  omega

/-- Checked `process_slots(state, target_slot)` (`main.tex:558, 722`): asserts `state.slot <
target_slot` and iterates `processSlotChecked` up to `target_slot`. -/
def processSlotsChecked {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (targetSlot : ℕ) : Except TransitionError (BeaconState Root) :=
  if s.slot < targetSlot then
    processSlotsLoopChecked H s targetSlot
  else
    .error .assertFailed

/-- Checked validation and insertion of a single block attestation (`process_attestation`). -/
def processAttestationChecked {Root : Type u} (s : BeaconState Root)
    (att : PendingAttestation Root) : Except TransitionError (BeaconState Root) :=
  if att.aggregationBits.length > maxValidatorsPerCommittee then
    .error .outOfBounds
  else if att.proposerIndex ≥ s.validators.length then
    .error .outOfBounds
  else if att.data.slot > s.slot then
    .error .assertFailed
  else if computeEpochAtSlot att.data.slot = computeEpochAtSlot s.slot then
    .ok { s with currentEpochAttestations := s.currentEpochAttestations ++ [att] }
  else if 0 < computeEpochAtSlot s.slot ∧
      computeEpochAtSlot att.data.slot = computeEpochAtSlot s.slot - 1 then
    .ok { s with previousEpochAttestations := s.previousEpochAttestations ++ [att] }
  else
    .error .assertFailed

/-- Checked processing of a list of block attestations. -/
def processAttestationsChecked {Root : Type u} (s : BeaconState Root) :
    List (PendingAttestation Root) → Except TransitionError (BeaconState Root)
  | [] => .ok s
  | att :: rest =>
      match processAttestationChecked s att with
      | .error e => .error e
      | .ok s₁ => processAttestationsChecked s₁ rest

/-- Checked `process_block_header(state, block)`: checks slot match, proposer bounds, and parent
root equality with `hash_tree_root(state.latest_block_header)`. -/
def processBlockHeaderChecked {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (b : BeaconBlock Root) : Except TransitionError (BeaconState Root) :=
  if b.slot ≠ s.slot then
    .error .assertFailed
  else if b.proposerIndex ≥ s.validators.length then
    .error .outOfBounds
  else if b.parentRoot ≠ H.hashHeader s.latestBlockHeader then
    .error .assertFailed
  else
    .ok { s with latestBlockHeader := b.toUnfilledHeader H }

/-- Checked `process_block(state, block)` (`main.tex:563, 725`). -/
def processBlockChecked {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (b : BeaconBlock Root) : Except TransitionError (BeaconState Root) :=
  match processBlockHeaderChecked H s b with
  | .error e => .error e
  | .ok s₁ => processAttestationsChecked s₁ b.body.attestations

/-- Checked `state_transition(state, signed_block, validate_result)` matching Listing `algo-state`
(`main.tex:551-567`) and defensive exception semantics `[S1]` (`main.tex:459`). -/
def stateTransitionChecked {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool)
    (s : BeaconState Root) (sb : SignedBeaconBlock Root Sig) (validateResult : Bool := true) :
    Except TransitionError (BeaconState Root) :=
  let b := sb.message
  match processSlotsChecked H s b.slot with
  | .error e => .error e
  | .ok s₁ =>
      if validateResult && !verifySig s₁ sb then
        .error .invalidSignature
      else
        match processBlockChecked H s₁ b with
        | .error e => .error e
        | .ok s₂ =>
            if validateResult && b.stateRoot != H.hashState s₂ then
              .error .invalidStateRoot
            else
              .ok s₂

/-- Defensive `[S1]` rollback transition (`main.tex:459, 582`): commits the new state on valid
transitions and leaves `s` unchanged (paired with `false`) on any runtime/assertion failure. -/
def stateTransitionDefensive {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool)
    (s : BeaconState Root) (sb : SignedBeaconBlock Root Sig) (validateResult : Bool := true) :
    BeaconState Root × Bool :=
  match stateTransitionChecked H verifySig s sb validateResult with
  | .ok s' => (s', true)
  | .error _ => (s, false)

/-! ## Dafny preconditions (`isValidBlock`) and correctness proofs (`algo-dafny1`) -/

/-- Validity of a block attestation relative to validator count and block slot. -/
structure IsValidBlockAttestation {Root : Type u} (validatorCount blockSlot : ℕ)
    (att : PendingAttestation Root) : Prop where
  /-- Attestation slot does not exceed the containing block slot. -/
  slot_le : att.data.slot ≤ blockSlot
  /-- Aggregation bitlist fits within `MAX1 = 2048`. -/
  bits_length_le : att.aggregationBits.length ≤ maxValidatorsPerCommittee
  /-- Proposer index is within bounds of `validators`. -/
  proposer_lt : att.proposerIndex < validatorCount
  /-- Attestation targets either the current or the previous epoch. -/
  epoch_valid :
    computeEpochAtSlot att.data.slot = computeEpochAtSlot blockSlot ∨
      (0 < computeEpochAtSlot blockSlot ∧
        computeEpochAtSlot att.data.slot = computeEpochAtSlot blockSlot - 1)

/-- Block-compatibility precondition `isValidBlock(s, b)` of Listing `algo-dafny1`
(`main.tex:707`). -/
structure IsValidBlock {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (b : BeaconBlock Root) : Prop where
  /-- Block slot strictly advances past the current state slot. -/
  slot_lt : s.slot < b.slot
  /-- Block slot fits in `uint64` (prevents `uint64` overflow in `process_slots`). -/
  slot_lt_uint64 : b.slot < uint64Size
  /-- Proposer index is within bounds of `s.validators`. -/
  proposer_lt : b.proposerIndex < s.validators.length
  /-- Block parent root matches the header hash after forwarding slots to `b.slot`. -/
  parentRoot_eq :
    b.parentRoot = H.hashHeader (forwardStateToSlot H (nextSlot H s) b.slot).latestBlockHeader
  /-- Every attestation in `b.body` is valid at `b.slot`. -/
  attestations_valid :
    ∀ att ∈ b.body.attestations, IsValidBlockAttestation s.validators.length b.slot att
  /-- Claimed state root matches the hash of the post-transition state (`main.tex:566, 728`). -/
  stateRoot_eq : b.stateRoot = H.hashState (stateTransitionSpecFn H s b)

private theorem processSlotsLoopChecked_eq_forward {Root : Type u} [DecidableEq Root]
    (H : HashConfig Root) (s : BeaconState Root) {targetSlot : ℕ}
    (htarget : targetSlot < uint64Size) :
    processSlotsLoopChecked H s targetSlot = .ok (forwardStateToSlot H s targetSlot) := by
  induction hd : targetSlot - s.slot generalizing s with
  | zero =>
    have hle : targetSlot ≤ s.slot := Nat.sub_eq_zero_iff_le.mp hd
    rw [processSlotsLoopChecked]
    simp only [Nat.not_lt.mpr hle, ↓reduceDIte]
    rw [forwardStateToSlot_of_le H s hle]
  | succ k ih =>
    have hlt : s.slot < targetSlot := by omega
    have hstep_lt : s.slot + 1 < uint64Size := by omega
    have hstep : processSlotChecked H s = .ok (nextSlot H s) := by
      unfold processSlotChecked
      exact ite_eq_left_of_eq_true _ _ (eq_true hstep_lt)
    rw [processSlotsLoopChecked]
    simp only [hlt, ↓reduceDIte]
    split
    · rename_i e he
      rw [hstep] at he
      cases he
    · rename_i s₁ hs₁
      rw [hstep] at hs₁
      have rfl_s₁ : s₁ = nextSlot H s := (Except.ok.inj hs₁).symm
      subst rfl_s₁
      rw [forwardStateToSlot_of_lt H s hlt]
      exact ih (nextSlot H s) (by rw [nextSlot_slot]; omega)

/-- **Correctness of `process_slots` (`main.tex:558, 722`)**: whenever `s.slot < targetSlot <
2 ^ 64`, `processSlotsChecked` terminates without runtime errors and equals
`forwardStateToSlot H (nextSlot H s) targetSlot`. -/
theorem processSlotsChecked_eq_forwardStateToSlot {Root : Type u} [DecidableEq Root]
    (H : HashConfig Root) (s : BeaconState Root) {targetSlot : ℕ}
    (hlt : s.slot < targetSlot) (htarget : targetSlot < uint64Size) :
    processSlotsChecked H s targetSlot = .ok (forwardStateToSlot H (nextSlot H s) targetSlot) := by
  unfold processSlotsChecked
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt),
    processSlotsLoopChecked_eq_forward H s htarget,
    forwardStateToSlot_of_lt H s hlt]

private theorem processAttestationChecked_eq_append {Root : Type u} (s : BeaconState Root)
    {att : PendingAttestation Root}
    (hatt : IsValidBlockAttestation s.validators.length s.slot att) :
    processAttestationChecked s att = .ok (appendPendingAttestation s att) := by
  unfold processAttestationChecked appendPendingAttestation
  have h1 : ¬ att.aggregationBits.length > maxValidatorsPerCommittee :=
    Nat.not_lt.mpr hatt.bits_length_le
  have h2 : ¬ att.proposerIndex ≥ s.validators.length := Nat.not_le.mpr hatt.proposer_lt
  have h3 : ¬ att.data.slot > s.slot := Nat.not_lt.mpr hatt.slot_le
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
    ite_eq_right_of_eq_false _ _ (eq_false h2),
    ite_eq_right_of_eq_false _ _ (eq_false h3)]
  by_cases hcur : computeEpochAtSlot att.data.slot = computeEpochAtSlot s.slot
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcur), ite_eq_left_of_eq_true _ _ (eq_true hcur)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcur),
      ite_eq_right_of_eq_false _ _ (eq_false hcur)]
    rcases hatt.epoch_valid with hcur' | hprev
    · exact absurd hcur' hcur
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hprev)]

private theorem processAttestationsChecked_eq_foldl {Root : Type u} (s : BeaconState Root)
    (atts : List (PendingAttestation Root))
    (hatts : ∀ att ∈ atts, IsValidBlockAttestation s.validators.length s.slot att) :
    processAttestationsChecked s atts = .ok (atts.foldl appendPendingAttestation s) := by
  induction atts generalizing s with
  | nil => rfl
  | cons a rest ih =>
    unfold processAttestationsChecked
    have ha : IsValidBlockAttestation s.validators.length s.slot a :=
      hatts a (List.mem_cons_self)
    rw [processAttestationChecked_eq_append s ha]
    simp only [List.foldl_cons]
    have hslot : (appendPendingAttestation s a).slot = s.slot := by
      unfold appendPendingAttestation; split_ifs <;> rfl
    have hval : (appendPendingAttestation s a).validators.length = s.validators.length := by
      unfold appendPendingAttestation; split_ifs <;> rfl
    refine ih (appendPendingAttestation s a) fun att hatt ↦ ?_
    rw [hval, hslot]
    exact hatts att (List.mem_cons_of_mem a hatt)

/-- **Correctness of `process_block` (`main.tex:563, 725`)**: on a matching header and valid block
attestations, `processBlockChecked` succeeds without runtime errors and equals `updateBlock`. -/
theorem processBlockChecked_eq_updateBlock {Root : Type u} [DecidableEq Root]
    (H : HashConfig Root) (s : BeaconState Root) (b : BeaconBlock Root)
    (hslot : b.slot = s.slot) (hprop : b.proposerIndex < s.validators.length)
    (hpar : b.parentRoot = H.hashHeader s.latestBlockHeader)
    (hatts : ∀ att ∈ b.body.attestations, IsValidBlockAttestation s.validators.length s.slot att) :
    processBlockChecked H s b = .ok (updateBlock H s b) := by
  unfold processBlockChecked processBlockHeaderChecked updateBlock
  have h1 : ¬ b.slot ≠ s.slot := not_not.mpr hslot
  have h2 : ¬ b.proposerIndex ≥ s.validators.length := Nat.not_le.mpr hprop
  have h3 : ¬ b.parentRoot ≠ H.hashHeader s.latestBlockHeader := not_not.mpr hpar
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
    ite_eq_right_of_eq_false _ _ (eq_false h2),
    ite_eq_right_of_eq_false _ _ (eq_false h3)]
  exact processAttestationsChecked_eq_foldl _ b.body.attestations hatts

/-- **Listing `algo-dafny1` Functional Correctness & Runtime-Error Freedom (`main.tex:695,
709-728`)**: under `IsValidBlock` (and valid signature when `validateResult = true`),
`stateTransitionChecked` succeeds with zero runtime errors and returns
`updateBlock (forwardStateToSlot (nextSlot s) b.slot) b`. -/
theorem stateTransitionChecked_ok {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool)
    (s : BeaconState Root) (sb : SignedBeaconBlock Root Sig) (validateResult : Bool)
    (hb : IsValidBlock H s sb.message)
    (hsig : validateResult = true →
      verifySig (forwardStateToSlot H (nextSlot H s) sb.message.slot) sb = true) :
    stateTransitionChecked H verifySig s sb validateResult =
      .ok (stateTransitionSpecFn H s sb.message) := by
  unfold stateTransitionChecked stateTransitionSpecFn
  dsimp only
  set b := sb.message
  rw [processSlotsChecked_eq_forwardStateToSlot H s hb.slot_lt hb.slot_lt_uint64]
  dsimp only
  set s₁ := forwardStateToSlot H (nextSlot H s) b.slot
  have hsigCheck : (validateResult && !verifySig s₁ sb) = false := by
    cases validateResult with
    | false => rfl
    | true =>
      have hv := hsig rfl
      simp [hv]
  rw [hsigCheck]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hs₁_slot : s₁.slot = b.slot :=
    forwardStateToSlot_slot H (nextSlot H s) (by rw [nextSlot_slot]; exact hb.slot_lt)
  have hs₁_val : s₁.validators = s.validators := by
    rw [forwardStateToSlot_validators, nextSlot_validators]
  have hpb : processBlockChecked H s₁ b = .ok (updateBlock H s₁ b) := by
    refine processBlockChecked_eq_updateBlock H s₁ b hs₁_slot.symm ?_ hb.parentRoot_eq ?_
    · rw [hs₁_val]; exact hb.proposer_lt
    · rw [hs₁_val, hs₁_slot]; exact hb.attestations_valid
  rw [hpb]
  dsimp only
  have hsrCheck :
      (validateResult && (b.stateRoot != H.hashState (updateBlock H s₁ b))) = false := by
    have hsr : b.stateRoot = H.hashState (updateBlock H s₁ b) := hb.stateRoot_eq
    cases validateResult with
    | false => rfl
    | true => simp [hsr]
  rw [hsrCheck]
  rfl

/-- Listing `algo-dafny1` line 712: `s'.slot == b.slot`. -/
theorem stateTransition_slot_eq {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (b : BeaconBlock Root) (hlt : s.slot < b.slot) :
    (stateTransitionSpecFn H s b).slot = b.slot := by
  unfold stateTransitionSpecFn
  rw [updateBlock_slot, forwardStateToSlot_slot H (nextSlot H s) (by rw [nextSlot_slot]; omega)]

/-- Listing `algo-dafny1` lines 713–717:
`s'.latest_block_header.parent_root == hash_tree_root(forwardStateToSlot(nextSlot(s),
b.slot).latest_block_header)`. -/
theorem stateTransition_parentRoot_eq {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (b : BeaconBlock Root) (hb : IsValidBlock H s b) :
    (stateTransitionSpecFn H s b).latestBlockHeader.parentRoot =
      H.hashHeader (forwardStateToSlot H (nextSlot H s) b.slot).latestBlockHeader := by
  unfold stateTransitionSpecFn
  rw [updateBlock_latestBlockHeader]
  exact hb.parentRoot_eq

/-- Listing `algo-dafny1` line 718: `|s'.validators| == |s'.balances|`. -/
theorem stateTransition_validators_balances_eq {Root : Type u} [DecidableEq Root]
    (H : HashConfig Root) (s : BeaconState Root) (b : BeaconBlock Root)
    (heq : s.validators.length = s.balances.length) :
    (stateTransitionSpecFn H s b).validators.length =
      (stateTransitionSpecFn H s b).balances.length := by
  unfold stateTransitionSpecFn
  rw [updateBlock_validators, updateBlock_balances,
    forwardStateToSlot_validators, forwardStateToSlot_balances,
    nextSlot_validators, nextSlot_balances]
  exact heq

/-- Listing `algo-dafny1` line 728: the final `assert (b.state_root == hash_tree_root(s'))`
always holds. -/
theorem stateTransition_stateRoot_eq {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (b : BeaconBlock Root) (hb : IsValidBlock H s b) :
    b.stateRoot = H.hashState (stateTransitionSpecFn H s b) :=
  hb.stateRoot_eq

/-- Post-transition `latestBlockHeader` equals `b.toUnfilledHeader H`. -/
@[simp]
theorem stateTransition_latestBlockHeader {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (b : BeaconBlock Root) :
    (stateTransitionSpecFn H s b).latestBlockHeader = b.toUnfilledHeader H := by
  unfold stateTransitionSpecFn
  exact updateBlock_latestBlockHeader H _ b

/-- Post-transition `validators` list equals the pre-transition `validators` list. -/
@[simp]
theorem stateTransition_validators {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (b : BeaconBlock Root) :
    (stateTransitionSpecFn H s b).validators = s.validators := by
  unfold stateTransitionSpecFn
  rw [updateBlock_validators, forwardStateToSlot_validators, nextSlot_validators]

/-- Changing only a block's claimed `stateRoot` field does not change `stateTransitionSpecFn`
(since `toUnfilledHeader` zeroes `stateRoot`). -/
theorem stateTransition_congr_stateRoot {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (s : BeaconState Root) (b : BeaconBlock Root) (sr : Root) :
    stateTransitionSpecFn H s { b with stateRoot := sr } = stateTransitionSpecFn H s b := by
  unfold stateTransitionSpecFn updateBlock
  rfl

private theorem appendPendingAttestation_preserves_epoch_attestations {Root : Type u}
    {s : BeaconState Root} {att : PendingAttestation Root}
    (hs : IsValidStateEpochAttestations s)
    (hatt : IsValidBlockAttestation s.validators.length s.slot att) :
    IsValidStateEpochAttestations (appendPendingAttestation s att) := by
  unfold appendPendingAttestation
  by_cases hcur : computeEpochAtSlot att.data.slot = computeEpochAtSlot s.slot
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcur)]
    refine ⟨?_, hs.prev_empty_at_zero, hs.prev_valid⟩
    intro a ha
    rcases List.mem_append.mp ha with ha' | ha'
    · exact hs.current_valid a ha'
    · have rfl_a : a = att := List.mem_singleton.mp ha'
      subst rfl_a
      exact ⟨hcur, hatt.slot_le, hatt.bits_length_le, hatt.proposer_lt⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcur)]
    rcases hatt.epoch_valid with hcur' | ⟨hpos, hprev⟩
    · exact absurd hcur' hcur
    · refine ⟨hs.current_valid, fun hzero ↦ by dsimp only at hzero; omega, fun _ a ha ↦ ?_⟩
      rcases List.mem_append.mp ha with ha' | ha'
      · exact hs.prev_valid hpos a ha'
      · have rfl_a : a = att := List.mem_singleton.mp ha'
        subst rfl_a
        exact ⟨hprev, hatt.slot_le, hatt.bits_length_le, hatt.proposer_lt⟩

private theorem foldl_appendPendingAttestation_preserves_epoch_attestations {Root : Type u}
    {s : BeaconState Root} {atts : List (PendingAttestation Root)}
    (hs : IsValidStateEpochAttestations s)
    (hatts : ∀ att ∈ atts, IsValidBlockAttestation s.validators.length s.slot att) :
    IsValidStateEpochAttestations (atts.foldl appendPendingAttestation s) := by
  induction atts generalizing s with
  | nil => exact hs
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have ha : IsValidBlockAttestation s.validators.length s.slot a := hatts a List.mem_cons_self
    have hs' := appendPendingAttestation_preserves_epoch_attestations hs ha
    have hslot : (appendPendingAttestation s a).slot = s.slot := by
      unfold appendPendingAttestation; split_ifs <;> rfl
    have hval : (appendPendingAttestation s a).validators.length = s.validators.length := by
      unfold appendPendingAttestation; split_ifs <;> rfl
    refine ih hs' fun att hatt ↦ ?_
    rw [hval, hslot]
    exact hatts att (List.mem_cons_of_mem a hatt)

/-- `stateTransitionSpecFn` preserves the full `ValidBeaconState` invariant (`|validators| =
|balances|`, `IsValidStateEpochAttestations`, `uint64` bounds, and header slot bound). -/
theorem stateTransition_preserves_valid {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    {s : BeaconState Root} {b : BeaconBlock Root}
    (hs : ValidBeaconState s) (hb : IsValidBlock H s b) :
    ValidBeaconState (stateTransitionSpecFn H s b) := by
  have hnext : ValidBeaconState (nextSlot H s) :=
    nextSlot_preserves_valid H hs (by
      have h1 := hb.slot_lt
      have h2 := hb.slot_lt_uint64
      omega)
  have hfwd : ValidBeaconState (forwardStateToSlot H (nextSlot H s) b.slot) :=
    forwardStateToSlot_preserves_valid H hnext hb.slot_lt_uint64
  set s₁ := forwardStateToSlot H (nextSlot H s) b.slot
  have hs₁_slot : s₁.slot = b.slot :=
    forwardStateToSlot_slot H (nextSlot H s) (by rw [nextSlot_slot]; exact hb.slot_lt)
  have hs₁_val : s₁.validators = s.validators := by
    rw [forwardStateToSlot_validators, nextSlot_validators]
  set s₂ := { s₁ with latestBlockHeader := b.toUnfilledHeader H }
  have hs₂_att : IsValidStateEpochAttestations s₂ :=
    ⟨hfwd.epoch_attestations_valid.current_valid,
      hfwd.epoch_attestations_valid.prev_empty_at_zero,
      hfwd.epoch_attestations_valid.prev_valid⟩
  have hbody : ∀ att ∈ b.body.attestations,
      IsValidBlockAttestation s₂.validators.length s₂.slot att := by
    intro att hatt
    have : s₂.validators.length = s.validators.length := by simp [s₂, hs₁_val]
    have : s₂.slot = b.slot := by simp [s₂, hs₁_slot]
    rw [‹s₂.validators.length = s.validators.length›, ‹s₂.slot = b.slot›]
    exact hb.attestations_valid att hatt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact stateTransition_validators_balances_eq H s b hs.validators_balances_eq
  · exact foldl_appendPendingAttestation_preserves_epoch_attestations hs₂_att hbody
  · rw [stateTransition_slot_eq H s b hb.slot_lt]
    exact hb.slot_lt_uint64
  · unfold stateTransitionSpecFn
    rw [updateBlock_balances, forwardStateToSlot_balances, nextSlot_balances]
    exact hs.balances_lt_uint64
  · unfold stateTransitionSpecFn
    rw [updateBlock_latestBlockHeader, updateBlock_slot]
    change b.slot ≤ s₁.slot
    rw [hs₁_slot]

/-! ## Canonical `Cslib.LTS` & `CslibFrontier.StateTransitionSpec` Refinement (`eq-st`, §3.2–3.3) -/

/-- Canonical `Cslib.LTS` model of the Beacon Chain state machine (`eq-st`, `main.tex:534`):
a labelled transition `s →^{sb} s'` holds when `sb` is valid for `s`, passes signature checks, and
`stateTransitionChecked` succeeds with `s'`. -/
def beaconLTS {Root : Type u} {Sig : Type v} [DecidableEq Root] (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool) :
    Cslib.LTS (BeaconState Root) (SignedBeaconBlock Root Sig) where
  Tr s sb s' :=
    IsValidBlock H s sb.message ∧
      verifySig (forwardStateToSlot H (nextSlot H s) sb.message.slot) sb = true ∧
      stateTransitionChecked H verifySig s sb true = .ok s'

/-- Characterization of a single step in `beaconLTS`. -/
theorem beaconLTS_tr_iff {Root : Type u} {Sig : Type v} [DecidableEq Root] (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool)
    {s s' : BeaconState Root} {sb : SignedBeaconBlock Root Sig} :
    (beaconLTS H verifySig).Tr s sb s' ↔
      IsValidBlock H s sb.message ∧
        verifySig (forwardStateToSlot H (nextSlot H s) sb.message.slot) sb = true ∧
        stateTransitionChecked H verifySig s sb true = .ok s' :=
  Iff.rfl

/-- Every valid transition of `beaconLTS` produces `stateTransitionSpecFn H s sb.message`. -/
theorem beaconLTS_tr_eq_spec {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool)
    {s s' : BeaconState Root} {sb : SignedBeaconBlock Root Sig}
    (htr : (beaconLTS H verifySig).Tr s sb s') :
    s' = stateTransitionSpecFn H s sb.message := by
  obtain ⟨hb, hsig, hok⟩ := htr
  have hspec := stateTransitionChecked_ok H verifySig s sb true hb (fun _ ↦ hsig)
  rw [hspec] at hok
  exact (Except.ok.inj hok).symm

/-- `beaconLTS` is deterministic (`Cslib.LTS.Deterministic`). -/
theorem beaconLTS_deterministic {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool) :
    (beaconLTS H verifySig).Deterministic := by
  refine ⟨fun s sb s₁ s₂ h₁ h₂ ↦ ?_⟩
  rw [beaconLTS_tr_eq_spec H verifySig h₁, beaconLTS_tr_eq_spec H verifySig h₂]

/-- `ValidBeaconState` is a single-step invariant (`Cslib.LTS.TrInv`) of `beaconLTS`. -/
theorem beaconLTS_trInv_valid {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool) :
    (beaconLTS H verifySig).TrInv ValidBeaconState := by
  intro s₁ sb s₂ htr hv
  rw [beaconLTS_tr_eq_spec H verifySig htr]
  exact stateTransition_preserves_valid H hv htr.1

/-- `ValidBeaconState` is a multi-step invariant (`Cslib.LTS.MTrInv`) along arbitrary valid
executions `s_0 →^{b_0} s_1 →^{b_1} ⋯ →^{b_n} s_{n+1}` (`eq-st`, `main.tex:534`). -/
theorem beaconLTS_mtrInv_valid {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool) :
    (beaconLTS H verifySig).MTrInv ValidBeaconState :=
  Cslib.LTS.mtrInv_of_trInv (beaconLTS_trInv_valid H verifySig)

/-- Slots are nondecreasing along any multi-step trace, and strictly increasing along any nonempty
block trace `eq-st`. -/
theorem beaconLTS_mtr_slot_mono {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool)
    {s₁ s₂ : BeaconState Root} {bs : List (SignedBeaconBlock Root Sig)}
    (hmtr : (beaconLTS H verifySig).MTr s₁ bs s₂) :
    s₁.slot ≤ s₂.slot ∧ (bs ≠ [] → s₁.slot < s₂.slot) := by
  induction hmtr with
  | refl =>
    exact ⟨Nat.le_refl _, fun h ↦ absurd rfl h⟩
  | @stepL s1 sb s2 bs s3 htr _ ih =>
    have hstep : s1.slot < s2.slot := by
      have heq := beaconLTS_tr_eq_spec H verifySig htr
      rw [heq, stateTransition_slot_eq H s1 sb.message htr.1.slot_lt]
      exact htr.1.slot_lt
    exact ⟨Nat.le_trans (Nat.le_of_lt hstep) ih.1, fun _ ↦ Nat.lt_of_lt_of_le hstep ih.1⟩

/-- Functional `Cslib.DataStructure.StateTransitionSpec` of the Beacon Chain: step function is
`stateTransitionSpecFn` paired with `true`, valid under `ValidBeaconState`, `IsValidBlock`, and
signature verification. -/
@[expose] def beaconFuncSpec {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool) :
    Cslib.DataStructure.StateTransitionSpec.{u, max u v, 0} :=
  Cslib.DataStructure.StateTransitionSpec.ofFn
    (State := BeaconState Root)
    (Op := SignedBeaconBlock Root Sig)
    (Result := fun _ ↦ Bool)
    (fun s sb ↦ (stateTransitionSpecFn H s sb.message, true))
    (fun s sb ↦ ValidBeaconState s ∧ IsValidBlock H s sb.message ∧
      verifySig (forwardStateToSlot H (nextSlot H s) sb.message.slot) sb = true)

instance instHasStepFnBeaconFuncSpec {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool) :
    (beaconFuncSpec H verifySig).HasStepFn
      (fun s sb ↦ (stateTransitionSpecFn H s sb.message, true)) :=
  ⟨fun _ _ _ _ ↦ Iff.rfl⟩

/-- Imperative defensive `[S1]` `Cslib.DataStructure.StateTransitionSpec` of the Beacon Chain:
step function is `stateTransitionDefensive`. -/
@[expose] def beaconImplSpec {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool) :
    Cslib.DataStructure.StateTransitionSpec.{u, max u v, 0} :=
  Cslib.DataStructure.StateTransitionSpec.ofFn
    (State := BeaconState Root)
    (Op := SignedBeaconBlock Root Sig)
    (Result := fun _ ↦ Bool)
    (fun s sb ↦ stateTransitionDefensive H verifySig s sb true)
    (fun _ _ ↦ True)

instance instHasStepFnBeaconImplSpec {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool) :
    (beaconImplSpec H verifySig).HasStepFn
      (fun s sb ↦ stateTransitionDefensive H verifySig s sb true) :=
  ⟨fun _ _ _ _ ↦ Iff.rfl⟩

/-- **Hoare specification contract (`CslibFrontier`, `main.tex:690-730`)**: invoking
`state_transition` on a valid block `sb` from a `ValidBeaconState` satisfies the full Listing
`algo-dafny1` postcondition and returns `accepted = true`. -/
theorem beaconStateTransition_hoare {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool)
    (sb : SignedBeaconBlock Root Sig) :
    (beaconFuncSpec H verifySig).Hoare
      (fun s ↦ ValidBeaconState s ∧ IsValidBlock H s sb.message ∧
        verifySig (forwardStateToSlot H (nextSlot H s) sb.message.slot) sb = true)
      (.liftBind sb fun accepted ↦ .pure accepted)
      (fun accepted s' ↦ accepted = true ∧ ValidBeaconState s' ∧
        s'.slot = sb.message.slot ∧
        s'.validators.length = s'.balances.length ∧
        sb.message.stateRoot = H.hashState s') := by
  refine Cslib.DataStructure.StateTransitionSpec.Hoare.call_ofFn
    (D := beaconFuncSpec H verifySig) _ sb _ fun s ⟨hval, hb, hsig⟩ ↦ ?_
  refine ⟨⟨hval, hb, hsig⟩, rfl, stateTransition_preserves_valid H hval hb,
    stateTransition_slot_eq H s sb.message hb.slot_lt,
    stateTransition_validators_balances_eq H s sb.message hval.validators_balances_eq,
    stateTransition_stateRoot_eq H s sb.message hb⟩

/-- **Formal Refinement (`main.tex:673, 737`)**: the imperative defensive reference implementation
`beaconImplSpec` refines the synthesized functional specification `beaconFuncSpec` via
`Cslib.DataStructure.Refinement`, transferring all functional properties to the imperative code. -/
def beaconImplRefinesFunc {Root : Type u} {Sig : Type v} [DecidableEq Root]
    (H : HashConfig Root)
    (verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool) :
    Cslib.DataStructure.Refinement
      (beaconFuncSpec H verifySig) (beaconImplSpec H verifySig) :=
  @Cslib.DataStructure.Refinement.ofFn
    (beaconFuncSpec H verifySig) (beaconImplSpec H verifySig)
    (fun s sb ↦ (stateTransitionSpecFn H s sb.message, true))
    (fun s sb ↦ stateTransitionDefensive H verifySig s sb true)
    (instHasStepFnBeaconFuncSpec H verifySig)
    (instHasStepFnBeaconImplSpec H verifySig)
    (fun sb ↦ .liftBind sb fun a ↦ .pure a)
    ValidBeaconState
    id
    (fun _ _ _ ↦ ⟨trivial, trivial⟩)
    (by
      intro s sb hval ⟨_, hb, hsig⟩
      have hok : stateTransitionChecked H verifySig s sb true =
          .ok (stateTransitionSpecFn H s sb.message) :=
        stateTransitionChecked_ok H verifySig s sb true hb (fun _ ↦ hsig)
      have hdef : stateTransitionDefensive H verifySig s sb true =
          (stateTransitionSpecFn H s sb.message, true) := by
        unfold stateTransitionDefensive
        rw [hok]
      refine ⟨?_, ?_⟩
      · change (stateTransitionSpecFn H s sb.message, true) =
          ((stateTransitionDefensive H verifySig s sb true).1,
            (stateTransitionDefensive H verifySig s sb true).2)
        rw [hdef]
      · change ValidBeaconState (stateTransitionDefensive H verifySig s sb true).1
        rw [hdef]
        exact stateTransition_preserves_valid H hval hb)

end Papers.arxiv_2110_12909
