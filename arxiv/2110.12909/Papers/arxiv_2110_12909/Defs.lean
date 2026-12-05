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

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic

import Mathlib.Data.List.Nodup

/-!
# Core Beacon Chain Data Types and Constants (`arXiv:2110.12909`)

This module defines the Phase 0 Ethereum 2.0 Beacon Chain protocol constants, core data structures
(`BeaconState`, `BeaconBlock`, `BeaconBlockHeader`, `SignedBeaconBlock`, `Validator`, `Checkpoint`,
`AttestationData`, `PendingAttestation`), the collision-free hash abstraction, transition error
outcomes, and basic state invariants used throughout the formalization of Cassez, Fuller, and
Asgaonkar, *Formal Verification of the Ethereum 2.0 Beacon Chain* (`arXiv:2110.12909`).

## Main definitions

* `CommitteeConfig` and `mainnetCommitteeConfig`: parameterized and Phase 0 mainnet committee
  parameters (`SLOTS_PER_EPOCH = 32`, `MAX_COMMITTEES_PER_SLOT = 64`,
  `TARGET_COMMITTEE_SIZE = 128`, `MAX_VALIDATORS_PER_COMMITTEE = 2048`).
* `BeaconBlockHeader`, `BeaconBlockBody`, `BeaconBlock`, `SignedBeaconBlock`, `BeaconState`:
  core Phase 0 Beacon Chain data structures (`main.tex:528-567, 700-730`).
* `HashConfig`: uninterpreted collision-free hash abstraction (`main.tex:660`).
* `TransitionError`: defensive exception outcomes corresponding to `[S1]` (`main.tex:459`).
* `IsValidStateEpochAttestations` and `ValidBeaconState`: standing state invariants
  (`main.tex:704-705`).
-/

public section

namespace Papers.arxiv_2110_12909

universe u v

/-! ## Protocol constants -/

/-- Upper bound `2 ^ 64` for unsigned 64-bit integers (`uint64`, `main.tex:459`). -/
@[expose] def uint64Size : ℕ := 2 ^ 64

/-- Number of slots per epoch (`SLOTS_PER_EPOCH`) in the Phase 0 mainnet preset. -/
@[expose] def slotsPerEpoch : ℕ := 32

/-- Maximum committees per slot (`MAX_COMMITTEES_PER_SLOT`) in the Phase 0 mainnet preset. -/
@[expose] def maxCommitteesPerSlot : ℕ := 64

/-- Target committee size (`TARGET_COMMITTEE_SIZE`) in the Phase 0 mainnet preset. -/
@[expose] def targetCommitteeSize : ℕ := 128

/-- Maximum validators per committee (`MAX1 = MAX_VALIDATORS_PER_COMMITTEE`,
`main.tex:926-928`). -/
@[expose] def maxValidatorsPerCommittee : ℕ := 2048

/-- Number of swap-or-not shuffling rounds (`SHUFFLE_ROUND_COUNT`) in Phase 0. -/
@[expose] def shuffleRoundCount : ℕ := 90

/-- Safe active-validator threshold `4,194,304 = 2048 * 2048` (`main.tex:957`). -/
@[expose] def activeValidatorSafeUpperBound : ℕ := 4194304

/-- Universal out-of-bounds active-validator threshold `4,196,352 = 2048 * 2049`
(`main.tex:963`). -/
@[expose] def activeValidatorAlwaysOOBLowerBound : ℕ := 4196352

/-- Parameterized committee configuration for Phase 0 committee-size analysis. -/
@[ext]
structure CommitteeConfig where
  /-- Number of slots per epoch. -/
  slotsPerEpoch : ℕ
  /-- Maximum number of committees assigned to a single slot. -/
  maxCommitteesPerSlot : ℕ
  /-- Target number of validators per committee. -/
  targetCommitteeSize : ℕ
  /-- Maximum capacity `MAX1` of an attestation bitlist / committee. -/
  maxValidatorsPerCommittee : ℕ
  /-- Positivity of `slotsPerEpoch`. -/
  slotsPerEpoch_pos : 0 < slotsPerEpoch
  /-- Positivity of `maxCommitteesPerSlot`. -/
  maxCommitteesPerSlot_pos : 0 < maxCommitteesPerSlot
  /-- Positivity of `targetCommitteeSize`. -/
  targetCommitteeSize_pos : 0 < targetCommitteeSize
  /-- Positivity of `maxValidatorsPerCommittee`. -/
  maxValidatorsPerCommittee_pos : 0 < maxValidatorsPerCommittee

/-- The Ethereum 2.0 Phase 0 mainnet committee configuration `(32, 64, 128, 2048)`. -/
@[expose] def mainnetCommitteeConfig : CommitteeConfig where
  slotsPerEpoch := slotsPerEpoch
  maxCommitteesPerSlot := maxCommitteesPerSlot
  targetCommitteeSize := targetCommitteeSize
  maxValidatorsPerCommittee := maxValidatorsPerCommittee
  slotsPerEpoch_pos := by decide
  maxCommitteesPerSlot_pos := by decide
  targetCommitteeSize_pos := by decide
  maxValidatorsPerCommittee_pos := by decide

/-- Epoch number containing `slot` under a committee configuration. -/
@[expose] def CommitteeConfig.epochAtSlot (cfg : CommitteeConfig) (slot : ℕ) : ℕ :=
  slot / cfg.slotsPerEpoch

/-- Epoch number containing `slot` (`compute_epoch_at_slot`) on mainnet (`SLOTS_PER_EPOCH = 32`). -/
@[expose] def computeEpochAtSlot (slot : ℕ) : ℕ :=
  slot / slotsPerEpoch

/-- Monotonicity of `computeEpochAtSlot`. -/
theorem computeEpochAtSlot_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    computeEpochAtSlot s₁ ≤ computeEpochAtSlot s₂ :=
  Nat.div_le_div_right h

/-- Advancing a slot by `1` inside an epoch leaves the epoch unchanged. -/
theorem computeEpochAtSlot_succ_of_ne_zero {slot : ℕ}
    (h : (slot + 1) % slotsPerEpoch ≠ 0) :
    computeEpochAtSlot (slot + 1) = computeEpochAtSlot slot := by
  dsimp only [computeEpochAtSlot, slotsPerEpoch] at *
  omega

/-- Advancing a slot across an epoch boundary increments the epoch by `1`. -/
theorem computeEpochAtSlot_succ_of_eq_zero {slot : ℕ}
    (h : (slot + 1) % slotsPerEpoch = 0) :
    computeEpochAtSlot (slot + 1) = computeEpochAtSlot slot + 1 := by
  dsimp only [computeEpochAtSlot, slotsPerEpoch] at *
  omega

/-- Computing the epoch of `epoch * slotsPerEpoch + offset` recovers `epoch` when
`offset < slotsPerEpoch`. -/
theorem computeEpochAtSlot_mul_add {epoch offset : ℕ} (hoff : offset < slotsPerEpoch) :
    computeEpochAtSlot (epoch * slotsPerEpoch + offset) = epoch := by
  dsimp only [computeEpochAtSlot, slotsPerEpoch] at *
  omega

/-- Slot offset within an epoch for `epoch * slotsPerEpoch + offset`. -/
theorem mul_slotsPerEpoch_add_mod {epoch offset : ℕ} (hoff : offset < slotsPerEpoch) :
    (epoch * slotsPerEpoch + offset) % slotsPerEpoch = offset := by
  dsimp only [slotsPerEpoch] at *
  omega

/-! ## Core Beacon Chain types -/

/-- A Casper FFG / Beacon Chain checkpoint pairing an epoch with a block root. -/
@[ext]
structure Checkpoint (Root : Type u) where
  /-- Checkpoint epoch number. -/
  epoch : ℕ
  /-- Root of the checkpoint block. -/
  root : Root
  deriving DecidableEq

/-- Attestation payload identifying a slot, committee index, beacon block root, and FFG link. -/
@[ext]
structure AttestationData (Root : Type u) where
  /-- Slot being attested to. -/
  slot : ℕ
  /-- Committee index within `slot`. -/
  index : ℕ
  /-- Hash root of the voted beacon block. -/
  beaconBlockRoot : Root
  /-- Source checkpoint of the FFG vote. -/
  source : Checkpoint Root
  /-- Target checkpoint of the FFG vote. -/
  target : Checkpoint Root

/-- Simplified pending attestation stored in the Beacon state (`main.tex:660`). -/
@[ext]
structure PendingAttestation (Root : Type u) where
  /-- Participation bitlist (`Bitlist[MAX1]`, `main.tex:941`). -/
  aggregationBits : List Bool
  /-- Underlying attestation data. -/
  data : AttestationData Root
  /-- Inclusion delay in slots. -/
  inclusionDelay : ℕ
  /-- Index of the block proposer that included this attestation. -/
  proposerIndex : ℕ

/-- Validator record tracking activation window, effective stake, and slashing status. -/
@[ext]
structure Validator where
  /-- Epoch at which the validator becomes active. -/
  activationEpoch : ℕ
  /-- Epoch at which the validator exits. -/
  exitEpoch : ℕ
  /-- Effective balance (in Gwei). -/
  effectiveBalance : ℕ
  /-- Whether the validator has been slashed. -/
  slashed : Bool

/-- Whether validator `v` is active at `epoch` (`activationEpoch ≤ epoch < exitEpoch`). -/
@[expose] def Validator.isActive (v : Validator) (epoch : ℕ) : Bool :=
  decide (v.activationEpoch ≤ epoch ∧ epoch < v.exitEpoch)

/-- Characterization of `Validator.isActive`. -/
theorem Validator.isActive_eq_true_iff (v : Validator) (epoch : ℕ) :
    v.isActive epoch = true ↔ v.activationEpoch ≤ epoch ∧ epoch < v.exitEpoch := by
  simp [Validator.isActive]

/-- Active validator indices at `epoch` (`get_active_validator_indices`). -/
def getActiveValidatorIndices (validators : List Validator) (epoch : ℕ) : List ℕ :=
  (List.range validators.length).filter fun i ↦
    match validators[i]? with
    | some v => v.isActive epoch
    | none => false

/-- Every index returned by `getActiveValidatorIndices` is within bounds of `validators`. -/
theorem mem_getActiveValidatorIndices_lt {validators : List Validator} {epoch i : ℕ}
    (hi : i ∈ getActiveValidatorIndices validators epoch) :
    i < validators.length := by
  unfold getActiveValidatorIndices at hi
  exact List.mem_range.mp (List.mem_filter.mp hi).1

/-- Membership characterization for `getActiveValidatorIndices`. -/
theorem mem_getActiveValidatorIndices_iff {validators : List Validator} {epoch i : ℕ} :
    i ∈ getActiveValidatorIndices validators epoch ↔
      ∃ (hi : i < validators.length), (validators[i]).isActive epoch = true := by
  unfold getActiveValidatorIndices
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hi, hact⟩
    refine ⟨hi, ?_⟩
    simpa [List.getElem?_eq_getElem hi] using hact
  · rintro ⟨hi, hact⟩
    refine ⟨hi, ?_⟩
    simpa [List.getElem?_eq_getElem hi] using hact

/-- Indices returned by `getActiveValidatorIndices` are pairwise distinct. -/
theorem getActiveValidatorIndices_nodup (validators : List Validator) (epoch : ℕ) :
    (getActiveValidatorIndices validators epoch).Nodup := by
  unfold getActiveValidatorIndices
  exact List.Nodup.filter _ List.nodup_range

/-- Number of active validator indices is bounded by total validators. -/
theorem getActiveValidatorIndices_length_le (validators : List Validator) (epoch : ℕ) :
    (getActiveValidatorIndices validators epoch).length ≤ validators.length := by
  unfold getActiveValidatorIndices
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- Header of a Beacon Chain block (`BeaconBlockHeader`, `main.tex:713-717`). -/
@[ext]
structure BeaconBlockHeader (Root : Type u) where
  /-- Slot number of the block. -/
  slot : ℕ
  /-- Index of the validator proposing the block. -/
  proposerIndex : ℕ
  /-- Hash root of the parent block header. -/
  parentRoot : Root
  /-- Hash root of the post-transition state (zeroed while cached in `latestBlockHeader`). -/
  stateRoot : Root
  /-- Hash root of the block body. -/
  bodyRoot : Root

/-- Body of a Beacon Chain block containing pending attestations (`main.tex:660`). -/
@[ext]
structure BeaconBlockBody (Root : Type u) where
  /-- Attestations included in the block. -/
  attestations : List (PendingAttestation Root)

/-- An unsigned Beacon Chain block (`BeaconBlock`, `main.tex:701`). -/
@[ext]
structure BeaconBlock (Root : Type u) where
  /-- Slot number of the block. -/
  slot : ℕ
  /-- Proposer validator index. -/
  proposerIndex : ℕ
  /-- Hash root of the parent block. -/
  parentRoot : Root
  /-- Claimed hash root of the post-transition Beacon state (`main.tex:566, 728`). -/
  stateRoot : Root
  /-- Block body payload. -/
  body : BeaconBlockBody Root

/-- A signed Beacon Chain block (`SignedBeaconBlock`, `main.tex:553`). -/
@[ext]
structure SignedBeaconBlock (Root : Type u) (Sig : Type v) where
  /-- The underlying unsigned beacon block (`signed_block.message`, `main.tex:556`). -/
  message : BeaconBlock Root
  /-- Cryptographic signature over the block. -/
  signature : Sig

/-- State of the Ethereum 2.0 Phase 0 Beacon Chain (`BeaconState`, `main.tex:528, 701-719`). -/
@[ext]
structure BeaconState (Root : Type u) where
  /-- Current slot number (`state.slot`). -/
  slot : ℕ
  /-- Header of the latest processed block (`state.latest_block_header`). -/
  latestBlockHeader : BeaconBlockHeader Root
  /-- Registered validators (`state.validators`). -/
  validators : List Validator
  /-- Validator balances in Gwei (`state.balances`). -/
  balances : List ℕ
  /-- Pending attestations accumulated during the previous epoch. -/
  previousEpochAttestations : List (PendingAttestation Root)
  /-- Pending attestations accumulated during the current epoch. -/
  currentEpochAttestations : List (PendingAttestation Root)
  /-- Current justified FFG checkpoint. -/
  currentJustifiedCheckpoint : Checkpoint Root
  /-- Finalized FFG checkpoint. -/
  finalizedCheckpoint : Checkpoint Root

/-- Uninterpreted collision-free hash configuration (`main.tex:660`), with a distinguished sentinel
`zeroRoot` (`Bytes32()`) disjoint from the images of `hashState` and `hashHeader`. -/
structure HashConfig (Root : Type u) where
  /-- Sentinel zero root (`Bytes32()`) marking an unfilled `latestBlockHeader.stateRoot`. -/
  zeroRoot : Root
  /-- Collision-free `hash_tree_root` on `BeaconBlockHeader`. -/
  hashHeader : BeaconBlockHeader Root → Root
  /-- Collision-free `hash_tree_root` on `BeaconBlockBody`. -/
  hashBody : BeaconBlockBody Root → Root
  /-- Collision-free `hash_tree_root` on `BeaconState`. -/
  hashState : BeaconState Root → Root
  /-- Collision-freedom of `hashHeader`. -/
  hashHeader_injective : Function.Injective hashHeader
  /-- Collision-freedom of `hashBody`. -/
  hashBody_injective : Function.Injective hashBody
  /-- Collision-freedom of `hashState`. -/
  hashState_injective : Function.Injective hashState
  /-- No state hash collides with the unfilled sentinel `zeroRoot`. -/
  hashState_ne_zero : ∀ s, hashState s ≠ zeroRoot
  /-- No header hash collides with the unfilled sentinel `zeroRoot`. -/
  hashHeader_ne_zero : ∀ h, hashHeader h ≠ zeroRoot

/-- Full header of a block `b`, preserving `b.stateRoot` and hashing `b.body`. -/
@[expose, simps]
def BeaconBlock.toHeader {Root : Type u} (H : HashConfig Root) (b : BeaconBlock Root) :
    BeaconBlockHeader Root where
  slot := b.slot
  proposerIndex := b.proposerIndex
  parentRoot := b.parentRoot
  stateRoot := b.stateRoot
  bodyRoot := H.hashBody b.body

/-- Header cached in `latestBlockHeader` immediately after `process_block_header`, with
`stateRoot` set to `H.zeroRoot` to avoid circular hashing. -/
@[expose, simps]
def BeaconBlock.toUnfilledHeader {Root : Type u} (H : HashConfig Root) (b : BeaconBlock Root) :
    BeaconBlockHeader Root where
  slot := b.slot
  proposerIndex := b.proposerIndex
  parentRoot := b.parentRoot
  stateRoot := H.zeroRoot
  bodyRoot := H.hashBody b.body

/-- Canonical `hash_tree_root` of a `BeaconBlock`, defined as the hash of its full header. -/
@[expose] def HashConfig.hashBlock {Root : Type u} (H : HashConfig Root)
    (b : BeaconBlock Root) : Root :=
  H.hashHeader (b.toHeader H)

/-- Collision-freedom of `HashConfig.hashBlock`, derived from `hashHeader_injective` and
`hashBody_injective`. -/
theorem HashConfig.hashBlock_injective {Root : Type u} (H : HashConfig Root) :
    Function.Injective H.hashBlock := by
  intro b₁ b₂ h
  have hh := H.hashHeader_injective h
  have hslot : b₁.slot = b₂.slot := congrArg BeaconBlockHeader.slot hh
  have hprop : b₁.proposerIndex = b₂.proposerIndex :=
    congrArg BeaconBlockHeader.proposerIndex hh
  have hpar : b₁.parentRoot = b₂.parentRoot := congrArg BeaconBlockHeader.parentRoot hh
  have hsr : b₁.stateRoot = b₂.stateRoot := congrArg BeaconBlockHeader.stateRoot hh
  have hbody : b₁.body = b₂.body :=
    H.hashBody_injective (congrArg BeaconBlockHeader.bodyRoot hh)
  cases b₁
  cases b₂
  simp only at hslot hprop hpar hsr hbody
  subst hslot hprop hpar hsr hbody
  rfl

/-- `hashBlock` never equals `zeroRoot`. -/
theorem HashConfig.hashBlock_ne_zero {Root : Type u} (H : HashConfig Root)
    (b : BeaconBlock Root) :
    H.hashBlock b ≠ H.zeroRoot :=
  H.hashHeader_ne_zero (b.toHeader H)

/-- Runtime/assertion error classification for defensive state transitions (`[S1]`,
`main.tex:459`). -/
inductive TransitionError where
  /-- Violation of a specification `assert` condition. -/
  | assertFailed
  /-- Out-of-bounds list/array/bitlist access. -/
  | outOfBounds
  /-- Unsigned 64-bit integer overflow (`≥ 2 ^ 64`). -/
  | uint64Overflow
  /-- Unsigned 64-bit integer underflow. -/
  | uint64Underflow
  /-- Failed block signature check (`verify_block_signature`). -/
  | invalidSignature
  /-- Post-transition `block.state_root ≠ hash_tree_root(state)`. -/
  | invalidStateRoot
  deriving DecidableEq, Repr

/-! ## Standing state invariants -/

/-- Well-formedness of a pending attestation relative to a state's validator count, slot, and
expected epoch. -/
structure IsValidPendingAttestation {Root : Type u} (validatorCount currentSlot expectedEpoch : ℕ)
    (att : PendingAttestation Root) : Prop where
  /-- Attestation slot falls in `expectedEpoch`. -/
  epoch_eq : computeEpochAtSlot att.data.slot = expectedEpoch
  /-- Attestation slot does not exceed `currentSlot`. -/
  slot_le : att.data.slot ≤ currentSlot
  /-- Aggregation bitlist fits within `MAX1 = 2048`. -/
  bits_length_le : att.aggregationBits.length ≤ maxValidatorsPerCommittee
  /-- Including proposer index is within bounds of `validators`. -/
  proposer_lt : att.proposerIndex < validatorCount

/-- Monotonicity of `IsValidPendingAttestation` when the current slot advances. -/
theorem IsValidPendingAttestation.mono_slot {Root : Type u} {n s₁ s₂ e : ℕ}
    {att : PendingAttestation Root} (h : IsValidPendingAttestation n s₁ e att)
    (hs : s₁ ≤ s₂) :
    IsValidPendingAttestation n s₂ e att where
  epoch_eq := h.epoch_eq
  slot_le := Nat.le_trans h.slot_le hs
  bits_length_le := h.bits_length_le
  proposer_lt := h.proposer_lt

/-- Epoch-attestation invariant `is_valid_state_epoch_attestations(s)` (`main.tex:705`):
all current-epoch attestations target `computeEpochAtSlot s.slot`, and previous-epoch attestations
target `computeEpochAtSlot s.slot - 1` (or are empty at epoch `0`). -/
structure IsValidStateEpochAttestations {Root : Type u} (s : BeaconState Root) : Prop where
  /-- Every current-epoch attestation is valid for `computeEpochAtSlot s.slot`. -/
  current_valid : ∀ att ∈ s.currentEpochAttestations,
    IsValidPendingAttestation s.validators.length s.slot (computeEpochAtSlot s.slot) att
  /-- At epoch `0`, there are no previous-epoch attestations. -/
  prev_empty_at_zero : computeEpochAtSlot s.slot = 0 → s.previousEpochAttestations = []
  /-- At epochs `> 0`, every previous-epoch attestation is valid for the preceding epoch. -/
  prev_valid : 0 < computeEpochAtSlot s.slot →
    ∀ att ∈ s.previousEpochAttestations,
      IsValidPendingAttestation s.validators.length s.slot
        (computeEpochAtSlot s.slot - 1) att

/-- Standing well-formedness invariant on a `BeaconState`, combining Listing `algo-dafny1`
preconditions (`main.tex:704-705`) with `uint64` range safety (`main.tex:459`). -/
structure ValidBeaconState {Root : Type u} (s : BeaconState Root) : Prop where
  /-- Validator and balance lists have identical length (`|s.validators| == |s.balances|`). -/
  validators_balances_eq : s.validators.length = s.balances.length
  /-- Epoch attestations stored in the state are valid. -/
  epoch_attestations_valid : IsValidStateEpochAttestations s
  /-- Current slot fits in `uint64`. -/
  slot_lt_uint64 : s.slot < uint64Size
  /-- All validator balances fit in `uint64`. -/
  balances_lt_uint64 : ∀ bal ∈ s.balances, bal < uint64Size
  /-- Latest block header slot does not exceed current state slot. -/
  latestHeader_slot_le : s.latestBlockHeader.slot ≤ s.slot

end Papers.arxiv_2110_12909
