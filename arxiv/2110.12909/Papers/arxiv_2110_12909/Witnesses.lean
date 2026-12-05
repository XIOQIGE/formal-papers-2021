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

public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2110_12909.ActiveValidatorBounds
public import Papers.arxiv_2110_12909.BlockTree
public import Papers.arxiv_2110_12909.JustificationFinalization
public import Papers.arxiv_2110_12909.StateTransition

import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Encodable.Basic

/-!
# Unconditional Non-Degenerate Joint Witnesses (`arXiv:2110.12909`)

This module constructs concrete, intended-domain inhabitants demonstrating joint non-vacuity of all
custom structures, invariants, and headline theorems across the formalization:

* `witnessHashConfig`: an explicit, constructive collision-free `HashConfig ℕ` built via
  `Encodable` with proved injectivity (`hashHeader_injective`, `hashBody_injective`,
  `hashState_injective`) and disjointness from `zeroRoot = 0`.
* `nonvacuity_state_transition_and_block_tree`: a concrete 4-validator, 4-block, 2-epoch,
  2-fork execution with skipped empty slots and epoch-boundary attestation rotation satisfying
  `ValidBeaconState`, `IsValidBlock`, `stateTransitionChecked = .ok _`, `beaconLTS.MTr`,
  `WellFormedBlockTree`, `SimpleGraph.IsTree`, and genuine fork conflict `Conflicts`.
* `nonvacuity_active_validator_bounds`: concrete witnesses exercising all three active-validator
  regimes of Section 4.1 (`4,194,304`, `4,194,305` with both safe and OOB pairs, and `4,196,352`).
* `nonvacuity_gasper_safety_honest` and `nonvacuity_gasper_accountable_safety_slashed`: concrete
  3-validator GasperFFG witnesses on the 4-block branching `BlockStore`, showing both honest
  finalisation (`< 1/3` slashable) and conflicting `1`-finalisation with `≥ 1/3` slashed stake.
-/

public section

namespace Papers.arxiv_2110_12909

/-! ## Constructive collision-free `HashConfig ℕ` -/

private def equivCheckpoint : Checkpoint ℕ ≃ ℕ × ℕ where
  toFun c := (c.epoch, c.root)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def equivAttestationData :
    AttestationData ℕ ≃ ℕ × ℕ × ℕ × Checkpoint ℕ × Checkpoint ℕ where
  toFun d := (d.slot, d.index, d.beaconBlockRoot, d.source, d.target)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def equivPendingAttestation :
    PendingAttestation ℕ ≃ List Bool × AttestationData ℕ × ℕ × ℕ where
  toFun a := (a.aggregationBits, a.data, a.inclusionDelay, a.proposerIndex)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def equivValidator : Validator ≃ ℕ × ℕ × ℕ × Bool where
  toFun v := (v.activationEpoch, v.exitEpoch, v.effectiveBalance, v.slashed)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def equivBeaconBlockHeader :
    BeaconBlockHeader ℕ ≃ ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun h := (h.slot, h.proposerIndex, h.parentRoot, h.stateRoot, h.bodyRoot)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def equivBeaconBlockBody :
    BeaconBlockBody ℕ ≃ List (PendingAttestation ℕ) where
  toFun b := b.attestations
  invFun l := ⟨l⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def equivBeaconState :
    BeaconState ℕ ≃
      ℕ × BeaconBlockHeader ℕ × List Validator × List ℕ ×
        List (PendingAttestation ℕ) × List (PendingAttestation ℕ) ×
        Checkpoint ℕ × Checkpoint ℕ where
  toFun s :=
    (s.slot, s.latestBlockHeader, s.validators, s.balances,
      s.previousEpochAttestations, s.currentEpochAttestations,
      s.currentJustifiedCheckpoint, s.finalizedCheckpoint)
  invFun p :=
    ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
      p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instEncodableCheckpointNat : Encodable (Checkpoint ℕ) :=
  Encodable.ofEquiv _ equivCheckpoint

private local instance instEncodableAttestationDataNat : Encodable (AttestationData ℕ) :=
  Encodable.ofEquiv _ equivAttestationData

private local instance instEncodablePendingAttestationNat : Encodable (PendingAttestation ℕ) :=
  Encodable.ofEquiv _ equivPendingAttestation

private local instance instEncodableValidator : Encodable Validator :=
  Encodable.ofEquiv _ equivValidator

private local instance instEncodableBeaconBlockHeaderNat : Encodable (BeaconBlockHeader ℕ) :=
  Encodable.ofEquiv _ equivBeaconBlockHeader

private local instance instEncodableBeaconBlockBodyNat : Encodable (BeaconBlockBody ℕ) :=
  Encodable.ofEquiv _ equivBeaconBlockBody

private local instance instEncodableBeaconStateNat : Encodable (BeaconState ℕ) :=
  Encodable.ofEquiv _ equivBeaconState

/-- Constructive collision-free `HashConfig ℕ` encoding headers, bodies, and states injectively
into positive natural numbers disjoint from `zeroRoot = 0`. -/
def witnessHashConfig : HashConfig ℕ where
  zeroRoot := 0
  hashHeader h := 3 * Encodable.encode h + 1
  hashBody b := 3 * Encodable.encode b + 2
  hashState s := 3 * Encodable.encode s + 3
  hashHeader_injective := fun _ _ h ↦ Encodable.encode_injective (by dsimp only at h; omega)
  hashBody_injective := fun _ _ h ↦ Encodable.encode_injective (by dsimp only at h; omega)
  hashState_injective := fun _ _ h ↦ Encodable.encode_injective (by dsimp only at h; omega)
  hashState_ne_zero := fun _ ↦ by omega
  hashHeader_ne_zero := fun _ ↦ by omega

/-! ## Non-degenerate 4-validator, 4-block, 2-fork execution witness -/

private def witnessValidators : List Validator :=
  List.replicate 4 ⟨0, 100, 32000000000, false⟩

private def witnessBalances : List ℕ :=
  List.replicate 4 32000000000

private def witnessEmptyBody : BeaconBlockBody ℕ := ⟨[]⟩

private def witnessGenesisState : BeaconState ℕ where
  slot := 0
  latestBlockHeader :=
    { slot := 0
      proposerIndex := 0
      parentRoot := 0
      stateRoot := witnessHashConfig.zeroRoot
      bodyRoot := witnessHashConfig.hashBody witnessEmptyBody }
  validators := witnessValidators
  balances := witnessBalances
  previousEpochAttestations := []
  currentEpochAttestations := []
  currentJustifiedCheckpoint := ⟨0, 0⟩
  finalizedCheckpoint := ⟨0, 0⟩

private def witnessGenesisBlock : BeaconBlock ℕ where
  slot := 0
  proposerIndex := 0
  parentRoot := 0
  stateRoot := witnessHashConfig.hashState witnessGenesisState
  body := witnessEmptyBody

private def witnessGenesisRoot : ℕ :=
  witnessHashConfig.hashBlock witnessGenesisBlock

private def witnessAttestation1 : PendingAttestation ℕ where
  aggregationBits := [true, true, false, true]
  data :=
    { slot := 2
      index := 0
      beaconBlockRoot := witnessGenesisRoot
      source := ⟨0, witnessGenesisRoot⟩
      target := ⟨0, witnessGenesisRoot⟩ }
  inclusionDelay := 1
  proposerIndex := 1

private def witnessBody1 : BeaconBlockBody ℕ := ⟨[witnessAttestation1]⟩

private def witnessBlock1Pre : BeaconBlock ℕ where
  slot := 3
  proposerIndex := 1
  parentRoot := witnessGenesisRoot
  stateRoot := 0
  body := witnessBody1

private def witnessState1 : BeaconState ℕ :=
  stateTransitionSpecFn witnessHashConfig witnessGenesisState witnessBlock1Pre

private def witnessBlock1 : BeaconBlock ℕ :=
  { witnessBlock1Pre with stateRoot := witnessHashConfig.hashState witnessState1 }

private def witnessRoot1 : ℕ :=
  witnessHashConfig.hashBlock witnessBlock1

private theorem witnessState1_eq :
    stateTransitionSpecFn witnessHashConfig witnessGenesisState witnessBlock1 = witnessState1 :=
  stateTransition_congr_stateRoot witnessHashConfig witnessGenesisState witnessBlock1Pre _

private def witnessAttestation2 : PendingAttestation ℕ where
  aggregationBits := [true, false, true, true]
  data :=
    { slot := 31
      index := 0
      beaconBlockRoot := witnessRoot1
      source := ⟨0, witnessGenesisRoot⟩
      target := ⟨1, witnessRoot1⟩ }
  inclusionDelay := 1
  proposerIndex := 2

private def witnessBody2 : BeaconBlockBody ℕ := ⟨[witnessAttestation2]⟩

private def witnessBlock2Pre : BeaconBlock ℕ where
  slot := 32
  proposerIndex := 2
  parentRoot := witnessRoot1
  stateRoot := 0
  body := witnessBody2

private def witnessState2 : BeaconState ℕ :=
  stateTransitionSpecFn witnessHashConfig witnessState1 witnessBlock2Pre

private def witnessBlock2 : BeaconBlock ℕ :=
  { witnessBlock2Pre with stateRoot := witnessHashConfig.hashState witnessState2 }

private def witnessRoot2 : ℕ :=
  witnessHashConfig.hashBlock witnessBlock2

private theorem witnessState2_eq :
    stateTransitionSpecFn witnessHashConfig witnessState1 witnessBlock2 = witnessState2 :=
  stateTransition_congr_stateRoot witnessHashConfig witnessState1 witnessBlock2Pre _

private def witnessBlock3Pre : BeaconBlock ℕ where
  slot := 33
  proposerIndex := 3
  parentRoot := witnessRoot1
  stateRoot := 0
  body := witnessEmptyBody

private def witnessState3 : BeaconState ℕ :=
  stateTransitionSpecFn witnessHashConfig witnessState1 witnessBlock3Pre

private def witnessBlock3 : BeaconBlock ℕ :=
  { witnessBlock3Pre with stateRoot := witnessHashConfig.hashState witnessState3 }

private def witnessRoot3 : ℕ :=
  witnessHashConfig.hashBlock witnessBlock3

private theorem witnessState3_eq :
    stateTransitionSpecFn witnessHashConfig witnessState1 witnessBlock3 = witnessState3 :=
  stateTransition_congr_stateRoot witnessHashConfig witnessState1 witnessBlock3Pre _

private theorem witnessGenesisState_valid : ValidBeaconState witnessGenesisState where
  validators_balances_eq := rfl
  epoch_attestations_valid := ⟨by simp [witnessGenesisState], fun _ ↦ rfl, fun _ _ h ↦ by
    simp [witnessGenesisState] at h⟩
  slot_lt_uint64 := by decide
  balances_lt_uint64 := by
    intro bal hbal
    simp only [witnessGenesisState, witnessBalances, List.mem_replicate] at hbal
    rw [hbal.2]
    decide
  latestHeader_slot_le := Nat.le_refl 0

private def witnessStore0 : BlockStore ℕ :=
  genesisStore witnessHashConfig witnessGenesisBlock witnessGenesisState

private theorem witnessStore0_wf : WellFormedBlockTree witnessHashConfig witnessStore0 :=
  wellFormedBlockTree_genesis witnessHashConfig witnessGenesisBlock witnessGenesisState
    rfl witnessGenesisState_valid rfl rfl rfl

private theorem witnessBlock1_valid :
    IsValidBlock witnessHashConfig witnessGenesisState witnessBlock1 where
  slot_lt := by decide
  slot_lt_uint64 := by decide
  proposer_lt := by decide
  parentRoot_eq := by
    have hbp : witnessStore0.blocks witnessGenesisRoot = some witnessGenesisBlock :=
      genesisStore_blocks_self witnessHashConfig witnessGenesisBlock witnessGenesisState
    have hsp : witnessStore0.blockStates witnessGenesisRoot = some witnessGenesisState :=
      genesisStore_blockStates_self witnessHashConfig witnessGenesisBlock witnessGenesisState
    exact (stored_parent_forwarded_header_hash witnessStore0_wf hbp hsp 3).symm
  attestations_valid := by
    intro att hatt
    simp only [witnessBlock1, witnessBlock1Pre, witnessBody1, List.mem_singleton] at hatt
    subst hatt
    exact ⟨by decide, by decide, by decide, Or.inl (by decide)⟩
  stateRoot_eq := by
    rw [witnessState1_eq]
    rfl

private def witnessStore1 : BlockStore ℕ :=
  onBlock witnessHashConfig witnessStore0 witnessBlock1 witnessState1

private theorem witnessStore1_wf : WellFormedBlockTree witnessHashConfig witnessStore1 := by
  have hp : witnessBlock1.parentRoot ∈ witnessStore0.roots := by
    change witnessGenesisRoot ∈ (genesisStore _ _ _).roots
    rw [genesisStore_roots]
    exact Finset.mem_singleton_self _
  have hsp : witnessStore0.blockStates witnessBlock1.parentRoot = some witnessGenesisState :=
    genesisStore_blockStates_self witnessHashConfig witnessGenesisBlock witnessGenesisState
  have hok :
      stateTransitionChecked witnessHashConfig (fun _ _ ↦ true) witnessGenesisState
        ⟨witnessBlock1, ()⟩ true = .ok witnessState1 := by
    rw [stateTransitionChecked_ok witnessHashConfig (fun _ _ ↦ true) witnessGenesisState
      ⟨witnessBlock1, ()⟩ true witnessBlock1_valid (fun _ ↦ rfl), witnessState1_eq]
  exact wellFormedBlockTree_onBlock witnessStore0_wf hp hsp witnessBlock1_valid rfl hok

private theorem witnessState1_slot : witnessState1.slot = 3 := by
  rw [← witnessState1_eq]
  exact stateTransition_slot_eq witnessHashConfig witnessGenesisState witnessBlock1 (by decide)

private theorem witnessState1_validators : witnessState1.validators = witnessValidators := by
  rw [← witnessState1_eq, stateTransition_validators]
  rfl

private theorem witnessBlock2_valid :
    IsValidBlock witnessHashConfig witnessState1 witnessBlock2 where
  slot_lt := by rw [witnessState1_slot]; decide
  slot_lt_uint64 := by decide
  proposer_lt := by rw [witnessState1_validators]; decide
  parentRoot_eq := by
    have hbp : witnessStore1.blocks witnessRoot1 = some witnessBlock1 :=
      onBlock_blocks_self witnessHashConfig witnessStore0 witnessBlock1 witnessState1
    have hsp : witnessStore1.blockStates witnessRoot1 = some witnessState1 :=
      onBlock_blockStates_self witnessHashConfig witnessStore0 witnessBlock1 witnessState1
    exact (stored_parent_forwarded_header_hash witnessStore1_wf hbp hsp 32).symm
  attestations_valid := by
    intro att hatt
    rw [witnessState1_validators]
    simp only [witnessBlock2, witnessBlock2Pre, witnessBody2, List.mem_singleton] at hatt
    subst hatt
    exact ⟨by decide, by decide, by decide, Or.inr ⟨by decide, by decide⟩⟩
  stateRoot_eq := by
    rw [witnessState2_eq]
    rfl

private def witnessStore2 : BlockStore ℕ :=
  onBlock witnessHashConfig witnessStore1 witnessBlock2 witnessState2

private theorem witnessStore2_wf : WellFormedBlockTree witnessHashConfig witnessStore2 := by
  have hp : witnessBlock2.parentRoot ∈ witnessStore1.roots := by
    change witnessRoot1 ∈ (onBlock _ _ _ _).roots
    rw [onBlock_roots]
    exact Finset.mem_insert_self _ _
  have hsp : witnessStore1.blockStates witnessBlock2.parentRoot = some witnessState1 :=
    onBlock_blockStates_self witnessHashConfig witnessStore0 witnessBlock1 witnessState1
  have hok :
      stateTransitionChecked witnessHashConfig (fun _ _ ↦ true) witnessState1
        ⟨witnessBlock2, ()⟩ true = .ok witnessState2 := by
    rw [stateTransitionChecked_ok witnessHashConfig (fun _ _ ↦ true) witnessState1
      ⟨witnessBlock2, ()⟩ true witnessBlock2_valid (fun _ ↦ rfl), witnessState2_eq]
  exact wellFormedBlockTree_onBlock witnessStore1_wf hp hsp witnessBlock2_valid rfl hok

private theorem witnessRoots_pairwise_ne :
    witnessGenesisRoot ≠ witnessRoot1 ∧
    witnessGenesisRoot ≠ witnessRoot2 ∧
    witnessGenesisRoot ≠ witnessRoot3 ∧
    witnessRoot1 ≠ witnessRoot2 ∧
    witnessRoot1 ≠ witnessRoot3 ∧
    witnessRoot2 ≠ witnessRoot3 := by
  have hslot_ne : ∀ b₁ b₂ : BeaconBlock ℕ, b₁.slot ≠ b₂.slot →
      witnessHashConfig.hashBlock b₁ ≠ witnessHashConfig.hashBlock b₂ := by
    intro b₁ b₂ hs h
    exact hs (congrArg BeaconBlock.slot (witnessHashConfig.hashBlock_injective h))
  refine ⟨hslot_ne _ _ (by decide), hslot_ne _ _ (by decide), hslot_ne _ _ (by decide),
    hslot_ne _ _ (by decide), hslot_ne _ _ (by decide), hslot_ne _ _ (by decide)⟩

private theorem witnessBlock3_valid :
    IsValidBlock witnessHashConfig witnessState1 witnessBlock3 where
  slot_lt := by rw [witnessState1_slot]; decide
  slot_lt_uint64 := by decide
  proposer_lt := by rw [witnessState1_validators]; decide
  parentRoot_eq := by
    have hne : witnessRoot1 ≠ witnessRoot2 := witnessRoots_pairwise_ne.2.2.2.1
    have hbp : witnessStore2.blocks witnessRoot1 = some witnessBlock1 := by
      rw [witnessStore2, onBlock_blocks_of_ne _ _ _ _ hne]
      exact onBlock_blocks_self witnessHashConfig witnessStore0 witnessBlock1 witnessState1
    have hsp : witnessStore2.blockStates witnessRoot1 = some witnessState1 := by
      rw [witnessStore2, onBlock_blockStates_of_ne _ _ _ _ hne]
      exact onBlock_blockStates_self witnessHashConfig witnessStore0 witnessBlock1 witnessState1
    exact (stored_parent_forwarded_header_hash witnessStore2_wf hbp hsp 33).symm
  attestations_valid := by
    intro att hatt
    simp [witnessBlock3, witnessBlock3Pre, witnessEmptyBody] at hatt
  stateRoot_eq := by
    rw [witnessState3_eq]
    rfl

private def witnessStore3 : BlockStore ℕ :=
  onBlock witnessHashConfig witnessStore2 witnessBlock3 witnessState3

private theorem witnessStore3_wf : WellFormedBlockTree witnessHashConfig witnessStore3 := by
  have hne : witnessRoot1 ≠ witnessRoot2 := witnessRoots_pairwise_ne.2.2.2.1
  have hp : witnessBlock3.parentRoot ∈ witnessStore2.roots := by
    change witnessRoot1 ∈ (onBlock _ _ _ _).roots
    rw [onBlock_roots, Finset.mem_insert]
    exact Or.inr (by
      change witnessRoot1 ∈ (onBlock _ _ _ _).roots
      rw [onBlock_roots]
      exact Finset.mem_insert_self _ _)
  have hsp : witnessStore2.blockStates witnessBlock3.parentRoot = some witnessState1 := by
    change witnessStore2.blockStates witnessRoot1 = some witnessState1
    rw [witnessStore2, onBlock_blockStates_of_ne _ _ _ _ hne]
    exact onBlock_blockStates_self witnessHashConfig witnessStore0 witnessBlock1 witnessState1
  have hok :
      stateTransitionChecked witnessHashConfig (fun _ _ ↦ true) witnessState1
        ⟨witnessBlock3, ()⟩ true = .ok witnessState3 := by
    rw [stateTransitionChecked_ok witnessHashConfig (fun _ _ ↦ true) witnessState1
      ⟨witnessBlock3, ()⟩ true witnessBlock3_valid (fun _ ↦ rfl), witnessState3_eq]
  exact wellFormedBlockTree_onBlock witnessStore2_wf hp hsp witnessBlock3_valid rfl hok

private theorem witnessStore3_genesisRoot :
    witnessStore3.genesisRoot = witnessGenesisRoot := by
  simp [witnessStore3, witnessStore2, witnessStore1, witnessStore0, witnessGenesisRoot]

private theorem witnessStore3_roots_eq :
    witnessStore3.roots = {witnessRoot3, witnessRoot2, witnessRoot1, witnessGenesisRoot} := by
  simp [witnessStore3, witnessStore2, witnessStore1, witnessStore0,
    witnessRoot3, witnessRoot2, witnessRoot1, witnessGenesisRoot]

private theorem witnessStore3_parent_r2 : witnessStore3.ParentRel witnessRoot2 witnessRoot1 := by
  obtain ⟨_, h02, _, _, _, h23⟩ := witnessRoots_pairwise_ne
  have hr2 : witnessRoot2 ∈ witnessStore3.roots := by rw [witnessStore3_roots_eq]; simp
  have hr1 : witnessRoot1 ∈ witnessStore3.roots := by rw [witnessStore3_roots_eq]; simp
  have hne0 : witnessRoot2 ≠ witnessStore3.genesisRoot := by
    rw [witnessStore3_genesisRoot]; exact h02.symm
  have hb2 : witnessStore3.blocks witnessRoot2 = some witnessBlock2 := by
    rw [witnessStore3, onBlock_blocks_of_ne _ _ _ _ h23]
    exact onBlock_blocks_self witnessHashConfig witnessStore1 witnessBlock2 witnessState2
  exact parentRel_of_blocks hr2 hne0 hb2 hr1

private theorem witnessStore3_parent_r3 : witnessStore3.ParentRel witnessRoot3 witnessRoot1 := by
  obtain ⟨_, _, h03, _, _, _⟩ := witnessRoots_pairwise_ne
  have hr3 : witnessRoot3 ∈ witnessStore3.roots := by rw [witnessStore3_roots_eq]; simp
  have hr1 : witnessRoot1 ∈ witnessStore3.roots := by rw [witnessStore3_roots_eq]; simp
  have hne0 : witnessRoot3 ≠ witnessStore3.genesisRoot := by
    rw [witnessStore3_genesisRoot]; exact h03.symm
  have hb3 : witnessStore3.blocks witnessRoot3 = some witnessBlock3 :=
    onBlock_blocks_self witnessHashConfig witnessStore2 witnessBlock3 witnessState3
  exact parentRel_of_blocks hr3 hne0 hb3 hr1

private theorem witnessStore3_conflicts_r2_r3 :
    Conflicts witnessStore3 witnessRoot2 witnessRoot3 :=
  conflicts_of_distinct_siblings witnessStore3_wf witnessRoots_pairwise_ne.2.2.2.2.2
    witnessStore3_parent_r2 witnessStore3_parent_r3

/-- **Unconditional non-degenerate joint witness for Sections 3 & 4.2**: exhibits a concrete
collision-free `HashConfig ℕ`, a 4-validator multi-epoch execution (`slots 0 → 3 → 32` with skipped
empty slots, attestations, and epoch rotation) via `beaconLTS.MTr`, and a branching 4-block, 2-fork
`BlockStore` satisfying `WellFormedBlockTree`, `SimpleGraph.IsTree`, and genuine fork conflict. -/
theorem nonvacuity_state_transition_and_block_tree :
    ∃ (H : HashConfig ℕ) (store : BlockStore ℕ) (wf : WellFormedBlockTree H store)
      (s₀ s₂ : BeaconState ℕ) (bs : List (SignedBeaconBlock ℕ Unit)) (r₂ r₃ : ℕ),
      ValidBeaconState s₀ ∧
      s₀.validators.length = 4 ∧
      (beaconLTS H (fun _ _ ↦ true)).MTr s₀ bs s₂ ∧
      s₀.slot = 0 ∧ s₂.slot = 32 ∧
      store.roots.card = 4 ∧
      (store.toSimpleGraph wf).IsTree ∧
      r₂ ∈ store.roots ∧ r₃ ∈ store.roots ∧
      Conflicts store r₂ r₃ := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := witnessRoots_pairwise_ne
  have htr1 :
      (beaconLTS witnessHashConfig (fun _ _ ↦ true)).Tr witnessGenesisState
        ⟨witnessBlock1, ()⟩ witnessState1 := by
    rw [beaconLTS_tr_iff]
    refine ⟨witnessBlock1_valid, rfl, ?_⟩
    rw [stateTransitionChecked_ok witnessHashConfig (fun _ _ ↦ true) witnessGenesisState
      ⟨witnessBlock1, ()⟩ true witnessBlock1_valid (fun _ ↦ rfl), witnessState1_eq]
  have htr2 :
      (beaconLTS witnessHashConfig (fun _ _ ↦ true)).Tr witnessState1
        ⟨witnessBlock2, ()⟩ witnessState2 := by
    rw [beaconLTS_tr_iff]
    refine ⟨witnessBlock2_valid, rfl, ?_⟩
    rw [stateTransitionChecked_ok witnessHashConfig (fun _ _ ↦ true) witnessState1
      ⟨witnessBlock2, ()⟩ true witnessBlock2_valid (fun _ ↦ rfl), witnessState2_eq]
  have hmtr :
      (beaconLTS witnessHashConfig (fun _ _ ↦ true)).MTr witnessGenesisState
        [⟨witnessBlock1, ()⟩, ⟨witnessBlock2, ()⟩] witnessState2 :=
    .stepL htr1 (.stepL htr2 .refl)
  have hs2_slot : witnessState2.slot = 32 := by
    rw [← witnessState2_eq]
    exact stateTransition_slot_eq witnessHashConfig witnessState1 witnessBlock2
      witnessBlock2_valid.slot_lt
  have hcard : witnessStore3.roots.card = 4 := by
    rw [witnessStore3_roots_eq]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h01.symm]
    · simp [h02.symm, h12.symm]
    · simp [h03.symm, h13.symm, h23.symm]
  exact ⟨witnessHashConfig, witnessStore3, witnessStore3_wf, witnessGenesisState, witnessState2,
    [⟨witnessBlock1, ()⟩, ⟨witnessBlock2, ()⟩], witnessRoot2, witnessRoot3,
    witnessGenesisState_valid, rfl, hmtr, rfl, hs2_slot, hcard,
    toSimpleGraph_isTree witnessStore3 witnessStore3_wf,
    by rw [witnessStore3_roots_eq]; simp,
    by rw [witnessStore3_roots_eq]; simp,
    witnessStore3_conflicts_r2_r3⟩

/-! ## Non-degenerate witnesses for Section 4.1 (all 3 active-validator regimes) -/

/-- **Unconditional witness for Section 4.1 (`main.tex:955-969`)**: concretely exercises all three
active-validator regimes (`4,194,304` safe, `4,194,305` partial OOB with both safe and oversized
slots, and `4,196,352` universal OOB) as well as the exact oversized-committee count. -/
theorem nonvacuity_active_validator_bounds :
    (∀ slot index, index < getCommitteeCountPerSlot 4194304 →
      committeeSliceLength 4194304 (flatCommitteeIndex 4194304 slot index)
        (getTotalCommitteesPerEpoch 4194304) ≤ maxValidatorsPerCommittee) ∧
    (committeeSliceLength 4194305 (flatCommitteeIndex 4194305 31 63)
      (getTotalCommitteesPerEpoch 4194305) = 2049) ∧
    (committeeSliceLength 4194305 (flatCommitteeIndex 4194305 0 0)
      (getTotalCommitteesPerEpoch 4194305) = 2048) ∧
    (∀ slot index, index < getCommitteeCountPerSlot 4196352 →
      maxValidatorsPerCommittee <
        committeeSliceLength 4196352 (flatCommitteeIndex 4196352 slot index)
          (getTotalCommitteesPerEpoch 4196352)) := by
  refine ⟨fun slot index _ ↦ mainnet_committeeSliceLength_le_max_of_le (Nat.le_refl _),
    by decide, by decide,
    fun slot index _ ↦ mainnet_committeeSliceLength_gt_max_of_ge (Nat.le_refl _)⟩

/-! ## Non-degenerate GasperFFG witnesses on a 4-block branching `BlockStore` (Section 4.3) -/

/-- **Unconditional honest GasperFFG witness (`< 1/3` slashable)**: exhibits a well-formed
4-block branching `BlockStore` and 3 equal-stake validators who honestly `1`-finalise an epoch-1
checkpoint with `0` slashable stake. -/
theorem nonvacuity_gasper_safety_honest :
    ∃ (H : HashConfig ℕ) (store : BlockStore ℕ) (_ : WellFormedBlockTree H store)
      (stake : Fin 3 → ℕ) (votes : Fin 3 → Finset (FFGVote ℕ)) (c : Checkpoint ℕ),
      store.roots.card = 4 ∧
      0 < ∑ v : Fin 3, stake v ∧
      3 * (∑ v ∈ slashableValidators votes, stake v) < ∑ v : Fin 3, stake v ∧
      KFinalized store stake votes 1 c ∧
      c.epoch = 1 ∧ c.root ≠ store.genesisRoot := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := witnessRoots_pairwise_ne
  let stake : Fin 3 → ℕ := fun _ ↦ 32
  let c0 : Checkpoint ℕ := ⟨0, witnessStore3.genesisRoot⟩
  let c1 : Checkpoint ℕ := ⟨1, witnessRoot2⟩
  let c2 : Checkpoint ℕ := ⟨2, witnessRoot2⟩
  let v1 : FFGVote ℕ := ⟨c0, c1⟩
  let v2 : FFGVote ℕ := ⟨c1, c2⟩
  let votes : Fin 3 → Finset (FFGVote ℕ) := fun _ ↦ {v1, v2}
  have hr2 : witnessRoot2 ∈ witnessStore3.roots := by rw [witnessStore3_roots_eq]; simp
  have hl1 : SupermajorityLink witnessStore3 stake votes c0 c1 := by
    refine ⟨witnessStore3_wf.genesis_mem, hr2, by decide,
      isAncestor_genesis witnessStore3_wf hr2, ?_⟩
    have hv : votersFor votes c0 c1 = Finset.univ := by
      ext x; simp [votes, v1]
    rw [hv]
    decide
  have hl2 : SupermajorityLink witnessStore3 stake votes c1 c2 := by
    refine ⟨hr2, hr2, by decide, isAncestor_refl witnessStore3 _, ?_⟩
    have hv : votersFor votes c1 c2 = Finset.univ := by
      ext x; simp [votes, v2]
    rw [hv]
    decide
  have hj1 : Justified witnessStore3 stake votes c1 :=
    .link Justified.genesis hl1
  have hfin : KFinalized witnessStore3 stake votes 1 c1 := by
    refine ⟨by decide, hj1, fun i hi ↦ ?_, ⟨c2, rfl, hl2⟩⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨c1, rfl, hj1, isAncestor_refl witnessStore3 _⟩
  have hno_slash : slashableValidators votes = ∅ := by
    ext x
    simp only [mem_slashableValidators_iff, Finset.notMem_empty, iff_false]
    intro hsl
    rcases isSlashable_iff.mp hsl with hdbl | hsur
    · obtain ⟨m₁, hm₁, m₂, hm₂, hep, hne⟩ := isDoubleVoter_iff.mp hdbl
      simp only [votes, Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
      rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
      · exact hne rfl
      · simp [v1, v2, c1, c2] at hep
      · simp [v1, v2, c1, c2] at hep
      · exact hne rfl
    · obtain ⟨m₁, hm₁, m₂, hm₂, hs, ht⟩ := isSurroundVoter_iff.mp hsur
      simp only [votes, Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
      rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
      · simp [v1, c0] at hs
      · simp [v1, v2, c1, c2] at ht
      · simp [v1, v2, c0, c1] at hs
      · simp [v2, c1] at hs
  have hcard : witnessStore3.roots.card = 4 := by
    rw [witnessStore3_roots_eq]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h01.symm]
    · simp [h02.symm, h12.symm]
    · simp [h03.symm, h13.symm, h23.symm]
  refine ⟨witnessHashConfig, witnessStore3, witnessStore3_wf, stake, votes, c1,
    hcard, by decide, ?_, hfin, rfl, by rw [witnessStore3_genesisRoot]; exact h02.symm⟩
  rw [hno_slash]
  decide

/-- **Unconditional conflicting-finalisation witness for `accountable_safety`**: exhibits a
well-formed 4-block branching `BlockStore` and 3 equal-stake validators where Byzantine validator
`2` (`1/3` of total stake) double-votes across two conflicting forks, producing two conflicting
`1`-finalised checkpoints and witnessing the exact `≥ 1/3` slashing threshold. -/
theorem nonvacuity_gasper_accountable_safety_slashed :
    ∃ (H : HashConfig ℕ) (store : BlockStore ℕ) (_ : WellFormedBlockTree H store)
      (stake : Fin 3 → ℕ) (votes : Fin 3 → Finset (FFGVote ℕ)) (c₁ c₂ : Checkpoint ℕ),
      0 < ∑ v : Fin 3, stake v ∧
      KFinalized store stake votes 1 c₁ ∧
      KFinalized store stake votes 1 c₂ ∧
      Conflicts store c₁.root c₂.root ∧
      ∑ v : Fin 3, stake v ≤ 3 * (∑ v ∈ slashableValidators votes, stake v) := by
  let stake : Fin 3 → ℕ := fun _ ↦ 32
  let c0 : Checkpoint ℕ := ⟨0, witnessStore3.genesisRoot⟩
  let c1 : Checkpoint ℕ := ⟨1, witnessRoot2⟩
  let c1' : Checkpoint ℕ := ⟨2, witnessRoot2⟩
  let c2 : Checkpoint ℕ := ⟨1, witnessRoot3⟩
  let c2' : Checkpoint ℕ := ⟨2, witnessRoot3⟩
  let votes : Fin 3 → Finset (FFGVote ℕ) := fun v ↦
    match v.val with
    | 0 => {⟨c0, c1⟩, ⟨c1, c1'⟩}
    | 1 => {⟨c0, c2⟩, ⟨c2, c2'⟩}
    | _ => {⟨c0, c1⟩, ⟨c1, c1'⟩, ⟨c0, c2⟩, ⟨c2, c2'⟩}
  have hr2 : witnessRoot2 ∈ witnessStore3.roots := by rw [witnessStore3_roots_eq]; simp
  have hr3 : witnessRoot3 ∈ witnessStore3.roots := by rw [witnessStore3_roots_eq]; simp
  have hsub02 : ({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) ⊆ votersFor votes c0 c1 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [votes]
  have hsub02' : ({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) ⊆ votersFor votes c1 c1' := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [votes]
  have hsub12 : ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) ⊆ votersFor votes c0 c2 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [votes]
  have hsub12' : ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) ⊆ votersFor votes c2 c2' := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [votes]
  have hsum02 : 2 * (∑ v : Fin 3, stake v) ≤ 3 * (∑ v ∈ ({(0 : Fin 3), 2} : Finset _), stake v) :=
    by decide
  have hsum12 : 2 * (∑ v : Fin 3, stake v) ≤ 3 * (∑ v ∈ ({(1 : Fin 3), 2} : Finset _), stake v) :=
    by decide
  have hl1 : SupermajorityLink witnessStore3 stake votes c0 c1 :=
    ⟨witnessStore3_wf.genesis_mem, hr2, by decide,
      isAncestor_genesis witnessStore3_wf hr2,
      Nat.le_trans hsum02 (Nat.mul_le_mul_left 3 (Finset.sum_le_sum_of_subset hsub02))⟩
  have hl1' : SupermajorityLink witnessStore3 stake votes c1 c1' :=
    ⟨hr2, hr2, by decide, isAncestor_refl witnessStore3 _,
      Nat.le_trans hsum02 (Nat.mul_le_mul_left 3 (Finset.sum_le_sum_of_subset hsub02'))⟩
  have hl2 : SupermajorityLink witnessStore3 stake votes c0 c2 :=
    ⟨witnessStore3_wf.genesis_mem, hr3, by decide,
      isAncestor_genesis witnessStore3_wf hr3,
      Nat.le_trans hsum12 (Nat.mul_le_mul_left 3 (Finset.sum_le_sum_of_subset hsub12))⟩
  have hl2' : SupermajorityLink witnessStore3 stake votes c2 c2' :=
    ⟨hr3, hr3, by decide, isAncestor_refl witnessStore3 _,
      Nat.le_trans hsum12 (Nat.mul_le_mul_left 3 (Finset.sum_le_sum_of_subset hsub12'))⟩
  have hj1 : Justified witnessStore3 stake votes c1 := .link Justified.genesis hl1
  have hj2 : Justified witnessStore3 stake votes c2 := .link Justified.genesis hl2
  have hfin1 : KFinalized witnessStore3 stake votes 1 c1 :=
    ⟨by decide, hj1, fun i hi ↦ by
      have : i = 0 := by omega
      subst this; exact ⟨c1, rfl, hj1, isAncestor_refl witnessStore3 _⟩, ⟨c1', rfl, hl1'⟩⟩
  have hfin2 : KFinalized witnessStore3 stake votes 1 c2 :=
    ⟨by decide, hj2, fun i hi ↦ by
      have : i = 0 := by omega
      subst this; exact ⟨c2, rfl, hj2, isAncestor_refl witnessStore3 _⟩, ⟨c2', rfl, hl2'⟩⟩
  exact ⟨witnessHashConfig, witnessStore3, witnessStore3_wf, stake, votes, c1, c2, by decide,
    hfin1, hfin2, witnessStore3_conflicts_r2_r3,
    accountable_safety witnessStore3_wf hfin1 hfin2 witnessStore3_conflicts_r2_r3⟩

end Papers.arxiv_2110_12909
