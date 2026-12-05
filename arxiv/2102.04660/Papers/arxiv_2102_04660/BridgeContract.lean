module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Drew Stone, "Trustless, privacy-preserving
   blockchain bridges", arXiv:2102.04660, https://arxiv.org/abs/2102.04660. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04660.MerkleSnark
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind

/-!
# Bridge Smart Contract Design and Proposition 2 (`arXiv:2102.04660`, Sections 3–4.1)

This module formalizes the two-chain bridge smart contract `S_A` / `S_B` and liveness
(Proposition 2) from Sections 3 and 4.1 (`main.tex:171-242`) of Drew Stone, *Trustless,
privacy-preserving blockchain bridges* (`arXiv:2102.04660`):

- **Definitions 4–7 (`main.tex:215-226`)**: smart contract state variables `nullifiers`,
  `A_roots`, `B_roots`, `B_headers` (noting that `main.tex:225` prints `B_roots` where the
  contract specification box at `main.tex:206` and interface at `main.tex:230-232` define
  `B_headers`), `initialised`, Merkle tree `I`, and token balance.
- **Smart contract interface (`main.tex:208-212, 228-235`)**: `Setup`, `Add_Header`,
  `Add_Bridge_State`, `Deposit`, and `Withdraw`.
- **Proposition 2 (`main.tex:237-242`)**: there exists a time `D' ≥ D` such that a user
  depositing on `S_A` can transfer tokens from `S_A` to `S_B` and withdraw them on `S_B` with
  probability `1 - negl(λ)` (including the combined probabilistic light-client + zkSNARK union
  bound).

## Main definitions

- `Papers.arxiv_2102_04660.ChainId`: the two bridged blockchains `A` and `B`.
- `Papers.arxiv_2102_04660.BridgeContractState`: smart contract state of `S_A` or `S_B`
  (Definitions 4–7, `main.tex:199-226`).
- `Papers.arxiv_2102_04660.BridgeContractState.setup`, `.addHeader`, `.addBridgeState`,
  `.deposit`, `.withdraw`: the five smart contract entrypoints (`main.tex:228-235`).

## Main results

- `Papers.arxiv_2102_04660.deposit_dualMerkleRelation_left`,
  `deposit_dualMerkleRelation_right`: an accepted deposit yields a valid witness for
  `ℛ_{MR_A} ∪ ℛ_{MR_B}`.
- `Papers.arxiv_2102_04660.proposition_2_cross_chain_transfer`: Proposition 2
  (`main.tex:237-242`), existence of `D' ≥ D` enabling successful withdrawal on `S_B` with
  probability `1 - negl(λ)`.
- `Papers.arxiv_2102_04660.proposition_2_with_probabilistic_light_client`: end-to-end
  probabilistic light-client + zkSNARK transfer liveness with combined negligible failure rate.
-/

public section

namespace Papers.arxiv_2102_04660

open scoped NNReal

/-! ### Bridged Chains and Smart Contract State (Definitions 4–7, `main.tex:199-226`) -/

/-- The two bridged smart-contract blockchains `A` and `B` (`main.tex:172`). -/
public inductive ChainId : Type
  /-- Blockchain `A` hosting contract `S_A`. -/
  | A
  /-- Blockchain `B` hosting contract `S_B`. -/
  | B
  deriving DecidableEq, Repr

/-- The opposite blockchain in the two-chain bridge. -/
public def ChainId.other : ChainId → ChainId
  | .A => .B
  | .B => .A

@[simp]
public theorem ChainId.other_other (c : ChainId) : c.other.other = c := by
  cases c <;> rfl

public theorem ChainId.other_ne (c : ChainId) : c.other ≠ c := by
  cases c <;> decide

/-- **Definitions 4–7 (`main.tex:199-226`)**: On-chain state of a bridge smart contract
(`S_A` on chain `A`, symmetrically `S_B` on chain `B`):
- `merkleTree`: local fixed-height Merkle tree `I` (`main.tex:201`);
- `nullifiers`: public nullifiers exposed locally or relayed from the remote chain
  (Definition 4, `main.tex:215-217`);
- `localRoots`: intermediate roots of the local Merkle tree (`A_roots` on `S_A`, `B_roots`
  on `S_B`; Definitions 5–6, `main.tex:218-223`);
- `remoteRoots`: verified intermediate roots of the bridged chain's Merkle tree (`B_roots`
  on `S_A`, `A_roots` on `S_B`; Definitions 5–6, `main.tex:218-223`);
- `remoteHeaders`: verified block headers of the bridged chain (`B_headers` on `S_A`;
  Definition 7, `main.tex:206, 224-226`);
- `initialised`: whether `Setup` has completed (`main.tex:207`);
- `balance`: cryptocurrency balance held by the smart contract (`main.tex:176`). -/
@[ext]
public structure BridgeContractState (Header : Type*) (p h : ℕ) where
  /-- Local Merkle tree instance `I` (`main.tex:201`). -/
  merkleTree : FieldMerkleTree p h
  /-- Set of exposed/relayed nullifiers (`main.tex:202, 215-217`). -/
  nullifiers : Finset (ZMod p)
  /-- Historical Merkle roots of the local tree (`main.tex:203, 218-220`). -/
  localRoots : List (ZMod p)
  /-- Relayed Merkle roots of the remote chain's tree (`main.tex:204, 221-223`). -/
  remoteRoots : List (ZMod p)
  /-- Verified remote chain block headers (`main.tex:206, 224-226`). -/
  remoteHeaders : List Header
  /-- Light-client initialization flag (`main.tex:207`). -/
  initialised : Bool
  /-- Token balance owned by the contract (`main.tex:176`). -/
  balance : ℕ

/-- The `A_roots` collection viewed on chain `c` (`localRoots` on `S_A`, `remoteRoots` on
`S_B`; Definition 5, `main.tex:218-220`). -/
public def BridgeContractState.aRoots {Header : Type*} {p h : ℕ}
    (c : ChainId) (s : BridgeContractState Header p h) : List (ZMod p) :=
  match c with
  | .A => s.localRoots
  | .B => s.remoteRoots

@[simp]
public theorem BridgeContractState.aRoots_A {Header : Type*} {p h : ℕ}
    (s : BridgeContractState Header p h) : s.aRoots .A = s.localRoots := by rfl

@[simp]
public theorem BridgeContractState.aRoots_B {Header : Type*} {p h : ℕ}
    (s : BridgeContractState Header p h) : s.aRoots .B = s.remoteRoots := by rfl

/-- The `B_roots` collection viewed on chain `c` (`remoteRoots` on `S_A`, `localRoots` on
`S_B`; Definition 6, `main.tex:221-223`). -/
public def BridgeContractState.bRoots {Header : Type*} {p h : ℕ}
    (c : ChainId) (s : BridgeContractState Header p h) : List (ZMod p) :=
  match c with
  | .A => s.remoteRoots
  | .B => s.localRoots

@[simp]
public theorem BridgeContractState.bRoots_A {Header : Type*} {p h : ℕ}
    (s : BridgeContractState Header p h) : s.bRoots .A = s.remoteRoots := by rfl

@[simp]
public theorem BridgeContractState.bRoots_B {Header : Type*} {p h : ℕ}
    (s : BridgeContractState Header p h) : s.bRoots .B = s.localRoots := by rfl

/-- Uninitialized contract state (`main.tex:181, 207`): empty data structures and
`initialised = false`. -/
public def BridgeContractState.uninitialised (Header : Type*) (p h : ℕ) :
    BridgeContractState Header p h where
  merkleTree := FieldMerkleTree.empty p h
  nullifiers := ∅
  localRoots := []
  remoteRoots := []
  remoteHeaders := []
  initialised := false
  balance := 0

/-! ### Smart Contract Interface (`main.tex:208-212, 228-235`) -/

/-- `Setup(B_0, h, λ, C)` (`main.tex:230`): initializes the empty Merkle tree, records the
genesis remote block header `B_0`, genesis roots, and sets `initialised = true`. -/
public def BridgeContractState.setup {Header : Type*} {p h : ℕ}
    (compress : ZMod p → ZMod p → ZMod p) (defaultLeaf : ZMod p)
    (genesisHeader : Header) (genesisRemoteRoot : ZMod p) (initBalance : ℕ) :
    BridgeContractState Header p h :=
  let I0 := FieldMerkleTree.empty p h
  { merkleTree := I0
    nullifiers := ∅
    localRoots := [I0.root compress defaultLeaf]
    remoteRoots := [genesisRemoteRoot]
    remoteHeaders := [genesisHeader]
    initialised := true
    balance := initBalance }

@[simp]
public theorem BridgeContractState.setup_initialised {Header : Type*} {p h : ℕ}
    (compress : ZMod p → ZMod p → ZMod p) (defaultLeaf : ZMod p)
    (genesisHeader : Header) (genesisRemoteRoot : ZMod p) (initBalance : ℕ) :
    (BridgeContractState.setup (h := h) compress defaultLeaf genesisHeader
      genesisRemoteRoot initBalance).initialised = true := by rfl

@[simp]
public theorem BridgeContractState.setup_merkleTree {Header : Type*} {p h : ℕ}
    (compress : ZMod p → ZMod p → ZMod p) (defaultLeaf : ZMod p)
    (genesisHeader : Header) (genesisRemoteRoot : ZMod p) (initBalance : ℕ) :
    (BridgeContractState.setup (h := h) compress defaultLeaf genesisHeader
      genesisRemoteRoot initBalance).merkleTree = FieldMerkleTree.empty p h := by rfl

/-- `Add_Header(B_i, φ)` (`main.tex:231`): verifies the consensus/PoW proof `φ` for remote
header `B_i` and appends `B_i` to `remoteHeaders` when initialized. -/
public def BridgeContractState.addHeader {Header ProofPoW : Type*} {p h : ℕ}
    (verifyHeader : Header → ProofPoW → Bool)
    (s : BridgeContractState Header p h) (hdr : Header) (phi : ProofPoW) :
    Bool × BridgeContractState Header p h :=
  if s.initialised && verifyHeader hdr phi then
    (true, { s with remoteHeaders := s.remoteHeaders ++ [hdr] })
  else
    (false, s)

/-- `Add_Bridge_State(C, S, k)` (`main.tex:232`): verifies a relayed bridge state update
(new remote root `remoteRoot` and newly exposed remote nullifiers `relayedNullifiers`) against
header `remoteHeaders[k]?` when initialized, appending `remoteRoot` to `remoteRoots` and
recording `relayedNullifiers` in `nullifiers`. -/
public def BridgeContractState.addBridgeState {Header StateProof : Type*} {p h : ℕ}
    (verifyState : Header → ZMod p → Finset (ZMod p) → StateProof → Bool)
    (s : BridgeContractState Header p h) (remoteRoot : ZMod p)
    (relayedNullifiers : Finset (ZMod p)) (proof : StateProof) (k : ℕ) :
    Bool × BridgeContractState Header p h :=
  if s.initialised then
    match s.remoteHeaders[k]? with
    | none => (false, s)
    | some hdr =>
      if verifyState hdr remoteRoot relayedNullifiers proof then
        (true,
          { s with
            remoteRoots := s.remoteRoots ++ [remoteRoot]
            nullifiers := s.nullifiers ∪ relayedNullifiers })
      else
        (false, s)
  else
    (false, s)

/-- `Deposit(v, z)` (`main.tex:190, 233`): checks contract initialization and fixed deposit
denomination `v = denom`, inserts commitment `z` into the local Merkle tree via `Add`, records
the updated Merkle root in `localRoots`, and credits `v` to the contract's balance. -/
public def BridgeContractState.deposit {Header : Type*} {p h : ℕ}
    (compress : ZMod p → ZMod p → ZMod p) (defaultLeaf : ZMod p) (denom : ℕ)
    (s : BridgeContractState Header p h) (v : ℕ) (z : ZMod p) :
    Bool × BridgeContractState Header p h :=
  if s.initialised && decide (v = denom) then
    let res := s.merkleTree.add z
    if res.1 then
      let newRoot := res.2.root compress defaultLeaf
      (true,
        { s with
          merkleTree := res.2
          localRoots := s.localRoots ++ [newRoot]
          balance := s.balance + v })
    else
      (false, s)
  else
    (false, s)

/-- Explicit post-state equation when `deposit` succeeds on an initialized contract below
capacity. -/
public theorem BridgeContractState.deposit_of_init_lt {Header : Type*} {p h : ℕ}
    (compress : ZMod p → ZMod p → ZMod p) (defaultLeaf : ZMod p) (denom : ℕ)
    {s : BridgeContractState Header p h} {z : ZMod p}
    (hInit : s.initialised = true) (hCap : s.merkleTree.leaves.length < 2 ^ h) :
    s.deposit compress defaultLeaf denom denom z =
      (true,
        { s with
          merkleTree := (s.merkleTree.add z).2
          localRoots := s.localRoots ++ [(s.merkleTree.add z).2.root compress defaultLeaf]
          balance := s.balance + denom }) := by
  have hAdd := FieldMerkleTree.add_of_lt (y := z) hCap
  simp [BridgeContractState.deposit, hInit, hAdd.1]

/-- Acceptance predicate for `Withdraw(π_I, MR_A, MR_B, sn)` (`main.tex:234`): checks
initialization, membership of `MR_A` in `A_roots` and `MR_B` in `B_roots`, freshness
`sn ∉ nullifiers`, sufficient balance `denom ≤ balance`, and zkSNARK verification
`Verify_Snark(pp, (MR_A, MR_B, sn), π_I)`. -/
public def BridgeContractState.withdrawAccepts {Header PP Proof : Type*} {p h : ℕ}
    (snark : SnarkProtocol PP (ZMod p × ZMod p × ZMod p) (MerkleWitness p h) Proof)
    (pp : PP) (denom : ℕ) (c : ChainId)
    (s : BridgeContractState Header p h)
    (pi : Proof) (mrA mrB sn : ZMod p) : Bool :=
  s.initialised && decide (mrA ∈ s.aRoots c) && decide (mrB ∈ s.bRoots c) &&
    decide (sn ∉ s.nullifiers) && decide (denom ≤ s.balance) &&
    snark.verify pp (mrA, mrB, sn) pi

/-- `Withdraw(π_I, MR_A, MR_B, sn)` (`main.tex:234`): if `withdrawAccepts` holds, inserts `sn`
into `nullifiers` and releases `denom` tokens from the contract balance. -/
public def BridgeContractState.withdraw {Header PP Proof : Type*} {p h : ℕ}
    (snark : SnarkProtocol PP (ZMod p × ZMod p × ZMod p) (MerkleWitness p h) Proof)
    (pp : PP) (denom : ℕ) (c : ChainId)
    (s : BridgeContractState Header p h)
    (pi : Proof) (mrA mrB sn : ZMod p) :
    Bool × BridgeContractState Header p h :=
  if s.withdrawAccepts snark pp denom c pi mrA mrB sn then
    (true,
      { s with
        nullifiers := insert sn s.nullifiers
        balance := s.balance - denom })
  else
    (false, s)

/-! ### Deposit-to-Witness Lemmas and Proposition 2 (`main.tex:237-242`) -/

/-- A valid deposit `z = H₂(r, s)` into an initialized contract `s` below capacity succeeds,
records the updated Merkle root `mr` in `localRoots`, and produces a concrete `MerkleWitness`
satisfying `merkleRelation` with nullifier `sn = H₁(r)`. -/
public theorem BridgeContractState.deposit_yields_witness {Header : Type*} {p h : ℕ}
    (hash1 : ZMod p → ZMod p) (hash2 : ZMod p → ZMod p → ZMod p)
    (defaultLeaf : ZMod p) (denom : ℕ)
    {s : BridgeContractState Header p h}
    (hInit : s.initialised = true) (hCap : s.merkleTree.leaves.length < 2 ^ h)
    (r sRand : ZMod p) :
    let res := s.deposit hash2 defaultLeaf denom denom (hash2 r sRand)
    let mr := res.2.merkleTree.root hash2 defaultLeaf
    res.1 = true ∧
      mr ∈ res.2.localRoots ∧
      res.2.balance = s.balance + denom ∧
      ∃ w : MerkleWitness p h, merkleRelation hash1 hash2 (mr, hash1 r) w := by
  have hAdd := FieldMerkleTree.add_of_lt (y := hash2 r sRand) hCap
  have hDep : s.deposit hash2 defaultLeaf denom denom (hash2 r sRand) =
      (true,
        { s with
          merkleTree := (s.merkleTree.add (hash2 r sRand)).2
          localRoots := s.localRoots ++
            [(s.merkleTree.add (hash2 r sRand)).2.root hash2 defaultLeaf]
          balance := s.balance + denom }) := by
    simp [BridgeContractState.deposit, hInit, hAdd.1]
  dsimp only
  rw [hDep]
  refine ⟨rfl, List.mem_append_right _ (List.mem_singleton_self _), rfl, ?_⟩
  let I' := (s.merkleTree.add (hash2 r sRand)).2
  have hIdxLt : s.merkleTree.leaves.length < I'.leaves.length := by
    rw [hAdd.2, List.length_append, List.length_singleton]
    omega
  let idx : Fin (2 ^ h) := ⟨s.merkleTree.leaves.length, hCap⟩
  have hLeaf : I'.leafAt defaultLeaf idx = hash2 r sRand := by
    have hEq := I'.leafAt_of_lt defaultLeaf hIdxLt
    have hGet : I'.leaves[s.merkleTree.leaves.length]'hIdxLt = hash2 r sRand := by
      simp [I', hAdd.2]
    simpa [idx] using hEq.trans hGet
  have hPath := verifyMerklePath_pathOf hash2 defaultLeaf I' idx
  rw [hLeaf] at hPath
  exact ⟨⟨r, sRand, I'.pathOf hash2 defaultLeaf idx⟩, merkleRelation_iff.mpr ⟨rfl, hPath⟩⟩

/-- Withdrawal game on chain `c`: sample `pp ← Setup(1^λ)` and `π ← Prove(pp, (mrA, mrB, sn), w)`,
then execute `s.withdraw` and return whether withdrawal succeeds (`main.tex:193, 234, 241`). -/
public noncomputable def bridgeWithdrawGame {Header PP Proof : Type*} {p h : ℕ}
    (snark : SnarkProtocol PP (ZMod p × ZMod p × ZMod p) (MerkleWitness p h) Proof)
    (denom : ℕ) (c : ChainId) (s : BridgeContractState Header p h)
    (mrA mrB sn : ZMod p) (w : MerkleWitness p h) (lam : ℕ) : Cslib.Crypto.Game :=
  (snark.setup lam).bind fun pp ↦
    (snark.prove pp (mrA, mrB, sn) w).bind fun pi ↦
      PMF.pure (s.withdraw snark pp denom c pi mrA mrB sn).1

/-- When the contract's non-SNARK preconditions hold (`initialised`, valid roots `mrA`, `mrB`,
fresh nullifier `sn`, sufficient balance), `bridgeWithdrawGame` coincides identically with
`completenessGame`. -/
public theorem bridgeWithdrawGame_eq_completenessGame {Header PP Proof : Type*} {p h : ℕ}
    (snark : SnarkProtocol PP (ZMod p × ZMod p × ZMod p) (MerkleWitness p h) Proof)
    (denom : ℕ) (c : ChainId) {s : BridgeContractState Header p h}
    {mrA mrB sn : ZMod p} (w : MerkleWitness p h)
    (hInit : s.initialised = true)
    (hA : mrA ∈ s.aRoots c) (hB : mrB ∈ s.bRoots c)
    (hSn : sn ∉ s.nullifiers) (hBal : denom ≤ s.balance) (lam : ℕ) :
    bridgeWithdrawGame snark denom c s mrA mrB sn w lam =
      completenessGame snark (mrA, mrB, sn) w lam := by
  unfold bridgeWithdrawGame
  apply completenessGame_eq_bind_of_verify_eq
  intro pp pi
  unfold BridgeContractState.withdraw BridgeContractState.withdrawAccepts
  simp only [hInit, hA, hB, hSn, hBal, decide_true, Bool.true_and]
  cases snark.verify pp (mrA, mrB, sn) pi <;> rfl

/-- **Proposition 2 (`main.tex:237-242`)**: Suppose the light-client relayer propagates `S_A`'s
Merkle root to `S_B` within bounded delay `D`, and `snark` satisfies completeness for
`ℛ_{MR_A} ∪ ℛ_{MR_B}` (Proposition 1). After user `u` deposits `denom` tokens with commitment
`z = H₂(r, s)` on `S_A` at time `t`, there exists a delay `D' ≥ D` (namely `D' = D`) and a
witness `w` such that `u` can withdraw on `S_B` at time `t + D'` with success probability
`1 - ε(λ)` for a negligible function `ε`. -/
public theorem proposition_2_cross_chain_transfer {Header PP Proof : Type*} {p h : ℕ}
    (hash1 : ZMod p → ZMod p) (hash2 : ZMod p → ZMod p → ZMod p)
    (defaultLeaf : ZMod p) (denom : ℕ)
    (snark : SnarkProtocol PP (ZMod p × ZMod p × ZMod p) (MerkleWitness p h) Proof)
    (hComp : SnarkCompleteness snark (dualMerkleRelation hash1 hash2))
    (D t : ℕ)
    (stateA stateB : ℕ → BridgeContractState Header p h)
    (r sRand : ZMod p)
    (hInitA : (stateA t).initialised = true)
    (hCapA : (stateA t).merkleTree.leaves.length < 2 ^ h)
    (hRelay : ∀ mr,
      mr ∈ ((stateA t).deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2.localRoots →
      mr ∈ (stateB (t + D)).aRoots .B)
    (hInitB : (stateB (t + D)).initialised = true)
    (hRootB : ∃ mrB, mrB ∈ (stateB (t + D)).bRoots .B)
    (hFresh : hash1 r ∉ (stateB (t + D)).nullifiers)
    (hBalB : denom ≤ (stateB (t + D)).balance) :
    ∃ D' : ℕ, D' ≥ D ∧
      let postA := ((stateA t).deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2
      let mrA := postA.merkleTree.root hash2 defaultLeaf
      ∃ mrB ∈ (stateB (t + D')).bRoots .B,
        ∃ w : MerkleWitness p h,
          mrA ∈ (stateB (t + D')).aRoots .B ∧
          ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
            ∀ lam,
              (Cslib.Crypto.Game.succProbability
                (bridgeWithdrawGame snark denom .B (stateB (t + D'))
                  mrA mrB (hash1 r) w lam) : ℝ) =
                1 - (ε lam : ℝ) := by
  refine ⟨D, le_rfl, ?_⟩
  dsimp only
  obtain ⟨hDepOk, hMrMem, _, w, hRelSingle⟩ :=
    (stateA t).deposit_yields_witness hash1 hash2 defaultLeaf denom hInitA hCapA r sRand
  have hMrOnB :
      ((stateA t).deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2.merkleTree.root
        hash2 defaultLeaf ∈ (stateB (t + D)).aRoots .B :=
    hRelay _ hMrMem
  obtain ⟨mrB, hMrB⟩ := hRootB
  refine ⟨mrB, hMrB, w, hMrOnB, ?_⟩
  have hRelDual : dualMerkleRelation hash1 hash2
      (((stateA t).deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2.merkleTree.root
        hash2 defaultLeaf, mrB, hash1 r) w :=
    dualMerkleRelation_of_left hRelSingle
  obtain ⟨ε, hNeg, hProb⟩ := hComp.succProbability_eq_one_sub hRelDual
  refine ⟨ε, hNeg, fun lam ↦ ?_⟩
  rw [bridgeWithdrawGame_eq_completenessGame snark denom .B w hInitB hMrOnB hMrB hFresh hBalB lam]
  exact hProb lam

/-- End-to-end probabilistic cross-chain transfer game combining a probabilistic light-client
relay experiment `lcRelay : ℕ → Cslib.Crypto.Game` (`main.tex:174`, succeeding with probability
`1 - negl(λ)`) and the zkSNARK withdrawal game on `S_B`. -/
public noncomputable def endToEndTransferGame {Header PP Proof : Type*} {p h : ℕ}
    (lcRelay : ℕ → Cslib.Crypto.Game)
    (snark : SnarkProtocol PP (ZMod p × ZMod p × ZMod p) (MerkleWitness p h) Proof)
    (denom : ℕ) (sB : BridgeContractState Header p h)
    (mrA mrB sn : ZMod p) (w : MerkleWitness p h) (lam : ℕ) : Cslib.Crypto.Game :=
  (lcRelay lam).bind fun ok ↦
    if ok then bridgeWithdrawGame snark denom .B sB mrA mrB sn w lam else PMF.pure false

/-- **Proposition 2 (with probabilistic light-client verification, `main.tex:174, 237-242`)**:
Combining a light client whose relay verification fails with negligible probability `ε_LC` and
a complete zkSNARK whose proof verification fails with negligible probability `ε_ZK`, the
end-to-end cross-chain transfer fails with probability at most `ε_LC(λ) + ε_ZK(λ)` (which is
negligible), hence succeeds with probability at least `1 - (ε_LC(λ) + ε_ZK(λ))`. -/
public theorem proposition_2_with_probabilistic_light_client {Header PP Proof : Type*} {p h : ℕ}
    (hash1 : ZMod p → ZMod p) (hash2 : ZMod p → ZMod p → ZMod p)
    (defaultLeaf : ZMod p) (denom : ℕ)
    (lcRelay : ℕ → Cslib.Crypto.Game)
    (hLC : Negligible (fun lam ↦ Cslib.Crypto.Game.failProbability (lcRelay lam)))
    (snark : SnarkProtocol PP (ZMod p × ZMod p × ZMod p) (MerkleWitness p h) Proof)
    (hComp : SnarkCompleteness snark (dualMerkleRelation hash1 hash2))
    (D t : ℕ)
    (stateA stateB : ℕ → BridgeContractState Header p h)
    (r sRand : ZMod p)
    (hInitA : (stateA t).initialised = true)
    (hCapA : (stateA t).merkleTree.leaves.length < 2 ^ h)
    (hRelay : ∀ mr,
      mr ∈ ((stateA t).deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2.localRoots →
      mr ∈ (stateB (t + D)).aRoots .B)
    (hInitB : (stateB (t + D)).initialised = true)
    (hRootB : ∃ mrB, mrB ∈ (stateB (t + D)).bRoots .B)
    (hFresh : hash1 r ∉ (stateB (t + D)).nullifiers)
    (hBalB : denom ≤ (stateB (t + D)).balance) :
    ∃ D' : ℕ, D' ≥ D ∧
      let postA := ((stateA t).deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2
      let mrA := postA.merkleTree.root hash2 defaultLeaf
      ∃ mrB ∈ (stateB (t + D')).bRoots .B,
        ∃ w : MerkleWitness p h,
          ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
            ∀ lam,
              1 - (ε lam : ℝ) ≤
                (Cslib.Crypto.Game.succProbability
                  (endToEndTransferGame lcRelay snark denom (stateB (t + D'))
                    mrA mrB (hash1 r) w lam) : ℝ) := by
  refine ⟨D, le_rfl, ?_⟩
  dsimp only
  obtain ⟨_, hMrMem, _, w, hRelSingle⟩ :=
    (stateA t).deposit_yields_witness hash1 hash2 defaultLeaf denom hInitA hCapA r sRand
  have hMrOnB := hRelay _ hMrMem
  obtain ⟨mrB, hMrB⟩ := hRootB
  refine ⟨mrB, hMrB, w, ?_⟩
  let mrA :=
    ((stateA t).deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2.merkleTree.root
      hash2 defaultLeaf
  have hRelDual : dualMerkleRelation hash1 hash2 (mrA, mrB, hash1 r) w :=
    dualMerkleRelation_of_left hRelSingle
  let εZK : ℕ → ℝ≥0 :=
    fun lam ↦ Cslib.Crypto.Game.failProbability (completenessGame snark (mrA, mrB, hash1 r) w lam)
  let εLC : ℕ → ℝ≥0 := fun lam ↦ Cslib.Crypto.Game.failProbability (lcRelay lam)
  refine ⟨εLC + εZK, hLC.add (hComp.negligible_fail hRelDual), fun lam ↦ ?_⟩
  let g := endToEndTransferGame lcRelay snark denom (stateB (t + D)) mrA mrB (hash1 r) w lam
  let gw := completenessGame snark (mrA, mrB, hash1 r) w lam
  have hFailLe : Cslib.Crypto.Game.failProbability g ≤ εLC lam + εZK lam := by
    have hEq : g false = lcRelay lam false * 1 + lcRelay lam true * gw false := by
      unfold g endToEndTransferGame
      rw [PMF.bind_apply, tsum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply_self]
      rw [bridgeWithdrawGame_eq_completenessGame snark denom .B w hInitB hMrOnB hMrB hFresh
        hBalB lam]
    have hLeENN : g false ≤ lcRelay lam false + gw false := by
      rw [hEq, mul_one]
      have hMul : lcRelay lam true * gw false ≤ 1 * gw false :=
        mul_le_mul_left (PMF.coe_le_one (lcRelay lam) true) (gw false)
      rw [one_mul] at hMul
      exact add_le_add_right hMul (lcRelay lam false)
    have hToNN := ENNReal.toNNReal_mono
      (ENNReal.add_ne_top.mpr ⟨(lcRelay lam).apply_ne_top false, gw.apply_ne_top false⟩) hLeENN
    rw [ENNReal.toNNReal_add ((lcRelay lam).apply_ne_top false) (gw.apply_ne_top false)] at hToNN
    exact hToNN
  have hSum : (Cslib.Crypto.Game.succProbability g : ℝ) +
      (Cslib.Crypto.Game.failProbability g : ℝ) = 1 := by
    exact_mod_cast Cslib.Crypto.Game.succProbability_add_failProbability g
  have hFailR : (Cslib.Crypto.Game.failProbability g : ℝ) ≤ (εLC lam : ℝ) + (εZK lam : ℝ) := by
    exact_mod_cast hFailLe
  have hAddR : ((εLC + εZK) lam : ℝ) = (εLC lam : ℝ) + (εZK lam : ℝ) := by
    simp [Pi.add_apply]
  rw [hAddR]
  linarith

end Papers.arxiv_2102_04660
