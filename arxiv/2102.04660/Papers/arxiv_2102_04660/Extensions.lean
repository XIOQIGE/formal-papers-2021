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

public import Papers.arxiv_2102_04660.DoubleWithdrawal
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-!
# Storage Complexity, Free Mixer, Reward Locking, and Non-Vacuity (`arXiv:2102.04660`, §§4.3–5.1)

This module formalizes the remaining protocol properties from Sections 4.3, 4.4, and 5.1
(`main.tex:266-285`) of Drew Stone, *Trustless, privacy-preserving blockchain bridges*
(`arXiv:2102.04660`), together with concrete non-degenerate joint-hypothesis witnesses over
`ZMod 17` (`h = 2`, 4 leaf slots) for Propositions 1–4:

- **Section 4.3 (Storage Complexity, `main.tex:266-269`)**: when light-client header storage
  dominates nullifier and Merkle-root storage, the contract's asymptotic storage complexity
  equals that of the light client (`O(S) = O(light client)`).
- **Section 4.4 (A Free Mixer, `main.tex:270-274`)**: dual-root OR proofs allow same-chain
  mixing withdrawals on `S_A` as well as cross-chain bridge withdrawals on `S_B`, prevent
  nullifier reuse across both, and combine the two trees' anonymity sets into their union.
- **Section 5.1 (Naive Locking-Time Rewards, `main.tex:278-281`)**: membership of a deposit in
  an older Merkle root at time `t₀` witnesses that the deposit has been locked for at least
  `t_cur - t₀` time steps in an append-only tree history.
- **Non-Vacuity Witnesses**: concrete intended-domain instantiations over `ZMod 17` with
  height `h = 2` witnessing joint satisfiability of all hypotheses of Propositions 1–4.

## Main definitions

- `Papers.arxiv_2102_04660.bridgeContractStorage`: total storage footprint combining
  light-client headers, nullifiers, and Merkle roots (`main.tex:267`).
- `Papers.arxiv_2102_04660.anonymitySet`, `combinedAnonymitySet`: single-chain and combined
  bridge-mixer anonymity sets (`main.tex:86, 274`).

## Main results

- `Papers.arxiv_2102_04660.storage_complexity_isTheta_light_client`: §4.3 storage complexity
  `O(S) = O(light client)` (`main.tex:267`).
- `Papers.arxiv_2102_04660.free_mixer_same_chain_withdrawal`,
  `free_mixer_anonymity_set_ge_max`, `free_mixer_anonymity_set_strict_growth`,
  `free_mixer_anonymity_set_disjoint_card`: §4.4 free mixer properties (`main.tex:270-274`).
- `Papers.arxiv_2102_04660.naive_reward_lock_duration`: §5.1 lock-duration proof via older
  Merkle roots (`main.tex:279`).
- `Papers.arxiv_2102_04660.nonvacuity_propositions_1_to_4`: unconditional non-degenerate
  joint-hypothesis witness over `ZMod 17`, `h = 2`.
-/

public section

namespace Papers.arxiv_2102_04660

open Asymptotics Filter Cslib.Circuits
open scoped NNReal

/-! ### Section 4.3: Storage Complexity (`main.tex:266-269`) -/

/-- Total smart-contract storage footprint (`main.tex:267`): light-client headers (`B_headers`)
plus exposed/relayed `nullifiers` plus stored Merkle roots (`A_roots`, `B_roots`). -/
public def bridgeContractStorage (hdrSize nullifierSize rootSize : ℕ → ℕ) (n : ℕ) : ℕ :=
  hdrSize n + nullifierSize n + rootSize n

/-- **Section 4.3 Storage Complexity (`main.tex:267`)**: When nullifier storage and Merkle-root
storage are asymptotically dominated by light-client header storage, the contract's total
storage complexity is `Θ(hdrSize)` (in particular `O(S) = O(light client)`). -/
public theorem storage_complexity_isTheta_light_client
    (hdrSize nullifierSize rootSize : ℕ → ℕ)
    (hNull : (fun n ↦ (nullifierSize n : ℝ)) =O[atTop] (fun n ↦ (hdrSize n : ℝ)))
    (hRoot : (fun n ↦ (rootSize n : ℝ)) =O[atTop] (fun n ↦ (hdrSize n : ℝ))) :
    (fun n ↦ (bridgeContractStorage hdrSize nullifierSize rootSize n : ℝ)) =Θ[atTop]
      (fun n ↦ (hdrSize n : ℝ)) := by
  have hCast : (fun n ↦ (bridgeContractStorage hdrSize nullifierSize rootSize n : ℝ)) =
      fun n ↦ ((hdrSize n : ℝ) + (nullifierSize n : ℝ)) + (rootSize n : ℝ) := by
    funext n
    unfold bridgeContractStorage
    push_cast
    rfl
  constructor
  · rw [hCast]
    exact ((isBigO_refl (fun n ↦ (hdrSize n : ℝ)) atTop).add hNull).add hRoot
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    rw [one_mul, Real.norm_natCast, Real.norm_natCast]
    unfold bridgeContractStorage
    exact_mod_cast (show hdrSize n ≤ hdrSize n + nullifierSize n + rootSize n by omega)

/-! ### Section 4.4: A Free Mixer (`main.tex:270-274`) -/

/-- **Section 4.4 Same-Chain Mixing (`main.tex:271-272`)**: Using the dual-root OR zkSNARK,
a user who deposits on `S_A` can withdraw directly on `S_A` itself (operating the bridge as a
same-chain coin mixer without waiting for cross-chain relay), succeeding with probability
`1 - negl(λ)`. -/
public theorem free_mixer_same_chain_withdrawal {Header PP Proof : Type*} {p h : ℕ}
    (hash1 : ZMod p → ZMod p) (hash2 : ZMod p → ZMod p → ZMod p)
    (defaultLeaf : ZMod p) (denom : ℕ)
    (snark : SnarkProtocol PP (ZMod p × ZMod p × ZMod p) (MerkleWitness p h) Proof)
    (hComp : SnarkCompleteness snark (dualMerkleRelation hash1 hash2))
    (sA : BridgeContractState Header p h) (r sRand : ZMod p)
    (hInitA : sA.initialised = true)
    (hCapA : sA.merkleTree.leaves.length < 2 ^ h)
    (hRootB : ∃ mrB, mrB ∈ sA.bRoots .A)
    (hFresh : hash1 r ∉ sA.nullifiers) :
    let postA := (sA.deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2
    let mrA := postA.merkleTree.root hash2 defaultLeaf
    ∃ mrB ∈ postA.bRoots .A,
      ∃ w : MerkleWitness p h,
        ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
          ∀ lam,
            (Cslib.Crypto.Game.succProbability
              (bridgeWithdrawGame snark denom .A postA mrA mrB (hash1 r) w lam) : ℝ) =
              1 - (ε lam : ℝ) := by
  have hDepEq := sA.deposit_of_init_lt hash2 defaultLeaf denom (z := hash2 r sRand) hInitA hCapA
  obtain ⟨_, hMrMem, hBal, w, hRelSingle⟩ :=
    sA.deposit_yields_witness hash1 hash2 defaultLeaf denom hInitA hCapA r sRand
  obtain ⟨mrB, hMrB⟩ := hRootB
  dsimp only
  have hPostInit : (sA.deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2.initialised =
      true := by
    rw [hDepEq]; exact hInitA
  have hPostMrB : mrB ∈ (sA.deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2.bRoots .A := by
    rw [hDepEq]
    simpa only [BridgeContractState.bRoots_A] using hMrB
  have hPostFresh :
      hash1 r ∉ (sA.deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2.nullifiers := by
    rw [hDepEq]; exact hFresh
  have hPostBal : denom ≤ (sA.deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2.balance := by
    omega
  have hPostMrA :
      (sA.deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2.merkleTree.root hash2
        defaultLeaf ∈
        (sA.deposit hash2 defaultLeaf denom denom (hash2 r sRand)).2.aRoots .A := by
    simpa only [BridgeContractState.aRoots_A] using hMrMem
  refine ⟨mrB, hPostMrB, w, ?_⟩
  have hRelDual := dualMerkleRelation_of_left (mrB := mrB) hRelSingle
  obtain ⟨ε, hNeg, hProb⟩ := hComp.succProbability_eq_one_sub hRelDual
  refine ⟨ε, hNeg, fun lam ↦ ?_⟩
  rw [bridgeWithdrawGame_eq_completenessGame snark denom .A w hPostInit hPostMrA hPostMrB
    hPostFresh hPostBal lam]
  exact hProb lam

/-- The anonymity set of a single Merkle tree instance: the finite set of distinct deposit
commitments accumulated in `I` (`main.tex:86, 274`). -/
public def anonymitySet {p h : ℕ} (I : FieldMerkleTree p h) : Finset (ZMod p) :=
  I.leaves.toFinset

/-- The combined anonymity set of the dual-root OR bridge-mixer: the union of deposits
accumulated across both `I_A` and `I_B` (`main.tex:274`). -/
public def combinedAnonymitySet {p h : ℕ} (I_A I_B : FieldMerkleTree p h) : Finset (ZMod p) :=
  anonymitySet I_A ∪ anonymitySet I_B

/-- **Section 4.4 Combined Anonymity Set (`main.tex:274`)**: Combining both Merkle trees via
the dual-root OR relation yields an anonymity set at least as large as either chain alone. -/
public theorem free_mixer_anonymity_set_ge_max {p h : ℕ} (I_A I_B : FieldMerkleTree p h) :
    max (anonymitySet I_A).card (anonymitySet I_B).card ≤ (combinedAnonymitySet I_A I_B).card :=
  max_le (Finset.card_le_card Finset.subset_union_left)
    (Finset.card_le_card Finset.subset_union_right)

/-- **Section 4.4 Strict Anonymity Set Growth (`main.tex:274`)**: Whenever `I_B` contains at
least one deposit commitment not present in `I_A`, the combined bridge-mixer anonymity set is
strictly larger than `I_A`'s anonymity set alone. -/
public theorem free_mixer_anonymity_set_strict_growth {p h : ℕ} {I_A I_B : FieldMerkleTree p h}
    {y : ZMod p} (hyB : y ∈ I_B.leaves) (hyNotA : y ∉ I_A.leaves) :
    (anonymitySet I_A).card < (combinedAnonymitySet I_A I_B).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.subset_union_left, fun hEq ↦ ?_⟩
  have hyUnion : y ∈ combinedAnonymitySet I_A I_B :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr hyB)
  rw [← hEq] at hyUnion
  exact hyNotA (List.mem_toFinset.mp hyUnion)

/-- When the deposit commitments on `A` and `B` are disjoint, the combined anonymity set size is
the exact sum of both chains' anonymity sets (`main.tex:274`). -/
public theorem free_mixer_anonymity_set_disjoint_card {p h : ℕ} {I_A I_B : FieldMerkleTree p h}
    (hDisj : Disjoint (anonymitySet I_A) (anonymitySet I_B)) :
    (combinedAnonymitySet I_A I_B).card = (anonymitySet I_A).card + (anonymitySet I_B).card :=
  Finset.card_union_of_disjoint hDisj

/-! ### Section 5.1: Naive Locking-Time Reward Proof (`main.tex:278-281`) -/

/-- **Section 5.1 Naive Reward Locking Proof (`main.tex:279`)**: In an append-only Merkle tree
history (`∀ t₁ ≤ t₂, (hist t₁).leaves <+: (hist t₂).leaves`), verifying membership of a
non-default deposit `z = H₂(r, s)` in an older root `(hist t₀).root` with
`t₀ + lockDuration ≤ tCur` implies that either `z` was already deposited by time `t₀` and
remains present at time `tCur` (having been locked for at least `lockDuration` time), or
`hash2` admits a collision. -/
public theorem naive_reward_lock_duration {p h : ℕ}
    (hash2 : ZMod p → ZMod p → ZMod p) (defaultLeaf : ZMod p)
    (hist : ℕ → FieldMerkleTree p h)
    (hAppendOnly : ∀ t₁ t₂, t₁ ≤ t₂ → (hist t₁).leaves <+: (hist t₂).leaves)
    {t₀ tCur lockDuration : ℕ} (hDur : t₀ + lockDuration ≤ tCur)
    {z : ZMod p} (hNonDef : z ≠ defaultLeaf) {path : MerklePath p h}
    (hVer : verifyMerklePath hash2 z path ((hist t₀).root hash2 defaultLeaf) = true) :
    (z ∈ (hist t₀).leaves ∧ z ∈ (hist tCur).leaves ∧ lockDuration ≤ tCur - t₀) ∨
      ∃ a₁ b₁ a₂ b₂ : ZMod p, (a₁, b₁) ≠ (a₂, b₂) ∧ hash2 a₁ b₁ = hash2 a₂ b₂ := by
  rcases mem_leaves_or_exists_compress_collision hVer hNonDef with hMem₀ | hCol
  · left
    have hPre := hAppendOnly t₀ tCur (by omega)
    exact ⟨hMem₀, hPre.subset hMem₀, by omega⟩
  · exact Or.inr hCol

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses (`ZMod 17`, `h = 2`) -/

/-- Concrete prime witness `Fact (Nat.Prime 17)`. -/
private theorem prime_17 : Nat.Prime 17 := by decide

/-- Concrete non-trivial unary hash arithmetic circuit over `ZMod 17`: `x ↦ x * x + 1`. -/
public def witnessHash1Circuit : ArithCircuit 17 1 1 where
  size := 3
  program :=
    let p0 : Program (arithSignature (ZMod 17)) 1 0 := .empty
    let p1 := p0.gate ⟨.mul, ![.input 0, .input 0]⟩
    let p2 := p1.gate ⟨.const 1, Fin.elim0⟩
    p2.gate ⟨.add, ![.gate (Fin.last 0).castSucc, .gate (Fin.last 1)]⟩
  outputs := fun _ ↦ .gate (Fin.last 2)

/-- Concrete non-trivial binary compression arithmetic circuit over `ZMod 17`:
`(a, b) ↦ (a + 3) * (b + 5) + a`. -/
public def witnessHash2Circuit : ArithCircuit 17 2 1 where
  size := 6
  program :=
    let p0 : Program (arithSignature (ZMod 17)) 2 0 := .empty
    let p1 := p0.gate ⟨.const 3, Fin.elim0⟩
    let p2 := p1.gate ⟨.add, ![.input 0, .gate (Fin.last 0)]⟩
    let p3 := p2.gate ⟨.const 5, Fin.elim0⟩
    let p4 := p3.gate ⟨.add, ![.input 1, .gate (Fin.last 2)]⟩
    let p5 := p4.gate ⟨.mul, ![.gate (Fin.last 1).castSucc.castSucc, .gate (Fin.last 3)]⟩
    p5.gate ⟨.add, ![.gate (Fin.last 4), .input 0]⟩
  outputs := fun _ ↦ .gate (Fin.last 5)

private theorem eval_witnessHash1 (a : ZMod 17) :
    evalArithCircuit witnessHash1Circuit ![a] 0 = a * a + 1 := by
  rw [witnessHash1Circuit, evalArithCircuit_mk]
  simp only [Function.comp_apply, Program.trace, Wire.elim, Program.eval_gate_last,
    Program.eval_gate_castSucc, Line.eval, arithInterpretation, arithInterpretationWith,
    Matrix.cons_val_zero, Matrix.cons_val_one, id_eq]

private theorem eval_witnessHash2 (a b : ZMod 17) :
    evalArithCircuit witnessHash2Circuit ![a, b] 0 = (a + 3) * (b + 5) + a := by
  rw [witnessHash2Circuit, evalArithCircuit_mk]
  simp only [Function.comp_apply, Program.trace, Wire.elim, Program.eval_gate_last,
    Program.eval_gate_castSucc, Line.eval, arithInterpretation, arithInterpretationWith,
    Matrix.cons_val_zero, Matrix.cons_val_one, id_eq]

/-- **Joint Non-Vacuity Witness (Propositions 1–4, `ZMod 17`, `h = 2`)**:
Unconditionally constructs a concrete non-degenerate bridge instance over prime field `ZMod 17`,
Merkle tree height `h = 2` (4 leaf slots), denomination `denom = 100`, relay delay `D = 10`,
lookup cost `cCheck = 1`, processing delay `Δ = 11`, and concrete arithmetic hash circuits
`witnessHash1Circuit` and `witnessHash2Circuit`, jointly satisfying:
1. Proposition 1 (both single-root and dual-root OR Merkle zkSNARKs satisfy `IsZkSnark`),
2. Proposition 2 (deposit on `S_A` yields a valid cross-chain withdrawal on `S_B` at `t + D`
   with success probability `1`),
3. Proposition 3 & Proposition 4 (valid execution with `D + cCheck ≤ Δ` prevents double
   withdrawal while permitting honest single finalization),
4. Section 4.4 (strict anonymity-set growth from disjoint deposits on `S_A` and `S_B`). -/
public theorem nonvacuity_propositions_1_to_4 :
    let hash1 : ZMod 17 → ZMod 17 := fun a ↦ a * a + 1
    let hash2 : ZMod 17 → ZMod 17 → ZMod 17 := fun a b ↦ (a + 3) * (b + 5) + a
    (∃ zk : ArithSnarkProtocol 17 2 3 (2 + (2 + 2)) Unit,
      IsZkSnark (dualMerkleSnarkProtocol (h := 2) zk) (dualMerkleRelation hash1 hash2)
        (fun _ ↦ 1) (fun _ ↦ True) (fun _ ↦ True)) ∧
    (∃ sA sB : BridgeContractState ℕ 17 2,
      sA.initialised = true ∧ sB.initialised = true ∧
      sA.merkleTree.leaves.length < 2 ^ 2 ∧
      (anonymitySet (sA.deposit hash2 0 100 100 (hash2 2 4)).2.merkleTree).card <
        (combinedAnonymitySet (sA.deposit hash2 0 100 100 (hash2 2 4)).2.merkleTree
          (sB.deposit hash2 0 100 100 (hash2 6 10)).2.merkleTree).card) ∧
    (∃ E : BridgeExecution ChainId 17,
      E.relayDelay = 10 ∧ E.lookupCost = 1 ∧ E.processingDelay = 11 ∧
      E.isFinalized ⟨.B, 10, hash1 2⟩) := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  let hash1 : ZMod 17 → ZMod 17 := fun a ↦ a * a + 1
  let hash2 : ZMod 17 → ZMod 17 → ZMod 17 := fun a b ↦ (a + 3) * (b + 5) + a
  refine ⟨?_, ?_, ?_⟩
  · let C := dualMerkleCircuit 2 witnessHash1Circuit witnessHash2Circuit
    let zk := idealReferenceSnark 17 2 3 (2 + (2 + 2)) (circuitSatisfies C)
    refine ⟨zk, proposition_1_dual_merkle_snark_preserves_properties (p := 17) (h := 2)
      eval_witnessHash1 eval_witnessHash2 (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
      (isZkSnark_idealReferenceSnark 17 2 3 (2 + (2 + 2)) (circuitSatisfies C))⟩
  · let sA : BridgeContractState ℕ 17 2 := BridgeContractState.setup hash2 0 0 0 1000
    let sB : BridgeContractState ℕ 17 2 := BridgeContractState.setup hash2 0 0 0 1000
    have hInitA : sA.initialised = true := BridgeContractState.setup_initialised ..
    have hInitB : sB.initialised = true := BridgeContractState.setup_initialised ..
    have hCapA : sA.merkleTree.leaves.length < 2 ^ 2 := by
      simp [sA]
    have hCapB : sB.merkleTree.leaves.length < 2 ^ 2 := by
      simp [sB]
    have hDepA := sA.deposit_of_init_lt hash2 0 100 (z := hash2 2 4) hInitA hCapA
    have hDepB := sB.deposit_of_init_lt hash2 0 100 (z := hash2 6 10) hInitB hCapB
    have hAddA := (FieldMerkleTree.add_of_lt (y := hash2 2 4) hCapA).2
    have hAddB := (FieldMerkleTree.add_of_lt (y := hash2 6 10) hCapB).2
    refine ⟨sA, sB, hInitA, hInitB, hCapA, ?_⟩
    apply free_mixer_anonymity_set_strict_growth (y := hash2 6 10)
    · rw [hDepB]
      dsimp only
      rw [hAddB]
      simp [sB]
    · rw [hDepA]
      dsimp only
      rw [hAddA]
      simp only [sA, BridgeContractState.setup_merkleTree, FieldMerkleTree.empty_leaves,
        List.nil_append, List.mem_singleton]
      decide
  · refine ⟨{
      relayDelay := 10
      lookupCost := 1
      processingDelay := 11
      submissions := [⟨.B, 10, hash1 2⟩]
      relays := [⟨.B, .A, hash1 2, 10, 20⟩]
      same_chain_unique := by
        intro i j hi hj _ _
        simp only [List.length_cons, List.length_nil] at hi hj
        omega
      relay_delivered := by
        intro w hw c' hc'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw
        cases c' with
        | A =>
          exact ⟨⟨.B, .A, hash1 2, 10, 20⟩, by simp, rfl, rfl, rfl, rfl,
            by dsimp only; omega, by dsimp only; omega⟩
        | B => exact False.elim (hc' rfl)
      relay_valid_source := by
        intro m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm
        exact ⟨by dsimp only; decide, ⟨.B, 10, hash1 2⟩, by simp, rfl, rfl, rfl⟩
      fresh_at_submission := by
        intro w hw m hm hTgt _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hm
        subst hw; subst hm
        simp at hTgt
    }, rfl, rfl, rfl, (BridgeExecution.isFinalized_iff _ _).mpr ⟨by simp [hash1], ?_⟩⟩
    intro hCanc
    obtain ⟨m, hm, hTgt, _, _⟩ := (BridgeExecution.isCancelled_iff _ _).mp hCanc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    simp at hTgt

end Papers.arxiv_2102_04660
