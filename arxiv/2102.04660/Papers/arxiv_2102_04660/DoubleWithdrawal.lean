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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2102_04660.BridgeContract
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Delayed Withdrawals, Double-Withdrawal Security, and Propositions 3–4 (`arXiv:2102.04660`, §4.2)

This module formalizes Section 4.2 (`main.tex:243-265`) of Drew Stone, *Trustless,
privacy-preserving blockchain bridges* (`arXiv:2102.04660`):

- **Modifications #1 and #2 (`main.tex:247-249`)**: every accepted withdrawal incurs a
  processing delay `Δ` before finalization, and every relayed nullifier update checks for
  existing duplicates in the local nullifier set (within lookup cost `c_check = O(1)`),
  cancelling pending withdrawals upon duplicate detection.
- **Proposition 3 (`main.tex:250-259`)**:
  - `proposition_3_no_double_withdrawal_same_nullifier`: across arbitrarily many bridged chains
    (specialized to `ChainId` in `proposition_3_two_chain_no_double_withdrawal`), when
    `D + c_check ≤ Δ`, no serial number `sn` can finalize more than once.
  - `proposition_3_conservation_or_collision`: combining unique finalized nullifiers with
    Merkle-tree binding and the pigeonhole principle, finalizing strictly more withdrawals than
    deposits from honest extracted witnesses constructively yields a collision in `hash2`.
- **Proposition 4 (`main.tex:260-265`)**:
  - `proposition_4_delay_sufficient`: a processing delay `D + ε` with `ε = O(1)` (specifically
    `ε ≥ c_check` for `O(1)` lookup time `c_check`) suffices to prevent double withdrawals.
  - `proposition_4_delay_sharpness`: conversely, any processing delay `Δ < D + c_check` permits
    a simultaneous double-withdrawal race across `S_A` and `S_B`.
- **Formalization note on the prose proofs (`main.tex:258, 264`)**:
  - `staggered_submission_cancellation_iff` and `earlier_withdrawal_not_cancelled_counterexample`
    show that for staggered submissions at times `t` on `A` and `t + t'` on `B` with
    `ε < t' < D`, the *later* withdrawal on `B` is cancelled while the *earlier* withdrawal on
    `A` still finalizes (disproving the intermediate remark at `main.tex:258, 264` that both /
    the earliest withdrawals are cancelled for every `t' < D`, while confirming that Propositions
    3 and 4 themselves hold in full).
  - `both_cancelled_of_delay_ge_two_mul_D`: cancelling *both* submissions for all `0 ≤ t' < D`
    holds iff `2 * D - 1 + c_check ≤ Δ` (for `D ≥ 1`).

## Main definitions

- `Papers.arxiv_2102_04660.WithdrawalSubmission`, `RelayMessage`, `BridgeExecution`:
  multi-chain timed bridge execution model with bounded relay delay `D`, duplicate-check lookup
  cost `c_check`, and processing delay `Δ`.
- `Papers.arxiv_2102_04660.BridgeExecution.isCancelled`, `.isFinalized`: cancellation under
  Modification #2 and finalization under Modification #1.

## Main results

- `Papers.arxiv_2102_04660.proposition_3_no_double_withdrawal_same_nullifier`,
  `proposition_3_two_chain_no_double_withdrawal`, `proposition_3_conservation_or_collision`:
  Proposition 3 (`main.tex:250-259`).
- `Papers.arxiv_2102_04660.proposition_4_delay_sufficient`,
  `proposition_4_delay_sharpness`: Proposition 4 (`main.tex:260-265`) and sharpness.
- `Papers.arxiv_2102_04660.staggered_submission_cancellation_iff`,
  `earlier_withdrawal_not_cancelled_counterexample`,
  `both_cancelled_of_delay_ge_two_mul_D`: exact analysis of staggered double-spend attempts.
-/

public section

namespace Papers.arxiv_2102_04660

open Asymptotics Filter

/-! ### Timed Multi-Chain Delayed-Withdrawal Model (Modifications #1 & #2) -/

/-- An accepted pending withdrawal submission on chain `chain` at time `submitTime` exposing
public nullifier `nullifier` (`main.tex:246-248`). -/
@[ext]
public structure WithdrawalSubmission (Chain : Type*) (p : ℕ) where
  /-- Chain hosting the smart contract receiving the withdrawal. -/
  chain : Chain
  /-- Submission timestamp `t`. -/
  submitTime : ℕ
  /-- Exposed public nullifier `sn ∈ 𝔽_p`. -/
  nullifier : ZMod p
  deriving DecidableEq, Repr

/-- A nullifier relay message propagating `nullifier` from `source` (exposed at `sentTime`) to
`target` (delivered at `arrivalTime`) via the light-client relayer (`main.tex:174, 246`). -/
@[ext]
public structure RelayMessage (Chain : Type*) (p : ℕ) where
  /-- Originating chain where the nullifier was exposed. -/
  source : Chain
  /-- Destination chain receiving the relayed nullifier. -/
  target : Chain
  /-- Relayed nullifier `sn ∈ 𝔽_p`. -/
  nullifier : ZMod p
  /-- Exposure timestamp on `source`. -/
  sentTime : ℕ
  /-- Arrival timestamp on `target`. -/
  arrivalTime : ℕ
  deriving DecidableEq, Repr

/-- A multi-chain bridge execution under Modifications #1 and #2 (`main.tex:172, 246-249`):
- bounded light-client relay delay `relayDelay` (`D`),
- nullifier-set lookup/cancellation cost `lookupCost` (`c_check`, `O(1)` in Prop 4),
- withdrawal processing delay `processingDelay` (`Δ`),
- all accepted pending withdrawal `submissions` and delivered `relays`,
satisfying local duplicate rejection on each chain and bounded-delay honest relaying. -/
public structure BridgeExecution (Chain : Type*) [DecidableEq Chain] (p : ℕ) where
  /-- Upper bound `D` on light-client relay latency (`main.tex:174`). -/
  relayDelay : ℕ
  /-- Time `c_check` required to check existence in the nullifier set upon relay arrival
  (`main.tex:264`). -/
  lookupCost : ℕ
  /-- Required processing delay `Δ` before a pending withdrawal finalizes (`main.tex:247`). -/
  processingDelay : ℕ
  /-- Accepted pending withdrawal submissions across all chains. -/
  submissions : List (WithdrawalSubmission Chain p)
  /-- Nullifier relay messages delivered between distinct chains. -/
  relays : List (RelayMessage Chain p)
  /-- On any single chain, local `sn ∉ nullifiers` prevents accepting two submissions with the
  same nullifier (`main.tex:234, 256`). -/
  same_chain_unique :
    ∀ (i j : ℕ) (hi : i < submissions.length) (hj : j < submissions.length),
      submissions[i].chain = submissions[j].chain →
      submissions[i].nullifier = submissions[j].nullifier → i = j
  /-- Bounded-delay honest relayer (`main.tex:174, 246`): every exposed nullifier on chain `c`
  at time `t` is delivered to every other chain `c' ≠ c` within delay `relayDelay`. -/
  relay_delivered :
    ∀ w ∈ submissions, ∀ c' : Chain, c' ≠ w.chain →
      ∃ m ∈ relays, m.source = w.chain ∧ m.target = c' ∧ m.nullifier = w.nullifier ∧
        m.sentTime = w.submitTime ∧
        m.sentTime ≤ m.arrivalTime ∧ m.arrivalTime ≤ m.sentTime + relayDelay
  /-- Every relay message originates from a real submission on a distinct chain. -/
  relay_valid_source :
    ∀ m ∈ relays, m.source ≠ m.target ∧
      ∃ w ∈ submissions, w.chain = m.source ∧ w.nullifier = m.nullifier ∧
        w.submitTime = m.sentTime
  /-- Submission-time freshness (`main.tex:234`): a withdrawal is not accepted on `w.chain` if a
  relayed duplicate of `w.nullifier` already arrived on `w.chain` at or before `w.submitTime`. -/
  fresh_at_submission :
    ∀ w ∈ submissions, ∀ m ∈ relays,
      m.target = w.chain → m.nullifier = w.nullifier → w.submitTime < m.arrivalTime

/-- **Modification #2 (`main.tex:248`)**: pending withdrawal `w` is cancelled on `w.chain` iff a
relayed copy of `w.nullifier` arrives on `w.chain` and its duplicate lookup completes at or
before `w`'s finalization time `w.submitTime + E.processingDelay`. -/
public def BridgeExecution.isCancelled {Chain : Type*} [DecidableEq Chain] {p : ℕ}
    (E : BridgeExecution Chain p) (w : WithdrawalSubmission Chain p) : Prop :=
  ∃ m ∈ E.relays, m.target = w.chain ∧ m.nullifier = w.nullifier ∧
    m.arrivalTime + E.lookupCost ≤ w.submitTime + E.processingDelay

/-- Characterization of `BridgeExecution.isCancelled` across module boundaries. -/
public theorem BridgeExecution.isCancelled_iff {Chain : Type*} [DecidableEq Chain] {p : ℕ}
    (E : BridgeExecution Chain p) (w : WithdrawalSubmission Chain p) :
    E.isCancelled w ↔
      ∃ m ∈ E.relays, m.target = w.chain ∧ m.nullifier = w.nullifier ∧
        m.arrivalTime + E.lookupCost ≤ w.submitTime + E.processingDelay :=
  Iff.rfl

/-- **Modification #1 (`main.tex:247`)**: withdrawal `w` finalizes (releases funds) iff it was
accepted as pending and was not cancelled before its processing delay `E.processingDelay`
elapsed. -/
public def BridgeExecution.isFinalized {Chain : Type*} [DecidableEq Chain] {p : ℕ}
    (E : BridgeExecution Chain p) (w : WithdrawalSubmission Chain p) : Prop :=
  w ∈ E.submissions ∧ ¬ E.isCancelled w

/-- Characterization of `BridgeExecution.isFinalized` across module boundaries. -/
public theorem BridgeExecution.isFinalized_iff {Chain : Type*} [DecidableEq Chain] {p : ℕ}
    (E : BridgeExecution Chain p) (w : WithdrawalSubmission Chain p) :
    E.isFinalized w ↔ w ∈ E.submissions ∧ ¬ E.isCancelled w :=
  Iff.rfl

/-! ### Proposition 3: No Double Withdrawal (`main.tex:250-259`) -/

/-- **Proposition 3 (`main.tex:250-259`, general multi-chain race-condition security)**:
Under Modifications #1 and #2, whenever `E.relayDelay + E.lookupCost ≤ E.processingDelay`,
no serial number `sn` can finalize more than once across any set of bridged chains: any two
finalized submissions sharing a nullifier must be the exact same submission. -/
public theorem proposition_3_no_double_withdrawal_same_nullifier {Chain : Type*}
    [DecidableEq Chain] {p : ℕ} (E : BridgeExecution Chain p)
    (hDelay : E.relayDelay + E.lookupCost ≤ E.processingDelay)
    {i j : ℕ} (hi : i < E.submissions.length) (hj : j < E.submissions.length)
    (hFinI : E.isFinalized E.submissions[i]) (hFinJ : E.isFinalized E.submissions[j])
    (hSn : E.submissions[i].nullifier = E.submissions[j].nullifier) :
    i = j := by
  by_cases hChain : E.submissions[i].chain = E.submissions[j].chain
  · exact E.same_chain_unique i j hi hj hChain hSn
  · exfalso
    rcases Nat.le_total E.submissions[i].submitTime E.submissions[j].submitTime with hLe | hLe
    · obtain ⟨m, hmRel, _, hmTgt, hmSn, hmSent, _, hmArr⟩ :=
        E.relay_delivered E.submissions[i] (List.getElem_mem hi) E.submissions[j].chain
          (Ne.symm hChain)
      apply hFinJ.2
      refine ⟨m, hmRel, hmTgt, hmSn.trans hSn, ?_⟩
      omega
    · obtain ⟨m, hmRel, _, hmTgt, hmSn, hmSent, _, hmArr⟩ :=
        E.relay_delivered E.submissions[j] (List.getElem_mem hj) E.submissions[i].chain hChain
      apply hFinI.2
      refine ⟨m, hmRel, hmTgt, hmSn.trans hSn.symm, ?_⟩
      omega

/-- **Proposition 3 (`main.tex:250-259`, two-chain specialization `S_A` / `S_B`)**:
With `D + c_check ≤ Δ`, a user cannot finalize withdrawals with the same nullifier on both
`S_A` and `S_B` (nor twice on the same chain). -/
public theorem proposition_3_two_chain_no_double_withdrawal {p : ℕ}
    (E : BridgeExecution ChainId p)
    (hDelay : E.relayDelay + E.lookupCost ≤ E.processingDelay)
    {w₁ w₂ : WithdrawalSubmission ChainId p}
    (hFin₁ : E.isFinalized w₁) (hFin₂ : E.isFinalized w₂)
    (hSn : w₁.nullifier = w₂.nullifier) :
    w₁ = w₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hFin₁.1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hFin₂.1
  have hij := proposition_3_no_double_withdrawal_same_nullifier E hDelay hi hj hFin₁ hFin₂ hSn
  subst hij
  rfl

/-- All finalized withdrawals in a valid execution with `D + c_check ≤ Δ` have pairwise distinct
nullifiers. -/
public theorem nodup_nullifiers_of_finalized {Chain : Type*} [DecidableEq Chain] {p : ℕ}
    (E : BridgeExecution Chain p)
    (hDelay : E.relayDelay + E.lookupCost ≤ E.processingDelay)
    (finalizedIdxs : List (Fin E.submissions.length))
    (hNodupIdx : finalizedIdxs.Nodup)
    (hAllFin : ∀ idx ∈ finalizedIdxs, E.isFinalized E.submissions[idx.val]) :
    (finalizedIdxs.map fun idx ↦ E.submissions[idx.val].nullifier).Nodup := by
  rw [List.nodup_map_iff_inj_on hNodupIdx]
  intro idx₁ h₁ idx₂ h₂ hEq
  ext
  exact proposition_3_no_double_withdrawal_same_nullifier E hDelay idx₁.isLt idx₂.isLt
    (hAllFin idx₁ h₁) (hAllFin idx₂ h₂) hEq

/-- **Proposition 3 (full conservation / different-nullifier cryptographic reduction)**:
Suppose `deposits` is the finite set of non-default deposit commitments stored across `I_A` and
`I_B`, and `finalizedIdxs` is a list of distinct finalized withdrawals in a valid bridge
execution with `D + c_check ≤ Δ`, each backed by an extracted witness satisfying
`dualMerkleRelation` for some historical trees `(I_A, I_B)` whose leaves lie in `deposits`.
If strictly more withdrawals finalize than deposits exist (`deposits.card < finalizedIdxs.length`),
then `hash2` constructively admits a collision `(a₁, b₁) ≠ (a₂, b₂)` with
`hash2 a₁ b₁ = hash2 a₂ b₂`. -/
public theorem proposition_3_conservation_or_collision {Chain : Type*} [DecidableEq Chain]
    {p h : ℕ} (E : BridgeExecution Chain p)
    (hDelay : E.relayDelay + E.lookupCost ≤ E.processingDelay)
    (hash1 : ZMod p → ZMod p) (hash2 : ZMod p → ZMod p → ZMod p) (defaultLeaf : ZMod p)
    (deposits : Finset (ZMod p))
    (finalizedIdxs : List (Fin E.submissions.length))
    (hNodupIdx : finalizedIdxs.Nodup)
    (hAllFin : ∀ idx ∈ finalizedIdxs, E.isFinalized E.submissions[idx.val])
    (wit : Fin E.submissions.length → MerkleWitness p h)
    (treeA treeB : Fin E.submissions.length → FieldMerkleTree p h)
    (hLeavesA : ∀ idx ∈ finalizedIdxs, ∀ y ∈ (treeA idx).leaves, y ∈ deposits)
    (hLeavesB : ∀ idx ∈ finalizedIdxs, ∀ y ∈ (treeB idx).leaves, y ∈ deposits)
    (hNonDef : ∀ idx ∈ finalizedIdxs, hash2 (wit idx).r (wit idx).s ≠ defaultLeaf)
    (hRel : ∀ idx ∈ finalizedIdxs,
      dualMerkleRelation hash1 hash2
        ((treeA idx).root hash2 defaultLeaf, (treeB idx).root hash2 defaultLeaf,
          E.submissions[idx.val].nullifier)
        (wit idx))
    (hMore : deposits.card < finalizedIdxs.length) :
    ∃ a₁ b₁ a₂ b₂ : ZMod p, (a₁, b₁) ≠ (a₂, b₂) ∧ hash2 a₁ b₁ = hash2 a₂ b₂ := by
  by_cases hAllMem : ∀ idx ∈ finalizedIdxs, hash2 (wit idx).r (wit idx).s ∈ deposits
  · have hNodupSn := nodup_nullifiers_of_finalized E hDelay finalizedIdxs hNodupIdx hAllFin
    let idxSet : Finset (Fin E.submissions.length) := finalizedIdxs.toFinset
    have hCard : idxSet.card = finalizedIdxs.length := List.toFinset_card_of_nodup hNodupIdx
    have hMaps : Set.MapsTo (fun idx ↦ hash2 (wit idx).r (wit idx).s)
        (idxSet : Set (Fin E.submissions.length)) (deposits : Set (ZMod p)) := by
      intro idx hidx
      exact hAllMem idx (List.mem_toFinset.mp hidx)
    obtain ⟨idx₁, h₁, idx₂, h₂, hNe, hHashEq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by omega : deposits.card < idxSet.card) hMaps
    have hMem₁ : idx₁ ∈ finalizedIdxs := List.mem_toFinset.mp h₁
    have hMem₂ : idx₂ ∈ finalizedIdxs := List.mem_toFinset.mp h₂
    have hSnNe : E.submissions[idx₁.val].nullifier ≠ E.submissions[idx₂.val].nullifier := by
      intro hSnEq
      have hInj := (List.nodup_map_iff_inj_on hNodupIdx).mp hNodupSn
      exact hNe (hInj idx₁ hMem₁ idx₂ hMem₂ hSnEq)
    have hSn₁ : E.submissions[idx₁.val].nullifier = hash1 (wit idx₁).r :=
      (dualMerkleRelation_iff.mp (hRel idx₁ hMem₁)).1
    have hSn₂ : E.submissions[idx₂.val].nullifier = hash1 (wit idx₂).r :=
      (dualMerkleRelation_iff.mp (hRel idx₂ hMem₂)).1
    have hrNe : (wit idx₁).r ≠ (wit idx₂).r := by
      intro hrEq
      exact hSnNe (hSn₁.trans ((congrArg hash1 hrEq).trans hSn₂.symm))
    refine ⟨(wit idx₁).r, (wit idx₁).s, (wit idx₂).r, (wit idx₂).s, ?_, hHashEq⟩
    intro hPair
    exact hrNe (Prod.mk.inj hPair).1
  · push Not at hAllMem
    obtain ⟨idx, hMem, hNotDep⟩ := hAllMem
    rcases (dualMerkleRelation_iff.mp (hRel idx hMem)).2 with hLeft | hRight
    · have hVer := verifyMerklePath_eq_true_iff.mpr hLeft
      rcases mem_leaves_or_exists_compress_collision hVer (hNonDef idx hMem) with hIn | hCol
      · exact False.elim (hNotDep (hLeavesA idx hMem _ hIn))
      · exact hCol
    · have hVer := verifyMerklePath_eq_true_iff.mpr hRight
      rcases mem_leaves_or_exists_compress_collision hVer (hNonDef idx hMem) with hIn | hCol
      · exact False.elim (hNotDep (hLeavesB idx hMem _ hIn))
      · exact hCol

/-! ### Proposition 4: Sufficiency and Sharpness of Processing Delay `D + ε` (`main.tex:260-265`) -/

/-- **Proposition 4 (`main.tex:260-265`, sufficiency)**: For any constant `O(1)` lookup time
`c_check`, there exists a constant function `ε = O(1)` (namely `ε _ = c_check`) such that a
processing delay `D + ε` secures the bridge against double withdrawals. -/
public theorem proposition_4_delay_sufficient (cCheck : ℕ) :
    ∃ ε : ℕ → ℕ,
      (fun n ↦ (ε n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ (Chain : Type*) [DecidableEq Chain] (p : ℕ) (n : ℕ) (E : BridgeExecution Chain p),
        E.lookupCost ≤ cCheck →
        E.processingDelay = E.relayDelay + ε n →
        ∀ {i j : ℕ} (hi : i < E.submissions.length) (hj : j < E.submissions.length),
          E.isFinalized E.submissions[i] → E.isFinalized E.submissions[j] →
          E.submissions[i].nullifier = E.submissions[j].nullifier → i = j := by
  refine ⟨fun _ ↦ cCheck, ?_, ?_⟩
  · refine IsBigO.of_bound (cCheck : ℝ) (Eventually.of_forall fun _ ↦ ?_)
    simp
  · intro Chain _ p n E hLookup hProc i j hi hj hFinI hFinJ hSn
    dsimp only at hProc
    have hDelay : E.relayDelay + E.lookupCost ≤ E.processingDelay := by omega
    exact proposition_3_no_double_withdrawal_same_nullifier E hDelay hi hj hFinI hFinJ hSn

/-- **Sharpness of Proposition 4**: For any relay delay `D ≥ 1`, lookup cost `cCheck`, and
strictly smaller processing delay `Δ < D + cCheck`, there exists a valid two-chain execution in
which a user submits simultaneously on `S_A` and `S_B` with the same nullifier `sn` and **both**
withdrawals finalize (double withdrawal succeeds). -/
public theorem proposition_4_delay_sharpness {p : ℕ} (D cCheck Δ : ℕ)
    (hD : 0 < D) (hLt : Δ < D + cCheck) (sn : ZMod p) :
    ∃ E : BridgeExecution ChainId p,
      E.relayDelay = D ∧ E.lookupCost = cCheck ∧ E.processingDelay = Δ ∧
      E.isFinalized ⟨.A, 0, sn⟩ ∧ E.isFinalized ⟨.B, 0, sn⟩ := by
  let wA : WithdrawalSubmission ChainId p := ⟨.A, 0, sn⟩
  let wB : WithdrawalSubmission ChainId p := ⟨.B, 0, sn⟩
  let mAB : RelayMessage ChainId p := ⟨.A, .B, sn, 0, D⟩
  let mBA : RelayMessage ChainId p := ⟨.B, .A, sn, 0, D⟩
  refine ⟨{
    relayDelay := D
    lookupCost := cCheck
    processingDelay := Δ
    submissions := [wA, wB]
    relays := [mAB, mBA]
    same_chain_unique := by
      intro i j hi hj hChain _
      simp only [List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j <;> simp [wA, wB] at hChain ⊢
    relay_delivered := by
      intro w hw c' hc'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · cases c' with
        | A => exact False.elim (hc' rfl)
        | B => exact ⟨mAB, by simp, rfl, rfl, rfl, rfl, Nat.zero_le D, by dsimp only [mAB]; omega⟩
      · cases c' with
        | A => exact ⟨mBA, by simp, rfl, rfl, rfl, rfl, Nat.zero_le D, by dsimp only [mBA]; omega⟩
        | B => exact False.elim (hc' rfl)
    relay_valid_source := by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨by dsimp only [mAB]; decide, wA, by simp, rfl, rfl, rfl⟩
      · exact ⟨by dsimp only [mBA]; decide, wB, by simp, rfl, rfl, rfl⟩
    fresh_at_submission := by
      intro w hw m hm hTgt _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hm
      rcases hw with rfl | rfl <;> rcases hm with rfl | rfl
      · simp [wA, mAB] at hTgt
      · simpa [wA, mBA] using hD
      · simpa [wB, mAB] using hD
      · simp [wB, mBA] at hTgt
  }, rfl, rfl, rfl, ?_, ?_⟩
  · refine ⟨by simp [wA], ?_⟩
    rintro ⟨m, hm, hTgt, _, hLe⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simp [mAB] at hTgt
    · simp only [mBA] at hLe
      omega
  · refine ⟨by simp [wB], ?_⟩
    rintro ⟨m, hm, hTgt, _, hLe⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simp only [mAB] at hLe
      omega
    · simp [mBA] at hTgt

/-! ### Exact Staggered-Submission Analysis & Formalization Note on `main.tex:258, 264` -/

/-- Construct the canonical staggered two-chain execution with exact relay delay `D`, lookup cost
`cCheck`, processing delay `Δ`, first submission `⟨.A, t, sn⟩`, and second submission
`⟨.B, t + t', sn⟩` for `t' < D`. -/
public def staggeredExecution {p : ℕ} (D cCheck Δ t t' : ℕ) (ht' : t' < D) (sn : ZMod p) :
    BridgeExecution ChainId p where
  relayDelay := D
  lookupCost := cCheck
  processingDelay := Δ
  submissions := [⟨.A, t, sn⟩, ⟨.B, t + t', sn⟩]
  relays := [⟨.A, .B, sn, t, t + D⟩, ⟨.B, .A, sn, t + t', t + t' + D⟩]
  same_chain_unique := by
    intro i j hi hj hChain _
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp at hChain ⊢
  relay_delivered := by
    intro w hw c' hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · cases c' with
      | A => exact False.elim (hc' rfl)
      | B =>
        exact ⟨⟨.A, .B, sn, t, t + D⟩, by simp, rfl, rfl, rfl, rfl,
          by dsimp only; omega, by dsimp only; omega⟩
    · cases c' with
      | A =>
        exact ⟨⟨.B, .A, sn, t + t', t + t' + D⟩, by simp, rfl, rfl, rfl, rfl,
          by dsimp only; omega, by dsimp only; omega⟩
      | B => exact False.elim (hc' rfl)
  relay_valid_source := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨by dsimp only; decide, ⟨.A, t, sn⟩, by simp, rfl, rfl, rfl⟩
    · exact ⟨by dsimp only; decide, ⟨.B, t + t', sn⟩, by simp, rfl, rfl, rfl⟩
  fresh_at_submission := by
    intro w hw m hm hTgt _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hm
    rcases hw with rfl | rfl <;> rcases hm with rfl | rfl
    · simp at hTgt
    · dsimp only; omega
    · dsimp only; omega
    · simp at hTgt

/-- **Exact cancellation characterization for staggered double-spend submissions**:
When `w_A` is submitted at time `t` on `A` and `w_B` at time `t + t'` on `B` (`t' < D`),
with exact relay delay `D`, lookup cost `cCheck`, and processing delay `Δ = D + ε` (`cCheck ≤ ε`):
1. The later withdrawal `w_B` is **always** cancelled.
2. The earlier withdrawal `w_A` is cancelled **if and only if** `t' + cCheck ≤ ε`. -/
public theorem staggered_submission_cancellation_iff {p : ℕ} (D cCheck ε t t' : ℕ)
    (ht' : t' < D) (hEps : cCheck ≤ ε) (sn : ZMod p) :
    let E := staggeredExecution D cCheck (D + ε) t t' ht' sn
    E.isCancelled ⟨.B, t + t', sn⟩ ∧
      (E.isCancelled ⟨.A, t, sn⟩ ↔ t' + cCheck ≤ ε) := by
  intro E
  constructor
  · exact ⟨⟨.A, .B, sn, t, t + D⟩, by simp [E, staggeredExecution], rfl, rfl,
      by dsimp only [E, staggeredExecution]; omega⟩
  · constructor
    · rintro ⟨m, hm, hTgt, _, hLe⟩
      simp only [E, staggeredExecution, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · simp at hTgt
      · simp only [E, staggeredExecution] at hLe
        omega
    · intro hWait
      exact ⟨⟨.B, .A, sn, t + t', t + t' + D⟩, by simp [E, staggeredExecution], rfl, rfl,
        by dsimp only [E, staggeredExecution]; omega⟩

/-- **Formalization Note Counterexample (`main.tex:258, 264`)**:
With `D = 10`, `cCheck = 1`, `ε = 1` (`Δ = D + ε = 11`), `t = 0`, and `t' = 5` (`0 < t' < D`),
in `staggeredExecution` over `ZMod 17` with nullifier `sn = 3`:
- the standing hypotheses of Propositions 3 and 4 hold (`D + cCheck = 11 ≤ Δ`),
- the later withdrawal on `B` (submitted at `t = 5`) IS cancelled,
- the earlier withdrawal on `A` (submitted at `t = 0`) is **NOT** cancelled (it finalizes at
  `t = 11` before `B`'s relay arrives at `t = 15`),
disproving the intermediate proof claim at `main.tex:258` ("Both deposits will be cancelled")
and `main.tex:264` ("The earliest withdrawal transaction would be cancelled, followed by the
later withdrawal being cancelled"), while confirming that double withdrawal is still prevented. -/
public theorem earlier_withdrawal_not_cancelled_counterexample :
    ∃ E : BridgeExecution ChainId 17,
      E.relayDelay = 10 ∧ E.lookupCost = 1 ∧ E.processingDelay = 11 ∧
      E.relayDelay + E.lookupCost ≤ E.processingDelay ∧
      E.isFinalized ⟨.A, 0, (3 : ZMod 17)⟩ ∧
      E.isCancelled ⟨.B, 5, (3 : ZMod 17)⟩ := by
  have h5 : 5 < 10 := by omega
  let E := staggeredExecution (p := 17) 10 1 11 0 5 h5 (3 : ZMod 17)
  have hChar := staggered_submission_cancellation_iff (p := 17) 10 1 1 0 5 h5 (le_refl 1) 3
  refine ⟨E, rfl, rfl, rfl, by dsimp only [E, staggeredExecution]; omega,
    ⟨by simp [E, staggeredExecution], ?_⟩, hChar.1⟩
  intro hCanc
  have hLe : 5 + 1 ≤ 1 := hChar.2.mp hCanc
  omega

/-- **Exact delay threshold to cancel BOTH submissions for every `t' < D`**:
For `D ≥ 1`, guaranteeing that *both* `w_A` (at `t`) and `w_B` (at `t + t'`) are cancelled for
every `t' < D` requires and is guaranteed by `2 * D - 1 + cCheck ≤ Δ`. -/
public theorem both_cancelled_iff_delay_ge_two_mul_D {p : ℕ} (D cCheck Δ : ℕ) (hD : 0 < D)
    (sn : ZMod p) :
    (∀ t t' (ht' : t' < D),
      (staggeredExecution D cCheck Δ t t' ht' sn).isCancelled ⟨.A, t, sn⟩ ∧
      (staggeredExecution D cCheck Δ t t' ht' sn).isCancelled ⟨.B, t + t', sn⟩) ↔
      2 * D - 1 + cCheck ≤ Δ := by
  constructor
  · intro hAll
    have hMax := (hAll 0 (D - 1) (by omega)).1
    rcases hMax with ⟨m, hm, hTgt, _, hLe⟩
    simp only [staggeredExecution, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simp at hTgt
    · simp only [staggeredExecution] at hLe
      omega
  · intro hGe t t' ht'
    refine ⟨⟨⟨.B, .A, sn, t + t', t + t' + D⟩, by simp [staggeredExecution], rfl, rfl,
        by dsimp only [staggeredExecution]; omega⟩,
      ⟨⟨.A, .B, sn, t, t + D⟩, by simp [staggeredExecution], rfl, rfl,
        by dsimp only [staggeredExecution]; omega⟩⟩

end Papers.arxiv_2102_04660
