module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Swaroop Madugula, Ruizhong Wei, "An
   Enhanced Passkey Entry Protocol for Secure Simple Pairing in Bluetooth", arXiv:2101.09381,
   https://arxiv.org/abs/2101.09381. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import Papers.arxiv_2101_09381.Defs
import CslibFrontier.Probability.Product
import Mathlib.Logic.Equiv.Prod

/-!
# Enhanced Passkey Entry Protocol: Correctness, Secrecy, PRF Reduction, and Costs

Formalizes the positive results of Sections 8, 9, and 10 of `arXiv:2101.09381` (*An Enhanced
Passkey Entry Protocol for Secure Simple Pairing in Bluetooth* by Sai Swaroop Madugula and
Ruizhong Wei), together with the Case-1 disjoint-pad repair restoring bidirectional one-time pad
perfect secrecy for the 10-round position exchange.

## Main definitions

- `Papers.«arxiv-2101.09381».tenRoundSingleDirMaskScheme`: 10-round single-direction position
  masking as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.
- `Papers.«arxiv-2101.09381».repairedBidirectionalMaskScheme`: Case-1 repair using 20 disjoint
  bytes (`2*i` for A, `2*i+1` for B) of the 256-bit hash `r'`.
- `Papers.«arxiv-2101.09381».enhancedTranscriptComp`, `enhancedRealGame`, `enhancedIdealGame`,
  `passivePRFAdversary`: probabilistic execution of the 10-round Enhanced protocol and its 1-query
  PRF reduction against `Cslib.Crypto.PRF.advantage`.

## Main results

- `Papers.«arxiv-2101.09381».enhancedSessionAccepts_honest` and
  `repairedSessionAccepts_honest`: completeness of the 10-round Enhanced protocol (both literal
  and repaired disjoint-pad variants) via XOR position cancellation (§8 `main.tex:265`).
- `Papers.«arxiv-2101.09381».singleDirMask_perfectlySecret`,
  `tenRoundSingleDirMaskScheme_perfectlySecret`, and
  `repairedBidirectionalMaskScheme_perfectlySecret`: perfect secrecy of single-direction and
  disjoint-pad bidirectional masking via `Cslib.Crypto.Protocols.PerfectSecrecy`.
- `Papers.«arxiv-2101.09381».enhancedIdealTranscript_posterior_eq_prior` and
  `passive_enhanced_prf_security_bound`: passive eavesdropping security when `DHKey` is hidden
  and `f2` is a PRF (§9 `main.tex:272-278`).
- `Papers.«arxiv-2101.09381».originalCost_eval`, `smCost_eval`, `enhancedCost_eval_paper`,
  `enhancedCost_eval_withPos`, and `enhanced_reduces_costs`: exact §10 computation,
  communication, and storage costs (`main.tex:286-308`).
-/

public section

namespace Papers.arxiv_2101_09381

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### §8 XOR Position Recovery, Disjoint Pad Blocks, and Protocol Completeness -/

/-- Exact XOR position recovery in round `i` of the literal §8 protocol when both devices derive
the same 256-bit hash (`r'A = r'B`, `main.tex:265`). -/
theorem enhanced_xor_recover_pos {r'A r'B : Hash256} (hr : r'A = r'B)
    (i : Fin 10) (pos : PosByte) :
    enhancedUnmask r'A i (enhancedMask r'B i pos) = pos := by
  subst hr
  exact enhancedUnmask_enhancedMask r'A i pos

/-- Completeness of the literal 10-round Enhanced Passkey Entry protocol (§8 `main.tex:265`):
when both devices share `DHKey` and passkey `rA = rB`, every round passes mutual commitment
verification. -/
theorem enhancedSessionAccepts_honest {PK DHKey : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment)
    (f2 : DHKey → Passkey → Hash256)
    (pkA pkB : PK) (dhKeyA dhKeyB : DHKey) (hdh : dhKeyA = dhKeyB)
    (rA rB : Passkey) (hr : rA = rB)
    (posA posB : Fin 10 → ValidPos) (nA nB : Fin 10 → Nonce) :
    let r'A := f2 dhKeyA rA
    let r'B := f2 dhKeyB rB
    enhancedSessionAccepts f1 pkA pkB r'A r'B posA posB
      (fun i => enhancedHonestRound f1 pkA pkB r'A r'B posA posB nA nB i
        (by
          have heq : r'A = r'B := by simp [r'A, r'B, hdh, hr]
          rw [enhanced_xor_recover_pos heq i (posB i).val]
          exact (posB i).property)
        (by
          have heq : r'B = r'A := by simp [r'A, r'B, hdh, hr]
          rw [enhanced_xor_recover_pos heq i (posA i).val]
          exact (posA i).property)) := by
  subst hdh hr
  rw [enhancedSessionAccepts_iff]
  intro i
  constructor
  · rw [enhancedVerifyB_iff]
    simp only [enhancedHonestRound_cA, enhancedHonestRound_nA]
    congr 1
    congr 1
    apply Subtype.ext
    simp
  · rw [enhancedVerifyA_iff]
    simp only [enhancedHonestRound_cB, enhancedHonestRound_nB]
    congr 1
    congr 1
    apply Subtype.ext
    simp

/-- Completeness of the repaired disjoint-pad 10-round Enhanced protocol (using bytes `2*i` for A
and `2*i+1` for B). -/
theorem repairedSessionAccepts_honest {PK DHKey : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment)
    (f2 : DHKey → Passkey → Hash256)
    (pkA pkB : PK) (dhKeyA dhKeyB : DHKey) (hdh : dhKeyA = dhKeyB)
    (rA rB : Passkey) (hr : rA = rB)
    (posA posB : Fin 10 → ValidPos) (nA nB : Fin 10 → Nonce) :
    let r'A := f2 dhKeyA rA
    let r'B := f2 dhKeyB rB
    enhancedSessionAccepts f1 pkA pkB r'A r'B posA posB
      (fun i => repairedHonestRound f1 pkA pkB r'A r'B posA posB nA nB i
        (by
          have heq : r'A = r'B := by simp [r'A, r'B, hdh, hr]
          rw [heq, repairedMaskB_involutive]
          exact (posB i).property)
        (by
          have heq : r'B = r'A := by simp [r'A, r'B, hdh, hr]
          rw [heq, repairedMaskA_involutive]
          exact (posA i).property)) := by
  subst hdh hr
  rw [enhancedSessionAccepts_iff]
  intro i
  constructor
  · rw [enhancedVerifyB_iff]
    simp only [repairedHonestRound_cA, repairedHonestRound_nA]
    congr 1
    congr 1
    apply Subtype.ext
    simp
  · rw [enhancedVerifyA_iff]
    simp only [repairedHonestRound_cB, repairedHonestRound_nB]
    congr 1
    congr 1
    apply Subtype.ext
    simp

/-- The 10 per-round 8-bit pad blocks used by one direction are pairwise distinct inside the
256-bit hash (`10 * 8 = 80 ≤ 256`). -/
theorem enhancedRoundBlock_injective : Function.Injective enhancedRoundBlock := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simpa using this

/-- The 20 pad blocks used by the repaired bidirectional protocol (`repairedBlockA i = 2*i` and
`repairedBlockB j = 2*j + 1`) are pairwise disjoint inside the 32 bytes of `Hash256`
(`20 * 8 = 160 ≤ 256`). -/
theorem repairedBlocks_disjoint :
    Function.Injective repairedBlockA ∧
      Function.Injective repairedBlockB ∧
      ∀ i j : Fin 10, repairedBlockA i ≠ repairedBlockB j := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    simp only [repairedBlockA_val] at this
    omega
  · intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    simp only [repairedBlockB_val] at this
    omega
  · intro i j h
    have := congrArg Fin.val h
    simp only [repairedBlockA_val, repairedBlockB_val] at this
    omega

/-! ### §9 One-Time Pad Secrecy (Single-Direction and Repaired Bidirectional) -/

/-- A single 8-bit position masked by a fresh uniform 8-bit hash slice is the 8-bit one-time pad
`Cslib.Crypto.Protocols.PerfectSecrecy.otp 8` and is therefore perfectly secret (§9
`main.tex:277,280`). -/
theorem singleDirMask_perfectlySecret : (otp 8).PerfectlySecret :=
  otp_perfectlySecret 8

/-- Split `Fin 32 → PosByte` into the first 10 bytes and the remaining 22 bytes. -/
private def splitFirst10Equiv :
    (Fin 32 → PosByte) ≃ (Fin 10 → PosByte) × (Fin 22 → PosByte) where
  toFun bs := (fun i => bs ⟨i.val, by omega⟩, fun j => bs ⟨j.val + 10, by omega⟩)
  invFun p k :=
    if h : k.val < 10 then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - 10, by omega⟩
  left_inv bs := by
    funext k
    by_cases h : k.val < 10
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [i.isLt]
    · funext j
      have hnot : ¬ (j.val + 10 < 10) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel]

/-- 10-round single-direction position masking as an encryption scheme over `Hash256` keys:
encrypts `(pos_0, ..., pos_9)` by XORing with the 10 disjoint bytes `r'[0], ..., r'[9]`. -/
noncomputable def tenRoundSingleDirMaskScheme :
    EncScheme (Fin 10 → PosByte) Hash256 (Fin 10 → PosByte) :=
  .ofPure (uniformOfFintype Hash256)
    (fun r' pos i => enhancedMask r' i (pos i))
    (fun r' c i => enhancedUnmask r' i (c i))
    (fun r' pos => funext fun i => enhancedUnmask_enhancedMask r' i (pos i))

/-- Under a uniform 256-bit hash `r'`, the 10-round single-direction masked positions are
uniformly distributed on `Fin 10 → PosByte`, independent of the plaintext positions. -/
theorem tenRoundSingleDirMaskScheme_ciphertextDist (pos : Fin 10 → PosByte) :
    tenRoundSingleDirMaskScheme.ciphertextDist pos = uniformOfFintype (Fin 10 → PosByte) := by
  let eXor : (Fin 10 → PosByte) ≃ (Fin 10 → PosByte) :=
    { toFun := fun bs i => pos i ^^^ bs i
      invFun := fun bs i => pos i ^^^ bs i
      left_inv := fun bs => funext fun i => by
        dsimp only
        rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      right_inv := fun bs => funext fun i => by
        dsimp only
        rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] }
  have hfn :
      (fun r' : Hash256 => (fun i : Fin 10 => enhancedMask r' i (pos i))) =
        (eXor ∘ Prod.fst ∘ splitFirst10Equiv ∘ hashBlocksEquiv) := by
    funext r' i
    simp only [Function.comp_apply, eXor, Equiv.coe_fn_mk, splitFirst10Equiv,
      hashBlocksEquiv_apply, enhancedMask_eq]
    congr 2
    apply Fin.ext
    simp
  change (uniformOfFintype Hash256).bind
      (fun r' => PMF.pure (fun i : Fin 10 => enhancedMask r' i (pos i))) = _
  rw [show (fun r' : Hash256 => PMF.pure (fun i : Fin 10 => enhancedMask r' i (pos i))) =
      PMF.pure ∘ (eXor ∘ Prod.fst ∘ splitFirst10Equiv ∘ hashBlocksEquiv) from
      congrArg (PMF.pure ∘ ·) hfn,
    PMF.bind_pure_comp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp]
  rw [uniformOfFintype_map_equiv hashBlocksEquiv,
    uniformOfFintype_map_equiv splitFirst10Equiv,
    ← uniformOfFintype_prod, PMF.map_bind]
  have hfst :
      ((uniformOfFintype (Fin 10 → PosByte)).bind fun a =>
        PMF.map Prod.fst
          (PMF.map (fun b : Fin 22 → PosByte => (a, b)) (uniformOfFintype (Fin 22 → PosByte)))) =
      uniformOfFintype (Fin 10 → PosByte) := by
    have hconst :
        (fun a : Fin 10 → PosByte =>
          PMF.map Prod.fst
            (PMF.map (fun b : Fin 22 → PosByte => (a, b))
              (uniformOfFintype (Fin 22 → PosByte)))) =
        fun a => PMF.pure a := by
      funext a
      rw [PMF.map_comp]
      change (uniformOfFintype (Fin 22 → PosByte)).bind (fun _ => PMF.pure a) = PMF.pure a
      exact PMF.bind_const _ _
    rw [hconst, PMF.bind_pure]
  rw [hfst, uniformOfFintype_map_equiv eXor]

/-- Across all 10 rounds, single-direction position masking with disjoint 8-bit slices of a uniform
256-bit hash is perfectly secret. -/
theorem tenRoundSingleDirMaskScheme_perfectlySecret :
    tenRoundSingleDirMaskScheme.PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun m₀ m₁ =>
    (tenRoundSingleDirMaskScheme_ciphertextDist m₀).trans
      (tenRoundSingleDirMaskScheme_ciphertextDist m₁).symm

/-- Split `Fin 32 → PosByte` into 10 disjoint pairs of bytes `(2*i, 2*i + 1)` and the remaining
12 bytes (`20..31`). -/
private def splitRepaired20Equiv :
    (Fin 32 → PosByte) ≃ (Fin 10 → PosByte × PosByte) × (Fin 12 → PosByte) where
  toFun bs :=
    (fun i => (bs (repairedBlockA i), bs (repairedBlockB i)),
      fun j => bs ⟨j.val + 20, by omega⟩)
  invFun p k :=
    if h : k.val < 20 then
      if k.val % 2 = 0 then (p.1 ⟨k.val / 2, by omega⟩).1
      else (p.1 ⟨k.val / 2, by omega⟩).2
    else p.2 ⟨k.val - 20, by omega⟩
  left_inv bs := by
    funext k
    by_cases h : k.val < 20
    · simp only [h, ↓reduceDIte]
      by_cases he : k.val % 2 = 0
      · simp only [he, ↓reduceIte]
        congr 1
        apply Fin.ext
        simp only [repairedBlockA_val]
        omega
      · simp only [he, ↓reduceIte]
        congr 1
        apply Fin.ext
        simp only [repairedBlockB_val]
        omega
    · simp only [h, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  right_inv p := by
    apply Prod.ext
    · funext i
      have hA : (repairedBlockA i).val < 20 := by simp only [repairedBlockA_val]; omega
      have hAe : (repairedBlockA i).val % 2 = 0 := by simp only [repairedBlockA_val]; omega
      have hB : (repairedBlockB i).val < 20 := by simp only [repairedBlockB_val]; omega
      have hBe : ¬ (repairedBlockB i).val % 2 = 0 := by simp only [repairedBlockB_val]; omega
      apply Prod.ext
      · simp only [hA, ↓reduceDIte, hAe, ↓reduceIte]
        exact congrArg (fun j => (p.1 j).1) (Fin.ext (by simp only [repairedBlockA_val]; omega))
      · simp only [hB, ↓reduceDIte, hBe, ↓reduceIte]
        exact congrArg (fun j => (p.1 j).2) (Fin.ext (by simp only [repairedBlockB_val]; omega))
    · funext j
      have hnot : ¬ (j.val + 20 < 20) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel]

/-- Case-1 repair of the bidirectional 10-round position masking scheme: Device A uses bytes
`2*i` and Device B uses bytes `2*i + 1`, consuming 20 disjoint bytes of `Hash256`. -/
noncomputable def repairedBidirectionalMaskScheme :
    EncScheme (Fin 10 → PosByte × PosByte) Hash256 (Fin 10 → PosByte × PosByte) :=
  .ofPure (uniformOfFintype Hash256)
    (fun r' pos i => (repairedMaskA r' i (pos i).1, repairedMaskB r' i (pos i).2))
    (fun r' c i => (repairedMaskA r' i (c i).1, repairedMaskB r' i (c i).2))
    (fun r' pos => funext fun i => by
      apply Prod.ext
      · exact repairedMaskA_involutive r' i (pos i).1
      · exact repairedMaskB_involutive r' i (pos i).2)

/-- Under the disjoint-pad repair, the full 10-round bidirectional masked-position transcript is
uniformly distributed on `Fin 10 → PosByte × PosByte`, independent of the plaintext positions. -/
theorem repairedBidirectionalMaskScheme_ciphertextDist
    (pos : Fin 10 → PosByte × PosByte) :
    repairedBidirectionalMaskScheme.ciphertextDist pos =
      uniformOfFintype (Fin 10 → PosByte × PosByte) := by
  let eXor : (Fin 10 → PosByte × PosByte) ≃ (Fin 10 → PosByte × PosByte) :=
    { toFun := fun bs i => ((pos i).1 ^^^ (bs i).1, (pos i).2 ^^^ (bs i).2)
      invFun := fun bs i => ((pos i).1 ^^^ (bs i).1, (pos i).2 ^^^ (bs i).2)
      left_inv := fun bs => funext fun i => by
        apply Prod.ext <;> dsimp only <;>
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      right_inv := fun bs => funext fun i => by
        apply Prod.ext <;> dsimp only <;>
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] }
  have hfn :
      (fun r' : Hash256 =>
        (fun i : Fin 10 => (repairedMaskA r' i (pos i).1, repairedMaskB r' i (pos i).2))) =
        (eXor ∘ Prod.fst ∘ splitRepaired20Equiv ∘ hashBlocksEquiv) := by
    funext r' i
    simp only [Function.comp_apply, eXor, Equiv.coe_fn_mk, splitRepaired20Equiv,
      hashBlocksEquiv_apply, repairedMaskA_eq, repairedMaskB_eq]
  change (uniformOfFintype Hash256).bind
      (fun r' => PMF.pure (fun i : Fin 10 =>
        (repairedMaskA r' i (pos i).1, repairedMaskB r' i (pos i).2))) = _
  rw [show (fun r' : Hash256 => PMF.pure (fun i : Fin 10 =>
        (repairedMaskA r' i (pos i).1, repairedMaskB r' i (pos i).2))) =
      PMF.pure ∘ (eXor ∘ Prod.fst ∘ splitRepaired20Equiv ∘ hashBlocksEquiv) from
      congrArg (PMF.pure ∘ ·) hfn,
    PMF.bind_pure_comp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp]
  rw [uniformOfFintype_map_equiv hashBlocksEquiv,
    uniformOfFintype_map_equiv splitRepaired20Equiv,
    ← uniformOfFintype_prod, PMF.map_bind]
  have hfst :
      ((uniformOfFintype (Fin 10 → PosByte × PosByte)).bind fun a =>
        PMF.map Prod.fst
          (PMF.map (fun b : Fin 12 → PosByte => (a, b))
            (uniformOfFintype (Fin 12 → PosByte)))) =
      uniformOfFintype (Fin 10 → PosByte × PosByte) := by
    have hconst :
        (fun a : Fin 10 → PosByte × PosByte =>
          PMF.map Prod.fst
            (PMF.map (fun b : Fin 12 → PosByte => (a, b))
              (uniformOfFintype (Fin 12 → PosByte)))) =
        fun a => PMF.pure a := by
      funext a
      rw [PMF.map_comp]
      change (uniformOfFintype (Fin 12 → PosByte)).bind (fun _ => PMF.pure a) = PMF.pure a
      exact PMF.bind_const _ _
    rw [hconst, PMF.bind_pure]
  rw [hfst, uniformOfFintype_map_equiv eXor]

/-- Case-1 repair theorem: assigning disjoint pad bytes `2*i` (Device A) and `2*i + 1` (Device B)
achieves genuine one-time pad perfect secrecy across all 10 bidirectional rounds. -/
theorem repairedBidirectionalMaskScheme_perfectlySecret :
    repairedBidirectionalMaskScheme.PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun m₀ m₁ =>
    (repairedBidirectionalMaskScheme_ciphertextDist m₀).trans
      (repairedBidirectionalMaskScheme_ciphertextDist m₁).symm

/-! ### §9 Passive Eavesdropping Security and Concrete PRF Reduction -/

/-- Honest 10-round transcript builder from a shared derived hash `r'`, random positions
`(posA, posB)`, and random nonces `(nA, nB)`. -/
def enhancedHonestTranscript {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (r' : Hash256) (posA posB : Fin 10 → ValidPos)
    (nA nB : Fin 10 → Nonce) : Fin 10 → EnhancedRoundMsg :=
  fun i => enhancedHonestRound f1 pkA pkB r' r' posA posB nA nB i
    (by rw [enhancedUnmask_enhancedMask]; exact (posB i).property)
    (by rw [enhancedUnmask_enhancedMask]; exact (posA i).property)

/-- Probabilistic computation generating an honest 10-round Enhanced protocol transcript from a
fixed shared hash `r'` by sampling fresh uniform positions and nonces. -/
noncomputable def enhancedTranscriptComp {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (r' : Hash256) : ProbComp (Fin 10 → EnhancedRoundMsg) :=
  let _ : Nonempty ValidPos := ⟨⟨1#8, by decide⟩⟩
  do
    let posA ← ProbComp.uniform (Fin 10 → ValidPos)
    let posB ← ProbComp.uniform (Fin 10 → ValidPos)
    let nA ← ProbComp.uniform (Fin 10 → Nonce)
    let nB ← ProbComp.uniform (Fin 10 → Nonce)
    pure (enhancedHonestTranscript f1 pkA pkB r' posA posB nA nB)

/-- Ideal passive transcript distribution: draws `r' ← Uniform(Hash256)` independently of the
passkey `r` and executes the 10-round Enhanced protocol. -/
noncomputable def enhancedIdealTranscript {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK) :
    PMF (Fin 10 → EnhancedRoundMsg) :=
  (uniformOfFintype Hash256).bind fun r' =>
    ProbComp.eval (enhancedTranscriptComp f1 pkA pkB r')

/-- Real passive eavesdropping game for passkey `r`: draws an unobserved uniform `dhKey`,
computes `r' = f2 dhKey r`, generates the 10-round transcript, and runs passive distinguisher `D`.
-/
noncomputable def enhancedRealGame {PK DHKey : Type} [Fintype DHKey] [Nonempty DHKey]
    (f1 : PK → PK → Nonce → Bool → Commitment)
    (f2 : DHKey → Passkey → Hash256) (pkA pkB : PK)
    (r : Passkey) (D : (Fin 10 → EnhancedRoundMsg) → ProbComp Bool) : Game :=
  ProbComp.eval do
    let dhKey ← ProbComp.uniform DHKey
    let tr ← enhancedTranscriptComp f1 pkA pkB (f2 dhKey r)
    D tr

/-- Ideal passive eavesdropping game: replaces `f2 dhKey r` by a uniform `r' : Hash256`
independent of `r`, then runs passive distinguisher `D`. -/
noncomputable def enhancedIdealGame {PK : Type}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (D : (Fin 10 → EnhancedRoundMsg) → ProbComp Bool) : Game :=
  ProbComp.eval do
    let r' ← ProbComp.uniform Hash256
    let tr ← enhancedTranscriptComp f1 pkA pkB r'
    D tr

/-- One-query PRF reduction adversary: queries the PRF oracle once at passkey `r` to obtain `r'`,
simulates the 10-round Enhanced transcript, and invokes passive distinguisher `D`. -/
noncomputable def passivePRFAdversary {PK : Type}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (r : Passkey) (D : (Fin 10 → EnhancedRoundMsg) → ProbComp Bool) :
    ProbOracleComp (fun _ : Passkey => Hash256) Bool := do
  let r' ← ProbOracleComp.query (spec := fun _ : Passkey => Hash256) r
  let tr ← ProbOracleComp.sample (enhancedTranscriptComp f1 pkA pkB r')
  ProbOracleComp.sample (D tr)

/-- Sound core of §9 passive security (`main.tex:272-278`): in the ideal model where `r'` is
uniform and independent of the passkey, the full 10-round transcript distribution is completely
independent of the passkey, so conditioning on any transcript leaves any passkey prior unchanged.
-/
theorem enhancedIdealTranscript_posterior_eq_prior {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (prior : PMF Passkey) (tr : Fin 10 → EnhancedRoundMsg)
    (htr : tr ∈ (prior.bind fun _ => enhancedIdealTranscript f1 pkA pkB).support) :
    posteriorDist prior (fun _ => enhancedIdealTranscript f1 pkA pkB) tr htr = prior :=
  posteriorDist_eq_prior_of_outputIndist prior _ (fun _ _ => rfl) tr htr

/-- The real PRF experiment on `passivePRFAdversary` has the exact same output distribution as
`enhancedRealGame`. -/
theorem eval_prf_real_passivePRFAdversary {PK DHKey : Type} [Fintype DHKey] [Nonempty DHKey]
    (f1 : PK → PK → Nonce → Bool → Commitment)
    (f2 : DHKey → Passkey → Hash256) (pkA pkB : PK)
    (r : Passkey) (D : (Fin 10 → EnhancedRoundMsg) → ProbComp Bool) :
    ProbComp.eval (PRF.realExperiment f2 (passivePRFAdversary f1 pkA pkB r D)) =
      enhancedRealGame f1 f2 pkA pkB r D := by
  simp only [PRF.realExperiment, passivePRFAdversary, enhancedRealGame,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_sample, pure_bind]

/-- The ideal PRF experiment on `passivePRFAdversary` has the exact same output distribution as
`enhancedIdealGame` (independent of `r`). -/
theorem eval_prf_ideal_passivePRFAdversary {PK : Type}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (r : Passkey) (D : (Fin 10 → EnhancedRoundMsg) → ProbComp Bool) :
    ProbComp.eval (PRF.idealExperiment (passivePRFAdversary f1 pkA pkB r D)) =
      enhancedIdealGame f1 pkA pkB D := by
  simp only [PRF.idealExperiment, passivePRFAdversary, enhancedIdealGame,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_sample, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  have heval :
      (uniformOfFintype (Passkey → Hash256)).map (fun f => f r) =
        uniformOfFintype Hash256 := by
    rw [← pi_uniformOfFintype]
    exact pi_map_eval (fun _ : Passkey => uniformOfFintype Hash256) r
  rw [← heval, PMF.bind_map]
  rfl

/-- Concrete passive security reduction (§9 `main.tex:272-278`): for any two passkeys `r₁, r₂`
and any passive distinguisher `D` observing a full 10-round transcript with unobserved uniform
`DHKey`, `D`'s distinguishing advantage is bounded by the sum of two 1-query PRF advantages
against `f2`. -/
theorem passive_enhanced_prf_security_bound {PK DHKey : Type} [Fintype DHKey] [Nonempty DHKey]
    (f1 : PK → PK → Nonce → Bool → Commitment)
    (f2 : DHKey → Passkey → Hash256) (pkA pkB : PK)
    (r₁ r₂ : Passkey) (D : (Fin 10 → EnhancedRoundMsg) → ProbComp Bool) :
    Game.advantage (enhancedRealGame f1 f2 pkA pkB r₁ D)
        (enhancedRealGame f1 f2 pkA pkB r₂ D) ≤
      PRF.advantage f2 (passivePRFAdversary f1 pkA pkB r₁ D) +
        PRF.advantage f2 (passivePRFAdversary f1 pkA pkB r₂ D) := by
  have h1 :
      Game.advantage (enhancedRealGame f1 f2 pkA pkB r₁ D) (enhancedIdealGame f1 pkA pkB D) =
        PRF.advantage f2 (passivePRFAdversary f1 pkA pkB r₁ D) := by
    rw [PRF.advantage, eval_prf_real_passivePRFAdversary, eval_prf_ideal_passivePRFAdversary]
  have h2 :
      Game.advantage (enhancedIdealGame f1 pkA pkB D) (enhancedRealGame f1 f2 pkA pkB r₂ D) =
        PRF.advantage f2 (passivePRFAdversary f1 pkA pkB r₂ D) := by
    rw [PRF.advantage, eval_prf_real_passivePRFAdversary, eval_prf_ideal_passivePRFAdversary,
      Game.advantage, Game.advantage, nndist_comm]
  rw [← h1, ← h2]
  exact nndist_triangle _ _ _

/-! ### §10 Performance Evaluation -/

/-- Exact §10.1 computation, communication, and storage costs of the Original Bluetooth v5.2
Passkey Entry protocol (`main.tex:287-294`): 80 hashes, 10,240 communication bits, and 212 or
276 storage bits. -/
theorem originalCost_eval :
    originalCostSpec.totalHashes = 80 ∧
      originalCostSpec.totalCommBits = 10240 ∧
      originalCostSpec.totalStorageBits 192 = 212 ∧
      originalCostSpec.totalStorageBits 256 = 276 := by
  simp [ProtocolCostSpec.totalHashes_eq, ProtocolCostSpec.totalCommBits_eq,
    ProtocolCostSpec.totalStorageBits_eq]

/-- Exact computation and communication costs of the Sun–Mu (SM) protocol (§7 `main.tex:189`):
82 hashes and 10,496 communication bits. -/
theorem smCost_eval :
    smCostSpec.totalHashes = 82 ∧ smCostSpec.totalCommBits = 10496 := by
  simp [ProtocolCostSpec.totalHashes_eq, ProtocolCostSpec.totalCommBits_eq]

/-- Exact §10.2 computation, communication, and paper-reported storage costs of the Enhanced
Passkey Entry protocol (`main.tex:297-306`): 42 hashes, 5,280 communication bits, and 468 or
532 storage bits (counting `r'`, omitting the 8-bit variable `n'` noted in `main.tex:298`). -/
theorem enhancedCost_eval_paper :
    enhancedCostSpecPaper.totalHashes = 42 ∧
      enhancedCostSpecPaper.totalCommBits = 5280 ∧
      enhancedCostSpecPaper.totalStorageBits 192 = 468 ∧
      enhancedCostSpecPaper.totalStorageBits 256 = 532 := by
  simp [ProtocolCostSpec.totalHashes_eq, ProtocolCostSpec.totalCommBits_eq,
    ProtocolCostSpec.totalStorageBits_eq]

/-- Exact §10.2 storage costs when both extra variables named in `main.tex:298` (256-bit `r'`
and 8-bit `n'`) are included: 476 or 540 bits (8 bits above the 468 / 532 figures of
`main.tex:306`). -/
theorem enhancedCost_eval_withPos :
    enhancedCostSpecWithPos.totalStorageBits 192 = 476 ∧
      enhancedCostSpecWithPos.totalStorageBits 256 = 540 ∧
      ∀ dhBits : ℕ,
        enhancedCostSpecWithPos.totalStorageBits dhBits =
          enhancedCostSpecPaper.totalStorageBits dhBits + 8 := by
  refine ⟨?_, ?_, fun dhBits => ?_⟩
  · simp [ProtocolCostSpec.totalStorageBits_eq]
  · simp [ProtocolCostSpec.totalStorageBits_eq]
  · simp only [ProtocolCostSpec.totalStorageBits_eq, enhancedCostSpecWithPos_extraStorageBits,
      enhancedCostSpecPaper_extraStorageBits]

/-- Exact §10 comparative savings of the Enhanced protocol over the Original protocol
(`main.tex:308`): reduces hash calls from 80 to 42 (saving 38; 4 above exact half) and
communication from 10,240 to 5,280 bits (saving 4,960; 320 above exact half). -/
theorem enhanced_reduces_costs :
    enhancedCostSpecPaper.totalHashes < originalCostSpec.totalHashes ∧
      originalCostSpec.totalHashes - enhancedCostSpecPaper.totalHashes = 38 ∧
      2 * enhancedCostSpecPaper.totalHashes = originalCostSpec.totalHashes + 4 ∧
      enhancedCostSpecPaper.totalCommBits < originalCostSpec.totalCommBits ∧
      originalCostSpec.totalCommBits - enhancedCostSpecPaper.totalCommBits = 4960 ∧
      2 * enhancedCostSpecPaper.totalCommBits = originalCostSpec.totalCommBits + 320 := by
  simp [ProtocolCostSpec.totalHashes_eq, ProtocolCostSpec.totalCommBits_eq]

end Papers.arxiv_2101_09381
