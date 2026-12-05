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

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Probability.StatisticalDistance
public import Papers.arxiv_2101_09381.EnhancedProtocol
public import Papers.arxiv_2101_09381.OriginalAndSM
import CslibFrontier.Probability.Product
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod

/-!
# Security Refutations and Non-Vacuity Witnesses for `arXiv:2101.09381`

Formalizes compiling standard-Lean-axioms disproofs of three key security claims made in Sections 8
and 9 of `arXiv:2101.09381` (*An Enhanced Passkey Entry Protocol for Secure Simple Pairing in
Bluetooth* by Sai Swaroop Madugula and Ruizhong Wei), together with the single-device Phase-2
online guessing probability comparison and unconditional non-degenerate joint-hypothesis witnesses.

## Main definitions

- `Papers.«arxiv-2101.09381».literalTwoTimePadScheme`: the literal §8 bidirectional XOR masking
  reusing the same 8-bit hash slice `r'[i]` for both `n'_a` and `n'_b` (`main.tex:265`).
- `Papers.«arxiv-2101.09381».mitmEnhancedObs`, `IsBalancedMitmMask`: Round-1 active MITM
  observation channel against Device A under a known shared `DHKey_A` (`main.tex:282`).

## Main results

- `Papers.«arxiv-2101.09381».literalTwoTimePad_xor_leak`,
  `literalTwoTimePad_not_perfectlySecret`, `literalTwoTimePad_dist_eq_one`, and
  `enhancedLiteralRound_leaks_position_xor`: Refutation 1 — reusing the `i`-th 8-bit slice `r'[i]`
  for both devices is a two-time pad (`mA ⊕ mB = n'_a ⊕ n'_b`), is NOT perfectly secret, and
  yields maximum statistical distance `1` between pairs with distinct XOR differences (refuting
  §9 `main.tex:277,280`).
- `Papers.«arxiv-2101.09381».literalStep12_plaintext_posB_recovers_pad_and_posA`: Refutation 2 —
  under the literal sentence in §8 (`main.tex:265`, "Device B sends the random nonce `N_{bi}` and
  random integer `n'_b`"), a passive eavesdropper algebraically recovers both the secret pad byte
  `r'[i]` and Device A's hidden position `n'_a`.
- `Papers.«arxiv-2101.09381».mitmEnhancedObs_uniform_apply_le`,
  `mitmEnhanced_literal_breaks_in_24_sessions`, and
  `mitmEnhanced_repaired_still_breaks_in_24_sessions`: Refutation 3 — even after fixing both the
  two-time pad and plaintext `n'_b`, an active MITM sharing `DHKey_A` with Device A runs an
  offline brute-force dictionary filter (exact analogue of Algorithm 1) with per-session
  false-positive collision probability `≤ 255 / 512 < 1 / 2`, uniquely recovering the reused
  6-digit passkey in 24 sessions with probability `> 15 / 16` (refuting §8 `main.tex:268` and
  §9 `main.tex:280-284`).
- `Papers.«arxiv-2101.09381».enhanced_single_device_blind_guess_prob`: single-device Phase-2
  online guessing succeeds with probability `2^-10 = 1/1024 > 10^-6 > 2^-20`.
- `Papers.«arxiv-2101.09381».nonvacuity_all_protocols_and_hmacF2`: unconditional non-degenerate
  witness inhabiting all protocol definitions and concrete `Cslib.Crypto.HMAC.hmacSHA256`.
-/

public section

namespace Papers.arxiv_2101_09381

open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF
open scoped Cslib.Probability.PMF ENNReal

/-! ### Refutation 1: Two-Time Pad Vulnerability (§8 `main.tex:265`, §9 `main.tex:277,280`) -/

/-- Literal round-`i` bidirectional XOR masking in §8 (`main.tex:265`): both Device A (`n'_a`)
and Device B (`n'_b`) XOR with the SAME 8-bit slice `k = r'[i]`. -/
noncomputable def literalTwoTimePadScheme :
    EncScheme (PosByte × PosByte) PosByte (PosByte × PosByte) :=
  .ofPure (uniformOfFintype PosByte)
    (fun k p => (p.1 ^^^ k, p.2 ^^^ k))
    (fun k c => (c.1 ^^^ k, c.2 ^^^ k))
    (fun k p => by
      apply Prod.ext <;> dsimp only <;> rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])

/-- Ciphertext distribution of `literalTwoTimePadScheme`: masking `(p.1, p.2)` with a uniform
8-bit key `k`. -/
theorem literalTwoTimePadScheme_ciphertextDist (p : PosByte × PosByte) :
    literalTwoTimePadScheme.ciphertextDist p =
      (uniformOfFintype PosByte).map fun k => (p.1 ^^^ k, p.2 ^^^ k) := by
  rfl

/-- Exact algebraic two-time pad leak: XORing the two transmitted masked positions cancels the
shared pad byte `k` and reveals `n'_a ⊕ n'_b`. -/
theorem literalTwoTimePad_xor_leak (k nA nB : PosByte) :
    (nA ^^^ k) ^^^ (nB ^^^ k) = nA ^^^ nB := by
  calc
    (nA ^^^ k) ^^^ (nB ^^^ k) = nA ^^^ (k ^^^ (nB ^^^ k)) := by rw [BitVec.xor_assoc]
    _ = nA ^^^ ((k ^^^ k) ^^^ nB) := by
      congr 1
      rw [BitVec.xor_comm nB k, ← BitVec.xor_assoc]
    _ = nA ^^^ nB := by rw [BitVec.xor_self, BitVec.zero_xor]

/-- Directly on the literal §8 round transcript (`enhancedHonestRound`), when `r'A = r'B` the
transmitted pair `(mA, mB)` deterministically leaks `(posA i) ⊕ (posB i)`. -/
theorem enhancedLiteralRound_leaks_position_xor {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (r'A r'B : Hash256) (hr : r'A = r'B)
    (posA posB : Fin 10 → ValidPos) (nA nB : Fin 10 → Nonce) (i : Fin 10)
    (hB : enhancedUnmask r'A i (enhancedMask r'B i (posB i).val) ≠ 0#8)
    (hA : enhancedUnmask r'B i (enhancedMask r'A i (posA i).val) ≠ 0#8) :
    let msg := enhancedHonestRound f1 pkA pkB r'A r'B posA posB nA nB i hB hA
    msg.mA ^^^ msg.mB = (posA i).val ^^^ (posB i).val := by
  subst hr
  simp only [enhancedHonestRound_mA, enhancedHonestRound_mB, enhancedMask_eq]
  exact literalTwoTimePad_xor_leak _ _ _

private theorem card_posByte : Fintype.card PosByte = 256 := by
  have e : PosByte ≃ Fin 256 :=
    { toFun := fun b => ⟨b.toNat, b.isLt⟩
      invFun := fun i => BitVec.ofNat 8 i.val
      left_inv := fun b => by simp
      right_inv := fun i => Fin.ext (by simp) }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Refutation 1 (Case 2, refuting §9 `main.tex:277,280`): the literal bidirectional XOR masking
using a single 8-bit slice `r'[i]` for both `n'_a` and `n'_b` is NOT perfectly secret. -/
theorem literalTwoTimePad_not_perfectlySecret :
    ¬ literalTwoTimePadScheme.PerfectlySecret := by
  intro hsec
  have hcard := EncScheme.perfectlySecret_keySpace_ge literalTwoTimePadScheme hsec
  have hM : Nat.card (PosByte × PosByte) = 65536 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, card_posByte]
  have hK : Nat.card PosByte = 256 := by
    rw [Nat.card_eq_fintype_card, card_posByte]
  omega

/-- Maximum distinguishability of the literal two-time pad: any two plaintext pairs `(nA₁, nB₁)`
and `(nA₂, nB₂)` with different XOR differences have disjoint ciphertext supports and therefore
statistical distance `1` (`Cslib.Probability.PMF` `dist`). -/
theorem literalTwoTimePad_dist_eq_one (p₁ p₂ : PosByte × PosByte)
    (hne : p₁.1 ^^^ p₁.2 ≠ p₂.1 ^^^ p₂.2) :
    dist (literalTwoTimePadScheme.ciphertextDist p₁)
      (literalTwoTimePadScheme.ciphertextDist p₂) = 1 := by
  apply dist_eq_one_of_disjoint_support
  rw [Set.disjoint_left]
  intro c hc₁ hc₂
  change c ∈ (literalTwoTimePadScheme.gen.bind fun k => literalTwoTimePadScheme.enc k p₁).support
    at hc₁
  change c ∈ (literalTwoTimePadScheme.gen.bind fun k => literalTwoTimePadScheme.enc k p₂).support
    at hc₂
  rw [PMF.mem_support_bind_iff] at hc₁ hc₂
  rcases hc₁ with ⟨k₁, _, h₁⟩
  rcases hc₂ with ⟨k₂, _, h₂⟩
  change c ∈ (PMF.pure (p₁.1 ^^^ k₁, p₁.2 ^^^ k₁)).support at h₁
  change c ∈ (PMF.pure (p₂.1 ^^^ k₂, p₂.2 ^^^ k₂)).support at h₂
  rw [PMF.mem_support_pure_iff] at h₁ h₂
  have hc₁' : c.1 ^^^ c.2 = p₁.1 ^^^ p₁.2 := by
    rw [h₁]
    exact literalTwoTimePad_xor_leak k₁ p₁.1 p₁.2
  have hc₂' : c.1 ^^^ c.2 = p₂.1 ^^^ p₂.2 := by
    rw [h₂]
    exact literalTwoTimePad_xor_leak k₂ p₂.1 p₂.2
  exact hne (hc₁'.symm.trans hc₂')

/-! ### Refutation 2: Literal Plaintext `n'_b` Transmission Break (§8 `main.tex:265`) -/

/-- Refutation 2 (refuting `main.tex:265` literal step 12): if Device B sends `n'_b` in plaintext
alongside `N_{bi}` ("The device B sends the random nonce `N_{bi}` and random integer `n'_b`"),
a passive eavesdropper deterministically recovers BOTH the secret 8-bit pad slice `r'[i]` AND
Device A's supposedly hidden random position `n'_a`. -/
theorem literalStep12_plaintext_posB_recovers_pad_and_posA
    (r' : Hash256) (i : Fin 10) (posA posB : PosByte) :
    let mA := enhancedMask r' i posA
    let mB := enhancedMask r' i posB
    mB ^^^ posB = hashBlock r' (enhancedRoundBlock i) ∧
      mA ^^^ (mB ^^^ posB) = posA := by
  dsimp only
  have hpad : enhancedMask r' i posB ^^^ posB = hashBlock r' (enhancedRoundBlock i) := by
    rw [enhancedMask_eq, BitVec.xor_comm posB, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  refine ⟨hpad, ?_⟩
  rw [hpad, ← enhancedUnmask_eq, enhancedUnmask_enhancedMask]

/-! ### Refutation 3: Active MITM Offline Brute-Force Attack on Enhanced Protocol -/

/-- Round-1 observable output of Device A against an active MITM attacker sharing `DHKey_A` who
sends chosen mask byte `m` (`main.tex:282`):
- If `n := m ⊕ r'_a[blk] = 0`, Device A aborts (`none`, violating `1 ≤ n' ≤ 255`).
- Otherwise Device A commits to `hashBit1 r'_a ⟨n, h0⟩` in `C_{a1}` and reveals `N_{a1}`,
  allowing the attacker to extract `some (hashBit1 r'_a ⟨n, h0⟩)`. -/
def mitmEnhancedObs (blk : Fin 32) (m : PosByte) (h : Hash256) : Option Bool :=
  let n := m ^^^ hashBlock h blk
  if h0 : n = 0#8 then none else some (hashBit1 h ⟨n, h0⟩)

/-- Exact link between Device A's Round-1 messages `(C_{a1}, N_{a1})` and `mitmEnhancedObs`:
whenever the unmasked position `n = m ⊕ r'_a[blk]` is nonzero and `f1` separates bits `0` and `1`
for `(pkA, pkM, nA1)`, the attacker's `f1`-check on `(C_{a1}, N_{a1})` recovers
`mitmEnhancedObs blk m r'_a`. -/
theorem mitmEnhancedObs_eq_recovered_bit {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkM : PK)
    (blk : Fin 32) (m : PosByte) (r'A : Hash256) (nA1 : Nonce)
    (h0 : m ^^^ hashBlock r'A blk ≠ 0#8)
    (hsep : f1 pkA pkM nA1 false ≠ f1 pkA pkM nA1 true) :
    let cA1 := f1 pkA pkM nA1 (hashBit1 r'A ⟨m ^^^ hashBlock r'A blk, h0⟩)
    some (decide (f1 pkA pkM nA1 true = cA1)) = mitmEnhancedObs blk m r'A := by
  dsimp only
  simp only [mitmEnhancedObs, h0, ↓reduceDIte, Option.some.injEq]
  cases hb : hashBit1 r'A ⟨m ^^^ hashBlock r'A blk, h0⟩
  · simp [hsep.symm]
  · simp

/-- Balance condition for an attacker-chosen mask byte `m` targeting hash byte `blk < 31`:
among the 8 byte values whose 1-based bit index falls inside byte `blk` itself, exactly 4 yield
bit `true` (and 4 yield bit `false`). -/
def IsBalancedMitmMask (blk : Fin 32) (m : PosByte) : Prop :=
  blk.val < 31 ∧
    (Finset.univ.filter fun j : Fin 8 =>
      (m ^^^ BitVec.ofNat 8 (8 * blk.val + j.val + 1)).getLsbD j.val).card = 4

/-- Concrete balanced mask `0x0C#8` for the literal §8 protocol (`blk = 0`, byte 0). -/
theorem isBalancedMitmMask_literal : IsBalancedMitmMask ⟨0, by decide⟩ 0x0C#8 := by
  constructor
  · decide
  · decide

/-- Concrete balanced mask `0x04#8` for the repaired disjoint-pad protocol (`blk = 1`, byte 1,
used by Device A to unmask Device B's Round-1 message `m_{b1}`). -/
theorem isBalancedMitmMask_repaired : IsBalancedMitmMask ⟨1, by decide⟩ 0x04#8 := by
  constructor
  · decide
  · decide

/-- Extracting any single bit `j` from a uniform 8-bit byte yields a fair coin (`1/2`). -/
private theorem uniform_posByte_getLsbD (j : Fin 8) (b : Bool) :
    ((uniformOfFintype PosByte).map fun x : PosByte => x.getLsbD j.val) b = (2 : ℝ≥0∞)⁻¹ := by
  let flip : PosByte ≃ PosByte :=
    { toFun := fun x => x ^^^ (1#8 <<< j.val)
      invFun := fun x => x ^^^ (1#8 <<< j.val)
      left_inv := fun x => by
        dsimp only
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      right_inv := fun x => by
        dsimp only
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] }
  have hflip_bit : ∀ x : PosByte, (flip x).getLsbD j.val = !(x.getLsbD j.val) := by
    intro x
    change (x ^^^ (1#8 <<< j.val)).getLsbD j.val = !(x.getLsbD j.val)
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
    simp [j.isLt]
  set p := (uniformOfFintype PosByte).map fun x : PosByte => x.getLsbD j.val
  have hsymm : p true = p false := by
    have hmap : p.map Bool.not = p := by
      calc
        p.map Bool.not = (uniformOfFintype PosByte).map (fun x => !(x.getLsbD j.val)) := by
          rw [PMF.map_comp]
          rfl
        _ = (uniformOfFintype PosByte).map (fun x => (flip x).getLsbD j.val) := by
          congr 1; funext x; exact (hflip_bit x).symm
        _ = ((uniformOfFintype PosByte).map flip).map (fun x => x.getLsbD j.val) := by
          rw [PMF.map_comp]
          rfl
        _ = p := by rw [uniformOfFintype_map_equiv flip]
    have htrue := congrArg (fun q : PMF Bool => q true) hmap
    simp only [PMF.map_apply, tsum_bool, Bool.not_true, Bool.not_false, Bool.true_eq_false,
      ↓reduceIte, add_zero] at htrue
    exact htrue.symm
  have hsum : p true + p false = 1 := by
    simpa [tsum_bool] using p.tsum_coe
  have h2 : (2 : ℝ≥0∞) * p b = 1 := by
    cases b
    · rw [two_mul, ← hsymm]; rw [← hsymm] at hsum; exact hsum
    · rw [two_mul, ← hsymm] at *; exact hsum
  have hne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hnetop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc
    p b = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * p b) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ := by rw [h2, mul_one]

/-- Split a 256-bit hash into byte `blk` and the remaining 31 bytes. -/
private def splitBlockAtEquiv (blk : Fin 32) :
    Hash256 ≃ PosByte × ({ i : Fin 32 // i ≠ blk } → PosByte) :=
  hashBlocksEquiv.trans (Equiv.piSplitAt blk fun _ => PosByte)

private theorem hashBlock_splitBlockAt_self (blk : Fin 32)
    (b : PosByte) (rest : { i : Fin 32 // i ≠ blk } → PosByte) :
    hashBlock ((splitBlockAtEquiv blk).symm (b, rest)) blk = b := by
  simp [splitBlockAtEquiv]

private theorem hashBlock_splitBlockAt_ne (blk : Fin 32)
    (b : PosByte) (rest : { i : Fin 32 // i ≠ blk } → PosByte)
    {i : Fin 32} (hi : i ≠ blk) :
    hashBlock ((splitBlockAtEquiv blk).symm (b, rest)) i = rest ⟨i, hi⟩ := by
  simp [splitBlockAtEquiv, hi]

/-- Exact single-session collision bound for the active MITM channel `mitmEnhancedObs blk m`:
for any balanced mask `m` on byte `blk < 31`, EVERY possible observation `obs : Option Bool`
occurs under `h ~ Uniform(Hash256)` with probability at most `255 / 512` (`none` has probability
`1 / 256`, while `some true` and `some false` each have exact probability `255 / 512`). -/
theorem mitmEnhancedObs_uniform_apply_le (blk : Fin 32) (m : PosByte)
    (hbal : IsBalancedMitmMask blk m) (obs : Option Bool) :
    ((uniformOfFintype Hash256).map (mitmEnhancedObs blk m)) obs ≤ (255 : ℝ≥0∞) / 512 := by
  rcases hbal with ⟨hblk, hcard4⟩
  set e := splitBlockAtEquiv blk
  have hunif :
      uniformOfFintype Hash256 =
        ((uniformOfFintype PosByte).bind fun b =>
          (uniformOfFintype ({ i : Fin 32 // i ≠ blk } → PosByte)).map fun rest =>
            e.symm (b, rest)) := by
    rw [← uniformOfFintype_map_equiv e.symm, ← uniformOfFintype_prod, PMF.map_bind]
    congr 1
    funext b
    rw [PMF.map_comp]
    rfl
  rw [hunif, PMF.map_bind, PMF.bind_apply, tsum_fintype]
  simp only [uniformOfFintype_apply, card_posByte, Nat.cast_ofNat, ← Finset.mul_sum]
  let condP (b : PosByte) : ℝ≥0∞ :=
    (PMF.map (mitmEnhancedObs blk m ∘ fun rest => e.symm (b, rest))
      (uniformOfFintype ({ i : Fin 32 // i ≠ blk } → PosByte))) obs
  have hcond_eq :
      (∑ b : PosByte,
        (PMF.map (mitmEnhancedObs blk m)
          (PMF.map (fun rest => e.symm (b, rest))
            (uniformOfFintype ({ i : Fin 32 // i ≠ blk } → PosByte)))) obs) =
      ∑ b : PosByte, condP b := by
    apply Finset.sum_congr rfl
    intro b _
    rw [PMF.map_comp]
  rw [hcond_eq]
  let idxByte (j : Fin 8) : PosByte := m ^^^ BitVec.ofNat 8 (8 * blk.val + j.val + 1)
  have hidx_inj : Function.Injective idxByte := by
    intro j₁ j₂ h
    have hxor : BitVec.ofNat 8 (8 * blk.val + j₁.val + 1) =
        BitVec.ofNat 8 (8 * blk.val + j₂.val + 1) := by
      have h' := congrArg (m ^^^ ·) h
      simpa only [idxByte, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using h'
    have hnat := congrArg BitVec.toNat hxor
    simp only [BitVec.toNat_ofNat] at hnat
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    exact Fin.ext (by omega)
  let S_in : Finset PosByte := Finset.univ.image idxByte
  have hS_in_card : S_in.card = 8 := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]
  have hm_not_in : m ∉ S_in := by
    intro hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨j, _, hj⟩
    have hzero : BitVec.ofNat 8 (8 * blk.val + j.val + 1) = 0#8 := by
      have h' := congrArg (m ^^^ ·) hj
      simpa only [idxByte, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using h'
    have hnat := congrArg BitVec.toNat hzero
    simp only [BitVec.toNat_ofNat] at hnat
    rw [Nat.mod_eq_of_lt (by omega)] at hnat
    omega
  -- Case 1: `b = m` (`n = 0#8`).
  have hcond_m : condP m = if obs = none then 1 else 0 := by
    have hconst : (mitmEnhancedObs blk m ∘ fun rest => e.symm (m, rest)) = fun _ => none := by
      funext rest
      simp only [Function.comp_apply, mitmEnhancedObs, e, hashBlock_splitBlockAt_self,
        BitVec.xor_self, ↓reduceDIte]
    change (PMF.map (mitmEnhancedObs blk m ∘ fun rest => e.symm (m, rest)) _) obs = _
    rw [hconst]
    have hpure :
        PMF.map (fun _ : ({ i : Fin 32 // i ≠ blk } → PosByte) => (none : Option Bool))
          (uniformOfFintype _) = PMF.pure none := by
      change (uniformOfFintype _).bind (fun _ => PMF.pure none) = PMF.pure none
      exact PMF.bind_const _ _
    rw [hpure, PMF.pure_apply]
    by_cases h : obs = none <;> simp [h]
  -- Case 2: `b = idxByte j` (self-referencing into byte `blk`).
  have hcond_in : ∀ j : Fin 8,
      condP (idxByte j) = if obs = some ((idxByte j).getLsbD j.val) then 1 else 0 := by
    intro j
    have hn_eq : m ^^^ idxByte j = BitVec.ofNat 8 (8 * blk.val + j.val + 1) := by
      simp only [idxByte, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have hn_ne : m ^^^ idxByte j ≠ 0#8 := by
      rw [hn_eq]
      intro h0
      have hnat := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at hnat
      rw [Nat.mod_eq_of_lt (by omega)] at hnat
      omega
    have hconst :
        (mitmEnhancedObs blk m ∘ fun rest => e.symm (idxByte j, rest)) =
          fun _ => some ((idxByte j).getLsbD j.val) := by
      funext rest
      simp only [Function.comp_apply, mitmEnhancedObs, e, hashBlock_splitBlockAt_self, hn_ne,
        ↓reduceDIte, Option.some.injEq]
      rw [hashBit1_eq_getLsbD_hashBlock]
      have hnat : (m ^^^ idxByte j).toNat = 8 * blk.val + j.val + 1 := by
        rw [hn_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hdiv : ((m ^^^ idxByte j).toNat - 1) / 8 = blk.val := by omega
      have hmod : ((m ^^^ idxByte j).toNat - 1) % 8 = j.val := by omega
      have hfin : (⟨((m ^^^ idxByte j).toNat - 1) / 8, by omega⟩ : Fin 32) = blk :=
        Fin.ext hdiv
      rw [hfin, hmod]
      exact congrArg (fun x : PosByte => x.getLsbD j.val)
        (hashBlock_splitBlockAt_self blk (idxByte j) rest)
    change (PMF.map (mitmEnhancedObs blk m ∘ fun rest => e.symm (idxByte j, rest)) _) obs = _
    rw [hconst]
    have hpure :
        PMF.map (fun _ : ({ i : Fin 32 // i ≠ blk } → PosByte) =>
          some ((idxByte j).getLsbD j.val)) (uniformOfFintype _) =
        PMF.pure (some ((idxByte j).getLsbD j.val)) := by
      change (uniformOfFintype _).bind (fun _ => PMF.pure _) = PMF.pure _
      exact PMF.bind_const _ _
    rw [hpure, PMF.pure_apply]
    by_cases h : obs = some ((idxByte j).getLsbD j.val) <;> simp [h]
  -- Case 3: `b ∉ insert m S_in` (external byte `blk' ≠ blk`).
  let outVal : ℝ≥0∞ := if obs.isSome then (2 : ℝ≥0∞)⁻¹ else 0
  have hcond_out : ∀ b : PosByte, b ∉ insert m S_in → condP b = outVal := by
    intro b hb
    have hbm : b ≠ m := fun h => hb (Finset.mem_insert.mpr (Or.inl h))
    have hnotS : b ∉ S_in := fun h => hb (Finset.mem_insert.mpr (Or.inr h))
    have hn_ne : m ^^^ b ≠ 0#8 := by
      intro h0
      have h' := congrArg (m ^^^ ·) h0
      simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero] at h'
      exact hbm h'
    have hne_blk : (⟨((m ^^^ b).toNat - 1) / 8, by have := (m ^^^ b).isLt; omega⟩ : Fin 32) ≠
        blk := by
      intro heq
      apply hnotS
      rw [Finset.mem_image]
      have hdiv : ((m ^^^ b).toNat - 1) / 8 = blk.val := congrArg Fin.val heq
      have hpos_n : 0 < (m ^^^ b).toNat := by
        by_contra hle
        have hz : (m ^^^ b).toNat = 0 := by omega
        exact hn_ne (BitVec.eq_of_toNat_eq hz)
      refine ⟨⟨((m ^^^ b).toNat - 1) % 8, Nat.mod_lt _ (by decide)⟩, Finset.mem_univ _, ?_⟩
      have hre : 8 * blk.val + ((m ^^^ b).toNat - 1) % 8 + 1 = (m ^^^ b).toNat := by omega
      have hbv : BitVec.ofNat 8 (8 * blk.val + ((m ^^^ b).toNat - 1) % 8 + 1) = m ^^^ b := by
        rw [hre]; simp
      simp only [idxByte, hbv, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    set blk' : { i : Fin 32 // i ≠ blk } :=
      ⟨⟨((m ^^^ b).toNat - 1) / 8, by have := (m ^^^ b).isLt; omega⟩, hne_blk⟩
    set j' : Fin 8 := ⟨((m ^^^ b).toNat - 1) % 8, Nat.mod_lt _ (by decide)⟩
    have hfn :
        (mitmEnhancedObs blk m ∘ fun rest => e.symm (b, rest)) =
          (Option.some ∘ (fun x : PosByte => x.getLsbD j'.val) ∘ fun rest => rest blk') := by
      funext rest
      simp only [Function.comp_apply, mitmEnhancedObs, e, hashBlock_splitBlockAt_self, hn_ne,
        ↓reduceDIte, Option.some.injEq]
      rw [hashBit1_eq_getLsbD_hashBlock]
      exact congrArg (fun x : PosByte => x.getLsbD j'.val)
        (hashBlock_splitBlockAt_ne blk b rest hne_blk)
    change (PMF.map (mitmEnhancedObs blk m ∘ fun rest => e.symm (b, rest)) _) obs = outVal
    rw [hfn, ← PMF.map_comp, ← PMF.map_comp]
    have hproj :
        (uniformOfFintype ({ i : Fin 32 // i ≠ blk } → PosByte)).map (fun rest => rest blk') =
          uniformOfFintype PosByte := by
      rw [← pi_uniformOfFintype]
      exact pi_map_eval (fun _ : { i : Fin 32 // i ≠ blk } => uniformOfFintype PosByte) blk'
    rw [hproj]
    cases obs with
    | none =>
      simp only [outVal, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        PMF.map_apply, tsum_fintype]
      apply Finset.sum_eq_zero
      intro x _
      simp
    | some v =>
      simp only [outVal, Option.isSome_some, ↓reduceIte]
      rw [PMF.map_apply, tsum_eq_single v]
      · simp only [↓reduceIte]
        exact uniform_posByte_getLsbD j' v
      · intro w hw
        simp [hw.symm]
  let S_out : Finset PosByte := Finset.univ \ insert m S_in
  have hS_out_card : S_out.card = 247 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_posByte,
      Finset.card_insert_of_notMem hm_not_in, hS_in_card]
  have hsum_split :
      (∑ b : PosByte, condP b) =
        condP m + (∑ b ∈ S_in, condP b) + ∑ b ∈ S_out, condP b := by
    have hunion : Finset.univ = insert m S_in ∪ S_out := by
      ext b
      simp [S_out]
    have hdisj : Disjoint (insert m S_in) S_out := Finset.disjoint_sdiff
    conv_lhs => rw [hunion, Finset.sum_union hdisj, Finset.sum_insert hm_not_in]
  rw [hsum_split]
  have hsum_in :
      ∑ b ∈ S_in, condP b =
        ∑ j : Fin 8, if obs = some ((idxByte j).getLsbD j.val) then (1 : ℝ≥0∞) else 0 := by
    rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
    exact Finset.sum_congr rfl fun j _ => hcond_in j
  have hsum_out : ∑ b ∈ S_out, condP b = (247 : ℝ≥0∞) * outVal := by
    have hcongr : ∑ b ∈ S_out, condP b = ∑ _b ∈ S_out, outVal :=
      Finset.sum_congr rfl fun b hb => hcond_out b (Finset.mem_sdiff.mp hb).2
    rw [hcongr, Finset.sum_const, hS_out_card, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hcond_m, hsum_in, hsum_out]
  cases obs with
  | none =>
    simp only [outVal, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
      Finset.sum_const_zero, add_zero, mul_zero]
    rw [mul_one]
    have h1 : (256 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞) / 512 := by
      rw [div_eq_mul_inv, show (512 : ℝ≥0∞) = 2 * 256 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [h1]
    exact ENNReal.div_le_div_right (by norm_num) _
  | some v =>
    have hcard_v :
        (Finset.univ.filter fun j : Fin 8 => (idxByte j).getLsbD j.val = v).card = 4 := by
      cases v
      · have hcomp :
            (Finset.univ.filter fun j : Fin 8 => (idxByte j).getLsbD j.val = false) =
              Finset.univ \ (Finset.univ.filter fun j : Fin 8 => (idxByte j).getLsbD j.val) := by
          ext j
          simp
        rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have htrue :
            (Finset.univ.filter fun j : Fin 8 => (idxByte j).getLsbD j.val).card = 4 := hcard4
        omega
      · exact hcard4
    have hsum_v :
        (∑ j : Fin 8, if (some v : Option Bool) = some ((idxByte j).getLsbD j.val) then
          (1 : ℝ≥0∞) else 0) = 4 := by
      simp only [Option.some.injEq, eq_comm (a := v), Finset.sum_boole]
      exact_mod_cast hcard_v
    simp only [outVal, Option.isSome_some, reduceCtorEq, ↓reduceIte, zero_add, hsum_v]
    have hcalc : (256 : ℝ≥0∞)⁻¹ * (4 + 247 * (2 : ℝ≥0∞)⁻¹) = (255 : ℝ≥0∞) / 512 := by
      have h4 : (4 : ℝ≥0∞) = 8 * (2 : ℝ≥0∞)⁻¹ := by
        rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      rw [h4, ← add_mul, show (8 : ℝ≥0∞) + 247 = 255 by norm_num, div_eq_mul_inv,
        show (512 : ℝ≥0∞) = 256 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      ring
    exact le_of_eq hcalc

/-- Soundness of the active MITM offline dictionary attack against the Enhanced Passkey Entry
protocol: the true reused passkey `r` ALWAYS survives across arbitrarily many sessions. -/
theorem mitmEnhanced_true_passkey_survives {k : ℕ} (blk : Fin 32) (m : PosByte)
    (F : Fin k → Passkey → Hash256) (r : Passkey) :
    r ∈ multiSessionFilter (mitmEnhancedObs blk m) F
      (fun s => mitmEnhancedObs blk m (F s r)) :=
  true_mem_multiSessionFilter (mitmEnhancedObs blk m) F r

/-- General multi-session active MITM recovery bound against the Enhanced Passkey Entry protocol:
under `k` independent sessions with fresh `DHKey_A` and balanced attacker mask `(blk, m)`,
failing to uniquely recover the true reused 6-digit passkey `r` has probability at most
`999999 * (255 / 512)^k`. -/
theorem mitmEnhanced_failure_prob_le {k : ℕ} (blk : Fin 32) (m : PosByte)
    (hbal : IsBalancedMitmMask blk m) (r : Passkey) :
    eventProb (uniformOfFintype (Fin k → Passkey → Hash256))
      (fun F => multiSessionFilter (mitmEnhancedObs blk m) F
        (fun s => mitmEnhancedObs blk m (F s r)) ≠ {r}) ≤
      (999999 : ℝ≥0∞) * ((255 : ℝ≥0∞) / 512) ^ k := by
  have h := prob_multiSessionFilter_ne_singleton_le (α := Passkey) (k := k)
    (mitmEnhancedObs blk m) r (p := (255 : ℝ≥0∞) / 512)
    (mitmEnhancedObs_uniform_apply_le blk m hbal)
  simpa using h

private theorem bound_999999_255_div_512_pow_24 :
    (999999 : ℝ≥0∞) * ((255 : ℝ≥0∞) / 512) ^ 24 < (1 : ℝ≥0∞) / 16 := by
  have hle : ((255 : ℝ≥0∞) / 512) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hhalf : (2 : ℝ≥0∞)⁻¹ = (256 : ℝ≥0∞) / 512 := by
      rw [div_eq_mul_inv, show (512 : ℝ≥0∞) = 256 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [hhalf]
    exact ENNReal.div_le_div_right (by norm_num) _
  have hpow_le : ((255 : ℝ≥0∞) / 512) ^ 24 ≤ ((2 : ℝ≥0∞)⁻¹) ^ 24 :=
    pow_le_pow_left' hle 24
  have hmul_le : (999999 : ℝ≥0∞) * ((255 : ℝ≥0∞) / 512) ^ 24 ≤
      (999999 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ 24 := by
    gcongr
  refine lt_of_le_of_lt hmul_le ?_
  have hpow24 : ((2 : ℝ≥0∞)⁻¹) ^ 24 = (16777216 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.inv_pow]
    norm_num
  have hrhs : (1 : ℝ≥0∞) / 16 = (1048576 : ℝ≥0∞) * (16777216 : ℝ≥0∞)⁻¹ := by
    rw [div_eq_mul_inv, one_mul, show (16777216 : ℝ≥0∞) = 1048576 * 16 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [hpow24, hrhs, mul_comm (999999 : ℝ≥0∞), mul_comm (1048576 : ℝ≥0∞)]
  exact ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) (by norm_num)

/-- Refutation 3a (Case 2, refuting §8 `main.tex:268` and §9 `main.tex:280-284`): against the
literal Enhanced Passkey Entry protocol (`blk = 0`, mask `0x0C#8`), an active MITM sharing
`DHKey_A` with Device A uniquely recovers the reused 6-digit passkey in 24 sessions with failure
probability `< 1 / 16` (success probability `> 15 / 16`). -/
theorem mitmEnhanced_literal_breaks_in_24_sessions (r : Passkey) :
    eventProb (uniformOfFintype (Fin 24 → Passkey → Hash256))
      (fun F => multiSessionFilter (mitmEnhancedObs ⟨0, by decide⟩ 0x0C#8) F
        (fun s => mitmEnhancedObs ⟨0, by decide⟩ 0x0C#8 (F s r)) ≠ {r}) <
      (1 : ℝ≥0∞) / 16 :=
  lt_of_le_of_lt
    (mitmEnhanced_failure_prob_le ⟨0, by decide⟩ 0x0C#8 isBalancedMitmMask_literal r)
    bound_999999_255_div_512_pow_24

/-- Refutation 3b (structural persistence): EVEN AFTER repairing BOTH the two-time pad (giving
Device A and Device B disjoint pad bytes `2*i` and `2*i + 1`) AND omitting plaintext `n'_b`,
the exact same active MITM attack (`blk = 1`, mask `0x04#8`) STILL recovers the reused 6-digit
passkey in 24 sessions with failure probability `< 1 / 16`. -/
theorem mitmEnhanced_repaired_still_breaks_in_24_sessions (r : Passkey) :
    eventProb (uniformOfFintype (Fin 24 → Passkey → Hash256))
      (fun F => multiSessionFilter (mitmEnhancedObs ⟨1, by decide⟩ 0x04#8) F
        (fun s => mitmEnhancedObs ⟨1, by decide⟩ 0x04#8 (F s r)) ≠ {r}) <
      (1 : ℝ≥0∞) / 16 :=
  lt_of_le_of_lt
    (mitmEnhanced_failure_prob_le ⟨1, by decide⟩ 0x04#8 isBalancedMitmMask_repaired r)
    bound_999999_255_div_512_pow_24

/-! ### Single-Device Phase-2 Online Guessing Comparison (`2^-10` vs `10^-6` vs `2^-20`) -/

/-- Because the Enhanced protocol runs only 10 rounds (verifying 10 bits at a single victim device
rather than 20), an online attacker blindly guessing the 10 verified bits against one victim
device passes Phase 2 with probability `2^-10 = 1/1024`, strictly larger than both the Bluetooth
v5.2 `10^-6` target and the 20-round Original protocol's `2^-20 = 1/1048576`. -/
theorem enhanced_single_device_blind_guess_prob (g10 : BitVec 10) (gPass : Passkey)
    (g20 : BitVec 20) :
    (uniformOfFintype (BitVec 10)) g10 = (1024 : ℝ≥0∞)⁻¹ ∧
      (uniformOfFintype (BitVec 20)) g20 < (uniformOfFintype Passkey) gPass ∧
      (uniformOfFintype Passkey) gPass < (uniformOfFintype (BitVec 10)) g10 := by
  have hcard10 : Fintype.card (BitVec 10) = 1024 := by
    have e : BitVec 10 ≃ Fin 1024 :=
      { toFun := fun b => ⟨b.toNat, b.isLt⟩
        invFun := fun i => BitVec.ofNat 10 i.val
        left_inv := fun b => by simp
        right_inv := fun i => Fin.ext (by simp) }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcard20 : Fintype.card (BitVec 20) = 1048576 := by
    have e : BitVec 20 ≃ Fin 1048576 :=
      { toFun := fun b => ⟨b.toNat, b.isLt⟩
        invFun := fun i => BitVec.ofNat 20 i.val
        left_inv := fun b => by simp
        right_inv := fun i => Fin.ext (by simp) }
    rw [Fintype.card_congr e, Fintype.card_fin]
  simp only [uniformOfFintype_apply, hcard10, hcard20, Fintype.card_fin, Nat.cast_ofNat]
  refine ⟨trivial, ?_, ?_⟩
  · exact ENNReal.inv_strictAnti (by norm_num)
  · exact ENNReal.inv_strictAnti (by norm_num)

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Concrete bit-separating commitment function `f1Witness` (embeds the bit in bit 0 and the
nonce in bits 1..127 of the commitment, giving a collision-free bit-binding witness). -/
def f1Witness (_pkA _pkB : BitVec 256) (n : Nonce) (b : Bool) : Commitment :=
  (n <<< 1) ||| (if b then 1#128 else 0#128)

/-- Bit 0 of `f1Witness pkA pkB n b` equals the committed bit `b`. -/
theorem f1Witness_getLsbD_zero (pkA pkB : BitVec 256) (n : Nonce) (b : Bool) :
    (f1Witness pkA pkB n b).getLsbD 0 = b := by
  cases b <;> simp [f1Witness]

/-- Unconditional non-degenerate joint-hypothesis witness inhabiting all protocol models,
FIPS 198-1 `hmacF2` (`Cslib.Crypto.HMAC.hmacSHA256`), bit-separating `f1Witness`, distinct
non-trivial 6-digit passkeys (`123456 ≠ 654321`), and the paper's own `n' = 20` position example
(`main.tex:265`). -/
theorem nonvacuity_all_protocols_and_hmacF2 :
    let pkA : BitVec 256 := 0x1111#256
    let pkB : BitVec 256 := 0x2222#256
    let r₁ : Passkey := ⟨123456, by decide⟩
    let r₂ : Passkey := ⟨654321, by decide⟩
    let dhKey : List Byte := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
    let posA : Fin 10 → ValidPos := fun _ => ⟨20#8, by decide⟩
    let posB : Fin 10 → ValidPos := fun _ => ⟨42#8, by decide⟩
    let n20A : Fin 20 → Nonce := fun i => BitVec.ofNat 128 (i.val + 1)
    let n20B : Fin 20 → Nonce := fun i => BitVec.ofNat 128 (i.val + 100)
    let n10A : Fin 10 → Nonce := fun i => BitVec.ofNat 128 (i.val + 1)
    let n10B : Fin 10 → Nonce := fun i => BitVec.ofNat 128 (i.val + 100)
    r₁ ≠ r₂ ∧
      (sspCommitScheme f1Witness pkA pkB).PerfectlyBinding ∧
      originalSessionAccepts f1Witness pkA pkB r₁ r₁
        (originalHonestRound f1Witness pkA pkB r₁ r₁ n20A n20B) ∧
      passiveRecoverPasskey f1Witness pkA pkB
        (originalHonestRound f1Witness pkA pkB r₁ r₁ n20A n20B) = some r₁ ∧
      enhancedSessionAccepts f1Witness pkA pkB (hmacF2 dhKey r₁) (hmacF2 dhKey r₁) posA posB
        (fun i => enhancedHonestRound f1Witness pkA pkB (hmacF2 dhKey r₁) (hmacF2 dhKey r₁)
          posA posB n10A n10B i
          (by rw [enhancedUnmask_enhancedMask]; exact (posB i).property)
          (by rw [enhancedUnmask_enhancedMask]; exact (posA i).property)) ∧
      dist (literalTwoTimePadScheme.ciphertextDist (20#8, 42#8))
        (literalTwoTimePadScheme.ciphertextDist (20#8, 43#8)) = 1 := by
  have hbit0 : ∀ (pkA pkB : BitVec 256) (n : Nonce) (b : Bool),
      (f1Witness pkA pkB n b).getLsbD 0 = b := by
    intro pkA pkB n b
    cases b <;> simp [f1Witness]
  have hcoll : ∀ (pkA pkB : BitVec 256) (n₁ n₂ : Nonce) (b₁ b₂ : Bool),
      f1Witness pkA pkB n₁ b₁ = f1Witness pkA pkB n₂ b₂ → b₁ = b₂ := by
    intro pkA pkB n₁ n₂ b₁ b₂ heq
    have := congrArg (fun c : Commitment => c.getLsbD 0) heq
    simpa only [hbit0] using this
  have hsep : ∀ (pkA pkB : BitVec 256) (n : Nonce),
      f1Witness pkA pkB n false ≠ f1Witness pkA pkB n true := by
    intro pkA pkB n h
    exact Bool.false_ne_true (hcoll pkA pkB n n false true h)
  refine ⟨by decide, sspCommitScheme_perfectlyBinding f1Witness _ _ (hcoll _ _),
    originalSessionAccepts_honest f1Witness _ _ _ _ rfl _ _,
    passiveRecoverPasskey_honest_eq f1Witness _ _ _ _ _ _ (fun _ => hsep _ _ _),
    enhancedSessionAccepts_honest f1Witness hmacF2 _ _ _ _ rfl _ _ rfl _ _ _ _,
    literalTwoTimePad_dist_eq_one (20#8, 42#8) (20#8, 43#8) (by decide)⟩

end Papers.arxiv_2101_09381
