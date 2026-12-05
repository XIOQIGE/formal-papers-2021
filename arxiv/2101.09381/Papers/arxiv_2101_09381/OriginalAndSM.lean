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

public import Papers.arxiv_2101_09381.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

/-!
# Original Bluetooth SSP Passkey Entry and Sun–Mu Protocol Analysis

Formalizes Sections 2.1, 5.2, 6, 7, and 7.1 (Algorithm 1) of `arXiv:2101.09381` (*An Enhanced
Passkey Entry Protocol for Secure Simple Pairing in Bluetooth* by Sai Swaroop Madugula and
Ruizhong Wei).

## Main definitions

- `Papers.«arxiv-2101.09381».passiveRecoverBit`, `passiveRecoverPasskey`: §6 passive eavesdropper
  against the Original Bluetooth v5.2 Passkey Entry protocol (`main.tex:175`).
- `Papers.«arxiv-2101.09381».smHashPrefix`, `smInitialFilter`, `smConsecutiveStep`,
  `smAlgorithm1`: Algorithm 1 (`\label{alg1}`, `main.tex:206-240`) offline brute-force dictionary
  attack against the Sun–Mu (SM) protocol.
- `Papers.«arxiv-2101.09381».smLiteralLine232Step`: literal transcription of the loop-index
  assignment in `main.tex:232` used for the formalization-note counterexample.

## Main results

- `Papers.«arxiv-2101.09381».passkey_uniform_guess_prob`: blind guessing probability `10^-6`
  for a 6-digit passkey (§2.1 `main.tex:65`).
- `Papers.«arxiv-2101.09381».originalSessionAccepts_honest`: completeness of the Original
  20-round SSP Passkey Entry protocol (§5.2 `main.tex:153`).
- `Papers.«arxiv-2101.09381».passiveRecoverPasskey_honest_eq` and
  `original_reused_passkey_mitm_accepts`: exact passkey recovery by a passive eavesdropper and
  subsequent MITM impersonation under passkey reuse (§6 `main.tex:175-177`).
- `Papers.«arxiv-2101.09381».smSessionAccepts_honest`: completeness of the Sun–Mu (SM) protocol
  (§7 `main.tex:188-199`).
- `Papers.«arxiv-2101.09381».true_passkey_mem_smAlgorithm1`, `smConsecutiveStep_sublist`,
  `sm_unique_recovery_failure_prob_le`, and `sm_unique_recovery_eight_bits_three_sessions`:
  soundness, monotonicity, exact random-oracle recovery bound, and concrete 3-session (`n = 8`)
  recovery guarantee for Algorithm 1 (§7.1 `main.tex:201-242`).
- `Papers.«arxiv-2101.09381».smLiteralLine232Step_drops_true_passkey`: compiling counterexample
  showing the literal `newlist[newcount] = i` assignment in `main.tex:232` drops the true passkey.
-/

public section

namespace Papers.arxiv_2101_09381

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### §2.1 Single-Guess Passkey Probability -/

/-- A single uniform brute-force guess of a 6-digit passkey succeeds with exact probability
`10^-6 = 0.000001` (§2.1 `main.tex:65`). -/
theorem passkey_uniform_guess_prob (g : Passkey) :
    (uniformOfFintype Passkey) g = (1000000 : ℝ≥0∞)⁻¹ := by
  simp [uniformOfFintype_apply]

/-- Real-valued version of `passkey_uniform_guess_prob`: `0.000001 = 1 / 1000000`. -/
theorem passkey_uniform_guess_prob_toReal (g : Passkey) :
    ((uniformOfFintype Passkey) g).toReal = (1 : ℝ) / 1000000 := by
  rw [passkey_uniform_guess_prob, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-! ### §5.2 Original Bluetooth SSP Passkey Entry Completeness -/

/-- When devices A and B enter the same 6-digit passkey (`rA = rB`), all 20 rounds of the
Original Bluetooth v5.2 Passkey Entry protocol pass mutual verification (§5.2 `main.tex:153`). -/
theorem originalSessionAccepts_honest {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (rA rB : Passkey) (hr : rA = rB) (nA nB : Fin 20 → Nonce) :
    originalSessionAccepts f1 pkA pkB rA rB
      (originalHonestRound f1 pkA pkB rA rB nA nB) := by
  subst hr
  rw [originalSessionAccepts_iff]
  intro i
  constructor
  · rw [originalVerifyB_iff]
    simp
  · rw [originalVerifyA_iff]
    simp

/-! ### §6 Passive Eavesdropping Attack on Original Passkey Entry -/

/-- Passive eavesdropper's single-round bit recovery: compare `C_{ai}` against
`f1(PK_{ax}, PK_{bx}, N_{ai}, 1)` (§6 `main.tex:175`). -/
def passiveRecoverBit {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (msg : OriginalRoundMsg) : Bool :=
  decide (f1 pkA pkB msg.nA true = msg.cA)

/-- Characterization of `passiveRecoverBit`. -/
theorem passiveRecoverBit_eq {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (msg : OriginalRoundMsg) :
    passiveRecoverBit f1 pkA pkB msg = decide (f1 pkA pkB msg.nA true = msg.cA) := by
  rfl

/-- Reassemble a 20-bit natural number from its 20 LSB bits. -/
def bitsToNat20 (bs : Fin 20 → Bool) : ℕ :=
  ∑ i : Fin 20, if bs i then 2 ^ i.val else 0

/-- Formula for `bitsToNat20`. -/
theorem bitsToNat20_eq (bs : Fin 20 → Bool) :
    bitsToNat20 bs = ∑ i : Fin 20, if bs i then 2 ^ i.val else 0 := by
  rfl

private theorem bitsToNat20_eq_of_testBit (n : ℕ) (hn : n < 2 ^ 20) :
    bitsToNat20 (fun i : Fin 20 => n.testBit i.val) = n := by
  have haux : ∀ k ≤ 20,
      (∑ i ∈ Finset.univ.filter fun i : Fin 20 => i.val < k,
        if n.testBit i.val then 2 ^ i.val else 0) = n % 2 ^ k := by
    intro k hk
    induction k with
    | zero => simp [Nat.mod_one]
    | succ m ih =>
      have hsplit :
          (Finset.univ.filter fun i : Fin 20 => i.val < m + 1) =
            insert ⟨m, hk⟩ (Finset.univ.filter fun i : Fin 20 => i.val < m) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem :
          (⟨m, hk⟩ : Fin 20) ∉ Finset.univ.filter (fun i : Fin 20 => i.val < m) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hk)]
      have hmod_step :
          n % 2 ^ (m + 1) = (if n.testBit m then 2 ^ m else 0) + n % 2 ^ m := by
        have htb : n.testBit m = decide ((n / 2 ^ m) % 2 = 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
        have h2 : n % 2 ^ (m + 1) = ((n / 2 ^ m) % 2) * 2 ^ m + n % 2 ^ m := by
          rw [Nat.pow_succ, Nat.mod_mul]
          ring
        rw [h2, htb]
        rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ m) with h0 | h1
        · simp [h0]
        · simp [h1]
      exact hmod_step.symm
  have h20 := haux 20 (le_refl 20)
  have hfilt : (Finset.univ.filter fun i : Fin 20 => i.val < 20) = Finset.univ := by
    ext i
    simp
  rw [bitsToNat20, ← hfilt, h20, Nat.mod_eq_of_lt hn]

/-- Reassembling the 20 bits of a passkey recovers its exact numeric value. -/
theorem bitsToNat20_passkey_bits (r : Passkey) :
    bitsToNat20 (fun i : Fin 20 => r.bit i) = r.val := by
  have hfn : (fun i : Fin 20 => r.bit i) = (fun i : Fin 20 => r.val.testBit i.val) := by
    funext i
    rw [Passkey.bit_eq_getLsbD, BitVec.getLsbD, Passkey.toBitVec_toNat]
  rw [hfn]
  exact bitsToNat20_eq_of_testBit r.val (lt_trans r.isLt (by norm_num))

/-- Passive eavesdropper's full 20-round passkey recovery procedure (§6 `main.tex:175`).
Returns `some r` when the recovered 20-bit integer is a valid 6-digit passkey (`< 10^6`). -/
def passiveRecoverPasskey {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (rounds : Fin 20 → OriginalRoundMsg) : Option Passkey :=
  let v := bitsToNat20 (fun i => passiveRecoverBit f1 pkA pkB (rounds i))
  if h : v < 1000000 then some ⟨v, h⟩ else none

/-- Characterization of `passiveRecoverPasskey`. -/
theorem passiveRecoverPasskey_eq_none_of_ge {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (rounds : Fin 20 → OriginalRoundMsg)
    (hge : 1000000 ≤ bitsToNat20 (fun i => passiveRecoverBit f1 pkA pkB (rounds i))) :
    passiveRecoverPasskey f1 pkA pkB rounds = none := by
  have hlt : ¬ bitsToNat20 (fun i => passiveRecoverBit f1 pkA pkB (rounds i)) < 1000000 := by
    omega
  simp [passiveRecoverPasskey, hlt]

/-- Under bit-separation of `f1` in round `i`, `passiveRecoverBit` recovers `rA.bit i` exactly
(§6 `main.tex:175`). -/
theorem passiveRecoverBit_honest_eq {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (rA rB : Passkey) (nA nB : Fin 20 → Nonce) (i : Fin 20)
    (hsep : f1 pkA pkB (nA i) false ≠ f1 pkA pkB (nA i) true) :
    passiveRecoverBit f1 pkA pkB (originalHonestRound f1 pkA pkB rA rB nA nB i) =
      rA.bit i := by
  simp only [passiveRecoverBit, originalHonestRound_cA, originalHonestRound_nA]
  cases hb : rA.bit i
  · simp [hsep.symm]
  · simp

/-- Full §6 passive eavesdropping attack theorem (`main.tex:175`): from a captured honest 20-round
transcript whose nonces separate bits `0` and `1` under `f1`, a passive eavesdropper
deterministically recovers the exact 6-digit passkey `rA`. -/
theorem passiveRecoverPasskey_honest_eq {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (rA rB : Passkey) (nA nB : Fin 20 → Nonce)
    (hsep : ∀ i : Fin 20, f1 pkA pkB (nA i) false ≠ f1 pkA pkB (nA i) true) :
    passiveRecoverPasskey f1 pkA pkB (originalHonestRound f1 pkA pkB rA rB nA nB) =
      some rA := by
  have hbits :
      (fun i : Fin 20 =>
        passiveRecoverBit f1 pkA pkB (originalHonestRound f1 pkA pkB rA rB nA nB i)) =
      (fun i : Fin 20 => rA.bit i) :=
    funext fun i => passiveRecoverBit_honest_eq f1 pkA pkB rA rB nA nB i (hsep i)
  simp only [passiveRecoverPasskey, hbits, bitsToNat20_passkey_bits, rA.isLt, dite_true, Fin.eta]

/-- Consequence under passkey reuse (§6 `main.tex:176-177`): using the passively recovered passkey
`rRec = rA`, an active MITM attacker passes all 20 verification rounds in any subsequent session
with fresh public keys `(pkA', pkM')` and nonces `(nA', nM')` that reuses `rA`. -/
theorem original_reused_passkey_mitm_accepts {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB pkA' pkM' : PK)
    (rA rB : Passkey) (nA nB nA' nM' : Fin 20 → Nonce)
    (hsep : ∀ i : Fin 20, f1 pkA pkB (nA i) false ≠ f1 pkA pkB (nA i) true) :
    ∃ rRec : Passkey,
      passiveRecoverPasskey f1 pkA pkB (originalHonestRound f1 pkA pkB rA rB nA nB) =
          some rRec ∧
        originalSessionAccepts f1 pkA' pkM' rA rRec
          (originalHonestRound f1 pkA' pkM' rA rRec nA' nM') := by
  refine ⟨rA, passiveRecoverPasskey_honest_eq f1 pkA pkB rA rB nA nB hsep, ?_⟩
  exact originalSessionAccepts_honest f1 pkA' pkM' rA rA rfl nA' nM'

/-! ### §7 Sun–Mu (SM) Protocol Completeness -/

/-- When devices A and B share `DHkey` and passkey `rA = rB`, the Sun–Mu (SM) protocol derives
identical `r^*_a = r^*_b` and accepts all 20 rounds (§7 `main.tex:188-199`). -/
theorem smSessionAccepts_honest {PK DHKey : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment)
    (f2SM : DHKey → Nonce → Nonce → Passkey → Hash256)
    (pkA pkB : PK) (dhKeyA dhKeyB : DHKey) (hdh : dhKeyA = dhKeyB)
    (nA0 nB0 : Nonce) (rA rB : Passkey) (hr : rA = rB) (nA nB : Fin 20 → Nonce) :
    smSessionAccepts f1 f2SM pkA pkB dhKeyA dhKeyB nA0 nB0 rA rB
      (originalHonestRound f1 pkA pkB
        (smDerivedPasskey f2SM dhKeyA nA0 nB0 rA)
        (smDerivedPasskey f2SM dhKeyB nA0 nB0 rB) nA nB) := by
  subst hdh hr
  rw [smSessionAccepts_iff]
  exact originalSessionAccepts_honest f1 pkA pkB _ _ rfl nA nB

/-! ### §7.1 Algorithm 1: Brute-Force Attack on Sun–Mu (SM) Protocol -/

/-- Extract the `n` most significant bits of a 256-bit hash (`n ≤ 256`), matching lines 7 and 22
of Algorithm 1 (`main.tex:215,230`). -/
def smHashPrefix (n : ℕ) (h : Hash256) : BitVec n :=
  h.extractLsb' (256 - n) n

/-- Split a 256-bit hash into its low `256 - n` bits and high `n` bits. -/
private def splitHighLowEquiv (n : ℕ) (hn : n ≤ 256) :
    Hash256 ≃ BitVec (256 - n) × BitVec n where
  toFun h := (h.extractLsb' 0 (256 - n), h.extractLsb' (256 - n) n)
  invFun p := BitVec.ofNat 256 (p.1.toNat + p.2.toNat * 2 ^ (256 - n))
  left_inv h := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hlt :
        (h.extractLsb' 0 (256 - n)).toNat +
          (h.extractLsb' (256 - n) n).toNat * 2 ^ (256 - n) < 2 ^ 256 := by
      have h1 := (h.extractLsb' 0 (256 - n)).isLt
      have h2 := (h.extractLsb' (256 - n) n).isLt
      have hpow : 2 ^ (256 - n) * 2 ^ n = 2 ^ 256 := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hn]
      have hmul : (h.extractLsb' (256 - n) n).toNat * 2 ^ (256 - n) ≤
          (2 ^ n - 1) * 2 ^ (256 - n) :=
        Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt h2)
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hmul' : (2 ^ n - 1) * 2 ^ (256 - n) + 2 ^ (256 - n) = 2 ^ 256 := by
        calc
          (2 ^ n - 1) * 2 ^ (256 - n) + 2 ^ (256 - n)
            = (2 ^ n - 1 + 1) * 2 ^ (256 - n) := by ring
          _ = 2 ^ n * 2 ^ (256 - n) := by rw [Nat.sub_add_cancel hpos]
          _ = 2 ^ 256 := by rw [mul_comm]; exact hpow
      omega
    rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    by_cases hkn : k < 256 - n
    · have htb :
          ((h.extractLsb' 0 (256 - n)).toNat +
            (h.extractLsb' (256 - n) n).toNat * 2 ^ (256 - n)).testBit k =
          (h.extractLsb' 0 (256 - n)).toNat.testBit k := by
        have hmod :
            ((h.extractLsb' 0 (256 - n)).toNat +
              (h.extractLsb' (256 - n) n).toNat * 2 ^ (256 - n)) % 2 ^ (256 - n) =
            (h.extractLsb' 0 (256 - n)).toNat := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (h.extractLsb' 0 (256 - n)).isLt]
        conv_rhs => rw [← hmod]
        rw [Nat.testBit_mod_two_pow, decide_eq_true hkn, Bool.true_and]
      rw [htb, ← BitVec.getLsbD]
      simp [hkn]
    · have hkge : 256 - n ≤ k := Nat.le_of_not_lt hkn
      have hsplit : k = (k - (256 - n)) + (256 - n) := by omega
      conv_lhs => rw [hsplit]
      rw [Nat.testBit_add]
      have hdiv :
          ((h.extractLsb' 0 (256 - n)).toNat +
            (h.extractLsb' (256 - n) n).toNat * 2 ^ (256 - n)) / 2 ^ (256 - n) =
          (h.extractLsb' (256 - n) n).toNat := by
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (h.extractLsb' 0 (256 - n)).isLt, zero_add]
      rw [hdiv, ← BitVec.getLsbD]
      have hklt : k - (256 - n) < n := by omega
      simp [hklt]
      congr 1
      omega
  right_inv p := by
    have hlt : p.1.toNat + p.2.toNat * 2 ^ (256 - n) < 2 ^ 256 := by
      have h1 := p.1.isLt
      have h2 := p.2.isLt
      have hpow : 2 ^ (256 - n) * 2 ^ n = 2 ^ 256 := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hn]
      have hmul : p.2.toNat * 2 ^ (256 - n) ≤ (2 ^ n - 1) * 2 ^ (256 - n) :=
        Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt h2)
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hmul' : (2 ^ n - 1) * 2 ^ (256 - n) + 2 ^ (256 - n) = 2 ^ 256 := by
        calc
          (2 ^ n - 1) * 2 ^ (256 - n) + 2 ^ (256 - n)
            = (2 ^ n - 1 + 1) * 2 ^ (256 - n) := by ring
          _ = 2 ^ n * 2 ^ (256 - n) := by rw [Nat.sub_add_cancel hpos]
          _ = 2 ^ 256 := by rw [mul_comm]; exact hpow
      omega
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_extractLsb', zero_add, hk, decide_true, Bool.true_and]
      rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hmod :
          (p.1.toNat + p.2.toNat * 2 ^ (256 - n)) % 2 ^ (256 - n) = p.1.toNat := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
      conv_rhs => rw [BitVec.getLsbD, ← hmod]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
      rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        show (256 - n) + k = k + (256 - n) by omega, Nat.testBit_add]
      have hdiv :
          (p.1.toNat + p.2.toNat * 2 ^ (256 - n)) / 2 ^ (256 - n) = p.2.toNat := by
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt p.1.isLt, zero_add]
      rw [hdiv, ← BitVec.getLsbD]

/-- The `n`-bit MSB prefix of a uniform 256-bit hash is uniformly distributed on `BitVec n`. -/
theorem smHashPrefix_map_uniform (n : ℕ) (hn : n ≤ 256) :
    (uniformOfFintype Hash256).map (smHashPrefix n) = uniformOfFintype (BitVec n) := by
  have hcomp : smHashPrefix n = Prod.snd ∘ (splitHighLowEquiv n hn) := by
    funext h
    rfl
  rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv, ← uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  rw [show (fun _ : BitVec (256 - n) =>
      PMF.map (fun b : BitVec n => b) (uniformOfFintype (BitVec n))) =
      fun _ => uniformOfFintype (BitVec n) by funext _; exact PMF.map_id _]
  exact PMF.bind_const _ _

/-- Exact cardinality of `BitVec n` as a `Fintype`. -/
private theorem card_bitVec (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  have e : BitVec n ≃ Fin (2 ^ n) :=
    { toFun := fun b => ⟨b.toNat, b.isLt⟩
      invFun := fun i => BitVec.ofNat n i.val
      left_inv := fun b => by simp
      right_inv := fun i => by
        apply Fin.ext
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt i.isLt }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Exact single-session prefix collision probability for a uniform 256-bit hash: `2^-n`. -/
theorem smHashPrefix_uniform_apply (n : ℕ) (hn : n ≤ 256) (y : BitVec n) :
    ((uniformOfFintype Hash256).map (smHashPrefix n)) y = (2 ^ n : ℝ≥0∞)⁻¹ := by
  rw [smHashPrefix_map_uniform n hn, uniformOfFintype_apply, card_bitVec]
  norm_cast

/-- Algorithm 1 first-session filter (`main.tex:209-221`): scans all `10^6` 6-digit passkeys and
retains those whose `n`-bit hash prefix matches the observed `target`. -/
def smInitialFilter {DHKey : Type*}
    (f2SM : DHKey → Nonce → Nonce → Passkey → Hash256)
    (dhKey : DHKey) (nA0 nB0 : Nonce) (n : ℕ) (target : BitVec n) : List Passkey :=
  (List.finRange 1000000).filter fun r =>
    decide (smHashPrefix n (f2SM dhKey nA0 nB0 r) = target)

/-- Algorithm 1 `consecutivebrute` procedure (corrected from `main.tex:232` to store `newlist[i]`
rather than loop index `i`): filters the current candidate list against a new SSP session. -/
def smConsecutiveStep {DHKey : Type*}
    (f2SM : DHKey → Nonce → Nonce → Passkey → Hash256)
    (dhKey : DHKey) (nA0 nB0 : Nonce) (n : ℕ) (target : BitVec n)
    (cands : List Passkey) : List Passkey :=
  cands.filter fun r => decide (smHashPrefix n (f2SM dhKey nA0 nB0 r) = target)

/-- Full iterated Algorithm 1 (`\label{alg1}`, `main.tex:206-240`) across a list of captured MITM
sessions `(DHkey, N_{a0}, N_{b0}, target)`. -/
def smAlgorithm1 {DHKey : Type*}
    (f2SM : DHKey → Nonce → Nonce → Passkey → Hash256)
    (n : ℕ) (sessions : List (DHKey × Nonce × Nonce × BitVec n)) : List Passkey :=
  sessions.foldl
    (fun cands s => smConsecutiveStep f2SM s.1 s.2.1 s.2.2.1 n s.2.2.2 cands)
    (List.finRange 1000000)

/-- Each consecutive session of Algorithm 1 produces a sublist of the previous candidate list. -/
theorem smConsecutiveStep_sublist {DHKey : Type*}
    (f2SM : DHKey → Nonce → Nonce → Passkey → Hash256)
    (dhKey : DHKey) (nA0 nB0 : Nonce) (n : ℕ) (target : BitVec n)
    (cands : List Passkey) :
    (smConsecutiveStep f2SM dhKey nA0 nB0 n target cands).Sublist cands :=
  List.filter_sublist

/-- Exact membership characterization for Algorithm 1 across an arbitrary list of sessions. -/
theorem mem_smAlgorithm1_iff {DHKey : Type*}
    (f2SM : DHKey → Nonce → Nonce → Passkey → Hash256)
    (n : ℕ) (sessions : List (DHKey × Nonce × Nonce × BitVec n)) (r : Passkey) :
    r ∈ smAlgorithm1 f2SM n sessions ↔
      ∀ s ∈ sessions, smHashPrefix n (f2SM s.1 s.2.1 s.2.2.1 r) = s.2.2.2 := by
  have hfold : ∀ (init : List Passkey) (ss : List (DHKey × Nonce × Nonce × BitVec n)),
      r ∈ ss.foldl
        (fun cands s => smConsecutiveStep f2SM s.1 s.2.1 s.2.2.1 n s.2.2.2 cands) init ↔
        r ∈ init ∧ ∀ s ∈ ss, smHashPrefix n (f2SM s.1 s.2.1 s.2.2.1 r) = s.2.2.2 := by
    intro init ss
    induction ss generalizing init with
    | nil => simp
    | cons s rest ih =>
      rw [List.foldl_cons, ih]
      simp only [smConsecutiveStep, List.mem_filter, decide_eq_true_eq, List.mem_cons,
        forall_eq_or_imp]
      tauto
  rw [smAlgorithm1, hfold]
  simp [List.mem_finRange]

/-- Soundness of Algorithm 1 (§7.1 `main.tex:202`): the true reused passkey `r` is ALWAYS
retained in the candidate list across arbitrarily many MITM sessions. -/
theorem true_passkey_mem_smAlgorithm1 {DHKey : Type*}
    (f2SM : DHKey → Nonce → Nonce → Passkey → Hash256)
    (n : ℕ) (r : Passkey) (sessions : List (DHKey × Nonce × Nonce)) :
    r ∈ smAlgorithm1 f2SM n
      (sessions.map fun s => (s.1, s.2.1, s.2.2, smHashPrefix n (f2SM s.1 s.2.1 s.2.2 r))) := by
  rw [mem_smAlgorithm1_iff]
  intro s hs
  rw [List.mem_map] at hs
  rcases hs with ⟨⟨dh, na0, nb0⟩, _, rfl⟩
  rfl

/-- Bridge from Algorithm 1 (`smAlgorithm1`) on `k` indexed sessions to `multiSessionFilter`. -/
theorem smAlgorithm1_toFinset_eq_multiSessionFilter {DHKey : Type*}
    (f2SM : DHKey → Nonce → Nonce → Passkey → Hash256)
    {k : ℕ} (n : ℕ) (dhKeys : Fin k → DHKey) (nA0s nB0s : Fin k → Nonce)
    (targets : Fin k → BitVec n) :
    (smAlgorithm1 f2SM n
      (List.ofFn fun s : Fin k => (dhKeys s, nA0s s, nB0s s, targets s))).toFinset =
    multiSessionFilter (smHashPrefix n)
      (fun s c => f2SM (dhKeys s) (nA0s s) (nB0s s) c) targets := by
  ext c
  simp only [List.mem_toFinset, mem_smAlgorithm1_iff, mem_multiSessionFilter_iff, List.mem_ofFn]
  constructor
  · intro h s
    exact h _ ⟨s, rfl⟩
  · rintro h _ ⟨s, rfl⟩
    exact h s

/-- Exact wrong-candidate survival bound for Algorithm 1 across `k` independent uniform sessions
observing `n` bits per session: each wrong passkey `c ≠ r` survives with probability at most
`2^(-k * n)`. -/
theorem sm_wrong_candidate_survival_prob_le {k : ℕ} (n : ℕ) (hn : n ≤ 256)
    (r c : Passkey) (hcr : c ≠ r) :
    eventProb (uniformOfFintype (Fin k → Passkey → Hash256))
      (fun F => c ∈ multiSessionFilter (smHashPrefix n) F
        (fun s => smHashPrefix n (F s r))) ≤
      ((2 ^ n : ℝ≥0∞)⁻¹) ^ k := by
  refine prob_wrong_candidate_survives_le (smHashPrefix n) r c hcr fun y => ?_
  rw [smHashPrefix_uniform_apply n hn y]

/-- Unique-recovery failure bound for Algorithm 1 across `k` independent uniform sessions
observing `n` bits per session (§7.1 `main.tex:202,242`):
`Pr[survivors ≠ {r}] ≤ 999999 * (2^-n)^k`. -/
theorem sm_unique_recovery_failure_prob_le {k : ℕ} (n : ℕ) (hn : n ≤ 256) (r : Passkey) :
    eventProb (uniformOfFintype (Fin k → Passkey → Hash256))
      (fun F => multiSessionFilter (smHashPrefix n) F
        (fun s => smHashPrefix n (F s r)) ≠ {r}) ≤
      (999999 : ℝ≥0∞) * ((2 ^ n : ℝ≥0∞)⁻¹) ^ k := by
  have h := prob_multiSessionFilter_ne_singleton_le (α := Passkey) (k := k)
    (smHashPrefix n) r (p := (2 ^ n : ℝ≥0∞)⁻¹) fun y => by
      rw [smHashPrefix_uniform_apply n hn y]
  simpa using h

/-- Concrete specialization for §7.1 (`main.tex:202,242`): when the MITM attacker observes `n = 8`
bits of `r^*_a` per session across `k = 3` sessions, Algorithm 1 fails to uniquely identify the
true passkey `r` with probability strictly less than `1 / 16` (`999999 / 16777216 < 1 / 16`). -/
theorem sm_unique_recovery_eight_bits_three_sessions (r : Passkey) :
    eventProb (uniformOfFintype (Fin 3 → Passkey → Hash256))
      (fun F => multiSessionFilter (smHashPrefix 8) F
        (fun s => smHashPrefix 8 (F s r)) ≠ {r}) <
      (1 : ℝ≥0∞) / 16 := by
  have hle := sm_unique_recovery_failure_prob_le (k := 3) 8 (by decide) r
  refine lt_of_le_of_lt hle ?_
  have hpow : ((2 ^ 8 : ℝ≥0∞)⁻¹) ^ 3 = (16777216 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.inv_pow]
    norm_num
  have hrhs : (1 : ℝ≥0∞) / 16 = (1048576 : ℝ≥0∞) * (16777216 : ℝ≥0∞)⁻¹ := by
    rw [div_eq_mul_inv, one_mul]
    have h16 : (16777216 : ℝ≥0∞) = 1048576 * 16 := by norm_num
    rw [h16, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [hpow, hrhs, mul_comm (999999 : ℝ≥0∞), mul_comm (1048576 : ℝ≥0∞)]
  exact ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) (by norm_num)

/-! ### Formalization Note Counterexample: Algorithm 1 Line 232 Pseudocode Bug -/

/-- Literal transcription of the `consecutivebrute` loop in `main.tex:225-236`, where line 232
writes `newlist[newcount] = i` (storing the loop index `i`) instead of `newlist[i]`. -/
def smLiteralLine232Step (pred : Passkey → Bool) (cands : List Passkey) : List ℕ :=
  (List.range cands.length).filter fun i =>
    match cands[i]? with
    | some r => pred r
    | none => false

/-- Counterexample showing the literal `newlist[newcount] = i` assignment in `main.tex:232`
drops the true passkey `r = 5` from `newlist = [3, 5]` (returning index `[1]` rather than
candidate `[5]`). -/
theorem smLiteralLine232Step_drops_true_passkey :
    let rTrue : Passkey := ⟨5, by decide⟩
    let cands : List Passkey := [⟨3, by decide⟩, rTrue]
    let pred : Passkey → Bool := fun c => decide (c = rTrue)
    smLiteralLine232Step pred cands = [1] ∧ rTrue.val ∉ smLiteralLine232Step pred cands := by
  decide

end Papers.arxiv_2101_09381
