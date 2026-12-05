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

public import Cslib.Crypto.Protocols.Commitment.Defs
public import Cslib.Crypto.Protocols.Commitment.Scheme
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Primitives.Hash.HMAC
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod

/-!
# Shared Definitions for Bluetooth SSP Passkey Entry Protocols

Core carriers, hash-block indexing, FIPS 198-1 HMAC-SHA256 instantiation, SSP commitment schemes,
protocol models (Original Bluetooth v5.2 §5.2, Sun–Mu SM §7, and Madugula–Wei Enhanced §8 plus its
disjoint-pad variant), multi-session candidate-filtering bounds, and §10 performance cost specs for
`arXiv:2101.09381` (*An Enhanced Passkey Entry Protocol for Secure Simple Pairing in Bluetooth* by
Sai Swaroop Madugula and Ruizhong Wei).

## Main definitions

- `Papers.arxiv_2101_09381.Passkey`, `Nonce`, `Commitment`, `Hash256`, `PosByte`, `ValidPos`:
  canonical bit-vector and finite-range carriers for SSP passkey entry.
- `Papers.arxiv_2101_09381.hashBlock`, `hashBlocksEquiv`, `hashBit1`: 32-byte decomposition and
  1-based bit extraction on 256-bit hashes.
- `Papers.arxiv_2101_09381.hmacF2`: concrete instantiation of the passkey-derivation hash `f2`
  using `Cslib.Crypto.HMAC.hmacSHA256`.
- `Papers.arxiv_2101_09381.sspCommitScheme`: SSP round bit-commitment scheme as a
  `Cslib.Crypto.Protocols.Commitment.Scheme`.
- `Papers.arxiv_2101_09381.OriginalRoundMsg`, `originalSessionAccepts`, `smDerivedPasskey`,
  `smSessionAccepts`, `EnhancedRoundMsg`, `enhancedSessionAccepts`, `repairedSessionAccepts`:
  formal specifications of the three SSP Phase-2 protocols.
- `Papers.arxiv_2101_09381.multiSessionFilter`, `prob_multiSessionFilter_ne_singleton_le`:
  general multi-session dictionary-filtering soundness and unique-recovery probability bound.
- `Papers.arxiv_2101_09381.ProtocolCostSpec`: parameterized computation, communication, and
  storage cost model for §10.
-/

public section

namespace Papers.arxiv_2101_09381

open Cslib.Crypto
open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Core Types and Passkey Representation -/

/-- A 6-digit Bluetooth SSP passkey (`0 ≤ r < 10^6`, §2.1 `main.tex:63-65`). -/
abbrev Passkey := Fin 1000000

/-- A 128-bit random nonce (`N_{ai}, N_{bi}, N_{a0}, N_{b0}`, §5.2 `main.tex:153`). -/
abbrev Nonce := BitVec 128

/-- A 128-bit commitment digest (`C_{ai}, C_{bi}`, §5.2 `main.tex:153`, §10 `main.tex:288`). -/
abbrev Commitment := BitVec 128

/-- A 256-bit HMAC-SHA256 digest (`r'_a, r'_b`, §8 `main.tex:257,265`). -/
abbrev Hash256 := BitVec 256

/-- An 8-bit position/mask byte (`n'_a, n'_b` and 8-bit slices of `r'`, §8 `main.tex:265`). -/
abbrev PosByte := BitVec 8

/-- A valid random bit position `1 ≤ n' ≤ 255` (§8 `main.tex:265`). -/
abbrev ValidPos := { n : PosByte // n ≠ 0#8 }

/-- Encode a 6-digit passkey as its 20-bit binary representation (`10^6 < 2^20`, §2.1). -/
def Passkey.toBitVec (r : Passkey) : BitVec 20 := BitVec.ofNat 20 r.val

/-- The numeric value of `r.toBitVec` equals `r.val`. -/
@[simp] theorem Passkey.toBitVec_toNat (r : Passkey) : r.toBitVec.toNat = r.val := by
  simp only [Passkey.toBitVec, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans r.isLt (by norm_num))

/-- The 20-bit encoding of 6-digit passkeys is injective. -/
theorem Passkey.toBitVec_injective : Function.Injective Passkey.toBitVec := by
  intro r₁ r₂ h
  apply Fin.ext
  have hnat := congrArg BitVec.toNat h
  simpa only [Passkey.toBitVec_toNat] using hnat

/-- Extract bit `i` (`0 ≤ i < 20`) of a 6-digit passkey. -/
def Passkey.bit (r : Passkey) (i : Fin 20) : Bool := r.toBitVec.getLsbD i.val

/-- Extracting bit `i` of `r` is the `i`-th LSB of `r.toBitVec`. -/
theorem Passkey.bit_eq_getLsbD (r : Passkey) (i : Fin 20) :
    r.bit i = r.toBitVec.getLsbD i.val := by
  rfl

/-- Two 6-digit passkeys agreeing on all 20 bits are equal. -/
theorem Passkey.eq_of_bit_eq {r₁ r₂ : Passkey} (h : ∀ i : Fin 20, r₁.bit i = r₂.bit i) :
    r₁ = r₂ := by
  apply Passkey.toBitVec_injective
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h ⟨i, hi⟩

/-! ### 256-Bit Hash Byte Decomposition and 1-Based Bit Extraction -/

/-- Extract the `i`-th 8-bit block (`0 ≤ i < 32`) of a 256-bit hash. -/
def hashBlock (h : Hash256) (i : Fin 32) : PosByte := h.extractLsb' (8 * i.val) 8

/-- Bit `j` of `hashBlock h i` equals bit `8 * i + j` of `h`. -/
theorem getLsbD_hashBlock (h : Hash256) (i : Fin 32) (j : Fin 8) :
    (hashBlock h i).getLsbD j.val = h.getLsbD (8 * i.val + j.val) := by
  simp [hashBlock, j.isLt]

/-- Reassemble a 256-bit hash from its 32 8-bit blocks. -/
def hashOfBlocks (blocks : Fin 32 → PosByte) : Hash256 :=
  BitVec.ofNat 256 (∑ i : Fin 32, (blocks i).toNat * 2 ^ (8 * i.val))

private theorem sum_blocks_lt (blocks : Fin 32 → PosByte) :
    ∀ k ≤ 32,
      (∑ i ∈ Finset.univ.filter fun i : Fin 32 => i.val < k,
        (blocks i).toNat * 2 ^ (8 * i.val)) < 2 ^ (8 * k) := by
  intro k hk
  induction k with
  | zero =>
    simp
  | succ m ih =>
    have hsplit :
        (Finset.univ.filter fun i : Fin 32 => i.val < m + 1) =
          insert ⟨m, hk⟩ (Finset.univ.filter fun i : Fin 32 => i.val < m) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem :
        (⟨m, hk⟩ : Fin 32) ∉ Finset.univ.filter (fun i : Fin 32 => i.val < m) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hprev := ih (Nat.le_of_succ_le hk)
    have hbi : (blocks ⟨m, hk⟩).toNat ≤ 255 := Nat.lt_succ_iff.mp (blocks ⟨m, hk⟩).isLt
    calc
      (blocks ⟨m, hk⟩).toNat * 2 ^ (8 * m) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin 32 => i.val < m),
            (blocks i).toNat * 2 ^ (8 * i.val)
        < 255 * 2 ^ (8 * m) + 2 ^ (8 * m) := by
          have h1 : (blocks ⟨m, hk⟩).toNat * 2 ^ (8 * m) ≤ 255 * 2 ^ (8 * m) :=
            Nat.mul_le_mul_right _ hbi
          omega
      _ = 2 ^ (8 * (m + 1)) := by
          rw [Nat.mul_add, Nat.pow_add]
          ring

private theorem sum_blocks_lt_256 (blocks : Fin 32 → PosByte) :
    (∑ i : Fin 32, (blocks i).toNat * 2 ^ (8 * i.val)) < 2 ^ 256 := by
  have h := sum_blocks_lt blocks 32 (le_refl 32)
  have hfilt : (Finset.univ.filter fun i : Fin 32 => i.val < 32) = Finset.univ := by
    ext i
    simp
  simpa [hfilt] using h

private theorem hashOfBlocks_toNat (blocks : Fin 32 → PosByte) :
    (hashOfBlocks blocks).toNat = ∑ i : Fin 32, (blocks i).toNat * 2 ^ (8 * i.val) := by
  simp only [hashOfBlocks, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (sum_blocks_lt_256 blocks)

private theorem testBit_sum_blocks (blocks : Fin 32 → PosByte) (k : ℕ) (hk : k < 256) :
    (∑ i : Fin 32, (blocks i).toNat * 2 ^ (8 * i.val)).testBit k =
      (blocks ⟨k / 8, by omega⟩).getLsbD (k % 8) := by
  set idx : Fin 32 := ⟨k / 8, by omega⟩
  have hpart :
      ∑ i : Fin 32, (blocks i).toNat * 2 ^ (8 * i.val) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin 32 => i.val < idx.val),
          (blocks i).toNat * 2 ^ (8 * i.val)) +
        (blocks idx).toNat * 2 ^ (8 * idx.val) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin 32 => idx.val < i.val),
          (blocks i).toNat * 2 ^ (8 * i.val)) := by
    have h1 :
        Finset.univ =
          (Finset.univ.filter fun i : Fin 32 => i.val < idx.val) ∪
            (insert idx (Finset.univ.filter fun i : Fin 32 => idx.val < i.val)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        Finset.mem_insert, Fin.ext_iff, true_iff]
      omega
    have hdisj1 :
        Disjoint (Finset.univ.filter fun i : Fin 32 => i.val < idx.val)
          (insert idx (Finset.univ.filter fun i : Fin 32 => idx.val < i.val)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff] at hi1 hi2
      omega
    have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin 32 => idx.val < i.val) := by
      simp
    conv_lhs => rw [h1, Finset.sum_union hdisj1, Finset.sum_insert hnotmem]
    omega
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin 32 => i.val < idx.val),
    (blocks i).toNat * 2 ^ (8 * i.val)
  set hi := ∑ i ∈ Finset.univ.filter (fun i : Fin 32 => idx.val < i.val),
    (blocks i).toNat * 2 ^ (8 * i.val)
  have hlo : lo < 2 ^ (8 * idx.val) := sum_blocks_lt blocks idx.val (Nat.le_of_lt idx.isLt)
  have hhi_dvd : 2 ^ (8 * (idx.val + 1)) ∣ hi := by
    apply Finset.dvd_sum
    intro i hi_mem
    have hgt : idx.val < i.val := (Finset.mem_filter.mp hi_mem).2
    have hpow : 2 ^ (8 * (idx.val + 1)) ∣ 2 ^ (8 * i.val) :=
      Nat.pow_dvd_pow 2 (by omega)
    exact dvd_mul_of_dvd_right hpow _
  obtain ⟨q, hq⟩ := hhi_dvd
  have hpow_split : 2 ^ (8 * (idx.val + 1)) = 2 ^ (8 * idx.val) * 2 ^ 8 := by
    rw [Nat.mul_add, Nat.pow_add]
  have hdiv :
      (lo + (blocks idx).toNat * 2 ^ (8 * idx.val) + hi) / 2 ^ (8 * idx.val) =
        (blocks idx).toNat + q * 2 ^ 8 := by
    have hpos : 0 < 2 ^ (8 * idx.val) := Nat.two_pow_pos _
    have hre :
        lo + (blocks idx).toNat * 2 ^ (8 * idx.val) + hi =
          lo + 2 ^ (8 * idx.val) * ((blocks idx).toNat + q * 2 ^ 8) := by
      rw [hq, hpow_split]
      ring
    rw [hre, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
  have hmod :
      ((blocks idx).toNat + q * 2 ^ 8) % 2 ^ 8 = (blocks idx).toNat := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (blocks idx).isLt]
  have hk_eq : k = k % 8 + 8 * idx.val := by
    dsimp only [idx]
    omega
  rw [hpart]
  conv_lhs => rw [hk_eq]
  rw [Nat.testBit_add, hdiv]
  have hlt8 : k % 8 < 8 := Nat.mod_lt k (by decide)
  have htb : ((blocks idx).toNat + q * 2 ^ 8).testBit (k % 8) =
      (((blocks idx).toNat + q * 2 ^ 8) % 2 ^ 8).testBit (k % 8) := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hlt8, Bool.true_and]
  rw [htb, hmod, BitVec.getLsbD]

/-- Bit `k` (`k < 256`) of `hashOfBlocks blocks` is bit `k % 8` of block `k / 8`. -/
theorem getLsbD_hashOfBlocks (blocks : Fin 32 → PosByte) (k : ℕ) (hk : k < 256) :
    (hashOfBlocks blocks).getLsbD k = (blocks ⟨k / 8, by omega⟩).getLsbD (k % 8) := by
  rw [BitVec.getLsbD, hashOfBlocks_toNat]
  exact testBit_sum_blocks blocks k hk

/-- Extracting block `i` from `hashOfBlocks blocks` recovers `blocks i`. -/
@[simp] theorem hashBlock_hashOfBlocks (blocks : Fin 32 → PosByte) (i : Fin 32) :
    hashBlock (hashOfBlocks blocks) i = blocks i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_hashBlock (j := ⟨j, hj⟩), getLsbD_hashOfBlocks _ _ (by omega)]
  have h1 : (8 * i.val + j) / 8 = i.val := by omega
  have h2 : (8 * i.val + j) % 8 = j := by omega
  have hfin : (⟨(8 * i.val + j) / 8, by omega⟩ : Fin 32) = i := Fin.ext h1
  rw [hfin, h2]

/-- Reassembling all 32 blocks of `h` recovers `h`. -/
@[simp] theorem hashOfBlocks_hashBlock (h : Hash256) :
    hashOfBlocks (hashBlock h) = h := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_hashOfBlocks _ _ hk]
  have hlt : k % 8 < 8 := Nat.mod_lt k (by decide)
  rw [getLsbD_hashBlock (j := ⟨k % 8, hlt⟩)]
  congr 1
  dsimp only
  omega

/-- Bijection between 256-bit hashes and tuples of 32 8-bit blocks. -/
def hashBlocksEquiv : Hash256 ≃ (Fin 32 → PosByte) where
  toFun := hashBlock
  invFun := hashOfBlocks
  left_inv := hashOfBlocks_hashBlock
  right_inv := fun blocks => funext (hashBlock_hashOfBlocks blocks)

/-- Evaluating `hashBlocksEquiv` extracts the 32 8-bit blocks. -/
@[simp] theorem hashBlocksEquiv_apply (h : Hash256) (i : Fin 32) :
    hashBlocksEquiv h i = hashBlock h i := by
  rfl

/-- Evaluating `hashBlocksEquiv.symm` reassembles 32 8-bit blocks. -/
@[simp] theorem hashBlocksEquiv_symm_apply (blocks : Fin 32 → PosByte) :
    hashBlocksEquiv.symm blocks = hashOfBlocks blocks := by
  rfl

/-- 1-based bit extraction from a 256-bit hash at a valid position `1 ≤ n ≤ 255`
(§8 `main.tex:265`: e.g. `n = 20` selects the 20th bit, 0-based index `19`). -/
def hashBit1 (h : Hash256) (n : ValidPos) : Bool :=
  h.getLsbD (n.val.toNat - 1)

/-- `hashBit1 h n` reads bit `n.val.toNat - 1` of `h`. -/
theorem hashBit1_eq_getLsbD (h : Hash256) (n : ValidPos) :
    hashBit1 h n = h.getLsbD (n.val.toNat - 1) := by
  rfl

/-- Express `hashBit1 h n` directly in terms of the corresponding 8-bit block of `h`. -/
theorem hashBit1_eq_getLsbD_hashBlock (h : Hash256) (n : ValidPos) :
    hashBit1 h n =
      (hashBlock h ⟨(n.val.toNat - 1) / 8, by have := n.val.isLt; omega⟩).getLsbD
        ((n.val.toNat - 1) % 8) := by
  have hlt : (n.val.toNat - 1) % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [hashBit1, getLsbD_hashBlock (j := ⟨(n.val.toNat - 1) % 8, hlt⟩)]
  congr 1
  dsimp only
  omega

/-! ### Concrete FIPS 198-1 HMAC-SHA256 Instantiation -/

/-- Convert a 32-byte `Cslib.Crypto.FixedBytes 32` digest to a `Hash256`. -/
def fixedBytes32ToHash256 (bs : FixedBytes 32) : Hash256 :=
  hashOfBlocks fun i => BitVec.ofNat 8 (bs i).val

/-- Converting `FixedBytes 32` to `Hash256` is injective. -/
theorem fixedBytes32ToHash256_injective : Function.Injective fixedBytes32ToHash256 := by
  intro b₁ b₂ h
  funext i
  have hblk := congrArg (fun x => hashBlock x i) h
  simp only [fixedBytes32ToHash256, hashBlock_hashOfBlocks] at hblk
  have hnat := congrArg BitVec.toNat hblk
  simp only [BitVec.toNat_ofNat] at hnat
  apply Fin.ext
  rw [Nat.mod_eq_of_lt (b₁ i).isLt, Nat.mod_eq_of_lt (b₂ i).isLt] at hnat
  exact hnat

/-- Encode a 6-digit passkey as a 3-byte list for HMAC-SHA256 input. -/
def passkeyToBytes (r : Passkey) : List Byte :=
  [ ⟨r.val % 256, Nat.mod_lt _ (by decide)⟩,
    ⟨(r.val / 256) % 256, Nat.mod_lt _ (by decide)⟩,
    ⟨r.val / 65536, by have := r.isLt; omega⟩ ]

/-- The 3-byte passkey encoding is injective. -/
theorem passkeyToBytes_injective : Function.Injective passkeyToBytes := by
  intro r₁ r₂ h
  simp only [passkeyToBytes, List.cons.injEq, and_true, Fin.ext_iff] at h
  rcases h with ⟨h0, h1, h2⟩
  apply Fin.ext
  omega

/-- Concrete FIPS 198-1 HMAC-SHA256 instantiation of the passkey-derivation function `f2`
(§8 `main.tex:257,265`) via `Cslib.Crypto.HMAC.hmacSHA256`. -/
def hmacF2 (dhKey : List Byte) (r : Passkey) : Hash256 :=
  fixedBytes32ToHash256 (Cslib.Crypto.HMAC.hmacSHA256 dhKey (passkeyToBytes r))

/-! ### SSP Round Commitment Scheme -/

/-- The SSP single-bit commitment scheme built from hash function `f1` and device public-key
x-coordinates `(pkSelf, pkPeer)` (§5.2 `main.tex:153`). -/
noncomputable def sspCommitScheme {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkSelf pkPeer : PK) :
    Cslib.Crypto.Protocols.Commitment.Scheme Bool Commitment Nonce where
  commit b := (uniformOfFintype Nonce).map fun n => (f1 pkSelf pkPeer n b, n)
  verify b c n := decide (f1 pkSelf pkPeer n b = c)
  correct b c n h := by
    rw [PMF.mem_support_map_iff] at h
    rcases h with ⟨n', _, heq⟩
    injection heq with hc hn
    subst hn
    simp [hc]

/-- Characterization of acceptance for `sspCommitScheme`. -/
theorem sspCommitScheme_accepts_iff {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkSelf pkPeer : PK)
    (b : Bool) (c : Commitment) (n : Nonce) :
    (sspCommitScheme f1 pkSelf pkPeer).Accepts b c n ↔ f1 pkSelf pkPeer n b = c := by
  change decide (f1 pkSelf pkPeer n b = c) = true ↔ f1 pkSelf pkPeer n b = c
  exact decide_eq_true_iff

/-- `sspCommitScheme` is perfectly binding whenever `f1 pkSelf pkPeer` has no cross-bit
collisions. -/
theorem sspCommitScheme_perfectlyBinding {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkSelf pkPeer : PK)
    (hcoll : ∀ n₁ n₂ b₁ b₂, f1 pkSelf pkPeer n₁ b₁ = f1 pkSelf pkPeer n₂ b₂ → b₁ = b₂) :
    (sspCommitScheme f1 pkSelf pkPeer).PerfectlyBinding := by
  intro c b₀ n₀ b₁ n₁ h₀ h₁
  rw [sspCommitScheme_accepts_iff] at h₀ h₁
  exact hcoll n₀ n₁ b₀ b₁ (h₀.trans h₁.symm)

/-! ### Original Bluetooth v5.2 Passkey Entry Protocol (§5.2) -/

/-- Transcript of one round of the Original Bluetooth SSP Passkey Entry protocol
(§5.2 `main.tex:153`). -/
@[ext] structure OriginalRoundMsg where
  /-- Device A's commitment `C_{ai}`. -/
  cA : Commitment
  /-- Device B's commitment `C_{bi}`. -/
  cB : Commitment
  /-- Device A's 128-bit nonce `N_{ai}`. -/
  nA : Nonce
  /-- Device B's 128-bit nonce `N_{bi}`. -/
  nB : Nonce

/-- Honest round transcript produced by devices A (with passkey `rA`) and B (with passkey `rB`)
in round `i` of the Original Passkey Entry protocol. -/
@[expose, simps] def originalHonestRound {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (rA rB : Passkey) (nA nB : Fin 20 → Nonce) (i : Fin 20) : OriginalRoundMsg where
  cA := f1 pkA pkB (nA i) (rA.bit i)
  cB := f1 pkB pkA (nB i) (rB.bit i)
  nA := nA i
  nB := nB i

/-- Device B's verification check in round `i` of the Original Passkey Entry protocol:
`C_{ai} = f1(PK_{ax}, PK_{bx}, N_{ai}, r_{bi})`. -/
def originalVerifyB {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (rB : Passkey) (i : Fin 20) (msg : OriginalRoundMsg) : Prop :=
  (sspCommitScheme f1 pkA pkB).Accepts (rB.bit i) msg.cA msg.nA

/-- Characterization of Device B's check in the Original Passkey Entry protocol. -/
theorem originalVerifyB_iff {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (rB : Passkey) (i : Fin 20) (msg : OriginalRoundMsg) :
    originalVerifyB f1 pkA pkB rB i msg ↔ f1 pkA pkB msg.nA (rB.bit i) = msg.cA := by
  exact sspCommitScheme_accepts_iff f1 pkA pkB (rB.bit i) msg.cA msg.nA

/-- Device A's verification check in round `i` of the Original Passkey Entry protocol:
`C_{bi} = f1(PK_{bx}, PK_{ax}, N_{bi}, r_{ai})`. -/
def originalVerifyA {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (rA : Passkey) (i : Fin 20) (msg : OriginalRoundMsg) : Prop :=
  (sspCommitScheme f1 pkB pkA).Accepts (rA.bit i) msg.cB msg.nB

/-- Characterization of Device A's check in the Original Passkey Entry protocol. -/
theorem originalVerifyA_iff {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (rA : Passkey) (i : Fin 20) (msg : OriginalRoundMsg) :
    originalVerifyA f1 pkA pkB rA i msg ↔ f1 pkB pkA msg.nB (rA.bit i) = msg.cB := by
  exact sspCommitScheme_accepts_iff f1 pkB pkA (rA.bit i) msg.cB msg.nB

/-- All 20 rounds of the Original Passkey Entry protocol pass verification on both devices. -/
def originalSessionAccepts {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (rA rB : Passkey) (rounds : Fin 20 → OriginalRoundMsg) : Prop :=
  ∀ i : Fin 20,
    originalVerifyB f1 pkA pkB rB i (rounds i) ∧
      originalVerifyA f1 pkA pkB rA i (rounds i)

/-- Characterization of full-session acceptance for the Original Passkey Entry protocol. -/
theorem originalSessionAccepts_iff {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (rA rB : Passkey) (rounds : Fin 20 → OriginalRoundMsg) :
    originalSessionAccepts f1 pkA pkB rA rB rounds ↔
      ∀ i : Fin 20,
        originalVerifyB f1 pkA pkB rB i (rounds i) ∧
          originalVerifyA f1 pkA pkB rA i (rounds i) := by
  rfl

/-! ### Sun–Mu (SM) Improved Passkey Entry Protocol (§7) -/

/-- Truncate a 256-bit hash to a 6-digit passkey (`r^*_a, r^*_b`, §7 `main.tex:189,197`). -/
def smTrunc6 (h : Hash256) : Passkey :=
  ⟨(h.extractLsb' 236 20).toNat % 1000000, Nat.mod_lt _ (by decide)⟩

/-- Derived session passkey `r^* = trunc6(f2(DHkey, N_{a0}, N_{b0}, r))` in the Sun–Mu (SM)
protocol (§7 `main.tex:188-189,197`). -/
def smDerivedPasskey {DHKey : Type*}
    (f2SM : DHKey → Nonce → Nonce → Passkey → Hash256)
    (dhKey : DHKey) (nA0 nB0 : Nonce) (r : Passkey) : Passkey :=
  smTrunc6 (f2SM dhKey nA0 nB0 r)

/-- Acceptance condition for a 20-round Sun–Mu (SM) passkey entry session (§7 `main.tex:197`). -/
def smSessionAccepts {PK DHKey : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment)
    (f2SM : DHKey → Nonce → Nonce → Passkey → Hash256)
    (pkA pkB : PK) (dhKeyA dhKeyB : DHKey) (nA0 nB0 : Nonce)
    (rA rB : Passkey) (rounds : Fin 20 → OriginalRoundMsg) : Prop :=
  originalSessionAccepts f1 pkA pkB
    (smDerivedPasskey f2SM dhKeyA nA0 nB0 rA)
    (smDerivedPasskey f2SM dhKeyB nA0 nB0 rB)
    rounds

/-- Characterization of full-session acceptance for the Sun–Mu (SM) protocol. -/
theorem smSessionAccepts_iff {PK DHKey : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment)
    (f2SM : DHKey → Nonce → Nonce → Passkey → Hash256)
    (pkA pkB : PK) (dhKeyA dhKeyB : DHKey) (nA0 nB0 : Nonce)
    (rA rB : Passkey) (rounds : Fin 20 → OriginalRoundMsg) :
    smSessionAccepts f1 f2SM pkA pkB dhKeyA dhKeyB nA0 nB0 rA rB rounds ↔
      originalSessionAccepts f1 pkA pkB
        (smDerivedPasskey f2SM dhKeyA nA0 nB0 rA)
        (smDerivedPasskey f2SM dhKeyB nA0 nB0 rB)
        rounds := by
  rfl

/-! ### Madugula–Wei Enhanced Passkey Entry Protocol (§8) -/

/-- Transcript of one round (`0 ≤ i < 10`) of the Enhanced Passkey Entry protocol
(§8 `main.tex:265`). -/
@[ext] structure EnhancedRoundMsg where
  /-- Masked 8-bit random position sent by Device A (`n'_a ⊕ r'_a[i]`). -/
  mA : PosByte
  /-- Masked 8-bit random position sent by Device B (`n'_b ⊕ r'_b[i]`). -/
  mB : PosByte
  /-- Device A's commitment `C_{ai}`. -/
  cA : Commitment
  /-- Device B's commitment `C_{bi}`. -/
  cB : Commitment
  /-- Device A's 128-bit nonce `N_{ai}`. -/
  nA : Nonce
  /-- Device B's 128-bit nonce `N_{bi}`. -/
  nB : Nonce

/-- The 8-bit pad slice index for round `i` (`0 ≤ i < 10`) in the literal §8 protocol. -/
def enhancedRoundBlock (i : Fin 10) : Fin 32 := ⟨i.val, by omega⟩

/-- Numeric value of `enhancedRoundBlock i`. -/
@[simp] theorem enhancedRoundBlock_val (i : Fin 10) : (enhancedRoundBlock i).val = i.val := by
  rfl

/-- Mask an 8-bit position using the `i`-th 8-bit slice of `r'` (§8 `main.tex:265`). -/
def enhancedMask (r' : Hash256) (i : Fin 10) (pos : PosByte) : PosByte :=
  pos ^^^ hashBlock r' (enhancedRoundBlock i)

/-- Unmask an 8-bit masked position using the `i`-th 8-bit slice of `r'` (§8 `main.tex:265`). -/
def enhancedUnmask (r' : Hash256) (i : Fin 10) (masked : PosByte) : PosByte :=
  masked ^^^ hashBlock r' (enhancedRoundBlock i)

/-- Formula for `enhancedMask`. -/
theorem enhancedMask_eq (r' : Hash256) (i : Fin 10) (pos : PosByte) :
    enhancedMask r' i pos = pos ^^^ hashBlock r' (enhancedRoundBlock i) := by
  rfl

/-- Formula for `enhancedUnmask`. -/
theorem enhancedUnmask_eq (r' : Hash256) (i : Fin 10) (masked : PosByte) :
    enhancedUnmask r' i masked = masked ^^^ hashBlock r' (enhancedRoundBlock i) := by
  rfl

/-- XOR cancellation for the literal §8 position masking: `(n' ⊕ r'[i]) ⊕ r'[i] = n'`. -/
@[simp] theorem enhancedUnmask_enhancedMask (r' : Hash256) (i : Fin 10) (pos : PosByte) :
    enhancedUnmask r' i (enhancedMask r' i pos) = pos := by
  simp [enhancedUnmask, enhancedMask, BitVec.xor_assoc]

/-- Disjoint 8-bit pad slice index for Device A in round `i` (even byte `2 * i`) under the
bidirectional OTP repair. -/
def repairedBlockA (i : Fin 10) : Fin 32 := ⟨2 * i.val, by omega⟩

/-- Numeric value of `repairedBlockA i`. -/
@[simp] theorem repairedBlockA_val (i : Fin 10) : (repairedBlockA i).val = 2 * i.val := by
  rfl

/-- Disjoint 8-bit pad slice index for Device B in round `i` (odd byte `2 * i + 1`) under the
bidirectional OTP repair. -/
def repairedBlockB (i : Fin 10) : Fin 32 := ⟨2 * i.val + 1, by omega⟩

/-- Numeric value of `repairedBlockB i`. -/
@[simp] theorem repairedBlockB_val (i : Fin 10) : (repairedBlockB i).val = 2 * i.val + 1 := by
  rfl

/-- Mask/unmask Device A's position with its dedicated disjoint pad byte `2 * i`. -/
def repairedMaskA (r' : Hash256) (i : Fin 10) (pos : PosByte) : PosByte :=
  pos ^^^ hashBlock r' (repairedBlockA i)

/-- Mask/unmask Device B's position with its dedicated disjoint pad byte `2 * i + 1`. -/
def repairedMaskB (r' : Hash256) (i : Fin 10) (pos : PosByte) : PosByte :=
  pos ^^^ hashBlock r' (repairedBlockB i)

/-- Formula for `repairedMaskA`. -/
theorem repairedMaskA_eq (r' : Hash256) (i : Fin 10) (pos : PosByte) :
    repairedMaskA r' i pos = pos ^^^ hashBlock r' (repairedBlockA i) := by
  rfl

/-- Formula for `repairedMaskB`. -/
theorem repairedMaskB_eq (r' : Hash256) (i : Fin 10) (pos : PosByte) :
    repairedMaskB r' i pos = pos ^^^ hashBlock r' (repairedBlockB i) := by
  rfl

/-- XOR cancellation for Device A's disjoint pad byte. -/
@[simp] theorem repairedMaskA_involutive (r' : Hash256) (i : Fin 10) (pos : PosByte) :
    repairedMaskA r' i (repairedMaskA r' i pos) = pos := by
  simp [repairedMaskA, BitVec.xor_assoc]

/-- XOR cancellation for Device B's disjoint pad byte. -/
@[simp] theorem repairedMaskB_involutive (r' : Hash256) (i : Fin 10) (pos : PosByte) :
    repairedMaskB r' i (repairedMaskB r' i pos) = pos := by
  simp [repairedMaskB, BitVec.xor_assoc]

/-- Device B's verification check in round `i` of the Enhanced Passkey Entry protocol
(§8 `main.tex:265`): `C_{ai} = f1(PK_{ax}, PK_{bx}, N_{ai}, r'_b[n'_b])`. -/
def enhancedVerifyB {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (r'B : Hash256) (posB : ValidPos) (msg : EnhancedRoundMsg) : Prop :=
  (sspCommitScheme f1 pkA pkB).Accepts (hashBit1 r'B posB) msg.cA msg.nA

/-- Characterization of Device B's check in the Enhanced Passkey Entry protocol. -/
theorem enhancedVerifyB_iff {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (r'B : Hash256) (posB : ValidPos) (msg : EnhancedRoundMsg) :
    enhancedVerifyB f1 pkA pkB r'B posB msg ↔
      f1 pkA pkB msg.nA (hashBit1 r'B posB) = msg.cA := by
  exact sspCommitScheme_accepts_iff f1 pkA pkB (hashBit1 r'B posB) msg.cA msg.nA

/-- Device A's verification check in round `i` of the Enhanced Passkey Entry protocol
(§8 `main.tex:265`): `C_{bi} = f1(PK_{bx}, PK_{ax}, N_{bi}, r'_a[n'_a])`. -/
def enhancedVerifyA {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (r'A : Hash256) (posA : ValidPos) (msg : EnhancedRoundMsg) : Prop :=
  (sspCommitScheme f1 pkB pkA).Accepts (hashBit1 r'A posA) msg.cB msg.nB

/-- Characterization of Device A's check in the Enhanced Passkey Entry protocol. -/
theorem enhancedVerifyA_iff {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (r'A : Hash256) (posA : ValidPos) (msg : EnhancedRoundMsg) :
    enhancedVerifyA f1 pkA pkB r'A posA msg ↔
      f1 pkB pkA msg.nB (hashBit1 r'A posA) = msg.cB := by
  exact sspCommitScheme_accepts_iff f1 pkB pkA (hashBit1 r'A posA) msg.cB msg.nB

/-- Honest execution of round `i` in the literal §8 Enhanced Passkey Entry protocol. -/
@[expose, simps] def enhancedHonestRound {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (r'A r'B : Hash256) (posA posB : Fin 10 → ValidPos)
    (nA nB : Fin 10 → Nonce) (i : Fin 10)
    (hB : enhancedUnmask r'A i (enhancedMask r'B i (posB i).val) ≠ 0#8)
    (hA : enhancedUnmask r'B i (enhancedMask r'A i (posA i).val) ≠ 0#8) :
    EnhancedRoundMsg where
  mA := enhancedMask r'A i (posA i).val
  mB := enhancedMask r'B i (posB i).val
  cA := f1 pkA pkB (nA i)
    (hashBit1 r'A ⟨enhancedUnmask r'A i (enhancedMask r'B i (posB i).val), hB⟩)
  cB := f1 pkB pkA (nB i)
    (hashBit1 r'B ⟨enhancedUnmask r'B i (enhancedMask r'A i (posA i).val), hA⟩)
  nA := nA i
  nB := nB i

/-- Honest execution of round `i` in the repaired disjoint-pad Enhanced protocol. -/
@[expose, simps] def repairedHonestRound {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (r'A r'B : Hash256) (posA posB : Fin 10 → ValidPos)
    (nA nB : Fin 10 → Nonce) (i : Fin 10)
    (hB : repairedMaskB r'A i (repairedMaskB r'B i (posB i).val) ≠ 0#8)
    (hA : repairedMaskA r'B i (repairedMaskA r'A i (posA i).val) ≠ 0#8) :
    EnhancedRoundMsg where
  mA := repairedMaskA r'A i (posA i).val
  mB := repairedMaskB r'B i (posB i).val
  cA := f1 pkA pkB (nA i)
    (hashBit1 r'A ⟨repairedMaskB r'A i (repairedMaskB r'B i (posB i).val), hB⟩)
  cB := f1 pkB pkA (nB i)
    (hashBit1 r'B ⟨repairedMaskA r'B i (repairedMaskA r'A i (posA i).val), hA⟩)
  nA := nA i
  nB := nB i

/-- All 10 rounds of the Enhanced Passkey Entry protocol pass mutual commitment verification. -/
def enhancedSessionAccepts {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (r'A r'B : Hash256) (posA posB : Fin 10 → ValidPos)
    (rounds : Fin 10 → EnhancedRoundMsg) : Prop :=
  ∀ i : Fin 10,
    enhancedVerifyB f1 pkA pkB r'B (posB i) (rounds i) ∧
      enhancedVerifyA f1 pkA pkB r'A (posA i) (rounds i)

/-- Characterization of full-session acceptance for the Enhanced Passkey Entry protocol. -/
theorem enhancedSessionAccepts_iff {PK : Type*}
    (f1 : PK → PK → Nonce → Bool → Commitment) (pkA pkB : PK)
    (r'A r'B : Hash256) (posA posB : Fin 10 → ValidPos)
    (rounds : Fin 10 → EnhancedRoundMsg) :
    enhancedSessionAccepts f1 pkA pkB r'A r'B posA posB rounds ↔
      ∀ i : Fin 10,
        enhancedVerifyB f1 pkA pkB r'B (posB i) (rounds i) ∧
          enhancedVerifyA f1 pkA pkB r'A (posA i) (rounds i) := by
  rfl

/-! ### Reusable Multi-Session Candidate-Filtering Recovery Bounds -/

/-- Candidate secrets in `α` consistent with `k` session observations `target s` under session
hash functions `F s : α → Hash` and observation channel `obs : Hash → Obs`. -/
def multiSessionFilter {α Hash Obs : Type*} [Fintype α] [DecidableEq Obs]
    {k : ℕ} (obs : Hash → Obs) (F : Fin k → α → Hash) (target : Fin k → Obs) : Finset α :=
  Finset.univ.filter fun c => ∀ s : Fin k, obs (F s c) = target s

/-- Membership characterization for `multiSessionFilter`. -/
theorem mem_multiSessionFilter_iff {α Hash Obs : Type*} [Fintype α] [DecidableEq Obs]
    {k : ℕ} (obs : Hash → Obs) (F : Fin k → α → Hash) (target : Fin k → Obs) (c : α) :
    c ∈ multiSessionFilter obs F target ↔ ∀ s : Fin k, obs (F s c) = target s := by
  simp [multiSessionFilter]

/-- The true secret `r` always survives `multiSessionFilter` when observations are generated
from `r`. -/
theorem true_mem_multiSessionFilter {α Hash Obs : Type*} [Fintype α] [DecidableEq Obs]
    {k : ℕ} (obs : Hash → Obs) (F : Fin k → α → Hash) (r : α) :
    r ∈ multiSessionFilter obs F (fun s => obs (F s r)) := by
  simp [mem_multiSessionFilter_iff]

/-- Probability of an event under a `PMF` on a finite type. -/
noncomputable def eventProb {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (P : Ω → Prop) : ℝ≥0∞ := by
  classical
  exact ∑ ω : Ω, if P ω then μ ω else 0

/-- Event probability equals the `PMF.map` mass at `true` for the classical indicator. -/
theorem eventProb_eq_map_true {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (P : Ω → Prop)
    [DecidablePred P] :
    eventProb μ P = (μ.map fun ω => decide (P ω)) true := by
  classical
  simp only [eventProb, PMF.map_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : P ω
  · simp [h]
  · simp [h]

/-- Equal events on `Ω` have equal `eventProb`. -/
theorem eventProb_congr {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {P Q : Ω → Prop}
    (h : ∀ ω, P ω ↔ Q ω) :
    eventProb μ P = eventProb μ Q := by
  classical
  simp only [eventProb]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [h ω]

/-- Finite union bound for `eventProb` over a `Finset`. -/
theorem eventProb_exists_le_sum {Ω ι : Type*} [Fintype Ω] (μ : PMF Ω)
    (S : Finset ι) (P : ι → Ω → Prop) :
    eventProb μ (fun ω => ∃ i ∈ S, P i ω) ≤ ∑ i ∈ S, eventProb μ (P i) := by
  classical
  simp only [eventProb]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  split_ifs with h
  · rcases h with ⟨i₀, hi₀, hP⟩
    calc
      μ ω = (if P i₀ ω then μ ω else 0) := by simp [hP]
      _ ≤ ∑ i ∈ S, if P i ω then μ ω else 0 :=
        Finset.single_le_sum (f := fun i => if P i ω then μ ω else 0)
          (fun _ _ => bot_le) hi₀
  · exact bot_le

/-- Equivalence separating all remaining coordinates (first) from coordinate `c` (second)
across `k` sessions. -/
private def splitCandidateEquiv {α Hash : Type*} [DecidableEq α] (k : ℕ) (c : α) :
    (Fin k → α → Hash) ≃ (Fin k → { a : α // a ≠ c } → Hash) × (Fin k → Hash) where
  toFun F := (fun s a => F s a.val, fun s => F s c)
  invFun p s a := if h : a = c then p.2 s else p.1 s ⟨a, h⟩
  left_inv F := by
    funext s a
    by_cases h : a = c
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext s a
    · simp [a.property]
    · simp

/-- For `c ≠ r`, the probability under `k` independent uniform random functions `F : Fin k → α →
Hash` that wrong candidate `c` matches `r`'s observations in all `k` sessions is at most `p ^ k`,
provided every single-session observation value occurs with probability at most `p`. -/
theorem prob_wrong_candidate_survives_le {α Hash Obs : Type*}
    [Fintype α] [DecidableEq α] [Fintype Hash] [Nonempty Hash] [Finite Obs] [DecidableEq Obs]
    {k : ℕ} (obs : Hash → Obs) (r c : α) (hcr : c ≠ r) {p : ℝ≥0∞}
    (hp : ∀ y : Obs, ((uniformOfFintype Hash).map obs) y ≤ p) :
    eventProb (uniformOfFintype (Fin k → α → Hash))
      (fun F => c ∈ multiSessionFilter obs F (fun s => obs (F s r))) ≤ p ^ k := by
  classical
  set e := splitCandidateEquiv (Hash := Hash) k c
  have hunif :
      uniformOfFintype (Fin k → α → Hash) =
        ((uniformOfFintype (Fin k → { a : α // a ≠ c } → Hash)).bind fun frest =>
          (uniformOfFintype (Fin k → Hash)).map fun fc => e.symm (frest, fc)) := by
    rw [← uniformOfFintype_map_equiv e.symm, ← uniformOfFintype_prod, PMF.map_bind]
    congr 1
    funext frest
    rw [PMF.map_comp]
    rfl
  rw [eventProb_eq_map_true, hunif, PMF.map_bind]
  apply Cslib.Probability.PMF.bind_apply_le_on_support
  intro frest _
  rw [PMF.map_comp]
  have hfn :
      ((fun ω => decide (c ∈ multiSessionFilter obs ω fun s => obs (ω s r))) ∘
          fun fc => e.symm (frest, fc)) =
        (fun fc : Fin k → Hash =>
          decide (∀ s : Fin k, obs (fc s) = obs (frest s ⟨r, hcr.symm⟩))) := by
    funext fc
    simp only [Function.comp_apply, mem_multiSessionFilter_iff]
    congr 1
    refine propext (forall_congr' fun s => ?_)
    have h1 : e.symm (frest, fc) s c = fc s := by
      simp [e, splitCandidateEquiv]
    have h2 : e.symm (frest, fc) s r = frest s ⟨r, hcr.symm⟩ := by
      simp [e, splitCandidateEquiv, hcr.symm]
    rw [h1, h2]
  rw [hfn]
  have htarget :
      ((uniformOfFintype (Fin k → Hash)).map fun fc =>
        decide (∀ s : Fin k, obs (fc s) = obs (frest s ⟨r, hcr.symm⟩))) true =
      ((uniformOfFintype (Fin k → Hash)).map fun fc s => obs (fc s))
        (fun s => obs (frest s ⟨r, hcr.symm⟩)) := by
    simp only [PMF.map_apply, tsum_fintype]
    apply Finset.sum_congr rfl
    intro fc _
    by_cases heq : (fun s => obs (fc s)) = (fun s => obs (frest s ⟨r, hcr.symm⟩))
    · have hfa : ∀ s, obs (fc s) = obs (frest s ⟨r, hcr.symm⟩) := congrFun heq
      simp [hfa]
    · have hnot : ¬ ∀ s, obs (fc s) = obs (frest s ⟨r, hcr.symm⟩) := fun h =>
        heq (funext h)
      simp [hnot, Ne.symm heq]
  rw [htarget, ← pi_uniformOfFintype, ← pi_map, pi_apply]
  calc
    ∏ s : Fin k, ((uniformOfFintype Hash).map obs) (obs (frest s ⟨r, hcr.symm⟩))
      ≤ ∏ _s : Fin k, p := Finset.prod_le_prod fun s _ => hp _
    _ = p ^ k := by simp

/-- Union bound: under `k` independent uniform sessions where each observation value has
probability at most `p`, the probability that `multiSessionFilter` fails to uniquely recover the
true secret `r` is at most `(Fintype.card α - 1) * p ^ k`. -/
theorem prob_multiSessionFilter_ne_singleton_le {α Hash Obs : Type*}
    [Fintype α] [DecidableEq α] [Fintype Hash] [Nonempty Hash] [Finite Obs] [DecidableEq Obs]
    {k : ℕ} (obs : Hash → Obs) (r : α) {p : ℝ≥0∞}
    (hp : ∀ y : Obs, ((uniformOfFintype Hash).map obs) y ≤ p) :
    eventProb (uniformOfFintype (Fin k → α → Hash))
      (fun F => multiSessionFilter obs F (fun s => obs (F s r)) ≠ {r}) ≤
      ((Fintype.card α - 1 : ℕ) : ℝ≥0∞) * p ^ k := by
  have hiff :
      ∀ F : Fin k → α → Hash,
        (multiSessionFilter obs F (fun s => obs (F s r)) ≠ {r}) ↔
          ∃ c ∈ Finset.univ.erase r,
            c ∈ multiSessionFilter obs F (fun s => obs (F s r)) := by
    intro F
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hxr
        exact hall x (Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ x⟩) hx
      · rintro rfl
        exact true_mem_multiSessionFilter obs F x
    · rintro ⟨c, hc, hmem⟩ heq
      rw [heq, Finset.mem_singleton] at hmem
      exact (Finset.mem_erase.mp hc).1 hmem
  rw [eventProb_congr _ hiff]
  calc
    eventProb (uniformOfFintype (Fin k → α → Hash))
        (fun F => ∃ c ∈ Finset.univ.erase r,
          c ∈ multiSessionFilter obs F (fun s => obs (F s r)))
      ≤ ∑ c ∈ Finset.univ.erase r,
          eventProb (uniformOfFintype (Fin k → α → Hash))
            (fun F => c ∈ multiSessionFilter obs F (fun s => obs (F s r))) :=
        eventProb_exists_le_sum _ _ _
    _ ≤ ∑ _c ∈ Finset.univ.erase r, p ^ k := by
        apply Finset.sum_le_sum
        intro c hc
        exact prob_wrong_candidate_survives_le obs r c (Finset.mem_erase.mp hc).1 hp
    _ = ((Finset.univ.erase r).card : ℝ≥0∞) * p ^ k := by simp
    _ = ((Fintype.card α - 1 : ℕ) : ℝ≥0∞) * p ^ k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

/-! ### Performance Cost Specification (§10) -/

/-- Parameterized performance cost specification for an SSP Phase-2 passkey entry protocol
(§10 `main.tex:286-308`). -/
@[ext] structure ProtocolCostSpec where
  /-- Number of authentication rounds. -/
  rounds : ℕ
  /-- Number of initial hash evaluations before the round loop (both devices combined). -/
  initHashes : ℕ
  /-- Number of hash evaluations per round (both devices combined). -/
  hashesPerRound : ℕ
  /-- Additional communication bits exchanged per round beyond two 128-bit commitments and two
  128-bit nonces. -/
  extraCommBitsPerRound : ℕ
  /-- Initial communication bits exchanged before the round loop (e.g., SM nonces `N_{a0}, N_{b0}`).
  -/
  initCommBits : ℕ
  /-- Additional persistent storage bits beyond `DHKey` and the 20-bit passkey. -/
  extraStorageBits : ℕ

/-- Total hash evaluations across both devices. -/
def ProtocolCostSpec.totalHashes (s : ProtocolCostSpec) : ℕ :=
  s.initHashes + s.rounds * s.hashesPerRound

/-- Formula for `ProtocolCostSpec.totalHashes`. -/
theorem ProtocolCostSpec.totalHashes_eq (s : ProtocolCostSpec) :
    s.totalHashes = s.initHashes + s.rounds * s.hashesPerRound := by
  rfl

/-- Total communication bits exchanged across the Phase-2 run (two 128-bit commitments and two
128-bit nonces per round plus protocol-specific overhead). -/
def ProtocolCostSpec.totalCommBits (s : ProtocolCostSpec) : ℕ :=
  s.initCommBits + s.rounds * (2 * 128 + 2 * 128 + s.extraCommBitsPerRound)

/-- Formula for `ProtocolCostSpec.totalCommBits`. -/
theorem ProtocolCostSpec.totalCommBits_eq (s : ProtocolCostSpec) :
    s.totalCommBits =
      s.initCommBits + s.rounds * (2 * 128 + 2 * 128 + s.extraCommBitsPerRound) := by
  rfl

/-- Total storage bits given `dhKeyBits` (192 or 256) and the 20-bit passkey. -/
def ProtocolCostSpec.totalStorageBits (s : ProtocolCostSpec) (dhKeyBits : ℕ) : ℕ :=
  dhKeyBits + 20 + s.extraStorageBits

/-- Formula for `ProtocolCostSpec.totalStorageBits`. -/
theorem ProtocolCostSpec.totalStorageBits_eq (s : ProtocolCostSpec) (dhKeyBits : ℕ) :
    s.totalStorageBits dhKeyBits = dhKeyBits + 20 + s.extraStorageBits := by
  rfl

/-- Cost specification of the Original Bluetooth v5.2 Passkey Entry protocol (§10.1
`main.tex:287-294`). -/
@[expose, simps] def originalCostSpec : ProtocolCostSpec where
  rounds := 20
  initHashes := 0
  hashesPerRound := 4
  extraCommBitsPerRound := 0
  initCommBits := 0
  extraStorageBits := 0

/-- Cost specification of the Sun–Mu (SM) protocol (§7 `main.tex:189`). -/
@[expose, simps] def smCostSpec : ProtocolCostSpec where
  rounds := 20
  initHashes := 2
  hashesPerRound := 4
  extraCommBitsPerRound := 0
  initCommBits := 2 * 128
  extraStorageBits := 20

/-- Cost specification of the Enhanced Passkey Entry protocol matching the storage total reported
in §10.2 `main.tex:306` (counting the 256-bit hash `r'`, omitting the 8-bit `n'`). -/
@[expose, simps] def enhancedCostSpecPaper : ProtocolCostSpec where
  rounds := 10
  initHashes := 2
  hashesPerRound := 4
  extraCommBitsPerRound := 2 * 8
  initCommBits := 0
  extraStorageBits := 256

/-- Cost specification of the Enhanced Passkey Entry protocol including both extra storage
variables listed in §10.2 `main.tex:298` (256-bit `r'` plus 8-bit `n'`). -/
@[expose, simps] def enhancedCostSpecWithPos : ProtocolCostSpec where
  rounds := 10
  initHashes := 2
  hashesPerRound := 4
  extraCommBitsPerRound := 2 * 8
  initCommBits := 0
  extraStorageBits := 256 + 8

end Papers.arxiv_2101_09381
