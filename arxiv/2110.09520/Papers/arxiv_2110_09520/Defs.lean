module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed M. Nagm, Mohamed Torky, Mohammed
   Mahmoud Abo Ghazala, Hosam Eldin Fawzan Sayed, "Image Protection against Forgery and Pixel
   Tampering based on a Triple Hybrid Security Approach", arXiv:2110.09520,
   https://arxiv.org/abs/2110.09520, DOI: https://doi.org/10.1007/978-3-030-31129-2_54. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Triple Hybrid Image Protection Approach

This module formalizes the mathematical objects and 5-stage protection architecture from Section 2
of Ahmed M. Nagm, Mohamed Torky, Mohammed Mahmoud Abo Ghazala, and Hosam Eldin Fawzan Sayed,
*Image Protection against Forgery and Pixel Tampering based on a Triple Hybrid Security Approach*
(`arXiv:2110.09520`, DOI `10.1007/978-3-030-31129-2_54`).

## Main definitions

* `RGBImage`: 8-bit `m × n` RGB color image represented by Red (`RM`), Green (`GM`), and Blue
  (`BM`) matrices over `BitVec 8`.
* `cfaEquiv`: canonical bijection between interleaved RGB pixel matrices and channel triples
  (Stages 2 and 5).
* `deriveSOI`: Secret Originality Identifier (`SOI`) key derivation from a camera ID (Stage 1).
* `gbXor`: pixelwise XOR of the Green and Blue channel matrices (`GM ⊕ BM`, Stage 3).
* `blockPackEquiv`, `encryptBlockMatrixPerm`: exact bijection packing `4 × 4`-pixel (16-byte)
  tiles into 128-bit blocks (`BitVec 128`), lifting any 128-bit block cipher permutation to
  `(4 * mb) × (4 * nb)` channel matrices.
* `lsbBit`, `fourthBit`, `msbBit`, `setBit`, `substChannel`: bit-plane steganographic substitution
  into the Red channel matrix (Stage 4).
* `protectImage`, `verifyImage`: the 5-stage triple-hybrid protection map and its induced
  tamper-detection predicate.
* `flipCount`, `flipFrac`: count and fraction of Red-channel pixels flipped at bit plane `k`.
-/

public section

namespace Papers.arxiv_2110_09520

/-- An `m × n` 8-bit RGB color image represented by its Red (`RM`), Green (`GM`), and Blue (`BM`)
channel matrices (Section 2, Stage 2 of `arXiv:2110.09520`). -/
@[ext]
structure RGBImage (m n : ℕ) where
  /-- Red channel matrix (`RM`). -/
  red : Matrix (Fin m) (Fin n) (BitVec 8)
  /-- Green channel matrix (`GM`). -/
  green : Matrix (Fin m) (Fin n) (BitVec 8)
  /-- Blue channel matrix (`BM`). -/
  blue : Matrix (Fin m) (Fin n) (BitVec 8)

instance {m n : ℕ} : Inhabited (RGBImage m n) where
  default :=
    { red := Matrix.of fun _ _ ↦ 0#8
      green := Matrix.of fun _ _ ↦ 0#8
      blue := Matrix.of fun _ _ ↦ 0#8 }

/-- Canonical Color Filter Array (CFA) splitting and demosaicing equivalence between pixelwise
RGB triples and separate Red, Green, and Blue channel matrices (Section 2, Stages 2 and 5). -/
def cfaEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) (BitVec 8 × BitVec 8 × BitVec 8) ≃ RGBImage m n where
  toFun img :=
    { red := Matrix.of fun i j ↦ (img i j).1
      green := Matrix.of fun i j ↦ (img i j).2.1
      blue := Matrix.of fun i j ↦ (img i j).2.2 }
  invFun rgb := Matrix.of fun i j ↦ (rgb.red i j, rgb.green i j, rgb.blue i j)
  left_inv img := by
    ext i j <;> rfl
  right_inv rgb := by
    ext i j <;> rfl

/-- Red channel after CFA splitting. -/
theorem cfaEquiv_red {m n : ℕ} (img : Matrix (Fin m) (Fin n) (BitVec 8 × BitVec 8 × BitVec 8))
    (i : Fin m) (j : Fin n) :
    (cfaEquiv m n img).red i j = (img i j).1 := by
  rfl

/-- Green channel after CFA splitting. -/
theorem cfaEquiv_green {m n : ℕ} (img : Matrix (Fin m) (Fin n) (BitVec 8 × BitVec 8 × BitVec 8))
    (i : Fin m) (j : Fin n) :
    (cfaEquiv m n img).green i j = (img i j).2.1 := by
  rfl

/-- Blue channel after CFA splitting. -/
theorem cfaEquiv_blue {m n : ℕ} (img : Matrix (Fin m) (Fin n) (BitVec 8 × BitVec 8 × BitVec 8))
    (i : Fin m) (j : Fin n) :
    (cfaEquiv m n img).blue i j = (img i j).2.2 := by
  rfl

/-- Stage 1: derives the Secret Originality Identifier (`SOI`) key from a camera identifier via a
hash function and key-extraction map (Section 2, Stage 1). -/
def deriveSOI {CameraID Digest Key : Type*} (hash : CameraID → Digest) (extractKey : Digest → Key)
    (camID : CameraID) : Key :=
  extractKey (hash camID)

/-- Distinct camera identifiers yield distinct `SOI` keys whenever both the hash and key-extraction
maps are injective. -/
theorem deriveSOI_injective {CameraID Digest Key : Type*} {hash : CameraID → Digest}
    {extractKey : Digest → Key} (hHash : Function.Injective hash)
    (hExt : Function.Injective extractKey) :
    Function.Injective (deriveSOI hash extractKey) :=
  hExt.comp hHash

/-- Stage 3 (step 1): pixelwise XOR of the Green (`GM`) and Blue (`BM`) channel matrices
(Section 2, Stage 3). -/
def gbXor {m n : ℕ} (img : RGBImage m n) : Matrix (Fin m) (Fin n) (BitVec 8) :=
  Matrix.of fun i j ↦ img.green i j ^^^ img.blue i j

/-- Entrywise evaluation of `gbXor`. -/
theorem gbXor_apply {m n : ℕ} (img : RGBImage m n) (i : Fin m) (j : Fin n) :
    gbXor img i j = img.green i j ^^^ img.blue i j :=
  Matrix.of_apply _ i j

/-- Modifying only the Red channel leaves `gbXor` unchanged. -/
theorem gbXor_eq_of_green_blue_eq {m n : ℕ} {img₁ img₂ : RGBImage m n}
    (hg : img₁.green = img₂.green) (hb : img₁.blue = img₂.blue) :
    gbXor img₁ = gbXor img₂ := by
  ext i j
  rw [gbXor_apply, gbXor_apply, hg, hb]

/-- XORing both the Green and Blue channels by the same mask `δ` leaves `gbXor` identically
invariant: `(g ^^^ δ) ^^^ (b ^^^ δ) = g ^^^ b`. -/
theorem gbXor_xor_mask_invariant {m n : ℕ} (img₁ img₂ : RGBImage m n)
    (δ : Matrix (Fin m) (Fin n) (BitVec 8))
    (hg : ∀ i j, img₂.green i j = img₁.green i j ^^^ δ i j)
    (hb : ∀ i j, img₂.blue i j = img₁.blue i j ^^^ δ i j) :
    gbXor img₂ = gbXor img₁ := by
  refine Matrix.ext fun i j ↦ ?_
  rw [gbXor_apply, gbXor_apply, hg i j, hb i j]
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  simp only [BitVec.getLsbD_xor]
  cases (img₁.green i j).getLsbD k <;> cases (img₁.blue i j).getLsbD k <;>
    cases (δ i j).getLsbD k <;> rfl

/-- Changing a single Green pixel while keeping Blue fixed strictly changes `gbXor` at that
pixel. -/
theorem gbXor_ne_of_green_change {m n : ℕ} {img₁ img₂ : RGBImage m n} {i : Fin m} {j : Fin n}
    (hg : img₁.green i j ≠ img₂.green i j) (hb : img₁.blue i j = img₂.blue i j) :
    gbXor img₁ i j ≠ gbXor img₂ i j := by
  intro hEq
  rw [gbXor_apply, gbXor_apply, hb] at hEq
  apply hg
  have h1 := congrArg (· ^^^ img₂.blue i j) hEq
  simpa [BitVec.xor_assoc] using h1

/-- Changing a single Blue pixel while keeping Green fixed strictly changes `gbXor` at that
pixel. -/
theorem gbXor_ne_of_blue_change {m n : ℕ} {img₁ img₂ : RGBImage m n} {i : Fin m} {j : Fin n}
    (hg : img₁.green i j = img₂.green i j) (hb : img₁.blue i j ≠ img₂.blue i j) :
    gbXor img₁ i j ≠ gbXor img₂ i j := by
  intro hEq
  rw [gbXor_apply, gbXor_apply, hg] at hEq
  apply hb
  have h1 := congrArg (img₂.green i j ^^^ ·) hEq
  simpa [← BitVec.xor_assoc] using h1

/-- Bit-index bijection identifying a `4 × 4` block of 8-bit bytes with 128 bit positions. -/
def blockBitEquiv : (Fin 4 × Fin 4 × Fin 8) ≃ Fin 128 where
  toFun p := ⟨32 * p.1.val + 8 * p.2.1.val + p.2.2.val, by omega⟩
  invFun k := (⟨k.val / 32, by omega⟩, ⟨(k.val % 32) / 8, by omega⟩, ⟨k.val % 8, by omega⟩)
  left_inv p := by
    rcases p with ⟨r, c, b⟩
    ext <;> dsimp <;> omega
  right_inv k := by
    ext
    dsimp
    omega

/-- Exact packing equivalence between a `4 × 4` block of 8-bit pixel bytes (16 bytes) and a 128-bit
AES block (`BitVec 128`, Section 2, Stage 3). -/
def blockPackEquiv : Matrix (Fin 4) (Fin 4) (BitVec 8) ≃ BitVec 128 where
  toFun blk :=
    Cslib.BitString.equivBitVec fun k : Fin 128 ↦
      let p := blockBitEquiv.symm k
      (blk p.1 p.2.1).getLsbD p.2.2.val
  invFun v :=
    Matrix.of fun r c ↦
      Cslib.BitString.equivBitVec fun b : Fin 8 ↦
        v.getLsbD (blockBitEquiv (r, c, b)).val
  left_inv blk := by
    refine Matrix.ext fun r c ↦ ?_
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have h1 := Cslib.BitString.getLsbD_equivBitVec
      (fun b' : Fin 8 ↦
        (Cslib.BitString.equivBitVec fun k : Fin 128 ↦
          let p := blockBitEquiv.symm k
          (blk p.1 p.2.1).getLsbD p.2.2.val).getLsbD (blockBitEquiv (r, c, b')).val)
      ⟨b, hb⟩
    dsimp only
    rw [Matrix.of_apply, h1]
    have h2 := Cslib.BitString.getLsbD_equivBitVec
      (fun k : Fin 128 ↦
        let p := blockBitEquiv.symm k
        (blk p.1 p.2.1).getLsbD p.2.2.val)
      (blockBitEquiv (r, c, ⟨b, hb⟩))
    rw [h2]
    simp
  right_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have h1 := Cslib.BitString.getLsbD_equivBitVec
      (fun k' : Fin 128 ↦
        let p := blockBitEquiv.symm k'
        (Matrix.of fun r c ↦
          Cslib.BitString.equivBitVec fun b : Fin 8 ↦
            v.getLsbD (blockBitEquiv (r, c, b)).val) p.1 p.2.1 |>.getLsbD p.2.2.val)
      ⟨k, hk⟩
    rw [h1]
    dsimp only
    rw [Matrix.of_apply]
    have h2 := Cslib.BitString.getLsbD_equivBitVec
      (fun b : Fin 8 ↦
        v.getLsbD (blockBitEquiv ((blockBitEquiv.symm ⟨k, hk⟩).1,
          (blockBitEquiv.symm ⟨k, hk⟩).2.1, b)).val)
      (blockBitEquiv.symm ⟨k, hk⟩).2.2
    rw [h2]
    have h3 : blockBitEquiv ((blockBitEquiv.symm ⟨k, hk⟩).1,
        (blockBitEquiv.symm ⟨k, hk⟩).2.1, (blockBitEquiv.symm ⟨k, hk⟩).2.2) = ⟨k, hk⟩ := by
      exact blockBitEquiv.apply_symm_apply ⟨k, hk⟩
    rw [h3]

/-- Splits an index of length `4 * k` into its tile index `Fin k` and within-tile offset
`Fin 4`. -/
def tileIndexEquiv (k : ℕ) : Fin (4 * k) ≃ Fin k × Fin 4 where
  toFun idx := (⟨idx.val / 4, by omega⟩, ⟨idx.val % 4, by omega⟩)
  invFun p := ⟨4 * p.1.val + p.2.val, by omega⟩
  left_inv idx := by
    ext
    dsimp
    omega
  right_inv p := by
    rcases p with ⟨q, r⟩
    ext <;> dsimp <;> omega

/-- Equivalence partitioning a `(4 * mb) × (4 * nb)` matrix of bytes into an `mb × nb` grid of
`4 × 4` byte tiles. -/
def matrixTileEquiv (mb nb : ℕ) :
    Matrix (Fin (4 * mb)) (Fin (4 * nb)) (BitVec 8) ≃
      (Fin mb × Fin nb → Matrix (Fin 4) (Fin 4) (BitVec 8)) where
  toFun M tile :=
    Matrix.of fun r c ↦ M ((tileIndexEquiv mb).symm (tile.1, r))
      ((tileIndexEquiv nb).symm (tile.2, c))
  invFun T :=
    Matrix.of fun i j ↦
      let pi := tileIndexEquiv mb i
      let pj := tileIndexEquiv nb j
      T (pi.1, pj.1) pi.2 pj.2
  left_inv M := by
    ext i j
    simp [Matrix.of_apply]
  right_inv T := by
    funext tile
    ext r c
    simp [Matrix.of_apply]

/-- Lifts a 128-bit block cipher permutation `enc : Equiv.Perm (BitVec 128)` (such as AES-128
with a fixed key `SOI`) to a permutation of `(4 * mb) × (4 * nb)` byte matrices operating
independently on each `4 × 4`-pixel (128-bit) block (Section 2, Stage 3). -/
def encryptBlockMatrixPerm {mb nb : ℕ} (enc : Equiv.Perm (BitVec 128)) :
    Equiv.Perm (Matrix (Fin (4 * mb)) (Fin (4 * nb)) (BitVec 8)) :=
  let blockPerm : Equiv.Perm (Matrix (Fin 4) (Fin 4) (BitVec 8)) :=
    blockPackEquiv.trans (enc.trans blockPackEquiv.symm)
  let tiledPerm : Equiv.Perm (Fin mb × Fin nb → Matrix (Fin 4) (Fin 4) (BitVec 8)) :=
    Equiv.piCongrRight fun _ ↦ blockPerm
  (matrixTileEquiv mb nb).trans (tiledPerm.trans (matrixTileEquiv mb nb).symm)

/-- Extracting tile `tile` from `encryptBlockMatrixPerm enc M` equals applying `enc` to the
corresponding `4 × 4` tile of `M`. -/
theorem matrixTileEquiv_encryptBlockMatrixPerm {mb nb : ℕ} (enc : Equiv.Perm (BitVec 128))
    (M : Matrix (Fin (4 * mb)) (Fin (4 * nb)) (BitVec 8)) (tile : Fin mb × Fin nb) :
    matrixTileEquiv mb nb (encryptBlockMatrixPerm enc M) tile =
      blockPackEquiv.symm (enc (blockPackEquiv (matrixTileEquiv mb nb M tile))) := by
  simp [encryptBlockMatrixPerm]

/-- Reading entry `(r, c)` of the tile corresponding to pixel `(i₀, j₀)` recovers `M i₀ j₀`. -/
theorem matrixTileEquiv_pixel {mb nb : ℕ}
    (M : Matrix (Fin (4 * mb)) (Fin (4 * nb)) (BitVec 8))
    (i₀ : Fin (4 * mb)) (j₀ : Fin (4 * nb)) :
    matrixTileEquiv mb nb M ((tileIndexEquiv mb i₀).1, (tileIndexEquiv nb j₀).1)
      (tileIndexEquiv mb i₀).2 (tileIndexEquiv nb j₀).2 = M i₀ j₀ := by
  simp [matrixTileEquiv]

/-- Least Significant Bit (LSB) plane index (`k = 0`, pixel weight `2^0 = 1`). -/
def lsbBit : Fin 8 := ⟨0, by decide⟩

/-- Fourth-bit (`#4-SB`) plane index (`k = 3`, pixel weight `2^3 = 8`). -/
def fourthBit : Fin 8 := ⟨3, by decide⟩

/-- Most Significant Bit (MSB) plane index (`k = 7`, pixel weight `2^7 = 128`). -/
def msbBit : Fin 8 := ⟨7, by decide⟩

/-- Value of `lsbBit` as a natural number. -/
@[simp]
theorem lsbBit_val : lsbBit.val = 0 := by rfl

/-- Value of `fourthBit` as a natural number. -/
@[simp]
theorem fourthBit_val : fourthBit.val = 3 := by rfl

/-- Value of `msbBit` as a natural number. -/
@[simp]
theorem msbBit_val : msbBit.val = 7 := by rfl

/-- Replaces bit plane `k` of an 8-bit pixel byte `x` with boolean `b`, leaving all other 7 bits
unchanged (Section 2, Stage 4). -/
def setBit (k : Fin 8) (x : BitVec 8) (b : Bool) : BitVec 8 :=
  Cslib.BitString.equivBitVec fun i : Fin 8 ↦ if i = k then b else x.getLsbD i.val

/-- Reading any bit `i` of `setBit k x b`. -/
theorem setBit_getLsbD (k i : Fin 8) (x : BitVec 8) (b : Bool) :
    (setBit k x b).getLsbD i.val = if i = k then b else x.getLsbD i.val := by
  exact Cslib.BitString.getLsbD_equivBitVec _ i

/-- Reading the modified bit plane `k` of `setBit k x b` always returns `b`. -/
theorem setBit_getLsbD_self (k : Fin 8) (x : BitVec 8) (b : Bool) :
    (setBit k x b).getLsbD k.val = b := by
  rw [setBit_getLsbD]
  simp

/-- Reading any bit plane `i ≠ k` of `setBit k x b` returns the original bit of `x`. -/
theorem setBit_getLsbD_ne {k i : Fin 8} (h : i ≠ k) (x : BitVec 8) (b : Bool) :
    (setBit k x b).getLsbD i.val = x.getLsbD i.val := by
  rw [setBit_getLsbD]
  simp [h]

/-- Setting bit `k` to its existing value leaves `x` unchanged. -/
theorem setBit_eq_self {k : Fin 8} {x : BitVec 8} {b : Bool} (h : x.getLsbD k.val = b) :
    setBit k x b = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [setBit_getLsbD k ⟨i, hi⟩ x b]
  split_ifs with hik
  · subst hik
    exact h.symm
  · rfl

/-- Setting bit `k` twice retains only the second value. -/
@[simp]
theorem setBit_setBit_same (k : Fin 8) (x : BitVec 8) (b₁ b₂ : Bool) :
    setBit k (setBit k x b₁) b₂ = setBit k x b₂ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [setBit_getLsbD k ⟨i, hi⟩ _ b₂, setBit_getLsbD k ⟨i, hi⟩ x b₂]
  split_ifs with hik
  · rfl
  · exact setBit_getLsbD_ne hik x b₁

/-- Setting two distinct bit planes commutes. -/
theorem setBit_comm {k₁ k₂ : Fin 8} (h : k₁ ≠ k₂) (x : BitVec 8) (b₁ b₂ : Bool) :
    setBit k₁ (setBit k₂ x b₂) b₁ = setBit k₂ (setBit k₁ x b₁) b₂ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hl : (setBit k₁ (setBit k₂ x b₂) b₁).getLsbD i =
      if (⟨i, hi⟩ : Fin 8) = k₁ then b₁
      else if (⟨i, hi⟩ : Fin 8) = k₂ then b₂ else x.getLsbD i := by
    rw [setBit_getLsbD k₁ ⟨i, hi⟩, setBit_getLsbD k₂ ⟨i, hi⟩]
  have hr : (setBit k₂ (setBit k₁ x b₁) b₂).getLsbD i =
      if (⟨i, hi⟩ : Fin 8) = k₂ then b₂
      else if (⟨i, hi⟩ : Fin 8) = k₁ then b₁ else x.getLsbD i := by
    rw [setBit_getLsbD k₂ ⟨i, hi⟩, setBit_getLsbD k₁ ⟨i, hi⟩]
  rw [hl, hr]
  split_ifs with h1 h2 h2'
  · exact absurd (h1.symm.trans h2) h
  · rfl
  · rfl
  · rfl

private theorem nat_eq_sum_testBit (w : ℕ) :
    ∀ n : ℕ, n < 2 ^ w →
      n = ∑ i : Fin w, if n.testBit i.val then 2 ^ i.val else 0 := by
  induction w with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    simp [this]
  | succ w ih =>
    intro n hn
    rw [Fin.sum_univ_succ]
    have hdiv : n / 2 < 2 ^ w := by
      rw [pow_succ'] at hn
      omega
    have hrec := ih (n / 2) hdiv
    have htest : ∀ i : Fin w, n.testBit i.succ.val = (n / 2).testBit i.val := by
      intro i
      exact Nat.testBit_succ n i.val
    simp_rw [htest, Fin.val_succ, pow_succ']
    have hmul : (∑ i : Fin w, if (n / 2).testBit i.val then 2 * 2 ^ i.val else 0) =
        2 * ∑ i : Fin w, if (n / 2).testBit i.val then 2 ^ i.val else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hmul, ← hrec]
    simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
    by_cases hmod : n % 2 = 1
    · have hb : decide (n % 2 = 1) = true := by simp [hmod]
      rw [hb]
      simp only [↓reduceIte]
      omega
    · have hmod0 : n % 2 = 0 := by omega
      have hb : decide (n % 2 = 1) = false := by simp [hmod0]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

/-- Binary positional expansion of an 8-bit pixel value `x.toNat`. -/
theorem bitVec8_toNat_eq_sum (x : BitVec 8) :
    x.toNat = ∑ i : Fin 8, if x.getLsbD i.val then 2 ^ i.val else 0 := by
  have h := nat_eq_sum_testBit 8 x.toNat x.isLt
  simpa [BitVec.getLsbD] using h

/-- Signed real-valued change produced by replacing bit `k` of `x` with `b`. -/
theorem setBit_toNat_sub (k : Fin 8) (x : BitVec 8) (b : Bool) :
    ((setBit k x b).toNat : ℝ) - (x.toNat : ℝ) =
      (if b then (2 : ℝ) ^ k.val else 0) -
        (if x.getLsbD k.val then (2 : ℝ) ^ k.val else 0) := by
  rw [bitVec8_toNat_eq_sum (setBit k x b), bitVec8_toNat_eq_sum x]
  push_cast
  have hsum1 :
      (∑ i : Fin 8, if (setBit k x b).getLsbD i.val then (2 : ℝ) ^ i.val else 0) =
        (if b then (2 : ℝ) ^ k.val else 0) +
          ∑ i ∈ Finset.univ.erase k,
            if x.getLsbD i.val then (2 : ℝ) ^ i.val else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), setBit_getLsbD_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [setBit_getLsbD_ne (Finset.ne_of_mem_erase hi)]
  have hsum2 :
      (∑ i : Fin 8, if x.getLsbD i.val then (2 : ℝ) ^ i.val else 0) =
        (if x.getLsbD k.val then (2 : ℝ) ^ k.val else 0) +
          ∑ i ∈ Finset.univ.erase k,
            if x.getLsbD i.val then (2 : ℝ) ^ i.val else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [hsum1, hsum2]
  ring

/-- Exact absolute pixel error of replacing bit `k` of `x` with `b`: `0` if unchanged, `2^k` if
flipped. -/
theorem abs_setBit_toNat_sub (k : Fin 8) (x : BitVec 8) (b : Bool) :
    |((setBit k x b).toNat : ℝ) - (x.toNat : ℝ)| =
      if x.getLsbD k.val = b then 0 else (2 : ℝ) ^ k.val := by
  rw [setBit_toNat_sub]
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ k.val := by positivity
  cases hx : x.getLsbD k.val <;> cases b <;> simp [abs_of_nonneg hnn]

/-- Exact squared pixel error of replacing bit `k` of `x` with `b`: `0` if unchanged, `4^k` if
flipped. -/
theorem sq_setBit_toNat_sub (k : Fin 8) (x : BitVec 8) (b : Bool) :
    (((setBit k x b).toNat : ℝ) - (x.toNat : ℝ)) ^ 2 =
      if x.getLsbD k.val = b then 0 else (4 : ℝ) ^ k.val := by
  have h4 : ((2 : ℝ) ^ k.val) ^ 2 = (4 : ℝ) ^ k.val := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [← sq_abs, abs_setBit_toNat_sub]
  split_ifs <;> simp [h4]

/-- Stage 4: substitutes bit plane `k` of the Red channel matrix `rm` pixel-by-pixel with the
boolean matrix `bits` to produce the Modified Matrix (`MM`, Section 2, Stage 4). -/
def substChannel {m n : ℕ} (k : Fin 8) (rm : Matrix (Fin m) (Fin n) (BitVec 8))
    (bits : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin m) (Fin n) (BitVec 8) :=
  Matrix.of fun i j ↦ setBit k (rm i j) (bits i j)

/-- Entrywise evaluation of `substChannel`. -/
theorem substChannel_apply {m n : ℕ} (k : Fin 8) (rm : Matrix (Fin m) (Fin n) (BitVec 8))
    (bits : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) :
    substChannel k rm bits i j = setBit k (rm i j) (bits i j) :=
  Matrix.of_apply _ i j

/-- Extracts the per-pixel authentication bit matrix from the encrypted `GM ⊕ BM` cipher matrix
(Section 2, Stages 3–4). -/
def authBits {m n : ℕ} {Key : Type*}
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) :
    Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j ↦ extractBit (cipher key (gbXor img) i j)

/-- Entrywise evaluation of `authBits`. -/
theorem authBits_apply {m n : ℕ} {Key : Type*}
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) (i : Fin m) (j : Fin n) :
    authBits cipher extractBit key img i j = extractBit (cipher key (gbXor img) i j) :=
  Matrix.of_apply _ i j

/-- Full 5-stage Triple Hybrid Image Protection map (Section 2, Stages 1–5 of `arXiv:2110.09520`):
computes `CM = cipher key (GM ⊕ BM)`, embeds `authBits` into bit plane `k` of `RM` to produce
`MM`, and demosaics `(MM, GM, BM)` into the protected RGB image. -/
def protectImage {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) : RGBImage m n where
  red := substChannel k img.red (authBits cipher extractBit key img)
  green := img.green
  blue := img.blue

/-- Red channel of `protectImage`. -/
theorem protectImage_red {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) :
    (protectImage k cipher extractBit key img).red =
      substChannel k img.red (authBits cipher extractBit key img) := by
  rfl

/-- `protectImage` leaves the Green channel unmodified. -/
@[simp]
theorem protectImage_green {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) :
    (protectImage k cipher extractBit key img).green = img.green := by
  rfl

/-- `protectImage` leaves the Blue channel unmodified. -/
@[simp]
theorem protectImage_blue {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) :
    (protectImage k cipher extractBit key img).blue = img.blue := by
  rfl

/-- Tamper-detection verifier induced by the 5-stage protection scheme: recomputes `CM` from the
received image's Green and Blue channels using `key` and checks whether bit plane `k` of every
Red pixel matches the expected authentication bit. -/
def verifyImage {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) : Prop :=
  ∀ i j, (img.red i j).getLsbD k.val = authBits cipher extractBit key img i j

/-- Characterization of `verifyImage`. -/
theorem verifyImage_iff {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) :
    verifyImage k cipher extractBit key img ↔
      ∀ i j, (img.red i j).getLsbD k.val = authBits cipher extractBit key img i j := by
  rfl

instance {m n : ℕ} {Key : Type*} (k : Fin 8)
    (cipher : Key → Matrix (Fin m) (Fin n) (BitVec 8) → Matrix (Fin m) (Fin n) (BitVec 8))
    (extractBit : BitVec 8 → Bool) (key : Key) (img : RGBImage m n) :
    Decidable (verifyImage k cipher extractBit key img) :=
  let _ : ∀ i : Fin m,
      Decidable (∀ j : Fin n,
        (img.red i j).getLsbD k.val = authBits cipher extractBit key img i j) :=
    fun _ ↦ Fintype.decidableForallFintype
  let _ : Decidable (∀ i j, (img.red i j).getLsbD k.val = authBits cipher extractBit key img i j) :=
    Fintype.decidableForallFintype
  decidable_of_iff
    (∀ i j, (img.red i j).getLsbD k.val = authBits cipher extractBit key img i j)
    (verifyImage_iff k cipher extractBit key img).symm

/-- Number of pixels `(i, j)` where bit plane `k` of `rm i j` differs from `bits i j`. -/
def flipCount {m n : ℕ} (k : Fin 8) (rm : Matrix (Fin m) (Fin n) (BitVec 8))
    (bits : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n ↦ (rm p.1 p.2).getLsbD k.val ≠ bits p.1 p.2).card

/-- Fraction of pixels whose bit plane `k` is flipped by substituting `bits` into `rm`. -/
noncomputable def flipFrac {m n : ℕ} (k : Fin 8) (rm : Matrix (Fin m) (Fin n) (BitVec 8))
    (bits : Matrix (Fin m) (Fin n) Bool) : ℝ :=
  (flipCount k rm bits : ℝ) / ((m * n : ℕ) : ℝ)

/-- `flipCount` equals the sum of pixelwise flip indicators. -/
theorem flipCount_eq_sum {m n : ℕ} (k : Fin 8) (rm : Matrix (Fin m) (Fin n) (BitVec 8))
    (bits : Matrix (Fin m) (Fin n) Bool) :
    (flipCount k rm bits : ℝ) =
      ∑ p : Fin m × Fin n, if (rm p.1 p.2).getLsbD k.val = bits p.1 p.2 then (0 : ℝ) else 1 := by
  unfold flipCount
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases (rm p.1 p.2).getLsbD k.val = bits p.1 p.2 <;> simp

/-- `flipCount` is at most the total number of pixels `m * n`. -/
theorem flipCount_le {m n : ℕ} (k : Fin 8) (rm : Matrix (Fin m) (Fin n) (BitVec 8))
    (bits : Matrix (Fin m) (Fin n) Bool) :
    flipCount k rm bits ≤ m * n := by
  calc
    flipCount k rm bits ≤ (Finset.univ : Finset (Fin m × Fin n)).card :=
      Finset.card_filter_le _ _
    _ = m * n := by simp

/-- `flipFrac` is nonnegative. -/
theorem flipFrac_nonneg {m n : ℕ} (k : Fin 8) (rm : Matrix (Fin m) (Fin n) (BitVec 8))
    (bits : Matrix (Fin m) (Fin n) Bool) :
    0 ≤ flipFrac k rm bits := by
  unfold flipFrac
  positivity

/-- `flipFrac` is at most `1`. -/
theorem flipFrac_le_one {m n : ℕ} (k : Fin 8) (rm : Matrix (Fin m) (Fin n) (BitVec 8))
    (bits : Matrix (Fin m) (Fin n) Bool) :
    flipFrac k rm bits ≤ 1 := by
  unfold flipFrac
  by_cases hmn : m * n = 0
  · simp [hmn]
  · have hpos : (0 : ℝ) < ((m * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmn)
    rw [div_le_one hpos]
    exact_mod_cast flipCount_le k rm bits

/-- `flipFrac` is strictly positive if and only if `0 < flipCount` (for nonempty images). -/
theorem flipFrac_pos_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : Fin 8)
    (rm : Matrix (Fin m) (Fin n) (BitVec 8)) (bits : Matrix (Fin m) (Fin n) Bool) :
    0 < flipFrac k rm bits ↔ 0 < flipCount k rm bits := by
  unfold flipFrac
  have hpos : (0 : ℝ) < ((m * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm hn)
  rw [div_pos_iff_of_pos_right hpos]
  exact Nat.cast_pos

/-- Formula relating `flipFrac` to `flipCount`. -/
theorem flipFrac_eq {m n : ℕ} (k : Fin 8) (rm : Matrix (Fin m) (Fin n) (BitVec 8))
    (bits : Matrix (Fin m) (Fin n) Bool) :
    flipFrac k rm bits = (flipCount k rm bits : ℝ) / ((m * n : ℕ) : ℝ) := by
  rfl

/-- Exact combinatorial identity: over all `2^(m * n)` binary authentication matrices `bits`,
twice the total number of flipped pixels equals `(m * n) * 2^(m * n)`. -/
theorem two_mul_sum_flipCount {m n : ℕ} (k : Fin 8) (rm : Matrix (Fin m) (Fin n) (BitVec 8)) :
    2 * ∑ bits : Matrix (Fin m) (Fin n) Bool, flipCount k rm bits =
      m * n * 2 ^ (m * n) := by
  have hswap :
      ∑ bits : Matrix (Fin m) (Fin n) Bool, flipCount k rm bits =
        ∑ p : Fin m × Fin n,
          (Finset.univ.filter fun bits : Matrix (Fin m) (Fin n) Bool ↦
            (rm p.1 p.2).getLsbD k.val ≠ bits p.1 p.2).card := by
    simp only [flipCount, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, Finset.mul_sum]
  have hpixel : ∀ p : Fin m × Fin n,
      2 * (Finset.univ.filter fun bits : Matrix (Fin m) (Fin n) Bool ↦
        (rm p.1 p.2).getLsbD k.val ≠ bits p.1 p.2).card = 2 ^ (m * n) := by
    intro p
    let flipAt : Matrix (Fin m) (Fin n) Bool ≃ Matrix (Fin m) (Fin n) Bool :=
      { toFun := fun bits ↦
          Matrix.of fun i j ↦ if (i, j) = p then !bits i j else bits i j
        invFun := fun bits ↦
          Matrix.of fun i j ↦ if (i, j) = p then !bits i j else bits i j
        left_inv := fun bits ↦ by
          ext i j
          simp only [Matrix.of_apply]
          split_ifs <;> simp
        right_inv := fun bits ↦ by
          ext i j
          simp only [Matrix.of_apply]
          split_ifs <;> simp }
    have hcomp :
        (Finset.univ.filter fun bits : Matrix (Fin m) (Fin n) Bool ↦
          (rm p.1 p.2).getLsbD k.val ≠ bits p.1 p.2).card =
        (Finset.univ.filter fun bits : Matrix (Fin m) (Fin n) Bool ↦
          (rm p.1 p.2).getLsbD k.val = bits p.1 p.2).card := by
      refine Finset.card_bij (fun bits _ ↦ flipAt bits) ?_ ?_ ?_
      · intro bits hbits
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbits ⊢
        simp only [flipAt, Equiv.coe_fn_mk, Matrix.of_apply, ↓reduceIte]
        cases hr : (rm p.1 p.2).getLsbD k.val <;> cases hb : bits p.1 p.2 <;> simp_all
      · intro b₁ _ b₂ _ h
        exact flipAt.injective h
      · intro bits hbits
        refine ⟨flipAt bits, ?_, flipAt.left_inv bits⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbits ⊢
        simp only [flipAt, Equiv.coe_fn_mk, Matrix.of_apply, ↓reduceIte]
        cases hr : (rm p.1 p.2).getLsbD k.val <;> cases hb : bits p.1 p.2 <;> simp_all
    have hpart :
        (Finset.univ.filter fun bits : Matrix (Fin m) (Fin n) Bool ↦
          (rm p.1 p.2).getLsbD k.val ≠ bits p.1 p.2).card +
        (Finset.univ.filter fun bits : Matrix (Fin m) (Fin n) Bool ↦
          (rm p.1 p.2).getLsbD k.val = bits p.1 p.2).card =
        Fintype.card (Matrix (Fin m) (Fin n) Bool) := by
      have hdisj : Disjoint
          (Finset.univ.filter fun bits : Matrix (Fin m) (Fin n) Bool ↦
            (rm p.1 p.2).getLsbD k.val ≠ bits p.1 p.2)
          (Finset.univ.filter fun bits : Matrix (Fin m) (Fin n) Bool ↦
            (rm p.1 p.2).getLsbD k.val = bits p.1 p.2) := by
        rw [Finset.disjoint_filter]
        intro bits _ hne heq
        exact hne heq
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion :
          (Finset.univ.filter fun bits : Matrix (Fin m) (Fin n) Bool ↦
            (rm p.1 p.2).getLsbD k.val ≠ bits p.1 p.2) ∪
          (Finset.univ.filter fun bits : Matrix (Fin m) (Fin n) Bool ↦
            (rm p.1 p.2).getLsbD k.val = bits p.1 p.2) = Finset.univ := by
        ext bits
        simp [ne_eq, em']
      rw [hunion, Finset.card_univ]
    have hcard : Fintype.card (Matrix (Fin m) (Fin n) Bool) = 2 ^ (m * n) := by
      change Fintype.card (Fin m → Fin n → Bool) = 2 ^ (m * n)
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_fin, ← pow_mul, mul_comm]
    omega
  simp_rw [hpixel]
  simp [Finset.sum_const, smul_eq_mul]

end Papers.arxiv_2110_09520
