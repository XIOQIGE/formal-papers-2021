module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad M. Nagm, Khaled Y. Youssef, Mohammad
   I. Youssef, "Architecture of Network Camera Photo Authentication Scheme using Steganography
   Approach", arXiv:2110.01058, https://arxiv.org/abs/2110.01058. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.ShannonCiphers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Defs

/-!
# Symmetric Cipher Stages: Caesar Shift Cipher and Hill Cipher (Sections 2.2, 2.5, 2.7, 3, 4)

This module formalizes the two classical symmetric encryption primitives appearing in
`arXiv:2110.01058`:

1. **Caesar shift cipher** (used in the proposed Send/Receive pipeline of Section 3 and the
   simulation of Section 4), formalized both algebraically over `ZMod n` (connected to
   `Cslib.Crypto.Protocols.PerfectSecrecy.additiveOTP`) and concretely on `Cslib.Crypto.Byte`
   sequences (`Fin 256`).
2. **Hill cipher modulo 26** (reviewed in Section 2.7, citing [4]), formalized over
   `Matrix (Fin 3) (Fin 3) (ZMod 26)` using Mathlib's nonsingular matrix inverse.

## Main definitions

* `Papers.arxiv_2110_01058.caesarShiftEncrypt`, `caesarShiftDecrypt`, `caesarShiftEquiv`:
  Caesar shift encryption and decryption on `ZMod n`.
* `Papers.arxiv_2110_01058.caesarByteEncrypt`, `caesarByteDecrypt`,
  `caesarEncryptBytes`, `caesarDecryptBytes`: byte-level Caesar cipher on `Cslib.Crypto.Byte`.
* `Papers.arxiv_2110_01058.hillEncrypt`, `hillDecrypt`, `hillEncryptRow`, `hillDecryptRow`:
  `3 × 3` Hill cipher over `ZMod 26` in column-vector (`C = K P`) and row-vector (`C = P K`)
  conventions.

## Main results

* `caesarDecryptBytes_caesarEncryptBytes`, `caesarEncryptBytes_caesarDecryptBytes`: exact
  round-trip invertibility of byte-stream Caesar encryption.
* `caesarByteKeyFromPair_encrypt`, `caesarShift_sub_invariant`: single-pair known-plaintext key
  recovery and difference invariance for multi-symbol Caesar encryption.
* `caesarOneSymbol_perfectlySecret`: one-symbol shift encryption over `ZMod 26` coincides with
  `Cslib.Crypto.Protocols.PerfectSecrecy.additiveOTP (ZMod 26)` and is perfectly secret.
* `hillDecrypt_hillEncrypt`, `hillEncrypt_hillDecrypt`, `hill_isUnit_det_iff_coprime`:
  invertibility of the `3 × 3` Hill cipher modulo 26 precisely when `Nat.Coprime K.det.val 26`.
* `hill_row_vs_col_ne`: witness showing the column-vector (`K P`) and row-vector (`P K`) formulas
  written side-by-side in Section 2.7 do not coincide on general invertible keys.
* `sec4_plaintext_ciphertext_length_mismatch`: formal check that the plaintext and ciphertext
  strings printed in Section 4 have unequal lengths (`27 ≠ 73`).
-/

public section

namespace Papers.arxiv_2110_01058

open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy

/-! ### Caesar shift cipher -/

section CaesarZMod

/-- Modular Caesar shift encryption over `ZMod n`: `E_k(m) = m + k`. -/
@[expose] def caesarShiftEncrypt {n : ℕ} (k m : ZMod n) : ZMod n :=
  m + k

/-- Modular Caesar shift decryption over `ZMod n`: `D_k(c) = c - k`. -/
@[expose] def caesarShiftDecrypt {n : ℕ} (k c : ZMod n) : ZMod n :=
  c - k

/-- Decrypting a Caesar-encrypted symbol over `ZMod n` recovers the plaintext symbol. -/
@[simp] theorem caesarShiftDecrypt_encrypt {n : ℕ} (k m : ZMod n) :
    caesarShiftDecrypt k (caesarShiftEncrypt k m) = m :=
  add_sub_cancel_right m k

/-- Encrypting a Caesar-decrypted symbol over `ZMod n` recovers the ciphertext symbol. -/
@[simp] theorem caesarShiftEncrypt_decrypt {n : ℕ} (k c : ZMod n) :
    caesarShiftEncrypt k (caesarShiftDecrypt k c) = c :=
  sub_add_cancel c k

/-- The Caesar shift by key `k` as a bijection on `ZMod n`. -/
def caesarShiftEquiv {n : ℕ} (k : ZMod n) : ZMod n ≃ ZMod n where
  toFun := caesarShiftEncrypt k
  invFun := caesarShiftDecrypt k
  left_inv := caesarShiftDecrypt_encrypt k
  right_inv := caesarShiftEncrypt_decrypt k

/-- Difference invariance of multi-symbol Caesar encryption: any two symbols encrypted under the
same shift key `k` retain the exact modular difference of their plaintexts, independent of `k`. -/
theorem caesarShift_sub_invariant {n : ℕ} (k m₀ m₁ : ZMod n) :
    caesarShiftEncrypt k m₁ - caesarShiftEncrypt k m₀ = m₁ - m₀ := by
  simp [caesarShiftEncrypt]

/-- One-symbol Caesar cipher over `ZMod 26` with a uniformly random key is the additive one-time
pad of `CslibFrontier` and achieves perfect secrecy (contrasting with multi-symbol reuse). -/
theorem caesarOneSymbol_perfectlySecret :
    (additiveOTP (ZMod 26)).PerfectlySecret :=
  additiveOTP_perfectlySecret (ZMod 26)

end CaesarZMod

section CaesarBytes

/-- Byte-level Caesar encryption modulo 256 on `Cslib.Crypto.Byte`. -/
@[expose] def caesarByteEncrypt (k p : Byte) : Byte :=
  ⟨(p.val + k.val) % 256, Nat.mod_lt _ (by decide)⟩

/-- Byte-level Caesar decryption modulo 256 on `Cslib.Crypto.Byte`. -/
@[expose] def caesarByteDecrypt (k c : Byte) : Byte :=
  ⟨(c.val + (256 - k.val)) % 256, Nat.mod_lt _ (by decide)⟩

/-- Recover the Caesar key from a single known plaintext-ciphertext byte pair. -/
@[expose] def caesarByteKeyFromPair (p c : Byte) : Byte :=
  ⟨(c.val + (256 - p.val)) % 256, Nat.mod_lt _ (by decide)⟩

/-- Byte-level Caesar decryption inverts encryption. -/
@[simp] theorem caesarByteDecrypt_encrypt (k p : Byte) :
    caesarByteDecrypt k (caesarByteEncrypt k p) = p := by
  apply Fin.ext
  have hk := k.isLt
  have hp := p.isLt
  simp only [caesarByteDecrypt, caesarByteEncrypt]
  omega

/-- Byte-level Caesar encryption inverts decryption. -/
@[simp] theorem caesarByteEncrypt_decrypt (k c : Byte) :
    caesarByteEncrypt k (caesarByteDecrypt k c) = c := by
  apply Fin.ext
  have hk := k.isLt
  have hc := c.isLt
  simp only [caesarByteDecrypt, caesarByteEncrypt]
  omega

/-- Known-plaintext key recovery for byte-level Caesar encryption: any single `(p, E_k(p))` pair
uniquely determines `k`. -/
@[simp] theorem caesarByteKeyFromPair_encrypt (k p : Byte) :
    caesarByteKeyFromPair p (caesarByteEncrypt k p) = k := by
  apply Fin.ext
  have hk := k.isLt
  have hp := p.isLt
  simp only [caesarByteKeyFromPair, caesarByteEncrypt]
  omega

/-- Byte-stream Caesar encryption applied symbol-by-symbol (`paper.md` Section 3.A). -/
@[expose] def caesarEncryptBytes (k : Byte) (msg : List Byte) : List Byte :=
  msg.map (caesarByteEncrypt k)

/-- Byte-stream Caesar decryption applied symbol-by-symbol (`paper.md` Section 3.B). -/
@[expose] def caesarDecryptBytes (k : Byte) (ct : List Byte) : List Byte :=
  ct.map (caesarByteDecrypt k)

/-- Byte-stream Caesar encryption preserves message length. -/
@[simp] theorem length_caesarEncryptBytes (k : Byte) (msg : List Byte) :
    (caesarEncryptBytes k msg).length = msg.length :=
  List.length_map _

/-- Byte-stream Caesar decryption preserves ciphertext length. -/
@[simp] theorem length_caesarDecryptBytes (k : Byte) (ct : List Byte) :
    (caesarDecryptBytes k ct).length = ct.length :=
  List.length_map _

/-- Exact round-trip decryption of byte-stream Caesar encryption. -/
@[simp] theorem caesarDecryptBytes_caesarEncryptBytes (k : Byte) (msg : List Byte) :
    caesarDecryptBytes k (caesarEncryptBytes k msg) = msg := by
  simp [caesarDecryptBytes, caesarEncryptBytes, Function.comp_def]

/-- Exact round-trip encryption of byte-stream Caesar decryption. -/
@[simp] theorem caesarEncryptBytes_caesarDecryptBytes (k : Byte) (ct : List Byte) :
    caesarEncryptBytes k (caesarDecryptBytes k ct) = ct := by
  simp [caesarDecryptBytes, caesarEncryptBytes, Function.comp_def]

/-- Section 4 printed example discrepancy: the plaintext `"I'm so proud to be Egyptian"` (length 27)
and printed encoded string `"YUUU Ydjuhdqjyedqb Sedvuhudsu ed Secfkjuh Udwyduuhydw qdt coijuci
8YSSUc9"` (length 73) in `paper.md` Section 4 (line 101) have different lengths, so no
length-preserving Caesar cipher relates them. -/
theorem sec4_plaintext_ciphertext_length_mismatch :
    "I'm so proud to be Egyptian".length ≠
      "YUUU Ydjuhdqjyedqb Sedvuhudsu ed Secfkjuh Udwyduuhydw qdt coijuci 8YSSUc9".length := by
  decide

end CaesarBytes

/-! ### Hill cipher modulo 26 (Section 2.7) -/

section HillCipher

/-- `3 × 3` Hill cipher encryption in column-vector form `C = K P` over `ZMod 26`
(`paper.md` Section 2.7, line 83, citing [4]). -/
@[expose] def hillEncrypt (K : Matrix (Fin 3) (Fin 3) (ZMod 26))
    (p : Fin 3 → ZMod 26) : Fin 3 → ZMod 26 :=
  K.mulVec p

/-- `3 × 3` Hill cipher decryption in column-vector form `P = K⁻¹ C` over `ZMod 26`
(`paper.md` Section 2.7, line 84, citing [4]). -/
@[expose] noncomputable def hillDecrypt (K : Matrix (Fin 3) (Fin 3) (ZMod 26))
    (c : Fin 3 → ZMod 26) : Fin 3 → ZMod 26 :=
  K⁻¹.mulVec c

/-- `3 × 3` Hill cipher encryption in row-vector form `C = P K` over `ZMod 26`
(`paper.md` Section 2.7, line 82). -/
@[expose] def hillEncryptRow (p : Fin 3 → ZMod 26)
    (K : Matrix (Fin 3) (Fin 3) (ZMod 26)) : Fin 3 → ZMod 26 :=
  Matrix.vecMul p K

/-- `3 × 3` Hill cipher decryption in row-vector form `P = C K⁻¹` over `ZMod 26`. -/
@[expose] noncomputable def hillDecryptRow (c : Fin 3 → ZMod 26)
    (K : Matrix (Fin 3) (Fin 3) (ZMod 26)) : Fin 3 → ZMod 26 :=
  Matrix.vecMul c K⁻¹

/-- Invertibility criterion for a Hill cipher key matrix over `ZMod 26`: `K.det` is a unit in
`ZMod 26` if and only if `K.det.val` is coprime to `26`. -/
theorem hill_isUnit_det_iff_coprime (K : Matrix (Fin 3) (Fin 3) (ZMod 26)) :
    IsUnit K.det ↔ K.det.val.Coprime 26 := by
  have h := ZMod.isUnit_iff_coprime K.det.val 26
  simpa only [ZMod.natCast_zmod_val] using h

/-- **Hill Cipher Decryption Correctness (Column Convention, Section 2.7)**: whenever `K.det` is
a unit in `ZMod 26`, `D_K(E_K(p)) = K⁻¹ (K p) = p`. -/
theorem hillDecrypt_hillEncrypt {K : Matrix (Fin 3) (Fin 3) (ZMod 26)} (hK : IsUnit K.det)
    (p : Fin 3 → ZMod 26) :
    hillDecrypt K (hillEncrypt K p) = p := by
  simp only [hillDecrypt, hillEncrypt, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K hK,
    Matrix.one_mulVec]

/-- **Hill Cipher Surjectivity / Right Inverse (Column Convention)**: whenever `K.det` is a unit
in `ZMod 26`, `E_K(D_K(c)) = K (K⁻¹ c) = c`. -/
theorem hillEncrypt_hillDecrypt {K : Matrix (Fin 3) (Fin 3) (ZMod 26)} (hK : IsUnit K.det)
    (c : Fin 3 → ZMod 26) :
    hillEncrypt K (hillDecrypt K c) = c := by
  simp only [hillDecrypt, hillEncrypt, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hK,
    Matrix.one_mulVec]

/-- **Hill Cipher Decryption Correctness (Row Convention)**: whenever `K.det` is a unit in
`ZMod 26`, `(p K) K⁻¹ = p`. -/
theorem hillDecryptRow_hillEncryptRow {K : Matrix (Fin 3) (Fin 3) (ZMod 26)} (hK : IsUnit K.det)
    (p : Fin 3 → ZMod 26) :
    hillDecryptRow (hillEncryptRow p K) K = p := by
  simp only [hillDecryptRow, hillEncryptRow, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv K hK,
    Matrix.vecMul_one]

/-- Concrete invertible `3 × 3` Hill cipher key matrix over `ZMod 26` with determinant `3`
(coprime to `26`), non-symmetric so `K *ᵥ p ≠ p ᵥ* K`. -/
def sampleHillKey : Matrix (Fin 3) (Fin 3) (ZMod 26) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 3
    | 0, 1 => 2
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 5
    | 2, 0 => 0
    | 2, 1 => 0
    | _, _ => 1

/-- First coordinate of `hillEncrypt sampleHillKey p`. -/
theorem hillEncrypt_sampleHillKey_zero (p : Fin 3 → ZMod 26) :
    hillEncrypt sampleHillKey p 0 = 3 * p 0 + 2 * p 1 := by
  simp [hillEncrypt, sampleHillKey, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `sampleHillKey` has unit determinant `3` in `ZMod 26`. -/
theorem isUnit_det_sampleHillKey : IsUnit sampleHillKey.det := by
  rw [hill_isUnit_det_iff_coprime]
  have hdet : sampleHillKey.det = 3 := by
    simp [sampleHillKey, Matrix.det_fin_three]
  rw [hdet]
  decide

/-- **Section 2.7 Convention Discrepancy Witness**: `paper.md` writes both `C = P K mod 26`
(line 82) and `C = K P` (line 83) for row vectors `P` of length `3`. On the invertible key
`sampleHillKey` and plaintext `(1, 0, 0)`, column multiplication and row multiplication disagree. -/
theorem hill_row_vs_col_ne :
    ∃ (K : Matrix (Fin 3) (Fin 3) (ZMod 26)) (p : Fin 3 → ZMod 26),
      IsUnit K.det ∧ hillEncrypt K p ≠ hillEncryptRow p K := by
  refine ⟨sampleHillKey, ![1, 0, 0], isUnit_det_sampleHillKey, ?_⟩
  intro h
  have h1 : (0 : ZMod 26) = 2 := by
    simpa [hillEncrypt, hillEncryptRow, sampleHillKey, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three] using congrFun h 1
  exact absurd h1 (by decide)

end HillCipher

end Papers.arxiv_2110_01058
