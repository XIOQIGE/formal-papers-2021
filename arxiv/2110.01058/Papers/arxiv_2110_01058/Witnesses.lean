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

public import Papers.arxiv_2110_01058.Ciphers
public import Papers.arxiv_2110_01058.Compression
public import Papers.arxiv_2110_01058.DCT
public import Papers.arxiv_2110_01058.Pipeline
public import Papers.arxiv_2110_01058.Steganography
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses and Section 4 Quantitative Checks

This module discharges unconditional joint-hypothesis non-vacuity witnesses for all headline
theorems of `Papers.arxiv_2110_01058` on concrete non-degenerate intended-domain objects (a
non-constant `256 × 256` grayscale cover image, the 27-byte Section 4 message `"I'm so proud to be
Egyptian"` with key `16`, an invertible non-symmetric `3 × 3` Hill cipher key over `ZMod 26`, and
a non-constant `8 × 8` pixel block), and verifies the concrete numerical bounds reported in
Section 4 of `arXiv:2110.01058`.

## Main definitions

* `Papers.arxiv_2110_01058.sampleCover256`: non-constant `256 × 256` grayscale cover image.
* `Papers.arxiv_2110_01058.sec4OriginalMessage`: ASCII bytes of `"I'm so proud to be Egyptian"`.
* `Papers.arxiv_2110_01058.forgedDemoMessage`: distinct 21-byte forged message.
* `Papers.arxiv_2110_01058.sampleBlock8`: non-constant `8 × 8` real pixel block.

## Main results

* `witness_full_dct_pipeline_256x256`: unconditional non-degenerate witness for
  `receiveFull_sendFull` at the Section 3/4 parameters `H = W = 256`, `L = 128`, `numBlocks = 6`,
  `key = 16`.
* `witness_byte_pipeline_256x256`: unconditional witness for
  `receiveBytePipeline_sendBytePipeline_fullAlphabet` at `H = W = 256`, `L = 128`, `numBlocks = 6`.
* `witness_forgery_pair_256x256`: unconditional witness exhibiting two distinct messages that both
  authenticate (`verified = true`) on the same `256 × 256` cover image without any secret key.
* `witness_hill_cipher_nontrivial`: concrete invertible `3 × 3` Hill encryption/decryption witness.
* `witness_dct2D_eight_nontrivial`: concrete non-constant `8 × 8` 2D DCT-II + zig-zag witness.
* `sec4_compression_ratio_bounds`, `sec4_image_capacity_check`: quantitative checks for the
  Section 4 compression ratio (`384 / 188 ≈ 2.0426`) and pixel capacity (`1344 ≤ 256 × 256`).
-/

public section

namespace Papers.arxiv_2110_01058

open Cslib.Crypto

/-- Non-constant `256 × 256` 8-bit grayscale cover image for intended-domain witnesses. -/
def sampleCover256 : GrayImage 256 256 :=
  fun coord ↦ ⟨(coord.1.val + 3 * coord.2.val + 17) % 256, Nat.mod_lt _ (by decide)⟩

/-- Convert an ASCII string to a list of `Cslib.Crypto.Byte` values modulo 256. -/
@[expose] def stringToBytes (s : String) : List Byte :=
  s.toList.map fun c ↦ ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- The Section 4 plaintext `"I'm so proud to be Egyptian"` (`paper.md` line 101) as bytes. -/
def sec4OriginalMessage : List Byte :=
  stringToBytes "I'm so proud to be Egyptian"

/-- A distinct adversarial message used to witness universal forgery on `sampleCover256`. -/
def forgedDemoMessage : List Byte :=
  stringToBytes "Tampered Camera Photo"

/-- Section 4 private key `16` (`paper.md` line 101). -/
def sec4Key : Byte := ⟨16, by decide⟩

/-- An arbitrary adversary-chosen key `42` for the forgery witness. -/
def forgedDemoKey : Byte := ⟨42, by decide⟩

/-- Non-constant `8 × 8` real pixel block with entries `(10 * r + c + 1)`. -/
def sampleBlock8 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun r c ↦ (10 * (r.val : ℝ) + (c.val : ℝ) + 1)

/-- Build a duplicate-free alphabet of size at least `2` and at most `xs.length + 2` covering every
element of `xs : List ℝ`. -/
private noncomputable def coveringAlphabetReal (xs : List ℝ) : List ℝ := by
  classical
  let d := xs.dedup
  exact if 2 ≤ d.length then d
    else match d with
    | [] => [0, 1]
    | [a] => [a, a + 1]
    | _ => d

private theorem coveringAlphabetReal_spec (xs : List ℝ) :
    2 ≤ (coveringAlphabetReal xs).length ∧
      (coveringAlphabetReal xs).Nodup ∧
      (coveringAlphabetReal xs).length ≤ xs.length + 2 ∧
      ∀ x ∈ xs, x ∈ coveringAlphabetReal xs := by
  classical
  unfold coveringAlphabetReal
  dsimp only
  have hnodup : xs.dedup.Nodup := List.nodup_dedup xs
  have hle : xs.dedup.length ≤ xs.length := List.Sublist.length_le (List.dedup_sublist xs)
  split_ifs with h2
  · refine ⟨h2, hnodup, by omega, fun x hx ↦ List.mem_dedup.mpr hx⟩
  · cases hd : xs.dedup with
    | nil =>
      refine ⟨by simp, by simp, by simp, fun x hx ↦ ?_⟩
      have hmem : x ∈ xs.dedup := List.mem_dedup.mpr hx
      rw [hd] at hmem
      cases hmem
    | cons a tail =>
      cases tail with
      | nil =>
        have hne : a ≠ a + 1 := by linarith
        refine ⟨by simp, by simp [hne], by simp, fun x hx ↦ ?_⟩
        have hmem : x ∈ xs.dedup := List.mem_dedup.mpr hx
        rw [hd] at hmem
        simp only [List.mem_singleton] at hmem
        simp [hmem]
      | cons b rest =>
        exfalso
        rw [hd] at h2
        simp at h2

/-- **Unconditional Non-Degenerate Witness for Full DCT Section 3 Pipeline**:
at the exact Section 3/4 dimensions `H = W = 256`, `L = 128`, `numBlocks = 6`, plaintext
`"I'm so proud to be Egyptian"` (27 bytes), and key `16`, there exist a duplicate-free real DCT
codebook `syms` and packet `pkt` such that `sendFull` succeeds, `receiveFull` recovers
`(sec4OriginalMessage, sec4Key, true)`, the Huffman bitstream uses at most `9 * 384 = 3456` bits,
and every pixel of `sampleCover256` changes by at most `1`. -/
theorem witness_full_dct_pipeline_256x256 :
    ∃ (syms : List ℝ) (pkt : AuthPacket 256 256 ℝ),
      sendFull sec3_consistent_dim_128 sampleCover256 sec4OriginalMessage sec4Key syms = some pkt ∧
      receiveFull sec3_consistent_dim_128 (by decide : 32 ≤ 128) pkt =
        some (sec4OriginalMessage, sec4Key, true) ∧
      pkt.bitLen ≤ 3456 ∧
      ∀ coord, |((pkt.stego coord).val : ℤ) - (sampleCover256 coord).val| ≤ 1 := by
  let stream := flattenBlocks (fun b ↦ dctZigzagForward
    (reshapeToBlocks sec3_consistent_dim_128
      (assembleRows (zeroPad 128 (caesarEncryptBytes sec4Key sec4OriginalMessage))
        (zeroPad 128 [sec4Key]) (sha256Row 128 sec4OriginalMessage)) b))
  let syms := coveringAlphabetReal stream
  obtain ⟨h2, hnodup, hlen, hcov⟩ := coveringAlphabetReal_spec stream
  have hstreamLen : stream.length = 384 := by
    simp [stream, length_flattenBlocks]
  have hk : syms.length ≤ 2 ^ 9 := by
    change (coveringAlphabetReal stream).length ≤ 2 ^ 9
    omega
  have hmsgLen : sec4OriginalMessage.length ≤ 128 := by decide
  obtain ⟨pkt, hsend, hrec, hbits, himp⟩ :=
    receiveFull_sendFull (k := 9) sec3_consistent_dim_128 (by decide : 32 ≤ 128)
      (by decide : 9 * (3 * 128) ≤ 256 * 256) sampleCover256 sec4OriginalMessage hmsgLen
      sec4Key syms h2 hnodup hk hcov
  exact ⟨syms, pkt, hsend, hrec, by omega, himp⟩

/-- **Unconditional Non-Degenerate Witness for Computable Byte Pipeline**:
instantiates `receiveBytePipeline_sendBytePipeline_fullAlphabet` on `sampleCover256`,
`sec4OriginalMessage`, `sec4Key`, and `List.finRange 256` at `L = 128`, `numBlocks = 6`. -/
theorem witness_byte_pipeline_256x256 :
    ∃ pkt : AuthPacket 256 256 Byte,
      sendBytePipeline sec3_consistent_dim_128 sampleCover256 sec4OriginalMessage sec4Key
        (List.finRange 256) = some pkt ∧
      receiveBytePipeline sec3_consistent_dim_128 (by decide : 32 ≤ 128) pkt =
        some (sec4OriginalMessage, sec4Key, true) ∧
      pkt.bitLen ≤ 3072 ∧
      ∀ coord, |((pkt.stego coord).val : ℤ) - (sampleCover256 coord).val| ≤ 1 := by
  have hmsgLen : sec4OriginalMessage.length ≤ 128 := by decide
  exact receiveBytePipeline_sendBytePipeline_fullAlphabet sec3_consistent_dim_128
    (by decide : 32 ≤ 128) (by decide : 8 * (3 * 128) ≤ 256 * 256) sampleCover256
    sec4OriginalMessage hmsgLen sec4Key

/-- **Concrete Universal Forgery Witness on `sampleCover256`**: exhibits two distinct messages
(`sec4OriginalMessage ≠ forgedDemoMessage`) that BOTH produce imperceptible packets on the same
`256 × 256` cover image passing `receiveBytePipeline` verification (`verified = true`) with no
secret key. -/
theorem witness_forgery_pair_256x256 :
    sec4OriginalMessage ≠ forgedDemoMessage ∧
    ∃ (pkt₁ pkt₂ : AuthPacket 256 256 Byte),
      receiveBytePipeline sec3_consistent_dim_128 (by decide : 32 ≤ 128) pkt₁ =
        some (sec4OriginalMessage, sec4Key, true) ∧
      receiveBytePipeline sec3_consistent_dim_128 (by decide : 32 ≤ 128) pkt₂ =
        some (forgedDemoMessage, forgedDemoKey, true) ∧
      (∀ coord, |((pkt₁.stego coord).val : ℤ) - (sampleCover256 coord).val| ≤ 1) ∧
      (∀ coord, |((pkt₂.stego coord).val : ℤ) - (sampleCover256 coord).val| ≤ 1) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨pkt₁, hrec₁, himp₁⟩ := universal_forgery_byte sec3_consistent_dim_128
    (by decide : 32 ≤ 128) (by decide : 8 * (3 * 128) ≤ 256 * 256) sampleCover256
    sec4OriginalMessage (by decide) sec4Key
  obtain ⟨pkt₂, hrec₂, himp₂⟩ := universal_forgery_byte sec3_consistent_dim_128
    (by decide : 32 ≤ 128) (by decide : 8 * (3 * 128) ≤ 256 * 256) sampleCover256
    forgedDemoMessage (by decide) forgedDemoKey
  exact ⟨pkt₁, pkt₂, hrec₁, hrec₂, himp₁, himp₂⟩

/-- **Concrete Non-Degenerate Hill Cipher Witness (Section 2.7)**: `sampleHillKey` encrypts
`![5, 11, 19]` to a distinct ciphertext and decrypts back identically. -/
theorem witness_hill_cipher_nontrivial :
    IsUnit sampleHillKey.det ∧
    hillEncrypt sampleHillKey ![5, 11, 19] ≠ ![5, 11, 19] ∧
    hillDecrypt sampleHillKey (hillEncrypt sampleHillKey ![5, 11, 19]) = ![5, 11, 19] := by
  refine ⟨isUnit_det_sampleHillKey, ?_, hillDecrypt_hillEncrypt isUnit_det_sampleHillKey _⟩
  intro h
  have h0 : (3 * 5 + 2 * 11 : ZMod 26) = 5 := by
    have hval := hillEncrypt_sampleHillKey_zero ![5, 11, 19]
    have h0' := congrFun h 0
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
      hval.symm.trans h0'
  exact absurd h0 (by decide)

/-- **Concrete Non-Degenerate `8 × 8` DCT-II + Zig-Zag Witness (Section 2.6)**: on the non-constant
block `sampleBlock8`, 2D DCT-II and 8×8 zig-zag scan invert identically and the DC coefficient
equals `(1 / 8)` times the pixel sum. -/
theorem witness_dct2D_eight_nontrivial :
    sampleBlock8 0 0 ≠ sampleBlock8 7 7 ∧
    idct2D (dct2D sampleBlock8) = sampleBlock8 ∧
    dct2D sampleBlock8 0 0 = (1 / 8 : ℝ) * ∑ x : Fin 8, ∑ y : Fin 8, sampleBlock8 x y ∧
    zigzagUnscan8 (zigzagScan8 (dct2D sampleBlock8)) = dct2D sampleBlock8 := by
  refine ⟨?_, idct2D_dct2D (by decide) (by decide) sampleBlock8,
    dct2D_dc_coeff_eight sampleBlock8, zigzagUnscan8_zigzagScan8 _⟩
  simp [sampleBlock8]
  norm_num

/-- **Section 4 Compression Ratio Check (`paper.md` line 101)**: `384 / 188 = 96 / 47`, which rounds
to `2.0426` (`2.0425 < 384 / 188 < 2.0426`). -/
theorem sec4_compression_ratio_bounds :
    (384 : ℚ) / 188 = 96 / 47 ∧ (2.0425 : ℝ) < (384 : ℝ) / 188 ∧
      (384 : ℝ) / 188 < 2.0426 := by
  norm_num

/-- **Section 4 Image Embedding Capacity Check (`paper.md` line 101)**: a `256 × 256` grayscale
image has `65536` pixels, accommodating the `1344`-pixel payload reported in Experiment 1. -/
theorem sec4_image_capacity_check : 256 * 256 = 65536 ∧ 1344 ≤ 256 * 256 := by
  decide

end Papers.arxiv_2110_01058
