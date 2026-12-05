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

public import CslibFrontier.Algorithms.Lean.Huffman.Basic
public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.HMAC
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import Papers.arxiv_2110_01058.Ciphers
public import Papers.arxiv_2110_01058.Compression
public import Papers.arxiv_2110_01058.DCT
public import Papers.arxiv_2110_01058.Steganography
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# End-to-End Combined Crypto-Integrity-Steganography-Compression Pipeline (Section 3)

This module composes the symmetric cipher (`Ciphers`), orthonormal 2D DCT-II and 8×8 JPEG zig-zag
scan (`DCT`), FIPS 180-4 SHA-256 (`CslibFrontier.Crypto.Primitives.Hash.SHA2`), empirical Huffman
compression (`Compression` / `CslibFrontier.Algorithms.Lean.Huffman`), and digital-image LSB
steganography (`Steganography`) into the complete Send and Receive architecture of Section 3 of
`arXiv:2110.01058`.

## Main definitions

* `Papers.arxiv_2110_01058.zeroPad`, `unpad`: fixed-length zero-padding and prefix recovery.
* `Papers.arxiv_2110_01058.assembleRows`, `reshapeToBlocks`, `unreshapeFromBlocks`: 3-row
  concatenation of `(E(m), P, SHA-256(m))` and bijective reshaping to `numBlocks` blocks of `8 × 8`
  whenever `3 * L = numBlocks * 64`.
* `Papers.arxiv_2110_01058.dctZigzagForward`, `dctZigzagInverse`: lossless `8 × 8` byte-block
  2D DCT-II + zig-zag transform and its exact inverse via 2D IDCT-II + rounding.
* `Papers.arxiv_2110_01058.AuthPacket`: transmitted stego-image together with the Huffman table
  header (`paper.md` Section 2.6 step 4) and payload metadata.
* `Papers.arxiv_2110_01058.sendFull`, `receiveFull`: full 7-stage Section 3 pipeline including
  real orthonormal 2D DCT-II, 8×8 zig-zag, Huffman coding, SHA-256, Caesar cipher, and LSB
  steganography.
* `Papers.arxiv_2110_01058.sendBytePipeline`, `receiveBytePipeline`: computable byte-domain
  variant omitting the continuous DCT cast for direct executable witnesses.

## Main results

* `sec3_send_receive_dim_mismatch`, `sec3_8x48_block_count`, `sec3_consistent_dim_128`,
  `sec3_consistent_dim_256`: formal record of the dimensional inconsistencies in Section 3.A
  (`3 × 128 = 384`, `8 × 48 = 6 × 64 ≠ 48 × 64`) versus Section 3.B (`3 × 256 = 768`) and their
  consistent `8 × 8`-block factorizations.
* `dctZigzagInverse_dctZigzagForward`: exact byte-block inversion of 2D DCT-II followed by 8×8
  zig-zag scan.
* `receiveFull_sendFull`, `receiveBytePipeline_sendBytePipeline`: end-to-end exact plaintext
  recovery, SHA-256 verification, and pixelwise imperceptibility `|stego - cover| ≤ 1`.
* `verify_false_of_tampered_message_no_collision`: tamper detection when the plaintext changes
  without modifying the embedded SHA-256 digest (absent a SHA-256 collision).
* `public_key_and_message_recovery`, `universal_forgery_full`, `universal_forgery_byte`,
  `hmac_authentication_tag_zero_pad`: formal security analysis proving that embedding the private
  key `P` and unkeyed `SHA-256(m)` inside the stego-image allows public key/message recovery and
  universal forgery of any message without any secret key, contrasted with keyed HMAC-SHA256.
-/

public section

namespace Papers.arxiv_2110_01058

open Cslib.Algorithms.Lean.Huffman
open Cslib.Crypto
open Cslib.Crypto.SHA2

/-! ### Zero-padding, SHA-256 digest row, and 3-row block reshaping -/

section BlockAssembly

/-- Zero-pad a byte list `xs` to a fixed row length `L` (`paper.md` Section 3.A, line 90). -/
@[expose] def zeroPad (L : ℕ) (xs : List Byte) : FixedBytes L :=
  fun i ↦ xs.getD i.val 0

/-- Extract the leading `len` bytes from a fixed-length row `row : FixedBytes L`. -/
@[expose] def unpad {L : ℕ} (row : FixedBytes L) (len : ℕ) : List Byte :=
  row.toList.take len

/-- Unpadding a zero-padded list of length `xs.length ≤ L` recovers `xs` identically. -/
@[simp] theorem unpad_zeroPad {L : ℕ} (xs : List Byte) (hlen : xs.length ≤ L) :
    unpad (zeroPad L xs) xs.length = xs := by
  apply List.ext_getElem
  · simp [unpad, Nat.min_eq_left hlen]
  · intro i hi₁ hi₂
    simp only [unpad, zeroPad, FixedBytes.toList, List.getElem_take, List.getElem_ofFn]
    exact List.getD_eq_getElem xs 0 hi₂

/-- The leading byte of `zeroPad L [k]` is `k` whenever `0 < L`. -/
@[simp] theorem zeroPad_singleton_zero {L : ℕ} (hL : 0 < L) (k : Byte) :
    zeroPad L [k] ⟨0, hL⟩ = k := rfl

/-- The 256-bit (32-byte) FIPS 180-4 SHA-256 digest of `msg` (`Cslib.Crypto.SHA2.sha256`). -/
@[expose] def sha256Digest (msg : List Byte) : FixedBytes 32 :=
  Cslib.Crypto.SHA2.sha256 msg

/-- Big-endian bit list of `sha256Digest msg`. -/
@[expose] def sha256DigestBits (msg : List Byte) : List Bool :=
  bytesToBitsBE (sha256Digest msg).toList

/-- `sha256DigestBits` always produces a fixed-length 256-bit hash (`paper.md` Section 3.A). -/
@[simp] theorem length_sha256DigestBits (msg : List Byte) :
    (sha256DigestBits msg).length = 256 := by
  simp [sha256DigestBits]

/-- Zero-padded SHA-256 row of length `L`. -/
@[expose] def sha256Row (L : ℕ) (msg : List Byte) : FixedBytes L :=
  zeroPad L (sha256Digest msg).toList

/-- Unpadding the first 32 bytes of `sha256Row L msg` recovers `(sha256Digest msg).toList` whenever
`32 ≤ L`. -/
@[simp] theorem unpad_sha256Row {L : ℕ} (hL : 32 ≤ L) (msg : List Byte) :
    unpad (sha256Row L msg) 32 = (sha256Digest msg).toList := by
  have hlen : (sha256Digest msg).toList.length = 32 := FixedBytes.length_toList _
  simpa only [sha256Row, hlen] using unpad_zeroPad (L := L) (sha256Digest msg).toList (by omega)

/-- Concatenate three rows of length `L` into the `3 × L` block `D` (`paper.md` Section 3.A):
row `0` = zero-padded encrypted message `E(m)`, row `1` = zero-padded private key `P`,
row `2` = zero-padded `SHA-256(m)`. -/
@[expose] def assembleRows {L : ℕ} (encRow keyRow hashRow : FixedBytes L) :
    Matrix (Fin 3) (Fin L) Byte :=
  Matrix.of fun r c ↦
    match r.val with
    | 0 => encRow c
    | 1 => keyRow c
    | _ => hashRow c

/-- Row `0` of `assembleRows` is the encrypted-message row. -/
@[simp] theorem assembleRows_zero {L : ℕ} (encRow keyRow hashRow : FixedBytes L) (c : Fin L) :
    assembleRows encRow keyRow hashRow 0 c = encRow c := rfl

/-- Row `1` of `assembleRows` is the private-key row. -/
@[simp] theorem assembleRows_one {L : ℕ} (encRow keyRow hashRow : FixedBytes L) (c : Fin L) :
    assembleRows encRow keyRow hashRow 1 c = keyRow c := rfl

/-- Row `2` of `assembleRows` is the SHA-256 hash row. -/
@[simp] theorem assembleRows_two {L : ℕ} (encRow keyRow hashRow : FixedBytes L) (c : Fin L) :
    assembleRows encRow keyRow hashRow 2 c = hashRow c := rfl

/-- Index bijection reshaping a `3 × L` block into `numBlocks` blocks of `8 × 8` whenever
`3 * L = numBlocks * 64`. -/
def blockReshapeEquiv {L numBlocks : ℕ} (hdim : 3 * L = numBlocks * 64) :
    (Fin 3 × Fin L) ≃ (Fin numBlocks × (Fin 8 × Fin 8)) :=
  (finProdFinEquiv.trans (finCongr hdim)).trans
    ((finProdFinEquiv (m := numBlocks) (n := 64)).symm.trans
      (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv (m := 8) (n := 8)).symm))

/-- Reshape a `3 × L` matrix into `numBlocks` blocks of `8 × 8`. -/
def reshapeToBlocks {α : Type*} {L numBlocks : ℕ} (hdim : 3 * L = numBlocks * 64)
    (D : Matrix (Fin 3) (Fin L) α) : Fin numBlocks → Matrix (Fin 8) (Fin 8) α :=
  fun b ↦ Matrix.of fun r c ↦
    let rc := (blockReshapeEquiv hdim).symm (b, (r, c))
    D rc.1 rc.2

/-- Inverse reshaping from `numBlocks` blocks of `8 × 8` back to a `3 × L` matrix. -/
def unreshapeFromBlocks {α : Type*} {L numBlocks : ℕ} (hdim : 3 * L = numBlocks * 64)
    (B : Fin numBlocks → Matrix (Fin 8) (Fin 8) α) : Matrix (Fin 3) (Fin L) α :=
  Matrix.of fun r c ↦
    let idx := blockReshapeEquiv hdim (r, c)
    B idx.1 idx.2.1 idx.2.2

/-- Exact round-trip inversion of 3-row block reshaping. -/
@[simp] theorem unreshapeFromBlocks_reshapeToBlocks {α : Type*} {L numBlocks : ℕ}
    (hdim : 3 * L = numBlocks * 64) (D : Matrix (Fin 3) (Fin L) α) :
    unreshapeFromBlocks hdim (reshapeToBlocks hdim D) = D := by
  ext r c
  simp [unreshapeFromBlocks, reshapeToBlocks]

/-- Right inverse of 3-row block reshaping. -/
@[simp] theorem reshapeToBlocks_unreshapeFromBlocks {α : Type*} {L numBlocks : ℕ}
    (hdim : 3 * L = numBlocks * 64) (B : Fin numBlocks → Matrix (Fin 8) (Fin 8) α) :
    reshapeToBlocks hdim (unreshapeFromBlocks hdim B) = B := by
  funext b
  ext r c
  simp [unreshapeFromBlocks, reshapeToBlocks]

/-- **Section 3 Dimensional Discrepancy (Send vs. Receive)**: `paper.md` Section 3.A (line 90)
states `D` has size `3 × 128 = 384`, whereas Section 3.B (line 91) reshapes the IDCT output back
to `3 × 256 = 768`; these dimensions are unequal. -/
theorem sec3_send_receive_dim_mismatch : 3 * 128 ≠ 3 * 256 := by decide

/-- **Section 3.A Block-Count Discrepancy**: `paper.md` Section 3.A (line 90) reshapes the 384
elements into `8 × 48` and refers to "48 blocks"; in standard `8 × 8` JPEG blocks, `8 × 48 = 384`
equals `6` blocks of `8 × 8`, not `48` blocks of `8 × 8`. -/
theorem sec3_8x48_block_count : 8 * 48 = 6 * (8 * 8) ∧ 8 * 48 ≠ 48 * (8 * 8) := by decide

/-- Consistent `8 × 8`-block factorization for Section 3.A's `3 × 128 = 384` layout (`6` blocks). -/
theorem sec3_consistent_dim_128 : 3 * 128 = 6 * 64 := by decide

/-- Consistent `8 × 8`-block factorization for Section 3.B's `3 × 256 = 768` layout (`12` blocks).
-/
theorem sec3_consistent_dim_256 : 3 * 256 = 12 * 64 := by decide

end BlockAssembly

/-! ### Lossless 2D DCT-II + 8×8 Zig-Zag Block Stage -/

section TransformStage

/-- Cast an `8 × 8` block of bytes to real numbers for 2D DCT-II. -/
@[expose] def byteBlockToReal (B : Matrix (Fin 8) (Fin 8) Byte) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun r c ↦ ((B r c).val : ℝ)

/-- Recover an `8 × 8` block of bytes from real IDCT-II outputs by nearest-integer rounding. -/
@[expose] noncomputable def realBlockToByte (R : Matrix (Fin 8) (Fin 8) ℝ) :
    Matrix (Fin 8) (Fin 8) Byte :=
  Matrix.of fun r c ↦ ⟨(round (R r c)).toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- Rounding recovers every byte entry of `byteBlockToReal B` identically. -/
@[simp] theorem realBlockToByte_byteBlockToReal (B : Matrix (Fin 8) (Fin 8) Byte) :
    realBlockToByte (byteBlockToReal B) = B := by
  ext r c
  have hlt : (B r c).val < 256 := (B r c).isLt
  have hcast : ((B r c).val : ℝ) = (((B r c).val : ℤ) : ℝ) := by simp
  simp only [realBlockToByte, byteBlockToReal, Matrix.of_apply, hcast, round_intCast,
    Int.toNat_natCast]
  exact Nat.mod_eq_of_lt hlt

/-- Forward transform stage on one `8 × 8` byte block: cast to `ℝ`, apply orthonormal 2D DCT-II,
and scan in standard JPEG zig-zag order (`paper.md` Section 3.A). -/
@[expose] noncomputable def dctZigzagForward (B : Matrix (Fin 8) (Fin 8) Byte) : Fin 64 → ℝ :=
  zigzagScan8 (dct2D (byteBlockToReal B))

/-- Inverse transform stage on one length-64 real vector: inverse zig-zag, orthonormal 2D IDCT-II,
and nearest-integer byte recovery (`paper.md` Section 3.B). -/
@[expose] noncomputable def dctZigzagInverse (v : Fin 64 → ℝ) : Matrix (Fin 8) (Fin 8) Byte :=
  realBlockToByte (idct2D (zigzagUnscan8 v))

/-- **Exact Transform-Domain Round-Trip**: composing orthonormal 2D DCT-II and 8×8 zig-zag scan
with inverse zig-zag, orthonormal 2D IDCT-II, and rounding recovers every `8 × 8` byte block
identically (when lossy quantization is omitted). -/
@[simp] theorem dctZigzagInverse_dctZigzagForward (B : Matrix (Fin 8) (Fin 8) Byte) :
    dctZigzagInverse (dctZigzagForward B) = B := by
  simp only [dctZigzagInverse, dctZigzagForward, zigzagUnscan8_zigzagScan8,
    idct2D_dct2D (by decide : 0 < 8) (by decide : 0 < 8), realBlockToByte_byteBlockToReal]

/-- Flatten `numBlocks` vectors of length `64` into a single symbol list of length
`numBlocks * 64`. -/
def flattenBlocks {α : Type*} {numBlocks : ℕ} (v : Fin numBlocks → Fin 64 → α) : List α :=
  List.ofFn fun idx : Fin (numBlocks * 64) ↦
    let p := finProdFinEquiv.symm idx
    v p.1 p.2

/-- Unflatten a symbol list back into `numBlocks` vectors of length `64`. -/
def unflattenBlocks {α : Type*} [Inhabited α] (numBlocks : ℕ) (xs : List α) :
    Fin numBlocks → Fin 64 → α :=
  fun b k ↦ xs.getD (finProdFinEquiv (b, k)).val default

/-- Length of a flattened block sequence. -/
@[simp] theorem length_flattenBlocks {α : Type*} {numBlocks : ℕ}
    (v : Fin numBlocks → Fin 64 → α) :
    (flattenBlocks v).length = numBlocks * 64 := by
  simp [flattenBlocks]

/-- Unflattening `flattenBlocks v` recovers `v` identically. -/
@[simp] theorem unflattenBlocks_flattenBlocks {α : Type*} [Inhabited α] {numBlocks : ℕ}
    (v : Fin numBlocks → Fin 64 → α) :
    unflattenBlocks numBlocks (flattenBlocks v) = v := by
  funext b k
  have hlt : (finProdFinEquiv (b, k)).val < (flattenBlocks v).length := by
    rw [length_flattenBlocks]
    exact (finProdFinEquiv (b, k)).isLt
  simp only [unflattenBlocks]
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [flattenBlocks, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

end TransformStage

/-! ### Complete End-to-End Section 3 Authentication Pipeline -/

section FullPipeline

/-- Transmitted packet of the Section 3 photo authentication scheme: the `H × W` stego-image,
the Huffman code-tree header required for decoding (`paper.md` Section 2.6 step 4, line 75),
the embedded bit length, and the original plaintext length. -/
@[ext] structure AuthPacket (H W : ℕ) (α : Type) where
  /-- Stego-image carrying the compressed payload in its pixel LSBs. -/
  stego : GrayImage H W
  /-- Huffman tree header transmitted to decode the variable-length bitstream. -/
  tree : CodeTree α
  /-- Number of compressed bits embedded in `stego`. -/
  bitLen : ℕ
  /-- Original message byte length (for unpadding row 0). -/
  msgLen : ℕ

/-- **Full Section 3 Send Phase** (including real orthonormal 2D DCT-II and 8×8 zig-zag scan):
given cover image `cover`, plaintext bytes `msg`, Caesar shift key `key`, and a finite symbol
alphabet `syms : List ℝ` covering all resulting DCT coefficients:
1. Encrypt `msg` with Caesar shift `key` and compute `SHA-256(msg)`.
2. Zero-pad `E(msg)`, `[key]`, and `SHA-256(msg)` into a `3 × L` block `D`.
3. Reshape `D` into `numBlocks` blocks of `8 × 8` (`3 * L = numBlocks * 64`).
4. Apply orthonormal 2D DCT-II and 8×8 zig-zag scan to each block and flatten.
5. Build an empirical Huffman tree on `syms` and encode the DCT stream to bits.
6. Embed the compressed bits in `cover` via 1-bit LSB steganography. -/
noncomputable def sendFull {H W L numBlocks : ℕ} (hdim : 3 * L = numBlocks * 64)
    (cover : GrayImage H W) (msg : List Byte) (key : Byte) (syms : List ℝ) :
    Option (AuthPacket H W ℝ) := by
  classical
  let D : Matrix (Fin 3) (Fin L) Byte :=
    assembleRows (zeroPad L (caesarEncryptBytes key msg)) (zeroPad L [key]) (sha256Row L msg)
  let blocks := reshapeToBlocks hdim D
  let dctStream : List ℝ := flattenBlocks (fun b ↦ dctZigzagForward (blocks b))
  exact do
    let tree ← huffmanTreeFor syms dctStream
    let bits ← tree.encode dctStream
    pure ⟨lsbEmbed cover bits, tree, bits.length, msg.length⟩

/-- **Full Section 3 Receive Phase**: given only the transmitted packet `pkt` (no secret key!),
extract the compressed bitstream from `pkt.stego`, Huffman-decode using `pkt.tree`, apply inverse
8×8 zig-zag and orthonormal 2D IDCT-II + rounding, unreshape to `3 × L`, recover the encrypted
message, embedded private key `P`, and embedded `SHA-256` hash, Caesar-decrypt using `P`, and
verify whether `SHA-256(decrypted)` equals the embedded hash. Returns
`some (decryptedMsg, recoveredKey, verified)`. -/
noncomputable def receiveFull {H W L numBlocks : ℕ} (hdim : 3 * L = numBlocks * 64)
    (hL : 32 ≤ L) (pkt : AuthPacket H W ℝ) : Option (List Byte × Byte × Bool) :=
  let bits := lsbExtract pkt.stego pkt.bitLen
  do
    let dctStream ← pkt.tree.decode bits
    let zzVecs := unflattenBlocks numBlocks dctStream
    let blocks := fun b ↦ dctZigzagInverse (zzVecs b)
    let D := unreshapeFromBlocks hdim blocks
    let key : Byte := D 1 ⟨0, by omega⟩
    let encMsg := unpad (fun c ↦ D 0 c) pkt.msgLen
    let embHash := unpad (fun c ↦ D 2 c) 32
    let decMsg := caesarDecryptBytes key encMsg
    let verified := decide ((sha256Digest decMsg).toList = embHash)
    pure (decMsg, key, verified)

/-- **End-to-End Correctness & Imperceptibility of Full Section 3 Pipeline**:
for any consistent dimension `3 * L = numBlocks * 64` with `32 ≤ L`, any message `msg` of length
`≤ L`, any key `key`, and any duplicate-free codebook alphabet `syms` of size `2 ≤ syms.length ≤
2 ^ k` covering the 2D DCT-II stream whose worst-case fixed-length size fits in the `H × W` cover
image (`k * (3 * L) ≤ H * W`), `sendFull` succeeds and `receiveFull` recovers `(msg, key, true)`
while perturbing every pixel by at most `1`. -/
theorem receiveFull_sendFull {H W L numBlocks k : ℕ} (hdim : 3 * L = numBlocks * 64)
    (hL : 32 ≤ L) (hcap : k * (3 * L) ≤ H * W)
    (cover : GrayImage H W) (msg : List Byte) (hmsgLen : msg.length ≤ L)
    (key : Byte) (syms : List ℝ) (h2 : 2 ≤ syms.length) (hnodup : syms.Nodup)
    (hk : syms.length ≤ 2 ^ k)
    (hcov : ∀ x ∈ flattenBlocks (fun b ↦ dctZigzagForward
      (reshapeToBlocks hdim (assembleRows (zeroPad L (caesarEncryptBytes key msg))
        (zeroPad L [key]) (sha256Row L msg)) b)), x ∈ syms) :
    ∃ pkt, sendFull hdim cover msg key syms = some pkt ∧
      receiveFull hdim hL pkt = some (msg, key, true) ∧
      pkt.bitLen ≤ k * (3 * L) ∧
      ∀ coord, |((pkt.stego coord).val : ℤ) - (cover coord).val| ≤ 1 := by
  classical
  let D : Matrix (Fin 3) (Fin L) Byte :=
    assembleRows (zeroPad L (caesarEncryptBytes key msg)) (zeroPad L [key]) (sha256Row L msg)
  let blocks := reshapeToBlocks hdim D
  let dctStream : List ℝ := flattenBlocks (fun b ↦ dctZigzagForward (blocks b))
  change ∀ x ∈ dctStream, x ∈ syms at hcov
  have hne : syms ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨T, hT, _, _⟩ := huffmanTreeFor_spec (msg := dctStream) hne
  obtain ⟨bits, henc, hdec⟩ := huffmanTreeFor_lossless_roundtrip h2 hT hcov
  have hbits_le : bits.length ≤ k * (3 * L) := by
    have hlen_stream : dctStream.length = 3 * L := by
      simp [dctStream, length_flattenBlocks, hdim]
    have hopt := huffman_compressed_length_le_fixedLength hne hnodup hk hcov hT henc
    rw [hlen_stream] at hopt
    exact hopt
  let pkt : AuthPacket H W ℝ := ⟨lsbEmbed cover bits, T, bits.length, msg.length⟩
  have hsend : sendFull hdim cover msg key syms = some pkt := by
    change (do
      let tree ← huffmanTreeFor syms dctStream
      let bits ← tree.encode dctStream
      pure ⟨lsbEmbed cover bits, tree, bits.length, msg.length⟩) = some pkt
    simp only [hT, henc, bind, Option.bind_some, pure, pkt]
  have hbitCap : bits.length ≤ H * W := le_trans hbits_le hcap
  refine ⟨pkt, hsend, ?_, hbits_le, fun coord ↦ lsbEmbed_imperceptible cover bits coord⟩
  have hrec_blocks :
      (fun b ↦ dctZigzagInverse (unflattenBlocks numBlocks dctStream b)) = blocks := by
    funext b
    simp [dctStream, blocks]
  have hkey : D 1 ⟨0, by omega⟩ = key := rfl
  have hencRow : unpad (fun c ↦ D 0 c) msg.length = caesarEncryptBytes key msg := by
    have hlen : (caesarEncryptBytes key msg).length = msg.length :=
      length_caesarEncryptBytes key msg
    simpa only [D, assembleRows_zero, hlen] using
      unpad_zeroPad (L := L) (caesarEncryptBytes key msg) (by omega)
  have hhashRow : unpad (fun c ↦ D 2 c) 32 = (sha256Digest msg).toList := by
    simpa only [D, assembleRows_two] using unpad_sha256Row hL msg
  dsimp only [receiveFull, pkt]
  rw [lsbExtract_lsbEmbed cover bits hbitCap, hdec]
  dsimp only [bind, Option.bind, pure]
  rw [hrec_blocks]
  dsimp only [blocks]
  rw [unreshapeFromBlocks_reshapeToBlocks, hkey, hencRow, hhashRow,
    caesarDecryptBytes_caesarEncryptBytes]
  simp

/-- **Computable Byte-Domain Pipeline (Send Phase)**: executes the exact Caesar + SHA-256 +
3-row zero-padding + 8×8 reshaping + 8×8 zig-zag scan + empirical Huffman coding + LSB embedding
pipeline directly over `Byte`, enabling kernel-reducible executable witnesses. -/
def sendBytePipeline {H W L numBlocks : ℕ} (hdim : 3 * L = numBlocks * 64)
    (cover : GrayImage H W) (msg : List Byte) (key : Byte) (syms : List Byte) :
    Option (AuthPacket H W Byte) :=
  let D : Matrix (Fin 3) (Fin L) Byte :=
    assembleRows (zeroPad L (caesarEncryptBytes key msg)) (zeroPad L [key]) (sha256Row L msg)
  let blocks := reshapeToBlocks hdim D
  let stream : List Byte := flattenBlocks (fun b ↦ zigzagScan8 (blocks b))
  do
    let tree ← huffmanTreeFor syms stream
    let bits ← tree.encode stream
    pure ⟨lsbEmbed cover bits, tree, bits.length, msg.length⟩

/-- **Computable Byte-Domain Pipeline (Receive Phase)**: reverses `sendBytePipeline` without any
external secret key, returning `some (decryptedMsg, recoveredKey, verified)`. -/
def receiveBytePipeline {H W L numBlocks : ℕ} (hdim : 3 * L = numBlocks * 64)
    (hL : 32 ≤ L) (pkt : AuthPacket H W Byte) : Option (List Byte × Byte × Bool) :=
  let bits := lsbExtract pkt.stego pkt.bitLen
  do
    let stream ← pkt.tree.decode bits
    let zzVecs := unflattenBlocks numBlocks stream
    let blocks := fun b ↦ zigzagUnscan8 (zzVecs b)
    let D := unreshapeFromBlocks hdim blocks
    let key : Byte := D 1 ⟨0, by omega⟩
    let encMsg := unpad (fun c ↦ D 0 c) pkt.msgLen
    let embHash := unpad (fun c ↦ D 2 c) 32
    let decMsg := caesarDecryptBytes key encMsg
    let verified := decide ((sha256Digest decMsg).toList = embHash)
    pure (decMsg, key, verified)

/-- **End-to-End Correctness & Imperceptibility of Computable Byte Pipeline**: whenever
`msg.length ≤ L`, `32 ≤ L`, `3 * L = numBlocks * 64`, `syms` is duplicate-free with
`2 ≤ syms.length ≤ 2 ^ k` covering all bytes in the reshaped stream, and `k * (3 * L) ≤ H * W`,
`sendBytePipeline` succeeds and `receiveBytePipeline` recovers `(msg, key, true)` with compressed
length `≤ k * (3 * L)` and pixelwise distortion at most `1`. -/
theorem receiveBytePipeline_sendBytePipeline {H W L numBlocks k : ℕ}
    (hdim : 3 * L = numBlocks * 64) (hL : 32 ≤ L) (hcap : k * (3 * L) ≤ H * W)
    (cover : GrayImage H W) (msg : List Byte) (hmsgLen : msg.length ≤ L)
    (key : Byte) (syms : List Byte) (h2 : 2 ≤ syms.length) (hnodup : syms.Nodup)
    (hk : syms.length ≤ 2 ^ k)
    (hcov : ∀ x ∈ flattenBlocks (fun b ↦ zigzagScan8
      (reshapeToBlocks hdim (assembleRows (zeroPad L (caesarEncryptBytes key msg))
        (zeroPad L [key]) (sha256Row L msg)) b)), x ∈ syms) :
    ∃ pkt, sendBytePipeline hdim cover msg key syms = some pkt ∧
      receiveBytePipeline hdim hL pkt = some (msg, key, true) ∧
      pkt.bitLen ≤ k * (3 * L) ∧
      ∀ coord, |((pkt.stego coord).val : ℤ) - (cover coord).val| ≤ 1 := by
  let D : Matrix (Fin 3) (Fin L) Byte :=
    assembleRows (zeroPad L (caesarEncryptBytes key msg)) (zeroPad L [key]) (sha256Row L msg)
  let blocks := reshapeToBlocks hdim D
  let stream : List Byte := flattenBlocks (fun b ↦ zigzagScan8 (blocks b))
  change ∀ x ∈ stream, x ∈ syms at hcov
  have hne : syms ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨T, hT, _, _⟩ := huffmanTreeFor_spec (msg := stream) hne
  obtain ⟨bits, henc, hdec⟩ := huffmanTreeFor_lossless_roundtrip h2 hT hcov
  have hbits_le : bits.length ≤ k * (3 * L) := by
    have hlen_stream : stream.length = 3 * L := by
      simp [stream, length_flattenBlocks, hdim]
    have hopt := huffman_compressed_length_le_fixedLength hne hnodup hk hcov hT henc
    rw [hlen_stream] at hopt
    exact hopt
  let pkt : AuthPacket H W Byte := ⟨lsbEmbed cover bits, T, bits.length, msg.length⟩
  have hsend : sendBytePipeline hdim cover msg key syms = some pkt := by
    change (do
      let tree ← huffmanTreeFor syms stream
      let bits ← tree.encode stream
      pure ⟨lsbEmbed cover bits, tree, bits.length, msg.length⟩) = some pkt
    simp only [hT, henc, bind, Option.bind_some, pure, pkt]
  have hbitCap : bits.length ≤ H * W := le_trans hbits_le hcap
  refine ⟨pkt, hsend, ?_, hbits_le, fun coord ↦ lsbEmbed_imperceptible cover bits coord⟩
  have hrec_blocks :
      (fun b ↦ zigzagUnscan8 (unflattenBlocks numBlocks stream b)) = blocks := by
    funext b
    simp [stream, blocks]
  have hkey : D 1 ⟨0, by omega⟩ = key := rfl
  have hencRow : unpad (fun c ↦ D 0 c) msg.length = caesarEncryptBytes key msg := by
    have hlen : (caesarEncryptBytes key msg).length = msg.length :=
      length_caesarEncryptBytes key msg
    simpa only [D, assembleRows_zero, hlen] using
      unpad_zeroPad (L := L) (caesarEncryptBytes key msg) (by omega)
  have hhashRow : unpad (fun c ↦ D 2 c) 32 = (sha256Digest msg).toList := by
    simpa only [D, assembleRows_two] using unpad_sha256Row hL msg
  dsimp only [receiveBytePipeline, pkt]
  rw [lsbExtract_lsbEmbed cover bits hbitCap, hdec]
  dsimp only [bind, Option.bind, pure]
  rw [hrec_blocks]
  dsimp only [blocks]
  rw [unreshapeFromBlocks_reshapeToBlocks, hkey, hencRow, hhashRow,
    caesarDecryptBytes_caesarEncryptBytes]
  simp

/-- **Full 256-Byte Alphabet Specialization**: using all 256 byte values (`List.finRange 256`),
`sendBytePipeline` and `receiveBytePipeline` succeed unconditionally whenever `8 * (3 * L) ≤ H * W`
and `msg.length ≤ L`, requiring zero alphabet side conditions. -/
theorem receiveBytePipeline_sendBytePipeline_fullAlphabet {H W L numBlocks : ℕ}
    (hdim : 3 * L = numBlocks * 64) (hL : 32 ≤ L) (hcap : 8 * (3 * L) ≤ H * W)
    (cover : GrayImage H W) (msg : List Byte) (hmsgLen : msg.length ≤ L) (key : Byte) :
    ∃ pkt, sendBytePipeline hdim cover msg key (List.finRange 256) = some pkt ∧
      receiveBytePipeline hdim hL pkt = some (msg, key, true) ∧
      pkt.bitLen ≤ 8 * (3 * L) ∧
      ∀ coord, |((pkt.stego coord).val : ℤ) - (cover coord).val| ≤ 1 :=
  receiveBytePipeline_sendBytePipeline (k := 8) hdim hL hcap cover msg hmsgLen key
    (List.finRange 256) (by simp) (List.nodup_finRange 256) (by simp)
    (fun x _ ↦ List.mem_finRange x)

end FullPipeline

/-! ### Tamper Detection and Formal Security Analysis -/

section SecurityAnalysis

/-- **Passive Tamper Detection Under Preserved Hash**: if the decrypted message `msg'` differs
from `msg` in its SHA-256 digest while the embedded digest remains `(sha256Digest msg).toList`,
the receiver's hash verification check returns `false`. -/
theorem verify_false_of_tampered_message_no_collision {msg msg' : List Byte}
    (hneq : sha256Digest msg' ≠ sha256Digest msg) :
    decide ((sha256Digest msg').toList = (sha256Digest msg).toList) = false := by
  rw [decide_eq_false_iff_not]
  intro hlist
  exact hneq (List.ofFn_inj.mp hlist)

/-- **Public Key & Message Exposure (Lack of Confidentiality)**: because Section 3 concatenates
the private key `P` into row 1 of the embedded block `D`, any observer running the keyless
`receiveFull` algorithm on a valid transmitted packet recovers both `key` and `msg`. -/
theorem public_key_and_message_recovery {H W L numBlocks k : ℕ} (hdim : 3 * L = numBlocks * 64)
    (hL : 32 ≤ L) (hcap : k * (3 * L) ≤ H * W)
    (cover : GrayImage H W) (msg : List Byte) (hmsgLen : msg.length ≤ L)
    (key : Byte) (syms : List ℝ) (h2 : 2 ≤ syms.length) (hnodup : syms.Nodup)
    (hk : syms.length ≤ 2 ^ k)
    (hcov : ∀ x ∈ flattenBlocks (fun b ↦ dctZigzagForward
      (reshapeToBlocks hdim (assembleRows (zeroPad L (caesarEncryptBytes key msg))
        (zeroPad L [key]) (sha256Row L msg)) b)), x ∈ syms) :
    ∃ pkt, sendFull hdim cover msg key syms = some pkt ∧
      (receiveFull hdim hL pkt).map (fun r ↦ (r.1, r.2.1)) = some (msg, key) := by
  obtain ⟨pkt, hsend, hrec, _, _⟩ :=
    receiveFull_sendFull hdim hL hcap cover msg hmsgLen key syms h2 hnodup hk hcov
  exact ⟨pkt, hsend, by simp [hrec]⟩

/-- **Universal Unauthenticated Forgery (Full DCT Pipeline)**: because Section 3 uses an unkeyed
hash (`SHA-256`) and embeds the private key `P` inside the image without any secret authentication
key, for *any* cover image `cover`, *any* target message `forgedMsg` (`forgedMsg.length ≤ L`), and
*any* chosen key `forgedKey`, an active attacker with no secret information can construct a forged
packet `pkt'` that passes verification (`verified = true`) and yields `forgedMsg` with imperceptible
pixel change `≤ 1`. -/
theorem universal_forgery_full {H W L numBlocks k : ℕ} (hdim : 3 * L = numBlocks * 64)
    (hL : 32 ≤ L) (hcap : k * (3 * L) ≤ H * W)
    (cover : GrayImage H W) (forgedMsg : List Byte) (hmsgLen : forgedMsg.length ≤ L)
    (forgedKey : Byte) (syms : List ℝ) (h2 : 2 ≤ syms.length) (hnodup : syms.Nodup)
    (hk : syms.length ≤ 2 ^ k)
    (hcov : ∀ x ∈ flattenBlocks (fun b ↦ dctZigzagForward
      (reshapeToBlocks hdim (assembleRows (zeroPad L (caesarEncryptBytes forgedKey forgedMsg))
        (zeroPad L [forgedKey]) (sha256Row L forgedMsg)) b)), x ∈ syms) :
    ∃ pkt', receiveFull hdim hL pkt' = some (forgedMsg, forgedKey, true) ∧
      ∀ coord, |((pkt'.stego coord).val : ℤ) - (cover coord).val| ≤ 1 := by
  obtain ⟨pkt', _, hrec, _, himp⟩ :=
    receiveFull_sendFull hdim hL hcap cover forgedMsg hmsgLen forgedKey syms h2 hnodup hk hcov
  exact ⟨pkt', hrec, himp⟩

/-- **Universal Unauthenticated Forgery (Byte Pipeline, Unconditional Over 256-Byte Alphabet)**:
for *any* cover image of capacity `8 * (3 * L) ≤ H * W`, *any* adversarial message `forgedMsg`
with `forgedMsg.length ≤ L`, and *any* key `forgedKey`, an active attacker with no secret key can
forge a packet verified as authentic (`true`) with pixel distortion at most `1`. -/
theorem universal_forgery_byte {H W L numBlocks : ℕ} (hdim : 3 * L = numBlocks * 64)
    (hL : 32 ≤ L) (hcap : 8 * (3 * L) ≤ H * W)
    (cover : GrayImage H W) (forgedMsg : List Byte) (hmsgLen : forgedMsg.length ≤ L)
    (forgedKey : Byte) :
    ∃ pkt', receiveBytePipeline hdim hL pkt' = some (forgedMsg, forgedKey, true) ∧
      ∀ coord, |((pkt'.stego coord).val : ℤ) - (cover coord).val| ≤ 1 := by
  obtain ⟨pkt', _, hrec, _, himp⟩ :=
    receiveBytePipeline_sendBytePipeline_fullAlphabet hdim hL hcap cover forgedMsg hmsgLen forgedKey
  exact ⟨pkt', hrec, himp⟩

/-- **Keyed HMAC Contrast (Section 2.1)**: unlike unkeyed `SHA-256` (which any attacker can
recompute), `Cslib.Crypto.HMAC.hmacSHA256` binds an out-of-band secret key `sk`; zero-padding `sk`
within one 64-byte SHA-256 block preserves the authentication tag identically. -/
theorem hmac_authentication_tag_zero_pad (sk msg : List Byte) (pad : ℕ)
    (h : sk.length + pad ≤ 64) :
    Cslib.Crypto.HMAC.hmacSHA256 (sk ++ List.replicate pad 0) msg =
      Cslib.Crypto.HMAC.hmacSHA256 sk msg :=
  Cslib.Crypto.HMAC.hmacSHA256_append_zeros sk msg pad h

end SecurityAnalysis

end Papers.arxiv_2110_01058
