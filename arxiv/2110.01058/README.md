# Lean 4 Formalization of `arXiv:2110.01058`

A Lean 4 formalization of the cryptographic, transform-domain, lossless compression, and
steganographic architecture proposed in *"Architecture of Network Camera Photo Authentication
Scheme using Steganography Approach"* (`arXiv:2110.01058`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external theorem axioms.

## Source & Attribution

- **Title**: *Architecture of Network Camera Photo Authentication Scheme using Steganography Approach*
- **Author(s)**: Ahmad M. Nagm, Khaled Y. Youssef, Mohammad I. Youssef
- **Copyright**: Copyright © 2021 Ahmad M. Nagm, Khaled Y. Youssef, Mohammad I. Youssef (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.01058 (`arXiv:2110.01058`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Because `arXiv:2110.01058` is an applied engineering and architecture manuscript containing no
formal theorem/proof environments, this formalization faithfully models each concrete mathematical
component described in Sections 2.6, 2.7, 3, and 4 on canonical `Mathlib` and `CslibFrontier`
carriers, proves their exact invertibility, optimality, capacity, imperceptibility, and end-to-end
pipeline recovery properties, and formally analyzes the scheme's structural constraints and
unauthenticated forgery properties. All proofs hold under standard Lean axioms.

## Module Overview

- `Papers/arxiv_2110_01058.lean`: Top-level package export re-exporting all submodules under
  `namespace Papers.arxiv_2110_01058`.
- `Papers/arxiv_2110_01058/Ciphers.lean`: Modular Caesar shift cipher (`ZMod n` and
  `Cslib.Crypto.Byte`), one-symbol perfect secrecy via `Cslib.Crypto.Protocols.PerfectSecrecy.additiveOTP`,
  multi-symbol difference invariance and single-pair known-plaintext key recovery, and the
  `3 × 3` Hill cipher over `ZMod 26` (`hillDecrypt_hillEncrypt`, `hill_isUnit_det_iff_coprime`).
- `Papers/arxiv_2110_01058/DCT.lean`: Orthonormal 1D and 2D Type-II Discrete Cosine Transform
  (`dctMatrix_mul_transpose`, `transpose_mul_dctMatrix`, `idct2D_dct2D`, `dct2D_apply`,
  `dct2D_dc_coeff_eight`, `dct2D_energy_eq`), JPEG scalar quantization error bound and lossiness
  (`abs_dequantize_quantize_sub_le`, `quantizeCoeff_not_injective_on_int`), and the bijective
  standard `8 × 8` JPEG zig-zag scan (`zigzagEquiv8`, `zigzag_spatial_freq_mono`).
- `Papers/arxiv_2110_01058/Compression.lean`: Empirical-frequency Huffman coding built directly on
  `CslibFrontier.Algorithms.Lean.Huffman` (`CodeTree`, `huffman`, `huffman_spec`,
  `huffman_optimal_isPrefixFree`, `huffman_optimal_isUniquelyDecodable`), proving lossless
  round-trip decoding, prefix-free/uniquely-decodable optimality, and the fixed-length `k`-bit
  upper bound (`huffman_compressed_length_le_fixedLength`).
- `Papers/arxiv_2110_01058/Steganography.lean`: 1-bit spatial-domain LSB steganography on 8-bit
  grayscale images `GrayImage H W` (both raster-order and stego-key permutation variants), proving
  exact bit recovery within image capacity (`lsbExtract_lsbEmbed`, `keyedLsbExtract_keyedLsbEmbed`),
  pixelwise imperceptibility `|stego(i, j) - cover(i, j)| ≤ 1` (`lsbEmbed_imperceptible`), and
  locality beyond the embedded payload.
- `Papers/arxiv_2110_01058/Pipeline.lean`: End-to-end Section 3 Send/Receive authentication
  pipeline integrating Caesar encryption, FIPS 180-4 `Cslib.Crypto.SHA2.sha256`, 3-row zero-padding
  and `8 × 8`-block reshaping (`blockReshapeEquiv`), orthonormal 2D DCT-II + zig-zag
  (`dctZigzagInverse_dctZigzagForward`), empirical Huffman coding, and LSB embedding
  (`receiveFull_sendFull`, `receiveBytePipeline_sendBytePipeline_fullAlphabet`), together with
  passive tamper detection (`verify_false_of_tampered_message_no_collision`), public key/message
  exposure (`public_key_and_message_recovery`), universal unauthenticated forgery
  (`universal_forgery_full`, `universal_forgery_byte`), and keyed HMAC contrast
  (`hmac_authentication_tag_zero_pad`).
- `Papers/arxiv_2110_01058/Witnesses.lean`: Unconditional non-degenerate intended-domain witnesses
  at the Section 3/4 dimensions (`256 × 256` cover image `sampleCover256`, `L = 128`,
  `numBlocks = 6`, plaintext `"I'm so proud to be Egyptian"`, key `16`) and Section 4 numerical
  checks (`sec4_compression_ratio_bounds`, `sec4_image_capacity_check`).

## Source-to-Lean Correspondence

| Source section (`paper.md`) | Key Lean declarations (`Papers.arxiv_2110_01058.*`) |
| :--- | :--- |
| §2.1 Data integrity / keyed MAC | `sha256Digest`, `length_sha256DigestBits`, `hmac_authentication_tag_zero_pad` |
| §2.2, §2.5 Symmetric ciphers | `caesarShiftDecrypt_encrypt`, `caesarOneSymbol_perfectlySecret`, `caesarByteKeyFromPair_encrypt`, `caesarShift_sub_invariant` |
| §2.3, §2.5 Steganography | `GrayImage`, `keyedLsbExtract_keyedLsbEmbed`, `lsbExtract_lsbEmbed`, `lsbEmbed_imperceptible`, `lsbEmbed_unchanged_beyond_payload` |
| §2.6(1) JPEG 2D DCT-II (Eq. (1)) | `dctMatrix_mul_transpose`, `transpose_mul_dctMatrix`, `dct2D_apply`, `dct2D_dc_coeff`, `dct2D_dc_coeff_eight`, `idct2D_dct2D`, `dct2D_energy_eq` |
| §2.6(2) Quantization | `quantizeCoeff`, `dequantizeCoeff`, `abs_dequantize_quantize_sub_le`, `quantizeCoeff_not_injective_on_int` |
| §2.6(3) 8×8 Zig-zag scan | `zigzagEquiv8`, `zigzagUnscan8_zigzagScan8`, `zigzagScan8_zero`, `zigzagScan8_last`, `zigzag_spatial_freq_mono` |
| §2.6(4) Huffman coding | `empiricalWeight`, `huffmanTreeFor`, `huffman_lossless_roundtrip`, `huffman_compressed_length_eq_weightedPathLength`, `huffman_compressed_length_optimal_isPrefixFree`, `huffman_compressed_length_le_fixedLength` |
| §2.7 Hill cipher mod 26 | `hillEncrypt`, `hillDecrypt`, `hill_isUnit_det_iff_coprime`, `hillDecrypt_hillEncrypt`, `hillDecryptRow_hillEncryptRow`, `hill_row_vs_col_ne` |
| §3.A–3.B Combined Send/Receive | `assembleRows`, `blockReshapeEquiv`, `dctZigzagInverse_dctZigzagForward`, `AuthPacket`, `sendFull`, `receiveFull`, `receiveFull_sendFull`, `receiveBytePipeline_sendBytePipeline_fullAlphabet` |
| §3 Integrity & security analysis | `verify_false_of_tampered_message_no_collision`, `public_key_and_message_recovery`, `universal_forgery_full`, `universal_forgery_byte` |
| §3–§4 Dimensions & experiments | `sec3_send_receive_dim_mismatch`, `sec3_8x48_block_count`, `sec4_plaintext_ciphertext_length_mismatch`, `sec4_compression_ratio_bounds`, `sec4_image_capacity_check`, `witness_full_dct_pipeline_256x256`, `witness_byte_pipeline_256x256`, `witness_forgery_pair_256x256` |

## Formalization Notes

1. **OCR corruption in Section 2.6 Equation (1) (`paper.md:63`):** The staged text of Equation (1)
   contains corrupted `\omega` placeholders in the 2D DCT formula. Following the paper's prose
   description of the `8 × 8` DC coefficient (`paper.md:60`) and its citation of Gonzalez & Woods
   [5], `DCT.lean` formalizes the standard orthonormal 2D Type-II DCT `C_M * P * C_Nᵀ` and proves
   both its double-sum expansion (`dct2D_apply`) and exact inversion (`idct2D_dct2D`).
2. **Hill cipher multiplication order in Section 2.7 (`paper.md:82-84`):** Section 2.7 writes both
   `C = P K mod 26` (row-vector convention, line 82) and `C = E_k(p) = K P`, `P = K⁻¹ C`
   (column-vector convention, lines 83–84). Both conventions are proved invertible whenever
   `K.det.val.Coprime 26` (`hillDecrypt_hillEncrypt`, `hillDecryptRow_hillEncryptRow`), and
   `hill_row_vs_col_ne` witnesses that the two expressions disagree on the invertible key
   `sampleHillKey`.
3. **Dimensional inconsistencies in Section 3 (`paper.md:90-91`):** Section 3.A states that
   `SHA-256` outputs 256 bits, then writes that zero-padding yields a `3 × 128 = 384`-element block
   `D` reshaped to `8 × 48` ("48 blocks"), whereas Section 3.B reshapes the IDCT output back to
   `3 × 256`. The theorems `sec3_send_receive_dim_mismatch` (`3 * 128 ≠ 3 * 256`) and
   `sec3_8x48_block_count` (`8 * 48 = 6 * (8 * 8) ≠ 48 * (8 * 8)`) record these discrepancies; the
   formalized pipeline is parametrized cleanly by any consistent factorization `3 * L = numBlocks *
   64` (`sec3_consistent_dim_128` for `L = 128, numBlocks = 6`, and `sec3_consistent_dim_256` for
   `L = 256, numBlocks = 12`).
4. **Quantization vs. lossless recovery (`paper.md:67,90-91`):** While Section 2.6 reviews lossy
   JPEG quantization `Dq(u, v) = round(D(u, v) / Q(u, v))`, Section 3 applies DCT, zig-zag
   reordering, and Huffman coding without mentioning quantization. `quantizeCoeff_not_injective_on_int`
   proves that quantization with any step size `q ≥ 2` is non-injective even on integer inputs, so
   exact recovery of the encrypted message, key, and SHA-256 digest requires omitting lossy
   quantization (as modeled in `sendFull` / `receiveFull`).
5. **Steganographic embedding specification (`paper.md:90-91`):** Section 3 leaves the concrete
   pixel-embedding rule unspecified (referring to Figure 2, which is not staged in `source/`).
   `Steganography.lean` formalizes standard 1-bit spatial-domain LSB steganography on `GrayImage H W`
   (and its stego-key permutation variant, reflecting Section 2.5 and reference [7]).
6. **Key exposure and unauthenticated forgery in Section 3 (`paper.md:90-91`):** Because the Send
   phase embeds the private key `P` inside row 1 of `D` alongside the Caesar ciphertext `E(m)` and
   the unkeyed digest `SHA-256(m)` with no secret MAC or signature key, the keyless receiver
   recovers both `m` and `P` (`public_key_and_message_recovery`), and any active adversary with zero
   secret knowledge can forge a valid packet for any message within capacity
   (`universal_forgery_full`, `universal_forgery_byte`, witnessed concretely in
   `witness_forgery_pair_256x256`). Passive tampering that alters the message while leaving the
   embedded SHA-256 digest unchanged is detected absent a hash collision
   (`verify_false_of_tampered_message_no_collision`). Keyed authentication requires an out-of-band
   secret key, contrasted via `Cslib.Crypto.HMAC.hmacSHA256` in `hmac_authentication_tag_zero_pad`.
7. **Section 4 worked example (`paper.md:101`):** `sec4_plaintext_ciphertext_length_mismatch`
   verifies that the plaintext `"I'm so proud to be Egyptian"` (length 27) and the printed encoded
   text `"YUUU Ydjuhdqjyedqb Sedvuhudsu ed Secfkjuh Udwyduuhydw qdt coijuci 8YSSUc9"` (length 73)
   have different lengths (and the printed hex digest has 128 hex characters, i.e. 512 bits rather
   than 256 bits). The reported compression ratio `384 / 188 ≈ 2.0426` and capacity `1344 ≤ 256 ×
   256 = 65536` are verified in `sec4_compression_ratio_bounds` and `sec4_image_capacity_check`.

## Upstream Libraries Reused

- **`CslibFrontier`**:
  - `CslibFrontier.Crypto.Primitives.ByteString` (`Byte`, `FixedBytes`, `bytesToBitsBE`)
  - `CslibFrontier.Crypto.Primitives.Hash.SHA2` (`Cslib.Crypto.SHA2.sha256`)
  - `CslibFrontier.Crypto.Primitives.Hash.HMAC` (`Cslib.Crypto.HMAC.hmacSHA256`, `hmacSHA256_append_zeros`)
  - `CslibFrontier.Crypto.Protocols.PerfectSecrecy.ShannonCiphers` (`additiveOTP`, `additiveOTP_perfectlySecret`)
  - `CslibFrontier.Algorithms.Lean.Huffman.{Basic,Optimality,TwoQueue}` (`CodeTree`, `huffman`, `huffman_spec`, `CodeTree.encode`, `CodeTree.decode`, `CodeTree.decode_encode`, `huffman_optimal_isPrefixFree`, `huffman_optimal_isUniquelyDecodable`)
- **`Mathlib`**: `ZMod`, `Matrix` (`Matrix.det`, `Matrix.inv`, `Matrix.nonsing_inv_mul`, `Matrix.trace`), `Real.cos`/`Real.sin`/`Real.sqrt`, `round` (`abs_sub_round`), `finProdFinEquiv`, `InformationTheory.IsPrefixFree`, `InformationTheory.IsUniquelyDecodable`.
