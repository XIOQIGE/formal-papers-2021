# Image Protection against Forgery and Pixel Tampering based on a Triple Hybrid Security Approach (`arXiv:2110.09520`)

## Source & Attribution

- **Title**: *Image Protection against Forgery and Pixel Tampering based on a Triple Hybrid Security Approach*
- **Author(s)**: Ahmed M. Nagm, Mohamed Torky, Mohammed Mahmoud Abo Ghazala, Hosam Eldin Fawzan Sayed
- **Copyright**: Copyright © 2021 Ahmed M. Nagm, Mohamed Torky, Mohammed Mahmoud Abo Ghazala, Hosam Eldin Fawzan Sayed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.09520 (`arXiv:2110.09520`); DOI: https://doi.org/10.1007/978-3-030-31129-2_54
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical architecture and image quality metrics of `arXiv:2110.09520` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The source preprint is an applied cryptography and digital image-processing study whose Section 3 evaluation (Tables 1–4, Figures 3–5) reports empirical MATLAB 8.5 measurements on five JPEG images from the MCC-F220 dataset rather than formal mathematical proofs. This formalization models:

1. **Section 2 (5-Stage Triple Hybrid Protection Architecture)**: 8-bit `m × n` RGB channel matrices (`RGBImage`), CFA splitting/demosaicing (`cfaEquiv`), `SOI` key derivation (`deriveSOI`), pixelwise Green–Blue XOR (`gbXor`), exact `4 × 4`-pixel (128-bit) block packing (`blockPackEquiv`, via `Cslib.BitString.equivBitVec`) and block-cipher lifting (`encryptBlockMatrixPerm`), bit-plane substitution (`setBit`, `substChannel` for `lsbBit`, `fourthBit`, `msbBit`), the full 5-stage map (`protectImage`), and its induced verification predicate (`verifyImage`).
2. **Section 3 (Equations 1–5 — Image Quality Metrics)**: `MAE` (`mae`, `matrixMAE`, `rgbMAE`), `MSE` (`mse`, `matrixMSE`, `rgbMSE`), `PSNR` (`psnr`, `rgbPSNR` with `R = 255`), `SSIM` (`ssim`), and `UIQI` (`uiqi`), together with metric axioms, Cauchy–Schwarz bounds (`mae_sq_le_mse`, `sampleCov_sq_le`), exact RGB channel-average decomposition, strict PSNR antitonicity and power-of-4 scaling (`psnr_scale_pow_four`), symmetry, boundedness (`abs_ssim_le_one`, `abs_uiqi_le_one`), three-factor simplification (`uiqi_eq_simplified`), and uniqueness of the maximum `1` (`ssim_eq_one_iff`, `uiqi_eq_one_iff`).
3. **Analytical Bit-Plane Optimality & Security Boundaries**: exact bit-plane distortion formulas (`rgbMAE_protectImage`, `rgbMSE_protectImage`), worst-case bounds (`lsb_worstCase_bounds`), fixed-flip-rate bit-plane dominance (`bitPlane_strict_dominance_fixed_mask`), exact uniform-cipher expectations (`expected_rgbMAE_subst`: `2^k / 6`; `expected_rgbMSE_subst`: `4^k / 6`), strict optimality of LSB (`lsb_strictly_optimal_expected`), analytical PSNR bracketing (`expected_lsb_psnr_bounds`: `55 < PSNR(255, 1/6) < 56` dB), completeness (`verifyImage_protectImage`), Red-bit tamper detection (`red_embedded_bit_tamper_detected`), bijective single-pixel Green/Blue cipher sensitivity (`single_pixel_gb_cipher_sensitivity`), two formal structural forgery boundaries (`red_non_embedded_bit_tamper_undetected`, `synchronized_gb_tamper_undetected`), and an unconditional `4 × 4` non-degenerate witness (`concrete_nondegenerate_witness`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2110_09520` | Top-level re-export umbrella (`Papers/arxiv_2110_09520.lean`). |
| `Papers.arxiv_2110_09520.Defs` | `RGBImage`, `cfaEquiv`, `deriveSOI`, `gbXor`, `blockPackEquiv`, `encryptBlockMatrixPerm`, `setBit`, `substChannel`, `protectImage`, `verifyImage`, `flipCount`, `flipFrac`, and exact bit-flip arithmetic. |
| `Papers.arxiv_2110_09520.ImageQuality` | Equations (1)–(5) (`mae`, `mse`, `psnr`, `ssim`, `uiqi`), empirical statistics (`sampleMean`, `sampleVar`, `sampleCov`), RGB decompositions, PSNR scaling, boundedness, and uniqueness of `1`. |
| `Papers.arxiv_2110_09520.SecurityAndOptimality` | Exact distortion formulas, worst-case and uniform-cipher LSB optimality, completeness, tamper detection, structural forgery boundaries, and `concrete_nondegenerate_witness`. |

## Source Correspondence

| Source item (`paper.md`) | Lean 4 declaration(s) in `Papers.arxiv_2110_09520` |
| :--- | :--- |
| Section 2, Stage 1: `SOI` hash key derivation (L34, L41) | `deriveSOI`, `deriveSOI_injective` |
| Section 2, Stages 2 & 5: CFA / RGB demosaicing (L42, L53) | `RGBImage`, `cfaEquiv` |
| Section 2, Stage 3: `GM ⊕ BM` & `4 × 4` (128-bit) AES block cipher (L35, L43) | `gbXor`, `blockPackEquiv`, `encryptBlockMatrixPerm` |
| Section 2, Stage 4: Bit-plane substitution (`LSB`, `#4-SB`, `MSB`) (L36, L44) | `lsbBit`, `fourthBit`, `msbBit`, `setBit`, `substChannel`, `abs_setBit_toNat_sub`, `sq_setBit_toNat_sub` |
| Section 2, Stages 1–5: Triple hybrid protection & verification (L32–L54) | `authBits`, `protectImage`, `verifyImage`, `verifyImage_protectImage`, `red_embedded_bit_tamper_detected`, `single_pixel_gb_cipher_sensitivity` |
| Section 2: One-pixel attack scope & structural boundaries (L30–L32) | `red_non_embedded_bit_tamper_undetected`, `synchronized_gb_tamper_undetected` |
| Section 3, Eq. (1): Mean Absolute Error `MAE` (L74–L79) | `mae`, `matrixMAE`, `rgbMAE`, `mae_nonneg`, `mae_comm`, `mae_eq_zero_iff`, `mae_triangle`, `rgbMAE_eq_avg` |
| Section 3, Eq. (2): Mean Square Error `MSE` (L80–L86) | `mse`, `matrixMSE`, `rgbMSE`, `mse_nonneg`, `mse_comm`, `mse_eq_zero_iff`, `mae_sq_le_mse`, `rgbMSE_eq_avg` |
| Section 3, Eq. (3): Peak Signal-to-Noise Ratio `PSNR` (L87–L92) | `maxPixelVal`, `psnr`, `rgbPSNR`, `psnr_strictAnti_mse`, `psnr_anti_mse`, `psnr_scale_pow_four`, `psnr_bounds_of_pow` |
| Section 3, Eq. (4): Structural Similarity Index `SSIM` (L93–L98) | `sampleMean`, `sampleVar`, `sampleCov`, `ssim`, `ssim_denom_pos`, `ssim_comm`, `ssim_self`, `abs_ssim_le_one`, `ssim_eq_one_iff` |
| Section 3, Eq. (5): Universal Image Quality Index `UIQI` (L99–L103) | `uiqi`, `uiqi_eq_simplified`, `uiqi_comm`, `uiqi_self`, `abs_uiqi_le_one`, `uiqi_eq_one_iff` |
| Abstract & Section 3: LSB preserves image quality best across bit planes (L10, L105–L147) | `rgbMAE_protectImage`, `rgbMSE_protectImage`, `lsb_worstCase_bounds`, `bitPlane_strict_dominance_fixed_mask`, `expected_rgbMAE_subst`, `expected_rgbMSE_subst`, `lsb_strictly_optimal_expected`, `expected_lsb_psnr_bounds`, `expected_bitPlane_scaling_law` |
| Unconditional non-degenerate `4 × 4` witness | `witnessImage`, `witnessCipherPerm`, `concrete_nondegenerate_witness` |

## Formalization Notes

1. **Key-length and hash notation (`paper.md:34-43`, `arXiv:2110.09520`)**: Section 2 describes Stage 1 as *"MD5 hashing based on SHA-160"* yielding a *"fixed length-160 bit hash code called Secret Originality Identifier (SOI)"* (`paper.md:34`), while later writing *"SOI (16 bits)"* (`paper.md:41`) and *"first 16 bits of SOI as a key"* for *"AES-128"* on *"4*4 pixels"* (`paper.md:35, 43`). Since a `4 × 4` tile of 8-bit pixels is 16 bytes (128 bits) and AES-128 takes a 16-byte (128-bit) key, `Defs.lean` keeps Stage 1 parameterized via `deriveSOI` over arbitrary `CameraID`, `Digest`, and `Key` types and formalizes Stage 3 over exact `4 × 4`-byte / `BitVec 128` block permutations (`blockPackEquiv`, `encryptBlockMatrixPerm`, reusing `Cslib.BitString.equivBitVec`).
2. **Verification predicate and one-pixel attack boundaries (`paper.md:30-54`, `arXiv:2110.09520`)**: The paper specifies the 5-stage embedding pipeline without writing out the verification algorithm. `verifyImage` captures the canonical recomputation check matching bit plane `k` of `RM` against `authBits` computed from `GM ⊕ BM`. Because the Red channel is not fed into `GM ⊕ BM` or the block cipher, and `GM ⊕ BM` depends only on the XOR of Green and Blue, `red_non_embedded_bit_tamper_undetected` and `synchronized_gb_tamper_undetected` prove under standard Lean axioms that flipping any non-embedded Red bit `j ≠ k`, or XORing both Green and Blue by the same nonzero mask `δ`, produces a distinct image that still passes `verifyImage`.
3. **OCR formatting in Equations (1)–(5) (`paper.md:74-103`, `arXiv:2110.09520`)**: The staged Markdown transcription of Equations (1)–(5) contains OCR artifacts in summation notation and fraction bars; `ImageQuality.lean` formalizes the standard mathematical definitions of MAE, MSE, PSNR (`R = 255`), SSIM, and UIQI cited in [31].
4. **Bit-plane scaling in Tables 1–3 (`paper.md:107-147`, `arXiv:2110.09520`)**: Averaged uniformly over all `2^(m * n)` binary authentication bit-matrices, `expected_rgbMSE_subst` proves `E[MSE] = 4^k / 6` and `expected_bitPlane_scaling_law` proves an exact `20 log₁₀ 2 ≈ 6.02` dB PSNR reduction per increment of `k`. Table 1 (`MSE ≈ 0.1666 ≈ 1/6`, `PSNR ≈ 55.915` dB) agrees closely with `k = 0` (`expected_lsb_psnr_bounds`), whereas Tables 2 (`MSE ≈ 0.664 ≈ 4/6`, `PSNR ≈ 49.91` dB) and 3 (`MSE ≈ 2.677 ≈ 16/6`, `PSNR ≈ 43.85` dB) exhibit `1 : 4 : 16` MSE scaling corresponding to consecutive bit planes `k = 0, 1, 2` rather than literal bit positions `k = 0, 3, 7`. Our theorems hold uniformly for all `k : Fin 8`.
5. **Empirical tables and plots (`paper.md:56-182`, `arXiv:2110.09520`)**: Tables 1–4 and Figures 3–5 report MATLAB 8.5 numerical measurements on five MCC-F220 JPEG images (`Mug`, `Lane`, `Sea`, `Library`, `Garden`) and external baseline methods (SGVC [30], MW [32]); these empirical measurements are not formal mathematical claims and are outside the scope of proof.
