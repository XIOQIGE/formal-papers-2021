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
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Digital Image LSB Steganography Stage (Sections 2.3, 2.5, 3, 4)

This module formalizes the digital-image steganographic embedding and extraction stage referenced in
Sections 2.3, 2.5, 3.A--3.B, and 4 of `arXiv:2110.01058`. Because Section 3 leaves the concrete
embedding rule unspecified, we formalize standard 1-bit least-significant-bit (LSB) spatial-domain
steganography on 8-bit grayscale images (`GrayImage H W`), together with its keyed permutation
variant (`keyedLsbEmbed` / `keyedLsbExtract`) reflecting the stego-key model of Section 2.5 and
reference [7].

## Main definitions

* `Papers.arxiv_2110_01058.GrayImage`: an `H × W` 8-bit grayscale image (`Fin H × Fin W → Byte`).
* `Papers.arxiv_2110_01058.setLsb`, `Papers.arxiv_2110_01058.getLsb`: single-pixel 1-bit LSB
  embedding and extraction.
* `Papers.arxiv_2110_01058.lsbEmbed`, `Papers.arxiv_2110_01058.lsbExtract`: raster-order
  LSB embedding and extraction.
* `Papers.arxiv_2110_01058.keyedLsbEmbed`, `Papers.arxiv_2110_01058.keyedLsbExtract`:
  stego-key permutation LSB embedding and extraction.

## Main results

* `lsbExtract_lsbEmbed`, `keyedLsbExtract_keyedLsbEmbed`: exact lossless bit recovery whenever the
  payload fits within the image capacity `bits.length ≤ H * W`.
* `lsbEmbed_imperceptible`, `keyedLsbEmbed_imperceptible`: pixelwise imperceptibility bound
  `|stego(i, j) - cover(i, j)| ≤ 1` across every pixel.
* `lsbEmbed_unchanged_beyond_payload`: every pixel past the embedded payload length is preserved
  identically.
-/

public section

namespace Papers.arxiv_2110_01058

open Cslib.Crypto

/-- An `H × W` 8-bit grayscale digital image using `Cslib.Crypto.Byte` (`Fin 256`) pixels. -/
abbrev GrayImage (H W : ℕ) := Fin H × Fin W → Byte

/-- Replace the least significant bit of an 8-bit pixel `p` with `b`. -/
@[expose] def setLsb (p : Byte) (b : Bool) : Byte :=
  ⟨(p.val / 2) * 2 + if b then 1 else 0, by
    have hp := p.isLt
    cases b <;> dsimp <;> omega⟩

/-- Extract the least significant bit of an 8-bit pixel `p`. -/
@[expose] def getLsb (p : Byte) : Bool :=
  decide (p.val % 2 = 1)

/-- Extracting the LSB after `setLsb` recovers the embedded bit exactly. -/
@[simp] theorem getLsb_setLsb (p : Byte) (b : Bool) : getLsb (setLsb p b) = b := by
  cases b <;> simp [getLsb, setLsb]

/-- Embedding the pixel's existing LSB leaves the pixel unchanged. -/
@[simp] theorem setLsb_getLsb (p : Byte) : setLsb p (getLsb p) = p := by
  apply Fin.ext
  by_cases h : p.val % 2 = 1 <;> simp [setLsb, getLsb, h] <;> omega

/-- Single-pixel imperceptibility: replacing the LSB alters pixel intensity by at most `1`. -/
theorem setLsb_dist_le_one (p : Byte) (b : Bool) :
    |((setLsb p b).val : ℤ) - (p.val : ℤ)| ≤ 1 := by
  cases b <;> simp only [setLsb, ↓reduceIte, Bool.false_eq_true] <;>
    rw [abs_le] <;> constructor <;> omega

/-- Raster-order bijection between flat pixel indices `Fin (H * W)` and coordinates `Fin H × Fin W`.
-/
def pixelRasterEquiv (H W : ℕ) : Fin (H * W) ≃ Fin H × Fin W :=
  finProdFinEquiv.symm

/-- Embed a bit list `bits` into `cover` along a stego-key pixel permutation `π`. Pixels whose
permuted rank exceeds `bits.length` remain identical to `cover`. -/
def keyedLsbEmbed {H W : ℕ} (π : Equiv.Perm (Fin (H * W)))
    (cover : GrayImage H W) (bits : List Bool) : GrayImage H W :=
  fun coord ↦
    let idx := π.symm ((pixelRasterEquiv H W).symm coord)
    match bits[idx.val]? with
    | some b => setLsb (cover coord) b
    | none => cover coord

/-- Extract `len` bits from `stego` along the stego-key pixel permutation `π`. -/
def keyedLsbExtract {H W : ℕ} (π : Equiv.Perm (Fin (H * W)))
    (stego : GrayImage H W) (len : ℕ) : List Bool :=
  (List.finRange (H * W)).take len |>.map fun idx ↦
    getLsb (stego (pixelRasterEquiv H W (π idx)))

/-- Unkeyed raster-order 1-bit LSB embedding (`π = Equiv.refl`). -/
def lsbEmbed {H W : ℕ} (cover : GrayImage H W) (bits : List Bool) : GrayImage H W :=
  keyedLsbEmbed (Equiv.refl _) cover bits

/-- Unkeyed raster-order 1-bit LSB extraction (`π = Equiv.refl`). -/
def lsbExtract {H W : ℕ} (stego : GrayImage H W) (len : ℕ) : List Bool :=
  keyedLsbExtract (Equiv.refl _) stego len

/-- Length of extracted bitstream when `len ≤ H * W`. -/
@[simp] theorem length_keyedLsbExtract {H W : ℕ} (π : Equiv.Perm (Fin (H * W)))
    (stego : GrayImage H W) {len : ℕ} (hlen : len ≤ H * W) :
    (keyedLsbExtract π stego len).length = len := by
  simp [keyedLsbExtract, Nat.min_eq_left hlen]

/-- **Exact Recovery of Keyed LSB Steganography**: whenever `bits.length ≤ H * W` (the embedding
capacity of the `H × W` image), `keyedLsbExtract` recovers `bits` bit-for-bit. -/
theorem keyedLsbExtract_keyedLsbEmbed {H W : ℕ} (π : Equiv.Perm (Fin (H * W)))
    (cover : GrayImage H W) (bits : List Bool) (hcap : bits.length ≤ H * W) :
    keyedLsbExtract π (keyedLsbEmbed π cover bits) bits.length = bits := by
  apply List.ext_getElem
  · exact length_keyedLsbExtract π _ hcap
  · intro i hi₁ hi₂
    simp only [keyedLsbExtract, List.getElem_map, List.getElem_take, List.getElem_finRange]
    simp only [keyedLsbEmbed, Equiv.symm_apply_apply]
    simp [hi₂]

/-- **Exact Recovery of Raster LSB Steganography**: whenever `bits.length ≤ H * W`, `lsbExtract`
recovers `bits` bit-for-bit. -/
theorem lsbExtract_lsbEmbed {H W : ℕ} (cover : GrayImage H W) (bits : List Bool)
    (hcap : bits.length ≤ H * W) :
    lsbExtract (lsbEmbed cover bits) bits.length = bits :=
  keyedLsbExtract_keyedLsbEmbed (Equiv.refl _) cover bits hcap

/-- **Imperceptibility Bound (Section 2.3)**: keyed LSB steganography perturbs every pixel value by
at most `1` gray level out of `255`. -/
theorem keyedLsbEmbed_imperceptible {H W : ℕ} (π : Equiv.Perm (Fin (H * W)))
    (cover : GrayImage H W) (bits : List Bool) (coord : Fin H × Fin W) :
    |((keyedLsbEmbed π cover bits coord).val : ℤ) - (cover coord).val| ≤ 1 := by
  dsimp only [keyedLsbEmbed]
  split
  · exact setLsb_dist_le_one (cover coord) _
  · simp

/-- **Imperceptibility Bound (Raster LSB)**: every pixel in `lsbEmbed cover bits` differs from the
corresponding cover pixel by at most `1` gray level. -/
theorem lsbEmbed_imperceptible {H W : ℕ} (cover : GrayImage H W) (bits : List Bool)
    (coord : Fin H × Fin W) :
    |((lsbEmbed cover bits coord).val : ℤ) - (cover coord).val| ≤ 1 :=
  keyedLsbEmbed_imperceptible (Equiv.refl _) cover bits coord

/-- **Locality / Unmodified Cover Region**: every pixel whose permuted index is at least
`bits.length` is left completely untouched by `keyedLsbEmbed`. -/
theorem keyedLsbEmbed_unchanged_beyond_payload {H W : ℕ} (π : Equiv.Perm (Fin (H * W)))
    (cover : GrayImage H W) (bits : List Bool) (coord : Fin H × Fin W)
    (hge : bits.length ≤ (π.symm ((pixelRasterEquiv H W).symm coord)).val) :
    keyedLsbEmbed π cover bits coord = cover coord := by
  dsimp only [keyedLsbEmbed]
  rw [List.getElem?_eq_none hge]

/-- **Locality for Raster LSB**: pixels at raster index `≥ bits.length` are completely untouched. -/
theorem lsbEmbed_unchanged_beyond_payload {H W : ℕ} (cover : GrayImage H W) (bits : List Bool)
    (coord : Fin H × Fin W) (hge : bits.length ≤ ((pixelRasterEquiv H W).symm coord).val) :
    lsbEmbed cover bits coord = cover coord :=
  keyedLsbEmbed_unchanged_beyond_payload (Equiv.refl _) cover bits coord hge

end Papers.arxiv_2110_01058
