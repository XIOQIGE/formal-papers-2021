module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Su, Shan Yang, Shuqing Zhang, Songsen
   Yu, "A Color Image Steganography Based on Frequency Sub-band Selection", arXiv:2112.14437,
   https://arxiv.org/abs/2112.14437. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RGB Color Images and Single-Channel (B-Channel) Steganographic Embedding

Formalizes the RGB color image carrier, single-channel (blue-channel) embedding model, distortion
metrics, channel modification fraction, and bit-per-pixel (bpp) capacity relationships from
Section 2.2 (`main.tex`, L86), Section 3.1 (L104–L123), and
Section 4.1.3 (L255) of Su–Yang–Zhang–Yu (`arXiv:2112.14437`).

## Main definitions

- `ColorImage`: three-channel RGB color image over an arbitrary pixel index type `ι`.
- `embedBlueChannel`: replaces only the B channel of an RGB cover image, leaving R and G intact.
- `channelSqNorm`, `channelSqDist`, `rgbSqDist`: squared Euclidean (`ℓ²`) energy and distortion.
- `channelMeanAbsError`, `rgbMeanAbsError`: mean absolute pixel error across one or three channels.
- `modifiedChannelSet`: set of `(channel, pixel)` coordinates modified between two RGB images.
- `stegoCapacityBpp`: steganographic payload capacity in bits per pixel (`channels * bitDepth`).

## Main results

- `rgbSqDist_embedBlueChannel`: embedding only into the B channel isolates the RGB squared `ℓ²`
  distortion identically to the B-channel squared `ℓ²` distortion.
- `rgbMeanAbsError_embedBlueChannel`: the 3-channel RGB mean absolute error under B-channel
  embedding is exactly one third of the B-channel mean absolute error.
- `modifiedChannelSet_embedBlueChannel_fraction_le`: B-channel embedding modifies at most `1 / 3`
  of all `(channel, pixel)` entries of a cover image, with exact equality `1 / 3` when every B-pixel
  changes (`modifiedChannelSet_embedBlueChannel_fraction_eq`).
- `grayscale_capacity_eq_one_third_color`: hiding a grayscale secret image has exactly one third
  the capacity of hiding an RGB color secret image (`8` bpp vs. `24` bpp for 8-bit channels).
-/

public section

namespace Papers.arxiv_2112_14437

/-- A three-channel RGB color image indexed by a pixel domain `ι`. -/
@[ext]
structure ColorImage (ι : Type*) where
  /-- Red channel intensity values. -/
  red : ι → ℝ
  /-- Green channel intensity values. -/
  green : ι → ℝ
  /-- Blue channel intensity values. -/
  blue : ι → ℝ

/-- Channel selector viewing an RGB `ColorImage` as a `Fin 3`-indexed family of channels
(`0 = R`, `1 = G`, `2 = B`). -/
def ColorImage.channel {ι : Type*} (img : ColorImage ι) : Fin 3 → ι → ℝ
  | 0 => img.red
  | 1 => img.green
  | 2 => img.blue

/-- Channel selector at index `0` is the red channel. -/
@[simp]
theorem ColorImage.channel_zero {ι : Type*} (img : ColorImage ι) :
    img.channel 0 = img.red := by rfl

/-- Channel selector at index `1` is the green channel. -/
@[simp]
theorem ColorImage.channel_one {ι : Type*} (img : ColorImage ι) :
    img.channel 1 = img.green := by rfl

/-- Channel selector at index `2` is the blue channel. -/
@[simp]
theorem ColorImage.channel_two {ι : Type*} (img : ColorImage ι) :
    img.channel 2 = img.blue := by rfl

/-- Embeds a modified blue channel `newBlue` into `cover`, keeping the red and green channels
unchanged (Section 3.1 of `arXiv:2112.14437`). -/
def embedBlueChannel {ι : Type*} (cover : ColorImage ι) (newBlue : ι → ℝ) : ColorImage ι where
  red := cover.red
  green := cover.green
  blue := newBlue

/-- B-channel embedding preserves the red channel identically. -/
@[simp]
theorem embedBlueChannel_red {ι : Type*} (cover : ColorImage ι) (newBlue : ι → ℝ) :
    (embedBlueChannel cover newBlue).red = cover.red := by rfl

/-- B-channel embedding preserves the green channel identically. -/
@[simp]
theorem embedBlueChannel_green {ι : Type*} (cover : ColorImage ι) (newBlue : ι → ℝ) :
    (embedBlueChannel cover newBlue).green = cover.green := by rfl

/-- B-channel embedding sets the blue channel to `newBlue`. -/
@[simp]
theorem embedBlueChannel_blue {ι : Type*} (cover : ColorImage ι) (newBlue : ι → ℝ) :
    (embedBlueChannel cover newBlue).blue = newBlue := by rfl

/-- Embedding the original blue channel recovers the cover image identically. -/
@[simp]
theorem embedBlueChannel_self {ι : Type*} (cover : ColorImage ι) :
    embedBlueChannel cover cover.blue = cover := by
  ext i <;> rfl

/-- Squared Euclidean (`ℓ²`) energy of a single-channel image `u : ι → ℝ`. -/
def channelSqNorm {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  ∑ i : ι, (u i) ^ 2

/-- Squared Euclidean (`ℓ²`) distortion between two single-channel images `u, v : ι → ℝ`. -/
def channelSqDist {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, (u i - v i) ^ 2

/-- Squared Euclidean (`ℓ²`) distortion between two RGB color images, summed over all pixels
and all three channels. -/
def rgbSqDist {ι : Type*} [Fintype ι] (x y : ColorImage ι) : ℝ :=
  channelSqDist x.red y.red + channelSqDist x.green y.green + channelSqDist x.blue y.blue

/-- Mean absolute error per pixel of a single channel. -/
noncomputable def channelMeanAbsError {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  (∑ i : ι, |u i - v i|) / (Fintype.card ι : ℝ)

/-- Mean absolute error per channel entry across all three RGB channels. -/
noncomputable def rgbMeanAbsError {ι : Type*} [Fintype ι] (x y : ColorImage ι) : ℝ :=
  (∑ i : ι, (|x.red i - y.red i| + |x.green i - y.green i| + |x.blue i - y.blue i|)) /
    (3 * (Fintype.card ι : ℝ))

/-- Set of `(channel, pixel)` coordinates where two RGB color images differ. -/
def modifiedChannelSet {ι : Type*} (x y : ColorImage ι) : Set (Fin 3 × ι) :=
  {p | x.channel p.1 p.2 ≠ y.channel p.1 p.2}

/-- Payload capacity in bits per pixel (`bpp`) for hiding a `channels`-channel secret image with
`bitDepth` bits per channel into a same-size cover image (Section 2.2, L86; Section 4.1.3, L255). -/
def stegoCapacityBpp (channels bitDepth : ℕ) : ℕ :=
  channels * bitDepth

section SqNormAndDist

variable {ι : Type*} [Fintype ι]

/-- Single-channel squared energy is nonnegative. -/
theorem channelSqNorm_nonneg (u : ι → ℝ) : 0 ≤ channelSqNorm u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared energy of the zero channel is zero. -/
@[simp]
theorem channelSqNorm_zero : channelSqNorm (0 : ι → ℝ) = 0 := by
  simp [channelSqNorm]

/-- Squared energy vanishes if and only if the channel is identically zero. -/
theorem channelSqNorm_eq_zero_iff (u : ι → ℝ) : channelSqNorm u = 0 ↔ u = 0 := by
  unfold channelSqNorm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl i _
    simp

/-- Squared energy scales quadratically under scalar multiplication. -/
theorem channelSqNorm_smul (a : ℝ) (u : ι → ℝ) :
    channelSqNorm (a • u) = a ^ 2 * channelSqNorm u := by
  unfold channelSqNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Squared energy of a constant channel `fun _ ↦ c`. -/
theorem channelSqNorm_const (c : ℝ) :
    channelSqNorm (fun _ : ι ↦ c) = (Fintype.card ι : ℝ) * c ^ 2 := by
  simp [channelSqNorm]

/-- Pointwise absolute-value bound implies a squared-energy upper bound. -/
theorem channelSqNorm_le_of_abs_le {u : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ i, |u i| ≤ δ) : channelSqNorm u ≤ (Fintype.card ι : ℝ) * δ ^ 2 := by
  calc
    channelSqNorm u = ∑ i : ι, (u i) ^ 2 := rfl
    _ ≤ ∑ _i : ι, δ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : |u i| ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith [abs_nonneg (u i)]) (hu i)
      simpa [sq_abs] using hsq
    _ = (Fintype.card ι : ℝ) * δ ^ 2 := by simp

/-- Squared energy is invariant under reindexing by an equivalence of pixel domains. -/
theorem channelSqNorm_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (u : ι → ℝ) :
    channelSqNorm (u ∘ e) = channelSqNorm u := by
  unfold channelSqNorm
  exact Fintype.sum_equiv e (fun k ↦ (u (e k)) ^ 2) (fun i ↦ (u i) ^ 2) (fun _ ↦ rfl)

/-- If four channels on `ι` satisfy a pointwise sum-of-squares identity `a² + b² + c² + d² = g`,
then the sum of their `channelSqNorm`s equals `∑ i, g i`. -/
theorem channelSqNorm_four_add_eq (a b c d g : ι → ℝ)
    (h : ∀ i, (a i) ^ 2 + (b i) ^ 2 + (c i) ^ 2 + (d i) ^ 2 = g i) :
    channelSqNorm a + channelSqNorm b + channelSqNorm c + channelSqNorm d = ∑ i : ι, g i := by
  unfold channelSqNorm
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ h i

private def finTwoMulEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun i := (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨b, hb⟩⟩
    ext <;> dsimp <;> omega
  right_inv i := by
    rcases i with ⟨i, hi⟩
    ext
    dsimp
    omega

/-- Squared energy of a `(2 * m) × (2 * n)` single-channel image decomposes into the sum of
squared energies over its `m × n` disjoint `2 × 2` blocks. -/
theorem channelSqNorm_block2x2 (m n : ℕ) (u : Fin (2 * m) × Fin (2 * n) → ℝ) :
    channelSqNorm u =
      ∑ p : Fin m × Fin n,
        ((u (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1, by omega⟩)) ^ 2 +
         (u (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩)) ^ 2 +
         (u (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1, by omega⟩)) ^ 2 +
         (u (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩)) ^ 2) := by
  let e : (Fin m × Fin n) × (Fin 2 × Fin 2) ≃ Fin (2 * m) × Fin (2 * n) :=
    { toFun := fun q ↦ (finTwoMulEquiv m (q.1.1, q.2.1), finTwoMulEquiv n (q.1.2, q.2.2))
      invFun := fun r ↦
        (((finTwoMulEquiv m).symm r.1).1, ((finTwoMulEquiv n).symm r.2).1) |> fun p ↦
          (p, (((finTwoMulEquiv m).symm r.1).2, ((finTwoMulEquiv n).symm r.2).2))
      left_inv := fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ ↦ by
        simp only [Equiv.symm_apply_apply]
      right_inv := fun ⟨r, c⟩ ↦ by
        simp only [Prod.mk.eta, Equiv.apply_symm_apply] }
  rw [← channelSqNorm_comp_equiv e u]
  unfold channelSqNorm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Function.comp_apply, e, finTwoMulEquiv, Equiv.coe_fn_mk,
    Fin.val_zero, Fin.val_one, add_zero]
  ring

/-- Single-channel squared distortion equals the squared energy of the difference. -/
theorem channelSqDist_eq_channelSqNorm_sub (u v : ι → ℝ) :
    channelSqDist u v = channelSqNorm (u - v) := by rfl

/-- Single-channel squared distortion from zero equals squared energy. -/
@[simp]
theorem channelSqDist_zero_right (u : ι → ℝ) :
    channelSqDist u 0 = channelSqNorm u := by
  simp [channelSqDist, channelSqNorm]

/-- Single-channel squared distortion is nonnegative. -/
theorem channelSqDist_nonneg (u v : ι → ℝ) : 0 ≤ channelSqDist u v :=
  channelSqNorm_nonneg (u - v)

/-- Single-channel squared distortion from a channel to itself is zero. -/
@[simp]
theorem channelSqDist_self (u : ι → ℝ) : channelSqDist u u = 0 := by
  simp [channelSqDist]

/-- Single-channel squared distortion is symmetric. -/
theorem channelSqDist_symm (u v : ι → ℝ) : channelSqDist u v = channelSqDist v u := by
  unfold channelSqDist
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Single-channel squared distortion vanishes if and only if the channels are equal. -/
theorem channelSqDist_eq_zero_iff (u v : ι → ℝ) : channelSqDist u v = 0 ↔ u = v := by
  rw [channelSqDist_eq_channelSqNorm_sub, channelSqNorm_eq_zero_iff, sub_eq_zero]

/-- Convexity of single-channel squared distortion in the second argument. -/
theorem channelSqDist_convex_right (u v₁ v₂ : ι → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    channelSqDist u (t • v₁ + (1 - t) • v₂) ≤
      t * channelSqDist u v₁ + (1 - t) * channelSqDist u v₂ := by
  unfold channelSqDist
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdiff :
      t * (u i - v₁ i) ^ 2 + (1 - t) * (u i - v₂ i) ^ 2 -
        (u i - (t * v₁ i + (1 - t) * v₂ i)) ^ 2 =
      t * (1 - t) * (v₁ i - v₂ i) ^ 2 := by ring
  have hnonneg : 0 ≤ t * (1 - t) * (v₁ i - v₂ i) ^ 2 :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
  linarith [hdiff, hnonneg]

/-- RGB squared distortion is nonnegative. -/
theorem rgbSqDist_nonneg (x y : ColorImage ι) : 0 ≤ rgbSqDist x y := by
  unfold rgbSqDist
  linarith [channelSqDist_nonneg x.red y.red,
    channelSqDist_nonneg x.green y.green, channelSqDist_nonneg x.blue y.blue]

/-- RGB squared distortion from an image to itself is zero. -/
@[simp]
theorem rgbSqDist_self (x : ColorImage ι) : rgbSqDist x x = 0 := by
  simp [rgbSqDist]

/-- RGB squared distortion is symmetric. -/
theorem rgbSqDist_symm (x y : ColorImage ι) : rgbSqDist x y = rgbSqDist y x := by
  unfold rgbSqDist
  rw [channelSqDist_symm x.red, channelSqDist_symm x.green, channelSqDist_symm x.blue]

/-- RGB squared distortion vanishes if and only if the two color images are identical. -/
theorem rgbSqDist_eq_zero_iff (x y : ColorImage ι) : rgbSqDist x y = 0 ↔ x = y := by
  unfold rgbSqDist
  have hr := channelSqDist_nonneg x.red y.red
  have hg := channelSqDist_nonneg x.green y.green
  have hb := channelSqDist_nonneg x.blue y.blue
  constructor
  · intro h
    have hr0 : channelSqDist x.red y.red = 0 := by linarith
    have hg0 : channelSqDist x.green y.green = 0 := by linarith
    have hb0 : channelSqDist x.blue y.blue = 0 := by linarith
    ext i
    · exact congrFun ((channelSqDist_eq_zero_iff _ _).mp hr0) i
    · exact congrFun ((channelSqDist_eq_zero_iff _ _).mp hg0) i
    · exact congrFun ((channelSqDist_eq_zero_iff _ _).mp hb0) i
  · rintro rfl
    simp

/-- Embedding only into the B channel isolates the RGB squared distortion identically to the
B-channel squared distortion (Section 3.1 of `arXiv:2112.14437`). -/
theorem rgbSqDist_embedBlueChannel (cover : ColorImage ι) (newBlue : ι → ℝ) :
    rgbSqDist cover (embedBlueChannel cover newBlue) = channelSqDist cover.blue newBlue := by
  simp [rgbSqDist, embedBlueChannel]

/-- Mean absolute error of a single channel is nonnegative. -/
theorem channelMeanAbsError_nonneg (u v : ι → ℝ) : 0 ≤ channelMeanAbsError u v := by
  unfold channelMeanAbsError
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- Three-channel RGB mean absolute error is nonnegative. -/
theorem rgbMeanAbsError_nonneg (x y : ColorImage ι) : 0 ≤ rgbMeanAbsError x y := by
  unfold rgbMeanAbsError
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (by positivity)
  linarith [abs_nonneg (x.red i - y.red i),
    abs_nonneg (x.green i - y.green i), abs_nonneg (x.blue i - y.blue i)]

/-- Under B-channel-only embedding, the 3-channel RGB mean absolute error is exactly one third of
the B-channel mean absolute error (Section 3.1, L106 of `arXiv:2112.14437`). -/
theorem rgbMeanAbsError_embedBlueChannel (cover : ColorImage ι) (newBlue : ι → ℝ) :
    rgbMeanAbsError cover (embedBlueChannel cover newBlue) =
      channelMeanAbsError cover.blue newBlue / 3 := by
  unfold rgbMeanAbsError channelMeanAbsError embedBlueChannel
  simp only [sub_self, abs_zero, zero_add]
  ring

end SqNormAndDist

section ChannelFractionAndCapacity

/-- B-channel embedding can only modify entries whose channel index is `2` (the B channel). -/
theorem modifiedChannelSet_embedBlueChannel_subset {ι : Type*}
    (cover : ColorImage ι) (newBlue : ι → ℝ) :
    modifiedChannelSet cover (embedBlueChannel cover newBlue) ⊆ {p : Fin 3 × ι | p.1 = 2} := by
  intro p hp
  rcases p with ⟨c, i⟩
  fin_cases c
  · exfalso
    exact hp rfl
  · exfalso
    exact hp rfl
  · rfl

/-- The number of `(channel, pixel)` entries modified by B-channel embedding is at most the
number of pixels `Fintype.card ι`. -/
theorem modifiedChannelSet_embedBlueChannel_ncard_le {ι : Type*} [Fintype ι]
    (cover : ColorImage ι) (newBlue : ι → ℝ) :
    (modifiedChannelSet cover (embedBlueChannel cover newBlue)).ncard ≤ Fintype.card ι := by
  have hsub := modifiedChannelSet_embedBlueChannel_subset cover newBlue
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcard : ({p : Fin 3 × ι | p.1 = 2}).ncard = Fintype.card ι := by
    have heq : ({p : Fin 3 × ι | p.1 = 2}) = Set.range (fun i : ι ↦ ((2 : Fin 3), i)) := by
      ext ⟨c, i⟩
      simp [eq_comm]
    rw [heq, Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_eq_fintype_card]
  omega

/-- B-channel embedding modifies at most `1 / 3` of all `(channel, pixel)` coordinates of an RGB
cover image (Section 3.1, L106 of `arXiv:2112.14437`). -/
theorem modifiedChannelSet_embedBlueChannel_fraction_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (cover : ColorImage ι) (newBlue : ι → ℝ) :
    ((modifiedChannelSet cover (embedBlueChannel cover newBlue)).ncard : ℝ) /
      (Fintype.card (Fin 3 × ι) : ℝ) ≤ 1 / 3 := by
  have hle : ((modifiedChannelSet cover (embedBlueChannel cover newBlue)).ncard : ℝ) ≤
      (Fintype.card ι : ℝ) := by
    exact_mod_cast modifiedChannelSet_embedBlueChannel_ncard_le cover newBlue
  have hcard : (Fintype.card (Fin 3 × ι) : ℝ) = 3 * (Fintype.card ι : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  rw [hcard, div_le_div_iff₀ (mul_pos (by norm_num) hpos) (by norm_num)]
  linarith [hle]

/-- If every B-channel pixel is modified while R and G are untouched, the modified fraction of
all `(channel, pixel)` entries is identically `1 / 3` (Section 3.1, L106). -/
theorem modifiedChannelSet_embedBlueChannel_fraction_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (cover : ColorImage ι) (newBlue : ι → ℝ) (hmod : ∀ i, cover.blue i ≠ newBlue i) :
    ((modifiedChannelSet cover (embedBlueChannel cover newBlue)).ncard : ℝ) /
      (Fintype.card (Fin 3 × ι) : ℝ) = 1 / 3 := by
  have hset : modifiedChannelSet cover (embedBlueChannel cover newBlue) =
      Set.range (fun i : ι ↦ ((2 : Fin 3), i)) := by
    ext ⟨c, i⟩
    fin_cases c
    · simp [modifiedChannelSet, embedBlueChannel]
    · simp [modifiedChannelSet, embedBlueChannel]
    · simp [modifiedChannelSet, embedBlueChannel, hmod i]
  have hncard : (modifiedChannelSet cover (embedBlueChannel cover newBlue)).ncard =
      Fintype.card ι := by
    rw [hset, Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.inj h).2),
      Nat.card_eq_fintype_card]
  have hcard : (Fintype.card (Fin 3 × ι) : ℝ) = 3 * (Fintype.card ι : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hne : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := ι)).ne'
  rw [hncard, hcard]
  field_simp [hne]

/-- Embedding a grayscale secret image (`1` channel) has exactly one third the bpp capacity of
embedding a 3-channel RGB color secret image of the same bit depth (Section 2.2, L86). -/
theorem grayscale_capacity_eq_one_third_color (bitDepth : ℕ) :
    (stegoCapacityBpp 1 bitDepth : ℝ) = (stegoCapacityBpp 3 bitDepth : ℝ) / 3 := by
  unfold stegoCapacityBpp
  push_cast
  ring

/-- For standard 8-bit images, grayscale hiding achieves `8` bpp while color hiding achieves
`24` bpp (Section 2.2, L86; Section 4.1.3, L255). -/
theorem grayscale_eight_bit_capacity :
    stegoCapacityBpp 1 8 = 8 ∧ stegoCapacityBpp 3 8 = 24 := by
  decide

/-- Concrete non-degenerate `2 × 2` (4-pixel, non-constant) RGB image witness verifying
B-channel distortion isolation and the exact `1 / 3` modification fraction. -/
theorem bChannel_embedding_nonvacuity :
    ∃ (cover : ColorImage (Fin 2 × Fin 2)) (newBlue : Fin 2 × Fin 2 → ℝ),
      cover.red (0, 0) ≠ cover.red (1, 1) ∧
      rgbSqDist cover (embedBlueChannel cover newBlue) = channelSqDist cover.blue newBlue ∧
      ((modifiedChannelSet cover (embedBlueChannel cover newBlue)).ncard : ℝ) /
        (Fintype.card (Fin 3 × (Fin 2 × Fin 2)) : ℝ) = 1 / 3 := by
  let cover : ColorImage (Fin 2 × Fin 2) :=
    { red := fun p ↦ (p.1 : ℝ) + 2 * (p.2 : ℝ)
      green := fun p ↦ 10 + (p.1 : ℝ)
      blue := fun p ↦ 20 + (p.2 : ℝ) }
  let newBlue : Fin 2 × Fin 2 → ℝ := fun p ↦ cover.blue p + 1
  refine ⟨cover, newBlue, ?_, rgbSqDist_embedBlueChannel cover newBlue, ?_⟩
  · norm_num [cover]
  · exact modifiedChannelSet_embedBlueChannel_fraction_eq cover newBlue (fun i ↦ by
      simp [newBlue])

end ChannelFractionAndCapacity

end Papers.arxiv_2112_14437
