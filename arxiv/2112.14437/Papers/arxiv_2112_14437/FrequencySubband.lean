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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2112_14437.ColorImage

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Orthogonal DWT Sub-band Selection and Frequency-Domain MSE Loss

Formalizes the four-sub-band DWT decomposition `[cA, cH, cV, cD]`, the diagonal high-frequency
sub-band (`cD`) selection and embedding/extraction pipeline, an explicit 2D orthonormal Haar DWT
realization, and the frequency-domain MSE loss function (Equation (1)) from Sections 3.2–3.3 and
Section 4.2.2 (`main.tex`, L124–L190, L321) of Su–Yang–Zhang–Yu
(`arXiv:2112.14437`).

## Main definitions

- `SubbandDecomp`: four equal-domain frequency sub-bands `(cA, cH, cV, cD)`.
- `OrthogonalDWT`: linear, invertible, energy-preserving 2D four-sub-band DWT with `1 / 4`
  sub-band dimension ratio.
- `embedInDiagSubband`, `extractDiagSubband`: B-channel `cD` embedding and extraction operators.
- `freqLoss`: Equation (1), `Loss(c, c', s, s') = ‖c - c'‖² + β ‖s - s'‖²`.
- `haarDWT2D`: explicit orthonormal 2D Haar DWT on `(2 * m) × (2 * n)` images.

## Main results

- `extractDiagSubband_embedInDiagSubband`: exact recovery of embedded `cD'` by the decoder.
- `rgbSqDist_embedInDiagSubband`: exact identity equating spatial RGB cover-stego squared `ℓ²`
  distortion to the `cD` frequency sub-band squared `ℓ²` difference.
- `zeroDiagSubband_le_zeroApproxSubband`: zeroing `cD` incurs no more spatial `ℓ²` distortion than
  zeroing `cA` whenever `E(cD) ≤ E(cA)`.
- `freqLoss_eq_spatial`: Parseval equivalence between Equation (1) in the frequency domain and
  spatial-domain weighted squared `ℓ²` loss.
- `haarDWT2D_cD_eq_zero_of_additive`, `haarDWT2D_cD_abs_le_of_row_osc`: vanishing of `cD` on
  separable additive/constant regions and sharp oscillation energy bounds.
-/

public section

namespace Papers.arxiv_2112_14437

/-- Four frequency sub-bands `[cA, cH, cV, cD]` produced by a single-level 2D discrete wavelet
transform on an equal-dimension coefficient grid `α` (Section 3.2, L129 of `arXiv:2112.14437`). -/
@[ext]
structure SubbandDecomp (α : Type*) where
  /-- Low-frequency approximation sub-band `cA`. -/
  cA : α → ℝ
  /-- Horizontal detail sub-band `cH`. -/
  cH : α → ℝ
  /-- Vertical detail sub-band `cV`. -/
  cV : α → ℝ
  /-- Diagonal high-frequency detail sub-band `cD`. -/
  cD : α → ℝ

/-- Componentwise addition of four-sub-band decompositions. -/
def SubbandDecomp.add {α : Type*} (s t : SubbandDecomp α) : SubbandDecomp α where
  cA := s.cA + t.cA
  cH := s.cH + t.cH
  cV := s.cV + t.cV
  cD := s.cD + t.cD

/-- Componentwise subtraction of four-sub-band decompositions. -/
def SubbandDecomp.sub {α : Type*} (s t : SubbandDecomp α) : SubbandDecomp α where
  cA := s.cA - t.cA
  cH := s.cH - t.cH
  cV := s.cV - t.cV
  cD := s.cD - t.cD

/-- Componentwise scalar multiplication of a four-sub-band decomposition. -/
def SubbandDecomp.smul {α : Type*} (a : ℝ) (s : SubbandDecomp α) : SubbandDecomp α where
  cA := a • s.cA
  cH := a • s.cH
  cV := a • s.cV
  cD := a • s.cD

/-- Componentwise convex combination `t • s₁ + (1 - t) • s₂` of sub-band decompositions. -/
def SubbandDecomp.convexComb {α : Type*} (t : ℝ) (s₁ s₂ : SubbandDecomp α) : SubbandDecomp α :=
  (s₁.smul t).add (s₂.smul (1 - t))

/-- Replaces only the diagonal high-frequency sub-band `cD`, preserving `cA`, `cH`, and `cV`. -/
def replaceDiagSubband {α : Type*} (s : SubbandDecomp α) (cD' : α → ℝ) : SubbandDecomp α where
  cA := s.cA
  cH := s.cH
  cV := s.cV
  cD := cD'

/-- Sets the low-frequency sub-band `cA` to zero, leaving `cH`, `cV`, and `cD` intact
(Section 3.2, L131, Figure 3-4(a)). -/
def zeroApproxSubband {α : Type*} (s : SubbandDecomp α) : SubbandDecomp α where
  cA := 0
  cH := s.cH
  cV := s.cV
  cD := s.cD

/-- Sets the diagonal high-frequency sub-band `cD` to zero, leaving `cA`, `cH`, and `cV` intact
(Section 3.2, L131, Figure 3-4(b)). -/
def zeroDiagSubband {α : Type*} (s : SubbandDecomp α) : SubbandDecomp α :=
  replaceDiagSubband s 0

section SubbandSimp

variable {α : Type*}

/-- Projection of `SubbandDecomp.add` onto `cA`. -/
@[simp] theorem SubbandDecomp.add_cA (s t : SubbandDecomp α) : (s.add t).cA = s.cA + t.cA := by rfl

/-- Projection of `SubbandDecomp.add` onto `cH`. -/
@[simp] theorem SubbandDecomp.add_cH (s t : SubbandDecomp α) : (s.add t).cH = s.cH + t.cH := by rfl

/-- Projection of `SubbandDecomp.add` onto `cV`. -/
@[simp] theorem SubbandDecomp.add_cV (s t : SubbandDecomp α) : (s.add t).cV = s.cV + t.cV := by rfl

/-- Projection of `SubbandDecomp.add` onto `cD`. -/
@[simp] theorem SubbandDecomp.add_cD (s t : SubbandDecomp α) : (s.add t).cD = s.cD + t.cD := by rfl

/-- Projection of `SubbandDecomp.sub` onto `cA`. -/
@[simp] theorem SubbandDecomp.sub_cA (s t : SubbandDecomp α) : (s.sub t).cA = s.cA - t.cA := by rfl

/-- Projection of `SubbandDecomp.sub` onto `cH`. -/
@[simp] theorem SubbandDecomp.sub_cH (s t : SubbandDecomp α) : (s.sub t).cH = s.cH - t.cH := by rfl

/-- Projection of `SubbandDecomp.sub` onto `cV`. -/
@[simp] theorem SubbandDecomp.sub_cV (s t : SubbandDecomp α) : (s.sub t).cV = s.cV - t.cV := by rfl

/-- Projection of `SubbandDecomp.sub` onto `cD`. -/
@[simp] theorem SubbandDecomp.sub_cD (s t : SubbandDecomp α) : (s.sub t).cD = s.cD - t.cD := by rfl

/-- Projection of `SubbandDecomp.smul` onto `cA`. -/
@[simp] theorem SubbandDecomp.smul_cA (a : ℝ) (s : SubbandDecomp α) :
    (s.smul a).cA = a • s.cA := by rfl

/-- Projection of `SubbandDecomp.smul` onto `cH`. -/
@[simp] theorem SubbandDecomp.smul_cH (a : ℝ) (s : SubbandDecomp α) :
    (s.smul a).cH = a • s.cH := by rfl

/-- Projection of `SubbandDecomp.smul` onto `cV`. -/
@[simp] theorem SubbandDecomp.smul_cV (a : ℝ) (s : SubbandDecomp α) :
    (s.smul a).cV = a • s.cV := by rfl

/-- Projection of `SubbandDecomp.smul` onto `cD`. -/
@[simp] theorem SubbandDecomp.smul_cD (a : ℝ) (s : SubbandDecomp α) :
    (s.smul a).cD = a • s.cD := by rfl

/-- `replaceDiagSubband` preserves `cA`. -/
@[simp] theorem replaceDiagSubband_cA (s : SubbandDecomp α) (cD' : α → ℝ) :
    (replaceDiagSubband s cD').cA = s.cA := by rfl

/-- `replaceDiagSubband` preserves `cH`. -/
@[simp] theorem replaceDiagSubband_cH (s : SubbandDecomp α) (cD' : α → ℝ) :
    (replaceDiagSubband s cD').cH = s.cH := by rfl

/-- `replaceDiagSubband` preserves `cV`. -/
@[simp] theorem replaceDiagSubband_cV (s : SubbandDecomp α) (cD' : α → ℝ) :
    (replaceDiagSubband s cD').cV = s.cV := by rfl

/-- `replaceDiagSubband` updates `cD` to `cD'`. -/
@[simp] theorem replaceDiagSubband_cD (s : SubbandDecomp α) (cD' : α → ℝ) :
    (replaceDiagSubband s cD').cD = cD' := by rfl

/-- Replacing `cD` with its original value leaves the decomposition unchanged. -/
@[simp] theorem replaceDiagSubband_self (s : SubbandDecomp α) :
    replaceDiagSubband s s.cD = s := by
  ext i <;> rfl

/-- `zeroApproxSubband` zeroes `cA`. -/
@[simp] theorem zeroApproxSubband_cA (s : SubbandDecomp α) :
    (zeroApproxSubband s).cA = 0 := by rfl

/-- `zeroApproxSubband` preserves `cH`. -/
@[simp] theorem zeroApproxSubband_cH (s : SubbandDecomp α) :
    (zeroApproxSubband s).cH = s.cH := by rfl

/-- `zeroApproxSubband` preserves `cV`. -/
@[simp] theorem zeroApproxSubband_cV (s : SubbandDecomp α) :
    (zeroApproxSubband s).cV = s.cV := by rfl

/-- `zeroApproxSubband` preserves `cD`. -/
@[simp] theorem zeroApproxSubband_cD (s : SubbandDecomp α) :
    (zeroApproxSubband s).cD = s.cD := by rfl

end SubbandSimp

/-- Total squared Euclidean (`ℓ²`) energy across all four DWT sub-bands. -/
def subbandSqNorm {α : Type*} [Fintype α] (s : SubbandDecomp α) : ℝ :=
  channelSqNorm s.cA + channelSqNorm s.cH + channelSqNorm s.cV + channelSqNorm s.cD

/-- Total squared Euclidean (`ℓ²`) distortion across all four DWT sub-bands. -/
def subbandSqDist {α : Type*} [Fintype α] (s t : SubbandDecomp α) : ℝ :=
  channelSqDist s.cA t.cA + channelSqDist s.cH t.cH +
    channelSqDist s.cV t.cV + channelSqDist s.cD t.cD

section SubbandNormDist

variable {α : Type*} [Fintype α]

/-- Sub-band squared distortion equals the sub-band squared energy of the difference. -/
theorem subbandSqDist_eq_subbandSqNorm_sub (s t : SubbandDecomp α) :
    subbandSqDist s t = subbandSqNorm (s.sub t) := by
  unfold subbandSqDist subbandSqNorm
  simp [channelSqDist_eq_channelSqNorm_sub]

/-- Sub-band squared energy is nonnegative. -/
theorem subbandSqNorm_nonneg (s : SubbandDecomp α) : 0 ≤ subbandSqNorm s := by
  unfold subbandSqNorm
  linarith [channelSqNorm_nonneg s.cA, channelSqNorm_nonneg s.cH,
    channelSqNorm_nonneg s.cV, channelSqNorm_nonneg s.cD]

/-- Sub-band squared distortion is nonnegative. -/
theorem subbandSqDist_nonneg (s t : SubbandDecomp α) : 0 ≤ subbandSqDist s t := by
  rw [subbandSqDist_eq_subbandSqNorm_sub]
  exact subbandSqNorm_nonneg _

/-- Sub-band squared distortion from a decomposition to itself is zero. -/
@[simp]
theorem subbandSqDist_self (s : SubbandDecomp α) : subbandSqDist s s = 0 := by
  simp [subbandSqDist]

/-- Sub-band squared distortion is symmetric. -/
theorem subbandSqDist_symm (s t : SubbandDecomp α) : subbandSqDist s t = subbandSqDist t s := by
  unfold subbandSqDist
  rw [channelSqDist_symm s.cA, channelSqDist_symm s.cH,
    channelSqDist_symm s.cV, channelSqDist_symm s.cD]

/-- Sub-band squared distortion vanishes if and only if all four sub-bands coincide. -/
theorem subbandSqDist_eq_zero_iff (s t : SubbandDecomp α) : subbandSqDist s t = 0 ↔ s = t := by
  unfold subbandSqDist
  have hA := channelSqDist_nonneg s.cA t.cA
  have hH := channelSqDist_nonneg s.cH t.cH
  have hV := channelSqDist_nonneg s.cV t.cV
  have hD := channelSqDist_nonneg s.cD t.cD
  constructor
  · intro h
    have hA0 : channelSqDist s.cA t.cA = 0 := by linarith
    have hH0 : channelSqDist s.cH t.cH = 0 := by linarith
    have hV0 : channelSqDist s.cV t.cV = 0 := by linarith
    have hD0 : channelSqDist s.cD t.cD = 0 := by linarith
    ext i
    · exact congrFun ((channelSqDist_eq_zero_iff _ _).mp hA0) i
    · exact congrFun ((channelSqDist_eq_zero_iff _ _).mp hH0) i
    · exact congrFun ((channelSqDist_eq_zero_iff _ _).mp hV0) i
    · exact congrFun ((channelSqDist_eq_zero_iff _ _).mp hD0) i
  · rintro rfl
    simp

/-- Replacing only `cD` isolates sub-band squared distortion to `cD`. -/
theorem subbandSqDist_replaceDiagSubband (s : SubbandDecomp α) (cD' : α → ℝ) :
    subbandSqDist s (replaceDiagSubband s cD') = channelSqDist s.cD cD' := by
  simp [subbandSqDist]

/-- Zeroing `cA` produces sub-band squared distortion equal to the energy of `cA`. -/
theorem subbandSqDist_zeroApproxSubband (s : SubbandDecomp α) :
    subbandSqDist s (zeroApproxSubband s) = channelSqNorm s.cA := by
  simp [subbandSqDist]

/-- Zeroing `cD` produces sub-band squared distortion equal to the energy of `cD`. -/
theorem subbandSqDist_zeroDiagSubband (s : SubbandDecomp α) :
    subbandSqDist s (zeroDiagSubband s) = channelSqNorm s.cD := by
  simp [zeroDiagSubband, subbandSqDist]

/-- Convexity of sub-band squared distortion in the second argument. -/
theorem subbandSqDist_convex_right (s t₁ t₂ : SubbandDecomp α) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    subbandSqDist s (SubbandDecomp.convexComb r t₁ t₂) ≤
      r * subbandSqDist s t₁ + (1 - r) * subbandSqDist s t₂ := by
  unfold subbandSqDist SubbandDecomp.convexComb
  simp only [SubbandDecomp.add_cA, SubbandDecomp.add_cH, SubbandDecomp.add_cV,
    SubbandDecomp.add_cD, SubbandDecomp.smul_cA, SubbandDecomp.smul_cH,
    SubbandDecomp.smul_cV, SubbandDecomp.smul_cD]
  have hA := channelSqDist_convex_right s.cA t₁.cA t₂.cA hr0 hr1
  have hH := channelSqDist_convex_right s.cH t₁.cH t₂.cH hr0 hr1
  have hV := channelSqDist_convex_right s.cV t₁.cV t₂.cV hr0 hr1
  have hD := channelSqDist_convex_right s.cD t₁.cD t₂.cD hr0 hr1
  linarith

end SubbandNormDist

/-- An orthogonal single-level 2D discrete wavelet transform mapping a single-channel spatial
image on `ι` to four equal-size frequency sub-bands `[cA, cH, cV, cD]` on `α` with exact
reconstruction and Parseval energy conservation (Sections 3.2–3.3 of `arXiv:2112.14437`). -/
structure OrthogonalDWT (ι α : Type*) [Fintype ι] [Fintype α] where
  /-- Forward spatial-to-frequency DWT. -/
  fwd : (ι → ℝ) → SubbandDecomp α
  /-- Inverse frequency-to-spatial DWT. -/
  inv : SubbandDecomp α → (ι → ℝ)
  /-- Forward transform preserves addition. -/
  fwd_add : ∀ x y, fwd (x + y) = (fwd x).add (fwd y)
  /-- Forward transform preserves scalar multiplication. -/
  fwd_smul : ∀ a x, fwd (a • x) = (fwd x).smul a
  /-- Exact reconstruction of any spatial signal (`IDWT ∘ DWT = id`). -/
  left_inv : ∀ x, inv (fwd x) = x
  /-- Exact frequency-domain recovery (`DWT ∘ IDWT = id`). -/
  right_inv : ∀ s, fwd (inv s) = s
  /-- Parseval / energy conservation (`E(cA) + E(cH) + E(cV) + E(cD) = E(x)`). -/
  isometry : ∀ x, subbandSqNorm (fwd x) = channelSqNorm x
  /-- Each of the four sub-bands has dimension one fourth of the spatial domain. -/
  card_eq : Fintype.card ι = 4 * Fintype.card α

section OrthogonalDWTTheory

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- Forward orthogonal DWT preserves subtraction. -/
theorem OrthogonalDWT.fwd_sub (dwt : OrthogonalDWT ι α) (x y : ι → ℝ) :
    dwt.fwd (x - y) = (dwt.fwd x).sub (dwt.fwd y) := by
  have hsub : x - y = x + (-1 : ℝ) • y := by
    ext i
    simp [sub_eq_add_neg]
  rw [hsub, dwt.fwd_add, dwt.fwd_smul]
  ext i <;> simp [sub_eq_add_neg]

/-- Parseval distance preservation: frequency-domain squared `ℓ²` distortion equals spatial-domain
squared `ℓ²` distortion. -/
theorem OrthogonalDWT.subbandSqDist_fwd (dwt : OrthogonalDWT ι α) (x y : ι → ℝ) :
    subbandSqDist (dwt.fwd x) (dwt.fwd y) = channelSqDist x y := by
  rw [subbandSqDist_eq_subbandSqNorm_sub, ← dwt.fwd_sub, dwt.isometry,
    channelSqDist_eq_channelSqNorm_sub]

/-- Inverse orthogonal DWT preserves squared `ℓ²` distortion. -/
theorem OrthogonalDWT.channelSqDist_inv (dwt : OrthogonalDWT ι α) (s t : SubbandDecomp α) :
    channelSqDist (dwt.inv s) (dwt.inv t) = subbandSqDist s t := by
  rw [← dwt.subbandSqDist_fwd, dwt.right_inv, dwt.right_inv]

/-- Dimension ratio of a single sub-band (`cD`) to the full domain is `1 / 4`
(Section 4.2.2, L321 of `arXiv:2112.14437`). -/
theorem OrthogonalDWT.subband_dim_quarter [Nonempty α] (dwt : OrthogonalDWT ι α) :
    (Fintype.card α : ℝ) / (Fintype.card ι : ℝ) = 1 / 4 := by
  have hne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := α)).ne'
  rw [dwt.card_eq]
  push_cast
  field_simp [hne]

/-- Frequency sub-band selection and embedding pipeline (Section 3.2, Figure 3-5; Section 3.3,
L170): extracts the B channel, applies `dwt.fwd`, replaces `cD` with `cD'`, applies `dwt.inv`,
and recombines `(R, G, B')`. -/
def embedInDiagSubband (dwt : OrthogonalDWT ι α) (cover : ColorImage ι)
    (cD' : α → ℝ) : ColorImage ι :=
  embedBlueChannel cover (dwt.inv (replaceDiagSubband (dwt.fwd cover.blue) cD'))

/-- Decoder sub-band extraction operator (Section 3.3, L172): separates the B channel and
extracts the diagonal high-frequency sub-band `cD'`. -/
def extractDiagSubband (dwt : OrthogonalDWT ι α) (img : ColorImage ι) : α → ℝ :=
  (dwt.fwd img.blue).cD

/-- Embedding the original diagonal sub-band recovers the cover image identically. -/
theorem embedInDiagSubband_self (dwt : OrthogonalDWT ι α) (cover : ColorImage ι) :
    embedInDiagSubband dwt cover (dwt.fwd cover.blue).cD = cover := by
  unfold embedInDiagSubband
  rw [replaceDiagSubband_self, dwt.left_inv, embedBlueChannel_self]

/-- Exact decoder recovery: extracting the diagonal sub-band from the stego image recovers the
encoder output `cD'` identically with zero cross-band leakage (Section 3.3, L170–L172). -/
theorem extractDiagSubband_embedInDiagSubband (dwt : OrthogonalDWT ι α)
    (cover : ColorImage ι) (cD' : α → ℝ) :
    extractDiagSubband dwt (embedInDiagSubband dwt cover cD') = cD' := by
  unfold extractDiagSubband embedInDiagSubband
  rw [embedBlueChannel_blue, dwt.right_inv, replaceDiagSubband_cD]

/-- Embedding into `cD` preserves the red and green channels as well as the `cA`, `cH`, and `cV`
sub-bands of the blue channel identically. -/
theorem embedInDiagSubband_preserves_other_subbands (dwt : OrthogonalDWT ι α)
    (cover : ColorImage ι) (cD' : α → ℝ) :
    let stego := embedInDiagSubband dwt cover cD'
    stego.red = cover.red ∧
      stego.green = cover.green ∧
      (dwt.fwd stego.blue).cA = (dwt.fwd cover.blue).cA ∧
      (dwt.fwd stego.blue).cH = (dwt.fwd cover.blue).cH ∧
      (dwt.fwd stego.blue).cV = (dwt.fwd cover.blue).cV := by
  dsimp only [embedInDiagSubband]
  simp only [embedBlueChannel_red, embedBlueChannel_green, embedBlueChannel_blue, dwt.right_inv,
    replaceDiagSubband_cA, replaceDiagSubband_cH, replaceDiagSubband_cV, and_self]

/-- Exact spatial–frequency cover distortion identity: modifying only `cD` of the B channel causes
spatial RGB squared `ℓ²` distortion identically equal to the `cD` squared `ℓ²` difference. -/
theorem rgbSqDist_embedInDiagSubband (dwt : OrthogonalDWT ι α)
    (cover : ColorImage ι) (cD' : α → ℝ) :
    rgbSqDist cover (embedInDiagSubband dwt cover cD') =
      channelSqDist (dwt.fwd cover.blue).cD cD' := by
  unfold embedInDiagSubband
  rw [rgbSqDist_embedBlueChannel, ← dwt.subbandSqDist_fwd, dwt.right_inv,
    subbandSqDist_replaceDiagSubband]

/-- Setting the low-frequency sub-band `cA` to zero incurs spatial squared `ℓ²` error equal to
the energy of `cA` (Section 3.2, L131, Figure 3-4(a)). -/
theorem channelSqDist_zeroApproxSubband (dwt : OrthogonalDWT ι α) (x : ι → ℝ) :
    channelSqDist x (dwt.inv (zeroApproxSubband (dwt.fwd x))) =
      channelSqNorm (dwt.fwd x).cA := by
  rw [← dwt.subbandSqDist_fwd, dwt.right_inv, subbandSqDist_zeroApproxSubband]

/-- Setting the diagonal high-frequency sub-band `cD` to zero incurs spatial squared `ℓ²` error
equal to the energy of `cD` (Section 3.2, L131, Figure 3-4(b)). -/
theorem channelSqDist_zeroDiagSubband (dwt : OrthogonalDWT ι α) (x : ι → ℝ) :
    channelSqDist x (dwt.inv (zeroDiagSubband (dwt.fwd x))) =
      channelSqNorm (dwt.fwd x).cD := by
  rw [← dwt.subbandSqDist_fwd, dwt.right_inv, subbandSqDist_zeroDiagSubband]

/-- Whenever the diagonal sub-band carries at most as much energy as the approximation sub-band,
zeroing `cD` causes at most as much spatial squared `ℓ²` error as zeroing `cA`
(Section 3.2, L129–L131). -/
theorem zeroDiagSubband_le_zeroApproxSubband (dwt : OrthogonalDWT ι α) (x : ι → ℝ)
    (hE : channelSqNorm (dwt.fwd x).cD ≤ channelSqNorm (dwt.fwd x).cA) :
    channelSqDist x (dwt.inv (zeroDiagSubband (dwt.fwd x))) ≤
      channelSqDist x (dwt.inv (zeroApproxSubband (dwt.fwd x))) := by
  rw [channelSqDist_zeroDiagSubband, channelSqDist_zeroApproxSubband]
  exact hE

/-- Strict energy comparison: when `E(cD) < E(cA)`, zeroing `cD` causes strictly less spatial
squared `ℓ²` error than zeroing `cA`. -/
theorem zeroDiagSubband_lt_zeroApproxSubband (dwt : OrthogonalDWT ι α) (x : ι → ℝ)
    (hE : channelSqNorm (dwt.fwd x).cD < channelSqNorm (dwt.fwd x).cA) :
    channelSqDist x (dwt.inv (zeroDiagSubband (dwt.fwd x))) <
      channelSqDist x (dwt.inv (zeroApproxSubband (dwt.fwd x))) := by
  rw [channelSqDist_zeroDiagSubband, channelSqDist_zeroApproxSubband]
  exact hE

end OrthogonalDWTTheory

section FrequencyLoss

variable {α : Type*} [Fintype α]

/-- Equation (1) (`main.tex`, L184): frequency-domain MSE training
loss `Loss(c, c', s, s') = ‖c - c'‖² + β ‖s - s'‖²`, where `c, c'` are the frequency sub-bands
of the cover and stego images and `s, s'` are those of the original and reconstructed secret
images. -/
def freqLoss (c c' s s' : SubbandDecomp α) (β : ℝ) : ℝ :=
  subbandSqDist c c' + β * subbandSqDist s s'

/-- Equation (1) loss is nonnegative whenever the decoder weight satisfies `0 ≤ β`. -/
theorem freqLoss_nonneg (c c' s s' : SubbandDecomp α) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ freqLoss c c' s s' β := by
  unfold freqLoss
  have hc := subbandSqDist_nonneg c c'
  have hs := subbandSqDist_nonneg s s'
  nlinarith

/-- Equation (1) loss vanishes when both cover and secret sub-bands match identically. -/
@[simp]
theorem freqLoss_self (c s : SubbandDecomp α) (β : ℝ) :
    freqLoss c c s s β = 0 := by
  simp [freqLoss]

/-- When `β = 0`, Equation (1) reduces strictly to the cover sub-band distortion. -/
@[simp]
theorem freqLoss_zero_beta (c c' s s' : SubbandDecomp α) :
    freqLoss c c' s s' 0 = subbandSqDist c c' := by
  simp [freqLoss]

/-- Equation (1) loss is symmetric in `(c, c')` and `(s, s')`. -/
theorem freqLoss_symm (c c' s s' : SubbandDecomp α) (β : ℝ) :
    freqLoss c c' s s' β = freqLoss c' c s' s β := by
  unfold freqLoss
  rw [subbandSqDist_symm c c', subbandSqDist_symm s s']

/-- For positive weight `0 < β`, Equation (1) loss vanishes if and only if both the stego
frequency representation matches the cover (`c = c'`) and the reconstructed secret matches the
original secret (`s = s'`). -/
theorem freqLoss_eq_zero_iff (c c' s s' : SubbandDecomp α) {β : ℝ} (hβ : 0 < β) :
    freqLoss c c' s s' β = 0 ↔ c = c' ∧ s = s' := by
  unfold freqLoss
  have hc := subbandSqDist_nonneg c c'
  have hs := subbandSqDist_nonneg s s'
  constructor
  · intro h
    have hc0 : subbandSqDist c c' = 0 := by nlinarith
    have hs0 : subbandSqDist s s' = 0 := by nlinarith
    exact ⟨(subbandSqDist_eq_zero_iff c c').mp hc0, (subbandSqDist_eq_zero_iff s s').mp hs0⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Equation (1) loss is monotone in the decoder weight `β`. -/
theorem freqLoss_mono_beta (c c' s s' : SubbandDecomp α) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    freqLoss c c' s s' β₁ ≤ freqLoss c c' s s' β₂ := by
  unfold freqLoss
  have hs := subbandSqDist_nonneg s s'
  nlinarith

/-- Equation (1) loss is strictly increasing in `β` whenever the secret reconstruction has
nonzero error (`s ≠ s'`). -/
theorem freqLoss_strictMono_beta (c c' s s' : SubbandDecomp α) (hsne : s ≠ s')
    {β₁ β₂ : ℝ} (hβ : β₁ < β₂) :
    freqLoss c c' s s' β₁ < freqLoss c c' s s' β₂ := by
  unfold freqLoss
  have hspos : 0 < subbandSqDist s s' := by
    have hnn := subbandSqDist_nonneg s s'
    have hne : subbandSqDist s s' ≠ 0 := by
      intro h0
      exact hsne ((subbandSqDist_eq_zero_iff s s').mp h0)
    exact lt_of_le_of_ne hnn hne.symm
  nlinarith

/-- Joint convexity of Equation (1) loss in `(c', s')` for `0 ≤ β`. -/
theorem freqLoss_convex (c c₁' c₂' s s₁' s₂' : SubbandDecomp α) {β t : ℝ}
    (hβ : 0 ≤ β) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    freqLoss c (SubbandDecomp.convexComb t c₁' c₂') s (SubbandDecomp.convexComb t s₁' s₂') β ≤
      t * freqLoss c c₁' s s₁' β + (1 - t) * freqLoss c c₂' s s₂' β := by
  unfold freqLoss
  have hc := subbandSqDist_convex_right c c₁' c₂' ht0 ht1
  have hs := subbandSqDist_convex_right s s₁' s₂' ht0 ht1
  nlinarith

/-- Parseval equivalence for Equation (1): evaluating `freqLoss` on the orthogonal DWT sub-bands
equals the spatial-domain weighted squared `ℓ²` loss identically. -/
theorem freqLoss_eq_spatial {ι : Type*} [Fintype ι] (dwt : OrthogonalDWT ι α)
    (coverB stegoB secret recon : ι → ℝ) (β : ℝ) :
    freqLoss (dwt.fwd coverB) (dwt.fwd stegoB) (dwt.fwd secret) (dwt.fwd recon) β =
      channelSqDist coverB stegoB + β * channelSqDist secret recon := by
  unfold freqLoss
  rw [dwt.subbandSqDist_fwd, dwt.subbandSqDist_fwd]

/-- Under `cD`-only B-channel embedding, Equation (1) simplifies identically to the diagonal
sub-band distortion plus `β` times the secret sub-band distortion. -/
theorem freqLoss_embedInDiagSubband {ι : Type*} [Fintype ι] (dwt : OrthogonalDWT ι α)
    (cover : ColorImage ι) (cD' : α → ℝ) (s s' : SubbandDecomp α) (β : ℝ) :
    freqLoss (dwt.fwd cover.blue) (dwt.fwd (embedInDiagSubband dwt cover cD').blue) s s' β =
      channelSqDist (dwt.fwd cover.blue).cD cD' + β * subbandSqDist s s' := by
  unfold freqLoss embedInDiagSubband
  rw [embedBlueChannel_blue, dwt.right_inv, subbandSqDist_replaceDiagSubband]

end FrequencyLoss

section HaarDWT2D

private noncomputable def haarFwd (m n : ℕ) (x : Fin (2 * m) × Fin (2 * n) → ℝ) :
    SubbandDecomp (Fin m × Fin n) where
  cA p :=
    (x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1, by omega⟩) +
     x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩) +
     x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1, by omega⟩) +
     x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩)) / 2
  cH p :=
    (x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1, by omega⟩) +
     x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩) -
     x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1, by omega⟩) -
     x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩)) / 2
  cV p :=
    (x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1, by omega⟩) -
     x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩) +
     x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1, by omega⟩) -
     x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩)) / 2
  cD p :=
    (x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1, by omega⟩) -
     x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩) -
     x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1, by omega⟩) +
     x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩)) / 2

private noncomputable def haarInv (m n : ℕ) (s : SubbandDecomp (Fin m × Fin n))
    (q : Fin (2 * m) × Fin (2 * n)) : ℝ :=
  let p : Fin m × Fin n := (⟨q.1.1 / 2, by omega⟩, ⟨q.2.1 / 2, by omega⟩)
  match q.1.1 % 2, q.2.1 % 2 with
  | 0, 0 => (s.cA p + s.cH p + s.cV p + s.cD p) / 2
  | 0, _ => (s.cA p + s.cH p - s.cV p - s.cD p) / 2
  | _, 0 => (s.cA p - s.cH p + s.cV p - s.cD p) / 2
  | _, _ => (s.cA p - s.cH p - s.cV p + s.cD p) / 2

private theorem haarInv_block_00 (m n : ℕ) (s : SubbandDecomp (Fin m × Fin n))
    (p : Fin m × Fin n) :
    haarInv m n s (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1, by omega⟩) =
      (s.cA p + s.cH p + s.cV p + s.cD p) / 2 := by
  have h1 : (2 * p.1.1) / 2 = p.1.1 := by omega
  have h2 : (2 * p.2.1) / 2 = p.2.1 := by omega
  have h3 : (2 * p.1.1) % 2 = 0 := by omega
  have h4 : (2 * p.2.1) % 2 = 0 := by omega
  simp [haarInv, h1, h2, h3, h4]

private theorem haarInv_block_01 (m n : ℕ) (s : SubbandDecomp (Fin m × Fin n))
    (p : Fin m × Fin n) :
    haarInv m n s (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩) =
      (s.cA p + s.cH p - s.cV p - s.cD p) / 2 := by
  have h1 : (2 * p.1.1) / 2 = p.1.1 := by omega
  have h2 : (2 * p.2.1 + 1) / 2 = p.2.1 := by omega
  have h3 : (2 * p.1.1) % 2 = 0 := by omega
  have h4 : (2 * p.2.1 + 1) % 2 = 1 := by omega
  simp [haarInv, h1, h2, h3, h4]

private theorem haarInv_block_10 (m n : ℕ) (s : SubbandDecomp (Fin m × Fin n))
    (p : Fin m × Fin n) :
    haarInv m n s (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1, by omega⟩) =
      (s.cA p - s.cH p + s.cV p - s.cD p) / 2 := by
  have h1 : (2 * p.1.1 + 1) / 2 = p.1.1 := by omega
  have h2 : (2 * p.2.1) / 2 = p.2.1 := by omega
  have h3 : (2 * p.1.1 + 1) % 2 = 1 := by omega
  have h4 : (2 * p.2.1) % 2 = 0 := by omega
  simp [haarInv, h1, h2, h3, h4]

private theorem haarInv_block_11 (m n : ℕ) (s : SubbandDecomp (Fin m × Fin n))
    (p : Fin m × Fin n) :
    haarInv m n s (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩) =
      (s.cA p - s.cH p - s.cV p + s.cD p) / 2 := by
  have h1 : (2 * p.1.1 + 1) / 2 = p.1.1 := by omega
  have h2 : (2 * p.2.1 + 1) / 2 = p.2.1 := by omega
  have h3 : (2 * p.1.1 + 1) % 2 = 1 := by omega
  have h4 : (2 * p.2.1 + 1) % 2 = 1 := by omega
  simp [haarInv, h1, h2, h3, h4]

/-- Concrete orthonormal 2D Haar discrete wavelet transform on `(2 * m) × (2 * n)` images,
producing four `m × n` sub-bands `[cA, cH, cV, cD]`. -/
noncomputable def haarDWT2D (m n : ℕ) :
    OrthogonalDWT (Fin (2 * m) × Fin (2 * n)) (Fin m × Fin n) where
  fwd := haarFwd m n
  inv := haarInv m n
  fwd_add x y := by
    ext p <;> simp only [haarFwd, SubbandDecomp.add_cA, SubbandDecomp.add_cH,
      SubbandDecomp.add_cV, SubbandDecomp.add_cD, Pi.add_apply] <;> ring
  fwd_smul a x := by
    ext p <;> simp only [haarFwd, SubbandDecomp.smul_cA, SubbandDecomp.smul_cH,
      SubbandDecomp.smul_cV, SubbandDecomp.smul_cD, Pi.smul_apply, smul_eq_mul] <;> ring
  left_inv x := by
    funext ⟨r, c⟩
    have hr : r.1 % 2 = 0 ∨ r.1 % 2 = 1 := by omega
    have hc : c.1 % 2 = 0 ∨ c.1 % 2 = 1 := by omega
    rcases hr with hr0 | hr1 <;> rcases hc with hc0 | hc1
    · have hreq : r = ⟨2 * (r.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      have hceq : c = ⟨2 * (c.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [haarInv, haarFwd, hr0, hc0]
      rw [← hreq, ← hceq]
      ring
    · have hreq : r = ⟨2 * (r.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      have hceq : c = ⟨2 * (c.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [haarInv, haarFwd, hr0, hc1]
      rw [← hreq, ← hceq]
      ring
    · have hreq : r = ⟨2 * (r.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hceq : c = ⟨2 * (c.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [haarInv, haarFwd, hr1, hc0]
      rw [← hreq, ← hceq]
      ring
    · have hreq : r = ⟨2 * (r.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hceq : c = ⟨2 * (c.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [haarInv, haarFwd, hr1, hc1]
      rw [← hreq, ← hceq]
      ring
  right_inv s := by
    ext p <;> simp only [haarFwd, haarInv_block_00, haarInv_block_01,
      haarInv_block_10, haarInv_block_11] <;> ring
  isometry x := by
    unfold subbandSqNorm
    rw [channelSqNorm_block2x2 m n x]
    refine channelSqNorm_four_add_eq _ _ _ _ _ fun p ↦ ?_
    simp only [haarFwd]
    ring
  card_eq := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring

/-- Explicit diagonal sub-band formula for the 2D Haar DWT: `cD(i, j)` is half the mixed
second finite difference on the `2 × 2` pixel block. -/
theorem haarDWT2D_cD_apply (m n : ℕ) (x : Fin (2 * m) × Fin (2 * n) → ℝ) (p : Fin m × Fin n) :
    ((haarDWT2D m n).fwd x).cD p =
      (x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1, by omega⟩) -
       x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩) -
       x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1, by omega⟩) +
       x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩)) / 2 := by
  rfl

/-- On any additively separable image `x (r, c) = f r + g c` (including all constant regions
and linear gradients), the 2D Haar diagonal sub-band `cD` vanishes identically. -/
theorem haarDWT2D_cD_eq_zero_of_additive (m n : ℕ) (f : Fin (2 * m) → ℝ) (g : Fin (2 * n) → ℝ) :
    ((haarDWT2D m n).fwd (fun q ↦ f q.1 + g q.2)).cD = 0 := by
  ext p
  rw [haarDWT2D_cD_apply]
  simp only [Pi.zero_apply]
  ring

/-- On a constant image `x _ = v`, 100% of the 2D Haar energy concentrates in `cA` (`cA = 2v`,
`cH = cV = cD = 0`), illustrating the low-frequency energy concentration property of Section 3.2
(L129). -/
theorem haarDWT2D_const (m n : ℕ) (v : ℝ) :
    let d := (haarDWT2D m n).fwd (fun _ ↦ v)
    d.cA = (fun _ ↦ 2 * v) ∧ d.cH = 0 ∧ d.cV = 0 ∧ d.cD = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext p <;> simp only [haarDWT2D, haarFwd, Pi.zero_apply] <;> ring

/-- If horizontal adjacent pixel differences within each `2 × 2` block are bounded by `δ`, then
every 2D Haar diagonal coefficient satisfies `|cD p| ≤ δ`. -/
theorem haarDWT2D_cD_abs_le_of_row_osc (m n : ℕ) (x : Fin (2 * m) × Fin (2 * n) → ℝ) {δ : ℝ}
    (hosc : ∀ (r : Fin (2 * m)) (j : Fin n),
      |x (r, ⟨2 * j.1, by omega⟩) - x (r, ⟨2 * j.1 + 1, by omega⟩)| ≤ δ)
    (p : Fin m × Fin n) :
    |((haarDWT2D m n).fwd x).cD p| ≤ δ := by
  rw [haarDWT2D_cD_apply]
  set d₀ := x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1, by omega⟩) -
    x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩)
  set d₁ := x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1, by omega⟩) -
    x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩)
  have hrewrite :
      (x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1, by omega⟩) -
       x (⟨2 * p.1.1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩) -
       x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1, by omega⟩) +
       x (⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩)) / 2 =
      (d₀ - d₁) / 2 := by
    dsimp [d₀, d₁]
    ring
  rw [hrewrite, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h0 : |d₀| ≤ δ := hosc ⟨2 * p.1.1, by omega⟩ p.2
  have h1 : |d₁| ≤ δ := hosc ⟨2 * p.1.1 + 1, by omega⟩ p.2
  have htri : |d₀ - d₁| ≤ |d₀| + |d₁| := abs_sub d₀ d₁
  linarith

/-- Consequently, bounded horizontal block oscillation `≤ δ` implies the total `cD` energy is at
most `m * n * δ²`. -/
theorem haarDWT2D_cD_sqNorm_le_of_row_osc (m n : ℕ) (x : Fin (2 * m) × Fin (2 * n) → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hosc : ∀ (r : Fin (2 * m)) (j : Fin n),
      |x (r, ⟨2 * j.1, by omega⟩) - x (r, ⟨2 * j.1 + 1, by omega⟩)| ≤ δ) :
    channelSqNorm ((haarDWT2D m n).fwd x).cD ≤ (m * n : ℝ) * δ ^ 2 := by
  have hle := channelSqNorm_le_of_abs_le hδ (haarDWT2D_cD_abs_le_of_row_osc m n x hosc)
  simpa [Fintype.card_prod, Fintype.card_fin] using hle

/-- Unconditional concrete non-degenerate `4 × 4` witness (`m = 2`, `n = 2`) jointly inhabiting
`OrthogonalDWT`, non-constant `ColorImage`, `embedInDiagSubband`, `extractDiagSubband`, and
Equation (1) `freqLoss` with `β = 1`. -/
theorem haarDWT2D_stego_nonvacuity :
    let dwt := haarDWT2D 2 2
    ∃ (cover : ColorImage (Fin 4 × Fin 4)) (cD' : Fin 2 × Fin 2 → ℝ)
      (secret recon : Fin 4 × Fin 4 → ℝ),
      cover.blue (0, 0) ≠ cover.blue (3, 3) ∧
      extractDiagSubband dwt (embedInDiagSubband dwt cover cD') = cD' ∧
      rgbSqDist cover (embedInDiagSubband dwt cover cD') =
        channelSqDist (dwt.fwd cover.blue).cD cD' ∧
      freqLoss (dwt.fwd cover.blue) (dwt.fwd (embedInDiagSubband dwt cover cD').blue)
        (dwt.fwd secret) (dwt.fwd recon) 1 =
        channelSqDist (dwt.fwd cover.blue).cD cD' + channelSqDist secret recon := by
  let dwt := haarDWT2D 2 2
  let cover : ColorImage (Fin 4 × Fin 4) :=
    { red := fun q ↦ 100 + (q.1 : ℝ)
      green := fun q ↦ 120 + (q.2 : ℝ)
      blue := fun q ↦ 50 + (q.1 : ℝ) + 2 * (q.2 : ℝ) }
  let cD' : Fin 2 × Fin 2 → ℝ := fun p ↦ (p.1 : ℝ) - (p.2 : ℝ) + 1
  let secret : Fin 4 × Fin 4 → ℝ := fun q ↦ 10 * (q.1 : ℝ) + (q.2 : ℝ)
  let recon : Fin 4 × Fin 4 → ℝ := fun q ↦ secret q + (1 / 2 : ℝ)
  refine ⟨cover, cD', secret, recon, ?_, extractDiagSubband_embedInDiagSubband dwt cover cD',
    rgbSqDist_embedInDiagSubband dwt cover cD', ?_⟩
  · norm_num [cover]
  · rw [freqLoss_embedInDiagSubband, one_mul, dwt.subbandSqDist_fwd]

end HaarDWT2D

end Papers.arxiv_2112_14437
