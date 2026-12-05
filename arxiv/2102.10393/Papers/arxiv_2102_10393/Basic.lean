module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Bentbib, A. El Hachimi, K. Jbilou, A.
   Ratnani, "On the tensor nuclear norm and the total variation regularization for image and
   video completion", arXiv:2102.10393, https://arxiv.org/abs/2102.10393. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Fourier

/-!
# Third-Order Tensors, Discrete Fourier Transform, and Block Circulant Diagonalization

Foundational definitions and discrete Fourier transform (DFT) properties for third-order tensors
in `arXiv:2102.10393` (Sections 1 and 2.1), reusing the canonical
`PaperLib.NumericalAnalysis.LinearAlgebra.TProduct` library (`Matrix.tFrobInner`,
`Matrix.tFrobNorm`, `Matrix.tCirc`, `Matrix.tFftReal`, `Matrix.tIfft`):

- **Third-order tensors & norms**: `Tensor3 n₁ n₂ n₃ 𝕜 := Fin n₃ → Matrix (Fin n₁) (Fin n₂) 𝕜`,
  frontal slices, Frobenius inner product `tensorInner` (`Matrix.tFrobInner`) and norm
  `tensorFrobNorm`, and the sampling projection operator `sampleProj Ω` (`\eqref{eq4}`).
- **Unnormalized DFT & circulant matrices**: `unnormDftMatrix n` (`\eqref{four1}`), unitarity of
  `unnormDftMatrix n / √n` (`\eqref{eq 6}`), DFT diagonalization of `Matrix.circulant`
  (`\eqref{eq 8}`), and the conjugate-symmetry characterization of real circulant spectra
  (`dft_real_conj_symm` and `exists_real_circulant_of_conj_symm`, `\label{lm 1}`).
- **Tube DFT & block circulant diagonalization**: `tensorDFT` (`Matrix.tFftReal`) and
  `tensorIDFT` (`Matrix.tIfft`), Parseval identities (`\eqref{eq 13}`), `bdiag` (`\eqref{bdiag}`),
  `bcirc` (`Matrix.tCirc`, `\eqref{bcirc}`), and block DFT diagonalization (`\eqref{eq 16}`).

## Main declarations

- `Tensor3`, `tensorInner`, `tensorFrobNorm`, `tensorFrobNorm_eq_tFrobNorm`, `sampleProj`.
- `unnormDftMatrix`, `dft_real_conj_symm`, `exists_real_circulant_of_conj_symm`.
- `tensorDFT`, `tensorIDFT`, `tensorDFT_conj_symm`, `tensorDFT_frobNorm`, `tensorDFT_inner`.
- `bdiag`, `bcirc`, `bcirc_dft_diagonalize`.

## Source correspondence

Anchored to `Tensor-completion.tex` (Sections 1 and 2.1):

- `\eqref{eq4}`: `sampleProj`, `sampleProj_idem`, `sampleProj_add_compl`.
- `\eqref{four1}`, `\eqref{eq 6}`: `unnormDftMatrix`, `unnormDftMatrix_conjTranspose_mul_self`,
  `unnormDftMatrix_mul_conjTranspose`.
- `\eqref{eq 8}`: `dft_mul_circulant_mul_inv`.
- `\label{lm 1}` (`\eqref{eq 9}`): `dft_real_conj_symm`, `exists_real_circulant_of_conj_symm`.
- `\eqref{eq 13}`: `tensorDFT_frobNorm`, `tensorDFT_inner`.
- `\eqref{bdiag}`, `\eqref{bcirc}`, `\eqref{eq 16}`: `bdiag`, `bcirc`, `bcirc_dft_diagonalize`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10393

open scoped Matrix ComplexOrder Kronecker

/-! ### 1. Third-Order Tensors, Frobenius Inner Product, and Sampling Projection -/

section TensorBasics

/-- A third-order tensor of dimensions `n₁ × n₂ × n₃` over `𝕜`, represented by its `n₃` frontal
slices `A k : Matrix (Fin n₁) (Fin n₂) 𝕜` (`\label{sec 2}`). -/
abbrev Tensor3 (n₁ n₂ n₃ : ℕ) (𝕜 : Type*) : Type _ :=
  Fin n₃ → Matrix (Fin n₁) (Fin n₂) 𝕜

variable {n₁ n₂ n₃ : ℕ}

/-- The `k`-th frontal slice `A(:,:,k)` of a third-order tensor `A`. -/
def frontalSlice {𝕜 : Type*} (A : Tensor3 n₁ n₂ n₃ 𝕜) (k : Fin n₃) :
    Matrix (Fin n₁) (Fin n₂) 𝕜 :=
  A k

@[simp, grind =]
theorem frontalSlice_apply {𝕜 : Type*} (A : Tensor3 n₁ n₂ n₃ 𝕜) (k : Fin n₃)
    (i : Fin n₁) (j : Fin n₂) : frontalSlice A k i j = A k i j := rfl

/-- Real inner product `⟨A, B⟩ = ∑_{i,j,k} A_{i,j,k} B_{i,j,k}` on real third-order tensors,
reusing `Matrix.tFrobInner`. -/
abbrev tensorInner (A B : Tensor3 n₁ n₂ n₃ ℝ) : ℝ :=
  Matrix.tFrobInner A B

/-- Evaluation of `tensorInner`. -/
theorem tensorInner_apply (A B : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner A B = ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂, A k i j * B k i j :=
  Matrix.tFrobInner_def A B

/-- Hermitian inner product `⟨A, B⟩ = ∑_{i,j,k} conj(A_{i,j,k}) B_{i,j,k}` on complex
third-order tensors. -/
def complexTensorInner (A B : Tensor3 n₁ n₂ n₃ ℂ) : ℂ :=
  ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂, star (A k i j) * B k i j

/-- Frobenius norm `‖A‖_F = √(∑_{i,j,k} ‖A_{i,j,k}‖²)` of a third-order tensor over `𝕜`. -/
noncomputable def tensorFrobNorm {𝕜 : Type*} [Norm 𝕜] (A : Tensor3 n₁ n₂ n₃ 𝕜) : ℝ :=
  Real.sqrt (∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂, ‖A k i j‖ ^ 2)

/-- On real tensors, `tensorFrobNorm` coincides with `Matrix.tFrobNorm`. -/
theorem tensorFrobNorm_eq_tFrobNorm (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorFrobNorm A = Matrix.tFrobNorm A := by
  rw [tensorFrobNorm, Matrix.tFrobNorm_def, Matrix.tFrobNormSq_def, Matrix.tFrobInner_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- The squared Frobenius norm equals the sum of squared entry norms. -/
theorem tensorFrobNorm_sq {𝕜 : Type*} [Norm 𝕜] (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    tensorFrobNorm A ^ 2 = ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂, ‖A k i j‖ ^ 2 := by
  rw [tensorFrobNorm, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `tensorFrobNorm`. -/
theorem tensorFrobNorm_nonneg {𝕜 : Type*} [Norm 𝕜] (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    0 ≤ tensorFrobNorm A :=
  Real.sqrt_nonneg _

/-- For real tensors, `tensorFrobNorm A ^ 2 = tensorInner A A`. -/
theorem tensorFrobNorm_sq_eq_tensorInner (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorFrobNorm A ^ 2 = tensorInner A A := by
  rw [tensorFrobNorm_eq_tFrobNorm, Matrix.sq_tFrobNorm, Matrix.tFrobNormSq_def]

/-- For complex tensors, `tensorFrobNorm A ^ 2 = (complexTensorInner A A).re`. -/
theorem tensorFrobNorm_sq_eq_complexTensorInner (A : Tensor3 n₁ n₂ n₃ ℂ) :
    tensorFrobNorm A ^ 2 = (complexTensorInner A A).re := by
  rw [tensorFrobNorm_sq, complexTensorInner, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Symmetry of `tensorInner`. -/
theorem tensorInner_comm (A B : Tensor3 n₁ n₂ n₃ ℝ) : tensorInner A B = tensorInner B A :=
  Matrix.tFrobInner_comm A B

/-- Left additivity of `tensorInner`. -/
theorem tensorInner_add_left (A B C : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner (A + B) C = tensorInner A C + tensorInner B C :=
  Matrix.tFrobInner_add_left A B C

/-- Right additivity of `tensorInner`. -/
theorem tensorInner_add_right (A B C : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner A (B + C) = tensorInner A B + tensorInner A C :=
  Matrix.tFrobInner_add_right A B C

/-- Left subtraction of `tensorInner`. -/
theorem tensorInner_sub_left (A B C : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner (A - B) C = tensorInner A C - tensorInner B C :=
  Matrix.tFrobInner_sub_left A B C

/-- Right subtraction of `tensorInner`. -/
theorem tensorInner_sub_right (A B C : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner A (B - C) = tensorInner A B - tensorInner A C :=
  Matrix.tFrobInner_sub_right A B C

/-- Left scalar multiplication of `tensorInner`. -/
theorem tensorInner_smul_left (c : ℝ) (A B : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner (c • A) B = c * tensorInner A B := by
  simp only [tensorInner_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

/-- Right scalar multiplication of `tensorInner`. -/
theorem tensorInner_smul_right (c : ℝ) (A B : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner A (c • B) = c * tensorInner A B := by
  rw [tensorInner_comm, tensorInner_smul_left, tensorInner_comm B A]

/-- Polarization identity for `tensorFrobNorm ^ 2` on real tensors. -/
theorem tensorFrobNorm_sub_sq (A B : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorFrobNorm (A - B) ^ 2 =
      tensorFrobNorm A ^ 2 - 2 * tensorInner A B + tensorFrobNorm B ^ 2 := by
  rw [tensorFrobNorm_sq_eq_tensorInner, tensorFrobNorm_sq_eq_tensorInner,
    tensorFrobNorm_sq_eq_tensorInner, tensorInner_sub_left, tensorInner_sub_right,
    tensorInner_sub_right, tensorInner_comm B A]
  ring

/-- `tensorFrobNorm A = 0` iff `A = 0`. -/
theorem tensorFrobNorm_eq_zero_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (A : Tensor3 n₁ n₂ n₃ 𝕜) : tensorFrobNorm A = 0 ↔ A = 0 := by
  have hnonneg : 0 ≤ ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂, ‖A k i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [tensorFrobNorm, Real.sqrt_eq_zero hnonneg]
  constructor
  · intro hsum
    ext k i j
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum k (Finset.mem_univ k)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hk i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hi j
      (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · rintro rfl
    simp

/-- Sampling projection operator `P_Ω` onto an observed index set `Ω` (`\eqref{eq4}`). -/
noncomputable def sampleProj {𝕜 : Type*} [Zero 𝕜] (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (A : Tensor3 n₁ n₂ n₃ 𝕜) : Tensor3 n₁ n₂ n₃ 𝕜 :=
  by classical exact fun k i j ↦ if (i, j, k) ∈ Ω then A k i j else 0

/-- Evaluation of `sampleProj`. -/
theorem sampleProj_apply {𝕜 : Type*} [Zero 𝕜] (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (A : Tensor3 n₁ n₂ n₃ 𝕜) (k : Fin n₃) (i : Fin n₁) (j : Fin n₂)
    [Decidable ((i, j, k) ∈ Ω)] :
    sampleProj Ω A k i j = if (i, j, k) ∈ Ω then A k i j else 0 := by
  classical
  simp only [sampleProj]
  split_ifs <;> rfl

/-- Idempotence of `sampleProj`. -/
@[simp, grind =]
theorem sampleProj_idem {𝕜 : Type*} [Zero 𝕜] (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃))
    (A : Tensor3 n₁ n₂ n₃ 𝕜) : sampleProj Ω (sampleProj Ω A) = sampleProj Ω A := by
  classical
  ext k i j
  simp only [sampleProj]
  split_ifs <;> rfl

/-- Decomposition `A = P_Ω(A) + P_{Ωᶜ}(A)`. -/
theorem sampleProj_add_compl {𝕜 : Type*} [AddZeroClass 𝕜]
    (Ω : Set (Fin n₁ × Fin n₂ × Fin n₃)) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    sampleProj Ω A + sampleProj Ωᶜ A = A := by
  classical
  ext k i j
  simp only [Pi.add_apply, Matrix.add_apply, sampleProj, Set.mem_compl_iff]
  split_ifs <;> simp

end TensorBasics

/-! ### 2. Unnormalized DFT Matrix, Circulant Diagonalization, and Lemma 1 -/

section DiscreteFourier

/-- Unnormalized `n × n` Discrete Fourier Transform matrix `F_n = √n · dftMatrix n`
(`\eqref{four1}`), whose `(i, j)` entry is `exp(-2πi · i · j / n)`. -/
noncomputable def unnormDftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (Real.sqrt n : ℂ) • Matrix.dftMatrix n

/-- Entry formula for `unnormDftMatrix n`. -/
theorem unnormDftMatrix_apply (n : ℕ) (i j : Fin n) :
    unnormDftMatrix n i j =
      Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (n : ℂ)) := by
  rw [unnormDftMatrix, Matrix.smul_apply, Matrix.dftMatrix_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact i.elim0
  · have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn))
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]

/-- Symmetry `F_nᵀ = F_n`. -/
theorem unnormDftMatrix_transpose (n : ℕ) :
    (unnormDftMatrix n)ᵀ = unnormDftMatrix n := by
  ext i j
  simp only [Matrix.transpose_apply, unnormDftMatrix_apply]
  congr 1; ring

/-- `F_n^* F_n = n I_n` (`\eqref{eq 6}`) for `n ≠ 0`. -/
theorem unnormDftMatrix_conjTranspose_mul_self (n : ℕ) [NeZero n] :
    (unnormDftMatrix n)ᴴ * unnormDftMatrix n = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [unnormDftMatrix, Matrix.conjTranspose_smul, RCLike.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.dftMatrix_conjTranspose_mul_self n, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- `F_n F_n^* = n I_n` (`\eqref{eq 6}`) for `n ≠ 0`. -/
theorem unnormDftMatrix_mul_conjTranspose (n : ℕ) [NeZero n] :
    unnormDftMatrix n * (unnormDftMatrix n)ᴴ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hunit : Matrix.dftMatrix n * (Matrix.dftMatrix n)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.dftMatrix_mem_unitaryGroup n)
  rw [unnormDftMatrix, Matrix.conjTranspose_smul, RCLike.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hunit,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- Inverse of `unnormDftMatrix n`: `F_n⁻¹ = n⁻¹ • F_nᴴ` for `n ≠ 0`. -/
noncomputable def unnormDftInv (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ((n : ℂ)⁻¹) • (unnormDftMatrix n)ᴴ

/-- Definitional expansion of `unnormDftInv`. -/
theorem unnormDftInv_def (n : ℕ) :
    unnormDftInv n = ((n : ℂ)⁻¹) • (unnormDftMatrix n)ᴴ := rfl

/-- Left inverse relation `F_n⁻¹ * F_n = 1` for `n ≠ 0`. -/
theorem unnormDftInv_mul_self (n : ℕ) [NeZero n] :
    unnormDftInv n * unnormDftMatrix n = 1 := by
  have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [unnormDftInv, Matrix.smul_mul, unnormDftMatrix_conjTranspose_mul_self, smul_smul,
    inv_mul_cancel₀ hnne, one_smul]

/-- Right inverse relation `F_n * F_n⁻¹ = 1` for `n ≠ 0`. -/
theorem unnormDftMatrix_mul_inv (n : ℕ) [NeZero n] :
    unnormDftMatrix n * unnormDftInv n = 1 := by
  have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [unnormDftInv, Matrix.mul_smul, unnormDftMatrix_mul_conjTranspose, smul_smul,
    inv_mul_cancel₀ hnne, one_smul]

/-- Bridge between `unnormDftMatrix` and `ZMod.stdAddChar` on `ZMod.finEquiv n`. -/
theorem unnormDftMatrix_eq_stdAddChar (n : ℕ) [NeZero n] (k r : Fin n) :
    unnormDftMatrix n k r =
      ZMod.stdAddChar (-(ZMod.finEquiv n r * ZMod.finEquiv n k)) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    have hcast :
        (-(ZMod.finEquiv (m + 1) r * ZMod.finEquiv (m + 1) k) : ZMod (m + 1)) =
          ((-((r : ℤ) * (k : ℤ)) : ℤ) : ZMod (m + 1)) := by
      have hr : (((r : ℕ) : ZMod (m + 1))) = ZMod.finEquiv (m + 1) r :=
        ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) r)
      have hk : (((k : ℕ) : ZMod (m + 1))) = ZMod.finEquiv (m + 1) k :=
        ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) k)
      rw [← hr, ← hk]
      push_cast
      rfl
    rw [hcast, ZMod.stdAddChar_coe, unnormDftMatrix_apply]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast]
    congr 1
    ring

/-- Bridge between `unnormDftInv` and `ZMod.stdAddChar` on `ZMod.finEquiv n`. -/
theorem unnormDftInv_eq_inv_mul_stdAddChar (n : ℕ) [NeZero n] (r k : Fin n) :
    unnormDftInv n r k =
      (n : ℂ)⁻¹ * ZMod.stdAddChar (ZMod.finEquiv n k * ZMod.finEquiv n r) := by
  rw [unnormDftInv_def, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    RCLike.star_def, unnormDftMatrix_apply, ← Complex.exp_conj]
  congr 1
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    have hcast :
        (ZMod.finEquiv (m + 1) k * ZMod.finEquiv (m + 1) r : ZMod (m + 1)) =
          (((k : ℤ) * (r : ℤ) : ℤ) : ZMod (m + 1)) := by
      have hk : (((k : ℕ) : ZMod (m + 1))) = ZMod.finEquiv (m + 1) k :=
        ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) k)
      have hr : (((r : ℕ) : ZMod (m + 1))) = ZMod.finEquiv (m + 1) r :=
        ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) r)
      rw [← hk, ← hr]
      push_cast
      rfl
    rw [hcast, ZMod.stdAddChar_coe]
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast, Int.cast_mul, Int.cast_natCast]
    congr 1
    ring

/-- Fundamental exponential character identity on `Fin n`: `F_n i (j + k) = F_n i j * F_n i k`. -/
private lemma unnormDftMatrix_add_right {n : ℕ} [NeZero n] (i j k : Fin n) :
    unnormDftMatrix n i (j + k) = unnormDftMatrix n i j * unnormDftMatrix n i k := by
  simp only [unnormDftMatrix_eq_stdAddChar, map_add, neg_add, add_mul,
    AddChar.map_add_eq_mul]

/-- Conjugation symmetry of the DFT kernel: `starRingEnd ℂ (F_n i j) = F_n (-i) j`. -/
private lemma star_unnormDftMatrix_apply {n : ℕ} [NeZero n] (i j : Fin n) :
    starRingEnd ℂ (unnormDftMatrix n i j) = unnormDftMatrix n (-i) j := by
  have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [unnormDftMatrix_apply, unnormDftMatrix_apply, ← Complex.exp_conj]
  by_cases hi0 : (i : ℕ) = 0
  · have hi : i = 0 := Fin.ext hi0
    subst hi; simp
  · have hneg : ((-i : Fin n) : ℕ) = n - (i : ℕ) := by
      rw [Fin.val_neg' i, Nat.mod_eq_of_lt (by omega)]
    rw [hneg, Nat.cast_sub i.isLt.le]
    have hdiff : starRingEnd ℂ (-2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (n : ℂ)) =
        -2 * Real.pi * Complex.I * ((n : ℂ) - (i : ℂ)) * (j : ℂ) / (n : ℂ) +
        (((j : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      push_cast
      field_simp [hnne]
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- DFT diagonalizes every circulant matrix (`\eqref{eq 8}`):
`F_n * circ(v) * F_n⁻¹ = diagonal (F_n *ᵥ v)` for `n ≠ 0`. -/
theorem dft_mul_circulant_mul_inv {n : ℕ} [NeZero n] (v : Fin n → ℂ) :
    unnormDftMatrix n * Matrix.circulant v * unnormDftInv n =
      Matrix.diagonal (unnormDftMatrix n *ᵥ v) := by
  have hmul : unnormDftMatrix n * Matrix.circulant v =
      Matrix.diagonal (unnormDftMatrix n *ᵥ v) * unnormDftMatrix n := by
    ext i k
    rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.mulVec, dotProduct, Finset.sum_mul]
    simp only [Matrix.circulant_apply]
    refine Fintype.sum_equiv (Equiv.subRight k)
      (fun j ↦ unnormDftMatrix n i j * v (j - k))
      (fun d ↦ unnormDftMatrix n i d * v d * unnormDftMatrix n i k) fun j ↦ ?_
    simp only [Equiv.subRight_apply]
    have hmul_j : unnormDftMatrix n i j * v (j - k) =
        unnormDftMatrix n i (j - k) * unnormDftMatrix n i k * v (j - k) := by
      rw [← unnormDftMatrix_add_right, sub_add_cancel]
    rw [hmul_j]
    ring
  rw [hmul, Matrix.mul_assoc, unnormDftMatrix_mul_inv, Matrix.mul_one]

/-- **Lemma 1 (forward direction, `\label{lm 1}`, `\eqref{eq 9}`)**: for any real vector
`v : Fin n → ℝ`, its DFT `vHat = F_n *ᵥ (v cast to ℂ)` has real `0`-th component and conjugate
symmetry `star (vHat i) = vHat (-i)` for all `i : Fin n`. -/
theorem dft_real_conj_symm {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    let vHat : Fin n → ℂ := unnormDftMatrix n *ᵥ fun j ↦ (v j : ℂ)
    (vHat 0).im = 0 ∧ ∀ i : Fin n, star (vHat i) = vHat (-i) := by
  intro vHat
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [vHat, Matrix.mulVec, dotProduct, unnormDftMatrix_apply, Fin.val_zero,
      CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul,
      Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]
  · simp only [vHat, Matrix.mulVec, dotProduct, RCLike.star_def, map_sum, map_mul,
      star_unnormDftMatrix_apply, Complex.conj_ofReal]

/-- **Lemma 1 (converse direction, `\label{lm 1}`, `\eqref{eq 9}`)**: for any complex vector
`vHat : Fin n → ℂ` (`n ≠ 0`) satisfying `∀ i, star (vHat i) = vHat (-i)`,
there exists a real vector `v : Fin n → ℝ` such that `unnormDftMatrix n *ᵥ (v cast to ℂ) = vHat`
and `F_n * circ(v) * F_n⁻¹ = diagonal vHat`. -/
theorem exists_real_circulant_of_conj_symm {n : ℕ} [NeZero n] (vHat : Fin n → ℂ)
    (hsym : ∀ i : Fin n, star (vHat i) = vHat (-i)) :
    ∃ v : Fin n → ℝ,
      (unnormDftMatrix n *ᵥ fun j ↦ (v j : ℂ)) = vHat ∧
      unnormDftMatrix n * (Matrix.circulant v).map Complex.ofReal * unnormDftInv n =
        Matrix.diagonal vHat := by
  let w : Fin n → ℂ := unnormDftInv n *ᵥ vHat
  have hw_real (j : Fin n) : (w j).im = 0 := by
    have hconj : star (w j) = w j := by
      simp only [w, unnormDftInv, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def, map_mul,
        map_sum, Complex.conj_inv, Complex.conj_natCast, starRingEnd_self_apply]
      congr 1
      refine Fintype.sum_equiv (Equiv.neg (Fin n))
        (fun x ↦ unnormDftMatrix n x j * starRingEnd ℂ (vHat x))
        (fun i ↦ starRingEnd ℂ (unnormDftMatrix n i j) * vHat i) fun x ↦ ?_
      have hsym_x : starRingEnd ℂ (vHat x) = vHat (-x) := hsym x
      simp only [Equiv.neg_apply, hsym_x, ← star_unnormDftMatrix_apply, starRingEnd_self_apply]
    have him : (star (w j)).im = (w j).im := congrArg Complex.im hconj
    rw [RCLike.star_def, Complex.conj_im] at him
    linarith
  let v : Fin n → ℝ := fun j ↦ (w j).re
  have hv_cast : (fun j : Fin n ↦ (v j : ℂ)) = w := by
    ext j; exact Complex.ext rfl (hw_real j).symm
  have hdft : (unnormDftMatrix n *ᵥ fun j ↦ (v j : ℂ)) = vHat := by
    rw [hv_cast]
    change unnormDftMatrix n *ᵥ (unnormDftInv n *ᵥ vHat) = vHat
    rw [Matrix.mulVec_mulVec, unnormDftMatrix_mul_inv, Matrix.one_mulVec]
  refine ⟨v, hdft, ?_⟩
  have hmap : (Matrix.circulant v).map Complex.ofReal = Matrix.circulant (fun j ↦ (v j : ℂ)) :=
    Matrix.map_circulant v Complex.ofReal
  rw [hmap, dft_mul_circulant_mul_inv, hdft]

end DiscreteFourier

/-! ### 3. Tube-Wise Tensor DFT, Parseval Identity, and Block Circulant Diagonalization -/

section TensorDFT

variable {n₁ n₂ n₃ : ℕ}

/-- Tube-wise Discrete Fourier Transform `Â = fft(A, [], 3)` along the third mode of a real
third-order tensor `A` (`\label{sec 2}`), reusing `Matrix.tFftReal`. -/
noncomputable abbrev tensorDFT [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℂ :=
  Matrix.tFftReal A

/-- Tube-wise Inverse Discrete Fourier Transform `ifft(Â, [], 3)` along the third mode,
reusing `Matrix.tIfft`. -/
noncomputable abbrev tensorIDFT [NeZero n₃] (AHat : Tensor3 n₁ n₂ n₃ ℂ) : Tensor3 n₁ n₂ n₃ ℂ :=
  Matrix.tIfft AHat

/-- Evaluation of `tensorDFT`. -/
@[simp, grind =]
theorem tensorDFT_apply [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) (k : Fin n₃) (i : Fin n₁)
    (j : Fin n₂) :
    tensorDFT A k i j = ∑ r : Fin n₃, unnormDftMatrix n₃ k r * (A r i j : ℂ) := by
  rw [tensorDFT, Matrix.tFftReal_def, Matrix.tFft_entry]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [unnormDftMatrix_eq_stdAddChar, Matrix.tComplexOfReal_apply]

/-- Evaluation of `tensorIDFT`. -/
@[simp, grind =]
theorem tensorIDFT_apply [NeZero n₃] (AHat : Tensor3 n₁ n₂ n₃ ℂ) (r : Fin n₃) (i : Fin n₁)
    (j : Fin n₂) :
    tensorIDFT AHat r i j = ∑ k : Fin n₃, unnormDftInv n₃ r k * AHat k i j := by
  rw [tensorIDFT, Matrix.tIfft_entry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [unnormDftInv_eq_inv_mul_stdAddChar, mul_assoc]

/-- Inversion `tensorIDFT (tensorDFT A) = A.map Complex.ofReal` for `n₃ ≠ 0`. -/
theorem tensorIDFT_tensorDFT [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorIDFT (tensorDFT A) = fun r ↦ (A r).map Complex.ofReal :=
  (Matrix.tIfft_tFft (Matrix.tComplexOfReal A)).trans (Matrix.tComplexOfReal_def A)

/-- Conjugate symmetry of frontal slices of `tensorDFT A` (`\eqref{eq 9}` applied slice-wise):
`Â^{(0)}` is real and `conj(Â^{(k)}) = Â^{(-k)}`. -/
theorem tensorDFT_conj_symm [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    (∀ i j, (tensorDFT A 0 i j).im = 0) ∧
      ∀ k : Fin n₃, (tensorDFT A k).map star = tensorDFT A (-k) :=
  let h := Matrix.isConjSymmFreq_tFftReal A
  ⟨fun i j ↦ h.im_eq_zero_of_neg_eq neg_zero i j, fun k ↦ (h k).symm⟩

/-- Plancherel / Parseval inner-product identity (`\eqref{eq 13}`):
`⟨A, B⟩ = n₃⁻¹ Re ⟨Â, B̂⟩` for `n₃ ≠ 0`. -/
theorem tensorDFT_inner [NeZero n₃] (A B : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner A B = ((n₃ : ℝ)⁻¹) * (complexTensorInner (tensorDFT A) (tensorDFT B)).re := by
  rw [tensorInner, Matrix.tFrobInner_eq_tFftReal, complexTensorInner, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Complex.re_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, map_sum, RCLike.re_to_complex]
  exact Finset.sum_comm

/-- Parseval Frobenius-norm identity (`\eqref{eq 13}`):
`‖A‖_F = (√n₃)⁻¹ ‖Â‖_F` for `n₃ ≠ 0`. -/
theorem tensorDFT_frobNorm [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorFrobNorm A = (Real.sqrt n₃)⁻¹ * tensorFrobNorm (tensorDFT A) := by
  open scoped Matrix.Norms.Frobenius in
  have hrhs : 0 ≤ (Real.sqrt n₃)⁻¹ * tensorFrobNorm (tensorDFT A) :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (tensorFrobNorm_nonneg _)
  have hsq : tensorFrobNorm A ^ 2 = ((Real.sqrt n₃)⁻¹ * tensorFrobNorm (tensorDFT A)) ^ 2 := by
    rw [tensorFrobNorm_eq_tFrobNorm, Matrix.sq_tFrobNorm,
      Matrix.tFrobNormSq_eq_sum_frobenius_norm_sq_tFftReal, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n₃), tensorFrobNorm_sq]
    simp_rw [Matrix.frobenius_norm_sq_eq_sum_normSq, ← Complex.sq_norm]
  exact (sq_eq_sq₀ (tensorFrobNorm_nonneg A) hrhs).mp hsq

/-- Block diagonal matrix `bdiag(A)` formed by the frontal slices `A^{(k)}` (`\eqref{bdiag}`). -/
def bdiag {𝕜 : Type*} [Zero 𝕜] (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) 𝕜 :=
  Matrix.of fun p q ↦ if p.1 = q.1 then A p.1 p.2 q.2 else 0

/-- Evaluation of `bdiag`. -/
@[simp, grind =]
theorem bdiag_apply {𝕜 : Type*} [Zero 𝕜] (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (k s : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    bdiag A (k, i) (s, j) = if k = s then A k i j else 0 := rfl

/-- Block circulant matrix `bcirc(A)` formed by the frontal slices `A^{(k)}` (`\eqref{bcirc}`),
reusing `Matrix.tCirc`. -/
abbrev bcirc {𝕜 : Type*} (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) 𝕜 :=
  Matrix.tCirc A

/-- Definitional equality `bcirc A = Matrix.blockCirculant A`. -/
theorem bcirc_def {𝕜 : Type*} (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    bcirc A = Matrix.blockCirculant A := by ext ⟨k, i⟩ ⟨s, j⟩; rfl

/-- Evaluation of `bcirc`. -/
@[simp, grind =]
theorem bcirc_apply {𝕜 : Type*} (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (k s : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    bcirc A (k, i) (s, j) = A (k - s) i j := rfl

/-- **Block circulant DFT diagonalization (`\eqref{eq 16}`)**:
`(F_{n₃} ⊗ I_{n₁}) * bcirc(A) * (F_{n₃}⁻¹ ⊗ I_{n₂}) = bdiag(Â)` for `n₃ ≠ 0`. -/
theorem bcirc_dft_diagonalize [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    (unnormDftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) *
      (bcirc A).map Complex.ofReal *
      (unnormDftInv n₃ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) =
    bdiag (tensorDFT A) := by
  have hmul :
      (unnormDftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) * (bcirc A).map Complex.ofReal =
      bdiag (tensorDFT A) * (unnormDftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) := by
    ext ⟨k, i⟩ ⟨s, j⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, bdiag_apply, Matrix.map_apply,
      bcirc_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one,
      tensorDFT_apply, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.subRight s)
      (fun t ↦ unnormDftMatrix n₃ k t * (A (t - s) i j : ℂ))
      (fun d ↦ unnormDftMatrix n₃ k d * (A d i j : ℂ) * unnormDftMatrix n₃ k s) fun t ↦ ?_
    simp only [Equiv.subRight_apply]
    have hidx : t = (t - s) + s := (sub_add_cancel t s).symm
    conv_lhs => arg 1; rw [hidx, unnormDftMatrix_add_right k (t - s) s]
    ring
  rw [hmul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, unnormDftMatrix_mul_inv,
    Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one]

/-- Unitary form of `\eqref{eq 16}` using normalized `Matrix.dftMatrix n₃`:
`(dftMatrix n₃ ⊗ I_{n₁}) * bcirc(A) * ((dftMatrix n₃)ᴴ ⊗ I_{n₂}) = bdiag(Â)`. -/
theorem bcirc_unitary_dft_diagonalize [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    (Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) *
      (bcirc A).map Complex.ofReal *
      ((Matrix.dftMatrix n₃)ᴴ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) =
    bdiag (tensorDFT A) := by
  have hsqrt_ne : (Real.sqrt n₃ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos n₃)))
  have hsq : ((Real.sqrt n₃ : ℂ)⁻¹) * ((Real.sqrt n₃ : ℂ)⁻¹) = (n₃ : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n₃),
      Complex.ofReal_natCast]
  have hdft_eq : Matrix.dftMatrix n₃ = ((Real.sqrt n₃ : ℂ)⁻¹) • unnormDftMatrix n₃ := by
    rw [unnormDftMatrix, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul]
  have hinv_eq : (Matrix.dftMatrix n₃)ᴴ = ((Real.sqrt n₃ : ℂ)) • unnormDftInv n₃ := by
    rw [hdft_eq, unnormDftInv, Matrix.conjTranspose_smul, RCLike.star_def,
      map_inv₀, Complex.conj_ofReal, smul_smul, ← hsq, ← mul_assoc,
      mul_inv_cancel₀ hsqrt_ne, one_mul]
  rw [hinv_eq, hdft_eq, Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul]
  exact bcirc_dft_diagonalize A

end TensorDFT

end Papers.arxiv_2102_10393
