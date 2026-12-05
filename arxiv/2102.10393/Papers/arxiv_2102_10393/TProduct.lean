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

public import Papers.arxiv_2102_10393.Basic
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Tensor T-Product, Tensor SVD, Tubal Rank, and Average Rank

Formalization of Sections 2.2 and 2.3 of `arXiv:2102.10393`:

- **Folding, unfolding, and T-product (`\eqref{eq 18}`, Definition 1)**: `unfoldTensor`,
  `foldTensor`, `tprod`, `bcirc_tprod`, `tprod_assoc`, and the Fourier-domain slicewise product
  characterization (`tensorDFT_tprod_slice`, `tprod_eq_iff_bdiag_dft`, `\label{alg:1}`).
- **Conjugate transpose, identity, f-diagonal, and orthogonal tensors**: `tensorConjTranspose`,
  `tensorTranspose`, `tensorEye`, `IsFDiagonal`, and `IsOrthogonalTensor`.
- **Tensor SVD (Theorem 1)**: existence of a real T-SVD `A = U * S * Vᵀ` with orthogonal
  `U`, `V` and f-diagonal `S` with nonnegative antitone Fourier diagonal entries (`exists_tsvd`).
- **Tubal rank and average rank (Definitions 2 and 3)**: `tubalRank`, `averageRank`, invariance
  across T-SVDs (`tubalRank_eq_card_nonzero_tubes`), and `averageRank_le_tubalRank`.

## Main declarations

- `unfoldTensor`, `foldTensor`, `tprod`, `bcirc_tprod`, `tprod_assoc`, `tensorDFT_tprod_slice`.
- `tensorConjTranspose`, `tensorTranspose`, `tensorEye`, `IsFDiagonal`, `IsOrthogonalTensor`.
- `exists_tsvd`.
- `tubalRank`, `averageRank`, `tubalRank_eq_card_nonzero_tubes`, `averageRank_le_tubalRank`.

## Source correspondence

Anchored to `Tensor-completion.tex` (Sections 2.2 and 2.3):

- `\eqref{eq 18}` (Definition 1): `unfoldTensor`, `foldTensor`, `tprod`, `tprod_slice_eq`,
  `bcirc_tprod`, `tprod_assoc`.
- `\label{alg:1}`: `tensorDFT_tprod_slice`, `tprod_eq_iff_bdiag_dft`, `alg1_half_spectrum`.
- Section 2.3 Definitions: `tensorConjTranspose`, `tensorTranspose`, `tensorEye`, `IsFDiagonal`,
  `IsOrthogonalTensor`, `isOrthogonalTensor_iff_dft_unitary`.
- Section 2.3 Theorem 1: `exists_tsvd`.
- Section 2.3 Definitions 2 and 3: `tubalRank`, `averageRank`, `tubalRank_eq_card_nonzero_tubes`,
  `averageRank_le_tubalRank`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10393

open scoped Matrix ComplexOrder Kronecker

/-! ### 1. Folding, Unfolding, and the Tensor T-Product -/

section TProduct

variable {n₁ n₂ n₃ n : ℕ}

/-- Matrix unfolding `unfold(A) ∈ 𝕜^{(n₃ n₁) × n₂}` stacking frontal slices vertically
(`\label{sec 2}`). -/
def unfoldTensor {𝕜 : Type*} (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    Matrix (Fin n₃ × Fin n₁) (Fin n₂) 𝕜 :=
  Matrix.of fun p j ↦ A p.1 p.2 j

/-- Inverse folding `fold : 𝕜^{(n₃ n₁) × n₂} → 𝕜^{n₁ × n₂ × n₃}` (`\label{sec 2}`). -/
def foldTensor {𝕜 : Type*} (M : Matrix (Fin n₃ × Fin n₁) (Fin n₂) 𝕜) :
    Tensor3 n₁ n₂ n₃ 𝕜 :=
  fun k ↦ Matrix.of fun i j ↦ M (k, i) j

@[simp, grind =]
theorem unfoldTensor_apply {𝕜 : Type*} (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    unfoldTensor A (k, i) j = A k i j := rfl

@[simp, grind =]
theorem foldTensor_apply {𝕜 : Type*} (M : Matrix (Fin n₃ × Fin n₁) (Fin n₂) 𝕜)
    (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    foldTensor M k i j = M (k, i) j := rfl

@[simp, grind =]
theorem foldTensor_unfoldTensor {𝕜 : Type*} (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    foldTensor (unfoldTensor A) = A := rfl

@[simp, grind =]
theorem unfoldTensor_foldTensor {𝕜 : Type*} (M : Matrix (Fin n₃ × Fin n₁) (Fin n₂) 𝕜) :
    unfoldTensor (foldTensor M) = M := rfl

/-- **Definition 1 (T-product, `\eqref{eq 18}`)**:
`A * B = fold(bcirc(A) * unfold(B))` for `A ∈ 𝕜^{n₁ × n × n₃}` and `B ∈ 𝕜^{n × n₂ × n₃}`. -/
def tprod {𝕜 : Type*} [NonUnitalNonAssocSemiring 𝕜]
    (A : Tensor3 n₁ n n₃ 𝕜) (B : Tensor3 n n₂ n₃ 𝕜) : Tensor3 n₁ n₂ n₃ 𝕜 :=
  foldTensor (bcirc A * unfoldTensor B)

/-- Slicewise circular convolution formula `(A * B)^{(k)} = ∑_d A^{(k - d)} * B^{(d)}`. -/
theorem tprod_slice_eq {𝕜 : Type*} [NonUnitalNonAssocSemiring 𝕜]
    (A : Tensor3 n₁ n n₃ 𝕜) (B : Tensor3 n n₂ n₃ 𝕜) (k : Fin n₃) :
    tprod A B k = ∑ d : Fin n₃, A (k - d) * B d := by
  ext i j
  simp only [tprod, foldTensor_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    bcirc_apply, unfoldTensor_apply, Matrix.sum_apply]

/-- `bcirc(A * B) = bcirc(A) * bcirc(B)`. -/
theorem bcirc_tprod {𝕜 : Type*} [NonUnitalNonAssocSemiring 𝕜]
    (A : Tensor3 n₁ n n₃ 𝕜) (B : Tensor3 n n₂ n₃ 𝕜) :
    bcirc (tprod A B) = bcirc A * bcirc B := by
  rw [bcirc_def, bcirc_def, bcirc_def, Matrix.blockCirculant_mul]
  congr 1
  funext k
  exact tprod_slice_eq A B k

/-- `bcirc(A) * unfold(B) = unfold(A * B)`. -/
theorem bcirc_mul_unfoldTensor {𝕜 : Type*} [NonUnitalNonAssocSemiring 𝕜]
    (A : Tensor3 n₁ n n₃ 𝕜) (B : Tensor3 n n₂ n₃ 𝕜) :
    bcirc A * unfoldTensor B = unfoldTensor (tprod A B) := rfl

/-- Associativity of the tensor T-product: `(A * B) * C = A * (B * C)`. -/
theorem tprod_assoc {m : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (A : Tensor3 n₁ n n₃ 𝕜) (B : Tensor3 n m n₃ 𝕜) (C : Tensor3 m n₂ n₃ 𝕜) :
    tprod (tprod A B) C = tprod A (tprod B C) := by
  calc tprod (tprod A B) C
      = foldTensor (bcirc (tprod A B) * unfoldTensor C) := rfl
    _ = foldTensor ((bcirc A * bcirc B) * unfoldTensor C) := by rw [bcirc_tprod]
    _ = foldTensor (bcirc A * (bcirc B * unfoldTensor C)) := by rw [Matrix.mul_assoc]
    _ = tprod A (tprod B C) := rfl

/-- Left distributivity of `tprod`. -/
theorem tprod_add {𝕜 : Type*} [NonUnitalNonAssocSemiring 𝕜]
    (A : Tensor3 n₁ n n₃ 𝕜) (B C : Tensor3 n n₂ n₃ 𝕜) :
    tprod A (B + C) = tprod A B + tprod A C := by
  ext k i j
  simp only [tprod_slice_eq, Pi.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_add,
    Finset.sum_add_distrib]

/-- Right distributivity of `tprod`. -/
theorem add_tprod {𝕜 : Type*} [NonUnitalNonAssocSemiring 𝕜]
    (A B : Tensor3 n₁ n n₃ 𝕜) (C : Tensor3 n n₂ n₃ 𝕜) :
    tprod (A + B) C = tprod A C + tprod B C := by
  ext k i j
  simp only [tprod_slice_eq, Pi.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.add_mul,
    Finset.sum_add_distrib]

/-- Left scalar compatibility of `tprod`. -/
theorem smul_tprod {𝕜 : Type*} [Semiring 𝕜] (c : 𝕜)
    (A : Tensor3 n₁ n n₃ 𝕜) (B : Tensor3 n n₂ n₃ 𝕜) :
    tprod (c • A) B = c • tprod A B := by
  ext k i j
  simp only [tprod_slice_eq, Pi.smul_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.smul_mul, Finset.smul_sum]

/-- Right scalar compatibility of `tprod`. -/
theorem tprod_smul {𝕜 : Type*} [CommSemiring 𝕜] (c : 𝕜)
    (A : Tensor3 n₁ n n₃ 𝕜) (B : Tensor3 n n₂ n₃ 𝕜) :
    tprod A (c • B) = c • tprod A B := by
  ext k i j
  simp only [tprod_slice_eq, Pi.smul_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.mul_smul, Finset.smul_sum]

/-- Block diagonal product identity: `bdiag(X) * bdiag(Y) = bdiag(fun k ↦ X k * Y k)`. -/
theorem bdiag_mul_bdiag {𝕜 : Type*} [NonUnitalNonAssocSemiring 𝕜]
    (X : Tensor3 n₁ n n₃ 𝕜) (Y : Tensor3 n n₂ n₃ 𝕜) :
    bdiag X * bdiag Y = bdiag (fun k ↦ X k * Y k) := by
  ext ⟨k, i⟩ ⟨s, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [bdiag_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases hks : k = s
  · subst hks; simp [Matrix.mul_apply]
  · simp [hks]

/-- **Fourier-domain product formula (`\label{alg:1}`)**:
`bdiag(fft(A * B)) = bdiag(fft(A)) * bdiag(fft(B))` for `n₃ ≠ 0`. -/
theorem bdiag_tensorDFT_tprod [NeZero n₃]
    (A : Tensor3 n₁ n n₃ ℝ) (B : Tensor3 n n₂ n₃ ℝ) :
    bdiag (tensorDFT (tprod A B)) = bdiag (tensorDFT A) * bdiag (tensorDFT B) := by
  have hmap_mul : (bcirc A * bcirc B).map Complex.ofReal =
      (bcirc A).map Complex.ofReal * (bcirc B).map Complex.ofReal := by
    ext p q
    simp [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← bcirc_dft_diagonalize (tprod A B), bcirc_tprod, hmap_mul,
    ← bcirc_dft_diagonalize A, ← bcirc_dft_diagonalize B]
  simp only [Matrix.mul_assoc]
  congr 1; congr 1
  rw [← Matrix.mul_assoc (unnormDftInv n₃ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)),
    ← Matrix.mul_kronecker_mul, unnormDftInv_mul_self, Matrix.mul_one,
    Matrix.one_kronecker_one, Matrix.one_mul]

/-- Slice-by-slice Fourier product formula (`\label{alg:1}`):
`fft(A * B)^{(k)} = fft(A)^{(k)} * fft(B)^{(k)}` for every `k : Fin n₃` (`n₃ ≠ 0`). -/
theorem tensorDFT_tprod_slice [NeZero n₃]
    (A : Tensor3 n₁ n n₃ ℝ) (B : Tensor3 n n₂ n₃ ℝ) (k : Fin n₃) :
    tensorDFT (tprod A B) k = tensorDFT A k * tensorDFT B k := by
  ext i j
  have h := congrFun (congrFun (bdiag_tensorDFT_tprod A B) (k, i)) (k, j)
  rw [bdiag_mul_bdiag] at h
  simpa only [bdiag_apply, ↓reduceIte] using h

/-- Equivalence `D = A * B ↔ bdiag(D̂) = bdiag(Â) * bdiag(B̂)` (`\label{sec 2}`). -/
theorem tprod_eq_iff_bdiag_dft [NeZero n₃]
    (A : Tensor3 n₁ n n₃ ℝ) (B : Tensor3 n n₂ n₃ ℝ) (D : Tensor3 n₁ n₂ n₃ ℝ) :
    D = tprod A B ↔ bdiag (tensorDFT D) = bdiag (tensorDFT A) * bdiag (tensorDFT B) := by
  rw [← bdiag_tensorDFT_tprod]
  refine ⟨fun h ↦ by subst h; rfl, fun h ↦ ?_⟩
  have hidft : tensorIDFT (tensorDFT D) = tensorIDFT (tensorDFT (tprod A B)) := by
    ext r i j
    simp only [tensorIDFT_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrFun (congrFun h (k, i)) (k, j)
    simp only [bdiag_apply, ↓reduceIte] at hk
    rw [hk]
  rw [tensorIDFT_tensorDFT, tensorIDFT_tensorDFT] at hidft
  ext r i j
  exact Complex.ofReal_injective (congrFun (congrFun (congrFun hidft r) i) j)

/-- Conjugate-symmetry half-spectrum identity (`\label{alg:1}`):
`fft(A * B)^{(-k)} = conj(fft(A)^{(k)} * fft(B)^{(k)})`. -/
theorem alg1_half_spectrum [NeZero n₃]
    (A : Tensor3 n₁ n n₃ ℝ) (B : Tensor3 n n₂ n₃ ℝ) (k : Fin n₃) :
    tensorDFT (tprod A B) (-k) = (tensorDFT A k * tensorDFT B k).map star := by
  rw [← (tensorDFT_conj_symm (tprod A B)).2 k, tensorDFT_tprod_slice]

end TProduct

/-! ### 2. Conjugate Transpose, Identity, F-Diagonal, and Orthogonal Tensors -/

section TensorAlgebraicStructures

variable {n₁ n₂ n₃ l : ℕ}

/-- Conjugate transpose `A^* ∈ ℂ^{n₂ × n₁ × n₃}` of a complex third-order tensor (`\label{sec 2}`):
`(A^*)^{(0)} = (A^{(0)})ᴴ` and `(A^*)^{(k)} = (A^{(-k)})ᴴ`. -/
def tensorConjTranspose (A : Tensor3 n₁ n₂ n₃ ℂ) : Tensor3 n₂ n₁ n₃ ℂ :=
  fun k ↦ (A (-k))ᴴ

/-- Real transpose `Aᵀ ∈ ℝ^{n₂ × n₁ × n₃}` of a real third-order tensor (`\label{sec 2}`). -/
def tensorTranspose (A : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₂ n₁ n₃ ℝ :=
  fun k ↦ (A (-k))ᵀ

@[simp, grind =]
theorem tensorConjTranspose_apply (A : Tensor3 n₁ n₂ n₃ ℂ) (k : Fin n₃)
    (i : Fin n₂) (j : Fin n₁) :
    tensorConjTranspose A k i j = star (A (-k) j i) := rfl

@[simp, grind =]
theorem tensorTranspose_apply (A : Tensor3 n₁ n₂ n₃ ℝ) (k : Fin n₃)
    (i : Fin n₂) (j : Fin n₁) :
    tensorTranspose A k i j = A (-k) j i := rfl

@[simp, grind =]
theorem tensorTranspose_tensorTranspose (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorTranspose (tensorTranspose A) = A := by
  ext k i j
  simp only [tensorTranspose_apply, neg_neg]

/-- `bcirc(A^*) = (bcirc(A))ᴴ`. -/
theorem bcirc_tensorConjTranspose (A : Tensor3 n₁ n₂ n₃ ℂ) :
    bcirc (tensorConjTranspose A) = (bcirc A)ᴴ := by
  rw [bcirc_def, bcirc_def]
  unfold tensorConjTranspose
  rw [Matrix.conjTranspose_blockCirculant]

/-- `bcirc(Aᵀ) = (bcirc(A))ᵀ`. -/
theorem bcirc_tensorTranspose (A : Tensor3 n₁ n₂ n₃ ℝ) :
    bcirc (tensorTranspose A) = (bcirc A)ᵀ := by
  rw [bcirc_def, bcirc_def]
  unfold tensorTranspose
  rw [Matrix.transpose_blockCirculant]

/-- `(A * B)ᵀ = Bᵀ * Aᵀ` for real tensors. -/
theorem tensorTranspose_tprod {n : ℕ} [NeZero n₃]
    (A : Tensor3 n₁ n n₃ ℝ) (B : Tensor3 n n₂ n₃ ℝ) :
    tensorTranspose (tprod A B) = tprod (tensorTranspose B) (tensorTranspose A) := by
  ext k i j
  simp only [tensorTranspose_apply, tprod_slice_eq, Matrix.sum_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.addLeft k)
    (fun d ↦ ∑ x : Fin n, A (-k - d) j x * B d x i)
    (fun s ↦ ∑ x : Fin n, B (-(k - s)) x i * A (-s) j x) fun d ↦ ?_
  simp only [Equiv.coe_addLeft, sub_add_cancel_left, neg_neg, neg_add_rev]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_comm, sub_eq_add_neg, add_comm (-k) (-d)]

/-- Fourier slice property of real tensor transpose: `fft(Aᵀ)^{(k)} = (fft(A)^{(k)})ᴴ`. -/
theorem tensorDFT_tensorTranspose [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) (k : Fin n₃) :
    tensorDFT (tensorTranspose A) k = (tensorDFT A k)ᴴ := by
  ext j i
  simp only [tensorDFT_apply, tensorTranspose_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, map_sum, map_mul, Complex.conj_ofReal]
  refine Fintype.sum_equiv (Equiv.neg (Fin n₃))
    (fun r ↦ unnormDftMatrix n₃ k r * (A (-r) i j : ℂ))
    (fun s ↦ starRingEnd ℂ (unnormDftMatrix n₃ k s) * (A s i j : ℂ)) fun r ↦ ?_
  simp only [Equiv.neg_apply]
  have hconj : starRingEnd ℂ (unnormDftMatrix n₃ k (-r)) = unnormDftMatrix n₃ k r := by
    have h1 := congrArg (starRingEnd ℂ) (star_unnormDftMatrix_apply_symm k r)
    simpa only [starRingEnd_self_apply] using h1.symm
  rw [← hconj]
where
  star_unnormDftMatrix_apply_symm (a b : Fin n₃) :
      starRingEnd ℂ (unnormDftMatrix n₃ a b) = unnormDftMatrix n₃ a (-b) := by
    rw [unnormDftMatrix_apply, unnormDftMatrix_apply, ← Complex.exp_conj]
    have hnne : (n₃ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n₃)
    by_cases hb0 : (b : ℕ) = 0
    · have hb : b = 0 := Fin.ext hb0
      subst hb; simp
    · have hneg : ((-b : Fin n₃) : ℕ) = n₃ - (b : ℕ) := by
        rw [Fin.val_neg' b, Nat.mod_eq_of_lt (by omega)]
      rw [hneg, Nat.cast_sub b.isLt.le]
      have hdiff : starRingEnd ℂ (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (n₃ : ℂ)) =
          -2 * Real.pi * Complex.I * (a : ℂ) * ((n₃ : ℂ) - (b : ℂ)) / (n₃ : ℂ) +
          (((a : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.conj_natCast]
        push_cast
        field_simp [hnne]
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Identity tensor `I ∈ 𝕜^{l × l × n₃}` (`\label{sec 2}`): first frontal slice is `1`, others `0`.
-/
def tensorEye (l n₃ : ℕ) [NeZero n₃] (𝕜 : Type*) [Zero 𝕜] [One 𝕜] : Tensor3 l l n₃ 𝕜 :=
  fun k ↦ if k = 0 then 1 else 0

@[simp, grind =]
theorem tensorEye_apply_zero (l n₃ : ℕ) [NeZero n₃] (𝕜 : Type*) [Zero 𝕜] [One 𝕜] :
    tensorEye l n₃ 𝕜 0 = 1 := by
  simp [tensorEye]

@[simp, grind =]
theorem tensorEye_apply_of_ne (l n₃ : ℕ) [NeZero n₃] (𝕜 : Type*) [Zero 𝕜] [One 𝕜]
    {k : Fin n₃} (hk : k ≠ 0) :
    tensorEye l n₃ 𝕜 k = 0 := by
  simp [tensorEye, hk]

/-- `bcirc(I) = 1` for `n₃ ≠ 0`. -/
theorem bcirc_tensorEye (l n₃ : ℕ) [NeZero n₃] (𝕜 : Type*) [Zero 𝕜] [One 𝕜] :
    bcirc (tensorEye l n₃ 𝕜) = 1 := by
  have heq : tensorEye l n₃ 𝕜 = Pi.single (0 : Fin n₃) (1 : Matrix (Fin l) (Fin l) 𝕜) := by
    ext k i j
    by_cases hk : k = 0
    · rw [hk]; simp [tensorEye]
    · simp [tensorEye, hk]
  rw [bcirc_def, heq, Matrix.blockCirculant_one]

/-- Right identity `A * I = A` for `n₃ ≠ 0`. -/
theorem tprod_tensorEye [NeZero n₃] {𝕜 : Type*} [Semiring 𝕜] (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    tprod A (tensorEye n₂ n₃ 𝕜) = A := by
  ext k i j
  rw [tprod_slice_eq, Finset.sum_eq_single 0]
  · simp [tensorEye_apply_zero]
  · intro d _ hd
    simp [tensorEye_apply_of_ne _ _ _ hd]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

/-- Left identity `I * A = A` for `n₃ ≠ 0`. -/
theorem tensorEye_tprod [NeZero n₃] {𝕜 : Type*} [Semiring 𝕜] (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    tprod (tensorEye n₁ n₃ 𝕜) A = A := by
  ext k i j
  rw [tprod_slice_eq, Finset.sum_eq_single k]
  · simp [tensorEye_apply_zero]
  · intro d _ hd
    have hkd : k - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
    simp [tensorEye_apply_of_ne _ _ _ hkd]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Fourier slices of `tensorEye l n₃ ℝ` are all equal to `1`. -/
theorem tensorDFT_tensorEye (l n₃ : ℕ) [NeZero n₃] (k : Fin n₃) :
    tensorDFT (tensorEye l n₃ ℝ) k = 1 := by
  ext i j
  simp only [tensorDFT_apply]
  rw [Finset.sum_eq_single 0]
  · simp [tensorEye_apply_zero, unnormDftMatrix_apply, Matrix.one_apply,
      apply_ite (Complex.ofReal : ℝ → ℂ)]
  · intro r _ hr
    simp [tensorEye_apply_of_ne _ _ _ hr]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

/-- F-diagonal predicate (`\label{sec 2}`): each frontal slice has zero off-diagonal entries. -/
def IsFDiagonal {𝕜 : Type*} [Zero 𝕜] (S : Tensor3 n₁ n₂ n₃ 𝕜) : Prop :=
  ∀ (k : Fin n₃) (i : Fin n₁) (j : Fin n₂), (i : ℕ) ≠ (j : ℕ) → S k i j = 0

/-- Orthogonal tensor predicate (`\label{sec 2}`): `Q * Qᵀ = I` and `Qᵀ * Q = I`. -/
def IsOrthogonalTensor [NeZero n₃] (Q : Tensor3 l l n₃ ℝ) : Prop :=
  tprod Q (tensorTranspose Q) = tensorEye l n₃ ℝ ∧
    tprod (tensorTranspose Q) Q = tensorEye l n₃ ℝ

/-- A real tensor `Q` (`n₃ ≠ 0`) is orthogonal iff every Fourier frontal slice `Q̂^{(k)}` is
unitary (`Q̂^{(k)} * (Q̂^{(k)})ᴴ = 1` and `(Q̂^{(k)})ᴴ * Q̂^{(k)} = 1`). -/
theorem isOrthogonalTensor_iff_dft_unitary [NeZero n₃] (Q : Tensor3 l l n₃ ℝ) :
    IsOrthogonalTensor Q ↔
      ∀ k : Fin n₃,
        tensorDFT Q k * (tensorDFT Q k)ᴴ = 1 ∧ (tensorDFT Q k)ᴴ * tensorDFT Q k = 1 := by
  constructor
  · rintro ⟨h1, h2⟩ k
    refine ⟨?_, ?_⟩
    · have hk := congrArg (fun X ↦ tensorDFT X k) h1
      rwa [tensorDFT_tprod_slice, tensorDFT_tensorTranspose, tensorDFT_tensorEye] at hk
    · have hk := congrArg (fun X ↦ tensorDFT X k) h2
      rwa [tensorDFT_tprod_slice, tensorDFT_tensorTranspose, tensorDFT_tensorEye] at hk
  · intro hunit
    refine ⟨?_, ?_⟩
    · symm
      rw [tprod_eq_iff_bdiag_dft]
      ext ⟨k, i⟩ ⟨s, j⟩
      rw [bdiag_mul_bdiag]
      simp only [bdiag_apply, tensorDFT_tensorEye, tensorDFT_tensorTranspose, (hunit k).1]
    · symm
      rw [tprod_eq_iff_bdiag_dft]
      ext ⟨k, i⟩ ⟨s, j⟩
      rw [bdiag_mul_bdiag]
      simp only [bdiag_apply, tensorDFT_tensorEye, tensorDFT_tensorTranspose, (hunit k).2]

end TensorAlgebraicStructures

/-! ### 3. Tensor Singular Value Decomposition (Theorem 1) -/

section TensorSVD

/-- Auxiliary matrix SVD over any `[RCLike 𝕜]` derived from
`LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp`. -/
private lemma exists_matrix_svd {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (M : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (U : Matrix (Fin m) (Fin m) 𝕜) (V : Matrix (Fin n) (Fin n) 𝕜) (σ : Fin (min m n) → ℝ),
      (∀ i, 0 ≤ σ i) ∧
      Antitone σ ∧
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      M = U * (Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if h : (i : ℕ) = (j : ℕ) then (σ ⟨i, lt_min i.2 (h ▸ j.2)⟩ : 𝕜) else 0) * Vᴴ := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let f := EuclideanSpace.basisFun (Fin m) 𝕜
  let T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m) :=
    Matrix.toLin e.toBasis f.toBasis M
  obtain ⟨Uiso, Viso, hT⟩ := T.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let U : Matrix (Fin m) (Fin m) 𝕜 :=
    LinearMap.toMatrix f.toBasis f.toBasis (Uiso : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] _)
  let V : Matrix (Fin n) (Fin n) 𝕜 :=
    LinearMap.toMatrix e.toBasis e.toBasis (Viso.symm : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] _)
  let σ : Fin (min m n) → ℝ := fun k ↦ T.singularValues k.1
  have hU_unit : Uᴴ * U = 1 := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply, Matrix.one_apply, eq_comm, RCLike.star_def,
      inner_conj_symm]
    rw [f.sum_inner_mul_inner]
    erw [LinearIsometryEquiv.inner_map_map]
    exact (orthonormal_iff_ite.mp f.orthonormal i j).symm
  have hU_unit' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_unit
  have hV_unit : Vᴴ * V = 1 := by
    ext i j
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply, Matrix.one_apply, eq_comm, RCLike.star_def,
      inner_conj_symm]
    rw [e.sum_inner_mul_inner]
    erw [LinearIsometryEquiv.inner_map_map]
    exact (orthonormal_iff_ite.mp e.orthonormal i j).symm
  have hV_unit' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV_unit
  have hVh : Vᴴ =
      LinearMap.toMatrix e.toBasis e.toBasis (Viso : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] _) := by
    ext i j
    simp only [V, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply, RCLike.star_def, inner_conj_symm]
    rw [← LinearIsometryEquiv.inner_map_map Viso]
    congr 1
    exact Viso.apply_symm_apply (e i)
  let D : Matrix (Fin m) (Fin n) 𝕜 := Matrix.of fun (i : Fin m) (j : Fin n) ↦
    if h : (i : ℕ) = (j : ℕ) then (σ ⟨i, lt_min i.2 (h ▸ j.2)⟩ : 𝕜) else 0
  have hD_eq : D = Matrix.of fun (j : Fin m) (i : Fin n) ↦
      if (j : ℕ) = i then (T.singularValues i : 𝕜) else 0 := by
    ext j i
    simp only [D, σ, Matrix.of_apply]
    split_ifs with h
    · simp [h]
    · rfl
  have hσ_anti : Antitone σ := fun i j hij ↦
    (sq_le_sq₀ (T.singularValues_nonneg j.1) (T.singularValues_nonneg i.1)).mp
      (T.sq_singularValues_antitone hij)
  refine ⟨U, V, σ, fun k ↦ T.singularValues_nonneg k.1, hσ_anti,
    hU_unit', hU_unit, hV_unit', hV_unit, ?_⟩
  have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hT
  rw [LinearMap.toMatrix_toLin, LinearMap.toMatrix_comp _ f.toBasis,
    LinearMap.toMatrix_comp _ e.toBasis, LinearMap.toMatrix_toLin, ← hD_eq, ← hVh,
    ← Matrix.mul_assoc] at hmat
  exact hmat

private structure SliceSVDData (n₁ n₂ : ℕ) where
  U : Matrix (Fin n₁) (Fin n₁) ℂ
  S : Matrix (Fin n₁) (Fin n₂) ℂ
  V : Matrix (Fin n₂) (Fin n₂) ℂ
  hU1 : U * Uᴴ = 1
  hU2 : Uᴴ * U = 1
  hV1 : V * Vᴴ = 1
  hV2 : Vᴴ * V = 1
  hdiag : ∀ (i : Fin n₁) (j : Fin n₂), (i : ℕ) ≠ (j : ℕ) → S i j = 0
  hnonneg : ∀ d : Fin (min n₁ n₂),
    let i : Fin n₁ := ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
    let j : Fin n₂ := ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩
    0 ≤ (S i j).re ∧ (S i j).im = 0
  hanti : Antitone fun d : Fin (min n₁ n₂) ↦
    (S ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
      ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).re

private lemma exists_slice_svd_of_real {n₁ n₂ : ℕ} (Mr : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ∃ d : SliceSVDData n₁ n₂,
      Mr.map Complex.ofReal = d.U * d.S * d.Vᴴ ∧
      d.U.map star = d.U ∧ d.S.map star = d.S ∧ d.V.map star = d.V := by
  obtain ⟨Ur, Vr, σ, hσ, hanti, hU1r, hU2r, hV1r, hV2r, hMr⟩ := exists_matrix_svd Mr
  let U : Matrix (Fin n₁) (Fin n₁) ℂ := Ur.map Complex.ofReal
  let V : Matrix (Fin n₂) (Fin n₂) ℂ := Vr.map Complex.ofReal
  let S : Matrix (Fin n₁) (Fin n₂) ℂ := Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
    if h : (i : ℕ) = (j : ℕ) then ((σ ⟨i, lt_min i.2 (h ▸ j.2)⟩ : ℝ) : ℂ) else 0
  have hU1 : U * Uᴴ = 1 := by
    ext i j
    have h1 := congrFun (congrFun hU1r i) j
    simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      apply_ite (Complex.ofReal : ℝ → ℂ)] using congrArg Complex.ofReal h1
  have hV1 : V * Vᴴ = 1 := by
    ext i j
    have h1 := congrFun (congrFun hV1r i) j
    simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      apply_ite (Complex.ofReal : ℝ → ℂ)] using congrArg Complex.ofReal h1
  refine ⟨⟨U, S, V, hU1, mul_eq_one_comm.mp hU1, hV1, mul_eq_one_comm.mp hV1,
    fun i j hij ↦ by dsimp [S]; split_ifs with h; { exact absurd h hij }; { rfl },
    fun d ↦ by simp [S, hσ d],
    fun a b hab ↦ by simpa [S] using hanti hab⟩, ?_, ?_, ?_, ?_⟩
  · have hfact := congrArg (Matrix.map · Complex.ofReal) hMr
    convert hfact using 1
    ext i j
    simp [U, S, V, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_dite Complex.ofReal]
  · ext i j; simp [U]
  · ext i j; dsimp [S]; split_ifs <;> simp
  · ext i j; simp [V]

private lemma exists_slice_svd_of_complex {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℂ) :
    ∃ d : SliceSVDData n₁ n₂, M = d.U * d.S * d.Vᴴ := by
  obtain ⟨U, V, σ, hσ, hanti, hU1, hU2, hV1, hV2, hM⟩ := exists_matrix_svd M
  let S : Matrix (Fin n₁) (Fin n₂) ℂ := Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
    if h : (i : ℕ) = (j : ℕ) then ((σ ⟨i, lt_min i.2 (h ▸ j.2)⟩ : ℝ) : ℂ) else 0
  exact ⟨⟨U, S, V, hU1, hU2, hV1, hV2,
    fun i j hij ↦ by dsimp [S]; split_ifs with h; { exact absurd h hij }; { rfl },
    fun d ↦ by simp [S, hσ d],
    fun a b hab ↦ by simpa [S] using hanti hab⟩, hM⟩

/-- **Theorem 1 (Tensor Singular Value Decomposition, `\label{sec 2}`)**:
Every real third-order tensor `A ∈ ℝ^{n₁ × n₂ × n₃}` (`n₃ ≠ 0`) admits a T-SVD
`A = U * S * Vᵀ` with real orthogonal tensors `U ∈ ℝ^{n₁ × n₁ × n₃}`, `V ∈ ℝ^{n₂ × n₂ × n₃}`
and a real f-diagonal tensor `S ∈ ℝ^{n₁ × n₂ × n₃}` whose Fourier diagonal entries are real,
nonnegative, and antitone. -/
theorem exists_tsvd {n₁ n₂ n₃ : ℕ} [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    ∃ (U : Tensor3 n₁ n₁ n₃ ℝ) (S : Tensor3 n₁ n₂ n₃ ℝ) (V : Tensor3 n₂ n₂ n₃ ℝ),
      IsOrthogonalTensor U ∧ IsOrthogonalTensor V ∧ IsFDiagonal S ∧
      (∀ (k : Fin n₃) (d : Fin (min n₁ n₂)),
        let i : Fin n₁ := ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        let j : Fin n₂ := ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩
        0 ≤ (tensorDFT S k i j).re ∧ (tensorDFT S k i j).im = 0) ∧
      (∀ k : Fin n₃, Antitone fun d : Fin (min n₁ n₂) ↦
        (tensorDFT S k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
          ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).re) ∧
      A = tprod (tprod U S) (tensorTranspose V) := by
  classical
  have hsymA := tensorDFT_conj_symm A
  let sliceData (k : Fin n₃) : { d : SliceSVDData n₁ n₂ // tensorDFT A k = d.U * d.S * d.Vᴴ } :=
    if hk_self : k = -k then
      let Mr : Matrix (Fin n₁) (Fin n₂) ℝ := (tensorDFT A k).map Complex.re
      have hMr_eq : Mr.map Complex.ofReal = tensorDFT A k := by
        ext i j
        have hconj := congrFun (congrFun (hsymA.2 k) i) j
        rw [← hk_self] at hconj
        have him : (tensorDFT A k i j).im = 0 := by
          have him' := congrArg Complex.im hconj
          simp only [Matrix.map_apply, RCLike.star_def, Complex.conj_im] at him'
          linarith
        exact Complex.ext rfl him.symm
      let hex := exists_slice_svd_of_real Mr
      ⟨Classical.choose hex, hMr_eq.symm.trans (Classical.choose_spec hex).1⟩
    else
      let hex := exists_slice_svd_of_complex (tensorDFT A k)
      ⟨Classical.choose hex, Classical.choose_spec hex⟩
  have hself_conj (k : Fin n₃) (hself : k = -k) :
      ((sliceData k).1.U.map star = (sliceData k).1.U) ∧
      ((sliceData k).1.S.map star = (sliceData k).1.S) ∧
      ((sliceData k).1.V.map star = (sliceData k).1.V) := by
    dsimp only [sliceData]
    split_ifs
    exact (Classical.choose_spec (exists_slice_svd_of_real ((tensorDFT A k).map Complex.re))).2
  let UHat : Tensor3 n₁ n₁ n₃ ℂ := fun k ↦
    if (k : ℕ) ≤ ((-k : Fin n₃) : ℕ) then (sliceData k).1.U else ((sliceData (-k)).1.U).map star
  let SHat : Tensor3 n₁ n₂ n₃ ℂ := fun k ↦
    if (k : ℕ) ≤ ((-k : Fin n₃) : ℕ) then (sliceData k).1.S else ((sliceData (-k)).1.S).map star
  let VHat : Tensor3 n₂ n₂ n₃ ℂ := fun k ↦
    if (k : ℕ) ≤ ((-k : Fin n₃) : ℕ) then (sliceData k).1.V else ((sliceData (-k)).1.V).map star
  have hsym_U (k : Fin n₃) : (UHat k).map star = UHat (-k) := by
    by_cases hself : k = -k
    · have hk_le : (k : ℕ) ≤ ((-k : Fin n₃) : ℕ) := by rw [← hself]
      have hmink_le : ((-k : Fin n₃) : ℕ) ≤ ((-(-k : Fin n₃) : Fin n₃) : ℕ) := by
        rw [neg_neg, ← hself]
      simp only [UHat]
      split_ifs
      rw [← hself]
      exact (hself_conj k hself).1
    · rcases lt_or_gt_of_ne (fun hval : (k : ℕ) = ((-k : Fin n₃) : ℕ) ↦ hself (Fin.ext hval)) with
        hlt | hgt
      · have h1 : (k : ℕ) ≤ ((-k : Fin n₃) : ℕ) := hlt.le
        have h2 : ¬ ((-k : Fin n₃) : ℕ) ≤ ((-(-k : Fin n₃) : Fin n₃) : ℕ) := by
          rw [neg_neg]; omega
        simp only [UHat]
        split_ifs
        rw [neg_neg]
      · have h1 : ¬ (k : ℕ) ≤ ((-k : Fin n₃) : ℕ) := by omega
        have h2 : ((-k : Fin n₃) : ℕ) ≤ ((-(-k : Fin n₃) : Fin n₃) : ℕ) := by
          rw [neg_neg]; omega
        simp only [UHat]
        split_ifs
        ext i j; simp
  have hsym_S (k : Fin n₃) : (SHat k).map star = SHat (-k) := by
    by_cases hself : k = -k
    · have hk_le : (k : ℕ) ≤ ((-k : Fin n₃) : ℕ) := by rw [← hself]
      have hmink_le : ((-k : Fin n₃) : ℕ) ≤ ((-(-k : Fin n₃) : Fin n₃) : ℕ) := by
        rw [neg_neg, ← hself]
      simp only [SHat]
      split_ifs
      rw [← hself]
      exact (hself_conj k hself).2.1
    · rcases lt_or_gt_of_ne (fun hval : (k : ℕ) = ((-k : Fin n₃) : ℕ) ↦ hself (Fin.ext hval)) with
        hlt | hgt
      · have h1 : (k : ℕ) ≤ ((-k : Fin n₃) : ℕ) := hlt.le
        have h2 : ¬ ((-k : Fin n₃) : ℕ) ≤ ((-(-k : Fin n₃) : Fin n₃) : ℕ) := by
          rw [neg_neg]; omega
        simp only [SHat]
        split_ifs
        rw [neg_neg]
      · have h1 : ¬ (k : ℕ) ≤ ((-k : Fin n₃) : ℕ) := by omega
        have h2 : ((-k : Fin n₃) : ℕ) ≤ ((-(-k : Fin n₃) : Fin n₃) : ℕ) := by
          rw [neg_neg]; omega
        simp only [SHat]
        split_ifs
        ext i j; simp
  have hsym_V (k : Fin n₃) : (VHat k).map star = VHat (-k) := by
    by_cases hself : k = -k
    · have hk_le : (k : ℕ) ≤ ((-k : Fin n₃) : ℕ) := by rw [← hself]
      have hmink_le : ((-k : Fin n₃) : ℕ) ≤ ((-(-k : Fin n₃) : Fin n₃) : ℕ) := by
        rw [neg_neg, ← hself]
      simp only [VHat]
      split_ifs
      rw [← hself]
      exact (hself_conj k hself).2.2
    · rcases lt_or_gt_of_ne (fun hval : (k : ℕ) = ((-k : Fin n₃) : ℕ) ↦ hself (Fin.ext hval)) with
        hlt | hgt
      · have h1 : (k : ℕ) ≤ ((-k : Fin n₃) : ℕ) := hlt.le
        have h2 : ¬ ((-k : Fin n₃) : ℕ) ≤ ((-(-k : Fin n₃) : Fin n₃) : ℕ) := by
          rw [neg_neg]; omega
        simp only [VHat]
        split_ifs
        rw [neg_neg]
      · have h1 : ¬ (k : ℕ) ≤ ((-k : Fin n₃) : ℕ) := by omega
        have h2 : ((-k : Fin n₃) : ℕ) ≤ ((-(-k : Fin n₃) : Fin n₃) : ℕ) := by
          rw [neg_neg]; omega
        simp only [VHat]
        split_ifs
        ext i j; simp
  have hreconstruct {p q : ℕ} (XHat : Tensor3 p q n₃ ℂ)
      (hsymX : ∀ k : Fin n₃, (XHat k).map star = XHat (-k)) :
      ∃ X : Tensor3 p q n₃ ℝ, tensorDFT X = XHat := by
    let tube (i : Fin p) (j : Fin q) :=
      exists_real_circulant_of_conj_symm (fun k ↦ XHat k i j) fun k ↦
        congrFun (congrFun (hsymX k) i) j
    refine ⟨fun r ↦ Matrix.of fun i j ↦ Classical.choose (tube i j) r, ?_⟩
    ext k i j
    rw [tensorDFT_apply]
    exact congrFun (Classical.choose_spec (tube i j)).1 k
  obtain ⟨U, hU_dft⟩ := hreconstruct UHat hsym_U
  obtain ⟨S, hS_dft⟩ := hreconstruct SHat hsym_S
  obtain ⟨V, hV_dft⟩ := hreconstruct VHat hsym_V
  refine ⟨U, S, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOrthogonalTensor_iff_dft_unitary, hU_dft]
    intro k
    simp only [UHat]
    split_ifs with hk
    · exact ⟨(sliceData k).1.hU1, (sliceData k).1.hU2⟩
    · refine ⟨?_, ?_⟩
      · ext i j
        have h1 := congrFun (congrFun (sliceData (-k)).1.hU1 i) j
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrArg star h1
      · ext i j
        have h2 := congrFun (congrFun (sliceData (-k)).1.hU2 i) j
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrArg star h2
  · rw [isOrthogonalTensor_iff_dft_unitary, hV_dft]
    intro k
    simp only [VHat]
    split_ifs with hk
    · exact ⟨(sliceData k).1.hV1, (sliceData k).1.hV2⟩
    · refine ⟨?_, ?_⟩
      · ext i j
        have h1 := congrFun (congrFun (sliceData (-k)).1.hV1 i) j
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrArg star h1
      · ext i j
        have h2 := congrFun (congrFun (sliceData (-k)).1.hV2 i) j
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrArg star h2
  · intro r i j hij
    have hidft : tensorIDFT (tensorDFT S) r i j = 0 := by
      simp only [tensorIDFT_apply, hS_dft]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hzero : SHat k i j = 0 := by
        simp only [SHat]
        split_ifs with hk
        · exact (sliceData k).1.hdiag i j hij
        · rw [Matrix.map_apply, (sliceData (-k)).1.hdiag i j hij, star_zero]
      rw [hzero, mul_zero]
    rw [tensorIDFT_tensorDFT] at hidft
    exact Complex.ofReal_eq_zero.mp hidft
  · intro k d i j
    rw [hS_dft]
    simp only [SHat]
    split_ifs with hk
    · exact (sliceData k).1.hnonneg d
    · have hd := (sliceData (-k)).1.hnonneg d
      simp only [Matrix.map_apply, RCLike.star_def, Complex.conj_re, Complex.conj_im]
      exact ⟨hd.1, neg_eq_zero.mpr hd.2⟩
  · intro k a b hab
    rw [hS_dft]
    simp only [SHat]
    split_ifs with hk
    · exact (sliceData k).1.hanti hab
    · simp only [Matrix.map_apply, RCLike.star_def, Complex.conj_re]
      exact (sliceData (-k)).1.hanti hab
  · rw [tprod_eq_iff_bdiag_dft]
    ext ⟨k, i⟩ ⟨s, j⟩
    simp only [bdiag_apply]
    split_ifs with hks
    · subst hks
      rw [bdiag_mul_bdiag, bdiag_apply]
      simp only [↓reduceIte, tensorDFT_tprod_slice, tensorDFT_tensorTranspose,
        hU_dft, hS_dft, hV_dft]
      dsimp only [UHat, SHat, VHat]
      split_ifs with hk
      · exact congrFun (congrFun (sliceData k).2 i) j
      · have hmap_star3 (X : Matrix (Fin n₁) (Fin n₁) ℂ) (Y : Matrix (Fin n₁) (Fin n₂) ℂ)
            (Z : Matrix (Fin n₂) (Fin n₂) ℂ) :
            (X * Y * Zᴴ).map star = X.map star * Y.map star * (Z.map star)ᴴ := by
          ext a b
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Finset.sum_mul]
        have hprod := congrArg (Matrix.map · star) (sliceData (-k)).2
        rw [hmap_star3] at hprod
        have h0 := congrFun (congrFun hprod i) j
        conv_lhs at h0 => rw [← (hsymA.2 k)]
        simpa only [Matrix.map_apply, star_star] using h0
    · rw [bdiag_mul_bdiag, bdiag_apply]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hks).symm

end TensorSVD

/-! ### 4. Tubal Rank (Definition 2) and Average Rank (Definition 3) -/

section TensorRanks

variable {n₁ n₂ n₃ : ℕ}

/-- **Definition 2 (Tensor tubal rank, `\label{sec 2}`)**:
number of nonzero singular tubes, equal to `max_k rank(Â^{(k)})`. -/
noncomputable def tubalRank [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) : ℕ :=
  Finset.univ.sup fun k : Fin n₃ ↦ (tensorDFT A k).rank

/-- **Definition 3 (Tensor average rank, `\label{sec 2}`)**:
`rank_a(A) = n₃⁻¹ rank(bcirc(A))`. -/
noncomputable def averageRank (A : Tensor3 n₁ n₂ n₃ ℝ) : ℝ :=
  ((bcirc A).rank : ℝ) / (n₃ : ℝ)

/-- Every Fourier slice has rank at most `tubalRank A`. -/
theorem rank_tensorDFT_le_tubalRank [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) (k : Fin n₃) :
    (tensorDFT A k).rank ≤ tubalRank A :=
  Finset.le_sup (f := fun k : Fin n₃ ↦ (tensorDFT A k).rank) (Finset.mem_univ k)

/-- `tubalRank A ≤ min n₁ n₂`. -/
theorem tubalRank_le_min [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tubalRank A ≤ min n₁ n₂ := by
  refine Finset.sup_le fun k _ ↦ ?_
  exact le_min (by simpa using (tensorDFT A k).rank_le_card_height)
    (by simpa using (tensorDFT A k).rank_le_card_width)

/-- Rank of a block-diagonal matrix equals the sum of ranks of its diagonal blocks. -/
private lemma rank_bdiag (X : Tensor3 n₁ n₂ n₃ ℂ) :
    (bdiag X).rank = ∑ k : Fin n₃, (X k).rank := by
  let lin : (Fin n₃ × Fin n₂ → ℂ) →ₗ[ℂ] (Fin n₃ × Fin n₁ → ℂ) := (bdiag X).mulVecLin
  let singleProd (k : Fin n₃) : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₃ × Fin n₁ → ℂ) :=
    { toFun := fun u p ↦ if p.1 = k then u p.2 else 0
      map_add' := fun u v ↦ by ext p; dsimp; split_ifs <;> simp
      map_smul' := fun c u ↦ by ext p; dsimp; split_ifs <;> simp }
  have hsingle_inj (k : Fin n₃) : Function.Injective (singleProd k) := by
    intro u v h
    ext i
    simpa [singleProd] using congrFun h (k, i)
  have hrange : LinearMap.range lin =
      ⨆ k : Fin n₃, Submodule.map (singleProd k) (LinearMap.range (X k).mulVecLin) := by
    apply le_antisymm
    · rintro y ⟨v, rfl⟩
      have hdecomp : (bdiag X).mulVec v =
          ∑ k : Fin n₃, singleProd k ((X k).mulVec fun j ↦ v (k, j)) := by
        ext ⟨k, i⟩
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, bdiag_apply, ite_mul,
          zero_mul, Finset.sum_apply, singleProd, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single k]
        · simp
        · intro s _ hs; simp [Ne.symm hs]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      change (bdiag X).mulVec v ∈ _
      rw [hdecomp]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.mem_iSup_of_mem k (Submodule.mem_map_of_mem ⟨_, rfl⟩)
    · refine iSup_le fun k ↦ Submodule.map_le_iff_le_comap.mpr ?_
      rintro w ⟨u, rfl⟩
      refine ⟨fun p ↦ if p.1 = k then u p.2 else 0, ?_⟩
      ext ⟨s, i⟩
      simp only [lin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        bdiag_apply, singleProd, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hsk : s = k
      · subst hsk
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single s]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      · simp only [hsk, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hr : r = k <;> simp [hr, hsk]
  have hindep : iSupIndep fun k : Fin n₃ ↦
      Submodule.map (singleProd k) (LinearMap.range (X k).mulVecLin) := by
    refine iSupIndep_def.mpr fun k ↦ ?_
    rw [disjoint_iff]
    ext y
    simp only [Submodule.mem_inf, Submodule.mem_bot, funext_iff]
    refine ⟨fun ⟨hy1, hy2⟩ p ↦ ?_, fun h ↦ ?_⟩
    · rcases Submodule.mem_map.mp hy1 with ⟨u, _, rfl⟩
      by_cases hpk : p.1 = k
      · have hmem : ∀ z ∈ ⨆ (j : Fin n₃), ⨆ (_ : j ≠ k),
            Submodule.map (singleProd j) (LinearMap.range (X j).mulVecLin), z p = 0 := by
          intro z hz
          induction hz using Submodule.iSup_induction' with
          | mem j w hw =>
            by_cases hjk : j = k
            · subst hjk
              rw [iSup_neg (not_not.mpr rfl), Submodule.mem_bot] at hw
              subst hw
              rfl
            · rw [iSup_pos hjk] at hw
              rcases Submodule.mem_map.mp hw with ⟨u', _, rfl⟩
              simp [singleProd, hpk, Ne.symm hjk]
          | zero => simp
          | add a b _ _ ha hb => simp [ha, hb]
        exact hmem _ hy2
      · simp [singleProd, hpk]
    · have hy0 : y = 0 := funext h
      subst hy0
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  change Module.finrank ℂ (LinearMap.range lin) = _
  rw [hrange, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (Submodule.equivMapOfInjective (singleProd k) (hsingle_inj k)
    (LinearMap.range (X k).mulVecLin)).finrank_eq.symm

/-- `(bcirc A).rank = ∑ k : Fin n₃, (tensorDFT A k).rank` for `n₃ ≠ 0`. -/
theorem rank_bcirc_eq_sum_rank_dft [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    (bcirc A).rank = ∑ k : Fin n₃, (tensorDFT A k).rank := by
  have hmap : ((bcirc A).map Complex.ofReal).rank = (bcirc A).rank := by
    let e₁ := Fintype.equivFin (Fin n₃ × Fin n₁)
    let e₂ := Fintype.equivFin (Fin n₃ × Fin n₂)
    set p := Fintype.card (Fin n₃ × Fin n₁)
    set q := Fintype.card (Fin n₃ × Fin n₂)
    let M₀ : Matrix (Fin p) (Fin q) ℝ := (bcirc A).reindex e₁ e₂
    have hreidxR : M₀.rank = (bcirc A).rank := Matrix.rank_reindex e₁ e₂ (bcirc A)
    have hreidxC : (M₀.map Complex.ofReal).rank = ((bcirc A).map Complex.ofReal).rank :=
      Matrix.rank_reindex e₁ e₂ ((bcirc A).map Complex.ofReal)
    rw [← hreidxC, ← hreidxR]
    obtain ⟨U, V, σ, _, _, hU1, _, hV1, _, hM⟩ := exists_matrix_svd M₀
    let D : Matrix (Fin p) (Fin q) ℝ := Matrix.of fun (i : Fin p) (j : Fin q) ↦
      if h : (i : ℕ) = (j : ℕ) then σ ⟨i, lt_min i.2 (h ▸ j.2)⟩ else 0
    have hUdet : IsUnit (U.map Complex.ofReal).det := by
      have hd : (U.map Complex.ofReal).det = Complex.ofReal U.det := by
        simpa using ((algebraMap ℝ ℂ).map_det U).symm
      rw [hd]
      have h1 := congrArg Matrix.det hU1
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
      simp only [star_trivial] at h1
      exact (algebraMap ℝ ℂ).isUnit_map (IsUnit.of_mul_eq_one _ h1)
    have hVdet : IsUnit (Vᴴ.map Complex.ofReal).det := by
      have hd : (Vᴴ.map Complex.ofReal).det = Complex.ofReal Vᴴ.det := by
        simpa using ((algebraMap ℝ ℂ).map_det Vᴴ).symm
      rw [hd]
      have h1 := congrArg Matrix.det hV1
      rw [Matrix.det_mul, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose,
        Matrix.det_one] at h1
      have hVunit : IsUnit Vᴴ.det := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose]
        exact IsUnit.of_mul_eq_one _ h1
      exact (algebraMap ℝ ℂ).isUnit_map hVunit
    have hUdetR : IsUnit U.det := by
      have hd := congrArg Matrix.det hU1
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, star_trivial] at hd
      exact IsUnit.of_mul_eq_one _ hd
    have hVdetR : IsUnit Vᴴ.det := by
      have hd := congrArg Matrix.det hV1
      rw [Matrix.det_mul, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose,
        Matrix.det_one] at hd
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose]
      exact IsUnit.of_mul_eq_one _ hd
    have hmapM : M₀.map Complex.ofReal =
        U.map Complex.ofReal * D.map Complex.ofReal * Vᴴ.map Complex.ofReal := by
      have hmul3 (X : Matrix (Fin p) (Fin p) ℝ) (Y : Matrix (Fin p) (Fin q) ℝ)
          (Z : Matrix (Fin q) (Fin q) ℝ) :
          (X * Y * Z).map Complex.ofReal =
            X.map Complex.ofReal * Y.map Complex.ofReal * Z.map Complex.ofReal := by
        ext i j
        simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
          Finset.sum_mul]
      have hm := congrArg (Matrix.map · Complex.ofReal) hM
      rw [hm, hmul3]
      rfl
    rw [hmapM, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hVdet,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hUdet, hM,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ hVdetR,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hUdetR]
    have hrankD (𝕜 : Type) [Field 𝕜] (f : ℝ →+* 𝕜) :
        (D.map f).rank = (Finset.univ.filter fun d : Fin (min p q) ↦ σ d ≠ 0).card := by
      rw [Matrix.rank_eq_finrank_span_cols]
      let S := Finset.univ.filter fun d : Fin (min p q) ↦ σ d ≠ 0
      let emb (d : Fin (min p q)) : Fin p := ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
      let vecs (d : Fin (min p q)) : Fin p → 𝕜 := Pi.single (emb d) 1
      have hemb_inj : Function.Injective emb := fun a b h ↦
        Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)
      have hspan : Submodule.span 𝕜 (Set.range (D.map f).col) =
          Submodule.span 𝕜 (vecs '' (S : Set (Fin (min p q)))) := by
        apply le_antisymm
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨j, rfl⟩
          by_cases hlt : j.1 < min p q
          · let d : Fin (min p q) := ⟨j.1, hlt⟩
            by_cases hσ0 : σ d = 0
            · have hcol0 : (D.map f).col j = 0 := by
                ext i
                simp only [Matrix.col_apply, Matrix.map_apply, D, Matrix.of_apply, Pi.zero_apply]
                split_ifs with h
                · have hd_eq : (⟨i.1, lt_min i.2 (h ▸ j.2)⟩ : Fin (min p q)) = d := Fin.ext h
                  rw [hd_eq, hσ0, map_zero]
                · exact map_zero f
              rw [hcol0]
              exact Submodule.zero_mem _
            · have hcol_eq : (D.map f).col j = f (σ d) • vecs d := by
                ext i
                simp only [Matrix.col_apply, Matrix.map_apply, D, Matrix.of_apply, Pi.smul_apply,
                  vecs, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
                by_cases h : (i : ℕ) = (j : ℕ)
                · have hd_eq : (⟨i.1, lt_min i.2 (h ▸ j.2)⟩ : Fin (min p q)) = d := Fin.ext h
                  have hi_eq : i = emb d := Fin.ext h
                  split_ifs; simp [hd_eq]
                · have hi_ne : i ≠ emb d := fun h' ↦ h (congrArg (Fin.val : Fin p → ℕ) h')
                  split_ifs; simp
              rw [hcol_eq]
              refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, ?_, rfl⟩)
              simp [S, hσ0]
          · have hcol0 : (D.map f).col j = 0 := by
              ext i
              simp only [Matrix.col_apply, Matrix.map_apply, D, Matrix.of_apply, Pi.zero_apply]
              split_ifs with h
              · exact absurd (lt_min i.2 (h ▸ j.2)) (by omega)
              · exact map_zero f
            rw [hcol0]
            exact Submodule.zero_mem _
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨d, hdS, rfl⟩
          have hσ0 : σ d ≠ 0 := (Finset.mem_filter.mp hdS).2
          let j : Fin q := ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩
          have hcol_eq : (D.map f).col j = f (σ d) • vecs d := by
            ext i
            simp only [Matrix.col_apply, Matrix.map_apply, D, Matrix.of_apply, Pi.smul_apply,
              vecs, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
            by_cases h : (i : ℕ) = (j : ℕ)
            · have hd_eq : (⟨i.1, lt_min i.2 (h ▸ j.2)⟩ : Fin (min p q)) = d := Fin.ext h
              have hi_eq : i = emb d := Fin.ext h
              split_ifs; simp [hd_eq]
            · have hi_ne : i ≠ emb d := fun h' ↦ h (congrArg (Fin.val : Fin p → ℕ) h')
              split_ifs; simp
          have hmem_col : (D.map f).col j ∈ Submodule.span 𝕜 (Set.range (D.map f).col) :=
            Submodule.subset_span ⟨j, rfl⟩
          have hsmul := Submodule.smul_mem (Submodule.span 𝕜 (Set.range (D.map f).col))
            (f (σ d))⁻¹ hmem_col
          rw [hcol_eq, smul_smul, inv_mul_cancel₀ ((map_ne_zero f).mpr hσ0),
            one_smul] at hsmul
          exact hsmul
      have hlin : LinearIndependent 𝕜 (fun x : S ↦ vecs x.1) := by
        refine linearIndependent_iff'.mpr fun t g hg x hx ↦ ?_
        have hval := congrFun hg (emb x.1)
        simp only [Finset.sum_apply, Pi.smul_apply, vecs, Pi.single_apply, smul_eq_mul,
          Pi.zero_apply] at hval
        rw [Finset.sum_eq_single x] at hval
        · simpa using hval
        · intro y _ hyx
          have hne : emb x.1 ≠ emb y.1 := fun h ↦ hyx (Subtype.ext (hemb_inj h).symm)
          simp [hne]
        · intro hnot; exact absurd hx hnot
      have hrange_vecs : Set.range (fun x : S ↦ vecs x.1) = vecs '' (S : Set (Fin (min p q))) :=
        (Set.image_eq_range vecs S).symm
      rw [hspan, ← hrange_vecs, finrank_span_eq_card hlin, Fintype.card_coe S]
    have hD_id : D.map (RingHom.id ℝ) = D := by ext i j; simp
    calc (D.map Complex.ofReal).rank
        = (Finset.univ.filter fun d : Fin (min p q) ↦ σ d ≠ 0).card :=
          hrankD ℂ (algebraMap ℝ ℂ)
      _ = (D.map (RingHom.id ℝ)).rank := (hrankD ℝ (RingHom.id ℝ)).symm
      _ = D.rank := by rw [hD_id]
  have hdft_det : IsUnit (Matrix.dftMatrix n₃).det := by
    have hdet := congrArg Matrix.det (Matrix.dftMatrix_conjTranspose_mul_self n₃)
    rw [Matrix.det_mul, Matrix.det_one, mul_comm] at hdet
    exact IsUnit.of_mul_eq_one _ hdet
  have hunitL : IsUnit (Matrix.dftMatrix n₃ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)).det := by
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, Fintype.card_fin]
    exact hdft_det.pow n₁
  have hunitR : IsUnit ((Matrix.dftMatrix n₃)ᴴ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)).det := by
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, Fintype.card_fin,
      Matrix.det_conjTranspose]
    exact hdft_det.star.pow n₂
  have hbdiag_rank : (bdiag (tensorDFT A)).rank = (bcirc A).rank := by
    rw [← bcirc_unitary_dft_diagonalize A, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hunitR,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hunitL, hmap]
  rw [← hbdiag_rank, rank_bdiag]

/-- **Comparison between tensor average rank and tensor tubal rank (`\label{sec 2}`)**:
`rank_a(A) ≤ rank_t(A)` for every `A ∈ ℝ^{n₁ × n₂ × n₃}` (`n₃ ≠ 0`). -/
theorem averageRank_le_tubalRank [NeZero n₃] (A : Tensor3 n₁ n₂ n₃ ℝ) :
    averageRank A ≤ (tubalRank A : ℝ) := by
  have hnpos : (0 : ℝ) < (n₃ : ℝ) := Nat.cast_pos.mpr (NeZero.pos n₃)
  rw [averageRank, div_le_iff₀ hnpos]
  have hsum : (bcirc A).rank ≤ tubalRank A * n₃ := by
    calc (bcirc A).rank
        = ∑ k : Fin n₃, (tensorDFT A k).rank := rank_bcirc_eq_sum_rank_dft A
      _ ≤ ∑ _ : Fin n₃, tubalRank A :=
          Finset.sum_le_sum fun k _ ↦ rank_tensorDFT_le_tubalRank A k
      _ = tubalRank A * n₃ := by simp [mul_comm]
  exact_mod_cast hsum

/-- Rank of a rectangular complex matrix with vanishing off-diagonal entries equals the number of
nonzero diagonal entries. -/
private lemma rank_of_isDiag {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (hM : ∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) → M i j = 0) :
    M.rank = (Finset.univ.filter fun d : Fin (min m n) ↦
      M ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩ ≠ 0).card := by
  rw [Matrix.rank_eq_finrank_span_cols]
  let embL (d : Fin (min m n)) : Fin m := ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
  let embR (d : Fin (min m n)) : Fin n := ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩
  let S := Finset.univ.filter fun d : Fin (min m n) ↦ M (embL d) (embR d) ≠ 0
  let vecs (d : Fin (min m n)) : Fin m → ℂ := Pi.single (embL d) 1
  have hembL_inj : Function.Injective embL := fun a b h ↦
    Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
  have hcol_eq (d : Fin (min m n)) : M.col (embR d) = M (embL d) (embR d) • vecs d := by
    ext i
    simp only [Matrix.col_apply, Pi.smul_apply, vecs, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    split_ifs with hi
    · subst hi; rfl
    · exact hM i (embR d) fun hval ↦ hi (Fin.ext hval)
  have hspan : Submodule.span ℂ (Set.range M.col) =
      Submodule.span ℂ (vecs '' (S : Set (Fin (min m n)))) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      by_cases hlt : j.1 < min m n
      · let d : Fin (min m n) := ⟨j.1, hlt⟩
        have hj_eq : j = embR d := Fin.ext rfl
        rw [hj_eq, hcol_eq d]
        by_cases hd0 : M (embL d) (embR d) = 0
        · rw [hd0, zero_smul]
          exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0⟩, rfl⟩)
      · have hcol0 : M.col j = 0 := by
          ext i
          exact hM i j (by omega)
        rw [hcol0]
        exact Submodule.zero_mem _
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨d, hdS, rfl⟩
      have hd0 : M (embL d) (embR d) ≠ 0 := (Finset.mem_filter.mp hdS).2
      have hmem : M.col (embR d) ∈ Submodule.span ℂ (Set.range M.col) :=
        Submodule.subset_span ⟨embR d, rfl⟩
      have hsmul := Submodule.smul_mem (Submodule.span ℂ (Set.range M.col))
        (M (embL d) (embR d))⁻¹ hmem
      rw [hcol_eq d, smul_smul, inv_mul_cancel₀ hd0, one_smul] at hsmul
      exact hsmul
  have hlin : LinearIndependent ℂ (fun x : S ↦ vecs x.1) := by
    refine linearIndependent_iff'.mpr fun t g hg x hx ↦ ?_
    have hval := congrFun hg (embL x.1)
    simp only [Finset.sum_apply, Pi.smul_apply, vecs, Pi.single_apply, smul_eq_mul,
      Pi.zero_apply] at hval
    rw [Finset.sum_eq_single x] at hval
    · simpa using hval
    · intro y _ hyx
      have hne : embL x.1 ≠ embL y.1 := fun h ↦ hyx (Subtype.ext (hembL_inj h).symm)
      simp [hne]
    · intro hnot; exact absurd hx hnot
  have hrange_vecs : Set.range (fun x : S ↦ vecs x.1) = vecs '' (S : Set (Fin (min m n))) :=
    (Set.image_eq_range vecs S).symm
  rw [hspan, ← hrange_vecs, finrank_span_eq_card hlin, Fintype.card_coe S]

/-- For a nonnegative antitone function on `Fin m`, its nonzero support is a downward-closed
initial segment `{d | d.1 < card {y | f y ≠ 0}}`. -/
private lemma ne_zero_iff_lt_card_of_antitone {m : ℕ} (f : Fin m → ℝ)
    (hf_nonneg : ∀ d, 0 ≤ f d) (hf_anti : Antitone f) (d : Fin m) :
    f d ≠ 0 ↔ d.1 < (Finset.univ.filter fun y : Fin m ↦ f y ≠ 0).card := by
  set S := Finset.univ.filter fun y : Fin m ↦ f y ≠ 0
  constructor
  · intro hd
    have hpos : 0 < f d := lt_of_le_of_ne (hf_nonneg d) (Ne.symm hd)
    let g : Fin (d.1 + 1) → Fin m := fun x ↦ ⟨x.1, by omega⟩
    have hcard : (Finset.univ : Finset (Fin (d.1 + 1))).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn g (fun x _ ↦ ?_) (fun a _ b _ hab ↦ ?_)
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S]
        have hle : g x ≤ d := Nat.lt_succ_iff.mp x.2
        exact ne_of_gt (lt_of_lt_of_le hpos (hf_anti hle))
      · exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hab)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  · intro hdr hd
    have hsub : ∀ y ∈ S, y.1 < d.1 := by
      intro y hy
      have hy0 : f y ≠ 0 := (Finset.mem_filter.mp hy).2
      by_contra hle
      have hdy : d ≤ y := Nat.not_lt.mp hle
      have hfy0 : f y = 0 := le_antisymm (hd ▸ hf_anti hdy) (hf_nonneg y)
      exact hy0 hfy0
    rcases Nat.eq_zero_or_pos d.1 with hd0 | hdpos
    · have hS_empty : S = ∅ :=
        Finset.eq_empty_of_forall_notMem fun y hy ↦ by have := hsub y hy; omega
      rw [hS_empty, Finset.card_empty] at hdr
      exact absurd hdr (Nat.not_lt_zero _)
    · have hcard : S.card ≤ (Finset.univ : Finset (Fin d.1)).card := by
        refine Finset.card_le_card_of_injOn (fun y : Fin m ↦ (⟨y.1 % d.1, Nat.mod_lt _ hdpos⟩))
          (fun _ _ ↦ Finset.mem_univ _) (fun a ha b hb hab ↦ ?_)
        have ha' : a.1 < d.1 := hsub a ha
        have hb' : b.1 < d.1 := hsub b hb
        have hmod : a.1 % d.1 = b.1 % d.1 := congrArg Fin.val hab
        rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod
        exact Fin.ext hmod
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega

/-- **Definition 2 invariance (`Tensor-completion.tex:310-316`)**:
for any ordered T-SVD `A = U * S * Vᵀ` (orthogonal `U, V`, f-diagonal `S` with nonnegative real
antitone Fourier diagonal entries), `tubalRank A` equals the number of nonzero singular tubes
`{d : Fin (min n₁ n₂) | ∃ r : Fin n₃, S r d d ≠ 0}`. -/
theorem tubalRank_eq_card_nonzero_tubes [NeZero n₃]
    {A : Tensor3 n₁ n₂ n₃ ℝ} {U : Tensor3 n₁ n₁ n₃ ℝ} {S : Tensor3 n₁ n₂ n₃ ℝ}
    {V : Tensor3 n₂ n₂ n₃ ℝ}
    (hU : IsOrthogonalTensor U) (hV : IsOrthogonalTensor V) (hS : IsFDiagonal S)
    (hnonneg : ∀ (k : Fin n₃) (d : Fin (min n₁ n₂)),
      0 ≤ (tensorDFT S k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).re ∧
      (tensorDFT S k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).im = 0)
    (hanti : ∀ k : Fin n₃, Antitone fun d : Fin (min n₁ n₂) ↦
      (tensorDFT S k ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
        ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩).re)
    (hA : A = tprod (tprod U S) (tensorTranspose V)) :
    tubalRank A =
      (Finset.univ.filter fun d : Fin (min n₁ n₂) ↦
        ∃ r : Fin n₃,
          S r ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
            ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩ ≠ 0).card := by
  let embL (d : Fin (min n₁ n₂)) : Fin n₁ := ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
  let embR (d : Fin (min n₁ n₂)) : Fin n₂ := ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩
  have hunitU := (isOrthogonalTensor_iff_dft_unitary U).mp hU
  have hunitV := (isOrthogonalTensor_iff_dft_unitary V).mp hV
  have hrank_eq (k : Fin n₃) : (tensorDFT A k).rank = (tensorDFT S k).rank := by
    have hdetU : IsUnit (tensorDFT U k).det := by
      have hd := congrArg Matrix.det (hunitU k).1
      rw [Matrix.det_mul, Matrix.det_one] at hd
      exact IsUnit.of_mul_eq_one _ hd
    have hdetVh : IsUnit ((tensorDFT V k)ᴴ).det := by
      have hd := congrArg Matrix.det (hunitV k).2
      rw [Matrix.det_mul, Matrix.det_one] at hd
      exact IsUnit.of_mul_eq_one _ hd
    have hAk : tensorDFT A k = tensorDFT U k * tensorDFT S k * (tensorDFT V k)ᴴ := by
      rw [hA, tensorDFT_tprod_slice, tensorDFT_tprod_slice, tensorDFT_tensorTranspose]
    rw [hAk, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetVh,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetU]
  have hShat_diag (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) (hij : (i : ℕ) ≠ (j : ℕ)) :
      tensorDFT S k i j = 0 := by
    simp only [tensorDFT_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [hS r i j hij, Complex.ofReal_zero, mul_zero]
  have hre_ne_iff (k : Fin n₃) (d : Fin (min n₁ n₂)) :
      tensorDFT S k (embL d) (embR d) ≠ 0 ↔ (tensorDFT S k (embL d) (embR d)).re ≠ 0 := by
    have him := (hnonneg k d).2
    exact ⟨fun hne hre ↦ hne (Complex.ext hre him), fun hre hz ↦ hre (congrArg Complex.re hz)⟩
  have hrankS (k : Fin n₃) :
      (tensorDFT S k).rank =
        (Finset.univ.filter fun d : Fin (min n₁ n₂) ↦
          (tensorDFT S k (embL d) (embR d)).re ≠ 0).card := by
    rw [rank_of_isDiag (tensorDFT S k) (hShat_diag k)]
    refine congrArg Finset.card (Finset.filter_congr fun d _ ↦ hre_ne_iff k d)
  have hslice_iff (k : Fin n₃) (d : Fin (min n₁ n₂)) :
      tensorDFT S k (embL d) (embR d) ≠ 0 ↔ d.1 < (tensorDFT A k).rank := by
    rw [hrank_eq k, hrankS k, hre_ne_iff k d]
    exact ne_zero_iff_lt_card_of_antitone
      (fun y ↦ (tensorDFT S k (embL y) (embR y)).re)
      (fun y ↦ (hnonneg k y).1) (hanti k) d
  have hdft_tube_iff (d : Fin (min n₁ n₂)) :
      (∃ r : Fin n₃, S r (embL d) (embR d) ≠ 0) ↔
        ∃ k : Fin n₃, tensorDFT S k (embL d) (embR d) ≠ 0 := by
    constructor
    · rintro ⟨r, hr⟩
      by_contra hzero
      push Not at hzero
      have hidft := congrFun (congrFun (congrFun (tensorIDFT_tensorDFT S) r) (embL d)) (embR d)
      simp only [tensorIDFT_apply, Matrix.map_apply] at hidft
      have hsum0 : ∑ k : Fin n₃, unnormDftInv n₃ r k * tensorDFT S k (embL d) (embR d) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hzero k, mul_zero]
      rw [hsum0] at hidft
      exact hr (Complex.ofReal_eq_zero.mp hidft.symm)
    · rintro ⟨k, hk⟩
      by_contra hzero
      push Not at hzero
      simp only [tensorDFT_apply] at hk
      have hsum0 : ∑ r : Fin n₃, unnormDftMatrix n₃ k r * (S r (embL d) (embR d) : ℂ) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [hzero r, Complex.ofReal_zero, mul_zero]
      exact hk hsum0
  have htube_iff_lt (d : Fin (min n₁ n₂)) :
      (∃ r : Fin n₃, S r (embL d) (embR d) ≠ 0) ↔ d.1 < tubalRank A := by
    rw [hdft_tube_iff d]
    simp_rw [hslice_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact lt_of_lt_of_le hk (rank_tensorDFT_le_tubalRank A k)
    · intro hd
      by_contra hle
      push Not at hle
      have hsup : tubalRank A ≤ d.1 := Finset.sup_le fun k _ ↦ hle k
      exact Nat.not_le_of_gt hd hsup
  have hfilter :
      (Finset.univ.filter fun d : Fin (min n₁ n₂) ↦
        ∃ r : Fin n₃, S r (embL d) (embR d) ≠ 0) =
      (Finset.univ.filter fun d : Fin (min n₁ n₂) ↦ d.1 < tubalRank A) :=
    Finset.filter_congr fun d _ ↦ htube_iff_lt d
  rw [hfilter]
  have hrank_le : tubalRank A ≤ min n₁ n₂ := tubalRank_le_min A
  have hcard_eq :
      (Finset.univ.filter fun d : Fin (min n₁ n₂) ↦ d.1 < tubalRank A).card =
        (Finset.univ : Finset (Fin (tubalRank A))).card := by
    refine Finset.card_bij'
      (fun d hd ↦ (⟨d.1, (Finset.mem_filter.mp hd).2⟩ : Fin (tubalRank A)))
      (fun x _ ↦ (⟨x.1, lt_of_lt_of_le x.2 hrank_le⟩ : Fin (min n₁ n₂)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ ↦ Fin.ext rfl)
      (fun _ _ ↦ Fin.ext rfl)
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard_eq.symm

end TensorRanks

end Papers.arxiv_2102_10393
