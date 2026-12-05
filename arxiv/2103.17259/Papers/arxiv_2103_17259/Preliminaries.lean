module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Chen Ling, Jinejie Liu, Chen
   Ouyang, "An Orthogonal Equivalence Theorem for Third Order Tensors", arXiv:2103.17259,
   https://arxiv.org/abs/2103.17259. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Lattice.Nat

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Preliminaries for Third Order Tensors and T-Product

Formalization of Section 2 ("Preliminaries") of
`main.tex` (`arXiv:2103.17259`), under standard Lean axioms.

## Main declarations

1. **Third-order tensors & slices**: `Tensor3`, `horizontalSlice`, `lateralSlice`, `frontalSlice`,
   linearity of slices, and extensionality via `frontalSlice`.
2. **Frobenius norm**: `frobNormSq`, `frobNorm`, nonnegativity, homogeneity, entrywise bound
   `abs_apply_le_frobNorm`, and the triangle inequality `frobNorm_add_le`.
3. **Block circulant matricization**: `bcirc`, `bcircInv`, bijectivity between `Tensor3 m n p` and
   block circulant matrices `Matrix.IsBlockCirculant`, linearity, and `sum_sq_bcirc`.
4. **Tensor transpose & identity**: `tensorTranspose`, `idTensor`, algebraic properties, and
   Frobenius norm invariance under transposition.
5. **f-diagonal tensors**: `IsFDiagonal`, `diagEntry`, closure under linear operations and
   transposition, and `IsFDiagonal.frobNormSq_eq_sum_diagEntry`.
6. **Folding, unfolding, and T-product**: `unfold`, `fold`, `tProd`, `tProd_eq_bcircInv_mul`,
   `bcirc_tProd`, associativity, unitality, bilinearity, and `tensorTranspose_tProd`.
7. **Inverse & orthogonal tensors**: `IsTensorInv`, `IsOrthogonalTensor`, characterization via
   `Matrix.orthogonalGroup`, closure properties, and Frobenius norm invariance.
8. **Tensor tubal rank**: `tubalRank`, existence and minimality of the rank factorization,
   `tubalRank_le_min`, `tubalRank_eq_zero_iff`, `tubalRank_tensorTranspose`, and orthogonal
   invariance.

## Source correspondence

- `main.tex` (Section 2, lines 155–200):
  - Lines 157–158: `Tensor3`, `horizontalSlice`, `lateralSlice`, `frontalSlice`, `frobNormSq`,
    `frobNorm`.
  - Lines 161–167: `bcirc`, `bcircInv`, `isBlockCirculant_bcirc`, `bcircInv_bcirc`,
    `bcirc_bcircInv`.
  - Lines 168–174: `tensorTranspose`, `idTensor`.
  - Lines 175–176: `IsFDiagonal`, `diagEntry`.
  - Lines 177–185 (``): `unfold`, `fold`, `tProd`, `tProd_eq_bcircInv_mul`,
    `bcirc_tProd`.
  - Lines 186–189: `IsTensorInv`, `IsOrthogonalTensor`.
  - Lines 191–197 (``, ``): `tubalRank`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2103_17259

/-! ### 1. Carrier and Slices -/

section Slices

/-- Real third-order tensor of shape `m × n × p`. -/
abbrev Tensor3 (m n p : ℕ) : Type := Fin m → Fin n → Fin p → ℝ

/-- The `i`-th horizontal slice of a third-order tensor `A`, an `n × p` real matrix. -/
def horizontalSlice {m n p : ℕ} (A : Tensor3 m n p) (i : Fin m) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun j k ↦ A i j k

theorem horizontalSlice_def {m n p : ℕ} (A : Tensor3 m n p) (i : Fin m) :
    horizontalSlice A i = Matrix.of fun j k ↦ A i j k := rfl

@[simp, grind =]
theorem horizontalSlice_apply {m n p : ℕ} (A : Tensor3 m n p) (i : Fin m)
    (j : Fin n) (k : Fin p) :
    horizontalSlice A i j k = A i j k := rfl

/-- The `j`-th lateral slice of a third-order tensor `A`, an `m × p` real matrix. -/
def lateralSlice {m n p : ℕ} (A : Tensor3 m n p) (j : Fin n) :
    Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i k ↦ A i j k

theorem lateralSlice_def {m n p : ℕ} (A : Tensor3 m n p) (j : Fin n) :
    lateralSlice A j = Matrix.of fun i k ↦ A i j k := rfl

@[simp, grind =]
theorem lateralSlice_apply {m n p : ℕ} (A : Tensor3 m n p) (j : Fin n)
    (i : Fin m) (k : Fin p) :
    lateralSlice A j i k = A i j k := rfl

/-- The `k`-th frontal slice of a third-order tensor `A`, an `m × n` real matrix. -/
def frontalSlice {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i j k

theorem frontalSlice_def {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    frontalSlice A k = Matrix.of fun i j ↦ A i j k := rfl

@[simp, grind =]
theorem frontalSlice_apply {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p)
    (i : Fin m) (j : Fin n) :
    frontalSlice A k i j = A i j k := rfl

@[simp]
theorem frontalSlice_zero {m n p : ℕ} (k : Fin p) :
    frontalSlice (0 : Tensor3 m n p) k = 0 := rfl

theorem frontalSlice_add {m n p : ℕ} (A B : Tensor3 m n p) (k : Fin p) :
    frontalSlice (A + B) k = frontalSlice A k + frontalSlice B k := rfl

theorem frontalSlice_sub {m n p : ℕ} (A B : Tensor3 m n p) (k : Fin p) :
    frontalSlice (A - B) k = frontalSlice A k - frontalSlice B k := rfl

theorem frontalSlice_neg {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    frontalSlice (-A) k = -frontalSlice A k := rfl

theorem frontalSlice_smul {m n p : ℕ} (c : ℝ) (A : Tensor3 m n p) (k : Fin p) :
    frontalSlice (c • A) k = c • frontalSlice A k := rfl

/-- Two third-order tensors are equal if and only if all of their frontal slices agree. -/
theorem ext_frontalSlice {m n p : ℕ} {A B : Tensor3 m n p}
    (h : ∀ k : Fin p, frontalSlice A k = frontalSlice B k) : A = B := by
  ext i j k
  exact congrFun (congrFun (h k) i) j

theorem frontalSlice_injective {m n p : ℕ} :
    Function.Injective (frontalSlice : Tensor3 m n p → Fin p → Matrix (Fin m) (Fin n) ℝ) :=
  fun _ _ h ↦ ext_frontalSlice fun k ↦ congrFun h k

@[simp]
theorem frontalSlice_inj {m n p : ℕ} {A B : Tensor3 m n p} :
    frontalSlice A = frontalSlice B ↔ A = B :=
  frontalSlice_injective.eq_iff

end Slices

/-! ### 2. Frobenius Norm -/

section Frobenius

/-- Squared Frobenius norm of a third-order tensor `A`, equal to `∑ i j k, (A i j k) ^ 2`. -/
def frobNormSq {m n p : ℕ} (A : Tensor3 m n p) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, (A i j k) ^ 2

theorem frobNormSq_def {m n p : ℕ} (A : Tensor3 m n p) :
    frobNormSq A = ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, (A i j k) ^ 2 := rfl

/-- Frobenius norm of a third-order tensor `A`, equal to `√(∑ i j k, |A i j k| ^ 2)`. -/
noncomputable def frobNorm {m n p : ℕ} (A : Tensor3 m n p) : ℝ :=
  Real.sqrt (frobNormSq A)

theorem frobNorm_def {m n p : ℕ} (A : Tensor3 m n p) :
    frobNorm A = Real.sqrt (frobNormSq A) := rfl

theorem frobNormSq_eq_sum_abs_sq {m n p : ℕ} (A : Tensor3 m n p) :
    frobNormSq A = ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, |A i j k| ^ 2 := by
  simp only [frobNormSq_def, sq_abs]

theorem frobNormSq_nonneg {m n p : ℕ} (A : Tensor3 m n p) : 0 ≤ frobNormSq A := by
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  exact sq_nonneg _

theorem frobNorm_nonneg {m n p : ℕ} (A : Tensor3 m n p) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

@[simp]
theorem sq_frobNorm {m n p : ℕ} (A : Tensor3 m n p) : frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

@[simp]
theorem frobNormSq_zero (m n p : ℕ) : frobNormSq (0 : Tensor3 m n p) = 0 := by
  simp [frobNormSq_def]

@[simp]
theorem frobNorm_zero (m n p : ℕ) : frobNorm (0 : Tensor3 m n p) = 0 := by
  simp [frobNorm_def]

@[simp]
theorem frobNormSq_eq_zero_iff {m n p : ℕ} {A : Tensor3 m n p} :
    frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [frobNormSq_def, Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
    ext i j k
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hi
    have hj := hi j (Finset.mem_univ j)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hj
    exact sq_eq_zero_iff.mp (hj k (Finset.mem_univ k))
  · rintro rfl
    exact frobNormSq_zero m n p

@[simp]
theorem frobNorm_eq_zero_iff {m n p : ℕ} {A : Tensor3 m n p} :
    frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm_def, Real.sqrt_eq_zero (frobNormSq_nonneg A), frobNormSq_eq_zero_iff]

@[simp]
theorem frobNormSq_neg {m n p : ℕ} (A : Tensor3 m n p) :
    frobNormSq (-A) = frobNormSq A := by
  simp [frobNormSq_def]

@[simp]
theorem frobNorm_neg {m n p : ℕ} (A : Tensor3 m n p) :
    frobNorm (-A) = frobNorm A := by
  simp [frobNorm_def]

theorem frobNormSq_smul {m n p : ℕ} (c : ℝ) (A : Tensor3 m n p) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  simp only [frobNormSq_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

theorem frobNorm_smul {m n p : ℕ} (c : ℝ) (A : Tensor3 m n p) :
    frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_def, frobNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← frobNorm_def]

theorem abs_apply_le_frobNorm {m n p : ℕ} (A : Tensor3 m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    |A i j k| ≤ frobNorm A := by
  rw [frobNorm_def, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h1 : (A i j k) ^ 2 ≤ ∑ k' : Fin p, (A i j k') ^ 2 :=
    Finset.single_le_sum (f := fun k' ↦ (A i j k') ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)
  have h2 : (∑ k' : Fin p, (A i j k') ^ 2) ≤ ∑ j' : Fin n, ∑ k' : Fin p, (A i j' k') ^ 2 :=
    Finset.single_le_sum (f := fun j' ↦ ∑ k' : Fin p, (A i j' k') ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h3 : (∑ j' : Fin n, ∑ k' : Fin p, (A i j' k') ^ 2) ≤ frobNormSq A :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin n, ∑ k' : Fin p, (A i' j' k') ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  exact h1.trans (h2.trans h3)

private noncomputable def toEuclidean {m n p : ℕ} (A : Tensor3 m n p) :
    EuclideanSpace ℝ (Fin m × Fin n × Fin p) :=
  WithLp.toLp 2 fun x ↦ A x.1 x.2.1 x.2.2

private lemma toEuclidean_add {m n p : ℕ} (A B : Tensor3 m n p) :
    toEuclidean (A + B) = toEuclidean A + toEuclidean B := by
  ext x
  rfl

private lemma norm_toEuclidean {m n p : ℕ} (A : Tensor3 m n p) :
    ‖toEuclidean A‖ = frobNorm A := by
  rw [PiLp.norm_eq_of_L2, frobNorm_def, frobNormSq_def]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp [toEuclidean, Real.norm_eq_abs, sq_abs]

/-- Triangle inequality for the Frobenius norm on third-order tensors. -/
theorem frobNorm_add_le {m n p : ℕ} (A B : Tensor3 m n p) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  rw [← norm_toEuclidean, ← norm_toEuclidean A, ← norm_toEuclidean B, toEuclidean_add]
  exact norm_add_le (toEuclidean A) (toEuclidean B)

end Frobenius

/-! ### 3. Block Circulant Matricization (`bcirc` and `bcircInv`) -/

section Bcirc

/-- Block circulant matricization `bcirc(A)` of a third-order tensor `A`, built from its
frontal slices via `Matrix.blockCirculant`. -/
def bcirc {m n p : ℕ} (A : Tensor3 m n p) :
    Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ :=
  Matrix.blockCirculant (frontalSlice A)

theorem bcirc_def {m n p : ℕ} (A : Tensor3 m n p) :
    bcirc A = Matrix.blockCirculant (frontalSlice A) := rfl

@[simp, grind =]
theorem bcirc_apply {m n p : ℕ} (A : Tensor3 m n p)
    (r s : Fin p) (i : Fin m) (j : Fin n) :
    bcirc A (r, i) (s, j) = A i j (r - s) := rfl

/-- Inverse block circulant map `bcirc⁻¹(M)` extracting the zero-th block column of `M`. -/
def bcircInv {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :
    Tensor3 m n p :=
  fun i j k ↦ M (k, i) (⟨0, k.pos⟩, j)

theorem bcircInv_def {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :
    bcircInv M = fun i j k ↦ M (k, i) (⟨0, k.pos⟩, j) := rfl

@[simp, grind =]
theorem bcircInv_apply {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    bcircInv M i j k = M (k, i) (⟨0, k.pos⟩, j) := rfl

/-- The block-circulant matricization `bcirc A` satisfies `Matrix.IsBlockCirculant`. -/
theorem isBlockCirculant_bcirc {m n p : ℕ} (A : Tensor3 m n p) :
    Matrix.IsBlockCirculant (bcirc A) :=
  Matrix.isBlockCirculant_blockCirculant (frontalSlice A)

private lemma sub_zero_fin {p : ℕ} (k : Fin p) : k - ⟨0, k.pos⟩ = k := by
  apply Fin.ext
  rw [Fin.val_sub, Fin.val_mk, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]

@[simp]
theorem bcircInv_bcirc {m n p : ℕ} (A : Tensor3 m n p) :
    bcircInv (bcirc A) = A := by
  ext i j k
  rw [bcircInv_apply, bcirc_apply, sub_zero_fin]

theorem bcirc_injective {m n p : ℕ} :
    Function.Injective (bcirc : Tensor3 m n p → Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :=
  Function.LeftInverse.injective bcircInv_bcirc

@[simp]
theorem bcirc_inj {m n p : ℕ} {A B : Tensor3 m n p} :
    bcirc A = bcirc B ↔ A = B :=
  bcirc_injective.eq_iff

/-- Applying `bcirc` after `bcircInv` recovers any block circulant matrix `M`. -/
theorem bcirc_bcircInv {m n p : ℕ} {M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ}
    (hM : Matrix.IsBlockCirculant M) : bcirc (bcircInv M) = M := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · ext ⟨k, _⟩
    exact k.elim0
  · have : NeZero p := ⟨hp.ne'⟩
    ext ⟨r, i⟩ ⟨s, j⟩
    rw [bcirc_apply, bcircInv_apply]
    have h0 : (⟨0, (r - s).pos⟩ : Fin p) = 0 := Fin.ext rfl
    rw [h0]
    exact (Matrix.isBlockCirculant_iff_sub.mp hM r s i j).symm

@[simp]
theorem bcirc_zero (m n p : ℕ) : bcirc (0 : Tensor3 m n p) = 0 := by
  ext ⟨r, i⟩ ⟨s, j⟩
  rfl

theorem bcirc_add {m n p : ℕ} (A B : Tensor3 m n p) :
    bcirc (A + B) = bcirc A + bcirc B := rfl

theorem bcirc_sub {m n p : ℕ} (A B : Tensor3 m n p) :
    bcirc (A - B) = bcirc A - bcirc B := rfl

theorem bcirc_neg {m n p : ℕ} (A : Tensor3 m n p) :
    bcirc (-A) = -bcirc A := rfl

theorem bcirc_smul {m n p : ℕ} (c : ℝ) (A : Tensor3 m n p) :
    bcirc (c • A) = c • bcirc A := rfl

@[simp]
theorem bcircInv_zero (m n p : ℕ) :
    bcircInv (0 : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) = 0 := rfl

theorem bcircInv_add {m n p : ℕ} (M N : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :
    bcircInv (M + N) = bcircInv M + bcircInv N := rfl

theorem bcircInv_sub {m n p : ℕ} (M N : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :
    bcircInv (M - N) = bcircInv M - bcircInv N := rfl

theorem bcircInv_neg {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :
    bcircInv (-M) = -bcircInv M := rfl

theorem bcircInv_smul {m n p : ℕ} (c : ℝ) (M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℝ) :
    bcircInv (c • M) = c • bcircInv M := rfl

/-- The sum of squared entries of `bcirc A` is `p * frobNormSq A`. -/
theorem sum_sq_bcirc {m n p : ℕ} (A : Tensor3 m n p) :
    (∑ r : Fin p × Fin m, ∑ s : Fin p × Fin n, (bcirc A r s) ^ 2) =
      (p : ℝ) * frobNormSq A := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [frobNormSq_def]
  · have : NeZero p := ⟨hp.ne'⟩
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, bcirc_apply]
    have hswap1 (r : Fin p) :
        (∑ i : Fin m, ∑ s : Fin p, ∑ j : Fin n, (A i j (r - s)) ^ 2) =
          ∑ s : Fin p, ∑ i : Fin m, ∑ j : Fin n, (A i j (r - s)) ^ 2 :=
      Finset.sum_comm
    have hswap : (∑ r : Fin p, ∑ i : Fin m, ∑ s : Fin p, ∑ j : Fin n, (A i j (r - s)) ^ 2) =
        ∑ s : Fin p, ∑ r : Fin p, ∑ i : Fin m, ∑ j : Fin n, (A i j (r - s)) ^ 2 := by
      simp_rw [hswap1]
      exact Finset.sum_comm
    rw [hswap]
    have hinner (s : Fin p) :
        (∑ r : Fin p, ∑ i : Fin m, ∑ j : Fin n, (A i j (r - s)) ^ 2) = frobNormSq A := by
      rw [Fintype.sum_equiv (Equiv.subRight s)
        (fun r ↦ ∑ i : Fin m, ∑ j : Fin n, (A i j (r - s)) ^ 2)
        (fun k ↦ ∑ i : Fin m, ∑ j : Fin n, (A i j k) ^ 2) (fun _ ↦ rfl)]
      rw [frobNormSq_def, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Bcirc

/-! ### 4. Tensor Transpose and Identity Tensor -/

section TransposeAndId

/-- Transpose of a third-order tensor `A`, defined as `bcirc⁻¹((bcirc A)ᵀ)`. -/
def tensorTranspose {m n p : ℕ} (A : Tensor3 m n p) : Tensor3 n m p :=
  bcircInv ((bcirc A)ᵀ)

theorem tensorTranspose_def {m n p : ℕ} (A : Tensor3 m n p) :
    tensorTranspose A = bcircInv ((bcirc A)ᵀ) := rfl

@[simp]
theorem bcirc_tensorTranspose {m n p : ℕ} (A : Tensor3 m n p) :
    bcirc (tensorTranspose A) = (bcirc A)ᵀ :=
  bcirc_bcircInv (isBlockCirculant_bcirc A).transpose

@[simp]
theorem tensorTranspose_tensorTranspose {m n p : ℕ} (A : Tensor3 m n p) :
    tensorTranspose (tensorTranspose A) = A :=
  bcirc_injective (by simp)

theorem tensorTranspose_apply {m n p : ℕ} (A : Tensor3 m n p)
    (j : Fin n) (i : Fin m) (k : Fin p) :
    tensorTranspose A j i k = A i j (-k) := by
  have : NeZero p := ⟨k.pos.ne'⟩
  rw [tensorTranspose_def, bcircInv_apply, Matrix.transpose_apply, bcirc_apply]
  have h0 : (⟨0, k.pos⟩ : Fin p) = 0 := Fin.ext rfl
  rw [h0, zero_sub]

theorem frontalSlice_tensorTranspose {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) :
    frontalSlice (tensorTranspose A) k = (frontalSlice A (-k))ᵀ := by
  ext j i
  simp [tensorTranspose_apply]

@[simp]
theorem tensorTranspose_zero (m n p : ℕ) :
    tensorTranspose (0 : Tensor3 m n p) = 0 :=
  bcirc_injective (by simp)

theorem tensorTranspose_add {m n p : ℕ} (A B : Tensor3 m n p) :
    tensorTranspose (A + B) = tensorTranspose A + tensorTranspose B :=
  bcirc_injective (by simp [bcirc_add, Matrix.transpose_add])

theorem tensorTranspose_sub {m n p : ℕ} (A B : Tensor3 m n p) :
    tensorTranspose (A - B) = tensorTranspose A - tensorTranspose B :=
  bcirc_injective (by simp [bcirc_sub, Matrix.transpose_sub])

theorem tensorTranspose_neg {m n p : ℕ} (A : Tensor3 m n p) :
    tensorTranspose (-A) = -tensorTranspose A :=
  bcirc_injective (by simp [bcirc_neg, Matrix.transpose_neg])

theorem tensorTranspose_smul {m n p : ℕ} (c : ℝ) (A : Tensor3 m n p) :
    tensorTranspose (c • A) = c • tensorTranspose A :=
  bcirc_injective (by simp [bcirc_smul, Matrix.transpose_smul])

theorem frobNormSq_tensorTranspose {m n p : ℕ} (A : Tensor3 m n p) :
    frobNormSq (tensorTranspose A) = frobNormSq A := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [frobNormSq_def]
  · have : NeZero p := ⟨hp.ne'⟩
    rw [frobNormSq_def, frobNormSq_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.neg (Fin p)) _ _ fun k ↦ ?_
    simp [tensorTranspose_apply]

theorem frobNorm_tensorTranspose {m n p : ℕ} (A : Tensor3 m n p) :
    frobNorm (tensorTranspose A) = frobNorm A := by
  simp [frobNorm_def, frobNormSq_tensorTranspose]

/-- Identity third-order tensor of shape `n × n × p`, defined as `bcirc⁻¹(I_{np})`. -/
def idTensor (n p : ℕ) : Tensor3 n n p :=
  bcircInv (1 : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ)

theorem idTensor_def (n p : ℕ) :
    idTensor n p = bcircInv (1 : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ) := rfl

@[simp]
theorem bcirc_idTensor (n p : ℕ) :
    bcirc (idTensor n p) = 1 :=
  bcirc_bcircInv Matrix.isBlockCirculant_one

@[simp]
theorem tensorTranspose_idTensor (n p : ℕ) :
    tensorTranspose (idTensor n p) = idTensor n p :=
  bcirc_injective (by simp)

theorem idTensor_apply (n p : ℕ) (i j : Fin n) (k : Fin p) :
    idTensor n p i j k = if (k : ℕ) = 0 ∧ i = j then 1 else 0 := by
  rw [idTensor_def, bcircInv_apply, Matrix.one_apply]
  have hiff : (k, i) = (⟨0, k.pos⟩, j) ↔ (k : ℕ) = 0 ∧ i = j := by
    simp [Prod.mk.injEq, Fin.ext_iff]
  simp [hiff]

theorem frontalSlice_idTensor_zero (n p : ℕ) [NeZero p] :
    frontalSlice (idTensor n p) 0 = 1 := by
  ext i j
  simp [idTensor_apply, Matrix.one_apply]

theorem frontalSlice_idTensor_of_ne_zero {n p : ℕ} [NeZero p] {k : Fin p} (hk : k ≠ 0) :
    frontalSlice (idTensor n p) k = 0 := by
  ext i j
  have hkval : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext (by simpa using h))
  simp [idTensor_apply, hkval]

end TransposeAndId

/-! ### 5. f-Diagonal Tensors -/

section FDiagonal

/-- A third-order tensor `S` is f-diagonal if every off-diagonal entry in each frontal slice
is zero (`(i : ℕ) ≠ (j : ℕ) → S i j k = 0`). -/
def IsFDiagonal {m n p : ℕ} (S : Tensor3 m n p) : Prop :=
  ∀ (i : Fin m) (j : Fin n) (k : Fin p), (i : ℕ) ≠ (j : ℕ) → S i j k = 0

theorem isFDiagonal_def {m n p : ℕ} (S : Tensor3 m n p) :
    IsFDiagonal S ↔ ∀ (i : Fin m) (j : Fin n) (k : Fin p), (i : ℕ) ≠ (j : ℕ) → S i j k = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isFDiagonal_iff {m n p : ℕ} {S : Tensor3 m n p} :
    IsFDiagonal S ↔ ∀ (i : Fin m) (j : Fin n) (k : Fin p), (i : ℕ) ≠ (j : ℕ) → S i j k = 0 :=
  Iff.rfl

theorem IsFDiagonal.apply {m n p : ℕ} {S : Tensor3 m n p} (hS : IsFDiagonal S)
    {i : Fin m} {j : Fin n} (k : Fin p) (hij : (i : ℕ) ≠ (j : ℕ)) :
    S i j k = 0 :=
  hS i j k hij

/-- A third-order tensor is f-diagonal if and only if every frontal slice has all off-diagonal
entries equal to zero. -/
theorem isFDiagonal_iff_forall_frontalSlice {m n p : ℕ} {S : Tensor3 m n p} :
    IsFDiagonal S ↔
      ∀ (k : Fin p) (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) → frontalSlice S k i j = 0 :=
  ⟨fun h k _ _ hij ↦ h.apply k hij, fun h i j k hij ↦ h k i j hij⟩

/-- The `(i, k)` diagonal entry of a third-order tensor `S : Tensor3 m n p`. -/
def diagEntry {m n p : ℕ} (S : Tensor3 m n p) (i : Fin (min m n)) (k : Fin p) : ℝ :=
  S (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) k

theorem diagEntry_def {m n p : ℕ} (S : Tensor3 m n p) (i : Fin (min m n)) (k : Fin p) :
    diagEntry S i k =
      S (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) k := rfl

@[simp, grind =]
theorem diagEntry_apply {m n p : ℕ} (S : Tensor3 m n p) (i : Fin (min m n)) (k : Fin p) :
    diagEntry S i k =
      S (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) k := rfl

theorem isFDiagonal_zero (m n p : ℕ) : IsFDiagonal (0 : Tensor3 m n p) :=
  fun _ _ _ _ ↦ rfl

theorem isFDiagonal_idTensor (n p : ℕ) : IsFDiagonal (idTensor n p) := by
  intro i j k hij
  have hne : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
  simp [idTensor_apply, hne]

theorem IsFDiagonal.add {m n p : ℕ} {S T : Tensor3 m n p}
    (hS : IsFDiagonal S) (hT : IsFDiagonal T) : IsFDiagonal (S + T) := by
  intro i j k hij
  simp [hS.apply k hij, hT.apply k hij]

theorem IsFDiagonal.sub {m n p : ℕ} {S T : Tensor3 m n p}
    (hS : IsFDiagonal S) (hT : IsFDiagonal T) : IsFDiagonal (S - T) := by
  intro i j k hij
  simp [hS.apply k hij, hT.apply k hij]

theorem IsFDiagonal.neg {m n p : ℕ} {S : Tensor3 m n p} (hS : IsFDiagonal S) :
    IsFDiagonal (-S) := by
  intro i j k hij
  simp [hS.apply k hij]

theorem IsFDiagonal.smul {m n p : ℕ} (c : ℝ) {S : Tensor3 m n p} (hS : IsFDiagonal S) :
    IsFDiagonal (c • S) := by
  intro i j k hij
  simp [hS.apply k hij]

theorem IsFDiagonal.tensorTranspose {m n p : ℕ} {S : Tensor3 m n p} (hS : IsFDiagonal S) :
    IsFDiagonal (tensorTranspose S) := by
  intro j i k hji
  rw [tensorTranspose_apply]
  exact hS.apply (-k) hji.symm

/-- Squared Frobenius norm of an f-diagonal tensor equals the sum of squares of its diagonal
entries. -/
theorem IsFDiagonal.frobNormSq_eq_sum_diagEntry {m n p : ℕ} {S : Tensor3 m n p}
    (hS : IsFDiagonal S) :
    frobNormSq S = ∑ i : Fin (min m n), ∑ k : Fin p, (diagEntry S i k) ^ 2 := by
  rw [frobNormSq_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ (i : ℕ) < n)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ (i : ℕ) < n),
      ∑ j : Fin n, ∑ k : Fin p, (S i j k) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_
    have hni : ¬ (i : ℕ) < n := (Finset.mem_filter.mp hi).2
    have hne : (i : ℕ) ≠ (j : ℕ) := fun hval ↦ hni (hval ▸ j.isLt)
    simp [hS.apply k hne]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (i : Fin (min m n)) _ ↦ Fin.castLE (min_le_left m n) i)
    ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le i.isLt (min_le_right m n)⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    have hin : (i : ℕ) < n := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, lt_min i.isLt hin⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    symm
    refine Finset.sum_eq_single (Fin.castLE (min_le_right m n) i) (fun j _ hj ↦ ?_) ?_
    · have hne : ((Fin.castLE (min_le_left m n) i : Fin m) : ℕ) ≠ (j : ℕ) := fun hval ↦
        hj (Fin.ext (by simpa using hval.symm))
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hS.apply k hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

end FDiagonal

/-! ### 6. Unfold, Fold, and T-Product -/

section TProd

/-- Vertical unfolding of a third-order tensor `A` into an `(m * p) × n` matrix. -/
def unfold {m n p : ℕ} (A : Tensor3 m n p) : Matrix (Fin p × Fin m) (Fin n) ℝ :=
  Matrix.of fun ki j ↦ A ki.2 j ki.1

theorem unfold_def {m n p : ℕ} (A : Tensor3 m n p) :
    unfold A = Matrix.of fun ki j ↦ A ki.2 j ki.1 := rfl

@[simp, grind =]
theorem unfold_apply {m n p : ℕ} (A : Tensor3 m n p) (k : Fin p) (i : Fin m) (j : Fin n) :
    unfold A (k, i) j = A i j k := rfl

/-- Folding an `(m * p) × n` matrix back into a third-order tensor of shape `m × n × p`. -/
def fold {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℝ) : Tensor3 m n p :=
  fun i j k ↦ M (k, i) j

theorem fold_def {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℝ) :
    fold M = fun i j k ↦ M (k, i) j := rfl

@[simp, grind =]
theorem fold_apply {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    fold M i j k = M (k, i) j := rfl

@[simp]
theorem fold_unfold {m n p : ℕ} (A : Tensor3 m n p) : fold (unfold A) = A := rfl

@[simp]
theorem unfold_fold {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℝ) :
    unfold (fold M) = M := by
  ext ⟨k, i⟩ j
  rfl

/-- T-product of two compatible third-order tensors `A : Tensor3 m s p` and `B : Tensor3 s n p`. -/
def tProd {m s n p : ℕ} (A : Tensor3 m s p) (B : Tensor3 s n p) : Tensor3 m n p :=
  fold (bcirc A * unfold B)

theorem tProd_def {m s n p : ℕ} (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tProd A B = fold (bcirc A * unfold B) := rfl

/-- Entrywise formula for the T-product via block circulant matrix multiplication. -/
theorem tProd_eq_bcircInv_mul {m s n p : ℕ} (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tProd A B = bcircInv (bcirc A * bcirc B) := by
  ext i j k
  rw [tProd_def, fold_apply, bcircInv_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ⟨q, l⟩ _ ↦ ?_
  simp only [unfold_apply, bcirc_apply, sub_zero_fin]

@[simp]
theorem bcirc_tProd {m s n p : ℕ} (A : Tensor3 m s p) (B : Tensor3 s n p) :
    bcirc (tProd A B) = bcirc A * bcirc B := by
  rw [tProd_eq_bcircInv_mul]
  exact bcirc_bcircInv ((isBlockCirculant_bcirc A).mul (isBlockCirculant_bcirc B))

theorem unfold_tProd {m s n p : ℕ} (A : Tensor3 m s p) (B : Tensor3 s n p) :
    unfold (tProd A B) = bcirc A * unfold B := by
  rw [tProd_def, unfold_fold]

theorem tProd_assoc {m s t n p : ℕ}
    (A : Tensor3 m s p) (B : Tensor3 s t p) (C : Tensor3 t n p) :
    tProd (tProd A B) C = tProd A (tProd B C) :=
  bcirc_injective (by simp [Matrix.mul_assoc])

@[simp]
theorem tProd_idTensor_left {m n p : ℕ} (A : Tensor3 m n p) :
    tProd (idTensor m p) A = A :=
  bcirc_injective (by simp)

@[simp]
theorem tProd_idTensor_right {m n p : ℕ} (A : Tensor3 m n p) :
    tProd A (idTensor n p) = A :=
  bcirc_injective (by simp)

@[simp]
theorem tProd_zero_left {m s n p : ℕ} (B : Tensor3 s n p) :
    tProd (0 : Tensor3 m s p) B = 0 :=
  bcirc_injective (by simp)

@[simp]
theorem tProd_zero_right {m s n p : ℕ} (A : Tensor3 m s p) :
    tProd A (0 : Tensor3 s n p) = 0 :=
  bcirc_injective (by simp)

theorem tProd_add_left {m s n p : ℕ} (A₁ A₂ : Tensor3 m s p) (B : Tensor3 s n p) :
    tProd (A₁ + A₂) B = tProd A₁ B + tProd A₂ B :=
  bcirc_injective (by simp [bcirc_add, Matrix.add_mul])

theorem tProd_add_right {m s n p : ℕ} (A : Tensor3 m s p) (B₁ B₂ : Tensor3 s n p) :
    tProd A (B₁ + B₂) = tProd A B₁ + tProd A B₂ :=
  bcirc_injective (by simp [bcirc_add, Matrix.mul_add])

theorem tProd_sub_left {m s n p : ℕ} (A₁ A₂ : Tensor3 m s p) (B : Tensor3 s n p) :
    tProd (A₁ - A₂) B = tProd A₁ B - tProd A₂ B :=
  bcirc_injective (by simp [bcirc_sub, Matrix.sub_mul])

theorem tProd_sub_right {m s n p : ℕ} (A : Tensor3 m s p) (B₁ B₂ : Tensor3 s n p) :
    tProd A (B₁ - B₂) = tProd A B₁ - tProd A B₂ :=
  bcirc_injective (by simp [bcirc_sub, Matrix.mul_sub])

theorem tProd_neg_left {m s n p : ℕ} (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tProd (-A) B = -tProd A B :=
  bcirc_injective (by simp [bcirc_neg, Matrix.neg_mul])

theorem tProd_neg_right {m s n p : ℕ} (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tProd A (-B) = -tProd A B :=
  bcirc_injective (by simp [bcirc_neg, Matrix.mul_neg])

theorem tProd_smul_left {m s n p : ℕ} (c : ℝ) (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tProd (c • A) B = c • tProd A B :=
  bcirc_injective (by simp [bcirc_smul, Matrix.smul_mul])

theorem tProd_smul_right {m s n p : ℕ} (c : ℝ) (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tProd A (c • B) = c • tProd A B :=
  bcirc_injective (by simp [bcirc_smul, Matrix.mul_smul])

theorem tensorTranspose_tProd {m s n p : ℕ} (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tensorTranspose (tProd A B) = tProd (tensorTranspose B) (tensorTranspose A) :=
  bcirc_injective (by simp [Matrix.transpose_mul])

end TProd

/-! ### 7. Inverse and Orthogonal Tensors -/

section InverseAndOrthogonal

/-- `B` is a two-sided T-product inverse of `A` if `A * B = I` and `B * A = I`. -/
def IsTensorInv {n p : ℕ} (A B : Tensor3 n n p) : Prop :=
  tProd A B = idTensor n p ∧ tProd B A = idTensor n p

theorem isTensorInv_def {n p : ℕ} (A B : Tensor3 n n p) :
    IsTensorInv A B ↔ tProd A B = idTensor n p ∧ tProd B A = idTensor n p := Iff.rfl

@[simp, grind =]
theorem isTensorInv_iff {n p : ℕ} {A B : Tensor3 n n p} :
    IsTensorInv A B ↔ tProd A B = idTensor n p ∧ tProd B A = idTensor n p := Iff.rfl

theorem IsTensorInv.unique {n p : ℕ} {A B₁ B₂ : Tensor3 n n p}
    (h₁ : IsTensorInv A B₁) (h₂ : IsTensorInv A B₂) : B₁ = B₂ :=
  calc
    B₁ = tProd (idTensor n p) B₁ := (tProd_idTensor_left B₁).symm
    _ = tProd (tProd B₂ A) B₁ := by rw [h₂.2]
    _ = tProd B₂ (tProd A B₁) := tProd_assoc B₂ A B₁
    _ = tProd B₂ (idTensor n p) := by rw [h₁.1]
    _ = B₂ := tProd_idTensor_right B₂

/-- A square third-order tensor `Q` is orthogonal if `Qᵀ` is its T-product inverse. -/
def IsOrthogonalTensor {n p : ℕ} (Q : Tensor3 n n p) : Prop :=
  IsTensorInv Q (tensorTranspose Q)

theorem isOrthogonalTensor_def {n p : ℕ} (Q : Tensor3 n n p) :
    IsOrthogonalTensor Q ↔ IsTensorInv Q (tensorTranspose Q) := Iff.rfl

@[simp, grind =]
theorem isOrthogonalTensor_iff {n p : ℕ} {Q : Tensor3 n n p} :
    IsOrthogonalTensor Q ↔
      tProd Q (tensorTranspose Q) = idTensor n p ∧
        tProd (tensorTranspose Q) Q = idTensor n p :=
  Iff.rfl

theorem isOrthogonalTensor_iff_bcirc {n p : ℕ} {Q : Tensor3 n n p} :
    IsOrthogonalTensor Q ↔
      bcirc Q * (bcirc Q)ᵀ = 1 ∧ (bcirc Q)ᵀ * bcirc Q = 1 := by
  simp only [isOrthogonalTensor_iff, ← bcirc_inj, bcirc_tProd, bcirc_tensorTranspose,
    bcirc_idTensor]

theorem isOrthogonalTensor_iff_mem_orthogonalGroup {n p : ℕ} {Q : Tensor3 n n p} :
    IsOrthogonalTensor Q ↔ bcirc Q ∈ Matrix.orthogonalGroup (Fin p × Fin n) ℝ := by
  rw [isOrthogonalTensor_iff_bcirc, Matrix.mem_orthogonalGroup_iff]
  exact ⟨And.left, fun h ↦ ⟨h, mul_eq_one_comm.mp h⟩⟩

theorem isOrthogonalTensor_idTensor (n p : ℕ) :
    IsOrthogonalTensor (idTensor n p) := by
  simp [isOrthogonalTensor_iff]

theorem IsOrthogonalTensor.tensorTranspose {n p : ℕ} {Q : Tensor3 n n p}
    (hQ : IsOrthogonalTensor Q) :
    IsOrthogonalTensor (arxiv_2103_17259.tensorTranspose Q) := by
  rw [isOrthogonalTensor_iff] at hQ ⊢
  simpa only [tensorTranspose_tensorTranspose] using ⟨hQ.2, hQ.1⟩

theorem IsOrthogonalTensor.tProd {n p : ℕ} {Q₁ Q₂ : Tensor3 n n p}
    (h₁ : IsOrthogonalTensor Q₁) (h₂ : IsOrthogonalTensor Q₂) :
    IsOrthogonalTensor (arxiv_2103_17259.tProd Q₁ Q₂) := by
  rw [isOrthogonalTensor_iff_bcirc] at h₁ h₂ ⊢
  simp only [bcirc_tProd, Matrix.transpose_mul]
  constructor
  · calc
      bcirc Q₁ * bcirc Q₂ * ((bcirc Q₂)ᵀ * (bcirc Q₁)ᵀ) =
          bcirc Q₁ * (bcirc Q₂ * (bcirc Q₂)ᵀ) * (bcirc Q₁)ᵀ := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₂.1, Matrix.mul_one, h₁.1]
  · calc
      (bcirc Q₂)ᵀ * (bcirc Q₁)ᵀ * (bcirc Q₁ * bcirc Q₂) =
          (bcirc Q₂)ᵀ * ((bcirc Q₁)ᵀ * bcirc Q₁) * bcirc Q₂ := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₁.2, Matrix.mul_one, h₂.2]

private lemma sum_sq_eq_trace_transpose_mul {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) :
    (∑ r : α, ∑ s : β, (M r s) ^ 2) = Matrix.trace (Mᵀ * M) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- Left T-multiplication by an orthogonal tensor preserves the squared Frobenius norm. -/
theorem IsOrthogonalTensor.frobNormSq_tProd_left {m n p : ℕ} {Y : Tensor3 m m p}
    (hY : IsOrthogonalTensor Y) (A : Tensor3 m n p) :
    frobNormSq (arxiv_2103_17259.tProd Y A) = frobNormSq A := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [frobNormSq_def]
  · have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    apply mul_left_cancel₀ hp0
    have hY' := (isOrthogonalTensor_iff_bcirc.mp hY).2
    calc
      (p : ℝ) * frobNormSq (arxiv_2103_17259.tProd Y A) =
          ∑ r : Fin p × Fin m, ∑ s : Fin p × Fin n,
            (bcirc (arxiv_2103_17259.tProd Y A) r s) ^ 2 :=
        (sum_sq_bcirc (arxiv_2103_17259.tProd Y A)).symm
      _ = Matrix.trace ((bcirc Y * bcirc A)ᵀ * (bcirc Y * bcirc A)) := by
        rw [bcirc_tProd, sum_sq_eq_trace_transpose_mul]
      _ = Matrix.trace ((bcirc A)ᵀ * ((bcirc Y)ᵀ * bcirc Y) * bcirc A) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.trace ((bcirc A)ᵀ * bcirc A) := by
        rw [hY', Matrix.mul_one]
      _ = ∑ r : Fin p × Fin m, ∑ s : Fin p × Fin n, (bcirc A r s) ^ 2 :=
        (sum_sq_eq_trace_transpose_mul (bcirc A)).symm
      _ = (p : ℝ) * frobNormSq A := sum_sq_bcirc A

/-- Right T-multiplication by an orthogonal tensor preserves the squared Frobenius norm. -/
theorem IsOrthogonalTensor.frobNormSq_tProd_right {m n p : ℕ} {Z : Tensor3 n n p}
    (hZ : IsOrthogonalTensor Z) (A : Tensor3 m n p) :
    frobNormSq (arxiv_2103_17259.tProd A Z) = frobNormSq A := by
  rw [← frobNormSq_tensorTranspose (arxiv_2103_17259.tProd A Z), tensorTranspose_tProd,
    hZ.tensorTranspose.frobNormSq_tProd_left, frobNormSq_tensorTranspose]

/-- Left T-multiplication by an orthogonal tensor preserves the Frobenius norm. -/
theorem IsOrthogonalTensor.frobNorm_tProd_left {m n p : ℕ} {Y : Tensor3 m m p}
    (hY : IsOrthogonalTensor Y) (A : Tensor3 m n p) :
    frobNorm (arxiv_2103_17259.tProd Y A) = frobNorm A := by
  simp [frobNorm_def, hY.frobNormSq_tProd_left A]

/-- Right T-multiplication by an orthogonal tensor preserves the Frobenius norm. -/
theorem IsOrthogonalTensor.frobNorm_tProd_right {m n p : ℕ} {Z : Tensor3 n n p}
    (hZ : IsOrthogonalTensor Z) (A : Tensor3 m n p) :
    frobNorm (arxiv_2103_17259.tProd A Z) = frobNorm A := by
  simp [frobNorm_def, hZ.frobNormSq_tProd_right A]

theorem frobNormSq_tProd_orthogonal_both {m n p : ℕ} {Y : Tensor3 m m p} {Z : Tensor3 n n p}
    (hY : IsOrthogonalTensor Y) (hZ : IsOrthogonalTensor Z) (A : Tensor3 m n p) :
    frobNormSq (tProd (tProd Y A) Z) = frobNormSq A := by
  rw [hZ.frobNormSq_tProd_right, hY.frobNormSq_tProd_left]

theorem frobNorm_tProd_orthogonal_both {m n p : ℕ} {Y : Tensor3 m m p} {Z : Tensor3 n n p}
    (hY : IsOrthogonalTensor Y) (hZ : IsOrthogonalTensor Z) (A : Tensor3 m n p) :
    frobNorm (tProd (tProd Y A) Z) = frobNorm A := by
  rw [hZ.frobNorm_tProd_right, hY.frobNorm_tProd_left]

end InverseAndOrthogonal

/-! ### 8. Tensor Tubal Rank -/

section TubalRank

/-- Tensor tubal rank of `A : Tensor3 m n p`: the smallest `r : ℕ` such that `A = B * C` for
some `B : Tensor3 m r p` and `C : Tensor3 r n p`. -/
noncomputable def tubalRank {m n p : ℕ} (A : Tensor3 m n p) : ℕ :=
  sInf {r : ℕ | ∃ (B : Tensor3 m r p) (C : Tensor3 r n p), A = tProd B C}

theorem tubalRank_def {m n p : ℕ} (A : Tensor3 m n p) :
    tubalRank A = sInf {r : ℕ | ∃ (B : Tensor3 m r p) (C : Tensor3 r n p), A = tProd B C} := rfl

theorem tubalRank_set_nonempty {m n p : ℕ} (A : Tensor3 m n p) :
    {r : ℕ | ∃ (B : Tensor3 m r p) (C : Tensor3 r n p), A = tProd B C}.Nonempty :=
  ⟨n, A, idTensor n p, (tProd_idTensor_right A).symm⟩

/-- Every tensor `A` admits a T-product factorization whose inner dimension equals `tubalRank A`. -/
theorem exists_tProd_eq_tubalRank {m n p : ℕ} (A : Tensor3 m n p) :
    ∃ (B : Tensor3 m (tubalRank A) p) (C : Tensor3 (tubalRank A) n p), A = tProd B C :=
  Nat.sInf_mem (tubalRank_set_nonempty A)

theorem tubalRank_le_of_eq_tProd {m n p r : ℕ} {A : Tensor3 m n p}
    (B : Tensor3 m r p) (C : Tensor3 r n p) (h : A = tProd B C) :
    tubalRank A ≤ r :=
  Nat.sInf_le ⟨B, C, h⟩

private lemma exists_tProd_pad {m s r n p : ℕ} (hs : s ≤ r)
    (B : Tensor3 m s p) (C : Tensor3 s n p) :
    ∃ (B' : Tensor3 m r p) (C' : Tensor3 r n p), tProd B C = tProd B' C' := by
  let B' : Tensor3 m r p := fun i l k ↦ if h : (l : ℕ) < s then B i ⟨l, h⟩ k else 0
  let C' : Tensor3 r n p := fun l j k ↦ if h : (l : ℕ) < s then C ⟨l, h⟩ j k else 0
  refine ⟨B', C', ?_⟩
  ext i j k
  rw [tProd_def, tProd_def, fold_apply, fold_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [bcirc_apply, unfold_apply]
  have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ ¬ (l : ℕ) < s),
      B' i l (k - q) * C' l j q = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hnl : ¬ (l : ℕ) < s := (Finset.mem_filter.mp hl).2
    simp [B', C', hnl]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin r ↦ (l : ℕ) < s),
    hzero, add_zero]
  refine Finset.sum_bij (fun (l : Fin s) _ ↦ Fin.castLE hs l) ?_ ?_ ?_ ?_
  · intro l _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
  · intro l₁ _ l₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro l hl
    exact ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro l _
    simp [B', C']

theorem tubalRank_le_iff {m n p r : ℕ} {A : Tensor3 m n p} :
    tubalRank A ≤ r ↔ ∃ (B : Tensor3 m r p) (C : Tensor3 r n p), A = tProd B C := by
  constructor
  · intro hr
    obtain ⟨B, C, hBC⟩ := exists_tProd_eq_tubalRank A
    obtain ⟨B', C', hpad⟩ := exists_tProd_pad hr B C
    exact ⟨B', C', hBC.trans hpad⟩
  · rintro ⟨B, C, h⟩
    exact tubalRank_le_of_eq_tProd B C h

theorem tubalRank_le_left {m n p : ℕ} (A : Tensor3 m n p) : tubalRank A ≤ m :=
  tubalRank_le_of_eq_tProd (idTensor m p) A (tProd_idTensor_left A).symm

theorem tubalRank_le_right {m n p : ℕ} (A : Tensor3 m n p) : tubalRank A ≤ n :=
  tubalRank_le_of_eq_tProd A (idTensor n p) (tProd_idTensor_right A).symm

theorem tubalRank_le_min {m n p : ℕ} (A : Tensor3 m n p) : tubalRank A ≤ min m n :=
  le_min (tubalRank_le_left A) (tubalRank_le_right A)

@[simp]
theorem tubalRank_zero (m n p : ℕ) : tubalRank (0 : Tensor3 m n p) = 0 :=
  Nat.eq_zero_of_le_zero (tubalRank_le_of_eq_tProd (0 : Tensor3 m 0 p) (0 : Tensor3 0 n p)
    (tProd_zero_left _).symm)

theorem eq_zero_of_tubalRank_eq_zero {m n p : ℕ} {A : Tensor3 m n p} (h : tubalRank A = 0) :
    A = 0 := by
  obtain ⟨B, C, hBC⟩ := tubalRank_le_iff.mp h.le
  rw [hBC]
  ext i j k
  rw [tProd_def, fold_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp

@[simp]
theorem tubalRank_eq_zero_iff {m n p : ℕ} {A : Tensor3 m n p} :
    tubalRank A = 0 ↔ A = 0 :=
  ⟨eq_zero_of_tubalRank_eq_zero, fun h ↦ h ▸ tubalRank_zero m n p⟩

@[simp]
theorem tubalRank_tensorTranspose {m n p : ℕ} (A : Tensor3 m n p) :
    tubalRank (tensorTranspose A) = tubalRank A := by
  have hle {a b : ℕ} (T : Tensor3 a b p) : tubalRank (tensorTranspose T) ≤ tubalRank T := by
    obtain ⟨B, C, hBC⟩ := exists_tProd_eq_tubalRank T
    refine tubalRank_le_of_eq_tProd (tensorTranspose C) (tensorTranspose B) ?_
    calc
      tensorTranspose T = tensorTranspose (tProd B C) := congrArg tensorTranspose hBC
      _ = tProd (tensorTranspose C) (tensorTranspose B) := tensorTranspose_tProd B C
  exact le_antisymm (hle A) (by simpa using hle (tensorTranspose A))

theorem tubalRank_tProd_le_left {m s n p : ℕ} (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tubalRank (tProd A B) ≤ tubalRank A := by
  obtain ⟨A₁, A₂, hA⟩ := exists_tProd_eq_tubalRank A
  refine tubalRank_le_of_eq_tProd A₁ (tProd A₂ B) ?_
  rw [← tProd_assoc, ← hA]

theorem tubalRank_tProd_le_right {m s n p : ℕ} (A : Tensor3 m s p) (B : Tensor3 s n p) :
    tubalRank (tProd A B) ≤ tubalRank B := by
  obtain ⟨B₁, B₂, hB⟩ := exists_tProd_eq_tubalRank B
  refine tubalRank_le_of_eq_tProd (tProd A B₁) B₂ ?_
  rw [tProd_assoc, ← hB]

/-- Left T-multiplication by an orthogonal tensor preserves the tensor tubal rank. -/
theorem IsOrthogonalTensor.tubalRank_tProd_left {m n p : ℕ} {Y : Tensor3 m m p}
    (hY : IsOrthogonalTensor Y) (A : Tensor3 m n p) :
    tubalRank (arxiv_2103_17259.tProd Y A) = tubalRank A := by
  refine le_antisymm (tubalRank_tProd_le_right Y A) ?_
  have hinv : A = arxiv_2103_17259.tProd (arxiv_2103_17259.tensorTranspose Y)
      (arxiv_2103_17259.tProd Y A) := by
    rw [← tProd_assoc, hY.2, tProd_idTensor_left]
  calc
    tubalRank A = tubalRank (arxiv_2103_17259.tProd (arxiv_2103_17259.tensorTranspose Y)
        (arxiv_2103_17259.tProd Y A)) := by rw [← hinv]
    _ ≤ tubalRank (arxiv_2103_17259.tProd Y A) :=
      tubalRank_tProd_le_right (arxiv_2103_17259.tensorTranspose Y)
        (arxiv_2103_17259.tProd Y A)

/-- Right T-multiplication by an orthogonal tensor preserves the tensor tubal rank. -/
theorem IsOrthogonalTensor.tubalRank_tProd_right {m n p : ℕ} {Z : Tensor3 n n p}
    (hZ : IsOrthogonalTensor Z) (A : Tensor3 m n p) :
    tubalRank (arxiv_2103_17259.tProd A Z) = tubalRank A := by
  refine le_antisymm (tubalRank_tProd_le_left A Z) ?_
  have hinv : A = arxiv_2103_17259.tProd (arxiv_2103_17259.tProd A Z)
      (arxiv_2103_17259.tensorTranspose Z) := by
    rw [tProd_assoc, hZ.1, tProd_idTensor_right]
  calc
    tubalRank A = tubalRank (arxiv_2103_17259.tProd (arxiv_2103_17259.tProd A Z)
        (arxiv_2103_17259.tensorTranspose Z)) := by rw [← hinv]
    _ ≤ tubalRank (arxiv_2103_17259.tProd A Z) :=
      tubalRank_tProd_le_left (arxiv_2103_17259.tProd A Z)
        (arxiv_2103_17259.tensorTranspose Z)

end TubalRank

end Papers.arxiv_2103_17259
