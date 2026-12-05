module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Tolosa, "Two eigenvectors for the
   price of one", arXiv:2106.13595 (v1), https://arxiv.org/abs/2106.13595. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2106_13595.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The $2 \times 2$ Case for `arXiv:2106.13595v1`

This module formalizes Section 1 (`main.tex:57-155`) and the $2 \times 2$ summary of Section 4
(`main.tex:362-372`) of Juan Tolosa, *Two eigenvectors for the price of one* (`arXiv:2106.13595v1`),
showing how eigenvectors and Jordan bases of a $2 \times 2$ matrix over a field `K` are obtained
directly from the columns and image of `A - μ • 1` without solving homogeneous linear systems.

## Main declarations

- `Papers.arxiv_2106_13595.trace_and_det_of_charpoly_eq_mul_two`: Vieta identities
  `μ₁ + μ₂ = A.trace` and `μ₁ * μ₂ = A.det` when `A.charpoly = (X - C μ₁) * (X - C μ₂)`.
- `Papers.arxiv_2106_13595.isEigenvector_col_of_charpoly_two_distinct_right`,
  `isEigenvector_col_of_charpoly_two_distinct_left`: for distinct eigenvalues `μ₁ ≠ μ₂`, every
  nonzero column of `A - μ₁ • 1` is an eigenvector for `μ₂`, and symmetrically every nonzero
  column of `A - μ₂ • 1` is an eigenvector for `μ₁`.
- `Papers.arxiv_2106_13595.span_col_eq_eigenspace_of_charpoly_two_distinct_right`: any nonzero
  column of `A - μ₁ • 1` spans the 1-dimensional eigenspace for `μ₂`.
- `Papers.arxiv_2106_13595.sub_smul_sq_eq_zero_of_charpoly_eq_sq`,
  `eigenspace_eq_top_of_eq_smul`, `jordanChain2_of_charpoly_eq_sq`: the double-eigenvalue
  dichotomy (`A = μ • 1` with 2-dimensional eigenspace vs. `A ≠ μ • 1` with 1-dimensional
  eigenspace spanned by any nonzero column of `A - μ • 1`, and length-2 Jordan chain
  `((A - μ • 1).mulVec w, w)` for any `w` outside `ker (A - μ • 1)`).
- `Papers.arxiv_2106_13595.introExample_eigenvector_six`,
  `doubleExample_jordanChain`: concrete rational examples from the paper.

## Source correspondence

- `main.tex` (`arXiv:2106.13595v1`), Section 1 (lines 57–155)
  and Section 4, $2 \times 2$ item (lines 362–372).
-/

public section

namespace Papers.arxiv_2106_13595

section CharpolyTwo

variable {K : Type*} [Field K]

/-- Expanding `(X - C μ₁) * (X - C μ₂)` into `X ^ 2 - C (μ₁ + μ₂) * X + C (μ₁ * μ₂)`. -/
private theorem X_sub_C_mul_X_sub_C (μ₁ μ₂ : K) :
    (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) =
      Polynomial.X ^ 2 - Polynomial.C (μ₁ + μ₂) * Polynomial.X + Polynomial.C (μ₁ * μ₂) := by
  simp only [map_add, map_mul]
  ring

/-- If `A.charpoly = (X - C μ₁) * (X - C μ₂)` for a $2 \times 2$ matrix `A`, then
`μ₁ + μ₂ = A.trace` and `μ₁ * μ₂ = A.det`. -/
theorem trace_and_det_of_charpoly_eq_mul_two (A : Matrix (Fin 2) (Fin 2) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)) :
    μ₁ + μ₂ = A.trace ∧ μ₁ * μ₂ = A.det := by
  have hpoly :
      Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det =
        Polynomial.X ^ 2 - Polynomial.C (μ₁ + μ₂) * Polynomial.X + Polynomial.C (μ₁ * μ₂) := by
    rw [← Matrix.charpoly_fin_two A, hcp, X_sub_C_mul_X_sub_C]
  have h0 := congr_arg (fun p : Polynomial K ↦ p.coeff 0) hpoly
  have h1 := congr_arg (fun p : Polynomial K ↦ p.coeff 1) hpoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h0 h1
  norm_num at h0 h1
  exact ⟨by linear_combination h1, h0.symm⟩

/-- If `A.charpoly = (X - C μ) ^ 2` for a $2 \times 2$ matrix `A`, then `2 * μ = A.trace` and
`μ ^ 2 = A.det`. -/
theorem trace_and_det_of_charpoly_eq_sq (A : Matrix (Fin 2) (Fin 2) K) {μ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 2) :
    2 * μ = A.trace ∧ μ ^ 2 = A.det := by
  have h := trace_and_det_of_charpoly_eq_mul_two A (by simpa [sq] using hcp)
  exact ⟨by linear_combination h.1, by linear_combination h.2⟩

/-- Explicit factorization `(A - μ₂ • 1) * (A - μ₁ • 1) = A ^ 2 - (μ₁ + μ₂) • A + (μ₁ * μ₂) • 1`. -/
theorem sub_smul_mul_sub_smul_eq (A : Matrix (Fin 2) (Fin 2) K) (μ₁ μ₂ : K) :
    (A - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)) * (A - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K)) =
      A ^ 2 - (μ₁ + μ₂) • A + (μ₁ * μ₂) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sq, add_smul,
    mul_smul, smul_sub]
  abel_nf

/-- Explicit $2 \times 2$ Cayley–Hamilton identity `A ^ 2 - A.trace • A + A.det • 1 = 0` when
`A.charpoly` splits into linear factors. -/
theorem cayley_hamilton_fin_two_of_splits (A : Matrix (Fin 2) (Fin 2) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)) :
    A ^ 2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
  obtain ⟨htr, hdet⟩ := trace_and_det_of_charpoly_eq_mul_two A hcp
  rw [← htr, ← hdet, ← sub_smul_mul_sub_smul_eq]
  exact mul_sub_smul_eq_zero_of_charpoly_eq_mul_two A hcp

end CharpolyTwo

section DistinctEigenvalues

variable {K : Type*} [Field K]

/-- For a $2 \times 2$ matrix `A` with `A.charpoly = (X - C μ₁) * (X - C μ₂)`, every nonzero
column of `A - μ₁ • 1` is an eigenvector of `A` with eigenvalue `μ₂`. -/
theorem isEigenvector_col_of_charpoly_two_distinct_right (A : Matrix (Fin 2) (Fin 2) K)
    {μ₁ μ₂ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂))
    {j : Fin 2} (hj : (A - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K)).col j ≠ 0) :
    isEigenvector A μ₂ ((A - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K)).col j) :=
  isEigenvector_col_of_sub_smul_mul_eq_zero (mul_sub_smul_eq_zero_of_charpoly_eq_mul_two A hcp) hj

/-- Symmetrically, for `A.charpoly = (X - C μ₁) * (X - C μ₂)`, every nonzero column of
`A - μ₂ • 1` is an eigenvector of `A` with eigenvalue `μ₁`. -/
theorem isEigenvector_col_of_charpoly_two_distinct_left (A : Matrix (Fin 2) (Fin 2) K)
    {μ₁ μ₂ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂))
    {j : Fin 2} (hj : (A - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)).col j ≠ 0) :
    isEigenvector A μ₁ ((A - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)).col j) := by
  rw [mul_comm] at hcp
  exact isEigenvector_col_of_charpoly_two_distinct_right A hcp hj

/-- When `A.charpoly = (X - C μ₁) * (X - C μ₂)` with `μ₁ ≠ μ₂`, the eigenspace of `μ₁` has
dimension `1`. -/
theorem finrank_eigenspace_two_distinct_left (A : Matrix (Fin 2) (Fin 2) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂))
    (hne : μ₁ ≠ μ₂) :
    Module.finrank K (Module.End.eigenspace A.mulVecLin μ₁) = 1 := by
  refine finrank_eigenspace_eq_one_of_charpoly_eq_mul A hcp ?_
  simp [sub_eq_zero, hne]

/-- When `A.charpoly = (X - C μ₁) * (X - C μ₂)` with `μ₁ ≠ μ₂`, the eigenspace of `μ₂` has
dimension `1`. -/
theorem finrank_eigenspace_two_distinct_right (A : Matrix (Fin 2) (Fin 2) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂))
    (hne : μ₁ ≠ μ₂) :
    Module.finrank K (Module.End.eigenspace A.mulVecLin μ₂) = 1 := by
  rw [mul_comm] at hcp
  exact finrank_eigenspace_two_distinct_left A hcp hne.symm

/-- When `A.charpoly = (X - C μ₁) * (X - C μ₂)` with `μ₁ ≠ μ₂`, `A - μ₁ • 1` has rank `1` and is
therefore nonzero, so it has at least one nonzero column. -/
theorem sub_smul_ne_zero_of_charpoly_two_distinct (A : Matrix (Fin 2) (Fin 2) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂))
    (hne : μ₁ ≠ μ₂) :
    A - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K) ≠ 0 := by
  intro h0
  have hrn := finrank_eigenspace_add_rank_sub_smul A μ₁
  rw [finrank_eigenspace_two_distinct_left A hcp hne, h0, Matrix.rank_zero, Fintype.card_fin] at hrn
  omega

/-- Existence of a nonzero column of `A - μ₁ • 1` when `μ₁ ≠ μ₂` are the eigenvalues of `A`. -/
theorem exists_col_ne_zero_of_charpoly_two_distinct (A : Matrix (Fin 2) (Fin 2) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂))
    (hne : μ₁ ≠ μ₂) :
    ∃ j : Fin 2, (A - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K)).col j ≠ 0 :=
  exists_col_ne_zero_of_ne_zero (sub_smul_ne_zero_of_charpoly_two_distinct A hcp hne)

/-- Any nonzero column of `A - μ₁ • 1` spans the eigenspace of `μ₂` when `μ₁ ≠ μ₂`. -/
theorem span_col_eq_eigenspace_of_charpoly_two_distinct_right (A : Matrix (Fin 2) (Fin 2) K)
    {μ₁ μ₂ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂))
    (hne : μ₁ ≠ μ₂) {j : Fin 2}
    (hj : (A - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K)).col j ≠ 0) :
    Submodule.span K ({(A - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K)).col j} : Set (Fin 2 → K)) =
      Module.End.eigenspace A.mulVecLin μ₂ := by
  have heig := (isEigenvector_iff_mem_eigenspace A μ₂ _).mp
    (isEigenvector_col_of_charpoly_two_distinct_right A hcp hj)
  exact span_singleton_eq_eigenspace_of_finrank_eq_one hj heig.2
    (finrank_eigenspace_two_distinct_right A hcp hne)

/-- Any nonzero column of `A - μ₂ • 1` spans the eigenspace of `μ₁` when `μ₁ ≠ μ₂`. -/
theorem span_col_eq_eigenspace_of_charpoly_two_distinct_left (A : Matrix (Fin 2) (Fin 2) K)
    {μ₁ μ₂ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂))
    (hne : μ₁ ≠ μ₂) {j : Fin 2}
    (hj : (A - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)).col j ≠ 0) :
    Submodule.span K ({(A - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)).col j} : Set (Fin 2 → K)) =
      Module.End.eigenspace A.mulVecLin μ₁ := by
  rw [mul_comm] at hcp
  exact span_col_eq_eigenspace_of_charpoly_two_distinct_right A hcp hne.symm hj

end DistinctEigenvalues

section DoubleEigenvalue

variable {K : Type*} [Field K]

/-- If `A.charpoly = (X - C μ) ^ 2`, then `(A - μ • 1) ^ 2 = 0`. -/
theorem sub_smul_sq_eq_zero_of_charpoly_eq_sq (A : Matrix (Fin 2) (Fin 2) K) {μ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 2) :
    (A - μ • (1 : Matrix (Fin 2) (Fin 2) K)) ^ 2 = 0 := by
  rw [sq]
  exact mul_sub_smul_eq_zero_of_charpoly_eq_mul_two A (by simpa [sq] using hcp)

/-- `A - μ • 1 = 0` holds if and only if `A = μ • 1`. -/
theorem sub_smul_eq_zero_iff_eq_smul (A : Matrix (Fin 2) (Fin 2) K) (μ : K) :
    A - μ • (1 : Matrix (Fin 2) (Fin 2) K) = 0 ↔ A = μ • 1 :=
  sub_eq_zero

/-- Case 1 (scalar multiple of the identity): if `A = μ • 1`, then the eigenspace of `μ` is all
of `Fin 2 → K` and has dimension `2`. -/
theorem eigenspace_eq_top_of_eq_smul (A : Matrix (Fin 2) (Fin 2) K) {μ : K}
    (hA : A = μ • (1 : Matrix (Fin 2) (Fin 2) K)) :
    Module.End.eigenspace A.mulVecLin μ = ⊤ ∧
      Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 2 := by
  have htop : Module.End.eigenspace A.mulVecLin μ = ⊤ := by
    ext v
    simp [hA]
  refine ⟨htop, ?_⟩
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- Conversely, if the eigenspace of `μ` for a $2 \times 2$ matrix `A` has dimension `2`, then
`A = μ • 1`. -/
theorem eq_smul_of_finrank_eigenspace_eq_two (A : Matrix (Fin 2) (Fin 2) K) {μ : K}
    (hdim : Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 2) :
    A = μ • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have htop : Module.End.eigenspace A.mulVecLin μ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [Module.finrank_pi] using hdim
  ext i j
  have hv : Pi.single j (1 : K) ∈ Module.End.eigenspace A.mulVecLin μ := by
    rw [htop]
    trivial
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv
  have hij := congr_fun hv i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.smul_apply, Matrix.one_apply] using hij

/-- When `A = μ • 1`, every nonzero vector is an eigenvector of `A` for `μ`. -/
theorem isEigenvector_of_eq_smul {A : Matrix (Fin 2) (Fin 2) K} {μ : K}
    (hA : A = μ • (1 : Matrix (Fin 2) (Fin 2) K)) {v : Fin 2 → K} (hv : v ≠ 0) :
    isEigenvector A μ v := by
  rw [isEigenvector_iff]
  refine ⟨hv, ?_⟩
  simp [hA, Matrix.smul_mulVec]

/-- When `A = μ • 1`, any two linearly independent vectors span the eigenspace of `μ`. -/
theorem span_pair_eq_eigenspace_of_eq_smul {A : Matrix (Fin 2) (Fin 2) K} {μ : K}
    (hA : A = μ • (1 : Matrix (Fin 2) (Fin 2) K)) {v₁ v₂ : Fin 2 → K}
    (hli : LinearIndependent K ![v₁, v₂]) :
    Submodule.span K ({v₁, v₂} : Set (Fin 2 → K)) = Module.End.eigenspace A.mulVecLin μ := by
  obtain ⟨htop, hdim⟩ := eigenspace_eq_top_of_eq_smul A hA
  exact span_pair_eq_of_finrank_eq_two (htop.symm ▸ trivial) (htop.symm ▸ trivial) hli hdim

/-- Case 2 (non-scalar double eigenvalue): if `A.charpoly = (X - C μ) ^ 2` and `A - μ • 1 ≠ 0`,
then the eigenspace of `μ` has dimension `1`. -/
theorem finrank_eigenspace_eq_one_of_charpoly_eq_sq_of_sub_smul_ne_zero
    (A : Matrix (Fin 2) (Fin 2) K) {μ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 2)
    (hne : A - μ • (1 : Matrix (Fin 2) (Fin 2) K) ≠ 0) :
    Module.finrank K (Module.End.eigenspace A.mulVecLin μ) = 1 := by
  have hchar : A.mulVecLin.charpoly = A.charpoly := Matrix.charpoly_toLin' A
  have hroot : A.mulVecLin.charpoly.IsRoot μ := by
    rw [hchar, hcp]
    simp
  have heig : Module.End.HasEigenvalue A.mulVecLin μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly A.mulVecLin μ).mpr hroot
  have hpos : Module.finrank K (Module.End.eigenspace A.mulVecLin μ) ≠ 0 :=
    fun h0 ↦ heig (Submodule.finrank_eq_zero.mp h0)
  have hne_top : Module.End.eigenspace A.mulVecLin μ ≠ ⊤ := by
    intro htop
    apply hne
    rw [sub_smul_eq_zero_iff_eq_smul]
    apply eq_smul_of_finrank_eigenspace_eq_two A
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hlt : Module.finrank K (Module.End.eigenspace A.mulVecLin μ) < 2 := by
    have hlt' := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
    simpa [Module.finrank_pi] using hlt'
  omega

/-- In Case 2 (`A.charpoly = (X - C μ) ^ 2` and `A - μ • 1 ≠ 0`), any nonzero column of
`A - μ • 1` is an eigenvector of `A` for `μ` and spans the eigenspace. -/
theorem isEigenvector_and_span_col_of_charpoly_eq_sq (A : Matrix (Fin 2) (Fin 2) K) {μ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 2)
    (hne : A - μ • (1 : Matrix (Fin 2) (Fin 2) K) ≠ 0)
    {j : Fin 2} (hj : (A - μ • (1 : Matrix (Fin 2) (Fin 2) K)).col j ≠ 0) :
    isEigenvector A μ ((A - μ • (1 : Matrix (Fin 2) (Fin 2) K)).col j) ∧
      Submodule.span K ({(A - μ • (1 : Matrix (Fin 2) (Fin 2) K)).col j} : Set (Fin 2 → K)) =
        Module.End.eigenspace A.mulVecLin μ := by
  have hsq : (A - μ • (1 : Matrix (Fin 2) (Fin 2) K)) *
      (A - μ • (1 : Matrix (Fin 2) (Fin 2) K)) = 0 := by
    rw [← sq]
    exact sub_smul_sq_eq_zero_of_charpoly_eq_sq A hcp
  have hev := isEigenvector_col_of_sub_smul_mul_eq_zero hsq hj
  refine ⟨hev, ?_⟩
  have hmem := ((isEigenvector_iff_mem_eigenspace A μ _).mp hev).2
  exact span_singleton_eq_eigenspace_of_finrank_eq_one hj hmem
    (finrank_eigenspace_eq_one_of_charpoly_eq_sq_of_sub_smul_ne_zero A hcp hne)

/-- When `A - μ • 1 ≠ 0`, there exists a vector `w` outside `ker (A - μ • 1)`. -/
theorem exists_mulVec_sub_smul_ne_zero (A : Matrix (Fin 2) (Fin 2) K) {μ : K}
    (hne : A - μ • (1 : Matrix (Fin 2) (Fin 2) K) ≠ 0) :
    ∃ w : Fin 2 → K, (A - μ • (1 : Matrix (Fin 2) (Fin 2) K)).mulVec w ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_col_ne_zero_of_ne_zero hne
  refine ⟨Pi.single j 1, ?_⟩
  have hcol : (A - μ • (1 : Matrix (Fin 2) (Fin 2) K)).mulVec (Pi.single j 1) =
      (A - μ • (1 : Matrix (Fin 2) (Fin 2) K)).col j := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.col, Pi.single_apply]
  rw [hcol]
  exact hj

/-- In Case 2 (`A.charpoly = (X - C μ) ^ 2`), for any vector `w` with `(A - μ • 1).mulVec w ≠ 0`,
`v = (A - μ • 1).mulVec w` is an eigenvector, `w` is a generalized eigenvector of order `2`,
`(v, w)` is a length-2 Jordan chain, and `![v, w]` is a linearly independent basis of
`Fin 2 → K`. -/
theorem jordanChain2_of_charpoly_eq_sq (A : Matrix (Fin 2) (Fin 2) K) {μ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 2)
    {w : Fin 2 → K} (hw : (A - μ • (1 : Matrix (Fin 2) (Fin 2) K)).mulVec w ≠ 0) :
    let v := (A - μ • (1 : Matrix (Fin 2) (Fin 2) K)).mulVec w
    isJordanChain2 A μ v w ∧ isGenEigenvector A μ 2 w ∧ LinearIndependent K ![v, w] ∧
      Submodule.span K ({v, w} : Set (Fin 2 → K)) = ⊤ := by
  intro v
  obtain ⟨hjc, hgen⟩ := isJordanChain2_of_sub_smul (sub_smul_sq_eq_zero_of_charpoly_eq_sq A hcp) hw
  have hli : LinearIndependent K ![v, w] := linearIndependent_jordanChain2 hjc
  have htop : Submodule.span K ({v, w} : Set (Fin 2 → K)) = ⊤ := by
    refine span_pair_eq_of_finrank_eq_two trivial trivial hli ?_
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
  exact ⟨hjc, hgen, hli, htop⟩

/-- Unified $2 \times 2$ eigenvector extraction without solving linear systems: depending on
whether `A` has distinct eigenvalues or a repeated eigenvalue with 2-dimensional or 1-dimensional
eigenspace, columns of `A - μᵢ • 1` (or any two linearly independent vectors in the scalar case)
provide spanning eigenvectors. -/
theorem twoByTwo_eigenvectors_without_solving (A : Matrix (Fin 2) (Fin 2) K) {μ₁ μ₂ : K}
    (hcp : A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)) :
    (μ₁ ≠ μ₂ →
      (∃ j₁ : Fin 2, isEigenvector A μ₁ ((A - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)).col j₁) ∧
        Submodule.span K ({(A - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)).col j₁} : Set (Fin 2 → K)) =
          Module.End.eigenspace A.mulVecLin μ₁) ∧
      (∃ j₂ : Fin 2, isEigenvector A μ₂ ((A - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K)).col j₂) ∧
        Submodule.span K ({(A - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K)).col j₂} : Set (Fin 2 → K)) =
          Module.End.eigenspace A.mulVecLin μ₂)) ∧
    (μ₁ = μ₂ → Module.finrank K (Module.End.eigenspace A.mulVecLin μ₁) = 2 →
      A = μ₁ • (1 : Matrix (Fin 2) (Fin 2) K) ∧
      ∀ v₁ v₂ : Fin 2 → K, LinearIndependent K ![v₁, v₂] →
        Submodule.span K ({v₁, v₂} : Set (Fin 2 → K)) = Module.End.eigenspace A.mulVecLin μ₁) ∧
    (μ₁ = μ₂ → Module.finrank K (Module.End.eigenspace A.mulVecLin μ₁) = 1 →
      ∃ j : Fin 2, isEigenvector A μ₁ ((A - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K)).col j) ∧
        Submodule.span K ({(A - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K)).col j} : Set (Fin 2 → K)) =
          Module.End.eigenspace A.mulVecLin μ₁) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    obtain ⟨j₁, hj₁⟩ := exists_col_ne_zero_of_charpoly_two_distinct A
      (by rwa [mul_comm] at hcp) hne.symm
    obtain ⟨j₂, hj₂⟩ := exists_col_ne_zero_of_charpoly_two_distinct A hcp hne
    exact ⟨⟨j₁, isEigenvector_col_of_charpoly_two_distinct_left A hcp hj₁,
        span_col_eq_eigenspace_of_charpoly_two_distinct_left A hcp hne hj₁⟩,
      ⟨j₂, isEigenvector_col_of_charpoly_two_distinct_right A hcp hj₂,
        span_col_eq_eigenspace_of_charpoly_two_distinct_right A hcp hne hj₂⟩⟩
  · intro _ hdim
    have hA := eq_smul_of_finrank_eigenspace_eq_two A hdim
    exact ⟨hA, fun v₁ v₂ hli ↦ span_pair_eq_eigenspace_of_eq_smul hA hli⟩
  · intro hEq hdim
    have hcp' : A.charpoly = (Polynomial.X - Polynomial.C μ₁) ^ 2 := by
      rw [hcp, ← hEq, sq]
    have hne : A - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K) ≠ 0 := by
      intro h0
      rw [sub_smul_eq_zero_iff_eq_smul] at h0
      have h2 := (eigenspace_eq_top_of_eq_smul A h0).2
      omega
    obtain ⟨j, hj⟩ := exists_col_ne_zero_of_ne_zero hne
    exact ⟨j, isEigenvector_and_span_col_of_charpoly_eq_sq A hcp' hne hj⟩

end DoubleEigenvalue

section ConcreteExamples

/-- Introductory $2 \times 2$ matrix `!![4, 1; 2, 5]` over `ℚ`. -/
@[expose] def introExampleMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  !![4, 1; 2, 5]

/-- Definitional unfolding of `introExampleMatrix`. -/
theorem introExampleMatrix_def :
    introExampleMatrix = !![(4 : ℚ), 1; 2, 5] :=
  rfl

@[simp, grind =]
theorem introExampleMatrix_apply (i j : Fin 2) :
    introExampleMatrix i j = (!![(4 : ℚ), 1; 2, 5] : Matrix (Fin 2) (Fin 2) ℚ) i j :=
  rfl

/-- Characteristic polynomial of `introExampleMatrix`: `(X - C 3) * (X - C 6)`. -/
theorem introExample_charpoly :
    introExampleMatrix.charpoly =
      (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C 6) := by
  rw [Matrix.charpoly_fin_two, X_sub_C_mul_X_sub_C]
  have htr : introExampleMatrix.trace = 9 := by
    simp [Matrix.trace, Fin.sum_univ_two, introExampleMatrix_apply]
    norm_num
  have hdet : introExampleMatrix.det = 18 := by
    simp [Matrix.det_fin_two, introExampleMatrix_apply]
    norm_num
  rw [htr, hdet]
  norm_num

/-- `![-1, 1]` is an eigenvector of `introExampleMatrix` for `3`. -/
theorem introExample_eigenvector_three :
    isEigenvector introExampleMatrix (3 : ℚ) ![-1, 1] := by
  rw [isEigenvector_iff]
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    simp at h0
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, introExampleMatrix_apply] <;>
      norm_num

/-- Column `0` of `introExampleMatrix - 3 • 1` equals `![1, 2]`. -/
theorem introExample_sub_three_col_zero :
    (introExampleMatrix - (3 : ℚ) • 1).col 0 = ![1, 2] := by
  ext i
  fin_cases i <;> simp [Matrix.col, introExampleMatrix_apply]; norm_num

/-- Column `0` of `introExampleMatrix - 3 • 1` (namely `![1, 2]`) is an eigenvector of
`introExampleMatrix` for the second eigenvalue `6`. -/
theorem introExample_eigenvector_six :
    isEigenvector introExampleMatrix (6 : ℚ) ((introExampleMatrix - (3 : ℚ) • 1).col 0) := by
  refine isEigenvector_col_of_charpoly_two_distinct_right introExampleMatrix
    introExample_charpoly ?_
  rw [introExample_sub_three_col_zero]
  intro h
  have h0 := congr_fun h 0
  simp at h0

/-- Double-eigenvalue $2 \times 2$ matrix `!![2, 1; -1, 4]` over `ℚ`. -/
@[expose] def doubleExampleMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  !![2, 1; -1, 4]

/-- Definitional unfolding of `doubleExampleMatrix`. -/
theorem doubleExampleMatrix_def :
    doubleExampleMatrix = !![(2 : ℚ), 1; -1, 4] :=
  rfl

@[simp, grind =]
theorem doubleExampleMatrix_apply (i j : Fin 2) :
    doubleExampleMatrix i j = (!![(2 : ℚ), 1; -1, 4] : Matrix (Fin 2) (Fin 2) ℚ) i j :=
  rfl

/-- Characteristic polynomial of `doubleExampleMatrix`: `(X - C 3) ^ 2`. -/
theorem doubleExample_charpoly :
    doubleExampleMatrix.charpoly = (Polynomial.X - Polynomial.C 3) ^ 2 := by
  rw [Matrix.charpoly_fin_two, sq (Polynomial.X - Polynomial.C 3), X_sub_C_mul_X_sub_C]
  have htr : doubleExampleMatrix.trace = 6 := by
    simp [Matrix.trace, Fin.sum_univ_two, doubleExampleMatrix_apply]
    norm_num
  have hdet : doubleExampleMatrix.det = 9 := by
    simp [Matrix.det_fin_two, doubleExampleMatrix_apply]
    norm_num
  rw [htr, hdet]
  norm_num

/-- Applying `doubleExampleMatrix - 3 • 1` to `w = ![1, 0]` yields `v = ![-1, -1] ≠ 0`. -/
theorem doubleExample_mulVec_basis0 :
    (doubleExampleMatrix - (3 : ℚ) • 1).mulVec ![1, 0] = ![-1, -1] ∧
      (doubleExampleMatrix - (3 : ℚ) • 1).mulVec ![1, 0] ≠ 0 := by
  have hv : (doubleExampleMatrix - (3 : ℚ) • 1).mulVec ![1, 0] = ![-1, -1] := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, doubleExampleMatrix_apply];
      norm_num
  refine ⟨hv, ?_⟩
  rw [hv]
  intro h
  have h0 := congr_fun h 0
  simp at h0

/-- For `doubleExampleMatrix` at double eigenvalue `3`, `w = ![1, 0]` and `v = ![-1, -1]` form a
length-2 Jordan chain, `w` is a generalized eigenvector of order `2`, and `![v, w]` is a linearly
independent basis of `Fin 2 → ℚ`. -/
theorem doubleExample_jordanChain :
    isJordanChain2 doubleExampleMatrix (3 : ℚ) ![-1, -1] ![1, 0] ∧
      isGenEigenvector doubleExampleMatrix (3 : ℚ) 2 ![1, 0] ∧
      LinearIndependent ℚ ![(![(-1 : ℚ), -1] : Fin 2 → ℚ), ![1, 0]] ∧
      Submodule.span ℚ ({![(-1 : ℚ), -1], ![1, 0]} : Set (Fin 2 → ℚ)) = ⊤ := by
  have h := jordanChain2_of_charpoly_eq_sq doubleExampleMatrix doubleExample_charpoly
    doubleExample_mulVec_basis0.2
  rw [doubleExample_mulVec_basis0.1] at h
  exact h

end ConcreteExamples

end Papers.arxiv_2106_13595

end
