module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Jana, A. K. Das, "On Column
   Competent Matrices and Linear Complementarity Problem", arXiv:2108.06495v1,
   https://arxiv.org/abs/2108.06495. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.MonotoneLCP
public import Papers.arxiv_2108_06495.Defs

/-!
# Matrix-Theoretic Properties of Column Competent Matrices

This module formalizes the matrix-theoretic results of Section 3 of `arXiv:2108.06495v1`
(Theorems 3.1–3.10), including the sharp `Z`-matrix theorems of Theorem 3.6 holding for all
`Z`-matrices without any diagonal sign restriction, Xu's diagonal congruence invariance, and the
amended statements for Theorems 3.3, 3.8, and 3.10 (paired with counterexamples in
`Papers/arxiv_2108_06495/Counterexamples.lean`).

## Main declarations

- `Papers.arxiv_2108_06495.ker_hadamardMulVecMap_eq_ker_mulVec`
  (Section 3, Theorem 3.1, ``, `samplepaper.tex:L282–287`)
- `Papers.arxiv_2108_06495.IsColumnCompetent.isR0Matrix_of_isPrincipallyNondegenerate`
  (Section 3, Theorem 3.2, `samplepaper.tex:L289–294`)
- `Papers.arxiv_2108_06495.IsColumnCompetent.isLCPSolution_zero_of_isP0Matrix_of_nonpos_hadamard`
  (Section 3, Theorem 3.3, ``, `samplepaper.tex:L299–304`)
- `Papers.arxiv_2108_06495.IsColumnCompetent.isLCPSolution_zero_of_hadamard_eq_zero`
  (Section 3, Theorem 3.4, `samplepaper.tex:L315–320`)
- `Papers.arxiv_2108_06495.IsColumnCompetent.diagonal_conj`,
  `Papers.arxiv_2108_06495.IsColumnCompetent.submatrix_equiv`,
  `Papers.arxiv_2108_06495.IsColumnCompetent.permMatrix_conj`,
  `Papers.arxiv_2108_06495.IsColumnCompetent.permMatrix_conj_of_uniform_sign`
  (Section 3, Theorem 3.5 and diagonal/permutation generalizations, `samplepaper.tex:L322–330`)
- `Papers.arxiv_2108_06495.IsZMatrix.mulVec_eq_zero_of_hadamard_zero_of_abs_nonneg_of_nonpos`,
  `Papers.arxiv_2108_06495.IsZMatrix.isColumnCompetent_of_hadamard_zero_imp_abs_nonneg_nonpos`,
  `Papers.arxiv_2108_06495.exists_singular_posDiag_isZMatrix_columnCompetent_witness`
  (Section 3, Theorem 3.6, sharp pointwise and universal `Z`-matrix theorems and witness,
  `samplepaper.tex:L331–336`)
- `Papers.arxiv_2108_06495.IsPrincipallyNondegenerate.isColumnCompetent`
  (Section 3, Theorem 3.7, `samplepaper.tex:L348–368`)
- `Papers.arxiv_2108_06495.isColumnCompetent_iff_no_nonzero_principal_kernel_with_mulVec_ne_zero`
  (Section 3, Theorem 3.8, ``, `samplepaper.tex:L383–415`)
- `Papers.arxiv_2108_06495.IsColumnCompetent.principalPivotTransform`
  (Section 3, Theorem 3.9, `samplepaper.tex:L417–477`)
- `Papers.arxiv_2108_06495.IsColumnCompetent.isColumnAdequate_of_isP0Matrix`
  (Section 3, Theorem 3.10, `samplepaper.tex:L478–486`)

## Source correspondence

- `samplepaper.tex` (`arXiv:2108.06495v1`, Section 3,
  lines 280–486).

## Formalization notes

- See `Papers/arxiv_2108_06495/README.md` (`## Formalization Notes`) and
  `Papers/arxiv_2108_06495/Counterexamples.lean` for statement notes and counterexamples on
  Theorems 3.3, 3.8, and 3.10.
-/

public section

namespace Papers.arxiv_2108_06495

open scoped Matrix

section KernelAndR0

variable {ι : Type*} [Fintype ι]

/-- **Theorem 3.1** (``, `samplepaper.tex:L282–287`): If `A` is column competent and
`ψ(z) = z * (A z)` is the Hadamard product map, then `ker ψ = ker A`. -/
theorem ker_hadamardMulVecMap_eq_ker_mulVec {A : Matrix ι ι ℝ} (hA : IsColumnCompetent A) :
    {z : ι → ℝ | hadamardMulVecMap A z = 0} = {z : ι → ℝ | A *ᵥ z = 0} :=
  isColumnCompetent_iff_ker_eq.mp hA

/-- **Theorem 3.2** (`samplepaper.tex:L289–294`): Every principally nondegenerate (equivalently
nondegenerate in the sense `ker ψ = {0}`) column competent matrix `A` is an `R₀`-matrix. -/
theorem IsColumnCompetent.isR0Matrix_of_isPrincipallyNondegenerate [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hcomp : IsColumnCompetent A) (hnd : IsPrincipallyNondegenerate A) :
    A.IsR0Matrix := by
  rw [Matrix.isR0Matrix_iff]
  intro z hz
  rw [Complementarity.isLCPSolution_iff] at hz
  have hker_eq : {x : ι → ℝ | A *ᵥ x = 0} = {0} := by
    rw [← ker_hadamardMulVecMap_eq_ker_mulVec hcomp]
    exact isPrincipallyNondegenerate_iff_ker_hadamardMulVecMap_eq_zero.mp hnd
  have hAz : z ∈ {x : ι → ℝ | A *ᵥ x = 0} := by
    change A *ᵥ z = 0
    exact hcomp z fun i ↦ by simpa using hz.2.2 i
  rwa [hker_eq, Set.mem_singleton_iff] at hAz

end KernelAndR0

section ZeroLCPAndPermutations

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Theorem 3.3** (``, `samplepaper.tex:L299–304`, amended with complementarity):
If `A` is column competent and a `P₀`-matrix, and `z ≥ 0` satisfies `z_i (A z)_i ≤ 0` for all `i`
(in particular if `z_i (A z)_i = 0` for all `i`), then `(z, 0)` solves `LCP(0, A)`. -/
theorem IsColumnCompetent.isLCPSolution_zero_of_isP0Matrix_of_nonpos_hadamard [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hcomp : IsColumnCompetent A) (hP0 : A.IsP0Matrix)
    {z : ι → ℝ} (hz_nonneg : ∀ i, 0 ≤ z i) (hz_had : ∀ i, z i * (A *ᵥ z) i ≤ 0) :
    Complementarity.IsLCPSolution A 0 z ∧ A *ᵥ z = 0 := by
  have had : IsColumnAdequate A :=
    isColumnAdequate_iff_isColumnCompetent_and_isP0Matrix.mpr ⟨hcomp, hP0⟩
  have hAz : A *ᵥ z = 0 := had z hz_had
  refine ⟨?_, hAz⟩
  rw [Complementarity.isLCPSolution_iff]
  refine ⟨hz_nonneg, ?_, ?_⟩
  · intro i
    simp [hAz]
  · intro i
    simp [hAz]

/-- **Theorem 3.4** (`samplepaper.tex:L315–320`): If `A` is column competent and `z ≥ 0` satisfies
`z_i (A z)_i = 0` for all `i`, then `(z, 0)` solves `LCP(0, A)`. -/
theorem IsColumnCompetent.isLCPSolution_zero_of_hadamard_eq_zero
    {A : Matrix ι ι ℝ} (hcomp : IsColumnCompetent A)
    {z : ι → ℝ} (hz_nonneg : ∀ i, 0 ≤ z i) (hz_had : ∀ i, z i * (A *ᵥ z) i = 0) :
    Complementarity.IsLCPSolution A 0 z ∧ A *ᵥ z = 0 := by
  have hAz : A *ᵥ z = 0 := hcomp z hz_had
  refine ⟨?_, hAz⟩
  rw [Complementarity.isLCPSolution_iff]
  refine ⟨hz_nonneg, ?_, ?_⟩
  · intro i
    simp [hAz]
  · intro i
    simp [hAz]

/-- Diagonal congruence invariance (`samplepaper.tex:L322`, Xu 1999): if `A` is column competent
and `D = Matrix.diagonal d` is any diagonal matrix, then `D A Dᵀ` is column competent. -/
theorem IsColumnCompetent.diagonal_conj [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hcomp : IsColumnCompetent A) (d : ι → ℝ) :
    IsColumnCompetent (Matrix.diagonal d * A * (Matrix.diagonal d)ᵀ) := by
  intro z hz
  rw [Matrix.diagonal_transpose] at hz ⊢
  let y : ι → ℝ := Matrix.diagonal d *ᵥ z
  have hy : ∀ i, y i * (A *ᵥ y) i = 0 := by
    intro i
    have hi := hz i
    simp only [Matrix.mul_assoc] at hi
    have hdiag_i : ((Matrix.diagonal d * (A * Matrix.diagonal d)) *ᵥ z) i =
        d i * (A *ᵥ y) i := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    rw [hdiag_i] at hi
    have hyi : y i = d i * z i := by
      simp [y, Matrix.mulVec_diagonal]
    rw [hyi]
    linarith
  have hAy : A *ᵥ y = 0 := hcomp y hy
  calc
    (Matrix.diagonal d * A * Matrix.diagonal d) *ᵥ z
        = Matrix.diagonal d *ᵥ (A *ᵥ y) := by
          simp [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = 0 := by rw [hAy, Matrix.mulVec_zero]

/-- Generalization of **Theorem 3.5** (`samplepaper.tex:L323–330`): Principal relabeling
`A.submatrix e e` by any bijection `e : κ ≃ ι` preserves column competence unconditionally. -/
theorem IsColumnCompetent.submatrix_equiv {A : Matrix ι ι ℝ} (hcomp : IsColumnCompetent A)
    (e : κ ≃ ι) : IsColumnCompetent (A.submatrix e e) := by
  intro y hy
  let x : ι → ℝ := y ∘ e.symm
  have hmul : ∀ i : ι, (A *ᵥ x) i = ((A.submatrix e e) *ᵥ y) (e.symm i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, x, Function.comp_apply]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hx_had : ∀ i : ι, x i * (A *ᵥ x) i = 0 := by
    intro i
    rw [hmul i]
    simpa [x] using hy (e.symm i)
  have hAx : A *ᵥ x = 0 := hcomp x hx_had
  ext k
  have hk := congrFun hAx (e k)
  rw [hmul (e k), Equiv.symm_apply_apply] at hk
  exact hk

/-- Unconditional permutation similarity invariance for column competent matrices: if `A` is
column competent and `P` is a permutation matrix, then `P A Pᵀ` is column competent. -/
theorem IsColumnCompetent.permMatrix_conj [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hcomp : IsColumnCompetent A) (σ : Equiv.Perm ι) :
    IsColumnCompetent (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ) := by
  have hsub : σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ = A.submatrix σ σ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    simp
  rw [hsub]
  exact hcomp.submatrix_equiv σ

/-- **Theorem 3.5** (`samplepaper.tex:L323–330`): If `A` is column competent and for every `z` the
entries `z_i (A z)_i` all have the same sign (`≥ 0` for all `i` or `≤ 0` for all `i`), then
`P A Pᵀ` is column competent for any permutation matrix `P`. -/
theorem IsColumnCompetent.permMatrix_conj_of_uniform_sign [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hcomp : IsColumnCompetent A)
    (hsign : ∀ z : ι → ℝ, (∀ i, 0 ≤ z i * (A *ᵥ z) i) ∨ (∀ i, z i * (A *ᵥ z) i ≤ 0))
    (σ : Equiv.Perm ι) :
    IsColumnCompetent (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ) := by
  intro y hy
  let P : Matrix ι ι ℝ := σ.permMatrix ℝ
  have hPPt : P * Pᵀ = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      Matrix.one_apply, mul_ite, mul_one, mul_zero]
    by_cases h : i = j
    · simp [h]
    · simp [h]
  let z : ι → ℝ := Pᵀ *ᵥ y
  have hsum_zero : ∑ i : ι, z i * (A *ᵥ z) i = 0 := by
    have hquad : ∑ i : ι, z i * (A *ᵥ z) i = ∑ i : ι, y i * ((P * A * Pᵀ) *ᵥ y) i := by
      calc
        ∑ i : ι, z i * (A *ᵥ z) i = z ⬝ᵥ (A *ᵥ z) := rfl
        _ = (Pᵀ *ᵥ y) ⬝ᵥ (A *ᵥ (Pᵀ *ᵥ y)) := rfl
        _ = (y ᵥ* P) ⬝ᵥ (A *ᵥ (Pᵀ *ᵥ y)) := by rw [Matrix.mulVec_transpose]
        _ = y ⬝ᵥ (P *ᵥ (A *ᵥ (Pᵀ *ᵥ y))) := by
          rw [← Matrix.dotProduct_mulVec y P (A *ᵥ (Pᵀ *ᵥ y))]
        _ = y ⬝ᵥ ((P * A * Pᵀ) *ᵥ y) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = ∑ i : ι, y i * ((P * A * Pᵀ) *ᵥ y) i := rfl
    rw [hquad]
    exact Finset.sum_eq_zero fun i _ ↦ hy i
  have hz_had : ∀ i, z i * (A *ᵥ z) i = 0 := by
    rcases hsign z with hnonneg | hnonpos
    · exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp hsum_zero i
        (Finset.mem_univ i)
    · exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hnonpos j).mp hsum_zero i
        (Finset.mem_univ i)
  have hAz : A *ᵥ z = 0 := hcomp z hz_had
  calc
    (P * A * Pᵀ) *ᵥ y = P *ᵥ (A *ᵥ (Pᵀ *ᵥ y)) := by
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = P *ᵥ (A *ᵥ z) := rfl
    _ = 0 := by rw [hAz, Matrix.mulVec_zero]

end ZeroLCPAndPermutations

section ZMatricesAndSubmatrices

section ZMatrixResults

variable {ι : Type*} [Fintype ι]

/-- **Theorem 3.6** (pointwise form, `samplepaper.tex:L331–336`):
Let `A` be a `Z`-matrix (without any sign restriction on its diagonal entries). If `z` satisfies
`z_i (A z)_i = 0` for all `i`, `A |z| ≥ 0`, and `A z ≤ 0`, then `A z = 0`. -/
theorem IsZMatrix.mulVec_eq_zero_of_hadamard_zero_of_abs_nonneg_of_nonpos
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) {z : ι → ℝ}
    (hhad : ∀ i, z i * (A *ᵥ z) i = 0)
    (habs : ∀ i, 0 ≤ (A *ᵥ absVec z) i)
    (hnonpos : ∀ i, (A *ᵥ z) i ≤ 0) :
    A *ᵥ z = 0 := by
  classical
  ext i
  by_cases hzi : z i = 0
  · have hle : (A *ᵥ absVec z) i ≤ (A *ᵥ z) i := by
      simp only [Matrix.mulVec, dotProduct, absVec_apply]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [hzi]
      · exact mul_le_mul_of_nonpos_left (le_abs_self (z j)) ((Matrix.isZMatrix_iff.mp hZ) hij)
    exact le_antisymm (hnonpos i) (le_trans (habs i) hle)
  · exact (mul_eq_zero.mp (hhad i)).resolve_left hzi

/-- **Theorem 3.6** (`samplepaper.tex:L331–336`):
Let `A` be a `Z`-matrix. Suppose that for every vector `z`, `z_i (A z)_i = 0` for all `i` implies
`A |z| ≥ 0` and `A z ≤ 0`. Then `A` is a column competent matrix. -/
theorem IsZMatrix.isColumnCompetent_of_hadamard_zero_imp_abs_nonneg_nonpos
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix)
    (hz_sign : ∀ z : ι → ℝ,
      (∀ i, z i * (A *ᵥ z) i = 0) →
        (∀ i, 0 ≤ (A *ᵥ absVec z) i) ∧ ∀ i, (A *ᵥ z) i ≤ 0) :
    IsColumnCompetent A := by
  intro z hhad
  obtain ⟨habs, hnonpos⟩ := hz_sign z hhad
  exact IsZMatrix.mulVec_eq_zero_of_hadamard_zero_of_abs_nonneg_of_nonpos hZ hhad habs hnonpos

/-- Non-degenerate witness for **Theorem 3.6** (`samplepaper.tex:L331–336`):
The nonzero singular `Z`-matrix `A = [[1, -1], [-1, 1]]` has strictly positive diagonal entries
(`A_{i, i} = 1 > 0`), nontrivial kernel, and satisfies `(∀ i, z_i (A z)_i = 0) → A |z| ≥ 0 ∧
A z ≤ 0` for every `z ∈ ℝ²`, hence is column competent without requiring `A_{i, i} ≤ 0`. -/
theorem exists_singular_posDiag_isZMatrix_columnCompetent_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A ≠ 0 ∧ A.det = 0 ∧ A.IsZMatrix ∧ (∀ i, 0 < A i i) ∧
      (∀ z : Fin 2 → ℝ,
        (∀ i, z i * (A *ᵥ z) i = 0) →
          (∀ i, 0 ≤ (A *ᵥ absVec z) i) ∧ ∀ i, (A *ᵥ z) i ≤ 0) ∧
      IsColumnCompetent A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
  have hZ : A.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact absurd rfl hij
      · simp [A]
    · fin_cases j
      · simp [A]
      · exact absurd rfl hij
  have hsign : ∀ z : Fin 2 → ℝ,
      (∀ i, z i * (A *ᵥ z) i = 0) →
        (∀ i, 0 ≤ (A *ᵥ absVec z) i) ∧ ∀ i, (A *ᵥ z) i ≤ 0 := by
    intro z hz
    have h0 := hz 0
    have h1 := hz 1
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul] at h0 h1
    have heq : z 0 = z 1 := by nlinarith
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, absVec_apply, heq]
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, absVec_apply, heq]
    · fin_cases i
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, heq]
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, heq]
  refine ⟨A, ?_, ?_, hZ, ?_, hsign,
    IsZMatrix.isColumnCompetent_of_hadamard_zero_imp_abs_nonneg_nonpos hZ hsign⟩
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [A] at h00
  · simp [A, Matrix.det_fin_two]
  · intro i
    fin_cases i
    · simp [A]
    · simp [A]

end ZMatrixResults

section PrincipalSubmatrixResults

variable {ι : Type*} [Fintype ι]

/-- **Theorem 3.7** (`samplepaper.tex:L348–368`): Every principally nondegenerate matrix is column
competent. -/
theorem IsPrincipallyNondegenerate.isColumnCompetent [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hnd : IsPrincipallyNondegenerate A) : IsColumnCompetent A := by
  intro z hz
  by_contra hAz
  have hzne : z ≠ 0 := by
    rintro rfl
    exact hAz (Matrix.mulVec_zero A)
  let α : Finset ι := Finset.univ.filter fun i ↦ z i ≠ 0
  have hα : α.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hzne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let z_α : ↥α → ℝ := fun i ↦ z i.1
  have hzα_ne : z_α ≠ 0 := by
    obtain ⟨i, hi⟩ := hα
    intro h0
    exact (Finset.mem_filter.mp hi).2 (congrFun h0 ⟨i, hi⟩)
  have hmul : submatrixBlock A α α *ᵥ z_α = 0 := by
    ext ⟨i, hi⟩
    have hzi : z i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hAzi : (A *ᵥ z) i = 0 := (mul_eq_zero.mp (hz i)).resolve_left hzi
    simp only [Matrix.mulVec, dotProduct, submatrixBlock_apply, z_α, Pi.zero_apply]
    rw [← hAzi, Matrix.mulVec, dotProduct, Finset.sum_coe_sort α (fun x ↦ A i x * z x)]
    refine Finset.sum_subset (Finset.subset_univ (α := ι) α) fun j _ hjα ↦ ?_
    have hzj : z j = 0 := by
      by_contra hne
      exact hjα (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    simp [hzj]
  have hdet : (submatrixBlock A α α).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨z_α, hzα_ne, hmul⟩
  apply hnd α
  rw [Matrix.principalMinor_def]
  exact hdet

/-- **Theorem 3.8** (``, `samplepaper.tex:L383–415`, sharp equivalence without `z ≥ 0`):
A square real matrix `A` is column competent if and only if there is no partition `α ∪ β` and
nonzero `z` with `z_β = 0`, `A_{α, α} z_α = 0`, and `A z ≠ 0`. -/
theorem isColumnCompetent_iff_no_nonzero_principal_kernel_with_mulVec_ne_zero
    {A : Matrix ι ι ℝ} :
    IsColumnCompetent A ↔
      ¬ ∃ (α : Finset ι) (z : ι → ℝ),
        z ≠ 0 ∧ (∀ i ∉ α, z i = 0) ∧
        submatrixBlock A α α *ᵥ (fun i : ↥α ↦ z i.1) = 0 ∧ A *ᵥ z ≠ 0 := by
  classical
  constructor
  · rintro hcomp ⟨α, z, _, hz_supp, hsub, hAz⟩
    apply hAz
    refine hcomp z fun i ↦ ?_
    by_cases hi : i ∈ α
    · have hi0 := congrFun hsub ⟨i, hi⟩
      have hrow : (A *ᵥ z) i = 0 := by
        simp only [Matrix.mulVec, dotProduct, submatrixBlock_apply, Pi.zero_apply] at hi0 ⊢
        rw [← hi0, Finset.sum_coe_sort α (fun x ↦ A i x * z x)]
        symm
        refine Finset.sum_subset (Finset.subset_univ (α := ι) α) fun j _ hjα ↦ ?_
        simp [hz_supp j hjα]
      rw [hrow, mul_zero]
    · rw [hz_supp i hi, zero_mul]
  · intro hno z hz
    by_contra hAz
    have hzne : z ≠ 0 := by
      rintro rfl
      exact hAz (Matrix.mulVec_zero A)
    let α : Finset ι := Finset.univ.filter fun i ↦ z i ≠ 0
    refine hno ⟨α, z, hzne, ?_, ?_, hAz⟩
    · intro i hi
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    · ext ⟨i, hi⟩
      have hzi : z i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hAzi : (A *ᵥ z) i = 0 := (mul_eq_zero.mp (hz i)).resolve_left hzi
      simp only [Matrix.mulVec, dotProduct, submatrixBlock_apply, Pi.zero_apply]
      rw [← hAzi, Matrix.mulVec, dotProduct, Finset.sum_coe_sort α (fun x ↦ A i x * z x)]
      refine Finset.sum_subset (Finset.subset_univ (α := ι) α) fun j _ hjα ↦ ?_
      have hzj : z j = 0 := by
        by_contra hne
        exact hjα (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [hzj]

end PrincipalSubmatrixResults

end ZMatricesAndSubmatrices

section PrincipalPivotAndAdequacy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 3.9** (`samplepaper.tex:L417–477`): If `A` is column competent and both `A_{B, B}`
and the Schur complement `A / A_{B, B}` are nonsingular, then the principal pivot transform
`Complementarity.principalPivotTransform A B` is column competent. -/
theorem IsColumnCompetent.principalPivotTransform {A : Matrix ι ι ℝ} (hcomp : IsColumnCompetent A)
    {B : Set ι} [DecidablePred (· ∈ B)]
    (hunitBB : IsUnit (A.submatrix (Subtype.val : {i // i ∈ B} → ι) Subtype.val).det)
    (hunitSchur : IsUnit
      (A.submatrix (Subtype.val : {i // i ∉ B} → ι) Subtype.val -
        A.submatrix (Subtype.val : {i // i ∉ B} → ι) (Subtype.val : {i // i ∈ B} → ι) *
          (A.submatrix (Subtype.val : {i // i ∈ B} → ι) Subtype.val)⁻¹ *
          A.submatrix (Subtype.val : {i // i ∈ B} → ι) (Subtype.val : {i // i ∉ B} → ι)).det) :
    IsColumnCompetent (Complementarity.principalPivotTransform A B) := by
  intro z hz
  let A' := Complementarity.principalPivotTransform A B
  let w : ι → ℝ := A' *ᵥ z
  let u : ι → ℝ := fun i ↦ if i ∈ B then w i else z i
  let v : ι → ℝ := fun i ↦ if i ∈ B then z i else w i
  let e := Equiv.sumCompl (· ∈ B)
  let A_BB : Matrix {i // i ∈ B} {i // i ∈ B} ℝ :=
    A.submatrix (Subtype.val : {i // i ∈ B} → ι) (Subtype.val : {i // i ∈ B} → ι)
  let A_BN : Matrix {i // i ∈ B} {i // i ∉ B} ℝ :=
    A.submatrix (Subtype.val : {i // i ∈ B} → ι) (Subtype.val : {i // i ∉ B} → ι)
  let A_NB : Matrix {i // i ∉ B} {i // i ∈ B} ℝ :=
    A.submatrix (Subtype.val : {i // i ∉ B} → ι) (Subtype.val : {i // i ∈ B} → ι)
  let A_NN : Matrix {i // i ∉ B} {i // i ∉ B} ℝ :=
    A.submatrix (Subtype.val : {i // i ∉ B} → ι) (Subtype.val : {i // i ∉ B} → ι)
  have hw_comp : ((A' *ᵥ z) ∘ e) =
      Matrix.fromBlocks A_BB⁻¹ (-A_BB⁻¹ * A_BN) (A_NB * A_BB⁻¹) (A_NN - A_NB * A_BB⁻¹ * A_BN) *ᵥ
        (z ∘ e) := by
    ext k
    dsimp only [A']
    rw [Complementarity.principalPivotTransform_def]
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [e, A_BB, A_BN, A_NB, A_NN]
  have hwB : A_BB⁻¹ *ᵥ (z ∘ Subtype.val) + (-A_BB⁻¹ * A_BN) *ᵥ (z ∘ Subtype.val) =
      w ∘ Subtype.val := by
    ext i
    have hi := congrFun hw_comp (Sum.inl i)
    simp only [Function.comp_apply, e, Equiv.sumCompl_apply_inl, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Pi.add_apply] at hi ⊢
    exact hi.symm
  have hwN : (A_NB * A_BB⁻¹) *ᵥ (z ∘ Subtype.val) +
      (A_NN - A_NB * A_BB⁻¹ * A_BN) *ᵥ (z ∘ Subtype.val) = w ∘ Subtype.val := by
    ext j
    have hj := congrFun hw_comp (Sum.inr j)
    simp only [Function.comp_apply, e, Equiv.sumCompl_apply_inr, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Pi.add_apply] at hj ⊢
    exact hj.symm
  have hAuB : A_BB *ᵥ (w ∘ Subtype.val) + A_BN *ᵥ (z ∘ Subtype.val) = z ∘ Subtype.val := by
    have hmul := congrArg (A_BB *ᵥ ·) hwB
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitBB,
      Matrix.one_mulVec, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunitBB,
      Matrix.one_mul] at hmul
    ext i
    have hi := congrFun hmul i
    simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢
    linarith
  have hAuN : A_NB *ᵥ (w ∘ Subtype.val) + A_NN *ᵥ (z ∘ Subtype.val) = w ∘ Subtype.val := by
    have hsubst : A_BB⁻¹ *ᵥ (z ∘ Subtype.val) =
        w ∘ Subtype.val - (-A_BB⁻¹ * A_BN) *ᵥ (z ∘ Subtype.val) := eq_sub_of_add_eq hwB
    rw [← Matrix.mulVec_mulVec, hsubst, Matrix.mulVec_sub] at hwN
    have h1 : A_NB *ᵥ (w ∘ Subtype.val) +
        ((A_NN - A_NB * A_BB⁻¹ * A_BN) *ᵥ (z ∘ Subtype.val) -
          A_NB *ᵥ ((-A_BB⁻¹ * A_BN) *ᵥ (z ∘ Subtype.val))) = w ∘ Subtype.val := by
      ext j
      have hj := congrFun hwN j
      simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
      linarith
    have h2 : (A_NN - A_NB * A_BB⁻¹ * A_BN) *ᵥ (z ∘ Subtype.val) -
        A_NB *ᵥ ((-A_BB⁻¹ * A_BN) *ᵥ (z ∘ Subtype.val)) = A_NN *ᵥ (z ∘ Subtype.val) := by
      simp only [Matrix.sub_mulVec, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_neg,
        ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      abel
    rwa [h2] at h1
  have hAu : A *ᵥ u = v := by
    ext i
    have hsum : (A *ᵥ u) i =
        ∑ k : {x // x ∈ B} ⊕ {x // x ∉ B}, A i (e k) * u (e k) :=
      (Equiv.sum_comp e (fun x ↦ A i x * u x)).symm
    rw [hsum, Fintype.sum_sum_type]
    have hu1 : (∑ a : {x // x ∈ B}, A i a.1 * u a.1) =
        ∑ a : {x // x ∈ B}, A i a.1 * w a.1 :=
      Finset.sum_congr rfl fun a _ ↦ by simp [u, a.2]
    have hu2 : (∑ a : {x // x ∉ B}, A i a.1 * u a.1) =
        ∑ a : {x // x ∉ B}, A i a.1 * z a.1 :=
      Finset.sum_congr rfl fun a _ ↦ by simp [u, a.2]
    by_cases hi : i ∈ B
    · have hi0 := congrFun hAuB ⟨i, hi⟩
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Pi.add_apply, A_BB, A_BN,
        Matrix.submatrix_apply] at hi0
      simpa [v, hi, e, hu1, hu2] using hi0
    · have hi0 := congrFun hAuN ⟨i, hi⟩
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Pi.add_apply, A_NB, A_NN,
        Matrix.submatrix_apply] at hi0
      simpa [v, hi, e, hu1, hu2] using hi0
  have hu_had : ∀ i, u i * (A *ᵥ u) i = 0 := by
    intro i
    rw [hAu]
    by_cases hi : i ∈ B
    · simpa [u, v, hi, mul_comm] using hz i
    · simpa [u, v, hi] using hz i
  have hv0 : v = 0 := hAu ▸ hcomp u hu_had
  have hzB : (z ∘ (Subtype.val : {i // i ∈ B} → ι)) = 0 := by
    ext ⟨i, hi⟩
    have := congrFun hv0 i
    simpa [v, hi] using this
  have hwN0 : (w ∘ (Subtype.val : {i // i ∉ B} → ι)) = 0 := by
    ext ⟨i, hi⟩
    have := congrFun hv0 i
    simpa [v, hi] using this
  rw [hzB, Matrix.mulVec_zero, zero_add, hwN0] at hwN
  have hzN : (z ∘ (Subtype.val : {i // i ∉ B} → ι)) = 0 := by
    have hmul := congrArg ((A_NN - A_NB * A_BB⁻¹ * A_BN)⁻¹ *ᵥ ·) hwN
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunitSchur, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hmul
  have hz0 : z = 0 := by
    ext i
    by_cases hi : i ∈ B
    · exact congrFun hzB ⟨i, hi⟩
    · exact congrFun hzN ⟨i, hi⟩
  rw [hz0, Matrix.mulVec_zero]

/-- **Theorem 3.10** (`samplepaper.tex:L478–486`, amended with `A ∈ P₀`): Replacing `A ∈ E₀ ∩ R₀`
with `A ∈ P₀`, every column competent `P₀`-matrix is column adequate. -/
theorem IsColumnCompetent.isColumnAdequate_of_isP0Matrix {A : Matrix ι ι ℝ}
    (hcomp : IsColumnCompetent A) (hP0 : A.IsP0Matrix) : IsColumnAdequate A :=
  isColumnAdequate_iff_isColumnCompetent_and_isP0Matrix.mpr ⟨hcomp, hP0⟩

end PrincipalPivotAndAdequacy

end Papers.arxiv_2108_06495
