module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, A. K. Das, R. Jana, "Bounded
   Homotopy Path Approach to Find the Solution of Linear Complementarity Problems",
   arXiv:2108.06497 (v2), https://arxiv.org/abs/2108.06497. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.PZeroMatrix
public import PaperLib.Optimization.Complementarity.ColumnRepresentative
public import PaperLib.Optimization.Complementarity.MatrixClasses
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Topology.Sequences

/-!
# Section 2 Matrix Classes and P₀-Matrix Preliminaries

This module formalizes the Section 2 matrix classes and `P₀`-matrix preliminaries from Dutta,
Das, and Jana (`arXiv:2108.06497v2`, `homotopy.tex:217-241`), building on
`PaperLib.LinearAlgebra.Matrix.MMatrix`, `PaperLib.LinearAlgebra.Matrix.PZeroMatrix`,
`PaperLib.Optimization.Complementarity.ColumnRepresentative`, and
`PaperLib.Optimization.Complementarity.MatrixClasses`:

1. **`Z`-, `K`-, and `K₀`-matrix recalls (`homotopy.tex:217`)**: `zMatrix_iff`, `kMatrix_iff`
   (`Matrix.IsNonsingularMMatrix ↔ Matrix.IsZMatrix ∧ Matrix.IsPMatrix`), and `k0Matrix_iff`
   (`Matrix.IsMMatrix ↔ Matrix.IsZMatrix ∧ Matrix.IsP0Matrix`).
2. **`P₀`-matrix recalls (``, ``)**: weak sign reversal
   (`p0Matrix_exists_ne_zero_mul_mulVec_nonneg`) and transpose closure (`p0Matrix_transpose`).
3. **`E₀^s`-matrices and nondegenerate matrices (`homotopy.tex:227-228`)**: `IsE0sMatrix`,
   `isE0sMatrix_iff`, `isNondegenerate_iff_forall_principalMinor_ne_zero`,
   `isNondegenerate_principalMinor_ne_zero`, `isNondegenerate_det_ne_zero`,
   `isNondegenerate_isUnit`, and `pMatrix_isNondegenerate`.
4. **`N̄`-matrices (closure of real `N`-matrices)**: `IsNBarMatrix`, sequential and entrywise
   limit characterizations (`isNBarMatrix_iff_seq`, `isNBarMatrix_iff_entrywise_seq`), inclusion
   of `N`-matrices (`IsNMatrix.isNBarMatrix`), inclusion in `N₀`-matrices
   (`IsNBarMatrix.isN0Matrix`), and determinant nonpositivity (`IsNBarMatrix.det_nonpos`).
5. **Almost `N`-matrices, almost `N₀`-matrices, almost `N̄`-matrices, and `N̄`-matrices of exact
   order `k`**: `IsAlmostNMatrix`, `isAlmostNMatrix_iff`, `IsAlmostNMatrix.isAlmostN0Matrix`,
   `IsAlmostN0Matrix`, `isAlmostN0Matrix_iff`, `IsAlmostNBarMatrix`, `isAlmostNBarMatrix_iff`,
   `IsAlmostNBarMatrix.not_isNBarMatrix`, `IsAlmostNBarMatrix.isAlmostN0Matrix`,
   `IsNBarMatrixOfExactOrder`, `isNBarMatrixOfExactOrder_iff`, and
   `IsNBarMatrixOfExactOrder.isN0MatrixOfExactOrder`.

## Main declarations

- `Papers.arxiv_2108_06497.zMatrix_iff`, `Papers.arxiv_2108_06497.kMatrix_iff`,
  `Papers.arxiv_2108_06497.k0Matrix_iff`.
- `Papers.arxiv_2108_06497.p0Matrix_exists_ne_zero_mul_mulVec_nonneg`,
  `Papers.arxiv_2108_06497.p0Matrix_transpose`.
- `Papers.arxiv_2108_06497.IsE0sMatrix`, `Papers.arxiv_2108_06497.isE0sMatrix_iff`.
- `Papers.arxiv_2108_06497.isNondegenerate_iff_forall_principalMinor_ne_zero`,
  `Papers.arxiv_2108_06497.isNondegenerate_principalMinor_ne_zero`,
  `Papers.arxiv_2108_06497.isNondegenerate_det_ne_zero`,
  `Papers.arxiv_2108_06497.isNondegenerate_isUnit`,
  `Papers.arxiv_2108_06497.pMatrix_isNondegenerate`.
- `Papers.arxiv_2108_06497.IsNBarMatrix`, `Papers.arxiv_2108_06497.isNBarMatrix_iff_seq`,
  `Papers.arxiv_2108_06497.isNBarMatrix_iff_entrywise_seq`,
  `Papers.arxiv_2108_06497.IsNMatrix.isNBarMatrix`,
  `Papers.arxiv_2108_06497.IsNBarMatrix.isN0Matrix`,
  `Papers.arxiv_2108_06497.IsNBarMatrix.det_nonpos`.
- `Papers.arxiv_2108_06497.IsAlmostN0Matrix`, `Papers.arxiv_2108_06497.isAlmostN0Matrix_iff`,
  `Papers.arxiv_2108_06497.IsAlmostNMatrix`, `Papers.arxiv_2108_06497.isAlmostNMatrix_iff`,
  `Papers.arxiv_2108_06497.IsAlmostNMatrix.isAlmostN0Matrix`.
- `Papers.arxiv_2108_06497.IsAlmostNBarMatrix`,
  `Papers.arxiv_2108_06497.isAlmostNBarMatrix_iff`,
  `Papers.arxiv_2108_06497.IsAlmostNBarMatrix.not_isNBarMatrix`,
  `Papers.arxiv_2108_06497.IsAlmostNBarMatrix.isAlmostN0Matrix`.
- `Papers.arxiv_2108_06497.IsNBarMatrixOfExactOrder`,
  `Papers.arxiv_2108_06497.isNBarMatrixOfExactOrder_iff`,
  `Papers.arxiv_2108_06497.IsNBarMatrixOfExactOrder.isN0MatrixOfExactOrder`.

## Source correspondence

Read against `homotopy.tex`:

- Section 2 (`homotopy.tex:217-241`):
  - `homotopy.tex:217`: `zMatrix_iff`, `kMatrix_iff`, `k0Matrix_iff`.
  - `homotopy.tex:222` (and `homotopy.tex:863`): `IsAlmostN0Matrix`, `isAlmostN0Matrix_iff`,
    `IsAlmostNMatrix`, `isAlmostNMatrix_iff`, `IsAlmostNMatrix.isAlmostN0Matrix`,
    `IsAlmostNBarMatrix`, `isAlmostNBarMatrix_iff`, `IsAlmostNBarMatrix.not_isNBarMatrix`,
    `IsAlmostNBarMatrix.isAlmostN0Matrix`.
  - `homotopy.tex:223-224` (and `homotopy.tex:987`): `IsNBarMatrixOfExactOrder`,
    `isNBarMatrixOfExactOrder_iff`, `IsNBarMatrixOfExactOrder.isN0MatrixOfExactOrder`.
  - `homotopy.tex:224`: `IsNBarMatrix`, `isNBarMatrix_iff_seq`, `isNBarMatrix_iff_entrywise_seq`,
    `IsNMatrix.isNBarMatrix`, `IsNBarMatrix.isN0Matrix`, `IsNBarMatrix.det_nonpos`.
  - `homotopy.tex:227`: `IsE0sMatrix`, `isE0sMatrix_iff`.
  - `homotopy.tex:228`: `Matrix.IsNondegenerate`,
    `isNondegenerate_iff_forall_principalMinor_ne_zero`, `isNondegenerate_principalMinor_ne_zero`,
    `isNondegenerate_det_ne_zero`, `isNondegenerate_isUnit`, `pMatrix_isNondegenerate`.
  - Lemma `` (`homotopy.tex:236-238`): `p0Matrix_exists_ne_zero_mul_mulVec_nonneg`.
  - Lemma `` (`homotopy.tex:239-241`): `p0Matrix_transpose`.
-/

public section

open Matrix
open scoped Topology

namespace Papers.arxiv_2108_06497

section MatrixClasses

/-- A square matrix `A` is a **`Z`-matrix** if and only if all of its off-diagonal entries are
nonpositive. -/
theorem zMatrix_iff {ι R : Type*} [LE R] [Zero R] {A : Matrix ι ι R} :
    A.IsZMatrix ↔ ∀ ⦃i j : ι⦄, i ≠ j → A i j ≤ 0 :=
  Matrix.isZMatrix_iff

/-- A finite real square matrix `A` is a **`K`-matrix** (nonsingular `M`-matrix) if and only if
it is both a `Z`-matrix and a `P`-matrix. -/
theorem kMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔ A.IsZMatrix ∧ A.IsPMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix

/-- A finite real square matrix `A` is a **`K₀`-matrix** (`M`-matrix) if and only if it is both
a `Z`-matrix and a `P₀`-matrix. -/
theorem k0Matrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} :
    A.IsMMatrix ↔ A.IsZMatrix ∧ A.IsP0Matrix :=
  isMMatrix_iff_isZMatrix_and_isP0Matrix

/-- Weak sign-reversal property for real `P₀`-matrices: for every nonzero `z : ι → ℝ`, there
exists an index `i` such that `z i ≠ 0` and `0 ≤ z i * (M *ᵥ z) i`. -/
theorem p0Matrix_exists_ne_zero_mul_mulVec_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsP0Matrix) {z : ι → ℝ} (hz : z ≠ 0) :
    ∃ i : ι, z i ≠ 0 ∧ 0 ≤ z i * (M *ᵥ z) i :=
  hM.exists_ne_zero_and_mul_mulVec_nonneg hz

/-- If `M` is a `P₀`-matrix, then its transpose `Mᵀ` is also a `P₀`-matrix. -/
theorem p0Matrix_transpose {ι R : Type*} [DecidableEq ι] [CommRing R] [PartialOrder R]
    {M : Matrix ι ι R} (hM : M.IsP0Matrix) : Mᵀ.IsP0Matrix :=
  hM.transpose

/-- A finite real square matrix `A : Matrix ι ι ℝ` is an **`E₀^s`-matrix** if
`x ⬝ᵥ (A *ᵥ x) = 0`, `A *ᵥ x ≥ 0`, and `x ≥ 0` imply `Aᵀ *ᵥ x ≤ 0`. -/
def IsE0sMatrix {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ,
    x ⬝ᵥ (A *ᵥ x) = 0 → (∀ i, 0 ≤ (A *ᵥ x) i) → (∀ i, 0 ≤ x i) → ∀ i, (Aᵀ *ᵥ x) i ≤ 0

/-- Logical equivalence unfolding `IsE0sMatrix`. -/
theorem isE0sMatrix_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} :
    IsE0sMatrix A ↔
      ∀ x : ι → ℝ,
        x ⬝ᵥ (A *ᵥ x) = 0 → (∀ i, 0 ≤ (A *ᵥ x) i) → (∀ i, 0 ≤ x i) → ∀ i, (Aᵀ *ᵥ x) i ≤ 0 :=
  Iff.rfl

/-- A finite real square matrix `A` is nondegenerate (in the complementarity sense) if and only
if every nonempty principal minor `A.principalMinor s` is nonzero. -/
theorem isNondegenerate_iff_forall_principalMinor_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} :
    A.IsNondegenerate ↔ ∀ s : Finset ι, s.Nonempty → A.principalMinor s ≠ 0 := by
  rw [Matrix.isNondegenerate_iff]
  constructor
  · intro hnd s hs hdet
    rw [principalMinor_def] at hdet
    let B : Matrix {i // i ∈ s} {i // i ∈ s} ℝ :=
      A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val
    obtain ⟨v, hv_ne, hBv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := B)).mpr hdet
    let x : ι → ℝ := fun i ↦ if hi : i ∈ s then v ⟨i, hi⟩ else 0
    have hx_ne : x ≠ 0 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
      refine Function.ne_iff.mpr ⟨j.1, ?_⟩
      simpa [x, j.2] using hj
    have hmul : x * (A *ᵥ x) = 0 := by
      ext i
      simp only [Pi.mul_apply, Pi.zero_apply]
      by_cases hi : i ∈ s
      · have hAx : (A *ᵥ x) i = (B *ᵥ v) ⟨i, hi⟩ := by
          have hsum : ∑ j : ι, A i j * x j = ∑ j ∈ s, A i j * x j := by
            refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ ?_).symm
            simp [x, hj]
          calc
            (A *ᵥ x) i = ∑ j : ι, A i j * x j := rfl
            _ = ∑ j ∈ s, A i j * x j := hsum
            _ = ∑ j : {j // j ∈ s}, A i j.1 * x j.1 :=
              (Finset.sum_coe_sort s fun j ↦ A i j * x j).symm
            _ = ∑ j : {j // j ∈ s}, B ⟨i, hi⟩ j * v j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [B, x, j.2]
            _ = (B *ᵥ v) ⟨i, hi⟩ := rfl
        rw [hAx, hBv, Pi.zero_apply, mul_zero]
      · simp [x, hi]
    exact hx_ne (hnd x hmul)
  · intro hpm x hmul
    by_contra hx_ne
    let s : Finset ι := Finset.univ.filter fun i ↦ x i ≠ 0
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx_ne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let B : Matrix {i // i ∈ s} {i // i ∈ s} ℝ :=
      A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val
    let v : {i // i ∈ s} → ℝ := fun i ↦ x i.1
    have hv_ne : v ≠ 0 := by
      obtain ⟨i, hi⟩ := hs
      exact Function.ne_iff.mpr ⟨⟨i, hi⟩, (Finset.mem_filter.mp hi).2⟩
    have hBv : B *ᵥ v = 0 := by
      ext i
      have hxi : x i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
      have hmul_i : x i.1 * (A *ᵥ x) i.1 = 0 := congrFun hmul i.1
      have hAxi : (A *ᵥ x) i.1 = 0 := (mul_eq_zero.mp hmul_i).resolve_left hxi
      have hsum : ∑ j : ι, A i.1 j * x j = ∑ j ∈ s, A i.1 j * x j := by
        refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ ?_).symm
        have hxj : x j = 0 := by
          by_contra hne
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [hxj]
      calc
        (B *ᵥ v) i = ∑ j : {j // j ∈ s}, A i.1 j.1 * x j.1 := rfl
        _ = ∑ j ∈ s, A i.1 j * x j := Finset.sum_coe_sort s fun j ↦ A i.1 j * x j
        _ = ∑ j : ι, A i.1 j * x j := hsum.symm
        _ = (A *ᵥ x) i.1 := rfl
        _ = 0 := hAxi
    have hdet : A.principalMinor s = 0 := by
      rw [principalMinor_def]
      exact (Matrix.exists_mulVec_eq_zero_iff (M := B)).mp ⟨v, hv_ne, hBv⟩
    exact hpm s hs hdet

/-- Every finite principal minor of a real nondegenerate matrix is nonzero. -/
theorem isNondegenerate_principalMinor_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNondegenerate) (s : Finset ι) : A.principalMinor s ≠ 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact isNondegenerate_iff_forall_principalMinor_ne_zero.mp hA s hs

/-- Every finite real nondegenerate matrix has nonzero determinant. -/
theorem isNondegenerate_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNondegenerate) : A.det ≠ 0 := by
  rw [← principalMinor_univ]
  exact isNondegenerate_principalMinor_ne_zero hA Finset.univ

/-- Every finite real nondegenerate matrix is invertible (`IsUnit A`). -/
theorem isNondegenerate_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNondegenerate) : IsUnit A :=
  A.isUnit_iff_isUnit_det.mpr (isNondegenerate_det_ne_zero hA).isUnit

/-- Every finite real `P`-matrix is nondegenerate. -/
theorem pMatrix_isNondegenerate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) : A.IsNondegenerate :=
  hA.isNondegenerate

/-- A real square matrix `A : Matrix ι ι ℝ` is an **`N̄`-matrix** if it belongs to the
closure of the set of real `N`-matrices. -/
def IsNBarMatrix {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  A ∈ closure {B : Matrix ι ι ℝ | B.IsNMatrix}

/-- Sequential limit characterization of `IsNBarMatrix` in the matrix topology. -/
theorem isNBarMatrix_iff_seq {ι : Type*} [Finite ι] [DecidableEq ι] {A : Matrix ι ι ℝ} :
    IsNBarMatrix A ↔
      ∃ seq : ℕ → Matrix ι ι ℝ,
        (∀ k, (seq k).IsNMatrix) ∧ Filter.Tendsto seq Filter.atTop (𝓝 A) := by
  have : Countable ι := Finite.to_countable
  let hfc : FirstCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℝ))
  exact @mem_closure_iff_seq_limit (Matrix ι ι ℝ) _
    (@FirstCountableTopology.frechetUrysohnSpace _ _ hfc)
    {B : Matrix ι ι ℝ | B.IsNMatrix} A

/-- Entrywise sequential limit characterization of `IsNBarMatrix`. -/
theorem isNBarMatrix_iff_entrywise_seq {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} :
    IsNBarMatrix A ↔
      ∃ seq : ℕ → Matrix ι ι ℝ,
        (∀ k, (seq k).IsNMatrix) ∧
          ∀ i j, Filter.Tendsto (fun k ↦ seq k i j) Filter.atTop (𝓝 (A i j)) := by
  rw [isNBarMatrix_iff_seq]
  refine exists_congr fun seq ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h i j ↦ ((continuous_id.matrix_elem i j).tendsto A).comp h, fun h ↦ ?_⟩
  have hpi : Filter.Tendsto (fun k i j ↦ seq k i j) Filter.atTop (𝓝 (fun i j ↦ A i j)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j
  have hof : Continuous (Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) :=
    continuous_id.matrixOf
  exact (hof.tendsto (fun i j ↦ A i j)).comp hpi

/-- Every real `N`-matrix is an `N̄`-matrix. -/
theorem IsNMatrix.isNBarMatrix {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsNMatrix) : IsNBarMatrix A :=
  subset_closure hA

/-- Every `N̄`-matrix is an `N₀`-matrix. -/
theorem IsNBarMatrix.isN0Matrix {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsNBarMatrix A) : A.IsN0Matrix := by
  rw [isN0Matrix_iff]
  intro s hs
  have hcont : Continuous (fun B : Matrix ι ι ℝ ↦ B.principalMinor s) := by
    simp_rw [principalMinor_def]
    exact (continuous_id.matrix_submatrix (Subtype.val : s → ι) Subtype.val).matrix_det
  have hclosed : IsClosed {B : Matrix ι ι ℝ | B.principalMinor s ≤ 0} :=
    isClosed_le hcont continuous_const
  have hsub : {B : Matrix ι ι ℝ | B.IsNMatrix} ⊆ {B : Matrix ι ι ℝ | B.principalMinor s ≤ 0} :=
    fun _ hB ↦ (hB.principalMinor_neg hs).le
  exact closure_minimal hsub hclosed hA

/-- Every `N̄`-matrix on a nonempty index type has nonpositive determinant. -/
theorem IsNBarMatrix.det_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsNBarMatrix A) : A.det ≤ 0 :=
  hA.isN0Matrix.det_nonpos

/-- A finite square matrix `A : Matrix ι ι R` is an **almost `N₀`-matrix** if every proper
nonempty principal minor is nonpositive while `0 < A.det`. -/
def IsAlmostN0Matrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [PartialOrder R]
    (A : Matrix ι ι R) : Prop :=
  (∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → A.principalMinor s ≤ 0) ∧ 0 < A.det

/-- Logical equivalence unfolding `IsAlmostN0Matrix`. -/
theorem isAlmostN0Matrix_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [PartialOrder R] {A : Matrix ι ι R} :
    IsAlmostN0Matrix A ↔
      (∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → A.principalMinor s ≤ 0) ∧ 0 < A.det :=
  Iff.rfl

/-- A finite square matrix `A : Matrix ι ι R` is an **almost `N`-matrix** if every proper
nonempty principal minor is strictly negative while `0 < A.det`. -/
def IsAlmostNMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [PartialOrder R]
    (A : Matrix ι ι R) : Prop :=
  (∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → A.principalMinor s < 0) ∧ 0 < A.det

/-- Logical equivalence unfolding `IsAlmostNMatrix`. -/
theorem isAlmostNMatrix_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [PartialOrder R] {A : Matrix ι ι R} :
    IsAlmostNMatrix A ↔
      (∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → A.principalMinor s < 0) ∧ 0 < A.det :=
  Iff.rfl

/-- Every almost `N`-matrix is an almost `N₀`-matrix. -/
theorem IsAlmostNMatrix.isAlmostN0Matrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [PartialOrder R] {A : Matrix ι ι R} (hA : IsAlmostNMatrix A) : IsAlmostN0Matrix A :=
  ⟨fun s hs hne ↦ (hA.1 s hs hne).le, hA.2⟩

/-- A finite real square matrix `A : Matrix ι ι ℝ` is an **almost `N̄`-matrix** if every proper
nonempty principal submatrix is an `N̄`-matrix while `0 < A.det`. -/
def IsAlmostNBarMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  (∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
    IsNBarMatrix (A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val)) ∧ 0 < A.det

/-- Logical equivalence unfolding `IsAlmostNBarMatrix`. -/
theorem isAlmostNBarMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} :
    IsAlmostNBarMatrix A ↔
      (∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
        IsNBarMatrix (A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val)) ∧ 0 < A.det :=
  Iff.rfl

/-- An almost `N̄`-matrix on a nonempty index type cannot be an `N̄`-matrix. -/
theorem IsAlmostNBarMatrix.not_isNBarMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsAlmostNBarMatrix A) : ¬ IsNBarMatrix A :=
  fun hNBar ↦ not_lt_of_ge hNBar.det_nonpos hA.2

/-- Every almost `N̄`-matrix is an almost `N₀`-matrix. -/
theorem IsAlmostNBarMatrix.isAlmostN0Matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsAlmostNBarMatrix A) : IsAlmostN0Matrix A := by
  refine ⟨fun s hs hne ↦ ?_, hA.2⟩
  obtain ⟨i, hi⟩ := hs
  have hsubN0 : (A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val).IsN0Matrix :=
    (hA.1 s ⟨i, hi⟩ hne).isN0Matrix
  rw [principalMinor_def, ← principalMinor_univ]
  exact hsubN0.principalMinor_nonpos ⟨⟨i, hi⟩, Finset.mem_univ _⟩

/-- A finite real square matrix `A : Matrix ι ι ℝ` is an **`N̄`-matrix of exact order `k`**
(`1 ≤ k ≤ n`) if every principal submatrix of order `n - k` is an `N̄`-matrix while every
principal minor of order strictly greater than `n - k` is strictly positive. -/
def IsNBarMatrixOfExactOrder {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ Fintype.card ι ∧
    (∀ s : Finset ι, s.card = Fintype.card ι - k →
      IsNBarMatrix (A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val)) ∧
    ∀ s : Finset ι, Fintype.card ι - k < s.card → 0 < A.principalMinor s

/-- Logical equivalence unfolding `IsNBarMatrixOfExactOrder`. -/
theorem isNBarMatrixOfExactOrder_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {k : ℕ} :
    IsNBarMatrixOfExactOrder A k ↔
      1 ≤ k ∧ k ≤ Fintype.card ι ∧
        (∀ s : Finset ι, s.card = Fintype.card ι - k →
          IsNBarMatrix (A.submatrix (Subtype.val : {i // i ∈ s} → ι) Subtype.val)) ∧
        ∀ s : Finset ι, Fintype.card ι - k < s.card → 0 < A.principalMinor s :=
  Iff.rfl

/-- Every `N̄`-matrix of exact order `k` is an `N₀`-matrix of exact order `k`. -/
theorem IsNBarMatrixOfExactOrder.isN0MatrixOfExactOrder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {k : ℕ} (hA : IsNBarMatrixOfExactOrder A k) :
    A.IsN0MatrixOfExactOrder k := by
  rw [isN0MatrixOfExactOrder_iff]
  exact ⟨hA.1, hA.2.1, fun s hs ↦ (hA.2.2.1 s hs).isN0Matrix, hA.2.2.2⟩

end MatrixClasses

end Papers.arxiv_2108_06497
