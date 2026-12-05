module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Segah Oztas, "Lifted MDS Codes over
   Finite Fields", arXiv:2103.16646 (v1), https://arxiv.org/abs/2103.16646. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.Coding.StreamingCode.Superregular
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.RowOperations

/-!
# Diagonal Multiplicity, Distance-Holder Matrices, and Diagonal Scaling of MDS Generators

This module formalizes the diagonal entry multiplicity functional $l(M)$, the $\mathbb{F}_4$
illustrative matrices $A = \mathrm{diag}(w, w^2, 1)$ and $B = \mathrm{diag}(w, w, 1)$,
distance-holder ($dh$) and $s$-distance-holder ($s$-$dh$) diagonal matrices, the finite-field
existence threshold $n < |F|$ for $n \times n$ distance-holder matrices, and invariance of Maximum
Distance Separable (MDS) code generator matrices and totally nonsingular matrices under nonzero row
or column scaling and nonsingular diagonal left-right multiplication $M_1 D M_2$.

## Main declarations

* `Papers.arxiv_2103_16646.diagEntryCount`: number of diagonal indices `i` of a square matrix `M`
  with `M i i = a`.
* `Papers.arxiv_2103_16646.diagMultiplicity`: maximum number $l(M)$ of identical diagonal entries
  of a square matrix `M`.
* `Papers.arxiv_2103_16646.exampleDiagMatrixA`, `Papers.arxiv_2103_16646.exampleDiagMatrixB`,
  `Papers.arxiv_2103_16646.diagMultiplicity_exampleDiagMatrixA`,
  `Papers.arxiv_2103_16646.diagMultiplicity_exampleDiagMatrixB`,
  `Papers.arxiv_2103_16646.exists_gf4_diagMultiplicity_example`: the $3 \times 3$ diagonal
  matrices $A = \mathrm{diag}(w, w^2, 1)$ and $B = \mathrm{diag}(w, w, 1)$ over $\mathbb{F}_4$ with
  $l(A) = 1$ and $l(B) = 2$.
* `Papers.arxiv_2103_16646.IsSDistanceHolderMatrix`,
  `Papers.arxiv_2103_16646.IsDistanceHolderMatrix`: $s$-distance-holder ($s$-$dh$) and
  distance-holder ($dh$) diagonal matrices with nonzero diagonal entries.
* `Papers.arxiv_2103_16646.IsDistanceHolderMatrix.card_lt_card_field`,
  `Papers.arxiv_2103_16646.exists_isDistanceHolderMatrix_iff_card_lt`: an $n \times n$
  distance-holder matrix ($n \ge 1$) over a finite field $F$ exists if and only if $n < |F|$.
* `Papers.arxiv_2103_16646.scaleRow`, `Papers.arxiv_2103_16646.scaleCol`,
  `Papers.arxiv_2103_16646.isMDS_generatedBy_scaleRow_iff`,
  `Papers.arxiv_2103_16646.isMDS_generatedBy_scaleCol_iff`,
  `Papers.arxiv_2103_16646.isTotallyNonsingular_scaleRow_iff`,
  `Papers.arxiv_2103_16646.isTotallyNonsingular_scaleCol_iff`: single-row and single-column
  nonzero scaling invariance of MDS code generator matrices and totally nonsingular matrices.
* `Papers.arxiv_2103_16646.isMonomialEquivalent_generatedBy_mul_diag`,
  `Papers.arxiv_2103_16646.isMDS_generatedBy_diag_mul_diag_iff`,
  `Papers.arxiv_2103_16646.isTotallyNonsingular_diag_mul_diag_iff`,
  `Papers.arxiv_2103_16646.isUnit_iff_forall_diag_ne_zero_of_isDiag`,
  `Papers.arxiv_2103_16646.isMDS_generatedBy_diag_mul_diag_iff_of_isUnit`,
  `Papers.arxiv_2103_16646.isTotallyNonsingular_diag_mul_diag_iff_of_isUnit`,
  `Papers.arxiv_2103_16646.linearIndependent_row_diag_mul_diag_iff_of_isUnit`: two-sided
  nonsingular diagonal scaling $M_1 D M_2$ preserves monomial equivalence, dimension, minimum
  Hamming distance, row linear independence, the MDS code generator property, and total
  nonsingularity.

## Source correspondence

* `main.tex` (`arXiv:2103.16646v1`, Section 2):
  * Definition 1 (`main.tex:112-115`): `diagEntryCount`, `diagMultiplicity`,
    `diagMultiplicity_eq_one_iff`.
  * Inline $\mathbb{F}_4$ example (`main.tex:116-128`): `exampleDiagMatrixA`, `exampleDiagMatrixB`,
    `diagMultiplicity_exampleDiagMatrixA`, `diagMultiplicity_exampleDiagMatrixB`,
    `exists_gf4_diagMultiplicity_example`.
  * Definition 2 (`main.tex:130-132`): `IsSDistanceHolderMatrix`, `IsDistanceHolderMatrix`,
    `isDistanceHolderMatrix_iff`, `exists_isDistanceHolderMatrix_iff_card_lt`.
  * Lemma 1 (``, `main.tex:137-139`): `scaleRow`, `scaleCol`,
    `isMDS_generatedBy_scaleRow_iff`, `isMDS_generatedBy_scaleCol_iff`,
    `linearIndependent_row_scaleRow_iff`, `linearIndependent_row_scaleCol_iff`,
    `isTotallyNonsingular_scaleRow_iff`, `isTotallyNonsingular_scaleCol_iff`.
  * Corollary 1 (``, `main.tex:143-145`):
    `isMonomialEquivalent_generatedBy_diag_mul_diag`, `finrank_generatedBy_diag_mul_diag`,
    `hammingMinDist_generatedBy_diag_mul_diag`, `linearIndependent_row_diag_mul_diag_iff`,
    `isMDS_generatedBy_diag_mul_diag_iff`, `isTotallyNonsingular_diag_mul_diag_iff`,
    `isUnit_iff_forall_diag_ne_zero_of_isDiag`, `isMDS_generatedBy_diag_mul_diag_iff_of_isUnit`,
    `isTotallyNonsingular_diag_mul_diag_iff_of_isUnit`,
    `linearIndependent_row_diag_mul_diag_iff_of_isUnit`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Matrix
export PaperLib.Matrix (IsTotallyNonsingular)
end Matrix

namespace Papers.arxiv_2103_16646

open Matrix TauCeti

/-! ### 1. Diagonal entry multiplicity $l(M)$ and the $\mathbb{F}_4$ example -/

section DiagMultiplicity

variable {ι R : Type*} [Fintype ι]

/-- The number of diagonal positions `j : ι` of a square matrix `M` whose diagonal entry `M j j`
equals `a`. -/
def diagEntryCount (M : Matrix ι ι R) (a : R) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : ι ↦ M j j = a).card

/-- Explicit filter-cardinality expression for `diagEntryCount`. -/
theorem diagEntryCount_def [DecidableEq R] (M : Matrix ι ι R) (a : R) :
    diagEntryCount M a = (Finset.univ.filter fun j : ι ↦ M j j = a).card := by
  unfold diagEntryCount
  congr 1
  ext j
  simp

/-- The maximum multiplicity $l(M)$ of any value among the diagonal entries of a square matrix
`M`. -/
def diagMultiplicity (M : Matrix ι ι R) : ℕ :=
  Finset.univ.sup fun i : ι ↦ diagEntryCount M (M i i)

/-- Explicit supremum formula for `diagMultiplicity`. -/
theorem diagMultiplicity_def (M : Matrix ι ι R) :
    diagMultiplicity M = Finset.univ.sup fun i : ι ↦ diagEntryCount M (M i i) := by rfl

/-- For every diagonal index `i`, the multiplicity of `M i i` on the diagonal is at most
`diagMultiplicity M`. -/
theorem diagEntryCount_diag_le_diagMultiplicity (M : Matrix ι ι R) (i : ι) :
    diagEntryCount M (M i i) ≤ diagMultiplicity M :=
  Finset.le_sup (f := fun i : ι ↦ diagEntryCount M (M i i)) (Finset.mem_univ i)

/-- For every value `a : R`, the number of times `a` occurs on the diagonal of `M` is at most
`diagMultiplicity M`. -/
theorem diagEntryCount_le_diagMultiplicity (M : Matrix ι ι R) (a : R) :
    diagEntryCount M a ≤ diagMultiplicity M := by
  classical
  by_cases h : (Finset.univ.filter fun j : ι ↦ M j j = a).Nonempty
  · obtain ⟨i, hi⟩ := h
    rw [Finset.mem_filter] at hi
    rw [← hi.2]
    exact diagEntryCount_diag_le_diagMultiplicity M i
  · have h0 : diagEntryCount M a = 0 := by
      rw [diagEntryCount_def, Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    rw [h0]
    exact Nat.zero_le _

/-- Every diagonal value occurs at least once on the diagonal. -/
theorem diagEntryCount_diag_pos (M : Matrix ι ι R) (i : ι) :
    0 < diagEntryCount M (M i i) := by
  classical
  rw [diagEntryCount_def]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

/-- Every diagonal multiplicity is bounded above by the matrix dimension `Fintype.card ι`. -/
theorem diagEntryCount_le_card (M : Matrix ι ι R) (a : R) :
    diagEntryCount M a ≤ Fintype.card ι := by
  classical
  rw [diagEntryCount_def]
  exact Finset.card_filter_le _ _

/-- The maximum diagonal multiplicity $l(M)$ is at most `Fintype.card ι`. -/
theorem diagMultiplicity_le_card (M : Matrix ι ι R) :
    diagMultiplicity M ≤ Fintype.card ι :=
  Finset.sup_le fun i _ ↦ diagEntryCount_le_card M (M i i)

/-- On a nonempty index type, $l(M)$ is strictly positive. -/
theorem diagMultiplicity_pos [Nonempty ι] (M : Matrix ι ι R) :
    0 < diagMultiplicity M := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (diagEntryCount_diag_pos M i).trans_le (diagEntryCount_diag_le_diagMultiplicity M i)

/-- The diagonal multiplicity $l(M)$ vanishes if and only if the index type is empty. -/
@[simp]
theorem diagMultiplicity_eq_zero_iff (M : Matrix ι ι R) :
    diagMultiplicity M = 0 ↔ IsEmpty ι := by
  constructor
  · intro h
    by_contra hne
    rw [not_isEmpty_iff] at hne
    exact (diagMultiplicity_pos M).ne' h
  · intro h
    have hempty : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty_iff.mpr h
    rw [diagMultiplicity_def, hempty, Finset.sup_empty, bot_eq_zero]

/-- On a nonempty index type, some diagonal entry attains the maximum multiplicity
`diagMultiplicity M`. -/
theorem exists_diagEntryCount_eq_diagMultiplicity [Nonempty ι] (M : Matrix ι ι R) :
    ∃ i : ι, diagEntryCount M (M i i) = diagMultiplicity M := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : ι ↦ diagEntryCount M (M i i))
  exact ⟨i, hi.symm⟩

/-- Transposing a matrix preserves its diagonal multiplicity $l(M)$. -/
@[simp]
theorem diagMultiplicity_transpose (M : Matrix ι ι R) :
    diagMultiplicity Mᵀ = diagMultiplicity M := by rfl

/-- Symmetric reindexing along an equivalence preserves diagonal entry counts. -/
@[simp]
theorem diagEntryCount_submatrix_equiv {κ : Type*} [Fintype κ] (M : Matrix ι ι R) (e : κ ≃ ι)
    (a : R) :
    diagEntryCount (M.submatrix e e) a = diagEntryCount M a := by
  classical
  rw [diagEntryCount_def, diagEntryCount_def]
  refine Finset.card_bij (fun k _ ↦ e k) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ e.injective h)
    (fun i hi ↦ ⟨e.symm i, ?_, e.apply_symm_apply i⟩)
  · rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hk.2⟩
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, by simpa using hi.2⟩

/-- Symmetric reindexing along an equivalence preserves `diagMultiplicity`. -/
@[simp]
theorem diagMultiplicity_submatrix_equiv {κ : Type*} [Fintype κ] (M : Matrix ι ι R) (e : κ ≃ ι) :
    diagMultiplicity (M.submatrix e e) = diagMultiplicity M := by
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
  · rw [diagEntryCount_submatrix_equiv]
    exact diagEntryCount_diag_le_diagMultiplicity M (e k)
  · have h := diagEntryCount_diag_le_diagMultiplicity (M.submatrix e e) (e.symm i)
    simpa [diagEntryCount_submatrix_equiv] using h

/-- For a diagonal matrix `Matrix.diagonal d`, `diagEntryCount (Matrix.diagonal d) a` counts the
indices `j` with `d j = a`. -/
theorem diagEntryCount_diagonal [DecidableEq ι] [DecidableEq R] [Zero R] (d : ι → R) (a : R) :
    diagEntryCount (Matrix.diagonal d) a = (Finset.univ.filter fun j : ι ↦ d j = a).card := by
  rw [diagEntryCount_def]
  simp

/-- On a nonempty index type, `diagMultiplicity M = 1` if and only if all diagonal entries of `M`
are pairwise distinct (`Function.Injective M.diag`). -/
theorem diagMultiplicity_eq_one_iff [Nonempty ι] (M : Matrix ι ι R) :
    diagMultiplicity M = 1 ↔ Function.Injective M.diag := by
  classical
  constructor
  · intro h i j hij
    have hle : (Finset.univ.filter fun k : ι ↦ M k k = M i i).card ≤ 1 := by
      have h1 := diagEntryCount_diag_le_diagMultiplicity M i
      rwa [diagEntryCount_def, h] at h1
    have hi : i ∈ Finset.univ.filter fun k : ι ↦ M k k = M i i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have hj : j ∈ Finset.univ.filter fun k : ι ↦ M k k = M i i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij.symm⟩
    exact Finset.card_le_one.mp hle i hi j hj
  · intro hinj
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (diagMultiplicity_pos M)
    rw [diagEntryCount_def, Finset.card_le_one]
    intro j hj k hk
    rw [Finset.mem_filter] at hj hk
    exact hinj (hj.2.trans hk.2.symm)

end DiagMultiplicity

section GF4Example

/-- The $3 \times 3$ diagonal matrix $A = \mathrm{diag}(w, w^2, 1)$ illustrating $l(A) = 1$. -/
def exampleDiagMatrixA {R : Type*} [Zero R] [One R] [Pow R ℕ] (w : R) :
    Matrix (Fin 3) (Fin 3) R := Matrix.diagonal ![w, w ^ 2, 1]

/-- The $3 \times 3$ diagonal matrix $B = \mathrm{diag}(w, w, 1)$ illustrating $l(B) = 2$. -/
def exampleDiagMatrixB {R : Type*} [Zero R] [One R] (w : R) :
    Matrix (Fin 3) (Fin 3) R := Matrix.diagonal ![w, w, 1]

/-- When $w$, $w^2$, and $1$ are pairwise distinct, the matrix $A = \mathrm{diag}(w, w^2, 1)$ has
diagonal multiplicity $l(A) = 1$. -/
theorem diagMultiplicity_exampleDiagMatrixA {R : Type*} [Zero R] [One R] [Pow R ℕ] {w : R}
    (hw1 : w ≠ 1) (hw2 : w ^ 2 ≠ w) (hw21 : w ^ 2 ≠ 1) :
    diagMultiplicity (exampleDiagMatrixA w) = 1 := by
  rw [diagMultiplicity_eq_one_iff]
  intro i j hij
  simp only [exampleDiagMatrixA, diag_diagonal] at hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hw2 hij.symm).elim
    | exact (hw2 hij).elim
    | exact (hw1 hij).elim
    | exact (hw1 hij.symm).elim
    | exact (hw21 hij).elim
    | exact (hw21 hij.symm).elim

/-- When $w \neq 1$, the matrix $B = \mathrm{diag}(w, w, 1)$ has diagonal multiplicity
$l(B) = 2$. -/
theorem diagMultiplicity_exampleDiagMatrixB {R : Type*} [Zero R] [One R] {w : R} (hw1 : w ≠ 1) :
    diagMultiplicity (exampleDiagMatrixB w) = 2 := by
  classical
  have h0 : diagEntryCount (exampleDiagMatrixB w) w = 2 := by
    rw [exampleDiagMatrixB, diagEntryCount_diagonal]
    have hflt : (Finset.univ.filter fun j : Fin 3 ↦ (![w, w, 1] : Fin 3 → R) j = w) = {0, 1} := by
      ext j; fin_cases j <;> simp [hw1.symm]
    rw [hflt]; decide
  have h2 : diagEntryCount (exampleDiagMatrixB w) 1 = 1 := by
    rw [exampleDiagMatrixB, diagEntryCount_diagonal]
    have hflt : (Finset.univ.filter fun j : Fin 3 ↦ (![w, w, 1] : Fin 3 → R) j = 1) = {2} := by
      ext j; fin_cases j <;> simp [hw1]
    rw [hflt]; decide
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
  · fin_cases i
    · change diagEntryCount (exampleDiagMatrixB w) w ≤ 2; omega
    · change diagEntryCount (exampleDiagMatrixB w) w ≤ 2; omega
    · change diagEntryCount (exampleDiagMatrixB w) 1 ≤ 2; omega
  · have hle := diagEntryCount_diag_le_diagMultiplicity (exampleDiagMatrixB w) 0
    change diagEntryCount (exampleDiagMatrixB w) w ≤ _ at hle; omega

/-- Over the finite field $\mathbb{F}_4 = \mathrm{GaloisField}\ 2\ 2$, there exists a primitive
element $w \in \mathbb{F}_4 \setminus \{0, 1\}$ such that $A = \mathrm{diag}(w, w^2, 1)$ satisfies
$l(A) = 1$ and $B = \mathrm{diag}(w, w, 1)$ satisfies $l(B) = 2$. -/
theorem exists_gf4_diagMultiplicity_example :
    ∃ w : GaloisField 2 2,
      w ≠ 0 ∧ w ≠ 1 ∧ w ^ 2 ≠ w ∧ w ^ 2 ≠ 1 ∧
        diagMultiplicity (exampleDiagMatrixA w) = 1 ∧
        diagMultiplicity (exampleDiagMatrixB w) = 2 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]; norm_num
  have hsub : ({0, 1} : Finset (GaloisField 2 2)).card <
      (Finset.univ : Finset (GaloisField 2 2)).card := by
    rw [Finset.card_univ, hcard]; exact (Finset.card_le_two).trans_lt (by norm_num)
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  rcases hw with ⟨hw0, hw1⟩
  have hw2w : w ^ 2 ≠ w := fun h ↦ by
    have h' : w * (w - 1) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').elim hw0 (fun h1 ↦ hw1 (sub_eq_zero.mp h1))
  have hw21 : w ^ 2 ≠ 1 := fun h ↦ by
    have h20 : (2 : GaloisField 2 2) = 0 := by
      change algebraMap (ZMod 2) (GaloisField 2 2) (2 : ZMod 2) = 0
      exact map_zero (algebraMap (ZMod 2) (GaloisField 2 2))
    have h1 : (w - 1) * (w + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h1 with hsub | hadd
    · exact hw1 (sub_eq_zero.mp hsub)
    · exact hw1 (by linear_combination hadd - h20)
  exact ⟨w, hw0, hw1, hw2w, hw21,
    diagMultiplicity_exampleDiagMatrixA hw1 hw2w hw21,
    diagMultiplicity_exampleDiagMatrixB hw1⟩

end GF4Example

/-! ### 2. Distance-holder ($dh$) and $s$-distance-holder ($s$-$dh$) matrices -/

section DistanceHolder

variable {ι R : Type*} [Fintype ι]

/-- An $n \times n$ matrix `M` is an **$s$-distance holder matrix** ($s$-$dh$ matrix) if `M` is
diagonal, every diagonal entry is nonzero, and the maximum diagonal entry multiplicity is
`diagMultiplicity M = s`. -/
def IsSDistanceHolderMatrix [Zero R] (M : Matrix ι ι R) (s : ℕ) : Prop :=
  M.IsDiag ∧ (∀ i : ι, M i i ≠ 0) ∧ diagMultiplicity M = s

/-- Defining conjunction for `IsSDistanceHolderMatrix`. -/
theorem isSDistanceHolderMatrix_def [Zero R] (M : Matrix ι ι R) (s : ℕ) :
    IsSDistanceHolderMatrix M s ↔ M.IsDiag ∧ (∀ i : ι, M i i ≠ 0) ∧ diagMultiplicity M = s :=
  Iff.rfl

/-- An $n \times n$ matrix `M` is a **distance holder matrix** ($dh$ matrix) if it is a
$1$-distance holder matrix, i.e., `M` is diagonal with pairwise distinct nonzero diagonal entries
and `diagMultiplicity M = 1`. -/
def IsDistanceHolderMatrix [Zero R] (M : Matrix ι ι R) : Prop :=
  IsSDistanceHolderMatrix M 1

/-- Defining characterization of `IsDistanceHolderMatrix` as `IsSDistanceHolderMatrix M 1`. -/
theorem isDistanceHolderMatrix_def [Zero R] (M : Matrix ι ι R) :
    IsDistanceHolderMatrix M ↔ IsSDistanceHolderMatrix M 1 := Iff.rfl

/-- Expanded conjunction for `IsDistanceHolderMatrix`. -/
theorem isDistanceHolderMatrix_iff_isDiag_and_ne_zero_and_diagMultiplicity [Zero R]
    (M : Matrix ι ι R) :
    IsDistanceHolderMatrix M ↔ M.IsDiag ∧ (∀ i : ι, M i i ≠ 0) ∧ diagMultiplicity M = 1 :=
  Iff.rfl

/-- Every $s$-distance holder matrix is diagonal. -/
theorem IsSDistanceHolderMatrix.isDiag [Zero R] {M : Matrix ι ι R} {s : ℕ}
    (hM : IsSDistanceHolderMatrix M s) : M.IsDiag := hM.1

/-- Every diagonal entry of an $s$-distance holder matrix is nonzero. -/
theorem IsSDistanceHolderMatrix.diag_ne_zero [Zero R] {M : Matrix ι ι R} {s : ℕ}
    (hM : IsSDistanceHolderMatrix M s) (i : ι) : M i i ≠ 0 := hM.2.1 i

/-- The diagonal multiplicity of an $s$-distance holder matrix equals `s`. -/
theorem IsSDistanceHolderMatrix.diagMultiplicity_eq [Zero R] {M : Matrix ι ι R} {s : ℕ}
    (hM : IsSDistanceHolderMatrix M s) : diagMultiplicity M = s := hM.2.2

/-- Every $s$-distance holder matrix is equal to `Matrix.diagonal M.diag`. -/
theorem IsSDistanceHolderMatrix.diagonal_diag [DecidableEq ι] [Zero R] {M : Matrix ι ι R} {s : ℕ}
    (hM : IsSDistanceHolderMatrix M s) : Matrix.diagonal M.diag = M :=
  hM.isDiag.diagonal_diag

/-- Every distance holder matrix is diagonal. -/
theorem IsDistanceHolderMatrix.isDiag [Zero R] {M : Matrix ι ι R}
    (hM : IsDistanceHolderMatrix M) : M.IsDiag := hM.1

/-- Every diagonal entry of a distance holder matrix is nonzero. -/
theorem IsDistanceHolderMatrix.diag_ne_zero [Zero R] {M : Matrix ι ι R}
    (hM : IsDistanceHolderMatrix M) (i : ι) : M i i ≠ 0 := hM.2.1 i

/-- The diagonal multiplicity of a distance holder matrix is `1`. -/
theorem IsDistanceHolderMatrix.diagMultiplicity_eq [Zero R] {M : Matrix ι ι R}
    (hM : IsDistanceHolderMatrix M) : diagMultiplicity M = 1 := hM.2.2

/-- The index type of a distance holder matrix is necessarily nonempty (since $l(M) = 1 \neq 0$). -/
theorem IsDistanceHolderMatrix.nonempty [Zero R] {M : Matrix ι ι R}
    (hM : IsDistanceHolderMatrix M) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : diagMultiplicity M = 0 := (diagMultiplicity_eq_zero_iff M).mpr h
  exact one_ne_zero (hM.diagMultiplicity_eq.symm.trans h0)

/-- The diagonal entries of a distance holder matrix are pairwise distinct. -/
theorem IsDistanceHolderMatrix.injective_diag [Zero R] {M : Matrix ι ι R}
    (hM : IsDistanceHolderMatrix M) : Function.Injective M.diag := by
  have := hM.nonempty
  exact (diagMultiplicity_eq_one_iff M).mp hM.diagMultiplicity_eq

/-- On a nonempty index type, `M` is a distance holder matrix if and only if `M` is diagonal, all
diagonal entries are nonzero, and `M.diag` is injective. -/
theorem isDistanceHolderMatrix_iff [Nonempty ι] [Zero R] {M : Matrix ι ι R} :
    IsDistanceHolderMatrix M ↔
      M.IsDiag ∧ (∀ i : ι, M i i ≠ 0) ∧ Function.Injective M.diag := by
  rw [isDistanceHolderMatrix_iff_isDiag_and_ne_zero_and_diagMultiplicity,
    diagMultiplicity_eq_one_iff]

/-- On a nonempty index type, `Matrix.diagonal d` is a distance holder matrix if and only if every
`d i` is nonzero and `d` is injective. -/
@[simp]
theorem isDistanceHolderMatrix_diagonal_iff [DecidableEq ι] [Nonempty ι] [Zero R] {d : ι → R} :
    IsDistanceHolderMatrix (Matrix.diagonal d) ↔
      (∀ i : ι, d i ≠ 0) ∧ Function.Injective d := by
  rw [isDistanceHolderMatrix_iff]
  simp [Matrix.isDiag_diagonal]

end DistanceHolder

section DistanceHolderField

variable {ι F : Type*} [Field F]

/-- The unit vector of diagonal entries of a matrix with nonzero diagonal entries. -/
def diagUnits {M : Matrix ι ι F} (hM : ∀ i : ι, M i i ≠ 0) : ι → Fˣ :=
  fun i ↦ Units.mk0 (M i i) (hM i)

@[simp]
theorem coe_diagUnits_apply {M : Matrix ι ι F} (hM : ∀ i : ι, M i i ≠ 0) (i : ι) :
    (diagUnits hM i : F) = M i i := by rfl

variable [Fintype ι]

/-- Over a field, every $s$-distance holder matrix has nonzero determinant. -/
theorem IsSDistanceHolderMatrix.det_ne_zero [DecidableEq ι] {M : Matrix ι ι F} {s : ℕ}
    (hM : IsSDistanceHolderMatrix M s) : M.det ≠ 0 := by
  rw [← hM.diagonal_diag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hM.diag_ne_zero i

/-- Over a field, every $s$-distance holder matrix is invertible (`IsUnit M`). -/
theorem IsSDistanceHolderMatrix.isUnit [DecidableEq ι] {M : Matrix ι ι F} {s : ℕ}
    (hM : IsSDistanceHolderMatrix M s) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr hM.det_ne_zero.isUnit

/-- Over a field, every distance holder matrix has nonzero determinant. -/
theorem IsDistanceHolderMatrix.det_ne_zero [DecidableEq ι] {M : Matrix ι ι F}
    (hM : IsDistanceHolderMatrix M) : M.det ≠ 0 :=
  IsSDistanceHolderMatrix.det_ne_zero hM

/-- Over a field, every distance holder matrix is invertible (`IsUnit M`). -/
theorem IsDistanceHolderMatrix.isUnit [DecidableEq ι] {M : Matrix ι ι F}
    (hM : IsDistanceHolderMatrix M) : IsUnit M :=
  IsSDistanceHolderMatrix.isUnit hM

/-- Over a finite field `F`, the dimension `Fintype.card ι` of any distance holder matrix `M` is at
most `Nat.card Fˣ = Fintype.card F - 1`. -/
theorem IsDistanceHolderMatrix.card_le_card_units [Finite F] {M : Matrix ι ι F}
    (hM : IsDistanceHolderMatrix M) : Fintype.card ι ≤ Nat.card Fˣ := by
  classical
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  refine Fintype.card_le_of_injective (diagUnits hM.diag_ne_zero) ?_
  intro i j hij
  exact hM.injective_diag (congrArg Units.val hij)

/-- Over a finite field `F`, the existence of an `ι × ι` distance holder matrix forces
`Fintype.card ι < Fintype.card F` (i.e. $n < p^t$). -/
theorem IsDistanceHolderMatrix.card_lt_card_field [Fintype F] {M : Matrix ι ι F}
    (hM : IsDistanceHolderMatrix M) : Fintype.card ι < Fintype.card F := by
  classical
  have hle := hM.card_le_card_units
  rw [Nat.card_eq_fintype_card, Fintype.card_units] at hle
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  omega

/-- On a nonempty finite index type `ι` over a finite field `F`, an `ι × ι` distance holder matrix
exists if and only if `Fintype.card ι < Fintype.card F`. -/
theorem exists_isDistanceHolderMatrix_iff_card_lt [Nonempty ι] [Fintype F] :
    (∃ M : Matrix ι ι F, IsDistanceHolderMatrix M) ↔ Fintype.card ι < Fintype.card F := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    exact hM.card_lt_card_field
  · intro hlt
    have hle : Fintype.card ι ≤ Fintype.card Fˣ := by
      rw [Fintype.card_units]
      omega
    obtain ⟨f, hf⟩ := (Function.Embedding.nonempty_iff_card_le).mpr hle
    refine ⟨Matrix.diagonal fun i ↦ (f i : F), ?_⟩
    rw [isDistanceHolderMatrix_diagonal_iff]
    exact ⟨fun i ↦ (f i).ne_zero, fun i j hij ↦ hf (Units.ext hij)⟩

end DistanceHolderField

/-! ### 3. Diagonal scaling and invariance of MDS code generator matrices -/

section DiagonalScaling

variable {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]

/-- Multiplying a matrix `D` on the right by a diagonal matrix `M₂` with nonzero diagonal entries
transforms the generated code `D.generatedBy` by the coordinatewise monomial equivalence
`TauCeti.monomialEquiv (diagUnits hM₂) (Equiv.refl ι)`. -/
theorem generatedBy_mul_diag_eq_map_monomialEquiv (D : Matrix κ ι F) {M₂ : Matrix ι ι F}
    (hdiag : M₂.IsDiag) (hM₂ : ∀ j : ι, M₂ j j ≠ 0) :
    (D * M₂).generatedBy =
      D.generatedBy.map (monomialEquiv (diagUnits hM₂) (Equiv.refl ι)).toLinearMap := by
  classical
  have hM₂_eq : M₂ = Matrix.diagonal M₂.diag := hdiag.diagonal_diag.symm
  ext x
  rw [Submodule.mem_map_equiv, Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
  refine exists_congr fun a ↦ ?_
  have hDM₂ : a ᵥ* (D * M₂) = a ᵥ* (D * Matrix.diagonal M₂.diag) := by
    rw [← hM₂_eq]
  rw [hDM₂, ← Matrix.vecMul_vecMul]
  constructor
  · intro h
    ext j
    have hj := congrFun h j
    rw [Matrix.vecMul_diagonal, Matrix.diag_apply] at hj
    simp only [monomialEquiv_symm_apply, Equiv.refl_apply, Units.val_inv_eq_inv_val,
      coe_diagUnits_apply]
    rw [← hj, mul_comm ((M₂ j j)⁻¹), mul_assoc, mul_inv_cancel₀ (hM₂ j), mul_one]
  · intro h
    ext j
    have hj := congrFun h j
    simp only [monomialEquiv_symm_apply, Equiv.refl_apply, Units.val_inv_eq_inv_val,
      coe_diagUnits_apply] at hj
    rw [Matrix.vecMul_diagonal, Matrix.diag_apply, hj, mul_right_comm,
      inv_mul_cancel₀ (hM₂ j), one_mul]

/-- Right multiplication of a generator matrix `D` by a nonsingular diagonal matrix `M₂` yields a
monomially equivalent linear code. -/
theorem isMonomialEquivalent_generatedBy_mul_diag (D : Matrix κ ι F) {M₂ : Matrix ι ι F}
    (hdiag : M₂.IsDiag) (hM₂ : ∀ j : ι, M₂ j j ≠ 0) :
    IsMonomialEquivalent D.generatedBy (D * M₂).generatedBy :=
  isMonomialEquivalent_iff.mpr
    ⟨diagUnits hM₂, Equiv.refl ι, (generatedBy_mul_diag_eq_map_monomialEquiv D hdiag hM₂).symm⟩

/-- Two-sided multiplication of a generator matrix `D` by nonsingular diagonal matrices `M₁` and
`M₂` yields a monomially equivalent linear code. -/
theorem isMonomialEquivalent_generatedBy_diag_mul_diag (D : Matrix κ ι F)
    {M₁ : Matrix κ κ F} {M₂ : Matrix ι ι F}
    (hdiag₁ : M₁.IsDiag) (hM₁ : ∀ r : κ, M₁ r r ≠ 0)
    (hdiag₂ : M₂.IsDiag) (hM₂ : ∀ j : ι, M₂ j j ≠ 0) :
    IsMonomialEquivalent D.generatedBy (M₁ * D * M₂).generatedBy := by
  classical
  have hunit₁ : IsUnit M₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, ← hdiag₁.diagonal_diag, Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hM₁ r).isUnit
  have hleft : (M₁ * D).generatedBy = D.generatedBy :=
    Matrix.generatedBy_mul_eq_of_isUnit M₁ D hunit₁
  rw [← hleft]
  exact isMonomialEquivalent_generatedBy_mul_diag (M₁ * D) hdiag₂ hM₂

/-- Two-sided multiplication of a generator matrix `D` by nonsingular diagonal matrices `M₁` and
`M₂` preserves the code dimension `Module.finrank`. -/
theorem finrank_generatedBy_diag_mul_diag (D : Matrix κ ι F)
    {M₁ : Matrix κ κ F} {M₂ : Matrix ι ι F}
    (hdiag₁ : M₁.IsDiag) (hM₁ : ∀ r : κ, M₁ r r ≠ 0)
    (hdiag₂ : M₂.IsDiag) (hM₂ : ∀ j : ι, M₂ j j ≠ 0) :
    Module.finrank F (M₁ * D * M₂).generatedBy = Module.finrank F D.generatedBy :=
  (isMonomialEquivalent_generatedBy_diag_mul_diag D hdiag₁ hM₁ hdiag₂ hM₂).finrank_eq.symm

/-- Two-sided multiplication of a generator matrix `D` by nonsingular diagonal matrices `M₁` and
`M₂` preserves the minimum Hamming distance of the generated code. -/
theorem hammingMinDist_generatedBy_diag_mul_diag [DecidableEq F] (D : Matrix κ ι F)
    {M₁ : Matrix κ κ F} {M₂ : Matrix ι ι F}
    (hdiag₁ : M₁.IsDiag) (hM₁ : ∀ r : κ, M₁ r r ≠ 0)
    (hdiag₂ : M₂.IsDiag) (hM₂ : ∀ j : ι, M₂ j j ≠ 0) :
    ((M₁ * D * M₂).generatedBy : Set (ι → F)).hammingMinDist =
      (D.generatedBy : Set (ι → F)).hammingMinDist :=
  (isMonomialEquivalent_generatedBy_diag_mul_diag D hdiag₁ hM₁ hdiag₂ hM₂).hammingMinDist_eq.symm

/-- Two-sided multiplication of a generator matrix `D` by nonsingular diagonal matrices `M₁` and
`M₂` preserves linear independence of the rows. -/
theorem linearIndependent_row_diag_mul_diag_iff (D : Matrix κ ι F)
    {M₁ : Matrix κ κ F} {M₂ : Matrix ι ι F}
    (hdiag₁ : M₁.IsDiag) (hM₁ : ∀ r : κ, M₁ r r ≠ 0)
    (hdiag₂ : M₂.IsDiag) (hM₂ : ∀ j : ι, M₂ j j ≠ 0) :
    LinearIndependent F (M₁ * D * M₂).row ↔ LinearIndependent F D.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, linearIndependent_iff_card_eq_finrank_span,
    Set.finrank, Set.finrank, ← Matrix.generatedBy_eq_span_rows,
    ← Matrix.generatedBy_eq_span_rows,
    finrank_generatedBy_diag_mul_diag D hdiag₁ hM₁ hdiag₂ hM₂]

/-- Multiplying an MDS code generation matrix `D` on the left and right by nonsingular diagonal
matrices `M₁` and `M₂` yields an MDS code generation matrix (`TauCeti.IsMDS`). -/
theorem isMDS_generatedBy_diag_mul_diag_iff [DecidableEq F] (D : Matrix κ ι F)
    {M₁ : Matrix κ κ F} {M₂ : Matrix ι ι F}
    (hdiag₁ : M₁.IsDiag) (hM₁ : ∀ r : κ, M₁ r r ≠ 0)
    (hdiag₂ : M₂.IsDiag) (hM₂ : ∀ j : ι, M₂ j j ≠ 0) :
    IsMDS (M₁ * D * M₂).generatedBy ↔ IsMDS D.generatedBy :=
  (isMonomialEquivalent_generatedBy_diag_mul_diag D hdiag₁ hM₁ hdiag₂ hM₂).isMDS_iff.symm

/-- Entrywise characterization of `M₁ * D * M₂` when `M₁` and `M₂` are diagonal matrices. -/
theorem diag_mul_diag_eq_of (D : Matrix κ ι F) {M₁ : Matrix κ κ F} {M₂ : Matrix ι ι F}
    (hdiag₁ : M₁.IsDiag) (hdiag₂ : M₂.IsDiag) :
    M₁ * D * M₂ = Matrix.of fun r j ↦ M₁ r r * D r j * M₂ j j := by
  classical
  have h1 : M₁ = Matrix.diagonal M₁.diag := hdiag₁.diagonal_diag.symm
  have h2 : M₂ = Matrix.diagonal M₂.diag := hdiag₂.diagonal_diag.symm
  conv_lhs => rw [h1, h2]
  ext r j
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Two-sided multiplication of a matrix `D` by nonsingular diagonal matrices `M₁` and `M₂`
preserves total nonsingularity (`Matrix.IsTotallyNonsingular`). -/
theorem isTotallyNonsingular_diag_mul_diag_iff (D : Matrix κ ι F)
    {M₁ : Matrix κ κ F} {M₂ : Matrix ι ι F}
    (hdiag₁ : M₁.IsDiag) (hM₁ : ∀ r : κ, M₁ r r ≠ 0)
    (hdiag₂ : M₂.IsDiag) (hM₂ : ∀ j : ι, M₂ j j ≠ 0) :
    (M₁ * D * M₂).IsTotallyNonsingular ↔ D.IsTotallyNonsingular := by
  constructor
  · intro h
    have hD : D = Matrix.of fun r j ↦ (M₁ r r)⁻¹ * (M₁ * D * M₂) r j * (M₂ j j)⁻¹ := by
      rw [diag_mul_diag_eq_of D hdiag₁ hdiag₂]
      ext r j
      simp only [Matrix.of_apply]
      have hcancel : (M₁ r r)⁻¹ * (M₁ r r * D r j * M₂ j j) * (M₂ j j)⁻¹ = D r j := by
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hM₁ r), one_mul, mul_assoc,
          mul_inv_cancel₀ (hM₂ j), mul_one]
      exact hcancel.symm
    rw [hD]
    exact h.scale_row_col
      (fun r ↦ (inv_ne_zero (hM₁ r)).isUnit)
      (fun j ↦ (inv_ne_zero (hM₂ j)).isUnit)
  · intro h
    rw [diag_mul_diag_eq_of D hdiag₁ hdiag₂]
    exact h.scale_row_col (fun r ↦ (hM₁ r).isUnit) (fun j ↦ (hM₂ j).isUnit)

/-- Over a field, a diagonal matrix `M` is nonsingular (`IsUnit M`) if and only if all its diagonal
entries are nonzero. -/
theorem isUnit_iff_forall_diag_ne_zero_of_isDiag [DecidableEq ι] {M : Matrix ι ι F}
    (hdiag : M.IsDiag) : IsUnit M ↔ ∀ j : ι, M j j ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← hdiag.diagonal_diag,
    Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  simp [Matrix.diag_apply]

/-- Two-sided scaling by nonsingular (`IsUnit`) diagonal matrices `M₁` and `M₂`:
`M₁ * D * M₂` generates an MDS code if and only if `D` generates an MDS code. -/
theorem isMDS_generatedBy_diag_mul_diag_iff_of_isUnit [DecidableEq κ] [DecidableEq ι]
    [DecidableEq F] (D : Matrix κ ι F) {M₁ : Matrix κ κ F} {M₂ : Matrix ι ι F}
    (hdiag₁ : M₁.IsDiag) (hunit₁ : IsUnit M₁) (hdiag₂ : M₂.IsDiag) (hunit₂ : IsUnit M₂) :
    IsMDS (M₁ * D * M₂).generatedBy ↔ IsMDS D.generatedBy :=
  isMDS_generatedBy_diag_mul_diag_iff D hdiag₁
    ((isUnit_iff_forall_diag_ne_zero_of_isDiag hdiag₁).mp hunit₁) hdiag₂
    ((isUnit_iff_forall_diag_ne_zero_of_isDiag hdiag₂).mp hunit₂)

/-- Two-sided scaling by nonsingular (`IsUnit`) diagonal matrices `M₁` and `M₂`:
`M₁ * D * M₂` is totally nonsingular if and only if `D` is totally nonsingular. -/
theorem isTotallyNonsingular_diag_mul_diag_iff_of_isUnit [DecidableEq κ] [DecidableEq ι]
    (D : Matrix κ ι F) {M₁ : Matrix κ κ F} {M₂ : Matrix ι ι F}
    (hdiag₁ : M₁.IsDiag) (hunit₁ : IsUnit M₁) (hdiag₂ : M₂.IsDiag) (hunit₂ : IsUnit M₂) :
    (M₁ * D * M₂).IsTotallyNonsingular ↔ D.IsTotallyNonsingular :=
  isTotallyNonsingular_diag_mul_diag_iff D hdiag₁
    ((isUnit_iff_forall_diag_ne_zero_of_isDiag hdiag₁).mp hunit₁) hdiag₂
    ((isUnit_iff_forall_diag_ne_zero_of_isDiag hdiag₂).mp hunit₂)

/-- Two-sided scaling by nonsingular (`IsUnit`) diagonal matrices `M₁` and `M₂`:
`M₁ * D * M₂` has linearly independent rows if and only if `D` has linearly independent rows. -/
theorem linearIndependent_row_diag_mul_diag_iff_of_isUnit [DecidableEq κ] [DecidableEq ι]
    (D : Matrix κ ι F) {M₁ : Matrix κ κ F} {M₂ : Matrix ι ι F}
    (hdiag₁ : M₁.IsDiag) (hunit₁ : IsUnit M₁) (hdiag₂ : M₂.IsDiag) (hunit₂ : IsUnit M₂) :
    LinearIndependent F (M₁ * D * M₂).row ↔ LinearIndependent F D.row :=
  linearIndependent_row_diag_mul_diag_iff D hdiag₁
    ((isUnit_iff_forall_diag_ne_zero_of_isDiag hdiag₁).mp hunit₁) hdiag₂
    ((isUnit_iff_forall_diag_ne_zero_of_isDiag hdiag₂).mp hunit₂)

end DiagonalScaling

/-! ### 4. Single-row and single-column scaling (`scaleRow`, `scaleCol`) -/

section SingleRowColScaling

variable {F κ ι : Type*} [Field F]

/-- The matrix obtained from `D` by multiplying row `r₀` by a scalar `c`. -/
def scaleRow [DecidableEq κ] (D : Matrix κ ι F) (r₀ : κ) (c : F) : Matrix κ ι F :=
  Matrix.of fun r j ↦ if r = r₀ then c * D r j else D r j

/-- The matrix obtained from `D` by multiplying column `j₀` by a scalar `c`. -/
def scaleCol [DecidableEq ι] (D : Matrix κ ι F) (j₀ : ι) (c : F) : Matrix κ ι F :=
  Matrix.of fun r j ↦ if j = j₀ then D r j * c else D r j

@[simp]
theorem scaleRow_apply [DecidableEq κ] (D : Matrix κ ι F) (r₀ r : κ) (c : F) (j : ι) :
    scaleRow D r₀ c r j = if r = r₀ then c * D r j else D r j := by rfl

@[simp]
theorem scaleCol_apply [DecidableEq ι] (D : Matrix κ ι F) (j₀ : ι) (c : F) (r : κ) (j : ι) :
    scaleCol D j₀ c r j = if j = j₀ then D r j * c else D r j := by rfl

/-- `scaleRow D r₀ c` is left multiplication by the diagonal matrix
`Matrix.diagonal (Function.update 1 r₀ c)`. -/
theorem scaleRow_eq_diagonal_mul [Fintype κ] [DecidableEq κ] (D : Matrix κ ι F) (r₀ : κ)
    (c : F) :
    scaleRow D r₀ c = Matrix.diagonal (Function.update (1 : κ → F) r₀ c) * D := by
  ext r j
  rw [scaleRow_apply, Matrix.diagonal_mul, Function.update_apply]
  split_ifs with h <;> simp

/-- `scaleCol D j₀ c` is right multiplication by the diagonal matrix
`Matrix.diagonal (Function.update 1 j₀ c)`. -/
theorem scaleCol_eq_mul_diagonal [Fintype ι] [DecidableEq ι] (D : Matrix κ ι F) (j₀ : ι)
    (c : F) :
    scaleCol D j₀ c = D * Matrix.diagonal (Function.update (1 : ι → F) j₀ c) := by
  ext r j
  rw [scaleCol_apply, Matrix.mul_diagonal, Function.update_apply]
  split_ifs with h <;> simp

private lemma update_one_ne_zero {α : Type*} [DecidableEq α] (a₀ : α) {c : F} (hc : c ≠ 0)
    (a : α) : Function.update (1 : α → F) a₀ c a ≠ 0 := by
  rw [Function.update_apply]
  split_ifs
  · exact hc
  · exact one_ne_zero

/-- Multiplying a single row of `D` by a nonzero scalar `c` leaves the generated code unchanged. -/
theorem generatedBy_scaleRow [Fintype κ] [DecidableEq κ] (D : Matrix κ ι F) (r₀ : κ)
    {c : F} (hc : c ≠ 0) :
    (scaleRow D r₀ c).generatedBy = D.generatedBy := by
  rw [scaleRow_eq_diagonal_mul]
  refine Matrix.generatedBy_mul_eq_of_isUnit _ D ?_
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact (Finset.prod_ne_zero_iff.mpr fun r _ ↦ update_one_ne_zero r₀ hc r).isUnit

/-- Multiplying a single row of `D` by a nonzero scalar `c` preserves row linear independence. -/
theorem linearIndependent_row_scaleRow_iff [Finite κ] [Finite ι] [DecidableEq κ]
    (D : Matrix κ ι F) (r₀ : κ) {c : F} (hc : c ≠ 0) :
    LinearIndependent F (scaleRow D r₀ c).row ↔ LinearIndependent F D.row := by
  classical
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite ι
  have h : scaleRow D r₀ c =
      Matrix.diagonal (Function.update (1 : κ → F) r₀ c) * D * (1 : Matrix ι ι F) := by
    rw [Matrix.mul_one, scaleRow_eq_diagonal_mul]
  rw [h]
  exact linearIndependent_row_diag_mul_diag_iff D
    (Matrix.isDiag_diagonal _) (fun r ↦ by simpa using update_one_ne_zero r₀ hc r)
    Matrix.isDiag_one (fun _ ↦ by simp)

/-- Multiplying a single row of an MDS code generator matrix `D` by a nonzero field element `c`
yields an MDS code generator matrix. -/
theorem isMDS_generatedBy_scaleRow_iff [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq F]
    (D : Matrix κ ι F) (r₀ : κ) {c : F} (hc : c ≠ 0) :
    IsMDS (scaleRow D r₀ c).generatedBy ↔ IsMDS D.generatedBy := by
  rw [generatedBy_scaleRow D r₀ hc]

/-- Multiplying a single row of a matrix `D` by a nonzero field element `c` preserves total
nonsingularity. -/
theorem isTotallyNonsingular_scaleRow_iff [Finite κ] [Finite ι] [DecidableEq κ]
    (D : Matrix κ ι F) (r₀ : κ) {c : F} (hc : c ≠ 0) :
    (scaleRow D r₀ c).IsTotallyNonsingular ↔ D.IsTotallyNonsingular := by
  classical
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite ι
  have h : scaleRow D r₀ c =
      Matrix.diagonal (Function.update (1 : κ → F) r₀ c) * D * (1 : Matrix ι ι F) := by
    rw [Matrix.mul_one, scaleRow_eq_diagonal_mul]
  rw [h]
  exact isTotallyNonsingular_diag_mul_diag_iff D
    (Matrix.isDiag_diagonal _) (fun r ↦ by simpa using update_one_ne_zero r₀ hc r)
    Matrix.isDiag_one (fun _ ↦ by simp)

/-- Multiplying a single column of `D` by a nonzero scalar `c` yields a monomially equivalent
linear code. -/
theorem isMonomialEquivalent_generatedBy_scaleCol [Fintype κ] [Finite ι] [DecidableEq ι]
    (D : Matrix κ ι F) (j₀ : ι) {c : F} (hc : c ≠ 0) :
    IsMonomialEquivalent D.generatedBy (scaleCol D j₀ c).generatedBy := by
  let _ := Fintype.ofFinite ι
  rw [scaleCol_eq_mul_diagonal]
  exact isMonomialEquivalent_generatedBy_mul_diag D (Matrix.isDiag_diagonal _)
    (fun j ↦ by simpa using update_one_ne_zero j₀ hc j)

/-- Multiplying a single column of `D` by a nonzero scalar `c` preserves the code dimension. -/
theorem finrank_generatedBy_scaleCol [Fintype κ] [Finite ι] [DecidableEq ι] (D : Matrix κ ι F)
    (j₀ : ι) {c : F} (hc : c ≠ 0) :
    Module.finrank F (scaleCol D j₀ c).generatedBy = Module.finrank F D.generatedBy :=
  (isMonomialEquivalent_generatedBy_scaleCol D j₀ hc).finrank_eq.symm

/-- Multiplying a single column of `D` by a nonzero scalar `c` preserves the minimum Hamming
distance of the generated code. -/
theorem hammingMinDist_generatedBy_scaleCol [Fintype κ] [Fintype ι] [DecidableEq ι]
    [DecidableEq F] (D : Matrix κ ι F) (j₀ : ι) {c : F} (hc : c ≠ 0) :
    ((scaleCol D j₀ c).generatedBy : Set (ι → F)).hammingMinDist =
      (D.generatedBy : Set (ι → F)).hammingMinDist :=
  (isMonomialEquivalent_generatedBy_scaleCol D j₀ hc).hammingMinDist_eq.symm

/-- Multiplying a single column of `D` by a nonzero scalar `c` preserves row linear
independence. -/
theorem linearIndependent_row_scaleCol_iff [Finite κ] [Finite ι] [DecidableEq ι]
    (D : Matrix κ ι F) (j₀ : ι) {c : F} (hc : c ≠ 0) :
    LinearIndependent F (scaleCol D j₀ c).row ↔ LinearIndependent F D.row := by
  classical
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite ι
  have h : scaleCol D j₀ c =
      (1 : Matrix κ κ F) * D * Matrix.diagonal (Function.update (1 : ι → F) j₀ c) := by
    rw [Matrix.one_mul, scaleCol_eq_mul_diagonal]
  rw [h]
  exact linearIndependent_row_diag_mul_diag_iff D
    Matrix.isDiag_one (fun _ ↦ by simp)
    (Matrix.isDiag_diagonal _) (fun j ↦ by simpa using update_one_ne_zero j₀ hc j)

/-- Multiplying a single column of an MDS code generator matrix `D` by a nonzero field element `c`
yields an MDS code generator matrix. -/
theorem isMDS_generatedBy_scaleCol_iff [Fintype κ] [Fintype ι] [DecidableEq ι] [DecidableEq F]
    (D : Matrix κ ι F) (j₀ : ι) {c : F} (hc : c ≠ 0) :
    IsMDS (scaleCol D j₀ c).generatedBy ↔ IsMDS D.generatedBy :=
  (isMonomialEquivalent_generatedBy_scaleCol D j₀ hc).isMDS_iff.symm

/-- Multiplying a single column of a matrix `D` by a nonzero field element `c` preserves total
nonsingularity. -/
theorem isTotallyNonsingular_scaleCol_iff [Finite κ] [Finite ι] [DecidableEq ι]
    (D : Matrix κ ι F) (j₀ : ι) {c : F} (hc : c ≠ 0) :
    (scaleCol D j₀ c).IsTotallyNonsingular ↔ D.IsTotallyNonsingular := by
  classical
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite ι
  have h : scaleCol D j₀ c =
      (1 : Matrix κ κ F) * D * Matrix.diagonal (Function.update (1 : ι → F) j₀ c) := by
    rw [Matrix.one_mul, scaleCol_eq_mul_diagonal]
  rw [h]
  exact isTotallyNonsingular_diag_mul_diag_iff D
    Matrix.isDiag_one (fun _ ↦ by simp)
    (Matrix.isDiag_diagonal _) (fun j ↦ by simpa using update_one_ne_zero j₀ hc j)

end SingleRowColScaling

end Papers.arxiv_2103_16646
