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

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.PZeroMatrix
public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.Complementarity.QMatrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.LinearAlgebra.Matrix.Minor

import PaperLib.LinearAlgebra.Matrix.PMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Order.IntermediateValue

/-!
# Definitions and Preliminaries for Column Competent Matrices and LCP

This module defines column competent matrices, column adequate matrices, principally nondegenerate
matrices, `E₀`-matrices, the Hadamard product map `ψ(z) = z * (A z)`, feasible and solution sets of
the linear complementarity problem `LCP(q, A)`, local `z`- and `w`-uniqueness, submatrices, and
Schur complements, and proves the foundational characterizations of Xu (1999) used in
`arXiv:2108.06495v1`.

## Main declarations

- `Papers.arxiv_2108_06495.hadamardVec`, `Papers.arxiv_2108_06495.hadamardMulVecMap`
- `Papers.arxiv_2108_06495.IsColumnCompetent`, `Papers.arxiv_2108_06495.IsColumnAdequate`
- `Papers.arxiv_2108_06495.IsPrincipallyNondegenerate`, `Papers.arxiv_2108_06495.IsE0Matrix`
- `Papers.arxiv_2108_06495.lcpFeasibleSet`, `Papers.arxiv_2108_06495.lcpSolutionSet`,
  `Papers.arxiv_2108_06495.lcpWSolutionSet`,
  `Papers.arxiv_2108_06495.IsLocallyUniqueZSolution`,
  `Papers.arxiv_2108_06495.IsLocallyUniqueWSolution`
- `Papers.arxiv_2108_06495.posPartVec`, `Papers.arxiv_2108_06495.negPartVec`,
  `Papers.arxiv_2108_06495.absVec`, `Papers.arxiv_2108_06495.submatrixBlock`,
  `Papers.arxiv_2108_06495.schurComplementBlock`
- `Papers.arxiv_2108_06495.isPrincipallyNondegenerate_iff_ker_hadamardMulVecMap_eq_zero`
- `Papers.arxiv_2108_06495.isColumnCompetent_tfae`
- `Papers.arxiv_2108_06495.isColumnAdequate_iff_isColumnCompetent_and_isP0Matrix`

## Source correspondence

- `samplepaper.tex` (`arXiv:2108.06495v1`, Section 1–2):
  - Equations `(1)`–`(2)` (``, ``): `Complementarity.IsLCPSolution`,
    `lcpFeasibleSet`, `lcpSolutionSet`, `lcpWSolutionSet`.
  - Section 2 Preliminaries: `posPartVec`, `negPartVec`, `absVec`, `submatrixBlock`,
    `schurComplementBlock`, `IsLocallyUniqueZSolution`, `IsLocallyUniqueWSolution`,
    `IsPrincipallyNondegenerate`, `IsE0Matrix`.
  - Definition 2.1 (`samplepaper.tex:L163–168`) & Definition 2.2 (`samplepaper.tex:L193–196`):
    `IsColumnCompetent`, `hadamardVec`, `hadamardMulVecMap`, `isColumnCompetent_iff_ker_eq`.
  - Definition 2.3 (`samplepaper.tex:L198–202`): `IsColumnAdequate`,
    `IsColumnAdequate.isColumnCompetent`.
  - Lemma 2.1 (``, `samplepaper.tex:L204–206`):
    `isPrincipallyNondegenerate_iff_ker_hadamardMulVecMap_eq_zero`.
  - Theorem 2.1 (``, `samplepaper.tex:L207–214`): `isColumnCompetent_tfae`.
  - Theorem 2.2 (``, `samplepaper.tex:L216–224`):
    `isColumnAdequate_iff_isColumnCompetent_and_isP0Matrix`.

## Formalization notes

None in this module. See `Papers/arxiv_2108_06495/README.md` (`## Formalization Notes`) for
Section 3 statement notes.
-/

@[expose] public section

namespace Papers.arxiv_2108_06495

open scoped Matrix

section VectorOps

variable {ι : Type*}

/-- Componentwise (Hadamard) product of two vectors `z, w : ι → ℝ`. -/
def hadamardVec (z w : ι → ℝ) : ι → ℝ := fun i ↦ z i * w i

theorem hadamardVec_def (z w : ι → ℝ) : hadamardVec z w = fun i ↦ z i * w i := rfl

@[simp, grind =]
theorem hadamardVec_apply (z w : ι → ℝ) (i : ι) : hadamardVec z w i = z i * w i := rfl

theorem hadamardVec_comm (z w : ι → ℝ) : hadamardVec z w = hadamardVec w z := by
  ext i
  exact mul_comm _ _

theorem hadamardVec_assoc (u v w : ι → ℝ) :
    hadamardVec (hadamardVec u v) w = hadamardVec u (hadamardVec v w) := by
  ext i
  exact mul_assoc _ _ _

theorem hadamardVec_add (u v w : ι → ℝ) :
    hadamardVec u (v + w) = hadamardVec u v + hadamardVec u w := by
  ext i
  exact mul_add _ _ _

theorem add_hadamardVec (u v w : ι → ℝ) :
    hadamardVec (u + v) w = hadamardVec u w + hadamardVec v w := by
  ext i
  exact add_mul _ _ _

/-- Positive part `z⁺` of a vector `z : ι → ℝ`, defined coordinatewise by `max 0 (z i)`. -/
def posPartVec (z : ι → ℝ) : ι → ℝ := fun i ↦ max 0 (z i)

theorem posPartVec_def (z : ι → ℝ) : posPartVec z = fun i ↦ max 0 (z i) := rfl

@[simp, grind =]
theorem posPartVec_apply (z : ι → ℝ) (i : ι) : posPartVec z i = max 0 (z i) := rfl

/-- Negative part `z⁻` of a vector `z : ι → ℝ`, defined coordinatewise by `max 0 (-z i)`. -/
def negPartVec (z : ι → ℝ) : ι → ℝ := fun i ↦ max 0 (-z i)

theorem negPartVec_def (z : ι → ℝ) : negPartVec z = fun i ↦ max 0 (-z i) := rfl

@[simp, grind =]
theorem negPartVec_apply (z : ι → ℝ) (i : ι) : negPartVec z i = max 0 (-z i) := rfl

/-- Componentwise absolute value `|z|` of a vector `z : ι → ℝ`. -/
def absVec (z : ι → ℝ) : ι → ℝ := fun i ↦ |z i|

theorem absVec_def (z : ι → ℝ) : absVec z = fun i ↦ |z i| := rfl

@[simp, grind =]
theorem absVec_apply (z : ι → ℝ) (i : ι) : absVec z i = |z i| := rfl

theorem posPartVec_nonneg (z : ι → ℝ) (i : ι) : 0 ≤ posPartVec z i := le_max_left 0 (z i)

theorem negPartVec_nonneg (z : ι → ℝ) (i : ι) : 0 ≤ negPartVec z i := le_max_left 0 (-z i)

theorem posPartVec_sub_negPartVec (z : ι → ℝ) : posPartVec z - negPartVec z = z := by
  ext i
  simp only [Pi.sub_apply, posPartVec_apply, negPartVec_apply]
  rcases le_total 0 (z i) with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
  · simp [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]

theorem posPartVec_mul_negPartVec (z : ι → ℝ) (i : ι) : posPartVec z i * negPartVec z i = 0 := by
  simp only [posPartVec_apply, negPartVec_apply]
  rcases le_total 0 (z i) with h | h
  · simp [max_eq_left (neg_nonpos.mpr h)]
  · simp [max_eq_left h]

end VectorOps

section SubmatrixOps

variable {ι : Type*}

/-- Submatrix `A_{α, β}` indexed by row set `α` and column set `β`. -/
def submatrixBlock (A : Matrix ι ι ℝ) (α β : Finset ι) : Matrix ↥α ↥β ℝ :=
  A.submatrix Subtype.val Subtype.val

theorem submatrixBlock_def (A : Matrix ι ι ℝ) (α β : Finset ι) :
    submatrixBlock A α β = A.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem submatrixBlock_apply (A : Matrix ι ι ℝ) (α β : Finset ι) (i : ↥α) (j : ↥β) :
    submatrixBlock A α β i j = A i.1 j.1 := rfl

/-- The Schur complement `A / A_{α, α} = A_{αᶜ, αᶜ} - A_{αᶜ, α} (A_{α, α})⁻¹ A_{α, αᶜ}`. -/
noncomputable def schurComplementBlock [DecidableEq ι] (A : Matrix ι ι ℝ) (α : Finset ι) :
    Matrix {i // i ∉ α} {i // i ∉ α} ℝ :=
  let A_aa := A.submatrix (Subtype.val : {i // i ∈ α} → ι) Subtype.val
  let A_ab := A.submatrix (Subtype.val : {i // i ∈ α} → ι) (Subtype.val : {i // i ∉ α} → ι)
  let A_ba := A.submatrix (Subtype.val : {i // i ∉ α} → ι) (Subtype.val : {i // i ∈ α} → ι)
  let A_bb := A.submatrix (Subtype.val : {i // i ∉ α} → ι) (Subtype.val : {i // i ∉ α} → ι)
  A_bb - A_ba * A_aa⁻¹ * A_ab

theorem schurComplementBlock_def [DecidableEq ι] (A : Matrix ι ι ℝ) (α : Finset ι) :
    schurComplementBlock A α =
      A.submatrix (Subtype.val : {i // i ∉ α} → ι) (Subtype.val : {i // i ∉ α} → ι) -
        A.submatrix (Subtype.val : {i // i ∉ α} → ι) (Subtype.val : {i // i ∈ α} → ι) *
          (A.submatrix (Subtype.val : {i // i ∈ α} → ι) Subtype.val)⁻¹ *
          A.submatrix (Subtype.val : {i // i ∈ α} → ι) (Subtype.val : {i // i ∉ α} → ι) := rfl

end SubmatrixOps

section MatrixClasses

variable {ι : Type*} [Fintype ι]

/-- The Hadamard product map `ψ(z) = z * (A z)` associated to `A : Matrix ι ι ℝ`. -/
def hadamardMulVecMap (A : Matrix ι ι ℝ) (z : ι → ℝ) : ι → ℝ :=
  hadamardVec z (A *ᵥ z)

theorem hadamardMulVecMap_def (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    hadamardMulVecMap A z = hadamardVec z (A *ᵥ z) := rfl

@[simp, grind =]
theorem hadamardMulVecMap_apply (A : Matrix ι ι ℝ) (z : ι → ℝ) (i : ι) :
    hadamardMulVecMap A z i = z i * (A *ᵥ z) i := rfl

/-- **Definition 2.1** (`samplepaper.tex:L163–168`, Xu 1999): A square real matrix
`A : Matrix ι ι ℝ` is **column competent** if `z_i (A z)_i = 0` for all `i` implies `A z = 0`. -/
def IsColumnCompetent (A : Matrix ι ι ℝ) : Prop :=
  ∀ z : ι → ℝ, (∀ i, z i * (A *ᵥ z) i = 0) → A *ᵥ z = 0

theorem isColumnCompetent_def (A : Matrix ι ι ℝ) :
    IsColumnCompetent A ↔ ∀ z : ι → ℝ, (∀ i, z i * (A *ᵥ z) i = 0) → A *ᵥ z = 0 := Iff.rfl

@[simp, grind =]
theorem isColumnCompetent_iff {A : Matrix ι ι ℝ} :
    IsColumnCompetent A ↔ ∀ z : ι → ℝ, (∀ i, z i * (A *ᵥ z) i = 0) → A *ᵥ z = 0 := Iff.rfl

/-- **Definition 2.2** (`samplepaper.tex:L193–196`, Xu 1999): Kernel characterization of column
competence via the Hadamard product map `ψ(z) = z * (A z)`: `ker ψ = ker A`. -/
theorem isColumnCompetent_iff_ker_eq {A : Matrix ι ι ℝ} :
    IsColumnCompetent A ↔
      {z : ι → ℝ | hadamardMulVecMap A z = 0} = {z : ι → ℝ | A *ᵥ z = 0} := by
  constructor
  · intro hA
    ext z
    simp only [Set.mem_ofPred_eq, funext_iff, hadamardMulVecMap_apply, Pi.zero_apply]
    exact ⟨fun hz ↦ funext_iff.mp (hA z hz), fun hz i ↦ by rw [hz i, mul_zero]⟩
  · intro hker z hz
    have hmem : z ∈ {z : ι → ℝ | hadamardMulVecMap A z = 0} := by
      ext i
      exact hz i
    rw [hker] at hmem
    exact hmem

/-- **Definition 2.3** (`samplepaper.tex:L198–202`, Cottle–Pang–Stone 1992): A square real matrix
`A : Matrix ι ι ℝ` is **column adequate** if `z_i (A z)_i ≤ 0` for all `i` implies `A z = 0`. -/
def IsColumnAdequate (A : Matrix ι ι ℝ) : Prop :=
  ∀ z : ι → ℝ, (∀ i, z i * (A *ᵥ z) i ≤ 0) → A *ᵥ z = 0

theorem isColumnAdequate_def (A : Matrix ι ι ℝ) :
    IsColumnAdequate A ↔ ∀ z : ι → ℝ, (∀ i, z i * (A *ᵥ z) i ≤ 0) → A *ᵥ z = 0 := Iff.rfl

@[simp, grind =]
theorem isColumnAdequate_iff {A : Matrix ι ι ℝ} :
    IsColumnAdequate A ↔ ∀ z : ι → ℝ, (∀ i, z i * (A *ᵥ z) i ≤ 0) → A *ᵥ z = 0 := Iff.rfl

/-- Every column adequate matrix is column competent (immediate corollary of **Definition 2.3**,
`samplepaper.tex:L198–202`). -/
theorem IsColumnAdequate.isColumnCompetent {A : Matrix ι ι ℝ} (hA : IsColumnAdequate A) :
    IsColumnCompetent A :=
  fun z hz ↦ hA z fun i ↦ (hz i).le

/-- A square real matrix `A : Matrix ι ι ℝ` is **principally nondegenerate** if every principal
minor `det A_{α, α}` is nonzero. -/
def IsPrincipallyNondegenerate [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ s : Finset ι, A.principalMinor s ≠ 0

omit [Fintype ι] in
theorem isPrincipallyNondegenerate_def [DecidableEq ι] (A : Matrix ι ι ℝ) :
    IsPrincipallyNondegenerate A ↔ ∀ s : Finset ι, A.principalMinor s ≠ 0 := Iff.rfl

omit [Fintype ι] in
@[simp, grind =]
theorem isPrincipallyNondegenerate_iff [DecidableEq ι] {A : Matrix ι ι ℝ} :
    IsPrincipallyNondegenerate A ↔ ∀ s : Finset ι, A.principalMinor s ≠ 0 := Iff.rfl

/-- A square real matrix `A : Matrix ι ι ℝ` is an **`E₀`-matrix** (semimonotone matrix) if for
every nonzero nonnegative vector `z ≥ 0` there exists `i` with `z_i > 0` and `(A z)_i ≥ 0`. -/
def IsE0Matrix (A : Matrix ι ι ℝ) : Prop :=
  ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → ∃ i, 0 < z i ∧ 0 ≤ (A *ᵥ z) i

theorem isE0Matrix_def (A : Matrix ι ι ℝ) :
    IsE0Matrix A ↔ ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → ∃ i, 0 < z i ∧ 0 ≤ (A *ᵥ z) i :=
  Iff.rfl

@[simp, grind =]
theorem isE0Matrix_iff {A : Matrix ι ι ℝ} :
    IsE0Matrix A ↔ ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → ∃ i, 0 < z i ∧ 0 ≤ (A *ᵥ z) i :=
  Iff.rfl

/-- The feasible set `FEA(q, A) = {z : z ≥ 0, q + A z ≥ 0}` of `LCP(q, A)`. -/
def lcpFeasibleSet (A : Matrix ι ι ℝ) (q : ι → ℝ) : Set (ι → ℝ) :=
  {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ ∀ i, 0 ≤ (A *ᵥ z + q) i}

theorem lcpFeasibleSet_def (A : Matrix ι ι ℝ) (q : ι → ℝ) :
    lcpFeasibleSet A q = {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ ∀ i, 0 ≤ (A *ᵥ z + q) i} := rfl

@[simp, grind =]
theorem mem_lcpFeasibleSet {A : Matrix ι ι ℝ} {q z : ι → ℝ} :
    z ∈ lcpFeasibleSet A q ↔ (∀ i, 0 ≤ z i) ∧ ∀ i, 0 ≤ (A *ᵥ z + q) i := Iff.rfl

/-- The `z`-solution set `SOL(q, A)` of `LCP(q, A)`. -/
def lcpSolutionSet (A : Matrix ι ι ℝ) (q : ι → ℝ) : Set (ι → ℝ) :=
  {z : ι → ℝ | Complementarity.IsLCPSolution A q z}

theorem lcpSolutionSet_def (A : Matrix ι ι ℝ) (q : ι → ℝ) :
    lcpSolutionSet A q = {z : ι → ℝ | Complementarity.IsLCPSolution A q z} := rfl

@[simp, grind =]
theorem mem_lcpSolutionSet {A : Matrix ι ι ℝ} {q z : ι → ℝ} :
    z ∈ lcpSolutionSet A q ↔ Complementarity.IsLCPSolution A q z := Iff.rfl

/-- The set of `w`-solutions `{A z + q : z ∈ SOL(q, A)}` of `LCP(q, A)`. -/
def lcpWSolutionSet (A : Matrix ι ι ℝ) (q : ι → ℝ) : Set (ι → ℝ) :=
  {w : ι → ℝ | ∃ z ∈ lcpSolutionSet A q, w = A *ᵥ z + q}

theorem lcpWSolutionSet_def (A : Matrix ι ι ℝ) (q : ι → ℝ) :
    lcpWSolutionSet A q = {w : ι → ℝ | ∃ z ∈ lcpSolutionSet A q, w = A *ᵥ z + q} := rfl

@[simp, grind =]
theorem mem_lcpWSolutionSet {A : Matrix ι ι ℝ} {q w : ι → ℝ} :
    w ∈ lcpWSolutionSet A q ↔ ∃ z ∈ lcpSolutionSet A q, w = A *ᵥ z + q := Iff.rfl

/-- Local uniqueness of a `z`-solution `z̃ ∈ SOL(q, A)`. -/
def IsLocallyUniqueZSolution (A : Matrix ι ι ℝ) (q zTilde : ι → ℝ) : Prop :=
  zTilde ∈ lcpSolutionSet A q ∧
    ∃ U ∈ nhds zTilde, ∀ z ∈ lcpSolutionSet A q, z ∈ U → z = zTilde

theorem isLocallyUniqueZSolution_def (A : Matrix ι ι ℝ) (q zTilde : ι → ℝ) :
    IsLocallyUniqueZSolution A q zTilde ↔
      zTilde ∈ lcpSolutionSet A q ∧
        ∃ U ∈ nhds zTilde, ∀ z ∈ lcpSolutionSet A q, z ∈ U → z = zTilde :=
  Iff.rfl

/-- Local uniqueness of a `w`-solution `w̃ ∈ lcpWSolutionSet A q`. -/
def IsLocallyUniqueWSolution (A : Matrix ι ι ℝ) (q wTilde : ι → ℝ) : Prop :=
  wTilde ∈ lcpWSolutionSet A q ∧
    ∃ U ∈ nhds wTilde, ∀ w ∈ lcpWSolutionSet A q, w ∈ U → w = wTilde

theorem isLocallyUniqueWSolution_def (A : Matrix ι ι ℝ) (q wTilde : ι → ℝ) :
    IsLocallyUniqueWSolution A q wTilde ↔
      wTilde ∈ lcpWSolutionSet A q ∧
        ∃ U ∈ nhds wTilde, ∀ w ∈ lcpWSolutionSet A q, w ∈ U → w = wTilde :=
  Iff.rfl

end MatrixClasses

section Preliminaries

variable {ι : Type*} [Fintype ι]

/-- **Lemma 2.1** (``, `samplepaper.tex:L204–206`, Xu 1999): `A` is principally
nondegenerate if and only if the kernel of the Hadamard product map `ψ(z) = z * (A z)` is `{0}`. -/
theorem isPrincipallyNondegenerate_iff_ker_hadamardMulVecMap_eq_zero [DecidableEq ι]
    {A : Matrix ι ι ℝ} :
    IsPrincipallyNondegenerate A ↔ {z : ι → ℝ | hadamardMulVecMap A z = 0} = {0} := by
  constructor
  · intro hA
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · by_contra hzne
      let s : Finset ι := Finset.univ.filter fun i ↦ z i ≠ 0
      have hs : s.Nonempty := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hzne
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let z_s : ↥s → ℝ := fun i ↦ z i.1
      have hzs_ne : z_s ≠ 0 := by
        obtain ⟨i, hi⟩ := hs
        intro h0
        have := congrFun h0 ⟨i, hi⟩
        exact (Finset.mem_filter.mp hi).2 this
      have hmul : (A.submatrix (Subtype.val : ↥s → ι) Subtype.val) *ᵥ z_s = 0 := by
        ext ⟨i, hi⟩
        have hzi : z i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hprod : z i * (A *ᵥ z) i = 0 := congrFun hz i
        have hAzi : (A *ᵥ z) i = 0 := (mul_eq_zero.mp hprod).resolve_left hzi
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, z_s, Pi.zero_apply]
        rw [← hAzi, Matrix.mulVec, dotProduct, Finset.sum_coe_sort s (fun x ↦ A i x * z x)]
        refine Finset.sum_subset (Finset.subset_univ (α := ι) s) fun j _ hjs ↦ ?_
        have hzj : z j = 0 := by
          by_contra hne
          exact hjs (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [hzj]
      have hdet : (A.submatrix (Subtype.val : ↥s → ι) Subtype.val).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨z_s, hzs_ne, hmul⟩
      apply hA s
      rw [Matrix.principalMinor_def]
      exact hdet
    · subst hz
      ext i
      simp
  · intro hker s
    rw [Matrix.principalMinor_def]
    intro hdet
    obtain ⟨z_s, hzs_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let z : ι → ℝ := fun i ↦ if h : i ∈ s then z_s ⟨i, h⟩ else 0
    have hz_mem : z ∈ {z : ι → ℝ | hadamardMulVecMap A z = 0} := by
      ext i
      simp only [hadamardMulVecMap_apply, Pi.zero_apply]
      by_cases hi : i ∈ s
      · have hrow : (A *ᵥ z) i = 0 := by
          have hi0 := congrFun hmul ⟨i, hi⟩
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at hi0 ⊢
          have hsum_s : ∑ x ∈ s, A i x * z x = ∑ i_1 : ↥s, A i ↑i_1 * z_s i_1 := by
            rw [← Finset.sum_coe_sort s (fun x ↦ A i x * z x)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [z, j.2]
          rw [← hi0, ← hsum_s]
          symm
          refine Finset.sum_subset (Finset.subset_univ (α := ι) s) fun j _ hjs ↦ ?_
          simp [z, hjs]
        rw [hrow, mul_zero]
      · simp [z, hi]
    rw [hker, Set.mem_singleton_iff] at hz_mem
    apply hzs_ne
    ext ⟨i, hi⟩
    have := congrFun hz_mem i
    simpa [z, hi] using this

/-- **Theorem 2.1** (``, `samplepaper.tex:L207–214`, Xu 1999): Characterization of
column competence via finiteness and local uniqueness of `w`-solutions of `LCP(q, A)`. -/
theorem isColumnCompetent_tfae (A : Matrix ι ι ℝ) :
    List.TFAE [
      IsColumnCompetent A,
      ∀ q : ι → ℝ, (lcpWSolutionSet A q).Finite,
      ∀ q w : ι → ℝ, w ∈ lcpWSolutionSet A q → IsLocallyUniqueWSolution A q w
    ] := by
  classical
  tfae_have 1 → 2 := by
    intro hA q
    let supp : (ι → ℝ) → Finset ι := fun w ↦ Finset.univ.filter fun i ↦ 0 < w i
    have hinj : Set.InjOn supp (lcpWSolutionSet A q) := by
      intro w₁ hw₁ w₂ hw₂ hsupp
      obtain ⟨z₁, hz₁, rfl⟩ := hw₁
      obtain ⟨z₂, hz₂, rfl⟩ := hw₂
      rw [mem_lcpSolutionSet, Complementarity.isLCPSolution_iff] at hz₁ hz₂
      have hdiff : ∀ i, (z₁ i - z₂ i) * (A *ᵥ (z₁ - z₂)) i = 0 := by
        intro i
        have hrow : (A *ᵥ (z₁ - z₂)) i = (A *ᵥ z₁ + q) i - (A *ᵥ z₂ + q) i := by
          simp [Matrix.mulVec_sub]
        rw [hrow]
        by_cases hi : 0 < (A *ᵥ z₁ + q) i
        · have hi1 : i ∈ supp (A *ᵥ z₁ + q) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          have hi2 : 0 < (A *ᵥ z₂ + q) i := by
            rw [hsupp] at hi1
            exact (Finset.mem_filter.mp hi1).2
          have hz1i : z₁ i = 0 := (mul_eq_zero.mp (hz₁.2.2 i)).resolve_right hi.ne'
          have hz2i : z₂ i = 0 := (mul_eq_zero.mp (hz₂.2.2 i)).resolve_right hi2.ne'
          simp [hz1i, hz2i]
        · have hw1i : (A *ᵥ z₁ + q) i = 0 := le_antisymm (not_lt.mp hi) (hz₁.2.1 i)
          have hi1 : i ∉ supp (A *ᵥ z₁ + q) := fun h ↦ hi (Finset.mem_filter.mp h).2
          have hi2 : ¬ 0 < (A *ᵥ z₂ + q) i := by
            rw [hsupp] at hi1
            simpa [supp] using hi1
          have hw2i : (A *ᵥ z₂ + q) i = 0 := le_antisymm (not_lt.mp hi2) (hz₂.2.1 i)
          simp [hw1i, hw2i]
      have hAz : A *ᵥ (z₁ - z₂) = 0 := hA (z₁ - z₂) hdiff
      rw [Matrix.mulVec_sub, sub_eq_zero] at hAz
      rw [hAz]
    exact Set.Finite.of_finite_image (Set.toFinite _) hinj
  tfae_have 2 → 3 := by
    intro hfin q w hw
    refine ⟨hw, ?_⟩
    have hne : (lcpWSolutionSet A q \ {w}).Finite := (hfin q).sdiff
    have hclosed : IsClosed (lcpWSolutionSet A q \ {w}) := hne.isClosed
    have hnotmem : w ∉ lcpWSolutionSet A q \ {w} := fun h ↦ h.2 rfl
    refine ⟨(lcpWSolutionSet A q \ {w})ᶜ, hclosed.isOpen_compl.mem_nhds hnotmem, ?_⟩
    intro w' hw' hw'U
    by_contra hne'
    exact hw'U ⟨hw', hne'⟩
  tfae_have 3 → 1 := by
    intro hloc z hz
    let zp := posPartVec z
    let zn := negPartVec z
    let wp := posPartVec (A *ᵥ z)
    let wn := negPartVec (A *ᵥ z)
    let q := wp - A *ᵥ zp
    have hz_decomp : zp - zn = z := posPartVec_sub_negPartVec z
    have hAz_decomp : wp - wn = A *ᵥ z := posPartVec_sub_negPartVec (A *ᵥ z)
    have hsub : A *ᵥ zn = A *ᵥ zp - A *ᵥ z := by
      have h0 := congrArg (A *ᵥ ·) hz_decomp
      rw [Matrix.mulVec_sub] at h0
      ext i
      have hi := congrFun h0 i
      simp only [Pi.sub_apply] at hi ⊢
      linarith
    have hlin_all : ∀ t : ℝ, A *ᵥ ((1 - t) • zp + t • zn) + q = (1 - t) • wp + t • wn := by
      intro t
      simp only [q, Matrix.mulVec_add, Matrix.mulVec_smul, hsub]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hdecomp_i : wp i - wn i = (A *ᵥ z) i := congrFun hAz_decomp i
      rw [← hdecomp_i]
      ring
    have hsol : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • wp + t • wn ∈ lcpWSolutionSet A q := by
      intro t ht
      refine ⟨(1 - t) • zp + t • zn, ?_, (hlin_all t).symm⟩
      rw [mem_lcpSolutionSet, Complementarity.isLCPSolution_iff, hlin_all t]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (posPartVec_nonneg z i))
          (mul_nonneg ht.1 (negPartVec_nonneg z i))
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (posPartVec_nonneg (A *ᵥ z) i))
          (mul_nonneg ht.1 (negPartVec_nonneg (A *ᵥ z) i))
      · rcases eq_or_ne (z i) 0 with hzi | hzi
        · simp [zp, zn, posPartVec_apply, negPartVec_apply, hzi]
        · have hAzi : (A *ᵥ z) i = 0 := (mul_eq_zero.mp (hz i)).resolve_left hzi
          simp [wp, wn, posPartVec_apply, negPartVec_apply, hAzi]
    have hwp : wp ∈ lcpWSolutionSet A q := by
      simpa using hsol 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨_, U, hU, huniq⟩ := hloc q wp hwp
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • wp + t • wn) := by
      fun_prop
    have ht0 : Filter.Tendsto (fun t : ℝ ↦ (1 - t) • wp + t • wn) (nhds 0) (nhds wp) := by
      convert hcont.continuousAt.tendsto using 2
      simp
    have hev : ∀ᶠ t in nhds (0 : ℝ), (1 - t) • wp + t • wn ∈ U := ht0 hU
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let t₀ := min (1 : ℝ) (δ / 2)
    have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (half_pos hδ)
    have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_pos.le, min_le_left 1 (δ / 2)⟩
    have ht₀_U : (1 - t₀) • wp + t₀ • wn ∈ U := by
      apply hball
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact lt_of_le_of_lt (min_le_right 1 (δ / 2)) (half_lt_self hδ)
    have heq : (1 - t₀) • wp + t₀ • wn = wp := huniq _ (hsol t₀ ht₀_mem) ht₀_U
    have hwp_wn : wp = wn := by
      ext i
      have hi := congrFun heq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hmul : t₀ * (wn i - wp i) = 0 := by linarith
      have hsub0 : wn i - wp i = 0 := (mul_eq_zero.mp hmul).resolve_left ht₀_pos.ne'
      linarith
    rw [← hAz_decomp, hwp_wn, sub_self]
  tfae_finish

private noncomputable def negHadSet (A : Matrix ι ι ℝ) (z : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ z i * (A *ᵥ z) i < 0

private lemma exists_ker_support_subset {A : Matrix ι ι ℝ} {S J₁ : Finset ι}
    (hJ₁S : J₁ ⊆ S) (hlt : J₁.card < S.card) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ (∀ i, i ∉ S → v i = 0) ∧ ∀ i ∈ J₁, (A *ᵥ v) i = 0 := by
  classical
  let L : (↥S → ℝ) →ₗ[ℝ] (↥J₁ → ℝ) :=
    { toFun := fun u j ↦ ∑ s : ↥S, A j.1 s.1 * u s
      map_add' := fun u₁ u₂ ↦ by
        ext j
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring }
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_pi, Fintype.card_coe] at hrk
  have hle : Module.finrank ℝ (LinearMap.range L) ≤ J₁.card := by
    have hle' := Submodule.finrank_le (LinearMap.range L)
    rwa [Module.finrank_pi, Fintype.card_coe] at hle'
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨fun i ↦ if h : i ∈ S then u ⟨i, h⟩ else 0, ?_, ?_, ?_⟩
  · intro hv0
    apply hu_ne
    ext ⟨i, hi⟩
    have := congrFun hv0 i
    simpa [hi] using this
  · intro i hiS
    simp [hiS]
  · intro i hiJ
    have hiS : i ∈ S := hJ₁S hiJ
    have hLu : L u ⟨i, hiJ⟩ = 0 := congrFun hu_mem ⟨i, hiJ⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hLu
    simp only [Matrix.mulVec, dotProduct]
    let w : ι → ℝ := fun x ↦ if h : x ∈ S then u ⟨x, h⟩ else 0
    change ∑ x, A i x * w x = 0
    have hsum_S : ∑ s : ↥S, A i s.1 * u s = ∑ x ∈ S, A i x * w x := by
      rw [← Finset.sum_coe_sort S (fun s ↦ A i s * w s)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [w, s.2]
    rw [← hLu, hsum_S]
    symm
    refine Finset.sum_subset (Finset.subset_univ (α := ι) S) fun j _ hjS ↦ ?_
    dsimp [w]
    simp [hjS]

private lemma exists_ker_avoid_coord {A : Matrix ι ι ℝ} {S J₁ : Finset ι}
    (hJ₁S : J₁ ⊆ S) (hlt2 : J₁.card + 1 < S.card) (i₀ : ι) (hi₀ : i₀ ∈ S) (hi₀J : i₀ ∉ J₁) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ v i₀ = 0 ∧ (∀ i, i ∉ S → v i = 0) ∧ ∀ i ∈ J₁, (A *ᵥ v) i = 0 := by
  classical
  let S' := S.erase i₀
  have hS'_card : S'.card + 1 = S.card := Finset.card_erase_add_one hi₀
  have hJ₁S' : J₁ ⊆ S' := fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hi₀J (h ▸ hx), hJ₁S hx⟩
  have hlt' : J₁.card < S'.card := by omega
  obtain ⟨v, hvne, hvS', hvJ⟩ := exists_ker_support_subset (A := A) hJ₁S' hlt'
  refine ⟨v, hvne, hvS' i₀ (Finset.notMem_erase i₀ S), fun i hiS ↦ ?_, hvJ⟩
  exact hvS' i (fun h ↦ hiS (Finset.mem_of_mem_erase h))

private lemma not_exists_single_neg_hadamard [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hcomp : IsColumnCompetent A) (hP0 : A.IsP0Matrix) :
    ¬ ∃ (v : ι → ℝ) (i₀ : ι),
      v i₀ * (A *ᵥ v) i₀ < 0 ∧ ∀ i, i ≠ i₀ → v i * (A *ᵥ v) i = 0 := by
  classical
  rintro ⟨v₀, i₀, hv₀_neg, hv₀_zero⟩
  let P : ℕ → Prop := fun k ↦ ∃ v : ι → ℝ,
    (Finset.univ.filter fun i ↦ v i ≠ 0).card = k ∧
      v i₀ * (A *ᵥ v) i₀ < 0 ∧ ∀ i, i ≠ i₀ → v i * (A *ᵥ v) i = 0
  have hex : ∃ k, P k := ⟨_, v₀, rfl, hv₀_neg, hv₀_zero⟩
  obtain ⟨v, hcard, hv_neg, hv_zero⟩ := Nat.find_spec hex
  let γ : Finset ι := Finset.univ.filter fun i ↦ v i ≠ 0
  have hi₀_mem : i₀ ∈ γ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun h0 ↦ ?_⟩
    rw [h0, zero_mul] at hv_neg
    exact lt_irrefl 0 hv_neg
  have hAv_off : ∀ i ∈ γ, i ≠ i₀ → (A *ᵥ v) i = 0 := by
    intro i hi hne
    have hvi : v i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact (mul_eq_zero.mp (hv_zero i hne)).resolve_left hvi
  let d₀ : ℝ := -((A *ᵥ v) i₀ / v i₀)
  have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hd₀_pos : 0 < d₀ := by
    dsimp [d₀]
    rw [neg_pos, div_neg_iff]
    rcases lt_trichotomy (v i₀) 0 with hlt | heq | hgt
    · left
      refine ⟨?_, hlt⟩
      by_contra hle
      have hnp : (A *ᵥ v) i₀ ≤ 0 := le_of_not_gt hle
      linarith [mul_nonneg_of_nonpos_of_nonpos hlt.le hnp]
    · exact absurd heq hvi₀
    · right
      refine ⟨?_, hgt⟩
      by_contra hge
      have hnn : 0 ≤ (A *ᵥ v) i₀ := le_of_not_gt hge
      linarith [mul_nonneg hgt.le hnn]
  let B : Matrix ι ι ℝ := A + Matrix.diagonal (Pi.single i₀ d₀)
  have hBv_zero : ∀ i ∈ γ, (B *ᵥ v) i = 0 := by
    intro i hi
    simp only [B, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
    by_cases h : i = i₀
    · subst h
      simp [d₀, div_mul_cancel₀ _ hvi₀]
    · simp [hAv_off i hi h, h]
  let v_sub : ↥γ → ℝ := fun i ↦ v i.1
  have hv_sub_ne : v_sub ≠ 0 := by
    intro h0
    exact hvi₀ (congrFun h0 ⟨i₀, hi₀_mem⟩)
  have hB_sub_mul : (B.submatrix (Subtype.val : ↥γ → ι) Subtype.val) *ᵥ v_sub = 0 := by
    ext ⟨i, hi⟩
    have hBi := hBv_zero i hi
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, v_sub, Pi.zero_apply] at hBi ⊢
    have hsum : ∑ x, B i x * v x = ∑ x ∈ γ, B i x * v x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ (α := ι) γ) fun j _ hjγ ↦ ?_
      have hvj : v j = 0 := by
        by_contra hne
        exact hjγ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [hvj]
    rw [← hBi, hsum]
    exact Finset.sum_coe_sort γ (fun x ↦ B i x * v x)
  have hB_minor : B.principalMinor γ = 0 := by
    rw [Matrix.principalMinor_def]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v_sub, hv_sub_ne, hB_sub_mul⟩
  have hB_sub_eq : B.submatrix (Subtype.val : ↥γ → ι) Subtype.val =
      A.submatrix (Subtype.val : ↥γ → ι) Subtype.val +
        Matrix.diagonal (Pi.single (⟨i₀, hi₀_mem⟩ : ↥γ) d₀) := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [B, Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hai : a = i₀
      · subst hai
        simp
      · have hne_sub : (⟨a, ha⟩ : ↥γ) ≠ ⟨i₀, hi₀_mem⟩ := fun h ↦ hai (congrArg Subtype.val h)
        simp [hai, hne_sub]
    · have hne_sub : (⟨a, ha⟩ : ↥γ) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
      simp [hab, hne_sub]
  have hdet_split : B.principalMinor γ =
      A.principalMinor γ + d₀ * A.principalMinor (γ.erase i₀) := by
    let e : ↥(γ.erase i₀) ↪ ↥γ :=
      ⟨fun x ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩,
       fun x y h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hmap : (Finset.univ : Finset ↥(γ.erase i₀)).map e = ({⟨i₀, hi₀_mem⟩} : Finset ↥γ)ᶜ := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_singleton, e]
      constructor
      · rintro ⟨⟨y, hy⟩, hyx⟩ hxi₀
        have hxy : y = x := congrArg Subtype.val hyx
        have hxi : x = i₀ := congrArg Subtype.val hxi₀
        exact (Finset.mem_erase.mp hy).1 (hxy.trans hxi)
      · intro hne
        have hxi : x ≠ i₀ := fun h ↦ hne (Subtype.ext h)
        exact ⟨⟨x, Finset.mem_erase.mpr ⟨hxi, hx⟩⟩, rfl⟩
    have hmat_eq :
        (A.submatrix (Subtype.val : ↥γ → ι) Subtype.val).submatrix e e =
          A.submatrix (Subtype.val : ↥(γ.erase i₀) → ι) Subtype.val := by
      ext a b
      rfl
    have hminor_erase : (A.submatrix (Subtype.val : ↥γ → ι) Subtype.val).principalMinor
        ({⟨i₀, hi₀_mem⟩}ᶜ) = A.principalMinor (γ.erase i₀) := by
      let equivErase : ↥(γ.erase i₀) ≃ ↥({⟨i₀, hi₀_mem⟩}ᶜ : Finset ↥γ) :=
        { toFun := fun x ↦ ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩, by
            simp only [Finset.mem_compl, Finset.mem_singleton]
            intro h
            exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
          invFun := fun y ↦ ⟨y.1.1, Finset.mem_erase.mpr ⟨fun h ↦ by
            have := Finset.mem_compl.mp y.2
            exact this (Finset.mem_singleton.mpr (Subtype.ext h)), y.1.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Matrix.principalMinor_def, Matrix.principalMinor_def,
        ← Matrix.det_submatrix_equiv_self equivErase]
      rfl
    rw [Matrix.principalMinor_def B γ, hB_sub_eq, Matrix.det_add_diagonal_piSingle,
      ← Matrix.principalMinor_def A γ, hminor_erase]
  rw [hB_minor] at hdet_split
  have hmin1 : 0 ≤ A.principalMinor γ := hP0.principalMinor_nonneg γ
  have hmin2 : 0 ≤ A.principalMinor (γ.erase i₀) := hP0.principalMinor_nonneg (γ.erase i₀)
  have hmin2_zero : A.principalMinor (γ.erase i₀) = 0 := by nlinarith
  rw [Matrix.principalMinor_def] at hmin2_zero
  obtain ⟨w_sub, hw_sub_ne, hAw_sub⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hmin2_zero
  let w : ι → ℝ := fun i ↦ if h : i ∈ γ.erase i₀ then w_sub ⟨i, h⟩ else 0
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hw_sub_ne
    ext ⟨i, hi⟩
    have := congrFun h0 i
    dsimp [w] at this
    simp only [hi, ↓reduceDIte] at this
    exact this
  have hw_had : ∀ i, w i * (A *ᵥ w) i = 0 := by
    intro i
    by_cases hi : i ∈ γ.erase i₀
    · have hrow : (A *ᵥ w) i = 0 := by
        have hi0 := congrFun hAw_sub ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at hi0 ⊢
        have hsum : ∑ x, A i x * w x = ∑ x ∈ γ.erase i₀, A i x * w x := by
          symm
          refine Finset.sum_subset (Finset.subset_univ (α := ι) (γ.erase i₀)) fun j _ hj ↦ ?_
          dsimp [w]
          rw [dite_eq_right (fun h' ↦ absurd h' hj), mul_zero]
        rw [← hi0, hsum, ← Finset.sum_coe_sort (γ.erase i₀) (fun x ↦ A i x * w x)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [w]
        simp only [j.2, ite_true]
      rw [hrow, mul_zero]
    · dsimp [w]
      rw [dite_eq_right (fun h' ↦ absurd h' hi), zero_mul]
  have hAw : A *ᵥ w = 0 := hcomp w hw_had
  obtain ⟨i₁, hwi₁⟩ := Function.ne_iff.mp hw_ne
  have hi₁_erase : i₁ ∈ γ.erase i₀ := by
    by_contra hnot
    apply hwi₁
    dsimp [w]
    rw [dite_eq_right (fun h' ↦ absurd h' hnot)]
  have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁_erase).1
  have hi₁_γ : i₁ ∈ γ := Finset.mem_of_mem_erase hi₁_erase
  let v' : ι → ℝ := v - (v i₁ / w i₁) • w
  have hv'_i₀ : v' i₀ = v i₀ := by
    have hwi₀ : w i₀ = 0 := by
      dsimp [w]
      rw [dite_eq_right (fun h' ↦ absurd h' (Finset.notMem_erase i₀ γ))]
    simp [v', hwi₀]
  have hAv' : A *ᵥ v' = A *ᵥ v := by
    simp [v', Matrix.mulVec_sub, Matrix.mulVec_smul, hAw]
  have hv'_neg : v' i₀ * (A *ᵥ v') i₀ < 0 := by
    rw [hv'_i₀, hAv']
    exact hv_neg
  have hv'_zero : ∀ i, i ≠ i₀ → v' i * (A *ᵥ v') i = 0 := by
    intro i hne
    rw [hAv']
    by_cases hiγ : i ∈ γ
    · rw [hAv_off i hiγ hne, mul_zero]
    · have hvi : v i = 0 := by
        by_contra hne'
        exact hiγ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩)
      have hwi : w i = 0 := by
        have hnot : i ∉ γ.erase i₀ := fun h ↦ hiγ (Finset.mem_of_mem_erase h)
        dsimp [w]
        rw [dite_eq_right (fun h' ↦ absurd h' hnot)]
      simp [v', hvi, hwi]
  have hsupp_sub : (Finset.univ.filter fun i ↦ v' i ≠ 0) ⊂ γ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro i hi
      have hv'i : v' i ≠ 0 := (Finset.mem_filter.mp hi).2
      by_contra hiγ
      have hvi : v i = 0 := by
        by_contra hne'
        exact hiγ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩)
      have hwi : w i = 0 := by
        have hnot : i ∉ γ.erase i₀ := fun h ↦ hiγ (Finset.mem_of_mem_erase h)
        dsimp [w]
        rw [dite_eq_right (fun h' ↦ absurd h' hnot)]
      exact hv'i (by simp [v', hvi, hwi])
    · intro heq
      have hi₁_mem : i₁ ∈ Finset.univ.filter fun i ↦ v' i ≠ 0 := heq.symm ▸ hi₁_γ
      have hv'i₁ : v' i₁ ≠ 0 := (Finset.mem_filter.mp hi₁_mem).2
      exact hv'i₁ (by simp [v', div_mul_cancel₀ _ hwi₁])
  have hlt_card :
      (Finset.univ.filter fun i ↦ v' i ≠ 0).card < (Finset.univ.filter fun i ↦ v i ≠ 0).card :=
    Finset.card_lt_card hsupp_sub
  rw [hcard] at hlt_card
  exact Nat.find_min hex hlt_card ⟨v', rfl, hv'_neg, hv'_zero⟩

private lemma ivt_shrink_negHad {A : Matrix ι ι ℝ} {z w : ι → ℝ} {α : Finset ι}
    (hα : α.Nonempty) (hα_eq : α = negHadSet A z)
    (hw_off : ∀ i ∉ α, ∀ t : ℝ, (z + t • w) i * (A *ᵥ (z + t • w)) i = 0)
    {t₀ : ℝ} (ht₀ : ∃ i₀ ∈ α, (z + t₀ • w) i₀ * (A *ᵥ (z + t₀ • w)) i₀ = 0) :
    ∃ t : ℝ, (∀ i, (z + t • w) i * (A *ᵥ (z + t • w)) i ≤ 0) ∧
      (negHadSet A (z + t • w)).card < α.card := by
  classical
  let g : ℝ → ℝ := fun t ↦ α.sup' hα fun i ↦ (z + t • w) i * (A *ᵥ (z + t • w)) i
  have hg_cont : Continuous g := by
    refine Continuous.finset_sup'_apply hα fun i _ ↦ ?_
    have h1 : Continuous (fun t : ℝ ↦ (z + t • w) i) := by fun_prop
    have h2 : Continuous (fun t : ℝ ↦ (A *ᵥ (z + t • w)) i) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact h1.mul h2
  have hg0 : g 0 < 0 := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    rw [hα_eq] at hi
    simpa [negHadSet] using (Finset.mem_filter.mp hi).2
  have hgt₀ : 0 ≤ g t₀ := by
    obtain ⟨i₀, hi₀, hzero⟩ := ht₀
    calc (0 : ℝ) = (z + t₀ • w) i₀ * (A *ᵥ (z + t₀ • w)) i₀ := hzero.symm
      _ ≤ g t₀ := Finset.le_sup' (fun i ↦ (z + t₀ • w) i * (A *ᵥ (z + t₀ • w)) i) hi₀
  have hex_t : ∃ t : ℝ, g t = 0 := by
    rcases le_total 0 t₀ with hle | hle
    · obtain ⟨t, _, ht⟩ := intermediate_value_Icc hle hg_cont.continuousOn ⟨hg0.le, hgt₀⟩
      exact ⟨t, ht⟩
    · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hle hg_cont.continuousOn ⟨hg0.le, hgt₀⟩
      exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hex_t
  refine ⟨t, fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ α
    · calc (z + t • w) i * (A *ᵥ (z + t • w)) i ≤ g t :=
          Finset.le_sup' (fun j ↦ (z + t • w) j * (A *ᵥ (z + t • w)) j) hi
        _ = 0 := ht
    · exact (hw_off i hi t).le
  · obtain ⟨i₁, hi₁, hi₁_eq⟩ := Finset.exists_mem_eq_sup' hα
      (fun i ↦ (z + t • w) i * (A *ᵥ (z + t • w)) i)
    change g t = (z + t • w) i₁ * (A *ᵥ (z + t • w)) i₁ at hi₁_eq
    rw [ht] at hi₁_eq
    have hsub : negHadSet A (z + t • w) ⊆ α.erase i₁ := by
      intro i hi
      have hneg : (z + t • w) i * (A *ᵥ (z + t • w)) i < 0 := (Finset.mem_filter.mp hi).2
      have hiα : i ∈ α := by
        by_contra hnot
        rw [hw_off i hnot t] at hneg
        exact lt_irrefl 0 hneg
      have hne : i ≠ i₁ := by
        rintro rfl
        linarith
      exact Finset.mem_erase.mpr ⟨hne, hiα⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hi₁)

/-- **Theorem 2.2** (``, `samplepaper.tex:L216–224`, Xu 1999): A matrix `A` is column
adequate if and only if `A` is column competent and `A` is a `P₀`-matrix. -/
theorem isColumnAdequate_iff_isColumnCompetent_and_isP0Matrix [DecidableEq ι] {A : Matrix ι ι ℝ} :
    IsColumnAdequate A ↔ IsColumnCompetent A ∧ A.IsP0Matrix := by
  constructor
  · intro hA
    refine ⟨hA.isColumnCompetent, ?_⟩
    rw [Matrix.isP0Matrix_iff_forall_exists_ne_zero_and_mul_mulVec_nonneg]
    intro z hz
    by_contra hnot
    push Not at hnot
    have hnonpos : ∀ i, z i * (A *ᵥ z) i ≤ 0 := by
      intro i
      by_cases hzi : z i = 0
      · simp [hzi]
      · exact (hnot i hzi).le
    have hAz : A *ᵥ z = 0 := hA z hnonpos
    obtain ⟨i, hzi⟩ := Function.ne_iff.mp hz
    have hlt := hnot i hzi
    rw [hAz, Pi.zero_apply, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  · rintro ⟨hcomp, hP0⟩
    have hind : ∀ (k m : ℕ) (z : ι → ℝ),
        (negHadSet A z).card ≤ k →
        (Finset.univ.filter fun i ↦ z i ≠ 0).card ≤ m →
        (∀ i, z i * (A *ᵥ z) i ≤ 0) → A *ᵥ z = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro z hk hm hnonpos
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · have hempty : negHadSet A z = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
            refine hcomp z fun i ↦ ?_
            have hnotlt : ¬ z i * (A *ᵥ z) i < 0 := by
              intro hlt
              have : i ∈ negHadSet A z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
              rw [hempty] at this
              exact Finset.notMem_empty i this
            exact le_antisymm (hnonpos i) (not_lt.mp hnotlt)
          · by_cases hlt_k : (negHadSet A z).card < k
            · exact ihk (negHadSet A z).card hlt_k m z le_rfl hm hnonpos
            · by_contra hAz_ne
              have hk_eq : (negHadSet A z).card = k := Nat.le_antisymm hk (not_lt.mp hlt_k)
              let α := negHadSet A z
              have hα : α.Nonempty := Finset.card_pos.mp (hk_eq ▸ hk_pos)
              let S := Finset.univ.filter fun i ↦ z i ≠ 0
              let J₁ := S \ α
              have hαS : α ⊆ S := by
                intro i hi
                have hneg : z i * (A *ᵥ z) i < 0 := (Finset.mem_filter.mp hi).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h0 ↦ ?_⟩
                rw [h0, zero_mul] at hneg
                exact lt_irrefl 0 hneg
              have hJ₁_card : J₁.card + α.card = S.card := Finset.card_sdiff_add_card_eq_card hαS
              have hAv_prop : ∀ (v : ι → ℝ), (∀ i, i ∉ S → v i = 0) →
                  (∀ i ∈ J₁, (A *ᵥ v) i = 0) →
                  ∀ (i : ι), i ∉ α → ∀ t : ℝ, (z + t • v) i * (A *ᵥ (z + t • v)) i = 0 := by
                intro v hvS hvJ i hiα t
                by_cases hiS : i ∈ S
                · have hiJ : i ∈ J₁ := Finset.mem_sdiff.mpr ⟨hiS, hiα⟩
                  have hnotneg : ¬ z i * (A *ᵥ z) i < 0 := by
                    intro hlt
                    exact hiα (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
                  have hzero_i : z i * (A *ᵥ z) i = 0 := le_antisymm (hnonpos i) (not_lt.mp hnotneg)
                  have hzi : z i ≠ 0 := (Finset.mem_filter.mp hiS).2
                  have hAzi : (A *ᵥ z) i = 0 := (mul_eq_zero.mp hzero_i).resolve_left hzi
                  simp [Matrix.mulVec_add, Matrix.mulVec_smul, hAzi, hvJ i hiJ]
                · have hzi : z i = 0 := by
                    by_contra hne
                    exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
                  simp [hzi, hvS i hiS]
              have hex_v : ∃ v : ι → ℝ, v ≠ 0 ∧ (∀ i, i ∉ S → v i = 0) ∧
                  (∀ i ∈ J₁, (A *ᵥ v) i = 0) ∧ (2 ≤ α.card → ∃ i₀ ∈ α, v i₀ = 0) := by
                by_cases h2 : 2 ≤ α.card
                · obtain ⟨i₀, hi₀⟩ := hα
                  have hlt2 : J₁.card + 1 < S.card := by omega
                  have hi₀J : i₀ ∉ J₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hi₀
                  obtain ⟨v, hvne, hvi₀, hvS, hvJ⟩ :=
                    exists_ker_avoid_coord (A := A) Finset.sdiff_subset hlt2 i₀ (hαS hi₀) hi₀J
                  exact ⟨v, hvne, hvS, hvJ, fun _ ↦ ⟨i₀, hi₀, hvi₀⟩⟩
                · have hlt1 : J₁.card < S.card := by
                    have hpos := hα.card_pos
                    omega
                  obtain ⟨v, hvne, hvS, hvJ⟩ :=
                    exists_ker_support_subset (A := A) Finset.sdiff_subset hlt1
                  exact ⟨v, hvne, hvS, hvJ, fun h ↦ absurd h h2⟩
              obtain ⟨v, hvne, hvS, hvJ, hv_avoid⟩ := hex_v
              by_cases hAv0 : A *ᵥ v = 0
              · by_cases hex_α : ∃ i₀ ∈ α, v i₀ ≠ 0
                · obtain ⟨i₀, hi₀, hvi₀⟩ := hex_α
                  let t₀ := -(z i₀ / v i₀)
                  obtain ⟨t, ht_nonpos, ht_lt⟩ := ivt_shrink_negHad hα rfl (hAv_prop v hvS hvJ)
                    (t₀ := t₀) ⟨i₀, hi₀, by simp [t₀, div_mul_cancel₀ _ hvi₀]⟩
                  have hAz' : A *ᵥ (z + t • v) ≠ 0 := by
                    simp [Matrix.mulVec_add, Matrix.mulVec_smul, hAv0, hAz_ne]
                  exact hAz' (ihk (negHadSet A (z + t • v)).card (hk_eq ▸ ht_lt)
                    (Finset.univ.filter fun i ↦ (z + t • v) i ≠ 0).card (z + t • v)
                    le_rfl le_rfl ht_nonpos)
                · push Not at hex_α
                  obtain ⟨i₀, hvi₀⟩ := Function.ne_iff.mp hvne
                  have hi₀S : i₀ ∈ S := by
                    by_contra hnot
                    exact hvi₀ (hvS i₀ hnot)
                  let t₀ := -(z i₀ / v i₀)
                  let z' := z + t₀ • v
                  have hAz' : A *ᵥ z' = A *ᵥ z := by
                    simp [z', Matrix.mulVec_add, Matrix.mulVec_smul, hAv0]
                  have hz'_nonpos : ∀ i, z' i * (A *ᵥ z') i ≤ 0 := by
                    intro i
                    by_cases hiα : i ∈ α
                    · simp [z', hex_α i hiα, hAz', hnonpos i]
                    · exact (hAv_prop v hvS hvJ i hiα t₀).le
                  have hneg_eq : negHadSet A z' = α := by
                    ext i
                    simp only [negHadSet, Finset.mem_filter, Finset.mem_univ, true_and, α]
                    by_cases hiα : i ∈ α
                    · simp [z', hex_α i hiα, hAz']
                    · have h0 := hAv_prop v hvS hvJ i hiα t₀
                      have hnot : ¬ z i * (A *ᵥ z) i < 0 := by
                        intro hlt
                        exact hiα (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
                      change (z + t₀ • v) i * (A *ᵥ (z + t₀ • v)) i < 0 ↔ z i * (A *ᵥ z) i < 0
                      rw [h0]
                      simp [hnot]
                  have hsupp_sub : (Finset.univ.filter fun i ↦ z' i ≠ 0) ⊂ S := by
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨?_, ?_⟩
                    · intro i hi
                      have hz'i : z' i ≠ 0 := (Finset.mem_filter.mp hi).2
                      by_contra hiS
                      have hzi : z i = 0 := by
                        by_contra hne
                        exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
                      exact hz'i (by simp [z', hzi, hvS i hiS])
                    · intro heq
                      have hi₀_mem : i₀ ∈ Finset.univ.filter fun i ↦ z' i ≠ 0 := heq.symm ▸ hi₀S
                      have hz'i₀ : z' i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
                      exact hz'i₀ (by simp [z', t₀, div_mul_cancel₀ _ hvi₀])
                  have hm_lt : (Finset.univ.filter fun i ↦ z' i ≠ 0).card < m :=
                    lt_of_lt_of_le (Finset.card_lt_card hsupp_sub) hm
                  have hAz'_ne : A *ᵥ z' ≠ 0 := hAz'.symm ▸ hAz_ne
                  exact hAz'_ne (ihm (Finset.univ.filter fun i ↦ z' i ≠ 0).card hm_lt z'
                    (hneg_eq ▸ hk) le_rfl hz'_nonpos)
              · by_cases hex_pos : ∃ i₀ ∈ α, 0 < v i₀ * (A *ᵥ v) i₀
                · obtain ⟨i₀, hi₀, hpos⟩ := hex_pos
                  let c₀ := z i₀ * (A *ᵥ z) i₀
                  let c₁ := z i₀ * (A *ᵥ v) i₀ + v i₀ * (A *ᵥ z) i₀
                  let c₂ := v i₀ * (A *ᵥ v) i₀
                  let T : ℝ := max 1 ((|c₀| + |c₁| + 1) / c₂)
                  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
                  have hT_bound : (|c₀| + |c₁| + 1) / c₂ ≤ T := le_max_right _ _
                  have hT_mul : |c₀| + |c₁| + 1 ≤ T * c₂ := (div_le_iff₀ hpos).mp hT_bound
                  have hT_eval : 0 < (z + T • v) i₀ * (A *ᵥ (z + T • v)) i₀ := by
                    have hexp : (z + T • v) i₀ * (A *ᵥ (z + T • v)) i₀ =
                        c₀ + T * c₁ + T * (T * c₂) := by
                      simp only [c₀, c₁, c₂, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
                        Pi.smul_apply, smul_eq_mul]
                      ring
                    rw [hexp]
                    have hc₀_le : -|c₀| ≤ c₀ := neg_abs_le c₀
                    have hc₁_le : -(T * |c₁|) ≤ T * c₁ := by
                      have := mul_le_mul_of_nonneg_left (neg_abs_le c₁) hT_pos.le
                      linarith
                    have h1T : (1 : ℝ) ≤ T := le_max_left _ _
                    have hTT_mul : T * (|c₀| + |c₁| + 1) ≤ T * (T * c₂) :=
                      mul_le_mul_of_nonneg_left hT_mul hT_pos.le
                    have h_expand : |c₀| + T * |c₁| + 1 ≤ T * (|c₀| + |c₁| + 1) := by
                      nlinarith [abs_nonneg c₀, abs_nonneg c₁]
                    linarith
                  let g : ℝ → ℝ := fun t ↦ α.sup' hα fun i ↦ (z + t • v) i * (A *ᵥ (z + t • v)) i
                  have hg_cont : Continuous g := by
                    refine Continuous.finset_sup'_apply hα fun i _ ↦ ?_
                    have h1 : Continuous (fun t : ℝ ↦ (z + t • v) i) := by fun_prop
                    have h2 : Continuous (fun t : ℝ ↦ (A *ᵥ (z + t • v)) i) := by
                      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
                        smul_eq_mul]
                      fun_prop
                    exact h1.mul h2
                  have hg0 : g 0 < 0 := by
                    rw [Finset.sup'_lt_iff]
                    intro i hi
                    simpa [α, negHadSet] using (Finset.mem_filter.mp hi).2
                  have hgT : 0 < g T := lt_of_lt_of_le hT_eval
                    (Finset.le_sup' (fun i ↦ (z + T • v) i * (A *ᵥ (z + T • v)) i) hi₀)
                  obtain ⟨t, ht_mem, ht⟩ :=
                    intermediate_value_Icc hT_pos.le hg_cont.continuousOn ⟨hg0.le, hgT.le⟩
                  have ht_pos : 0 < t := by
                    rcases ht_mem.1.eq_or_lt with rfl | hlt
                    · linarith
                    · exact hlt
                  let z' := z + t • v
                  have hz'_nonpos : ∀ i, z' i * (A *ᵥ z') i ≤ 0 := by
                    intro i
                    by_cases hi : i ∈ α
                    · calc z' i * (A *ᵥ z') i ≤ g t :=
                          Finset.le_sup' (fun j ↦ (z + t • v) j * (A *ᵥ (z + t • v)) j) hi
                        _ = 0 := ht
                    · exact (hAv_prop v hvS hvJ i hi t).le
                  have hz'_lt : (negHadSet A z').card < k := by
                    obtain ⟨i₁, hi₁, hi₁_eq⟩ := Finset.exists_mem_eq_sup' hα
                      (fun i ↦ (z + t • v) i * (A *ᵥ (z + t • v)) i)
                    change g t = (z + t • v) i₁ * (A *ᵥ (z + t • v)) i₁ at hi₁_eq
                    rw [ht] at hi₁_eq
                    have hsub : negHadSet A z' ⊆ α.erase i₁ := by
                      intro i hi
                      have hneg : z' i * (A *ᵥ z') i < 0 := (Finset.mem_filter.mp hi).2
                      have hiα : i ∈ α := by
                        by_contra hnot
                        rw [hAv_prop v hvS hvJ i hnot t] at hneg
                        exact lt_irrefl 0 hneg
                      have hne : i ≠ i₁ := by
                        rintro rfl
                        linarith
                      exact Finset.mem_erase.mpr ⟨hne, hiα⟩
                    rw [← hk_eq]
                    exact lt_of_le_of_lt (Finset.card_le_card hsub)
                      (Finset.card_erase_lt_of_mem hi₁)
                  by_cases hAz' : A *ᵥ z' = 0
                  · have hAz_eq : A *ᵥ z = -(t • (A *ᵥ v)) := by
                      have h0 : A *ᵥ z + t • (A *ᵥ v) = 0 := by
                        simpa [z', Matrix.mulVec_add, Matrix.mulVec_smul] using hAz'
                      exact eq_neg_of_add_eq_zero_left h0
                    have hzi₀_neg : z i₀ * (A *ᵥ z) i₀ < 0 := (Finset.mem_filter.mp hi₀).2
                    have hsame : 0 < z i₀ * (A *ᵥ v) i₀ := by
                      rw [hAz_eq, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hzi₀_neg
                      have h1 : 0 < t * (z i₀ * (A *ᵥ v) i₀) := by linarith
                      exact pos_of_mul_pos_right h1 ht_pos.le
                    have hz'i₀_ne : z' i₀ ≠ 0 := by
                      intro h0
                      have hzi₀_eq : z i₀ = -(t * v i₀) := by
                        simp only [z', Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
                        linarith
                      have hprod1 : 0 < -(t * v i₀) * (A *ᵥ v) i₀ := by rwa [hzi₀_eq] at hsame
                      have hprod2 : 0 < t * (v i₀ * (A *ᵥ v) i₀) := mul_pos ht_pos hpos
                      linarith
                    have hz'S : ∀ i, i ∉ S → z' i = 0 := by
                      intro i hiS
                      have hzi : z i = 0 := by
                        by_contra hne
                        exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
                      simp [z', hzi, hvS i hiS]
                    have hz'J : ∀ i ∈ J₁, (A *ᵥ z') i = 0 := fun i _ ↦ by simp [hAz']
                    let s₀ := -(z i₀ / z' i₀)
                    obtain ⟨s, hs_nonpos, hs_lt⟩ := ivt_shrink_negHad hα rfl (hAv_prop z' hz'S hz'J)
                      (t₀ := s₀) ⟨i₀, hi₀, by simp [s₀, div_mul_cancel₀ _ hz'i₀_ne]⟩
                    have hAz'' : A *ᵥ (z + s • z') ≠ 0 := by
                      simp [Matrix.mulVec_add, Matrix.mulVec_smul, hAz', hAz_ne]
                    exact hAz'' (ihk (negHadSet A (z + s • z')).card (hk_eq ▸ hs_lt)
                      (Finset.univ.filter fun i ↦ (z + s • z') i ≠ 0).card (z + s • z')
                      le_rfl le_rfl hs_nonpos)
                  · exact hAz' (ihk (negHadSet A z').card hz'_lt
                      (Finset.univ.filter fun i ↦ z' i ≠ 0).card z' le_rfl le_rfl hz'_nonpos)
                · push Not at hex_pos
                  have hv_nonpos : ∀ i, v i * (A *ᵥ v) i ≤ 0 := by
                    intro i
                    by_cases hiα : i ∈ α
                    · exact hex_pos i hiα
                    · by_cases hiS : i ∈ S
                      · have hiJ : i ∈ J₁ := Finset.mem_sdiff.mpr ⟨hiS, hiα⟩
                        rw [hvJ i hiJ, mul_zero]
                      · simp [hvS i hiS]
                  by_cases h2 : 2 ≤ α.card
                  · obtain ⟨i₀, hi₀, hvi₀⟩ := hv_avoid h2
                    have hv_sub : negHadSet A v ⊆ α.erase i₀ := by
                      intro i hi
                      have hneg : v i * (A *ᵥ v) i < 0 := (Finset.mem_filter.mp hi).2
                      have hiα : i ∈ α := by
                        by_contra hnot
                        have h0 : v i * (A *ᵥ v) i = 0 := by
                          by_cases hiS : i ∈ S
                          · rw [hvJ i (Finset.mem_sdiff.mpr ⟨hiS, hnot⟩), mul_zero]
                          · simp [hvS i hiS]
                        linarith
                      have hne : i ≠ i₀ := by
                        rintro rfl
                        simp [hvi₀] at hneg
                      exact Finset.mem_erase.mpr ⟨hne, hiα⟩
                    have hv_lt : (negHadSet A v).card < k := by
                      rw [← hk_eq]
                      exact lt_of_le_of_lt (Finset.card_le_card hv_sub)
                        (Finset.card_erase_lt_of_mem hi₀)
                    exact hAv0 (ihk (negHadSet A v).card hv_lt
                      (Finset.univ.filter fun i ↦ v i ≠ 0).card v le_rfl le_rfl hv_nonpos)
                  · have hk1 : α.card = 1 := by
                      have hpos := hα.card_pos
                      omega
                    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hk1
                    have hi₀ : i₀ ∈ α := by simp [hi₀_eq]
                    have hv_off : ∀ i, i ≠ i₀ → v i * (A *ᵥ v) i = 0 := by
                      intro i hne
                      have hiα : i ∉ α := by simp [hi₀_eq, hne]
                      by_cases hiS : i ∈ S
                      · rw [hvJ i (Finset.mem_sdiff.mpr ⟨hiS, hiα⟩), mul_zero]
                      · simp [hvS i hiS]
                    have hvi₀_neg : v i₀ * (A *ᵥ v) i₀ < 0 := by
                      rcases (hv_nonpos i₀).eq_or_lt with heq | hlt
                      · exfalso
                        apply hAv0
                        refine hcomp v fun i ↦ ?_
                        by_cases h : i = i₀
                        · subst h
                          exact heq
                        · exact hv_off i h
                      · exact hlt
                    exact absurd ⟨v, i₀, hvi₀_neg, hv_off⟩
                      (not_exists_single_neg_hadamard hcomp hP0)
    exact fun z hz ↦ hind (negHadSet A z).card (Finset.univ.filter fun i ↦ z i ≠ 0).card
      z le_rfl le_rfl hz

end Preliminaries

end Papers.arxiv_2108_06495
