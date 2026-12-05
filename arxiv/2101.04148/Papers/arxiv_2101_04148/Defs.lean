module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl, "Convex
   $(0,1)$-Matrices and Their Epitopes", arXiv:2101.04148 (v1),
   https://arxiv.org/abs/2101.04148. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GaleRyser.Basic
public import PaperLib.Optimization.IntegerProgramming.IntervalMatrix
public import PaperLib.Combinatorics.Derangements.Excedance

/-!
# Foundational Definitions for Convex `(0,1)`-Matrices and Epitopes

Core definitions, decidability instances, and `@[simp]` / `_def` APIs for
*Convex $(0,1)$-Matrices and Their Epitopes* (`arXiv:2101.04148v1`), stated on canonical
`Matrix.IsZeroOneValued`, `Matrix.HasRowConsecutiveOnes`, `Matrix.rowSum`, `Matrix.colSum`, and
`Equiv.Perm.IsDescentAt` carriers.

## Main declarations

* `Papers.arxiv_2101_04148.IsRowConvex`, `Papers.arxiv_2101_04148.IsColConvex`,
  `Papers.arxiv_2101_04148.IsConvex`: consecutive-ones convexity predicates on `(0,1)`-matrices
  via `Matrix.HasRowConsecutiveOnes`.
* `Papers.arxiv_2101_04148.zeroOneClass`, `Papers.arxiv_2101_04148.convexClass`,
  `Papers.arxiv_2101_04148.IsConvexClass`: line-sum classes $\mathcal{A}(R,S)$ and
  $\mathcal{C}_{m,n}(R,S)$.
* `Papers.arxiv_2101_04148.allOnes`, `Papers.arxiv_2101_04148.flipRows`,
  `Papers.arxiv_2101_04148.flipCols`, `Papers.arxiv_2101_04148.flipBoth`: all-ones matrices
  and reflection symmetries.
* `Papers.arxiv_2101_04148.hasDescent`, `Papers.arxiv_2101_04148.IsGrassmannian`,
  `Papers.arxiv_2101_04148.IsBigrassmannian`: Grassmannian and bigrassmannian permutations via
  `Equiv.Perm.IsDescentAt`.
* `Papers.arxiv_2101_04148.HasNoZeroLines`, `Papers.arxiv_2101_04148.rookAdj`,
  `Papers.arxiv_2101_04148.IsRookConnected`, `Papers.arxiv_2101_04148.IsPolyomino`,
  `Papers.arxiv_2101_04148.IsGenPolyomino`: connectivity and polyomino predicates.
* `Papers.arxiv_2101_04148.seStep`, `Papers.arxiv_2101_04148.swStep`,
  `Papers.arxiv_2101_04148.neStep`, `Papers.arxiv_2101_04148.nwStep`,
  `Papers.arxiv_2101_04148.IsSESource`, `Papers.arxiv_2101_04148.IsSWSource`,
  `Papers.arxiv_2101_04148.IsNESource`, `Papers.arxiv_2101_04148.IsNWSource`,
  `Papers.arxiv_2101_04148.IsDirectionalSource`, `Papers.arxiv_2101_04148.IsDirected`:
  directional sources and connectedness.
* `Papers.arxiv_2101_04148.inDiagram`, `Papers.arxiv_2101_04148.diagram`,
  `Papers.arxiv_2101_04148.inEssentialSet`, `Papers.arxiv_2101_04148.essentialSet`,
  `Papers.arxiv_2101_04148.nwRank`, `Papers.arxiv_2101_04148.rankedEssentialSet`: diagrams
  and ranked essential sets.
* `Papers.arxiv_2101_04148.IsInterchange`, `Papers.arxiv_2101_04148.applyInterchange`,
  `Papers.arxiv_2101_04148.rowSupport`, `Papers.arxiv_2101_04148.colSupport`,
  `Papers.arxiv_2101_04148.IsOneShiftPair`: `2 × 2` interchanges, line supports, and 1-shifts.

## Source correspondence

Corresponds to the definitions in Sections 1, 2, and 4 of
`main.tex` (`arXiv:2101.04148v1`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_04148

open Finset
open scoped Matrix

variable {m n : ℕ}

/-! ### 0. Zero-one matrix entry and line-sum API -/

/-- A `{0, 1}`-valued matrix satisfies `A i j = 0` whenever `A i j ≠ 1`. -/
lemma eq_zero_of_ne_one {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    {i : Fin m} {j : Fin n} (h : A i j ≠ 1) : A i j = 0 :=
  (hA i j).resolve_right h

/-- A `{0, 1}`-valued matrix satisfies `A i j = 1` whenever `A i j ≠ 0`. -/
lemma eq_one_of_ne_zero {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    {i : Fin m} {j : Fin n} (h : A i j ≠ 0) : A i j = 1 :=
  (hA i j).resolve_left h

/-- Every entry of a `{0, 1}`-valued `ℕ`-matrix is at most `1`. -/
lemma entry_le_one {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    (i : Fin m) (j : Fin n) : A i j ≤ 1 :=
  (Matrix.isZeroOneValued_nat_iff_le_one A).mp hA i j

/-- The row sum of a `{0, 1}`-valued `ℕ`-matrix counts columns holding `1`. -/
lemma rowSum_eq_card_filter {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued) (i : Fin m) :
    A.rowSum i = (univ.filter fun j : Fin n ↦ A i j = 1).card := by
  rw [Matrix.rowSum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hA i j with h | h <;> simp [h]

/-- The column sum of a `{0, 1}`-valued `ℕ`-matrix counts rows holding `1`. -/
lemma colSum_eq_card_filter {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued) (j : Fin n) :
    A.colSum j = (univ.filter fun i : Fin m ↦ A i j = 1).card := by
  have hAT : Aᵀ.IsZeroOneValued := fun c r ↦ hA r c
  exact rowSum_eq_card_filter hAT j

/-- Every row sum of a `{0, 1}`-valued `Fin m × Fin n` matrix is at most `n`. -/
lemma rowSum_le {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued) (i : Fin m) :
    A.rowSum i ≤ n := by
  simpa using hA.rowSum_le_card i

/-- Every column sum of a `{0, 1}`-valued `Fin m × Fin n` matrix is at most `m`. -/
lemma colSum_le {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued) (j : Fin n) :
    A.colSum j ≤ m := by
  simpa using hA.colSum_le_card j

/-! ### 1. Convexity predicates, line-sum classes, and permutations -/

/-- A `{0, 1}`-valued matrix `A : Matrix (Fin m) (Fin n) ℕ` is *row convex* if the ones in every
row occur consecutively. -/
public abbrev IsRowConvex (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  A.HasRowConsecutiveOnes

/-- A `{0, 1}`-valued matrix `A : Matrix (Fin m) (Fin n) ℕ` is *column convex* if the ones in every
column occur consecutively. -/
public abbrev IsColConvex (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  Aᵀ.HasRowConsecutiveOnes

/-- A `{0, 1}`-valued matrix `A : Matrix (Fin m) (Fin n) ℕ` is *convex* if it is both row convex
and column convex. -/
def IsConvex (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  IsRowConvex A ∧ IsColConvex A

lemma isRowConvex_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsRowConvex A ↔ A.IsZeroOneValued ∧ ∀ i : Fin m, ∀ j₁ j₂ j₃ : Fin n,
      j₁ ≤ j₂ → j₂ ≤ j₃ → A i j₁ = 1 → A i j₃ = 1 → A i j₂ = 1 := by
  rw [IsRowConvex, Matrix.hasRowConsecutiveOnes_iff, Matrix.isZeroOneValued_iff]
  exact and_congr Iff.rfl ⟨fun h i j₁ j₂ j₃ h12 h23 ↦ h i j₁ j₃ j₂ h12 h23,
    fun h i j₁ j₃ j₂ h12 h23 ↦ h i j₁ j₂ j₃ h12 h23⟩

lemma isColConvex_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsColConvex A ↔ A.IsZeroOneValued ∧ ∀ j : Fin n, ∀ i₁ i₂ i₃ : Fin m,
      i₁ ≤ i₂ → i₂ ≤ i₃ → A i₁ j = 1 → A i₃ j = 1 → A i₂ j = 1 := by
  rw [IsColConvex, Matrix.hasRowConsecutiveOnes_iff]
  simp only [Matrix.isZeroOneValued_iff, Matrix.transpose_apply]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨fun i j ↦ h0 j i, fun j i₁ i₂ i₃ h12 h23 ↦ h1 j i₁ i₃ i₂ h12 h23⟩,
    fun ⟨h0, h1⟩ ↦ ⟨fun i j ↦ h0 j i, fun j i₁ i₃ i₂ h12 h23 ↦ h1 j i₁ i₂ i₃ h12 h23⟩⟩

lemma isConvex_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsConvex A ↔ IsRowConvex A ∧ IsColConvex A := Iff.rfl

lemma isRowConvex_def (A : Matrix (Fin m) (Fin n) ℕ) :
    IsRowConvex A ↔ A.IsZeroOneValued ∧ ∀ i : Fin m, ∀ j₁ j₂ j₃ : Fin n,
      j₁ ≤ j₂ → j₂ ≤ j₃ → A i j₁ = 1 → A i j₃ = 1 → A i j₂ = 1 :=
  isRowConvex_iff A

lemma isColConvex_def (A : Matrix (Fin m) (Fin n) ℕ) :
    IsColConvex A ↔ A.IsZeroOneValued ∧ ∀ j : Fin n, ∀ i₁ i₂ i₃ : Fin m,
      i₁ ≤ i₂ → i₂ ≤ i₃ → A i₁ j = 1 → A i₃ j = 1 → A i₂ j = 1 :=
  isColConvex_iff A

lemma isConvex_def (A : Matrix (Fin m) (Fin n) ℕ) :
    IsConvex A ↔ IsRowConvex A ∧ IsColConvex A := Iff.rfl

/-- Decidability of `IsRowConvex`. -/
instance instDecidableIsRowConvex (A : Matrix (Fin m) (Fin n) ℕ) : Decidable (IsRowConvex A) :=
  @decidable_of_iff' _ _ (isRowConvex_iff A)
    (@instDecidableAnd _ _ (Matrix.decidableIsZeroOneValued A)
      (@Fintype.decidableForallFintype (Fin m) _ (fun _ ↦
        @Fintype.decidableForallFintype (Fin n) _ (fun _ ↦
          @Fintype.decidableForallFintype (Fin n) _ (fun _ ↦
            @Fintype.decidableForallFintype (Fin n) _ (fun _ ↦ inferInstance) _) _) _) _))

/-- Decidability of `IsColConvex`. -/
instance instDecidableIsColConvex (A : Matrix (Fin m) (Fin n) ℕ) : Decidable (IsColConvex A) :=
  @decidable_of_iff' _ _ (isColConvex_iff A)
    (@instDecidableAnd _ _ (Matrix.decidableIsZeroOneValued A)
      (@Fintype.decidableForallFintype (Fin n) _ (fun _ ↦
        @Fintype.decidableForallFintype (Fin m) _ (fun _ ↦
          @Fintype.decidableForallFintype (Fin m) _ (fun _ ↦
            @Fintype.decidableForallFintype (Fin m) _ (fun _ ↦ inferInstance) _) _) _) _))

/-- Decidability of `IsConvex`. -/
instance instDecidableIsConvex (A : Matrix (Fin m) (Fin n) ℕ) : Decidable (IsConvex A) :=
  @instDecidableAnd _ _ (instDecidableIsRowConvex A) (instDecidableIsColConvex A)

/-- Every convex matrix is `{0, 1}`-valued. -/
lemma IsConvex.isZeroOneValued {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A) :
    A.IsZeroOneValued := hA.1.entry_eq_zero_or_one

/-- Every row-convex matrix is `{0, 1}`-valued. -/
lemma IsRowConvex.isZeroOneValued {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsRowConvex A) :
    A.IsZeroOneValued := hA.entry_eq_zero_or_one

/-- Every column-convex matrix is `{0, 1}`-valued. -/
lemma IsColConvex.isZeroOneValued {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsColConvex A) :
    A.IsZeroOneValued := fun i j ↦ hA.entry_eq_zero_or_one j i

/-- Consecutive-ones interpolation in a row-convex matrix. -/
lemma IsRowConvex.eq_one_of_le_of_le {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsRowConvex A)
    (i : Fin m) {j₁ j₂ j₃ : Fin n} (h12 : j₁ ≤ j₂) (h23 : j₂ ≤ j₃)
    (h1 : A i j₁ = 1) (h3 : A i j₃ = 1) : A i j₂ = 1 :=
  Matrix.HasRowConsecutiveOnes.eq_one_of_le_of_le hA i (j₁ := j₁) (j₂ := j₃) (j := j₂)
    h12 h23 h1 h3

/-- Consecutive-ones interpolation in a column-convex matrix. -/
lemma IsColConvex.eq_one_of_le_of_le {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsColConvex A)
    (j : Fin n) {i₁ i₂ i₃ : Fin m} (h12 : i₁ ≤ i₂) (h23 : i₂ ≤ i₃)
    (h1 : A i₁ j = 1) (h3 : A i₃ j = 1) : A i₂ j = 1 :=
  Matrix.HasRowConsecutiveOnes.eq_one_of_le_of_le hA j (j₁ := i₁) (j₂ := i₃) (j := i₂)
    h12 h23 h1 h3

/-- Consecutive-ones row interpolation in a convex matrix. -/
lemma IsConvex.row_eq_one_of_le_of_le {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    (i : Fin m) {j₁ j₂ j₃ : Fin n} (h12 : j₁ ≤ j₂) (h23 : j₂ ≤ j₃)
    (h1 : A i j₁ = 1) (h3 : A i j₃ = 1) : A i j₂ = 1 :=
  hA.1.eq_one_of_le_of_le i h12 h23 h1 h3

/-- Consecutive-ones column interpolation in a convex matrix. -/
lemma IsConvex.col_eq_one_of_le_of_le {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    (j : Fin n) {i₁ i₂ i₃ : Fin m} (h12 : i₁ ≤ i₂) (h23 : i₂ ≤ i₃)
    (h1 : A i₁ j = 1) (h3 : A i₃ j = 1) : A i₂ j = 1 :=
  hA.2.eq_one_of_le_of_le j h12 h23 h1 h3

/-- Constructor for `IsRowConvex` from `{0, 1}`-valuedness and row interpolation. -/
lemma isRowConvex_mk {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hrow : ∀ i : Fin m, ∀ j₁ j₂ j₃ : Fin n,
      j₁ ≤ j₂ → j₂ ≤ j₃ → A i j₁ = 1 → A i j₃ = 1 → A i j₂ = 1) : IsRowConvex A :=
  (isRowConvex_iff A).mpr ⟨hzo, hrow⟩

/-- Constructor for `IsColConvex` from `{0, 1}`-valuedness and column interpolation. -/
lemma isColConvex_mk {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hcol : ∀ j : Fin n, ∀ i₁ i₂ i₃ : Fin m,
      i₁ ≤ i₂ → i₂ ≤ i₃ → A i₁ j = 1 → A i₃ j = 1 → A i₂ j = 1) : IsColConvex A :=
  (isColConvex_iff A).mpr ⟨hzo, hcol⟩

/-- Constructor for `IsConvex` from `{0, 1}`-valuedness and row/column interpolation. -/
lemma isConvex_mk {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hrow : ∀ i : Fin m, ∀ j₁ j₂ j₃ : Fin n,
      j₁ ≤ j₂ → j₂ ≤ j₃ → A i j₁ = 1 → A i j₃ = 1 → A i j₂ = 1)
    (hcol : ∀ j : Fin n, ∀ i₁ i₂ i₃ : Fin m,
      i₁ ≤ i₂ → i₂ ≤ i₃ → A i₁ j = 1 → A i₃ j = 1 → A i₂ j = 1) : IsConvex A :=
  ⟨isRowConvex_mk hzo hrow, isColConvex_mk hzo hcol⟩

/-- Transposition swaps row convexity and column convexity. -/
lemma isRowConvex_transpose_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsRowConvex Aᵀ ↔ IsColConvex A := Iff.rfl

/-- Transposition swaps column convexity and row convexity. -/
lemma isColConvex_transpose_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsColConvex Aᵀ ↔ IsRowConvex A := Iff.rfl

/-- Transposition preserves convexity. -/
@[simp, grind =] lemma isConvex_transpose_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsConvex Aᵀ ↔ IsConvex A := by
  rw [isConvex_iff, isConvex_iff, isRowConvex_transpose_iff, isColConvex_transpose_iff, and_comm]

/-- The zero matrix is convex. -/
theorem isConvex_zero : IsConvex (0 : Matrix (Fin m) (Fin n) ℕ) := by
  rw [isConvex_iff, isRowConvex_iff, isColConvex_iff]
  refine ⟨⟨fun _ _ ↦ Or.inl rfl, ?_⟩, ⟨fun _ _ ↦ Or.inl rfl, ?_⟩⟩ <;> simp

/-- The `m × n` all-ones matrix $J_{m,n}$. -/
def allOnes (m n : ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun _ _ ↦ 1

lemma allOnes_def (m n : ℕ) : allOnes m n = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =] lemma allOnes_apply (i : Fin m) (j : Fin n) : allOnes m n i j = 1 := rfl

@[simp, grind =] lemma rowSum_allOnes (i : Fin m) : (allOnes m n).rowSum i = n := by
  simp [Matrix.rowSum_apply]

@[simp, grind =] lemma colSum_allOnes (j : Fin n) : (allOnes m n).colSum j = m := by
  simp [Matrix.colSum_apply]

/-- The all-ones matrix $J_{m,n}$ is convex. -/
theorem isConvex_allOnes : IsConvex (allOnes m n) := by
  rw [isConvex_iff, isRowConvex_iff, isColConvex_iff]
  refine ⟨⟨fun _ _ ↦ Or.inr rfl, ?_⟩, ⟨fun _ _ ↦ Or.inr rfl, ?_⟩⟩ <;> simp

/-- Every permutation matrix is convex. -/
theorem isConvex_permMatrix (σ : Equiv.Perm (Fin n)) : IsConvex (σ.permMatrix ℕ) := by
  rw [isConvex_iff, isRowConvex_iff, isColConvex_iff]
  have hzo : (σ.permMatrix ℕ).IsZeroOneValued := Matrix.isZeroOneValued_permMatrix σ
  refine ⟨⟨hzo, fun i j₁ j₂ j₃ h12 h23 h1 h3 ↦ ?_⟩, ⟨hzo, fun j i₁ i₂ i₃ h12 h23 h1 h3 ↦ ?_⟩⟩
  · have hj1 : σ i = j₁ := by
      by_contra hne; rw [Matrix.permMatrix_apply] at h1; simp [hne] at h1
    have hj3 : σ i = j₃ := by
      by_contra hne; rw [Matrix.permMatrix_apply] at h3; simp [hne] at h3
    have heq : j₁ = j₂ := le_antisymm h12 (h23.trans (hj1.symm.trans hj3).symm.le)
    rwa [← heq]
  · have hi1 : σ i₁ = j := by
      by_contra hne; rw [Matrix.permMatrix_apply] at h1; simp [hne] at h1
    have hi3 : σ i₃ = j := by
      by_contra hne; rw [Matrix.permMatrix_apply] at h3; simp [hne] at h3
    have heq : i₁ = i₂ := le_antisymm h12 (h23.trans (σ.injective (hi1.trans hi3.symm)).symm.le)
    rwa [← heq]

/-- The Ryser class $\mathcal{A}(R, S)$ of all $m \times n$ `{0, 1}`-valued matrices with row-sum
vector `R` and column-sum vector `S`. -/
def zeroOneClass (R : Fin m → ℕ) (S : Fin n → ℕ) : Set (Matrix (Fin m) (Fin n) ℕ) :=
  {A | A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S}

/-- The convex subclass $\mathcal{C}_{m,n}(R, S)$ of all convex matrices in $\mathcal{A}(R, S)$. -/
def convexClass (R : Fin m → ℕ) (S : Fin n → ℕ) : Set (Matrix (Fin m) (Fin n) ℕ) :=
  {A | IsConvex A ∧ A.rowSum = R ∧ A.colSum = S}

lemma zeroOneClass_def (R : Fin m → ℕ) (S : Fin n → ℕ) :
    zeroOneClass R S = {A | A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S} := rfl

lemma convexClass_def (R : Fin m → ℕ) (S : Fin n → ℕ) :
    convexClass R S = {A | IsConvex A ∧ A.rowSum = R ∧ A.colSum = S} := rfl

@[simp, grind =] lemma mem_zeroOneClass {R : Fin m → ℕ} {S : Fin n → ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} :
    A ∈ zeroOneClass R S ↔ A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S := Iff.rfl

@[simp, grind =] lemma mem_convexClass {R : Fin m → ℕ} {S : Fin n → ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} :
    A ∈ convexClass R S ↔ IsConvex A ∧ A.rowSum = R ∧ A.colSum = S := Iff.rfl

/-- Every matrix in $\mathcal{C}_{m,n}(R, S)$ belongs to $\mathcal{A}(R, S)$. -/
lemma convexClass_subset_zeroOneClass (R : Fin m → ℕ) (S : Fin n → ℕ) :
    convexClass R S ⊆ zeroOneClass R S :=
  fun _ ⟨hC, hR, hS⟩ ↦ ⟨hC.isZeroOneValued, hR, hS⟩

/-- A Ryser class $\mathcal{A}(R, S)$ is a *convex-class* if every matrix in $\mathcal{A}(R, S)$
is convex, equivalently $\mathcal{A}(R, S) = \mathcal{C}_{m,n}(R, S)$. -/
def IsConvexClass (R : Fin m → ℕ) (S : Fin n → ℕ) : Prop :=
  zeroOneClass R S = convexClass R S

lemma isConvexClass_def (R : Fin m → ℕ) (S : Fin n → ℕ) :
    IsConvexClass R S ↔ zeroOneClass R S = convexClass R S := Iff.rfl

lemma isConvexClass_iff (R : Fin m → ℕ) (S : Fin n → ℕ) :
    IsConvexClass R S ↔ ∀ A ∈ zeroOneClass R S, IsConvex A := by
  constructor
  · intro h A hA
    rw [isConvexClass_def] at h
    rw [h] at hA
    exact hA.1
  · intro h
    rw [isConvexClass_def]
    exact Set.Subset.antisymm (fun A hA ↦ ⟨h A hA, hA.2⟩) (convexClass_subset_zeroOneClass R S)

/-- Transposing `(R, S)` preserves the convex-class property. -/
lemma IsConvexClass.symm_transpose {R : Fin m → ℕ} {S : Fin n → ℕ} (hRS : IsConvexClass R S) :
    IsConvexClass S R := by
  rw [isConvexClass_iff] at hRS ⊢
  intro M hM
  rw [← isConvex_transpose_iff]
  exact hRS Mᵀ ⟨fun i j ↦ hM.1 j i, hM.2.2, hM.2.1⟩

/-- Index `i` is a descent of permutation `σ : Equiv.Perm (Fin n)` if `i + 1 < n` and
`σ (i + 1) < σ i`. -/
public abbrev hasDescent (σ : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  σ.IsDescentAt i

/-- Decidability of `hasDescent`. -/
instance instDecidableHasDescent (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Decidable (hasDescent σ i) :=
  Equiv.Perm.instDecidablePredIsDescentAt σ i

/-- A permutation `σ` is *Grassmannian* if it has a unique descent. -/
def IsGrassmannian (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃! i : Fin n, hasDescent σ i

/-- Decidability of `IsGrassmannian`. -/
instance instDecidableIsGrassmannian (σ : Equiv.Perm (Fin n)) :
    Decidable (IsGrassmannian σ) :=
  decidable_of_iff (∃ i : Fin n, hasDescent σ i ∧ ∀ j : Fin n, hasDescent σ j → j = i)
    (by simp [IsGrassmannian, ExistsUnique])

/-- A permutation `σ` is *bigrassmannian* if both `σ` and `σ⁻¹` are Grassmannian. -/
def IsBigrassmannian (σ : Equiv.Perm (Fin n)) : Prop :=
  IsGrassmannian σ ∧ IsGrassmannian σ⁻¹

/-- Decidability of `IsBigrassmannian`. -/
instance instDecidableIsBigrassmannian (σ : Equiv.Perm (Fin n)) :
    Decidable (IsBigrassmannian σ) :=
  instDecidableAnd

lemma hasDescent_def (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    hasDescent σ i ↔ ∃ hi : i.1 + 1 < n, σ ⟨i.1 + 1, hi⟩ < σ i :=
  Equiv.Perm.isDescentAt_iff σ i

lemma isGrassmannian_def (σ : Equiv.Perm (Fin n)) :
    IsGrassmannian σ ↔ ∃! i : Fin n, hasDescent σ i := Iff.rfl

lemma isBigrassmannian_def (σ : Equiv.Perm (Fin n)) :
    IsBigrassmannian σ ↔ IsGrassmannian σ ∧ IsGrassmannian σ⁻¹ := Iff.rfl

/-- A permutation `σ` is Grassmannian iff its descent count (`Equiv.Perm.descentCount`) equals
`1`. -/
lemma isGrassmannian_iff_descentCount_eq_one (σ : Equiv.Perm (Fin n)) :
    IsGrassmannian σ ↔ σ.descentCount = 1 := by
  rw [isGrassmannian_def, Equiv.Perm.descentCount_def, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun j hj ↦ ?_⟩⟩
    · exact (Equiv.Perm.mem_descentSet_iff σ i).mpr hi
    · exact huniq j ((Equiv.Perm.mem_descentSet_iff σ j).mp hj)
  · rintro ⟨i, hi⟩
    refine ⟨i, (Equiv.Perm.mem_descentSet_iff σ i).mp (hi ▸ Finset.mem_singleton_self i),
      fun j hj ↦ Finset.mem_singleton.mp (hi ▸ (Equiv.Perm.mem_descentSet_iff σ j).mpr hj)⟩

/-! ### 2. Reflections and symmetries -/

/-- Vertical reflection of a matrix: reverses row order (`i ↦ i.rev`). -/
def flipRows (A : Matrix (Fin m) (Fin n) ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  A.submatrix Fin.rev id

/-- Horizontal reflection of a matrix: reverses column order (`j ↦ j.rev`). -/
def flipCols (A : Matrix (Fin m) (Fin n) ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  A.submatrix id Fin.rev

/-- 180-degree rotation of a matrix: reverses both row and column order. -/
def flipBoth (A : Matrix (Fin m) (Fin n) ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  A.submatrix Fin.rev Fin.rev

lemma flipRows_def (A : Matrix (Fin m) (Fin n) ℕ) : flipRows A = A.submatrix Fin.rev id := rfl
lemma flipCols_def (A : Matrix (Fin m) (Fin n) ℕ) : flipCols A = A.submatrix id Fin.rev := rfl
lemma flipBoth_def (A : Matrix (Fin m) (Fin n) ℕ) :
    flipBoth A = A.submatrix Fin.rev Fin.rev := rfl

@[simp, grind =] lemma flipRows_apply (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) (j : Fin n) :
    flipRows A i j = A i.rev j := rfl

@[simp, grind =] lemma flipCols_apply (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) (j : Fin n) :
    flipCols A i j = A i j.rev := rfl

@[simp, grind =] lemma flipBoth_apply (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) (j : Fin n) :
    flipBoth A i j = A i.rev j.rev := rfl

@[simp, grind =] lemma flipRows_flipRows (A : Matrix (Fin m) (Fin n) ℕ) :
    flipRows (flipRows A) = A := by ext i j; simp

@[simp, grind =] lemma flipCols_flipCols (A : Matrix (Fin m) (Fin n) ℕ) :
    flipCols (flipCols A) = A := by ext i j; simp

@[simp, grind =] lemma flipBoth_flipBoth (A : Matrix (Fin m) (Fin n) ℕ) :
    flipBoth (flipBoth A) = A := by ext i j; simp

/-- Vertical reflection preserves `{0, 1}`-valuedness. -/
lemma isZeroOneValued_flipRows_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    (flipRows A).IsZeroOneValued ↔ A.IsZeroOneValued :=
  Matrix.isZeroOneValued_submatrix_equiv_iff Fin.revPerm (Equiv.refl (Fin n))

/-- Horizontal reflection preserves `{0, 1}`-valuedness. -/
lemma isZeroOneValued_flipCols_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    (flipCols A).IsZeroOneValued ↔ A.IsZeroOneValued :=
  Matrix.isZeroOneValued_submatrix_equiv_iff (Equiv.refl (Fin m)) Fin.revPerm

/-- 180-degree rotation preserves `{0, 1}`-valuedness. -/
lemma isZeroOneValued_flipBoth_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    (flipBoth A).IsZeroOneValued ↔ A.IsZeroOneValued :=
  Matrix.isZeroOneValued_submatrix_equiv_iff Fin.revPerm Fin.revPerm

/-- Vertical reflection preserves convexity. -/
@[simp, grind =] lemma isConvex_flipRows_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsConvex (flipRows A) ↔ IsConvex A := by
  have h1 : ∀ B : Matrix (Fin m) (Fin n) ℕ, IsConvex B → IsConvex (flipRows B) := by
    intro B hB
    have hzo : (flipRows B).IsZeroOneValued :=
      (isZeroOneValued_flipRows_iff B).mpr hB.isZeroOneValued
    exact isConvex_mk hzo
      (fun i j₁ j₂ j₃ h12 h23 ↦ hB.row_eq_one_of_le_of_le i.rev h12 h23)
      (fun j i₁ i₂ i₃ h12 h23 ha hc ↦ hB.col_eq_one_of_le_of_le j
        (Fin.rev_le_rev.mpr h23) (Fin.rev_le_rev.mpr h12) hc ha)
  exact ⟨fun h ↦ by simpa using h1 (flipRows A) h, h1 A⟩

/-- Horizontal reflection preserves convexity. -/
@[simp, grind =] lemma isConvex_flipCols_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsConvex (flipCols A) ↔ IsConvex A := by
  have h1 : ∀ B : Matrix (Fin m) (Fin n) ℕ, IsConvex B → IsConvex (flipCols B) := by
    intro B hB
    have hzo : (flipCols B).IsZeroOneValued :=
      (isZeroOneValued_flipCols_iff B).mpr hB.isZeroOneValued
    exact isConvex_mk hzo
      (fun i j₁ j₂ j₃ h12 h23 ha hc ↦ hB.row_eq_one_of_le_of_le i
        (Fin.rev_le_rev.mpr h23) (Fin.rev_le_rev.mpr h12) hc ha)
      (fun j i₁ i₂ i₃ h12 h23 ↦ hB.col_eq_one_of_le_of_le j.rev h12 h23)
  exact ⟨fun h ↦ by simpa using h1 (flipCols A) h, h1 A⟩

/-- 180-degree rotation preserves convexity. -/
@[simp, grind =] lemma isConvex_flipBoth_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsConvex (flipBoth A) ↔ IsConvex A := by
  have heq : flipBoth A = flipCols (flipRows A) := rfl
  rw [heq, isConvex_flipCols_iff, isConvex_flipRows_iff]

@[simp, grind =] lemma rowSum_flipRows (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) :
    (flipRows A).rowSum i = A.rowSum i.rev := rfl

@[simp, grind =] lemma colSum_flipRows (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) :
    (flipRows A).colSum j = A.colSum j := by
  simpa [Matrix.colSum_apply] using Equiv.sum_comp Fin.revPerm (fun i ↦ A i j)

@[simp, grind =] lemma rowSum_flipCols (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) :
    (flipCols A).rowSum i = A.rowSum i := by
  simpa [Matrix.rowSum_apply] using Equiv.sum_comp Fin.revPerm (fun j ↦ A i j)

@[simp, grind =] lemma colSum_flipCols (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) :
    (flipCols A).colSum j = A.colSum j.rev := rfl

@[simp, grind =] lemma rowSum_flipBoth (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) :
    (flipBoth A).rowSum i = A.rowSum i.rev := by
  have heq : flipBoth A = flipCols (flipRows A) := rfl
  rw [heq, rowSum_flipCols, rowSum_flipRows]

@[simp, grind =] lemma colSum_flipBoth (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) :
    (flipBoth A).colSum j = A.colSum j.rev := by
  have heq : flipBoth A = flipCols (flipRows A) := rfl
  rw [heq, colSum_flipCols, colSum_flipRows]

/-! ### 3. Rookwise connectivity, polyominoes, and directional sources -/

/-- A matrix `A : Matrix (Fin m) (Fin n) ℕ` has *no zero lines* if every row sum and every column
sum is positive. -/
def HasNoZeroLines (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  (∀ i : Fin m, 0 < A.rowSum i) ∧ ∀ j : Fin n, 0 < A.colSum j

lemma hasNoZeroLines_def (A : Matrix (Fin m) (Fin n) ℕ) :
    HasNoZeroLines A ↔ (∀ i : Fin m, 0 < A.rowSum i) ∧ ∀ j : Fin n, 0 < A.colSum j := Iff.rfl

lemma hasNoZeroLines_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    HasNoZeroLines A ↔ (∀ i : Fin m, 0 < A.rowSum i) ∧ ∀ j : Fin n, 0 < A.colSum j := Iff.rfl

/-- `HasNoZeroLines` is decidable. -/
instance instDecidableHasNoZeroLines (A : Matrix (Fin m) (Fin n) ℕ) :
    Decidable (HasNoZeroLines A) :=
  @instDecidableAnd _ _ (@Fintype.decidableForallFintype (Fin m) _ (fun _ ↦ inferInstance) _)
    (@Fintype.decidableForallFintype (Fin n) _ (fun _ ↦ inferInstance) _)

/-- Two positions `p, q : Fin m × Fin n` are *rookwise adjacent ones* in `A` if both hold `1` and
they share a row or column at Manhattan distance `1`. -/
def rookAdj (A : Matrix (Fin m) (Fin n) ℕ) (p q : Fin m × Fin n) : Prop :=
  A p.1 p.2 = 1 ∧ A q.1 q.2 = 1 ∧
    ((p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
      (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)))

lemma rookAdj_def (A : Matrix (Fin m) (Fin n) ℕ) (p q : Fin m × Fin n) :
    rookAdj A p q ↔ A p.1 p.2 = 1 ∧ A q.1 q.2 = 1 ∧
      ((p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
        (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1))) := Iff.rfl

/-- Rookwise adjacency is symmetric. -/
lemma rookAdj_symm {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : rookAdj A p q) : rookAdj A q p := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
  · exact Or.inl ⟨hr.symm, Or.inr hc⟩
  · exact Or.inl ⟨hr.symm, Or.inl hc⟩
  · exact Or.inr ⟨hc.symm, Or.inr hr⟩
  · exact Or.inr ⟨hc.symm, Or.inl hr⟩

/-- A `{0, 1}`-valued matrix `A` is *rookwise connected* (called *connected* in Brualdi–Dahl) if it
has no zero rows or zero columns and every pair of `1`-entries is connected by a rookwise path of
row- or column-adjacent `1`-entries. -/
def IsRookConnected (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  A.IsZeroOneValued ∧ HasNoZeroLines A ∧
    ∀ p q : Fin m × Fin n, A p.1 p.2 = 1 → A q.1 q.2 = 1 → Relation.ReflTransGen (rookAdj A) p q

lemma isRookConnected_def (A : Matrix (Fin m) (Fin n) ℕ) :
    IsRookConnected A ↔ A.IsZeroOneValued ∧ HasNoZeroLines A ∧
      ∀ p q : Fin m × Fin n, A p.1 p.2 = 1 → A q.1 q.2 = 1 →
        Relation.ReflTransGen (rookAdj A) p q := Iff.rfl

lemma isRookConnected_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsRookConnected A ↔ A.IsZeroOneValued ∧ HasNoZeroLines A ∧
      ∀ p q : Fin m × Fin n, A p.1 p.2 = 1 → A q.1 q.2 = 1 →
        Relation.ReflTransGen (rookAdj A) p q := Iff.rfl

/-- A *polyomino* is a rookwise connected convex `{0, 1}`-matrix. -/
def IsPolyomino (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  IsConvex A ∧ IsRookConnected A

lemma isPolyomino_def (A : Matrix (Fin m) (Fin n) ℕ) :
    IsPolyomino A ↔ IsConvex A ∧ IsRookConnected A := Iff.rfl

lemma isPolyomino_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsPolyomino A ↔ IsConvex A ∧ IsRookConnected A := Iff.rfl

/-- A *generalized polyomino* is a convex `{0, 1}`-matrix with no zero rows or zero columns. -/
def IsGenPolyomino (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  IsConvex A ∧ HasNoZeroLines A

lemma isGenPolyomino_def (A : Matrix (Fin m) (Fin n) ℕ) :
    IsGenPolyomino A ↔ IsConvex A ∧ HasNoZeroLines A := Iff.rfl

lemma isGenPolyomino_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsGenPolyomino A ↔ IsConvex A ∧ HasNoZeroLines A := Iff.rfl

/-- Every polyomino is a generalized polyomino. -/
lemma IsPolyomino.isGenPolyomino {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsPolyomino A) :
    IsGenPolyomino A := ⟨hA.1, hA.2.2.1⟩

/-- Vertical reflection preserves rookwise connectivity. -/
@[simp, grind =] lemma isRookConnected_flipRows_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsRookConnected (flipRows A) ↔ IsRookConnected A := by
  have h1 : ∀ B : Matrix (Fin m) (Fin n) ℕ, IsRookConnected B → IsRookConnected (flipRows B) := by
    rintro B ⟨hzo, ⟨hrow, hcol⟩, hconn⟩
    refine ⟨(isZeroOneValued_flipRows_iff B).mpr hzo,
      ⟨fun i ↦ by simpa using hrow i.rev, fun j ↦ by simpa using hcol j⟩, fun p q hp hq ↦ ?_⟩
    have hstep_rev : ∀ {x y : Fin m × Fin n}, Relation.ReflTransGen (rookAdj B) x y →
        Relation.ReflTransGen (rookAdj (flipRows B)) (x.1.rev, x.2) (y.1.rev, y.2) := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v _ huv ih =>
        refine ih.tail ⟨by simpa using huv.1, by simpa using huv.2.1, ?_⟩
        rcases huv.2.2 with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · exact Or.inl ⟨Fin.rev_inj.mpr hr, Or.inl hc⟩
        · exact Or.inl ⟨Fin.rev_inj.mpr hr, Or.inr hc⟩
        · exact Or.inr ⟨hc, Or.inr (by simpa [Fin.val_rev] using by omega)⟩
        · exact Or.inr ⟨hc, Or.inl (by simpa [Fin.val_rev] using by omega)⟩
    simpa using hstep_rev (hconn (p.1.rev, p.2) (q.1.rev, q.2) hp hq)
  exact ⟨fun h ↦ by simpa using h1 (flipRows A) h, h1 A⟩

/-- Horizontal reflection preserves rookwise connectivity. -/
@[simp, grind =] lemma isRookConnected_flipCols_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsRookConnected (flipCols A) ↔ IsRookConnected A := by
  have h1 : ∀ B : Matrix (Fin m) (Fin n) ℕ, IsRookConnected B → IsRookConnected (flipCols B) := by
    rintro B ⟨hzo, ⟨hrow, hcol⟩, hconn⟩
    refine ⟨(isZeroOneValued_flipCols_iff B).mpr hzo,
      ⟨fun i ↦ by simpa using hrow i, fun j ↦ by simpa using hcol j.rev⟩, fun p q hp hq ↦ ?_⟩
    have hstep_rev : ∀ {x y : Fin m × Fin n}, Relation.ReflTransGen (rookAdj B) x y →
        Relation.ReflTransGen (rookAdj (flipCols B)) (x.1, x.2.rev) (y.1, y.2.rev) := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v _ huv ih =>
        refine ih.tail ⟨by simpa using huv.1, by simpa using huv.2.1, ?_⟩
        rcases huv.2.2 with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · exact Or.inl ⟨hr, Or.inr (by simpa [Fin.val_rev] using by omega)⟩
        · exact Or.inl ⟨hr, Or.inl (by simpa [Fin.val_rev] using by omega)⟩
        · exact Or.inr ⟨Fin.rev_inj.mpr hc, Or.inl hr⟩
        · exact Or.inr ⟨Fin.rev_inj.mpr hc, Or.inr hr⟩
    simpa using hstep_rev (hconn (p.1, p.2.rev) (q.1, q.2.rev) hp hq)
  exact ⟨fun h ↦ by simpa using h1 (flipCols A) h, h1 A⟩

/-- 180-degree rotation preserves rookwise connectivity. -/
@[simp, grind =] lemma isRookConnected_flipBoth_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsRookConnected (flipBoth A) ↔ IsRookConnected A := by
  have heq : flipBoth A = flipCols (flipRows A) := rfl
  rw [heq, isRookConnected_flipCols_iff, isRookConnected_flipRows_iff]

@[simp, grind =] lemma isPolyomino_flipRows_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsPolyomino (flipRows A) ↔ IsPolyomino A := by
  rw [isPolyomino_iff, isPolyomino_iff, isConvex_flipRows_iff, isRookConnected_flipRows_iff]

@[simp, grind =] lemma isPolyomino_flipCols_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsPolyomino (flipCols A) ↔ IsPolyomino A := by
  rw [isPolyomino_iff, isPolyomino_iff, isConvex_flipCols_iff, isRookConnected_flipCols_iff]

@[simp, grind =] lemma isPolyomino_flipBoth_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsPolyomino (flipBoth A) ↔ IsPolyomino A := by
  rw [isPolyomino_iff, isPolyomino_iff, isConvex_flipBoth_iff, isRookConnected_flipBoth_iff]

@[simp, grind =] lemma hasNoZeroLines_flipRows_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    HasNoZeroLines (flipRows A) ↔ HasNoZeroLines A := by
  refine ⟨fun ⟨hr, hc⟩ ↦ ⟨fun i ↦ by simpa using hr i.rev, fun j ↦ by simpa using hc j⟩,
    fun ⟨hr, hc⟩ ↦ ⟨fun i ↦ by simpa using hr i.rev, fun j ↦ by simpa using hc j⟩⟩

@[simp, grind =] lemma hasNoZeroLines_flipCols_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    HasNoZeroLines (flipCols A) ↔ HasNoZeroLines A := by
  refine ⟨fun ⟨hr, hc⟩ ↦ ⟨fun i ↦ by simpa using hr i, fun j ↦ by simpa using hc j.rev⟩,
    fun ⟨hr, hc⟩ ↦ ⟨fun i ↦ by simpa using hr i, fun j ↦ by simpa using hc j.rev⟩⟩

@[simp, grind =] lemma hasNoZeroLines_flipBoth_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    HasNoZeroLines (flipBoth A) ↔ HasNoZeroLines A := by
  have heq : flipBoth A = flipCols (flipRows A) := rfl
  rw [heq, hasNoZeroLines_flipCols_iff, hasNoZeroLines_flipRows_iff]

@[simp, grind =] lemma isGenPolyomino_flipRows_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsGenPolyomino (flipRows A) ↔ IsGenPolyomino A := by
  rw [isGenPolyomino_iff, isGenPolyomino_iff, isConvex_flipRows_iff, hasNoZeroLines_flipRows_iff]

@[simp, grind =] lemma isGenPolyomino_flipCols_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsGenPolyomino (flipCols A) ↔ IsGenPolyomino A := by
  rw [isGenPolyomino_iff, isGenPolyomino_iff, isConvex_flipCols_iff, hasNoZeroLines_flipCols_iff]

@[simp, grind =] lemma isGenPolyomino_flipBoth_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsGenPolyomino (flipBoth A) ↔ IsGenPolyomino A := by
  rw [isGenPolyomino_iff, isGenPolyomino_iff, isConvex_flipBoth_iff, hasNoZeroLines_flipBoth_iff]

/-- A single southeast rookwise step between `1`-entries of `A`: moving either one column east or
one row south. -/
def seStep (A : Matrix (Fin m) (Fin n) ℕ) (p q : Fin m × Fin n) : Prop :=
  A p.1 p.2 = 1 ∧ A q.1 q.2 = 1 ∧
    ((p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨ (p.2 = q.2 ∧ p.1.1 + 1 = q.1.1))

lemma seStep_def (A : Matrix (Fin m) (Fin n) ℕ) (p q : Fin m × Fin n) :
    seStep A p q ↔ A p.1 p.2 = 1 ∧ A q.1 q.2 = 1 ∧
      ((p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨ (p.2 = q.2 ∧ p.1.1 + 1 = q.1.1)) := Iff.rfl

/-- A single southwest rookwise step between `1`-entries of `A`: moving either one column west or
one row south. -/
def swStep (A : Matrix (Fin m) (Fin n) ℕ) (p q : Fin m × Fin n) : Prop :=
  A p.1 p.2 = 1 ∧ A q.1 q.2 = 1 ∧
    ((p.1 = q.1 ∧ q.2.1 + 1 = p.2.1) ∨ (p.2 = q.2 ∧ p.1.1 + 1 = q.1.1))

/-- A single northeast rookwise step between `1`-entries of `A`: moving either one column east or
one row north. -/
def neStep (A : Matrix (Fin m) (Fin n) ℕ) (p q : Fin m × Fin n) : Prop :=
  A p.1 p.2 = 1 ∧ A q.1 q.2 = 1 ∧
    ((p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨ (p.2 = q.2 ∧ q.1.1 + 1 = p.1.1))

/-- A single northwest rookwise step between `1`-entries of `A`: moving either one column west or
one row north. -/
def nwStep (A : Matrix (Fin m) (Fin n) ℕ) (p q : Fin m × Fin n) : Prop :=
  A p.1 p.2 = 1 ∧ A q.1 q.2 = 1 ∧
    ((p.1 = q.1 ∧ q.2.1 + 1 = p.2.1) ∨ (p.2 = q.2 ∧ q.1.1 + 1 = p.1.1))

lemma swStep_def (A : Matrix (Fin m) (Fin n) ℕ) (p q : Fin m × Fin n) :
    swStep A p q ↔ A p.1 p.2 = 1 ∧ A q.1 q.2 = 1 ∧
      ((p.1 = q.1 ∧ q.2.1 + 1 = p.2.1) ∨ (p.2 = q.2 ∧ p.1.1 + 1 = q.1.1)) := Iff.rfl

lemma neStep_def (A : Matrix (Fin m) (Fin n) ℕ) (p q : Fin m × Fin n) :
    neStep A p q ↔ A p.1 p.2 = 1 ∧ A q.1 q.2 = 1 ∧
      ((p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨ (p.2 = q.2 ∧ q.1.1 + 1 = p.1.1)) := Iff.rfl

lemma nwStep_def (A : Matrix (Fin m) (Fin n) ℕ) (p q : Fin m × Fin n) :
    nwStep A p q ↔ A p.1 p.2 = 1 ∧ A q.1 q.2 = 1 ∧
      ((p.1 = q.1 ∧ q.2.1 + 1 = p.2.1) ∨ (p.2 = q.2 ∧ q.1.1 + 1 = p.1.1)) := Iff.rfl

/-- Every southeast step is a rookwise adjacency step. -/
lemma seStep_imp_rookAdj {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : seStep A p q) : rookAdj A p q := by
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with ⟨hr, hc⟩ | ⟨hc, hr⟩
  · exact Or.inl ⟨hr, Or.inl hc⟩
  · exact Or.inr ⟨hc, Or.inl hr⟩

/-- Every southwest step is a rookwise adjacency step. -/
lemma swStep_imp_rookAdj {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : swStep A p q) : rookAdj A p q := by
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with ⟨hr, hc⟩ | ⟨hc, hr⟩
  · exact Or.inl ⟨hr, Or.inr hc⟩
  · exact Or.inr ⟨hc, Or.inl hr⟩

/-- Every northeast step is a rookwise adjacency step. -/
lemma neStep_imp_rookAdj {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : neStep A p q) : rookAdj A p q := by
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with ⟨hr, hc⟩ | ⟨hc, hr⟩
  · exact Or.inl ⟨hr, Or.inl hc⟩
  · exact Or.inr ⟨hc, Or.inr hr⟩

/-- Every northwest step is a rookwise adjacency step. -/
lemma nwStep_imp_rookAdj {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : nwStep A p q) : rookAdj A p q := by
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with ⟨hr, hc⟩ | ⟨hc, hr⟩
  · exact Or.inl ⟨hr, Or.inr hc⟩
  · exact Or.inr ⟨hc, Or.inr hr⟩

/-- Southeast reachability respects entrywise coordinate order. -/
lemma le_of_reflTransGen_seStep {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : Relation.ReflTransGen (seStep A) p q) : p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | tail _ hstep ih =>
    rcases hstep.2.2 with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · exact ⟨hr ▸ ih.1, le_trans ih.2 (Fin.le_iff_val_le_val.mpr (by omega))⟩
    · exact ⟨le_trans ih.1 (Fin.le_iff_val_le_val.mpr (by omega)), hc ▸ ih.2⟩

/-- Position `s` is a *southeast source* (SE-source) of `A`. -/
def IsSESource (A : Matrix (Fin m) (Fin n) ℕ) (s : Fin m × Fin n) : Prop :=
  A s.1 s.2 = 1 ∧ ∀ p : Fin m × Fin n, A p.1 p.2 = 1 → Relation.ReflTransGen (seStep A) s p

/-- Position `s` is a *southwest source* (SW-source) of `A`. -/
def IsSWSource (A : Matrix (Fin m) (Fin n) ℕ) (s : Fin m × Fin n) : Prop :=
  IsSESource (flipCols A) (s.1, s.2.rev)

/-- Position `s` is a *northeast source* (NE-source) of `A`. -/
def IsNESource (A : Matrix (Fin m) (Fin n) ℕ) (s : Fin m × Fin n) : Prop :=
  IsSESource (flipRows A) (s.1.rev, s.2)

/-- Position `s` is a *northwest source* (NW-source) of `A`. -/
def IsNWSource (A : Matrix (Fin m) (Fin n) ℕ) (s : Fin m × Fin n) : Prop :=
  IsSESource (flipBoth A) (s.1.rev, s.2.rev)

/-- Position `s` is a directional source (SE, SW, NE, or NW) of `A`. -/
public abbrev IsDirectionalSource (A : Matrix (Fin m) (Fin n) ℕ) (s : Fin m × Fin n) : Prop :=
  IsSESource A s ∨ IsSWSource A s ∨ IsNESource A s ∨ IsNWSource A s

lemma isSESource_def (A : Matrix (Fin m) (Fin n) ℕ) (s : Fin m × Fin n) :
    IsSESource A s ↔ A s.1 s.2 = 1 ∧
      ∀ p : Fin m × Fin n, A p.1 p.2 = 1 → Relation.ReflTransGen (seStep A) s p := Iff.rfl

lemma isSESource_iff (A : Matrix (Fin m) (Fin n) ℕ) (s : Fin m × Fin n) :
    IsSESource A s ↔ A s.1 s.2 = 1 ∧
      ∀ p : Fin m × Fin n, A p.1 p.2 = 1 → Relation.ReflTransGen (seStep A) s p := Iff.rfl

lemma isSWSource_def (A : Matrix (Fin m) (Fin n) ℕ) (s : Fin m × Fin n) :
    IsSWSource A s ↔ IsSESource (flipCols A) (s.1, s.2.rev) := Iff.rfl

lemma isNESource_def (A : Matrix (Fin m) (Fin n) ℕ) (s : Fin m × Fin n) :
    IsNESource A s ↔ IsSESource (flipRows A) (s.1.rev, s.2) := Iff.rfl

lemma isNWSource_def (A : Matrix (Fin m) (Fin n) ℕ) (s : Fin m × Fin n) :
    IsNWSource A s ↔ IsSESource (flipBoth A) (s.1.rev, s.2.rev) := Iff.rfl

private lemma isSESource_transport_iff {A B : Matrix (Fin m) (Fin n) ℕ}
    {step : (Fin m × Fin n) → (Fin m × Fin n) → Prop}
    (e : Fin m × Fin n → Fin m × Fin n) (he : ∀ p, e (e p) = p)
    (hEntry : ∀ p, B (e p).1 (e p).2 = A p.1 p.2)
    (hStep : ∀ p q, seStep B (e p) (e q) ↔ step p q)
    (s : Fin m × Fin n) :
    IsSESource B (e s) ↔ A s.1 s.2 = 1 ∧
      ∀ p : Fin m × Fin n, A p.1 p.2 = 1 → Relation.ReflTransGen step s p := by
  have hRT_fwd : ∀ {x y : Fin m × Fin n},
      Relation.ReflTransGen (seStep B) x y → Relation.ReflTransGen step (e x) (e y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      exact ih.tail ((hStep (e u) (e v)).mp (by simpa only [he] using huv))
  have hRT_bwd : ∀ {x y : Fin m × Fin n},
      Relation.ReflTransGen step x y → Relation.ReflTransGen (seStep B) (e x) (e y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ huv ih => exact ih.tail ((hStep _ _).mpr huv)
  constructor
  · intro h
    refine ⟨(hEntry s).symm.trans h.1, fun p hp ↦ ?_⟩
    have h0 := hRT_fwd (h.2 (e p) ((hEntry p).trans hp))
    rwa [he, he] at h0
  · rintro ⟨hs, hreach⟩
    refine ⟨(hEntry s).trans hs, fun q hq ↦ ?_⟩
    have hp : A (e q).1 (e q).2 = 1 := by rw [← hEntry (e q), he]; exact hq
    have h0 := hRT_bwd (hreach (e q) hp)
    rwa [he] at h0

/-- Characterization of SW-sources directly via southwest rookwise steps `swStep`. -/
lemma isSWSource_iff_swStep (A : Matrix (Fin m) (Fin n) ℕ) (s : Fin m × Fin n) :
    IsSWSource A s ↔ A s.1 s.2 = 1 ∧
      ∀ p : Fin m × Fin n, A p.1 p.2 = 1 → Relation.ReflTransGen (swStep A) s p := by
  rw [isSWSource_def]
  refine isSESource_transport_iff (fun p : Fin m × Fin n ↦ (p.1, p.2.rev))
    (fun p ↦ by simp) (fun p ↦ by simp) (fun p q ↦ ?_) s
  simp only [seStep_def, swStep_def, flipCols_apply, Fin.rev_rev, Fin.rev_inj]
  have hcol : p.2.rev.1 + 1 = q.2.rev.1 ↔ q.2.1 + 1 = p.2.1 := by
    have hp := p.2.isLt; have hq := q.2.isLt
    simp only [Fin.val_rev]; omega
  rw [hcol]

/-- Characterization of NE-sources directly via northeast rookwise steps `neStep`. -/
lemma isNESource_iff_neStep (A : Matrix (Fin m) (Fin n) ℕ) (s : Fin m × Fin n) :
    IsNESource A s ↔ A s.1 s.2 = 1 ∧
      ∀ p : Fin m × Fin n, A p.1 p.2 = 1 → Relation.ReflTransGen (neStep A) s p := by
  rw [isNESource_def]
  refine isSESource_transport_iff (fun p : Fin m × Fin n ↦ (p.1.rev, p.2))
    (fun p ↦ by simp) (fun p ↦ by simp) (fun p q ↦ ?_) s
  simp only [seStep_def, neStep_def, flipRows_apply, Fin.rev_rev, Fin.rev_inj]
  have hrow : p.1.rev.1 + 1 = q.1.rev.1 ↔ q.1.1 + 1 = p.1.1 := by
    have hp := p.1.isLt; have hq := q.1.isLt
    simp only [Fin.val_rev]; omega
  rw [hrow]

/-- Characterization of NW-sources directly via northwest rookwise steps `nwStep`. -/
lemma isNWSource_iff_nwStep (A : Matrix (Fin m) (Fin n) ℕ) (s : Fin m × Fin n) :
    IsNWSource A s ↔ A s.1 s.2 = 1 ∧
      ∀ p : Fin m × Fin n, A p.1 p.2 = 1 → Relation.ReflTransGen (nwStep A) s p := by
  rw [isNWSource_def]
  refine isSESource_transport_iff (fun p : Fin m × Fin n ↦ (p.1.rev, p.2.rev))
    (fun p ↦ by simp) (fun p ↦ by simp) (fun p q ↦ ?_) s
  simp only [seStep_def, nwStep_def, flipBoth_apply, Fin.rev_rev, Fin.rev_inj]
  have hcol : p.2.rev.1 + 1 = q.2.rev.1 ↔ q.2.1 + 1 = p.2.1 := by
    have hp := p.2.isLt; have hq := q.2.isLt
    simp only [Fin.val_rev]; omega
  have hrow : p.1.rev.1 + 1 = q.1.rev.1 ↔ q.1.1 + 1 = p.1.1 := by
    have hp := p.1.isLt; have hq := q.1.isLt
    simp only [Fin.val_rev]; omega
  rw [hcol, hrow]

/-- An SE-source of `A` is unique whenever it exists. -/
theorem IsSESource.unique {A : Matrix (Fin m) (Fin n) ℕ} {s₁ s₂ : Fin m × Fin n}
    (h₁ : IsSESource A s₁) (h₂ : IsSESource A s₂) : s₁ = s₂ := by
  have h12 := le_of_reflTransGen_seStep (h₁.2 s₂ h₂.1)
  have h21 := le_of_reflTransGen_seStep (h₂.2 s₁ h₁.1)
  exact Prod.ext (le_antisymm h12.1 h21.1) (le_antisymm h12.2 h21.2)

/-- A `{0, 1}`-matrix with an SE-source and no zero lines has its SE-source at `(0, 0)`. -/
theorem IsSESource.eq_zero_zero_of_hasNoZeroLines {A : Matrix (Fin m) (Fin n) ℕ}
    (hzo : A.IsZeroOneValued) (hno : HasNoZeroLines A) {s : Fin m × Fin n}
    (hs : IsSESource A s) : s.1.1 = 0 ∧ s.2.1 = 0 := by
  have hm : 0 < m := Fin.pos s.1
  have hn : 0 < n := Fin.pos s.2
  have hrow0 : 0 < A.rowSum ⟨0, hm⟩ := hno.1 ⟨0, hm⟩
  rw [rowSum_eq_card_filter hzo, Finset.card_pos] at hrow0
  obtain ⟨j0, hj0⟩ := hrow0
  simp only [mem_filter, mem_univ, true_and] at hj0
  have hcol0 : 0 < A.colSum ⟨0, hn⟩ := hno.2 ⟨0, hn⟩
  rw [colSum_eq_card_filter hzo, Finset.card_pos] at hcol0
  obtain ⟨i0, hi0⟩ := hcol0
  simp only [mem_filter, mem_univ, true_and] at hi0
  have hle1 := (le_of_reflTransGen_seStep (hs.2 (⟨0, hm⟩, j0) hj0)).1
  have hle2 := (le_of_reflTransGen_seStep (hs.2 (i0, ⟨0, hn⟩) hi0)).2
  exact ⟨Nat.eq_zero_of_le_zero hle1, Nat.eq_zero_of_le_zero hle2⟩

/-- A matrix `A` is *directed* if it has a source of at least one of the four directional types. -/
def IsDirected (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  ∃ s : Fin m × Fin n, IsDirectionalSource A s

lemma isDirected_def (A : Matrix (Fin m) (Fin n) ℕ) :
    IsDirected A ↔ ∃ s : Fin m × Fin n,
      IsSESource A s ∨ IsSWSource A s ∨ IsNESource A s ∨ IsNWSource A s := Iff.rfl

lemma isDirected_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsDirected A ↔ ∃ s : Fin m × Fin n,
      IsSESource A s ∨ IsSWSource A s ∨ IsNESource A s ∨ IsNWSource A s := Iff.rfl

/-- If a `{0, 1}`-matrix has an SE-source and no zero lines, then it is rookwise connected. -/
theorem IsSESource.isRookConnected {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hno : HasNoZeroLines A) {s : Fin m × Fin n} (hs : IsSESource A s) : IsRookConnected A := by
  refine ⟨hzo, hno, fun p q hp hq ↦ ?_⟩
  have hmono : ∀ {x y : Fin m × Fin n},
      Relation.ReflTransGen (seStep A) x y → Relation.ReflTransGen (rookAdj A) x y := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (seStep_imp_rookAdj hstep)
  have hsymm : ∀ {x y : Fin m × Fin n},
      Relation.ReflTransGen (rookAdj A) x y → Relation.ReflTransGen (rookAdj A) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (rookAdj_symm hstep) ih
  exact (hsymm (hmono (hs.2 p hp))).trans (hmono (hs.2 q hq))

/-- If a `{0, 1}`-matrix has an SW-source and no zero lines, then it is rookwise connected. -/
theorem IsSWSource.isRookConnected {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hno : HasNoZeroLines A) {s : Fin m × Fin n} (hs : IsSWSource A s) : IsRookConnected A :=
  (isRookConnected_flipCols_iff A).mp
    (IsSESource.isRookConnected ((isZeroOneValued_flipCols_iff A).mpr hzo)
      ((hasNoZeroLines_flipCols_iff A).mpr hno) hs)

/-- If a `{0, 1}`-matrix has an NE-source and no zero lines, then it is rookwise connected. -/
theorem IsNESource.isRookConnected {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hno : HasNoZeroLines A) {s : Fin m × Fin n} (hs : IsNESource A s) : IsRookConnected A :=
  (isRookConnected_flipRows_iff A).mp
    (IsSESource.isRookConnected ((isZeroOneValued_flipRows_iff A).mpr hzo)
      ((hasNoZeroLines_flipRows_iff A).mpr hno) hs)

/-- If a `{0, 1}`-matrix has an NW-source and no zero lines, then it is rookwise connected. -/
theorem IsNWSource.isRookConnected {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hno : HasNoZeroLines A) {s : Fin m × Fin n} (hs : IsNWSource A s) : IsRookConnected A :=
  (isRookConnected_flipBoth_iff A).mp
    (IsSESource.isRookConnected ((isZeroOneValued_flipBoth_iff A).mpr hzo)
      ((hasNoZeroLines_flipBoth_iff A).mpr hno) hs)

/-- Every directed `{0, 1}`-matrix with no zero lines is rookwise connected. -/
theorem IsDirected.isRookConnected {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hno : HasNoZeroLines A) (hdir : IsDirected A) : IsRookConnected A := by
  obtain ⟨s, hs | hs | hs | hs⟩ := hdir
  · exact hs.isRookConnected hzo hno
  · exact hs.isRookConnected hzo hno
  · exact hs.isRookConnected hzo hno
  · exact hs.isRookConnected hzo hno

/-! ### 4. Diagrams, essential sets, ranked essential sets, and reconstruction state -/

/-- A position `(i, j)` lies in the *southeast diagram* of `A` if there is no `1` weakly west
of `(i, j)` in row `i` and no `1` weakly north of `(i, j)` in column `j`. -/
def inDiagram (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) : Prop :=
  (∀ j' ≤ p.2, A p.1 j' ≠ 1) ∧ ∀ i' ≤ p.1, A i' p.2 ≠ 1

/-- Decidability of `inDiagram`. -/
instance instDecidableInDiagram (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    Decidable (inDiagram A p) :=
  @instDecidableAnd _ _ (@Fintype.decidableForallFintype (Fin n) _ (fun _ ↦ inferInstance) _)
    (@Fintype.decidableForallFintype (Fin m) _ (fun _ ↦ inferInstance) _)

/-- `DecidablePred` instance for `inDiagram`. -/
instance instDecidablePredInDiagram (A : Matrix (Fin m) (Fin n) ℕ) :
    DecidablePred (inDiagram A) := fun p ↦ instDecidableInDiagram A p

/-- The *diagram* of `A : Matrix (Fin m) (Fin n) ℕ` as a `Finset (Fin m × Fin n)`. -/
def diagram (A : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m × Fin n) :=
  let _ := instDecidablePredInDiagram A
  univ.filter fun p ↦ inDiagram A p

lemma inDiagram_def (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    inDiagram A p ↔ (∀ j' ≤ p.2, A p.1 j' ≠ 1) ∧ ∀ i' ≤ p.1, A i' p.2 ≠ 1 := Iff.rfl

lemma inDiagram_iff (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    inDiagram A p ↔ (∀ j' ≤ p.2, A p.1 j' ≠ 1) ∧ ∀ i' ≤ p.1, A i' p.2 ≠ 1 := Iff.rfl

lemma diagram_def (A : Matrix (Fin m) (Fin n) ℕ) :
    diagram A = @Finset.filter _ (inDiagram A) (instDecidablePredInDiagram A) univ := rfl

@[simp, grind =] lemma mem_diagram_iff {A : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n} :
    p ∈ diagram A ↔ inDiagram A p := by
  simp [diagram_def]

lemma ne_one_of_inDiagram {A : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n}
    (hp : inDiagram A p) : A p.1 p.2 ≠ 1 :=
  hp.1 p.2 le_rfl

lemma eq_zero_of_inDiagram {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    {p : Fin m × Fin n} (hp : inDiagram A p) : A p.1 p.2 = 0 :=
  eq_zero_of_ne_one hA (ne_one_of_inDiagram hp)

/-- Position `(i, j)` lies in the *southeast essential set* of `A` if it belongs to the diagram
and neither `(i + 1, j)` nor `(i, j + 1)` belongs to the diagram. -/
def inEssentialSet (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) : Prop :=
  inDiagram A p ∧
    (∀ h : p.1.1 + 1 < m, ¬ inDiagram A (⟨p.1.1 + 1, h⟩, p.2)) ∧
    (∀ h : p.2.1 + 1 < n, ¬ inDiagram A (p.1, ⟨p.2.1 + 1, h⟩))

/-- Decidability of `inEssentialSet`. -/
instance instDecidableInEssentialSet (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    Decidable (inEssentialSet A p) :=
  @instDecidableAnd _ _ (instDecidableInDiagram A p)
    (@instDecidableAnd _ _ inferInstance inferInstance)

/-- `DecidablePred` instance for `inEssentialSet`. -/
instance instDecidablePredInEssentialSet (A : Matrix (Fin m) (Fin n) ℕ) :
    DecidablePred (inEssentialSet A) := fun p ↦ instDecidableInEssentialSet A p

/-- The *essential set* of `A` as a `Finset (Fin m × Fin n)`. -/
def essentialSet (A : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m × Fin n) :=
  let _ := instDecidablePredInEssentialSet A
  univ.filter fun p ↦ inEssentialSet A p

lemma inEssentialSet_def (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    inEssentialSet A p ↔ inDiagram A p ∧
      (∀ h : p.1.1 + 1 < m, ¬ inDiagram A (⟨p.1.1 + 1, h⟩, p.2)) ∧
      (∀ h : p.2.1 + 1 < n, ¬ inDiagram A (p.1, ⟨p.2.1 + 1, h⟩)) := Iff.rfl

lemma inEssentialSet_iff (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    inEssentialSet A p ↔ inDiagram A p ∧
      (∀ h : p.1.1 + 1 < m, ¬ inDiagram A (⟨p.1.1 + 1, h⟩, p.2)) ∧
      (∀ h : p.2.1 + 1 < n, ¬ inDiagram A (p.1, ⟨p.2.1 + 1, h⟩)) := Iff.rfl

lemma essentialSet_def (A : Matrix (Fin m) (Fin n) ℕ) :
    essentialSet A = @Finset.filter _ (inEssentialSet A) (instDecidablePredInEssentialSet A) univ :=
  rfl

@[simp, grind =] lemma mem_essentialSet_iff {A : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n} :
    p ∈ essentialSet A ↔ inEssentialSet A p := by
  simp [essentialSet_def]

/-- The *northwest rank* `nwRank A p` of position `p = (i, j)` in `A` is the number of `1`s in
the northwest submatrix `{ (i', j') | i' ≤ i ∧ j' ≤ j }`. -/
def nwRank (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) : ℕ :=
  (univ.filter fun q : Fin m × Fin n ↦ q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ A q.1 q.2 = 1).card

lemma nwRank_def (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    nwRank A p = (univ.filter fun q : Fin m × Fin n ↦
      q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ A q.1 q.2 = 1).card := rfl

/-- The *ranked essential set* of `A`. -/
def rankedEssentialSet (A : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m × Fin n × ℕ) :=
  (essentialSet A).image fun p ↦ (p.1, p.2, nwRank A p)

lemma rankedEssentialSet_def (A : Matrix (Fin m) (Fin n) ℕ) :
    rankedEssentialSet A = (essentialSet A).image fun p ↦ (p.1, p.2, nwRank A p) := rfl

@[simp, grind =] lemma mem_rankedEssentialSet_iff {A : Matrix (Fin m) (Fin n) ℕ}
    {t : Fin m × Fin n × ℕ} :
    t ∈ rankedEssentialSet A ↔ inEssentialSet A (t.1, t.2.1) ∧ t.2.2 = nwRank A (t.1, t.2.1) := by
  simp only [rankedEssentialSet_def, mem_image, mem_essentialSet_iff, Prod.ext_iff]
  exact ⟨fun ⟨p, hp, h1, h2, h3⟩ ↦ ⟨h1 ▸ h2 ▸ hp, h1 ▸ h2 ▸ h3.symm⟩,
    fun ⟨hp, hr⟩ ↦ ⟨(t.1, t.2.1), hp, rfl, rfl, hr.symm⟩⟩

/-! ### 5. Interchanges, line supports, and 1-shift pairs -/

/-- Matrix `B` is obtained from `A` by an *interchange* (a `2 × 2` swap replacing `[[1, 0], [0, 1]]`
by `[[0, 1], [1, 0]]`, or vice versa, on rows `i₁ < i₂` and columns `j₁ < j₂` while leaving all
other entries unchanged). -/
def IsInterchange (A B : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  ∃ i₁ i₂ : Fin m, ∃ j₁ j₂ : Fin n, i₁ < i₂ ∧ j₁ < j₂ ∧
    ((A i₁ j₁ = 1 ∧ A i₁ j₂ = 0 ∧ A i₂ j₁ = 0 ∧ A i₂ j₂ = 1 ∧
      B i₁ j₁ = 0 ∧ B i₁ j₂ = 1 ∧ B i₂ j₁ = 1 ∧ B i₂ j₂ = 0) ∨
     (A i₁ j₁ = 0 ∧ A i₁ j₂ = 1 ∧ A i₂ j₁ = 1 ∧ A i₂ j₂ = 0 ∧
      B i₁ j₁ = 1 ∧ B i₁ j₂ = 0 ∧ B i₂ j₁ = 0 ∧ B i₂ j₂ = 1)) ∧
    ∀ i : Fin m, ∀ j : Fin n,
      (i ≠ i₁ ∧ i ≠ i₂) ∨ (j ≠ j₁ ∧ j ≠ j₂) → B i j = A i j

lemma isInterchange_def (A B : Matrix (Fin m) (Fin n) ℕ) :
    IsInterchange A B ↔
      ∃ i₁ i₂ : Fin m, ∃ j₁ j₂ : Fin n, i₁ < i₂ ∧ j₁ < j₂ ∧
        ((A i₁ j₁ = 1 ∧ A i₁ j₂ = 0 ∧ A i₂ j₁ = 0 ∧ A i₂ j₂ = 1 ∧
          B i₁ j₁ = 0 ∧ B i₁ j₂ = 1 ∧ B i₂ j₁ = 1 ∧ B i₂ j₂ = 0) ∨
         (A i₁ j₁ = 0 ∧ A i₁ j₂ = 1 ∧ A i₂ j₁ = 1 ∧ A i₂ j₂ = 0 ∧
          B i₁ j₁ = 1 ∧ B i₁ j₂ = 0 ∧ B i₂ j₁ = 0 ∧ B i₂ j₂ = 1)) ∧
        ∀ i : Fin m, ∀ j : Fin n,
          (i ≠ i₁ ∧ i ≠ i₂) ∨ (j ≠ j₁ ∧ j ≠ j₂) → B i j = A i j := Iff.rfl

/-- An interchange is symmetric. -/
theorem IsInterchange.symm {A B : Matrix (Fin m) (Fin n) ℕ} (h : IsInterchange A B) :
    IsInterchange B A := by
  obtain ⟨i₁, i₂, j₁, j₂, hi, hj, hswap, hout⟩ := h
  refine ⟨i₁, i₂, j₁, j₂, hi, hj, ?_, fun i j hij ↦ (hout i j hij).symm⟩
  rcases hswap with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact Or.inr ⟨h5, h6, h7, h8, h1, h2, h3, h4⟩
  · exact Or.inl ⟨h5, h6, h7, h8, h1, h2, h3, h4⟩

/-- An interchange preserves `{0, 1}`-valuedness. -/
theorem IsInterchange.isZeroOneValued {A B : Matrix (Fin m) (Fin n) ℕ}
    (hA : A.IsZeroOneValued) (h : IsInterchange A B) : B.IsZeroOneValued := by
  obtain ⟨i₁, i₂, j₁, j₂, _, _, hswap, hout⟩ := h
  intro i j
  by_cases hi : i = i₁ ∨ i = i₂
  · by_cases hj : j = j₁ ∨ j = j₂
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        rcases hswap with ⟨_, _, _, _, h5, h6, h7, h8⟩ | ⟨_, _, _, _, h5, h6, h7, h8⟩ <;>
        simp [*]
    · push Not at hj
      rw [hout i j (Or.inr hj)]
      exact hA i j
  · push Not at hi
    rw [hout i j (Or.inl hi)]
    exact hA i j

/-- An interchange preserves the row-sum vector. -/
theorem IsInterchange.rowSum_eq {A B : Matrix (Fin m) (Fin n) ℕ} (h : IsInterchange A B) :
    B.rowSum = A.rowSum := by
  obtain ⟨i₁, i₂, j₁, j₂, _, hj, hswap, hout⟩ := h
  ext i
  simp only [Matrix.rowSum_apply]
  by_cases hi : i = i₁ ∨ i = i₂
  · have hjne : j₁ ≠ j₂ := ne_of_lt hj
    have hsplit : ∀ M : Matrix (Fin m) (Fin n) ℕ,
        ∑ j : Fin n, M i j =
          M i j₁ + M i j₂ + ∑ j ∈ univ.filter (fun j ↦ j ≠ j₁ ∧ j ≠ j₂), M i j := by
      intro M
      have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ univ := subset_univ _
      rw [← sum_sdiff hsub]
      have hsdiff : univ \ ({j₁, j₂} : Finset (Fin n)) =
          univ.filter (fun j ↦ j ≠ j₁ ∧ j ≠ j₂) := by
        ext j; simp
      rw [hsdiff, sum_pair hjne, add_comm]
    rw [hsplit B, hsplit A]
    have hrest : ∑ j ∈ univ.filter (fun j ↦ j ≠ j₁ ∧ j ≠ j₂), B i j =
        ∑ j ∈ univ.filter (fun j ↦ j ≠ j₁ ∧ j ≠ j₂), A i j := by
      refine sum_congr rfl fun j hjmem ↦ ?_
      simp only [mem_filter, mem_univ, true_and] at hjmem
      exact hout i j (Or.inr hjmem)
    rw [hrest]
    rcases hi with rfl | rfl <;>
      rcases hswap with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ <;>
      omega
  · push Not at hi
    exact sum_congr rfl fun j _ ↦ hout i j (Or.inl hi)

/-- An interchange preserves the column-sum vector. -/
theorem IsInterchange.colSum_eq {A B : Matrix (Fin m) (Fin n) ℕ} (h : IsInterchange A B) :
    B.colSum = A.colSum := by
  have hT : IsInterchange Aᵀ Bᵀ := by
    obtain ⟨i₁, i₂, j₁, j₂, hi, hj, hswap, hout⟩ := h
    refine ⟨j₁, j₂, i₁, i₂, hj, hi, ?_, fun j i hji ↦ hout i j hji.symm⟩
    rcases hswap with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · exact Or.inl ⟨h1, h3, h2, h4, h5, h7, h6, h8⟩
    · exact Or.inr ⟨h1, h3, h2, h4, h5, h7, h6, h8⟩
  simpa only [Matrix.rowSum_transpose] using hT.rowSum_eq

/-- An interchange maps a matrix in $\mathcal{A}(R, S)$ into $\mathcal{A}(R, S)$. -/
theorem IsInterchange.mem_zeroOneClass {R : Fin m → ℕ} {S : Fin n → ℕ}
    {A B : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ zeroOneClass R S) (h : IsInterchange A B) :
    B ∈ zeroOneClass R S :=
  ⟨h.isZeroOneValued hA.1, h.rowSum_eq.trans hA.2.1, h.colSum_eq.trans hA.2.2⟩

/-- Explicit construction of applying a `2 × 2` interchange on `(i₁, i₂, j₁, j₂)`. -/
def applyInterchange (A : Matrix (Fin m) (Fin n) ℕ) (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦
    if (i = i₁ ∨ i = i₂) ∧ (j = j₁ ∨ j = j₂) then 1 - A i j else A i j

lemma applyInterchange_def (A : Matrix (Fin m) (Fin n) ℕ) (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    applyInterchange A i₁ i₂ j₁ j₂ =
      Matrix.of fun i j ↦
        if (i = i₁ ∨ i = i₂) ∧ (j = j₁ ∨ j = j₂) then 1 - A i j else A i j := rfl

@[simp, grind =] lemma applyInterchange_apply (A : Matrix (Fin m) (Fin n) ℕ)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) (i : Fin m) (j : Fin n) :
    applyInterchange A i₁ i₂ j₁ j₂ i j =
      if (i = i₁ ∨ i = i₂) ∧ (j = j₁ ∨ j = j₂) then 1 - A i j else A i j := rfl

/-- Applying `applyInterchange` to a `[[1, 0], [0, 1]]` or `[[0, 1], [1, 0]]` submatrix yields
an interchange. -/
theorem isInterchange_applyInterchange {A : Matrix (Fin m) (Fin n) ℕ}
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ < i₂) (hj : j₁ < j₂)
    (hpat : (A i₁ j₁ = 1 ∧ A i₁ j₂ = 0 ∧ A i₂ j₁ = 0 ∧ A i₂ j₂ = 1) ∨
      (A i₁ j₁ = 0 ∧ A i₁ j₂ = 1 ∧ A i₂ j₁ = 1 ∧ A i₂ j₂ = 0)) :
    IsInterchange A (applyInterchange A i₁ i₂ j₁ j₂) := by
  refine ⟨i₁, i₂, j₁, j₂, hi, hj, ?_, fun i j hij ↦ ?_⟩
  · rcases hpat with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, h2, h3, h4, by simp [h1], by simp [h2], by simp [h3], by simp [h4]⟩
    · exact Or.inr ⟨h1, h2, h3, h4, by simp [h1], by simp [h2], by simp [h3], by simp [h4]⟩
  · simp only [applyInterchange_apply]
    split_ifs with h
    · exfalso; rcases hij with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h with ⟨hc | hc, hd | hd⟩ <;>
        contradiction
    · rfl

/-- The horizontal interval (support of `1`s) of row `i` in `A`. -/
def rowSupport (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) : Finset (Fin n) :=
  univ.filter fun j : Fin n ↦ A i j = 1

/-- The vertical interval (support of `1`s) of column `j` in `A`. -/
def colSupport (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) : Finset (Fin m) :=
  univ.filter fun i : Fin m ↦ A i j = 1

lemma rowSupport_def (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) :
    rowSupport A i = univ.filter fun j : Fin n ↦ A i j = 1 := rfl

lemma colSupport_def (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) :
    colSupport A j = univ.filter fun i : Fin m ↦ A i j = 1 := rfl

@[simp, grind =] lemma mem_rowSupport {A : Matrix (Fin m) (Fin n) ℕ} {i : Fin m} {j : Fin n} :
    j ∈ rowSupport A i ↔ A i j = 1 := by
  simp [rowSupport_def]

@[simp, grind =] lemma mem_colSupport {A : Matrix (Fin m) (Fin n) ℕ} {i : Fin m} {j : Fin n} :
    i ∈ colSupport A j ↔ A i j = 1 := by
  simp [colSupport_def]

lemma card_rowSupport {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    (i : Fin m) : (rowSupport A i).card = A.rowSum i := by
  rw [rowSupport_def, rowSum_eq_card_filter hA]

lemma card_colSupport {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    (j : Fin n) : (colSupport A j).card = A.colSum j := by
  rw [colSupport_def, colSum_eq_card_filter hA]

/-- A pair of intervals `(I, I')` in `Fin k` is a *1-shift pair* if one is `{a, ..., b}` and the
other is `{a + 1, ..., b + 1}` with `a < b`. -/
def IsOneShiftPair {k : ℕ} (I I' : Finset (Fin k)) : Prop :=
  ∃ (a b : Fin k) (_ : a.1 < b.1) (hb : b.1 + 1 < k),
    ((I = Finset.Icc a b ∧
      I' = Finset.Icc ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, hb⟩) ∨
     (I' = Finset.Icc a b ∧
      I = Finset.Icc ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, hb⟩))

lemma isOneShiftPair_def {k : ℕ} (I I' : Finset (Fin k)) :
    IsOneShiftPair I I' ↔
      ∃ (a b : Fin k) (_ : a.1 < b.1) (hb : b.1 + 1 < k),
        ((I = Finset.Icc a b ∧
          I' = Finset.Icc ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, hb⟩) ∨
         (I' = Finset.Icc a b ∧
          I = Finset.Icc ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, hb⟩)) := Iff.rfl

lemma IsOneShiftPair.symm {k : ℕ} {I I' : Finset (Fin k)} (h : IsOneShiftPair I I') :
    IsOneShiftPair I' I := by
  obtain ⟨a, b, hab, hb, h1 | h2⟩ := h
  · exact ⟨a, b, hab, hb, Or.inr h1⟩
  · exact ⟨a, b, hab, hb, Or.inl h2⟩

lemma IsOneShiftPair.card_eq {k : ℕ} {I I' : Finset (Fin k)} (h : IsOneShiftPair I I') :
    I.card = I'.card := by
  obtain ⟨a, b, hab, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · rw [Fin.card_Icc, Fin.card_Icc]; dsimp; omega
  · rw [Fin.card_Icc, Fin.card_Icc]; dsimp; omega

lemma IsOneShiftPair.two_le_card {k : ℕ} {I I' : Finset (Fin k)} (h : IsOneShiftPair I I') :
    2 ≤ I.card ∧ 2 ≤ I'.card := by
  obtain ⟨a, b, hab, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · rw [Fin.card_Icc, Fin.card_Icc]; dsimp; omega
  · rw [Fin.card_Icc, Fin.card_Icc]; dsimp; omega

end Papers.arxiv_2101_04148
