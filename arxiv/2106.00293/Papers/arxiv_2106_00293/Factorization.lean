module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Sheng Soh, Antonios Varvitsiotis, "A
   Non-commutative Extension of Lee-Seung's Algorithm for Positive Semidefinite Factorizations",
   arXiv:2106.00293 (v1), https://arxiv.org/abs/2106.00293. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.Normal

/-!
# PSD Factorizations, NMFs, PSD-Lifts, and Squared-Loss Formulations

This module formalizes the foundational theory of positive semidefinite (PSD) factorizations,
nonnegative matrix factorizations (NMFs), semidefinite extended formulations (PSD-lifts),
block-diagonal PSD factorizations, the trace measurement operator and squared-loss objectives,
and the Euclidean squared-distance matrix benchmark from Sections 1, 2, and 6 of Soh and
Varvitsiotis (`arXiv:2106.00293v1`) under standard Lean axioms.

## Main declarations

- **Entrywise nonnegative matrices and PSD factorizations**:
  `Papers.arxiv_2106_00293.IsEntrywiseNonneg`, `Papers.arxiv_2106_00293.IsEntrywisePos`,
  `Papers.arxiv_2106_00293.PSDFactorization`, `Papers.arxiv_2106_00293.HasPSDFactorization`,
  `Papers.arxiv_2106_00293.psdRank`, `Papers.arxiv_2106_00293.canonicalFinPSDFactorization`,
  `Papers.arxiv_2106_00293.canonicalCardRightPSDFactorization`,
  `Papers.arxiv_2106_00293.hasPSDFactorization_psdRank`,
  `Papers.arxiv_2106_00293.psdRank_le_card_right`,
  `Papers.arxiv_2106_00293.psdRank_le_card_left`.
- **NMF, commuting PSD factorizations, latent cones, and spectral atoms**:
  `Papers.arxiv_2106_00293.NMFFactorization`, `Papers.arxiv_2106_00293.HasNMFFactorization`,
  `Papers.arxiv_2106_00293.nmfRank`,
  `Papers.arxiv_2106_00293.hasNMFFactorization_iff_exists_matrix_mul`,
  `Papers.arxiv_2106_00293.hasNMFFactorization_iff_mem_pointedCone_hull`,
  `Papers.arxiv_2106_00293.hasNMFFactorization_iff_exists_diag_psdFactorization`,
  `Papers.arxiv_2106_00293.psdRank_le_nmfRank`,
  `Papers.arxiv_2106_00293.hasNMFFactorization_of_commute_psdFactorization`,
  `Papers.arxiv_2106_00293.hasNMFFactorization_iff_exists_latentMap`,
  `Papers.arxiv_2106_00293.hasPSDFactorization_iff_exists_latentMap`,
  `Papers.arxiv_2106_00293.col_eq_sum_eigenvalues_smul_traceMeasurementMap_outerSelf`.
- **SDP extended formulations (PSD-lifts), slack matrices, and block-diagonal PSD rank**:
  `Papers.arxiv_2106_00293.HasPSDLift`, `Papers.arxiv_2106_00293.slackMatrix`,
  `Papers.arxiv_2106_00293.image_inner_eq_image_adjoint`,
  `Papers.arxiv_2106_00293.sInf_image_inner_eq_sInf_adjoint`,
  `Papers.arxiv_2106_00293.hasPSDLift_of_hasPSDFactorization_slackMatrix`,
  `Papers.arxiv_2106_00293.BlockDiagPSDFactorization`,
  `Papers.arxiv_2106_00293.HasBlockDiagPSDFactorization`,
  `Papers.arxiv_2106_00293.blockDiagPSDRank`.
- **Measurement operator and squared-loss objectives**:
  `Papers.arxiv_2106_00293.traceMeasurementMap`, `Papers.arxiv_2106_00293.adjointMatrix`,
  `Papers.arxiv_2106_00293.normalMatrix`, `Papers.arxiv_2106_00293.subproblemLoss`,
  `Papers.arxiv_2106_00293.psdFactorizationLoss`,
  `Papers.arxiv_2106_00293.convexOn_subproblemLoss`.
- **Distance matrix benchmark**:
  `Papers.arxiv_2106_00293.sqDistMatrix`, `Papers.arxiv_2106_00293.sqDistPSDFactorization`,
  `Papers.arxiv_2106_00293.psdRank_sqDistMatrix_eq_two`,
  `Papers.arxiv_2106_00293.psdRank_sqDistMatrix_fin_three`,
  `Papers.arxiv_2106_00293.nmfRank_sqDistMatrix_fin_three`.

## Source correspondence

- Section 1 (`sec_intro_CURRENT.tex`, ``): PSD factorizations, canonical
  diagonal factorizations, and PSD-rank.
- Section 1 (`sec_intro_CURRENT.tex`, ``): PSD-lifts of bounded polytopes, linear
  optimization reduction, Gouveia–Parrilo–Thomas slack-matrix PSD-lift construction, and
  $r$-block-diagonal PSD factorizations and rank.
- Section 1 (`sec_intro_CURRENT.tex`, ``, ``, ``,
  ``): NMF factorizations, conic-hull column interpretation, diagonal and
  commuting PSD equivalences, latent-cone linear-map characterizations (using the codomain cone
  $\mathbb{R}_+^m$ matching $\mathcal{A} : \mathbb{R}^r \to \mathbb{R}^m$ and
  $\mathcal{A} : \mathbb{S}^r \to \mathbb{R}^m$), and spectral rank-one atom decompositions (also
  `sec_numexp.tex`).
- Section 2 (`sec_intro_CURRENT.tex`, ``, ``, ``,
  ``, ``): trace measurement operator $\mathcal{A}$, adjoint and normal
  matrix operators $\mathcal{A}^\top$ and $\mathcal{A}^\top \mathcal{A}$, separable column/row
  squared-loss decomposition, and convexity of the quadratic SDP subproblem.
- Section 6 (`sec_numexp.tex`): $2 \times 2$ rank-one PSD factorization of squared-distance
  matrices $M_{ij} = (v_i - v_j)^2$, exact evaluation $\mathrm{rank}_{\mathrm{psd}}(M) = 2$, and
  strict separation from $\mathrm{rank}_+(M) = 3$ on $v = (0, 1, 2)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_00293

open scoped Matrix

/-! ### Entrywise Nonnegative Matrices and PSD Factorizations -/

/-- A real matrix `X : Matrix m n ℝ` is entrywise nonnegative (`X ∈ ℝ₊^{m × n}`) if every entry
satisfies `0 ≤ X i j`. -/
def IsEntrywiseNonneg {m n : Type*} (X : Matrix m n ℝ) : Prop := ∀ i j, 0 ≤ X i j

/-- Definitional equality for `IsEntrywiseNonneg`. -/
lemma isEntrywiseNonneg_def {m n : Type*} (X : Matrix m n ℝ) :
    IsEntrywiseNonneg X = ∀ i j, 0 ≤ X i j := rfl

/-- Entrywise characterization of `IsEntrywiseNonneg`. -/
@[simp, grind =] lemma isEntrywiseNonneg_iff {m n : Type*} {X : Matrix m n ℝ} :
    IsEntrywiseNonneg X ↔ ∀ i j, 0 ≤ X i j := .rfl

/-- Transpose invariance of `IsEntrywiseNonneg`. -/
theorem isEntrywiseNonneg_transpose {m n : Type*} {X : Matrix m n ℝ} :
    IsEntrywiseNonneg Xᵀ ↔ IsEntrywiseNonneg X := ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- The zero matrix is entrywise nonnegative. -/
theorem isEntrywiseNonneg_zero (m n : Type*) : IsEntrywiseNonneg (0 : Matrix m n ℝ) :=
  fun _ _ ↦ le_rfl

/-- A real matrix `X : Matrix m n ℝ` is entrywise strictly positive if every entry satisfies
`0 < X i j`. -/
def IsEntrywisePos {m n : Type*} (X : Matrix m n ℝ) : Prop := ∀ i j, 0 < X i j

/-- Definitional equality for `IsEntrywisePos`. -/
lemma isEntrywisePos_def {m n : Type*} (X : Matrix m n ℝ) :
    IsEntrywisePos X = ∀ i j, 0 < X i j := rfl

/-- Entrywise characterization of `IsEntrywisePos`. -/
@[simp, grind =] lemma isEntrywisePos_iff {m n : Type*} {X : Matrix m n ℝ} :
    IsEntrywisePos X ↔ ∀ i j, 0 < X i j := .rfl

/-- Transpose invariance of `IsEntrywisePos`. -/
theorem isEntrywisePos_transpose {m n : Type*} {X : Matrix m n ℝ} :
    IsEntrywisePos Xᵀ ↔ IsEntrywisePos X := ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Every entrywise strictly positive matrix is entrywise nonnegative. -/
theorem IsEntrywisePos.isEntrywiseNonneg {m n : Type*} {X : Matrix m n ℝ} (hX : IsEntrywisePos X) :
    IsEntrywiseNonneg X := fun i j ↦ (hX i j).le

/-- An `r`-dimensional positive semidefinite (PSD) factorization of `X : Matrix m n ℝ`, consisting
of families `A : m → Matrix (Fin r) (Fin r) ℝ` and `B : n → Matrix (Fin r) (Fin r) ℝ` of `r × r`
real positive semidefinite matrices such that `(A i * B j).trace = X i j` for all `i` and `j`. -/
@[ext] structure PSDFactorization {m n : Type*} (X : Matrix m n ℝ) (r : ℕ) where
  /-- Row factor family of `r × r` real matrices. -/
  A : m → Matrix (Fin r) (Fin r) ℝ
  /-- Column factor family of `r × r` real matrices. -/
  B : n → Matrix (Fin r) (Fin r) ℝ
  /-- Positive semidefiniteness of every row factor `A i`. -/
  posSemidef_A : ∀ i, (A i).PosSemidef
  /-- Positive semidefiniteness of every column factor `B j`. -/
  posSemidef_B : ∀ j, (B j).PosSemidef
  /-- Trace factorization identity `(A i * B j).trace = X i j`. -/
  trace_mul_eq : ∀ i j, (A i * B j).trace = X i j

/-- Swapping row and column factors converts an `r`-dimensional PSD factorization of `X` into an
`r`-dimensional PSD factorization of `Xᵀ`. -/
def PSDFactorization.transpose {m n : Type*} {X : Matrix m n ℝ} {r : ℕ}
    (F : PSDFactorization X r) : PSDFactorization Xᵀ r where
  A := F.B
  B := F.A
  posSemidef_A := by exact F.posSemidef_B
  posSemidef_B := by exact F.posSemidef_A
  trace_mul_eq := by intro j i; rw [Matrix.trace_mul_comm, F.trace_mul_eq]; rfl

/-- Existence of an `r`-dimensional positive semidefinite factorization of `X : Matrix m n ℝ`. -/
def HasPSDFactorization {m n : Type*} (X : Matrix m n ℝ) (r : ℕ) : Prop :=
  Nonempty (PSDFactorization X r)

/-- Definitional equality for `HasPSDFactorization`. -/
lemma hasPSDFactorization_def {m n : Type*} (X : Matrix m n ℝ) (r : ℕ) :
    HasPSDFactorization X r = Nonempty (PSDFactorization X r) := rfl

/-- Explicit existential characterization of `HasPSDFactorization X r`. -/
theorem hasPSDFactorization_iff {m n : Type*} {X : Matrix m n ℝ} {r : ℕ} :
    HasPSDFactorization X r ↔
      ∃ (A : m → Matrix (Fin r) (Fin r) ℝ) (B : n → Matrix (Fin r) (Fin r) ℝ),
        (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧ ∀ i j, (A i * B j).trace = X i j :=
  ⟨fun ⟨F⟩ ↦ ⟨F.A, F.B, F.posSemidef_A, F.posSemidef_B, F.trace_mul_eq⟩,
    fun ⟨A, B, hA, hB, htr⟩ ↦ ⟨⟨A, B, hA, hB, htr⟩⟩⟩

/-- Transpose invariance of `HasPSDFactorization`. -/
@[simp] theorem hasPSDFactorization_transpose {m n : Type*} {X : Matrix m n ℝ} {r : ℕ} :
    HasPSDFactorization Xᵀ r ↔ HasPSDFactorization X r :=
  ⟨fun ⟨F⟩ ↦ ⟨F.transpose⟩, fun ⟨F⟩ ↦ ⟨F.transpose⟩⟩

/-- Every matrix admitting an `r`-dimensional PSD factorization is entrywise nonnegative. -/
theorem isEntrywiseNonneg_of_hasPSDFactorization {m n : Type*} {X : Matrix m n ℝ} {r : ℕ}
    (h : HasPSDFactorization X r) : IsEntrywiseNonneg X := by
  obtain ⟨F⟩ := h; intro i j; rw [← F.trace_mul_eq i j]
  exact (F.posSemidef_A i).trace_mul_nonneg (F.posSemidef_B j)

private def padFinEquiv {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) : Fin r₂ ≃ Fin r₁ ⊕ Fin (r₂ - r₁) :=
  (finCongr (Nat.add_sub_of_le hle).symm).trans finSumFinEquiv.symm

private def padFinMatrix {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (M : Matrix (Fin r₁) (Fin r₁) ℝ) :
    Matrix (Fin r₂) (Fin r₂) ℝ :=
  (Matrix.fromBlocks M 0 0 (0 : Matrix (Fin (r₂ - r₁)) (Fin (r₂ - r₁)) ℝ)).submatrix
    (padFinEquiv hle) (padFinEquiv hle)

private lemma posSemidef_padFinMatrix {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    {M : Matrix (Fin r₁) (Fin r₁) ℝ} (hM : M.PosSemidef) :
    (padFinMatrix hle M).PosSemidef := by
  rw [padFinMatrix, Matrix.posSemidef_submatrix_equiv]
  let Z : Matrix (Fin (r₂ - r₁)) (Fin (r₂ - r₁)) ℝ := 0
  have hH : (Matrix.fromBlocks M 0 0 Z).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hM.isHermitian.eq]; simp [Z]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  have hq : star x ⬝ᵥ (Matrix.fromBlocks M 0 0 Z *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (M *ᵥ (x ∘ Sum.inl)) := by
    simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Z]
  rw [hq]; exact hM.dotProduct_mulVec_nonneg (x ∘ Sum.inl)

private lemma trace_padFinMatrix_mul {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    (M N : Matrix (Fin r₁) (Fin r₁) ℝ) :
    (padFinMatrix hle M * padFinMatrix hle N).trace = (M * N).trace := by
  let e := padFinEquiv hle
  let Z : Matrix (Fin (r₂ - r₁)) (Fin (r₂ - r₁)) ℝ := 0
  have hmul : padFinMatrix hle M * padFinMatrix hle N =
      (Matrix.fromBlocks M 0 0 Z * Matrix.fromBlocks N 0 0 Z).submatrix e e := by
    ext p q; simp only [padFinMatrix, Matrix.mul_apply, Matrix.submatrix_apply]
    exact e.sum_comp (fun k ↦ Matrix.fromBlocks M 0 0 Z (e p) k * Matrix.fromBlocks N 0 0 Z k (e q))
  rw [hmul, Matrix.fromBlocks_multiply]
  simp only [Z, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.trace, Matrix.diag_apply,
    Matrix.submatrix_apply]
  rw [e.sum_comp (fun k ↦ Matrix.fromBlocks (M * N) 0 0 (0 : Matrix (Fin (r₂ - r₁)) _ ℝ) k k)]
  simp [Fintype.sum_sum_type]

/-- Zero-padding monotonicity of PSD factorizations: an `r₁`-dimensional PSD factorization embeds
into an `r₂`-dimensional PSD factorization whenever `r₁ ≤ r₂`. -/
theorem HasPSDFactorization.mono {m n : Type*} {X : Matrix m n ℝ} {r₁ r₂ : ℕ}
    (h : HasPSDFactorization X r₁) (hle : r₁ ≤ r₂) : HasPSDFactorization X r₂ := by
  obtain ⟨F⟩ := h
  refine ⟨⟨fun i ↦ padFinMatrix hle (F.A i), fun j ↦ padFinMatrix hle (F.B j),
    fun i ↦ posSemidef_padFinMatrix hle (F.posSemidef_A i),
    fun j ↦ posSemidef_padFinMatrix hle (F.posSemidef_B j), fun i j ↦ ?_⟩⟩
  rw [trace_padFinMatrix_mul, F.trace_mul_eq]

/-- The zero matrix admits a `0`-dimensional PSD factorization. -/
theorem hasPSDFactorization_zero (m n : Type*) : HasPSDFactorization (0 : Matrix m n ℝ) 0 :=
  ⟨⟨0, 0, fun _ ↦ .zero, fun _ ↦ .zero, fun _ _ ↦ by simp⟩⟩

/-- Canonical `n`-dimensional diagonal PSD factorization of an entrywise nonnegative matrix
`X : Matrix m (Fin n) ℝ`, setting `A i = Matrix.diagonal (X i)` and
`B j = Matrix.diagonal (Pi.single j 1)`. -/
def canonicalFinPSDFactorization {m : Type*} {n : ℕ} (X : Matrix m (Fin n) ℝ)
    (hX : IsEntrywiseNonneg X) : PSDFactorization X n where
  A i := Matrix.diagonal (X i)
  B j := Matrix.diagonal (Pi.single j 1)
  posSemidef_A := by intro i; exact Matrix.posSemidef_diagonal_iff.mpr (hX i)
  posSemidef_B := by
    intro j; refine Matrix.posSemidef_diagonal_iff.mpr fun k ↦ ?_
    rcases eq_or_ne k j with rfl | hne <;> simp [*]
  trace_mul_eq := by
    intro i j; rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]; simp [Pi.single_apply]

@[simp, grind =] lemma canonicalFinPSDFactorization_A {m : Type*} {n : ℕ} (X : Matrix m (Fin n) ℝ)
    (hX : IsEntrywiseNonneg X) (i : m) :
    (canonicalFinPSDFactorization X hX).A i = Matrix.diagonal (X i) := rfl

@[simp, grind =] lemma canonicalFinPSDFactorization_B {m : Type*} {n : ℕ} (X : Matrix m (Fin n) ℝ)
    (hX : IsEntrywiseNonneg X) (j : Fin n) :
    (canonicalFinPSDFactorization X hX).B j = Matrix.diagonal (Pi.single j 1) := rfl

/-- Canonical `(Fintype.card n)`-dimensional diagonal PSD factorization of an entrywise nonnegative
matrix `X : Matrix m n ℝ` with `[Fintype n]`. -/
noncomputable def canonicalCardRightPSDFactorization {m n : Type*} [Fintype n]
    (X : Matrix m n ℝ) (hX : IsEntrywiseNonneg X) : PSDFactorization X (Fintype.card n) := by
  classical
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let F₀ := canonicalFinPSDFactorization (Matrix.of fun i (k : Fin (Fintype.card n)) ↦ X i (e k))
    (fun i k ↦ hX i (e k))
  exact ⟨F₀.A, fun j ↦ F₀.B (e.symm j), by exact F₀.posSemidef_A,
    by exact fun j ↦ F₀.posSemidef_B (e.symm j),
    by intro i j; simpa [F₀, e] using F₀.trace_mul_eq i (e.symm j)⟩

/-- Every entrywise nonnegative matrix `X : Matrix m n ℝ` with `[Fintype n]` admits a
`(Fintype.card n)`-dimensional PSD factorization. -/
theorem hasPSDFactorization_card_right {m n : Type*} [Fintype n] {X : Matrix m n ℝ}
    (hX : IsEntrywiseNonneg X) : HasPSDFactorization X (Fintype.card n) :=
  ⟨canonicalCardRightPSDFactorization X hX⟩

/-- Every entrywise nonnegative matrix `X : Matrix m n ℝ` with `[Fintype m]` admits a
`(Fintype.card m)`-dimensional PSD factorization. -/
theorem hasPSDFactorization_card_left {m n : Type*} [Fintype m] {X : Matrix m n ℝ}
    (hX : IsEntrywiseNonneg X) : HasPSDFactorization X (Fintype.card m) :=
  hasPSDFactorization_transpose.mp
    (hasPSDFactorization_card_right (isEntrywiseNonneg_transpose.mpr hX))

/-- The positive semidefinite rank (`psdRank`) of `X : Matrix m n ℝ`, defined as the smallest
`r : ℕ` for which `X` admits an `r`-dimensional PSD factorization. -/
noncomputable def psdRank {m n : Type*} (X : Matrix m n ℝ) : ℕ :=
  sInf {r : ℕ | HasPSDFactorization X r}

/-- Definitional formula for `psdRank`. -/
lemma psdRank_def {m n : Type*} (X : Matrix m n ℝ) :
    psdRank X = sInf {r : ℕ | HasPSDFactorization X r} := rfl

/-- Any `r` for which `HasPSDFactorization X r` holds upper-bounds `psdRank X`. -/
theorem psdRank_le_of_hasPSDFactorization {m n : Type*} {X : Matrix m n ℝ} {r : ℕ}
    (h : HasPSDFactorization X r) : psdRank X ≤ r := Nat.sInf_le h

/-- For `[Finite n]` and entrywise nonnegative `X`, the set `{r | HasPSDFactorization X r}` is
nonempty. -/
theorem nonempty_setOf_hasPSDFactorization {m n : Type*} [Finite n] {X : Matrix m n ℝ}
    (hX : IsEntrywiseNonneg X) : {r : ℕ | HasPSDFactorization X r}.Nonempty := by
  let _ : Fintype n := Fintype.ofFinite n
  exact ⟨Fintype.card n, hasPSDFactorization_card_right hX⟩

/-- Every entrywise nonnegative matrix `X : Matrix m n ℝ` with `[Finite n]` admits a PSD
factorization of dimension `psdRank X`. -/
theorem hasPSDFactorization_psdRank {m n : Type*} [Finite n] {X : Matrix m n ℝ}
    (hX : IsEntrywiseNonneg X) : HasPSDFactorization X (psdRank X) :=
  Nat.sInf_mem (s := {r : ℕ | HasPSDFactorization X r}) (nonempty_setOf_hasPSDFactorization hX)

/-- For `[Fintype n]` and entrywise nonnegative `X`, `psdRank X ≤ Fintype.card n`. -/
theorem psdRank_le_card_right {m n : Type*} [Fintype n] {X : Matrix m n ℝ}
    (hX : IsEntrywiseNonneg X) : psdRank X ≤ Fintype.card n :=
  psdRank_le_of_hasPSDFactorization (hasPSDFactorization_card_right hX)

/-- For `[Fintype m]` and entrywise nonnegative `X`, `psdRank X ≤ Fintype.card m`. -/
theorem psdRank_le_card_left {m n : Type*} [Fintype m] {X : Matrix m n ℝ}
    (hX : IsEntrywiseNonneg X) : psdRank X ≤ Fintype.card m :=
  psdRank_le_of_hasPSDFactorization (hasPSDFactorization_card_left hX)

/-- Transpose invariance of `psdRank`. -/
@[simp] theorem psdRank_transpose {m n : Type*} (X : Matrix m n ℝ) : psdRank Xᵀ = psdRank X := by
  simp only [psdRank_def, hasPSDFactorization_transpose]

/-- The PSD-rank of the zero matrix is `0`. -/
@[simp] theorem psdRank_zero (m n : Type*) : psdRank (0 : Matrix m n ℝ) = 0 :=
  Nat.eq_zero_of_le_zero (psdRank_le_of_hasPSDFactorization (hasPSDFactorization_zero m n))

/-- A matrix admits a `0`-dimensional PSD factorization if and only if it is the zero matrix. -/
@[simp] theorem hasPSDFactorization_zero_iff {m n : Type*} {X : Matrix m n ℝ} :
    HasPSDFactorization X 0 ↔ X = 0 := by
  refine ⟨fun ⟨F⟩ ↦ ?_, fun h ↦ h ▸ hasPSDFactorization_zero m n⟩
  ext i j; simpa using (F.trace_mul_eq i j).symm

/-- For `[Finite n]` and entrywise nonnegative `X`, `psdRank X = 0` holds iff `X = 0`. -/
theorem psdRank_eq_zero_iff {m n : Type*} [Finite n] {X : Matrix m n ℝ}
    (hX : IsEntrywiseNonneg X) : psdRank X = 0 ↔ X = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ psdRank_zero m n⟩
  have hF : HasPSDFactorization X 0 := h0 ▸ hasPSDFactorization_psdRank hX
  exact hasPSDFactorization_zero_iff.mp hF

/-! ### Measurement Operator and Squared-Loss Objectives -/

/-- The trace measurement linear map $\mathcal{A} : \mathbb{S}^\kappa \to \mathbb{R}^\iota$ sending
a symmetric matrix `Z : Matrix.SymmFrobenius κ` to the vector `((A i * Z.toMatrix).trace)_i`. -/
noncomputable def traceMeasurementMap {ι κ : Type*} [Fintype κ]
    (A : ι → Matrix κ κ ℝ) : Matrix.SymmFrobenius κ →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun Z := WithLp.toLp 2 fun i ↦ (A i * Z.toMatrix).trace
  map_add' Z₁ Z₂ := by ext i; simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c Z := by ext i; simp [Matrix.mul_smul, Matrix.trace_smul]

/-- Definitional formula for `traceMeasurementMap`. -/
lemma traceMeasurementMap_def {ι κ : Type*} [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (Z : Matrix.SymmFrobenius κ) :
    traceMeasurementMap A Z = WithLp.toLp 2 fun i ↦ (A i * Z.toMatrix).trace := rfl

/-- Coordinate `i` of `traceMeasurementMap A Z` equals `(A i * Z.toMatrix).trace`. -/
@[simp, grind =] lemma traceMeasurementMap_apply {ι κ : Type*} [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (Z : Matrix.SymmFrobenius κ) (i : ι) :
    (traceMeasurementMap A Z).ofLp i = (A i * Z.toMatrix).trace := rfl

/-- The adjoint matrix combination $\mathcal{A}^\top(x) = \sum_i x_i A_i$ associated with a family
`A : ι → Matrix κ κ ℝ` and vector `x : EuclideanSpace ℝ ι`. -/
noncomputable def adjointMatrix {ι κ : Type*} [Fintype ι]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) : Matrix κ κ ℝ :=
  ∑ i, x.ofLp i • A i

/-- Definitional formula for `adjointMatrix`. -/
lemma adjointMatrix_def {ι κ : Type*} [Fintype ι]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) :
    adjointMatrix A x = ∑ i, x.ofLp i • A i := rfl

/-- Entry `(p, q)` of `adjointMatrix A x` equals `∑ i, x.ofLp i * A i p q`. -/
@[simp, grind =] lemma adjointMatrix_apply {ι κ : Type*} [Fintype ι]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (p q : κ) :
    adjointMatrix A x p q = ∑ i, x.ofLp i * A i p q := by
  simp [adjointMatrix_def, Matrix.sum_apply]

/-- When every `A i` is symmetric, `adjointMatrix A x` is symmetric. -/
theorem isSymm_adjointMatrix {ι κ : Type*} [Fintype ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (x : EuclideanSpace ℝ ι) :
    (adjointMatrix A x).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, adjointMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hA i).apply q p]

/-- When every `A i` is positive semidefinite and `x` has nonnegative coordinates,
`adjointMatrix A x` is positive semidefinite. -/
theorem posSemidef_adjointMatrix {ι κ : Type*} [Fintype ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosSemidef) {x : EuclideanSpace ℝ ι}
    (hx : ∀ i, 0 ≤ x.ofLp i) : (adjointMatrix A x).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun i _ ↦ (hA i).smul (hx i)

/-- When every `A i` is positive definite and `x` is a nonzero vector with nonnegative coordinates,
`adjointMatrix A x` is positive definite. -/
theorem posDef_adjointMatrix {ι κ : Type*} [Fintype ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) {x : EuclideanSpace ℝ ι}
    (hx : ∀ i, 0 ≤ x.ofLp i) (hne : x ≠ 0) : (adjointMatrix A x).PosDef := by
  classical
  have hex : ∃ i₀ : ι, x.ofLp i₀ ≠ 0 := by
    by_contra! hall
    exact hne (PiLp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos₀ : 0 < x.ofLp i₀ := lt_of_le_of_ne (hx i₀) (Ne.symm hi₀)
  rw [adjointMatrix_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  exact ((hA i₀).smul hpos₀).add_posSemidef
    (Matrix.posSemidef_sum _ fun i _ ↦ (hA i).posSemidef.smul (hx i))

/-- For symmetric matrices `A i`, the Hilbert-space adjoint of `traceMeasurementMap A` evaluated at
`x` has underlying matrix `adjointMatrix A x`. -/
theorem toMatrix_adjoint_traceMeasurementMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (x : EuclideanSpace ℝ ι) :
    (LinearMap.adjoint (traceMeasurementMap A) x).toMatrix = adjointMatrix A x := by
  let S : Matrix.SymmFrobenius κ :=
    Matrix.SymmFrobenius.ofIsSymm (adjointMatrix A x) (isSymm_adjointMatrix hA x)
  suffices h : LinearMap.adjoint (traceMeasurementMap A) x = S by
    rw [h, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  refine ext_inner_right ℝ fun Z ↦ ?_
  rw [LinearMap.adjoint_inner_left, PiLp.inner_apply, Matrix.SymmFrobenius.inner_eq_trace_mul,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, adjointMatrix_def, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.smul_mul, Matrix.trace_smul, mul_comm]

/-- The normal-equation matrix operator
$[\mathcal{A}^\top \mathcal{A}](Z) = \sum_i \mathrm{tr}(A_i Z) A_i$. -/
noncomputable def normalMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (Z : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  ∑ i, (A i * Z).trace • A i

/-- Definitional formula for `normalMatrix`. -/
lemma normalMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (Z : Matrix κ κ ℝ) :
    normalMatrix A Z = ∑ i, (A i * Z).trace • A i := rfl

/-- `normalMatrix A Z` equals `adjointMatrix A` applied to the trace vector of `Z`. -/
theorem normalMatrix_eq_adjointMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (Z : Matrix κ κ ℝ) :
    normalMatrix A Z = adjointMatrix A (WithLp.toLp 2 fun i ↦ (A i * Z).trace) := rfl

/-- For symmetric matrices `A i`, the normal operator `LinearMap.adjoint 𝒜 (𝒜 Z)` has underlying
matrix `normalMatrix A Z.toMatrix`. -/
theorem toMatrix_adjoint_comp_traceMeasurementMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (Z : Matrix.SymmFrobenius κ) :
    (LinearMap.adjoint (traceMeasurementMap A) (traceMeasurementMap A Z)).toMatrix =
      normalMatrix A Z.toMatrix :=
  toMatrix_adjoint_traceMeasurementMap hA (traceMeasurementMap A Z)

/-- When every `A i` is symmetric, `normalMatrix A Z` is symmetric. -/
theorem isSymm_normalMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (Z : Matrix κ κ ℝ) :
    (normalMatrix A Z).IsSymm := by
  rw [normalMatrix_eq_adjointMatrix]
  exact isSymm_adjointMatrix hA _

/-- When every `A i` and `Z` are positive semidefinite, `normalMatrix A Z` is positive
semidefinite. -/
theorem posSemidef_normalMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosSemidef) {Z : Matrix κ κ ℝ}
    (hZ : Z.PosSemidef) : (normalMatrix A Z).PosSemidef := by
  rw [normalMatrix_eq_adjointMatrix]
  exact posSemidef_adjointMatrix hA fun i ↦ (hA i).trace_mul_nonneg hZ

/-- When `ι` is nonempty and every `A i` as well as `Z` is positive definite, `normalMatrix A Z` is
positive definite. -/
theorem posDef_normalMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).PosDef) {Z : Matrix κ κ ℝ}
    (hZ : Z.PosDef) : (normalMatrix A Z).PosDef := by
  by_cases hκ : Nonempty κ
  · obtain ⟨k₀⟩ := hκ
    refine Matrix.posDef_sum Finset.univ_nonempty fun i _ ↦ (hA i).smul ?_
    let As : Matrix.SymmFrobenius κ :=
      Matrix.SymmFrobenius.ofIsSymm (A i) (Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian)
    let Zs : Matrix.SymmFrobenius κ :=
      Matrix.SymmFrobenius.ofIsSymm Z (Matrix.isHermitian_iff_isSymm.mp hZ.isHermitian)
    have hAs : As ∈ interior (ProperCone.psdCone κ : Set (Matrix.SymmFrobenius κ)) :=
      ProperCone.mem_interior_psdCone_iff.mpr (hA i)
    have hZs_dual :
        Zs ∈ ProperCone.innerDual (ProperCone.psdCone κ : Set (Matrix.SymmFrobenius κ)) := by
      rw [ProperCone.innerDual_psdCone]
      exact hZ.posSemidef
    have hZs_ne : Zs ≠ 0 := fun h0 ↦ (hZ.diag_pos (i := k₀)).ne' <| by
      simpa [Zs] using congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h0) k₀) k₀
    have hpos := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hAs hZs_dual hZs_ne
    simpa only [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      As, Zs] using hpos
  · rw [not_nonempty_iff] at hκ
    exact ⟨Matrix.IsHermitian.ext fun p ↦ isEmptyElim p,
      fun y hy ↦ (hy (Subsingleton.elim y 0)).elim⟩

/-- Single-column squared-loss objective $\sum_i (x_i - \mathrm{tr}(A_i B))^2$. -/
noncomputable def subproblemLoss {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix κ κ ℝ) : ℝ :=
  ∑ i, (x.ofLp i - (A i * B).trace) ^ 2

/-- Definitional formula for `subproblemLoss`. -/
lemma subproblemLoss_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix κ κ ℝ) :
    subproblemLoss A x B = ∑ i, (x.ofLp i - (A i * B).trace) ^ 2 := rfl

/-- The squared-loss subproblem objective is nonnegative everywhere. -/
theorem subproblemLoss_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix κ κ ℝ) :
    0 ≤ subproblemLoss A x B :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- On `Matrix.SymmFrobenius κ`, `subproblemLoss A x Z.toMatrix` equals the squared Euclidean norm
`‖x - traceMeasurementMap A Z‖ ^ 2`. -/
theorem subproblemLoss_eq_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (Z : Matrix.SymmFrobenius κ) :
    subproblemLoss A x Z.toMatrix = ‖x - traceMeasurementMap A Z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, subproblemLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- The quadratic SDP subproblem objective `Z ↦ subproblemLoss A x Z.toMatrix` is convex on
`ProperCone.psdCone κ`. -/
theorem convexOn_subproblemLoss {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) :
    ConvexOn ℝ (ProperCone.psdCone κ : Set (Matrix.SymmFrobenius κ))
      fun Z ↦ subproblemLoss A x Z.toMatrix := by
  refine ⟨(ProperCone.psdCone κ).convex, fun Z₁ _ Z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [subproblemLoss_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : (A i * (a • Z₁ + b • Z₂).toMatrix).trace =
      a * (A i * Z₁.toMatrix).trace + b * (A i * Z₂.toMatrix).trace := by
    simp [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul]
  rw [hlin]
  let u : ℝ := x.ofLp i - (A i * Z₁.toMatrix).trace
  let v : ℝ := x.ofLp i - (A i * Z₂.toMatrix).trace
  have huv : x.ofLp i - (a * (A i * Z₁.toMatrix).trace + b * (A i * Z₂.toMatrix).trace) =
      a * u + b * v := by
    dsimp only [u, v]
    linear_combination x.ofLp i * hab.symm
  rw [huv]
  have hb_eq : b = 1 - a := by linarith
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    subst hb_eq; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

/-- Full matrix squared-loss objective $\sum_{i, j} (X_{ij} - \mathrm{tr}(A_i B_j))^2$ for
approximate PSD factorization. -/
noncomputable def psdFactorizationLoss {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) : ℝ :=
  ∑ i, ∑ j, (X i j - (A i * B j).trace) ^ 2

/-- Definitional formula for `psdFactorizationLoss`. -/
lemma psdFactorizationLoss_def {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) :
    psdFactorizationLoss X A B = ∑ i, ∑ j, (X i j - (A i * B j).trace) ^ 2 := rfl

/-- The full squared-loss objective is nonnegative everywhere. -/
theorem psdFactorizationLoss_nonneg {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) :
    0 ≤ psdFactorizationLoss X A B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The full squared-loss objective vanishes if and only if `(A i * B j).trace = X i j` for all
`i` and `j`. -/
theorem psdFactorizationLoss_eq_zero_iff {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {X : Matrix m n ℝ} {A : m → Matrix κ κ ℝ} {B : n → Matrix κ κ ℝ} :
    psdFactorizationLoss X A B = 0 ↔ ∀ i j, (A i * B j).trace = X i j := by
  rw [psdFactorizationLoss_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i j ↦ ?_, fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_⟩
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    linarith [sq_eq_zero_iff.mp hi]
  · rw [h i j, sub_self, zero_pow two_ne_zero]

/-- Transpose symmetry of `psdFactorizationLoss`: swapping `(A, B)` and transposing `X` preserves
the squared loss. -/
theorem psdFactorizationLoss_transpose {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) :
    psdFactorizationLoss Xᵀ B A = psdFactorizationLoss X A B := by
  rw [psdFactorizationLoss_def, psdFactorizationLoss_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.trace_mul_comm]

/-- Separable column decomposition of `psdFactorizationLoss` into `subproblemLoss` terms over
`j : n`. -/
theorem psdFactorizationLoss_eq_sum_col {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) :
    psdFactorizationLoss X A B =
      ∑ j, subproblemLoss A (WithLp.toLp 2 fun i ↦ X i j) (B j) := by
  rw [psdFactorizationLoss_def, Finset.sum_comm]
  rfl

/-- Separable row decomposition of `psdFactorizationLoss` into `subproblemLoss` terms over
`i : m`. -/
theorem psdFactorizationLoss_eq_sum_row {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (A : m → Matrix κ κ ℝ) (B : n → Matrix κ κ ℝ) :
    psdFactorizationLoss X A B =
      ∑ i, subproblemLoss B (WithLp.toLp 2 fun j ↦ X i j) (A i) := by
  rw [← psdFactorizationLoss_transpose, psdFactorizationLoss_eq_sum_col]
  rfl

/-! ### NMF, Commuting PSD Factorizations, Latent Cones, and Spectral Atom Decompositions -/

/-- An `r`-dimensional nonnegative matrix factorization (NMF) of `X : Matrix m n ℝ`, specified by
entrywise nonnegative vector families `a : m → EuclideanSpace ℝ (Fin r)` and
`b : n → EuclideanSpace ℝ (Fin r)` satisfying `inner ℝ (a i) (b j) = X i j`. -/
@[ext] structure NMFFactorization {m n : Type*} (X : Matrix m n ℝ) (r : ℕ) where
  /-- Nonnegative row-factor vectors in `ℝ^r`. -/
  a : m → EuclideanSpace ℝ (Fin r)
  /-- Nonnegative column-factor vectors in `ℝ^r`. -/
  b : n → EuclideanSpace ℝ (Fin r)
  /-- Coordinatewise nonnegativity of every `a i`. -/
  nonneg_a : ∀ i k, 0 ≤ (a i).ofLp k
  /-- Coordinatewise nonnegativity of every `b j`. -/
  nonneg_b : ∀ j k, 0 ≤ (b j).ofLp k
  /-- Inner-product factorization identity `inner ℝ (a i) (b j) = X i j`. -/
  inner_eq : ∀ i j, inner ℝ (a i) (b j) = X i j

/-- Swapping row and column vector families converts an NMF of `X` into an NMF of `Xᵀ`. -/
def NMFFactorization.transpose {m n : Type*} {X : Matrix m n ℝ} {r : ℕ}
    (F : NMFFactorization X r) : NMFFactorization Xᵀ r where
  a := F.b
  b := F.a
  nonneg_a := by exact F.nonneg_b
  nonneg_b := by exact F.nonneg_a
  inner_eq := by
    intro j i
    rw [real_inner_comm, F.inner_eq]
    rfl

/-- Diagonal embedding of an `r`-dimensional NMF into an `r`-dimensional PSD factorization with
`A i = Matrix.diagonal (F.a i).ofLp` and `B j = Matrix.diagonal (F.b j).ofLp`. -/
def NMFFactorization.toPSDFactorization {m n : Type*} {X : Matrix m n ℝ} {r : ℕ}
    (F : NMFFactorization X r) : PSDFactorization X r where
  A i := Matrix.diagonal (F.a i).ofLp
  B j := Matrix.diagonal (F.b j).ofLp
  posSemidef_A := by intro i; exact Matrix.posSemidef_diagonal_iff.mpr (F.nonneg_a i)
  posSemidef_B := by intro j; exact Matrix.posSemidef_diagonal_iff.mpr (F.nonneg_b j)
  trace_mul_eq := by
    intro i j
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← F.inner_eq i j, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]

@[simp, grind =] lemma NMFFactorization.toPSDFactorization_A {m n : Type*} {X : Matrix m n ℝ}
    {r : ℕ} (F : NMFFactorization X r) (i : m) :
    F.toPSDFactorization.A i = Matrix.diagonal (F.a i).ofLp := rfl

@[simp, grind =] lemma NMFFactorization.toPSDFactorization_B {m n : Type*} {X : Matrix m n ℝ}
    {r : ℕ} (F : NMFFactorization X r) (j : n) :
    F.toPSDFactorization.B j = Matrix.diagonal (F.b j).ofLp := rfl

/-- Existence of an `r`-dimensional nonnegative matrix factorization of `X : Matrix m n ℝ`. -/
def HasNMFFactorization {m n : Type*} (X : Matrix m n ℝ) (r : ℕ) : Prop :=
  Nonempty (NMFFactorization X r)

/-- Definitional equality for `HasNMFFactorization`. -/
lemma hasNMFFactorization_def {m n : Type*} (X : Matrix m n ℝ) (r : ℕ) :
    HasNMFFactorization X r = Nonempty (NMFFactorization X r) := rfl

/-- Explicit existential characterization of `HasNMFFactorization X r`. -/
theorem hasNMFFactorization_iff {m n : Type*} {X : Matrix m n ℝ} {r : ℕ} :
    HasNMFFactorization X r ↔
      ∃ (a : m → EuclideanSpace ℝ (Fin r)) (b : n → EuclideanSpace ℝ (Fin r)),
        (∀ i k, 0 ≤ (a i).ofLp k) ∧ (∀ j k, 0 ≤ (b j).ofLp k) ∧
          ∀ i j, inner ℝ (a i) (b j) = X i j :=
  ⟨fun ⟨F⟩ ↦ ⟨F.a, F.b, F.nonneg_a, F.nonneg_b, F.inner_eq⟩,
    fun ⟨a, b, ha, hb, h⟩ ↦ ⟨⟨a, b, ha, hb, h⟩⟩⟩

/-- Transpose invariance of `HasNMFFactorization`. -/
@[simp] theorem hasNMFFactorization_transpose {m n : Type*} {X : Matrix m n ℝ} {r : ℕ} :
    HasNMFFactorization Xᵀ r ↔ HasNMFFactorization X r :=
  ⟨fun ⟨F⟩ ↦ ⟨F.transpose⟩, fun ⟨F⟩ ↦ ⟨F.transpose⟩⟩

/-- Every `r`-dimensional NMF induces an `r`-dimensional PSD factorization. -/
theorem HasNMFFactorization.hasPSDFactorization {m n : Type*} {X : Matrix m n ℝ} {r : ℕ}
    (h : HasNMFFactorization X r) : HasPSDFactorization X r :=
  let ⟨F⟩ := h; ⟨F.toPSDFactorization⟩

/-- Every matrix admitting an NMF is entrywise nonnegative. -/
theorem isEntrywiseNonneg_of_hasNMFFactorization {m n : Type*} {X : Matrix m n ℝ} {r : ℕ}
    (h : HasNMFFactorization X r) : IsEntrywiseNonneg X :=
  isEntrywiseNonneg_of_hasPSDFactorization h.hasPSDFactorization

/-- Matrix-product reformulation `X = A * B` of `HasNMFFactorization X r` with entrywise
nonnegative factors `A : Matrix m (Fin r) ℝ` and `B : Matrix (Fin r) n ℝ`. -/
theorem hasNMFFactorization_iff_exists_matrix_mul {m n : Type*} {X : Matrix m n ℝ} {r : ℕ} :
    HasNMFFactorization X r ↔
      ∃ (A : Matrix m (Fin r) ℝ) (B : Matrix (Fin r) n ℝ),
        IsEntrywiseNonneg A ∧ IsEntrywiseNonneg B ∧ A * B = X := by
  refine ⟨fun ⟨F⟩ ↦ ?_, fun ⟨A, B, hA, hB, hAB⟩ ↦ ?_⟩
  · refine ⟨Matrix.of fun i k ↦ (F.a i).ofLp k, Matrix.of fun k j ↦ (F.b j).ofLp k,
      F.nonneg_a, fun k j ↦ F.nonneg_b j k, ?_⟩
    ext i j
    rw [Matrix.mul_apply, ← F.inner_eq i j, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  · refine ⟨⟨fun i ↦ WithLp.toLp 2 (A i), fun j ↦ WithLp.toLp 2 fun k ↦ B k j,
      hA, fun j k ↦ hB k j, fun i j ↦ ?_⟩⟩
    rw [← hAB, Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]

/-- Conic-hull column reformulation of `HasNMFFactorization X r`: `X` admits an `r`-dimensional NMF
if and only if there exists an entrywise nonnegative `A : Matrix m (Fin r) ℝ` whose `r` columns
generate every column of `X` in `PointedCone.hull ℝ`. -/
theorem hasNMFFactorization_iff_mem_pointedCone_hull {m n : Type*} {X : Matrix m n ℝ} {r : ℕ} :
    HasNMFFactorization X r ↔
      ∃ A : Matrix m (Fin r) ℝ, IsEntrywiseNonneg A ∧
        ∀ j : n, (fun i ↦ X i j) ∈
          PointedCone.hull ℝ (Set.range fun k : Fin r ↦ fun i ↦ A i k) := by
  rw [hasNMFFactorization_iff_exists_matrix_mul]
  refine ⟨fun ⟨A, B, hA, hB, hAB⟩ ↦ ⟨A, hA, fun j ↦ ?_⟩, fun ⟨A, hA, hcol⟩ ↦ ?_⟩
  · rw [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun k ↦ ⟨B k j, hB k j⟩, ?_⟩
    ext i
    simp [← hAB, Matrix.mul_apply, Nonneg.mk_smul, mul_comm]
  · have hex : ∀ j : n, ∃ c : Fin r → Nonneg ℝ,
        ∑ k : Fin r, c k • (fun i ↦ A i k) = fun i ↦ X i j := fun j ↦ by
      simpa only [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun] using hcol j
    choose c hc using hex
    refine ⟨A, Matrix.of fun k j ↦ (c j k : ℝ), hA, fun k j ↦ (c j k).2, ?_⟩
    ext i j
    have hij : ∑ k : Fin r, c j k • A i k = X i j := by
      simpa only [Finset.sum_apply, Pi.smul_apply] using congrFun (hc j) i
    rw [← hij, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change A i k * (c j k : ℝ) = (c j k : ℝ) * A i k
    ring

/-- Diagonal PSD characterization of NMF: `X` admits an `r`-dimensional NMF if and only if `X`
admits an `r`-dimensional PSD factorization whose factors `A i` and `B j` are all diagonal. -/
theorem hasNMFFactorization_iff_exists_diag_psdFactorization {m n : Type*}
    {X : Matrix m n ℝ} {r : ℕ} :
    HasNMFFactorization X r ↔
      ∃ F : PSDFactorization X r,
        (∀ i, ∃ d, F.A i = Matrix.diagonal d) ∧ (∀ j, ∃ d, F.B j = Matrix.diagonal d) := by
  refine ⟨fun ⟨F⟩ ↦ ⟨F.toPSDFactorization, fun i ↦ ⟨(F.a i).ofLp, rfl⟩,
      fun j ↦ ⟨(F.b j).ofLp, rfl⟩⟩, fun ⟨F, hAd, hBd⟩ ↦ ?_⟩
  choose da hda using hAd
  choose db hdb using hBd
  have hda_nonneg : ∀ i k, 0 ≤ da i k := fun i ↦ by
    have hpsd := F.posSemidef_A i
    rwa [hda i, Matrix.posSemidef_diagonal_iff] at hpsd
  have hdb_nonneg : ∀ j k, 0 ≤ db j k := fun j ↦ by
    have hpsd := F.posSemidef_B j
    rwa [hdb j, Matrix.posSemidef_diagonal_iff] at hpsd
  refine ⟨⟨fun i ↦ WithLp.toLp 2 (da i), fun j ↦ WithLp.toLp 2 (db j),
    hda_nonneg, hdb_nonneg, fun i j ↦ ?_⟩⟩
  rw [← F.trace_mul_eq i j, hda i, hdb j, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- Every entrywise nonnegative matrix `X : Matrix m n ℝ` with `[Fintype n]` admits a
`(Fintype.card n)`-dimensional NMF. -/
theorem hasNMFFactorization_card_right {m n : Type*} [Fintype n] {X : Matrix m n ℝ}
    (hX : IsEntrywiseNonneg X) : HasNMFFactorization X (Fintype.card n) := by
  classical
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  refine ⟨⟨fun i ↦ WithLp.toLp 2 fun k ↦ X i (e k),
    fun j ↦ EuclideanSpace.single (e.symm j) (1 : ℝ),
    fun i k ↦ hX i (e k), fun j k ↦ by rcases eq_or_ne k (e.symm j) with rfl | hne <;> simp [*],
    fun i j ↦ ?_⟩⟩
  rw [PiLp.inner_apply]; simp

/-- The nonnegative rank (`nmfRank`) of `X : Matrix m n ℝ`, defined as the smallest `r : ℕ` for
which `X` admits an `r`-dimensional NMF. -/
noncomputable def nmfRank {m n : Type*} (X : Matrix m n ℝ) : ℕ :=
  sInf {r : ℕ | HasNMFFactorization X r}

/-- Definitional formula for `nmfRank`. -/
lemma nmfRank_def {m n : Type*} (X : Matrix m n ℝ) :
    nmfRank X = sInf {r : ℕ | HasNMFFactorization X r} := rfl

/-- Any `r` for which `HasNMFFactorization X r` holds upper-bounds `nmfRank X`. -/
theorem nmfRank_le_of_hasNMFFactorization {m n : Type*} {X : Matrix m n ℝ} {r : ℕ}
    (h : HasNMFFactorization X r) : nmfRank X ≤ r := Nat.sInf_le h

/-- Every entrywise nonnegative matrix `X : Matrix m n ℝ` with `[Finite n]` admits an NMF of
dimension `nmfRank X`. -/
theorem hasNMFFactorization_nmfRank {m n : Type*} [Finite n] {X : Matrix m n ℝ}
    (hX : IsEntrywiseNonneg X) : HasNMFFactorization X (nmfRank X) := by
  let _ : Fintype n := Fintype.ofFinite n
  exact Nat.sInf_mem (s := {r : ℕ | HasNMFFactorization X r})
    ⟨Fintype.card n, hasNMFFactorization_card_right hX⟩

/-- Transpose invariance of `nmfRank`. -/
@[simp] theorem nmfRank_transpose {m n : Type*} (X : Matrix m n ℝ) : nmfRank Xᵀ = nmfRank X := by
  simp only [nmfRank_def, hasNMFFactorization_transpose]

/-- The NMF-rank of the zero matrix is `0`. -/
@[simp] theorem nmfRank_zero (m n : Type*) : nmfRank (0 : Matrix m n ℝ) = 0 :=
  Nat.eq_zero_of_le_zero <| nmfRank_le_of_hasNMFFactorization
    ⟨⟨0, 0, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ by simp⟩⟩

/-- For `[Finite n]` and entrywise nonnegative `X`, `psdRank X ≤ nmfRank X`. -/
theorem psdRank_le_nmfRank {m n : Type*} [Finite n] {X : Matrix m n ℝ}
    (hX : IsEntrywiseNonneg X) : psdRank X ≤ nmfRank X :=
  psdRank_le_of_hasPSDFactorization (hasNMFFactorization_nmfRank hX).hasPSDFactorization

private lemma re_nonneg_and_im_zero_of_star_mul_real_psd {r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosSemidef)
    (U : Matrix (Fin r) (Fin r) ℂ) (k : Fin r) :
    0 ≤ ((star U * M.map Complex.ofRealHom * U) k k).re ∧
      ((star U * M.map Complex.ofRealHom * U) k k).im = 0 := by
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  let x : Fin r → ℝ := fun p ↦ (U p k).re; let y : Fin r → ℝ := fun p ↦ (U p k).im
  have hentry : (star U * M.map Complex.ofRealHom * U) k k =
      ∑ p : Fin r, ∑ q : Fin r, star (U p k) * (M p q : ℂ) * U q k := by
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ rfl
  rw [hentry]
  have hre : (∑ p : Fin r, ∑ q : Fin r, star (U p k) * (M p q : ℂ) * U q k).re =
      (star x ⬝ᵥ (M *ᵥ x)) + (star y ⬝ᵥ (M *ᵥ y)) := by
    simp only [Complex.re_sum, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum,
      ← Finset.sum_add_distrib, x, y]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have him : (∑ p : Fin r, ∑ q : Fin r, star (U p k) * (M p q : ℂ) * U q k).im =
      (∑ p : Fin r, ∑ q : Fin r, (U p k).re * (U q k).im * M p q) -
      (∑ p : Fin r, ∑ q : Fin r, (U p k).im * (U q k).re * M p q) := by
    simp only [Complex.im_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  refine ⟨?_, ?_⟩
  · rw [hre]; exact add_nonneg (hM.dotProduct_mulVec_nonneg x) (hM.dotProduct_mulVec_nonneg y)
  · rw [him, sub_eq_zero]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hsymm.apply p q]; ring

/-- **Simultaneous diagonalization of commuting PSD factorizations**: if `F : PSDFactorization X r`
has pairwise commuting row and column PSD factors, then `X` admits an `r`-dimensional nonnegative
matrix factorization. -/
theorem hasNMFFactorization_of_commute_psdFactorization {m n : Type*} {X : Matrix m n ℝ} {r : ℕ}
    (F : PSDFactorization X r)
    (hAA : ∀ i₁ i₂, Commute (F.A i₁) (F.A i₂))
    (hBB : ∀ j₁ j₂, Commute (F.B j₁) (F.B j₂))
    (hAB : ∀ i j, Commute (F.A i) (F.B j)) :
    HasNMFFactorization X r := by
  let M : m ⊕ n → Matrix (Fin r) (Fin r) ℝ := Sum.elim F.A F.B
  let φ : Matrix (Fin r) (Fin r) ℝ →+* Matrix (Fin r) (Fin r) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  let MC : m ⊕ n → Matrix (Fin r) (Fin r) ℂ := fun s ↦ φ (M s)
  have hM_psd : ∀ s, (M s).PosSemidef := fun s ↦ by
    cases s with | inl i => exact F.posSemidef_A i | inr j => exact F.posSemidef_B j
  have hMC_norm : ∀ s, IsStarNormal (MC s) := fun s ↦ by
    have hH : (MC s).IsHermitian := by
      ext p q
      have hsymm := (Matrix.isHermitian_iff_isSymm.mp (hM_psd s).isHermitian).apply p q
      simp [MC, φ, RingHom.mapMatrix_apply, hsymm]
    exact ⟨by rw [Matrix.star_eq_conjTranspose, hH.eq]⟩
  have hMC_comm : Pairwise (fun s₁ s₂ ↦ Commute (MC s₁) (MC s₂)) := fun s₁ s₂ _ ↦ by
    have hM_comm : Commute (M s₁) (M s₂) := by
      cases s₁ <;> cases s₂
      · exact hAA _ _
      · exact hAB _ _
      · exact (hAB _ _).symm
      · exact hBB _ _
    exact hM_comm.map φ
  obtain ⟨U, hU, d, hd⟩ :=
    TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal MC hMC_norm hMC_comm
  have hd_real : ∀ s k, 0 ≤ (d s k).re ∧ (d s k).im = 0 := fun s k ↦ by
    have hk : d s k = (star U * (M s).map Complex.ofRealHom * U) k k := by
      simpa [MC, φ, RingHom.mapMatrix_apply] using (congrFun (congrFun (hd s) k) k).symm
    rw [hk]; exact re_nonneg_and_im_zero_of_star_mul_real_psd (hM_psd s) U k
  refine ⟨⟨fun i ↦ WithLp.toLp 2 fun k ↦ (d (.inl i) k).re,
    fun j ↦ WithLp.toLp 2 fun k ↦ (d (.inr j) k).re,
    fun i k ↦ (hd_real (.inl i) k).1,
    fun j k ↦ (hd_real (.inr j) k).1, fun i j ↦ ?_⟩⟩
  have hU_mul_star : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hdiag_prod : Matrix.diagonal (d (.inl i)) * Matrix.diagonal (d (.inr j)) =
      star U * (MC (.inl i) * MC (.inr j)) * U := by
    rw [← hd (.inl i), ← hd (.inr j)]
    calc (star U * MC (.inl i) * U) * (star U * MC (.inr j) * U)
      _ = star U * MC (.inl i) * (U * star U) * MC (.inr j) * U := by simp only [Matrix.mul_assoc]
      _ = star U * (MC (.inl i) * MC (.inr j)) * U := by
          rw [hU_mul_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr_complex :
      (Matrix.diagonal (d (.inl i)) * Matrix.diagonal (d (.inr j))).trace = (X i j : ℂ) := by
    rw [hdiag_prod, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU_mul_star, Matrix.one_mul,
      ← F.trace_mul_eq i j]
    simp only [MC, M, Sum.elim_inl, Sum.elim_inr, φ, RingHom.mapMatrix_apply, Matrix.trace,
      Matrix.diag_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.mul_apply, Complex.ofReal_sum]
  have hre := congrArg Complex.re htr_complex
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re] at hre
  rw [← hre, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Complex.mul_re, (hd_real (.inl i) k).2, (hd_real (.inr j) k).2, mul_comm]

/-- **Latent-cone linear-map characterization of NMF**: `X : Matrix m n ℝ` admits an
`r`-dimensional NMF if and only if there exists a linear map
`𝒜 : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ m` mapping the nonnegative orthant into the
nonnegative orthant and containing every column of `X` in the image of the nonnegative orthant. -/
theorem hasNMFFactorization_iff_exists_latentMap {m n : Type*} {X : Matrix m n ℝ} {r : ℕ} :
    HasNMFFactorization X r ↔
      ∃ 𝒜 : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ m,
        (∀ j : n, WithLp.toLp 2 (fun i ↦ X i j) ∈
          𝒜 '' (ProperCone.nonnegOrthant (Fin r) : Set (EuclideanSpace ℝ (Fin r)))) ∧
          Set.MapsTo 𝒜 (ProperCone.nonnegOrthant (Fin r)) (ProperCone.nonnegOrthant m) := by
  refine ⟨fun ⟨F⟩ ↦ ?_, fun ⟨𝒜, hcol, hmaps⟩ ↦ ?_⟩
  · let 𝒜 : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ m :=
      { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ inner ℝ (F.a i) z
        map_add' := fun z₁ z₂ ↦ by ext i; simp [inner_add_right]
        map_smul' := fun c z ↦ by ext i; simp [inner_smul_right] }
    refine ⟨𝒜, fun j ↦ ⟨F.b j, F.nonneg_b j, by ext i; exact F.inner_eq i j⟩, fun z hz i ↦ ?_⟩
    simp only [𝒜, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hz k) (F.nonneg_a i k)
  · choose b hb_mem hb_eq using hcol
    let a : m → EuclideanSpace ℝ (Fin r) :=
      fun i ↦ WithLp.toLp 2 fun k ↦ (𝒜 (EuclideanSpace.single k (1 : ℝ))).ofLp i
    have ha_nonneg : ∀ i k, 0 ≤ (a i).ofLp k := fun i k ↦ by
      have hek : EuclideanSpace.single k (1 : ℝ) ∈ ProperCone.nonnegOrthant (Fin r) := by
        rw [ProperCone.mem_nonnegOrthant_iff]
        intro l; rcases eq_or_ne l k with rfl | hne <;> simp [*]
      exact ProperCone.mem_nonnegOrthant_iff.mp (hmaps hek) i
    refine ⟨⟨a, b, ha_nonneg, fun j ↦ ProperCone.mem_nonnegOrthant_iff.mp (hb_mem j), fun i j ↦ ?_⟩⟩
    have hdecomp : b j = ∑ k : Fin r, (b j).ofLp k • EuclideanSpace.single k (1 : ℝ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    have h𝒜b : (𝒜 (b j)).ofLp i = inner ℝ (a i) (b j) := by
      conv_lhs => rw [hdecomp, map_sum]
      simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, a]
    rw [← h𝒜b, hb_eq j]

/-- **Latent-cone linear-map characterization of PSD factorizations**: `X : Matrix m n ℝ` admits an
`r`-dimensional PSD factorization if and only if there exists a linear map
`𝒜 : Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] EuclideanSpace ℝ m` mapping `ProperCone.psdCone (Fin r)`
into `ProperCone.nonnegOrthant m` and containing every column of `X` in the image of
`ProperCone.psdCone (Fin r)`. -/
theorem hasPSDFactorization_iff_exists_latentMap {m n : Type*} {X : Matrix m n ℝ} {r : ℕ} :
    HasPSDFactorization X r ↔
      ∃ 𝒜 : Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] EuclideanSpace ℝ m,
        (∀ j : n, WithLp.toLp 2 (fun i ↦ X i j) ∈
          𝒜 '' (ProperCone.psdCone (Fin r) : Set (Matrix.SymmFrobenius (Fin r)))) ∧
          Set.MapsTo 𝒜 (ProperCone.psdCone (Fin r)) (ProperCone.nonnegOrthant m) := by
  refine ⟨fun ⟨F⟩ ↦ ?_, fun ⟨𝒜, hcol, hmaps⟩ ↦ ?_⟩
  · let 𝒜 : Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] EuclideanSpace ℝ m :=
      { toFun := fun Z ↦ WithLp.toLp 2 fun i ↦ (F.A i * Z.toMatrix).trace
        map_add' := fun Z₁ Z₂ ↦ by ext i; simp [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c Z ↦ by ext i; simp [Matrix.trace_smul] }
    refine ⟨𝒜, fun j ↦ ?_, fun Z hZ i ↦ ?_⟩
    · let Bs : Matrix.SymmFrobenius (Fin r) := Matrix.SymmFrobenius.ofIsSymm (F.B j)
        (Matrix.isHermitian_iff_isSymm.mp (F.posSemidef_B j).isHermitian)
      exact ⟨Bs, ProperCone.mem_psdCone_iff.mpr (F.posSemidef_B j),
        by ext i; exact F.trace_mul_eq i j⟩
    · exact (F.posSemidef_A i).trace_mul_nonneg (ProperCone.mem_psdCone_iff.mp hZ)
  · choose Bs hBs_mem hBs_eq using hcol
    let coord : m → (Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] ℝ) := fun i ↦
      { toFun := fun Z ↦ (𝒜 Z).ofLp i, map_add' := by intro _ _; simp,
        map_smul' := by intro _ _; simp }
    let As : m → Matrix.SymmFrobenius (Fin r) := fun i ↦
      (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin r))).symm
        (LinearMap.toContinuousLinearMap (coord i))
    have hAs_inner : ∀ i Z, inner ℝ (As i) Z = (𝒜 Z).ofLp i := fun i Z ↦ by
      change (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin r)) (As i)) Z = (𝒜 Z).ofLp i
      simp [As, coord]
    have hAs_psd : ∀ i, (As i).toMatrix.PosSemidef := fun i ↦ by
      rw [← ProperCone.mem_psdCone_iff, ProperCone.mem_psdCone_iff_forall_inner_nonneg]
      intro Z hZ; rw [hAs_inner]; exact ProperCone.mem_nonnegOrthant_iff.mp (hmaps hZ) i
    refine ⟨⟨fun i ↦ (As i).toMatrix, fun j ↦ (Bs j).toMatrix, hAs_psd,
      fun j ↦ ProperCone.mem_psdCone_iff.mp (hBs_mem j), fun i j ↦ ?_⟩⟩
    rw [← Matrix.SymmFrobenius.inner_eq_trace_mul, hAs_inner, hBs_eq j]

/-- Spectral rank-one outer-product decomposition of a positive semidefinite matrix in
`Matrix.SymmFrobenius (Fin r)` along its eigenvalues and orthonormal eigenvectors. -/
theorem symmFrobenius_eq_sum_eigenvalues_smul_outerSelf {r : ℕ}
    {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.PosSemidef) :
    Matrix.SymmFrobenius.ofIsSymm B (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian) =
      ∑ k : Fin r, hB.isHermitian.eigenvalues k •
        Matrix.SymmFrobenius.outerSelf (hB.isHermitian.eigenvectorBasis k) := by
  ext p q
  have hspec := congrFun (congrFun hB.isHermitian.spectral_theorem p) q
  simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.diagonal_apply, Function.comp_apply, id_eq,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hspec
  simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_sum, map_smul, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, smul_eq_mul]
  rw [hspec]; refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Spectral rank-one atom decomposition** of the `j`-th column of `X` under an `r`-dimensional
PSD factorization `F : PSDFactorization X r`:
`X_{:j} = ∑ k, λ_k • traceMeasurementMap F.A (outerSelf u_k)` with nonnegative eigenvalues
`λ_k = (F.posSemidef_B j).isHermitian.eigenvalues k ≥ 0`. -/
theorem col_eq_sum_eigenvalues_smul_traceMeasurementMap_outerSelf {m n : Type*}
    {X : Matrix m n ℝ} {r : ℕ} (F : PSDFactorization X r) (j : n) :
    WithLp.toLp 2 (fun i ↦ X i j) =
      ∑ k : Fin r, (F.posSemidef_B j).isHermitian.eigenvalues k •
        traceMeasurementMap F.A
          (Matrix.SymmFrobenius.outerSelf ((F.posSemidef_B j).isHermitian.eigenvectorBasis k)) := by
  let Bs : Matrix.SymmFrobenius (Fin r) := Matrix.SymmFrobenius.ofIsSymm (F.B j)
    (Matrix.isHermitian_iff_isSymm.mp (F.posSemidef_B j).isHermitian)
  have hcol : WithLp.toLp 2 (fun i ↦ X i j) = traceMeasurementMap F.A Bs := by
    ext i; exact (F.trace_mul_eq i j).symm
  have hBs : Bs = ∑ k : Fin r, (F.posSemidef_B j).isHermitian.eigenvalues k •
      Matrix.SymmFrobenius.outerSelf ((F.posSemidef_B j).isHermitian.eigenvectorBasis k) :=
    symmFrobenius_eq_sum_eigenvalues_smul_outerSelf (F.posSemidef_B j)
  rw [hcol, hBs, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _

/-! ### SDP Extended Formulations (PSD-Lifts), Slack Matrices, and Block-Diagonal PSD Rank -/

/-- A subset `P ⊆ EuclideanSpace ℝ d` admits an `r`-dimensional semidefinite extended formulation
(*PSD-lift*) if `P = π '' (psdCone (Fin r) ∩ ℒ)` for an affine subspace
`ℒ : AffineSubspace ℝ (Matrix.SymmFrobenius (Fin r))` and a linear map
`π : Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] EuclideanSpace ℝ d`. -/
def HasPSDLift {d : Type*} (P : Set (EuclideanSpace ℝ d)) (r : ℕ) : Prop :=
  ∃ (ℒ : AffineSubspace ℝ (Matrix.SymmFrobenius (Fin r)))
    (π : Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] EuclideanSpace ℝ d),
    P = π '' ((ProperCone.psdCone (Fin r) : Set (Matrix.SymmFrobenius (Fin r))) ∩
      (ℒ : Set (Matrix.SymmFrobenius (Fin r))))

/-- Definitional equality for `HasPSDLift`. -/
lemma hasPSDLift_def {d : Type*} (P : Set (EuclideanSpace ℝ d)) (r : ℕ) :
    HasPSDLift P r = ∃ (ℒ : AffineSubspace ℝ (Matrix.SymmFrobenius (Fin r)))
      (π : Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] EuclideanSpace ℝ d),
      P = π '' ((ProperCone.psdCone (Fin r) : Set (Matrix.SymmFrobenius (Fin r))) ∩
        (ℒ : Set (Matrix.SymmFrobenius (Fin r)))) := rfl

/-- Explicit characterization of `HasPSDLift P r`. -/
@[simp, grind =] lemma hasPSDLift_iff {d : Type*} {P : Set (EuclideanSpace ℝ d)} {r : ℕ} :
    HasPSDLift P r ↔ ∃ (ℒ : AffineSubspace ℝ (Matrix.SymmFrobenius (Fin r)))
      (π : Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] EuclideanSpace ℝ d),
      P = π '' ((ProperCone.psdCone (Fin r) : Set (Matrix.SymmFrobenius (Fin r))) ∩
        (ℒ : Set (Matrix.SymmFrobenius (Fin r)))) := .rfl

/-- Under a linear lift `P = π '' S`, the set of linear objective values `{⟨c, x⟩ : x ∈ P}` equals
`{⟨π† c, y⟩ : y ∈ S}`. -/
theorem image_inner_eq_image_adjoint {d : Type*} [Fintype d] {r : ℕ}
    {P : Set (EuclideanSpace ℝ d)} {S : Set (Matrix.SymmFrobenius (Fin r))}
    {π : Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] EuclideanSpace ℝ d} (hP : P = π '' S)
    (c : EuclideanSpace ℝ d) :
    (fun x ↦ inner ℝ c x) '' P = (fun y ↦ inner ℝ (LinearMap.adjoint π c) y) '' S := by
  subst hP; ext t; simp only [Set.mem_image]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, ht⟩ ↦ ⟨y, hy, by rwa [LinearMap.adjoint_inner_left]⟩,
    fun ⟨y, hy, ht⟩ ↦ ⟨π y, ⟨y, hy, rfl⟩, by rwa [← LinearMap.adjoint_inner_left]⟩⟩

/-- Exact minimum-value equivalence `IsLeast` between linear optimization over `P = π '' S` and
semidefinite optimization over `S`. -/
theorem isLeast_image_inner_iff_adjoint {d : Type*} [Fintype d] {r : ℕ}
    {P : Set (EuclideanSpace ℝ d)} {S : Set (Matrix.SymmFrobenius (Fin r))}
    {π : Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] EuclideanSpace ℝ d} (hP : P = π '' S)
    (c : EuclideanSpace ℝ d) (μ : ℝ) :
    IsLeast ((fun x ↦ inner ℝ c x) '' P) μ ↔
      IsLeast ((fun y ↦ inner ℝ (LinearMap.adjoint π c) y) '' S) μ := by
  rw [image_inner_eq_image_adjoint hP c]

/-- Infimum equivalence `sInf ((⟨c, ·⟩) '' P) = sInf ((⟨π† c, ·⟩) '' S)` for `P = π '' S`. -/
theorem sInf_image_inner_eq_sInf_adjoint {d : Type*} [Fintype d] {r : ℕ}
    {P : Set (EuclideanSpace ℝ d)} {S : Set (Matrix.SymmFrobenius (Fin r))}
    {π : Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] EuclideanSpace ℝ d} (hP : P = π '' S)
    (c : EuclideanSpace ℝ d) :
    sInf ((fun x ↦ inner ℝ c x) '' P) =
      sInf ((fun y ↦ inner ℝ (LinearMap.adjoint π c) y) '' S) :=
  congrArg sInf (image_inner_eq_image_adjoint hP c)

/-- The slack matrix $S_{ij} = b_i - \langle c_i, v_j \rangle$ associated with inequality normals
`c : l → EuclideanSpace ℝ d`, right-hand sides `b : l → ℝ`, and extreme points
`v : k → EuclideanSpace ℝ d`. -/
noncomputable def slackMatrix {d l k : Type*} [Fintype d]
    (c : l → EuclideanSpace ℝ d) (b : l → ℝ) (v : k → EuclideanSpace ℝ d) : Matrix l k ℝ :=
  Matrix.of fun i j ↦ b i - inner ℝ (c i) (v j)

/-- Definitional formula for `slackMatrix`. -/
lemma slackMatrix_def {d l k : Type*} [Fintype d]
    (c : l → EuclideanSpace ℝ d) (b : l → ℝ) (v : k → EuclideanSpace ℝ d) :
    slackMatrix c b v = Matrix.of fun i j ↦ b i - inner ℝ (c i) (v j) := rfl

/-- Entry `(i, j)` of `slackMatrix c b v` equals `b i - inner ℝ (c i) (v j)`. -/
@[simp, grind =] lemma slackMatrix_apply {d l k : Type*} [Fintype d]
    (c : l → EuclideanSpace ℝ d) (b : l → ℝ) (v : k → EuclideanSpace ℝ d) (i : l) (j : k) :
    slackMatrix c b v i j = b i - inner ℝ (c i) (v j) := rfl

/-- When every `v j` satisfies the linear inequalities `inner ℝ (c i) (v j) ≤ b i`, the slack
matrix `slackMatrix c b v` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_slackMatrix {d l k : Type*} [Fintype d]
    {c : l → EuclideanSpace ℝ d} {b : l → ℝ} {v : k → EuclideanSpace ℝ d}
    (hv : ∀ j i, inner ℝ (c i) (v j) ≤ b i) : IsEntrywiseNonneg (slackMatrix c b v) :=
  fun i j ↦ sub_nonneg.mpr (hv j i)

/-- **Gouveia–Parrilo–Thomas PSD-lift theorem**: if a nontrivial finite-vertex polytope
`P = {x | ∀ i, inner ℝ (c i) x ≤ b i} = convexHull ℝ (Set.range v)` has a slack matrix admitting an
`r`-dimensional PSD factorization, then `P` admits an explicit `r`-dimensional PSD-lift
`P = π '' (psdCone (Fin r) ∩ ℒ)`. -/
theorem hasPSDLift_of_hasPSDFactorization_slackMatrix {d l k : Type*}
    [Fintype d] [Finite l] [Finite k]
    {P : Set (EuclideanSpace ℝ d)}
    {c : l → EuclideanSpace ℝ d} {b : l → ℝ} {v : k → EuclideanSpace ℝ d}
    (hH : P = {x | ∀ i, inner ℝ (c i) x ≤ b i})
    (hV : P = convexHull ℝ (Set.range v))
    (hP : P.Nontrivial) {r : ℕ}
    (hS : HasPSDFactorization (slackMatrix c b v) r) :
    HasPSDLift P r := by
  let _ : Fintype l := Fintype.ofFinite l; let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨F⟩ := hS
  let R : ℝ := ∑ j : k, ‖v j‖
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hP_norm : ∀ x ∈ P, ‖x‖ ≤ R := by
    have hsub : P ⊆ Metric.closedBall 0 R := by
      rw [hV]; refine convexHull_min ?_ (convex_closedBall 0 R)
      rintro _ ⟨j, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
      exact Finset.single_le_sum (fun j' _ ↦ norm_nonneg (v j')) (Finset.mem_univ j)
    intro x hx; simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx
  let C : EuclideanSpace ℝ d →ₗ[ℝ] EuclideanSpace ℝ l :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ inner ℝ (c i) x
      map_add' := fun x₁ x₂ ↦ by ext i; simp [inner_add_right]
      map_smul' := fun t x ↦ by ext i; simp [inner_smul_right] }
  have hC_inj : Function.Injective C := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu; by_contra hu0
    obtain ⟨x₀, hx₀⟩ := hP.nonempty
    have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let t : ℝ := (R + ‖x₀‖ + 1) / ‖u‖
    have hmem : x₀ + t • u ∈ P := by
      rw [hH]; intro i
      have hCu : inner ℝ (c i) u = 0 := congrArg (fun w ↦ w.ofLp i) hu
      have hx₀_set := hx₀; rw [hH] at hx₀_set
      rw [inner_add_right, inner_smul_right, hCu, mul_zero, add_zero]
      exact hx₀_set i
    have hbd : ‖x₀ + t • u‖ ≤ R := hP_norm _ hmem
    have htu : ‖t • u‖ = R + ‖x₀‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hnorm_u.ne']
    have h1 := norm_sub_le (x₀ + t • u) x₀
    rw [add_sub_cancel_left] at h1; linarith
  obtain ⟨L, hLC⟩ := C.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hC_inj)
  let bLp : EuclideanSpace ℝ l := WithLp.toLp 2 b
  have hb_not_mem : bLp ∉ LinearMap.range C := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hxP, hxz⟩ := hP.exists_ne z
    let u : EuclideanSpace ℝ d := x - z
    have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
    let t : ℝ := (R + ‖z‖ + 1) / ‖u‖
    have ht_nonneg : 0 ≤ t := by positivity
    have hmem : z + t • u ∈ P := by
      rw [hH]; intro i
      have hzi : inner ℝ (c i) z = b i := congrArg (fun w ↦ w.ofLp i) hz
      have hx_set := hxP; rw [hH] at hx_set
      have hxi : inner ℝ (c i) x ≤ b i := hx_set i
      have hui : inner ℝ (c i) u ≤ 0 := by dsimp only [u]; rw [inner_sub_right, hzi]; linarith
      rw [inner_add_right, inner_smul_right, hzi]; nlinarith
    have hbd : ‖z + t • u‖ ≤ R := hP_norm _ hmem
    have htu : ‖t • u‖ = R + ‖z‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht_nonneg, div_mul_cancel₀ _ hnorm_u.ne']
    have h1 := norm_sub_le (z + t • u) z
    rw [add_sub_cancel_left] at h1; linarith
  let K : Submodule ℝ (EuclideanSpace ℝ l) := LinearMap.range C
  obtain ⟨p, hpK, hw_orth⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := K) bLp
  let w : EuclideanSpace ℝ l := bLp - p
  have hw_ne : w ≠ 0 := fun hw0 ↦ hb_not_mem (sub_eq_zero.mp hw0 ▸ hpK)
  have hβ_pos : 0 < inner ℝ w bLp := by
    have hb_split : bLp = p + w := by simp [w]
    rw [hb_split, inner_add_right]
    have horth0 : inner ℝ w p = 0 := (Submodule.mem_orthogonal' K w).mp hw_orth p hpK
    rw [horth0, zero_add, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  let 𝒜 : Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] EuclideanSpace ℝ l := traceMeasurementMap F.A
  let ℓ : Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] ℝ :=
    { toFun := fun Y ↦ (inner ℝ w bLp)⁻¹ * inner ℝ w (𝒜 Y)
      map_add' := fun Y₁ Y₂ ↦ by rw [map_add, inner_add_right, mul_add]
      map_smul' := fun s Y ↦ by
        rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
  have hℓ_eq_one : ∀ (x : EuclideanSpace ℝ d) (Y : Matrix.SymmFrobenius (Fin r)),
      𝒜 Y = bLp - C x → ℓ Y = 1 := fun x Y hY ↦ by
    have hwCx : inner ℝ w (C x) = 0 := (Submodule.mem_orthogonal' K w).mp hw_orth (C x) ⟨x, rfl⟩
    change (inner ℝ w bLp)⁻¹ * inner ℝ w (𝒜 Y) = 1
    rw [hY, inner_sub_right, hwCx, sub_zero, inv_mul_cancel₀ hβ_pos.ne']
  let ℒ : AffineSubspace ℝ (Matrix.SymmFrobenius (Fin r)) :=
    AffineSubspace.comap 𝒜.toAffineMap (AffineSubspace.mk' bLp K)
  let π : Matrix.SymmFrobenius (Fin r) →ₗ[ℝ] EuclideanSpace ℝ d :=
    LinearMap.smulRight ℓ (L bLp) - L.comp 𝒜
  refine ⟨ℒ, π, Set.Subset.antisymm ?_ ?_⟩
  · have hconv_lift : P ⊆ {x | ∃ Y ∈ ProperCone.psdCone (Fin r), 𝒜 Y = bLp - C x} := by
      rw [hV]; refine convexHull_min ?_ ?_
      · rintro _ ⟨j, rfl⟩
        let Bj : Matrix.SymmFrobenius (Fin r) := Matrix.SymmFrobenius.ofIsSymm (F.B j)
          (Matrix.isHermitian_iff_isSymm.mp (F.posSemidef_B j).isHermitian)
        exact ⟨Bj, ProperCone.mem_psdCone_iff.mpr (F.posSemidef_B j),
          by ext i; exact F.trace_mul_eq i j⟩
      · rintro x₁ ⟨Y₁, hY₁, hAY₁⟩ x₂ ⟨Y₂, hY₂, hAY₂⟩ a₁ a₂ ha₁ ha₂ ha₁₂
        refine ⟨a₁ • Y₁ + a₂ • Y₂, (ProperCone.psdCone (Fin r)).convex hY₁ hY₂ ha₁ ha₂ ha₁₂, ?_⟩
        rw [map_add, map_smul, map_smul, hAY₁, hAY₂, map_add, map_smul, map_smul]; ext i
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination bLp.ofLp i * ha₁₂
    intro x hx; obtain ⟨Y, hY_psd, hAY⟩ := hconv_lift hx
    have hY_aff : Y ∈ (ℒ : Set (Matrix.SymmFrobenius (Fin r))) := by
      change 𝒜 Y ∈ AffineSubspace.mk' bLp K
      rw [AffineSubspace.mem_mk', vsub_eq_sub, hAY, sub_sub_cancel_left]; exact ⟨-x, map_neg C x⟩
    refine ⟨Y, ⟨hY_psd, hY_aff⟩, ?_⟩
    have hLx : L (C x) = x := LinearMap.congr_fun hLC x
    simp only [π, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
      hℓ_eq_one x Y hAY, one_smul, hAY, map_sub, hLx, sub_sub_cancel]
  · rintro _ ⟨Y, ⟨hY_psd, hY_aff⟩, rfl⟩
    change 𝒜 Y ∈ AffineSubspace.mk' bLp K at hY_aff
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hY_aff
    obtain ⟨u, hu_eq⟩ := hY_aff
    let x : EuclideanSpace ℝ d := -u
    have hAY : 𝒜 Y = bLp - C x := by dsimp only [x]; rw [map_neg, hu_eq]; abel
    have hx_mem : x ∈ P := by
      rw [hH]; intro i
      have hi := congrArg (fun z ↦ z.ofLp i) hAY
      simp only [𝒜, traceMeasurementMap_apply, bLp, C, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_sub, Pi.sub_apply] at hi
      have htr_nonneg : 0 ≤ (F.A i * Y.toMatrix).trace :=
        (F.posSemidef_A i).trace_mul_nonneg (ProperCone.mem_psdCone_iff.mp hY_psd)
      linarith
    have hLx : L (C x) = x := LinearMap.congr_fun hLC x
    have hπY : π Y = x := by
      simp only [π, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
        hℓ_eq_one x Y hAY, one_smul, hAY, map_sub, hLx, sub_sub_cancel]
    rwa [hπY]

/-- A `(k, r)`-block-diagonal positive semidefinite factorization of `X : Matrix m n ℝ` into `k`
diagonal blocks of size `r × r` (`A_i, B_j ∈ (𝕊₊^r)^k`). -/
@[ext] structure BlockDiagPSDFactorization {m n : Type*} (X : Matrix m n ℝ) (r k : ℕ) where
  /-- Row families of `k` blocks of `r × r` real matrices. -/
  A : m → Fin k → Matrix (Fin r) (Fin r) ℝ
  /-- Column families of `k` blocks of `r × r` real matrices. -/
  B : n → Fin k → Matrix (Fin r) (Fin r) ℝ
  /-- Positive semidefiniteness of every block `A i b`. -/
  posSemidef_A : ∀ i b, (A i b).PosSemidef
  /-- Positive semidefiniteness of every block `B j b`. -/
  posSemidef_B : ∀ j b, (B j b).PosSemidef
  /-- Block-summed trace identity `∑ b, (A i b * B j b).trace = X i j`. -/
  sum_trace_mul_eq : ∀ i j, ∑ b : Fin k, (A i b * B j b).trace = X i j

/-- Existence of a `k`-block `r × r` block-diagonal PSD factorization of `X`. -/
def HasBlockDiagPSDFactorization {m n : Type*} (X : Matrix m n ℝ) (r k : ℕ) : Prop :=
  Nonempty (BlockDiagPSDFactorization X r k)

/-- Definitional equality for `HasBlockDiagPSDFactorization`. -/
lemma hasBlockDiagPSDFactorization_def {m n : Type*} (X : Matrix m n ℝ) (r k : ℕ) :
    HasBlockDiagPSDFactorization X r k = Nonempty (BlockDiagPSDFactorization X r k) := rfl

/-- Explicit existential characterization of `HasBlockDiagPSDFactorization X r k`. -/
theorem hasBlockDiagPSDFactorization_iff {m n : Type*} {X : Matrix m n ℝ} {r k : ℕ} :
    HasBlockDiagPSDFactorization X r k ↔
      ∃ (A : m → Fin k → Matrix (Fin r) (Fin r) ℝ) (B : n → Fin k → Matrix (Fin r) (Fin r) ℝ),
        (∀ i b, (A i b).PosSemidef) ∧ (∀ j b, (B j b).PosSemidef) ∧
          ∀ i j, ∑ b : Fin k, (A i b * B j b).trace = X i j :=
  ⟨fun ⟨F⟩ ↦ ⟨F.A, F.B, F.posSemidef_A, F.posSemidef_B, F.sum_trace_mul_eq⟩,
    fun ⟨A, B, hA, hB, htr⟩ ↦ ⟨⟨A, B, hA, hB, htr⟩⟩⟩

private lemma posSemidef_blockDiagonal_iff {r k : ℕ} {M : Fin k → Matrix (Fin r) (Fin r) ℝ} :
    (Matrix.blockDiagonal M).PosSemidef ↔ ∀ b : Fin k, (M b).PosSemidef := by
  refine ⟨fun h b ↦ ?_, fun h ↦ ?_⟩
  · convert h.submatrix (fun p : Fin r ↦ (p, b)) using 1; ext p q; simp [Matrix.blockDiagonal_apply]
  · have hH : (Matrix.blockDiagonal M).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
      congr 1; ext b p q; exact congrFun (congrFun (h b).isHermitian p) q
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
    have hsplit : star x ⬝ᵥ (Matrix.blockDiagonal M *ᵥ x) =
        ∑ b : Fin k, star (fun p ↦ x (p, b)) ⬝ᵥ (M b *ᵥ fun p ↦ x (p, b)) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type_right,
        Matrix.blockDiagonal_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb'.symm]
      · intro hb_abs; exact (hb_abs (Finset.mem_univ b)).elim
    rw [hsplit]; exact Finset.sum_nonneg fun b _ ↦ (h b).dotProduct_mulVec_nonneg _

/-- Equivalence between `HasBlockDiagPSDFactorization X r k` and PSD factorizations built from
`Matrix.blockDiagonal` on `Fin r × Fin k`. -/
theorem hasBlockDiagPSDFactorization_iff_blockDiagonal {m n : Type*}
    {X : Matrix m n ℝ} {r k : ℕ} :
    HasBlockDiagPSDFactorization X r k ↔
      ∃ (A : m → Fin k → Matrix (Fin r) (Fin r) ℝ) (B : n → Fin k → Matrix (Fin r) (Fin r) ℝ),
        (∀ i, (Matrix.blockDiagonal (A i)).PosSemidef) ∧
        (∀ j, (Matrix.blockDiagonal (B j)).PosSemidef) ∧
        ∀ i j, (Matrix.blockDiagonal (A i) * Matrix.blockDiagonal (B j)).trace = X i j := by
  rw [hasBlockDiagPSDFactorization_iff]; refine exists_congr fun A ↦ exists_congr fun B ↦ ?_
  simp only [posSemidef_blockDiagonal_iff, ← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal]

/-- Every `(r, k)`-block-diagonal PSD factorization embeds into a dense `(r * k)`-dimensional PSD
factorization. -/
theorem HasBlockDiagPSDFactorization.hasPSDFactorization {m n : Type*}
    {X : Matrix m n ℝ} {r k : ℕ} (h : HasBlockDiagPSDFactorization X r k) :
    HasPSDFactorization X (r * k) := by
  rw [hasBlockDiagPSDFactorization_iff_blockDiagonal] at h
  obtain ⟨A, B, hA, hB, htr⟩ := h
  let e : Fin (r * k) ≃ Fin r × Fin k := finProdFinEquiv.symm
  refine ⟨⟨fun i ↦ (Matrix.blockDiagonal (A i)).submatrix e e,
    fun j ↦ (Matrix.blockDiagonal (B j)).submatrix e e,
    fun i ↦ (Matrix.posSemidef_submatrix_equiv e).mpr (hA i),
    fun j ↦ (Matrix.posSemidef_submatrix_equiv e).mpr (hB j), fun i j ↦ ?_⟩⟩
  let MA := Matrix.blockDiagonal (A i); let MB := Matrix.blockDiagonal (B j)
  have hmul : MA.submatrix e e * MB.submatrix e e = (MA * MB).submatrix e e := by
    ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact e.sum_comp (fun s ↦ MA (e p) s * MB s (e q))
  have htr_sub : ((MA * MB).submatrix e e).trace = (MA * MB).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact e.sum_comp (fun s ↦ (MA * MB) s s)
  rw [hmul, htr_sub, htr i j]

/-- A `1 × 1`-block-diagonal PSD factorization of `k` blocks is equivalent to a `k`-dimensional
NMF. -/
theorem hasBlockDiagPSDFactorization_one_iff_hasNMFFactorization {m n : Type*}
    {X : Matrix m n ℝ} {k : ℕ} :
    HasBlockDiagPSDFactorization X 1 k ↔ HasNMFFactorization X k := by
  refine ⟨fun ⟨F⟩ ↦ ?_, fun ⟨F⟩ ↦ ?_⟩
  · refine ⟨⟨fun i ↦ WithLp.toLp 2 fun b ↦ F.A i b 0 0,
      fun j ↦ WithLp.toLp 2 fun b ↦ F.B j b 0 0,
      fun i b ↦ (F.posSemidef_A i b).diag_nonneg,
      fun j b ↦ (F.posSemidef_B j b).diag_nonneg, fun i j ↦ ?_⟩⟩
    rw [← F.sum_trace_mul_eq i j, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.trace, Matrix.mul_apply, mul_comm]
  · refine ⟨⟨fun i b ↦ Matrix.diagonal (fun _ : Fin 1 ↦ (F.a i).ofLp b),
      fun j b ↦ Matrix.diagonal (fun _ : Fin 1 ↦ (F.b j).ofLp b),
      fun i b ↦ Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ F.nonneg_a i b,
      fun j b ↦ Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ F.nonneg_b j b, fun i j ↦ ?_⟩⟩
    rw [← F.inner_eq i j, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun b _ ↦ by
      simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, mul_comm]

/-- The `r`-block-diagonal PSD-rank of `X : Matrix m n ℝ`, defined as the smallest number of blocks
`k : ℕ` for which `X` admits an `(r, k)`-block-diagonal PSD factorization. -/
noncomputable def blockDiagPSDRank {m n : Type*} (X : Matrix m n ℝ) (r : ℕ) : ℕ :=
  sInf {k : ℕ | HasBlockDiagPSDFactorization X r k}

/-- Definitional formula for `blockDiagPSDRank`. -/
lemma blockDiagPSDRank_def {m n : Type*} (X : Matrix m n ℝ) (r : ℕ) :
    blockDiagPSDRank X r = sInf {k : ℕ | HasBlockDiagPSDFactorization X r k} := rfl

/-- Any block count `k` witnessing `HasBlockDiagPSDFactorization X r k` upper-bounds
`blockDiagPSDRank X r`. -/
theorem blockDiagPSDRank_le_of_hasBlockDiagPSDFactorization {m n : Type*}
    {X : Matrix m n ℝ} {r k : ℕ} (h : HasBlockDiagPSDFactorization X r k) :
    blockDiagPSDRank X r ≤ k := Nat.sInf_le h

/-- For `0 < r`, `[Finite n]`, and entrywise nonnegative `X`, `X` admits an
`(r, blockDiagPSDRank X r)`-block-diagonal PSD factorization. -/
theorem hasBlockDiagPSDFactorization_blockDiagPSDRank {m n : Type*} [Finite n]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X) {r : ℕ} (hr : 0 < r) :
    HasBlockDiagPSDFactorization X r (blockDiagPSDRank X r) := by
  let _ : Fintype n := Fintype.ofFinite n
  obtain ⟨F₁⟩ := hasBlockDiagPSDFactorization_one_iff_hasNMFFactorization.mpr
    (hasNMFFactorization_card_right hX)
  have hr_ge : 1 ≤ r := hr
  have hr_card : HasBlockDiagPSDFactorization X r (Fintype.card n) :=
    ⟨⟨fun i b ↦ padFinMatrix hr_ge (F₁.A i b), fun j b ↦ padFinMatrix hr_ge (F₁.B j b),
      fun i b ↦ posSemidef_padFinMatrix hr_ge (F₁.posSemidef_A i b),
      fun j b ↦ posSemidef_padFinMatrix hr_ge (F₁.posSemidef_B j b),
      fun i j ↦ by simp_rw [trace_padFinMatrix_mul, F₁.sum_trace_mul_eq]⟩⟩
  exact Nat.sInf_mem (s := {k : ℕ | HasBlockDiagPSDFactorization X r k}) ⟨Fintype.card n, hr_card⟩

/-- For `0 < r`, `[Finite n]`, and entrywise nonnegative `X`,
`psdRank X ≤ r * blockDiagPSDRank X r`. -/
theorem psdRank_le_mul_blockDiagPSDRank {m n : Type*} [Finite n]
    {X : Matrix m n ℝ} (hX : IsEntrywiseNonneg X) {r : ℕ} (hr : 0 < r) :
    psdRank X ≤ r * blockDiagPSDRank X r :=
  psdRank_le_of_hasPSDFactorization
    (hasBlockDiagPSDFactorization_blockDiagPSDRank hX hr).hasPSDFactorization

/-! ### Euclidean Squared-Distance Matrix Benchmark -/

/-- The Euclidean squared-distance matrix $M_{ij} = (v_i - v_j)^2$ associated with `v : n → ℝ`. -/
def sqDistMatrix {n : Type*} (v : n → ℝ) : Matrix n n ℝ := Matrix.of fun i j ↦ (v i - v j) ^ 2

/-- Definitional formula for `sqDistMatrix`. -/
lemma sqDistMatrix_def {n : Type*} (v : n → ℝ) :
    sqDistMatrix v = Matrix.of fun i j ↦ (v i - v j) ^ 2 := rfl

/-- Entry `(i, j)` of `sqDistMatrix v` equals `(v i - v j) ^ 2`. -/
@[simp, grind =] lemma sqDistMatrix_apply {n : Type*} (v : n → ℝ) (i j : n) :
    sqDistMatrix v i j = (v i - v j) ^ 2 := rfl

/-- Every squared-distance matrix is entrywise nonnegative. -/
theorem isEntrywiseNonneg_sqDistMatrix {n : Type*} (v : n → ℝ) :
    IsEntrywiseNonneg (sqDistMatrix v) := fun _ _ ↦ sq_nonneg _

/-- Every squared-distance matrix is symmetric. -/
theorem isSymm_sqDistMatrix {n : Type*} (v : n → ℝ) : (sqDistMatrix v).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, sqDistMatrix_apply]; ring

/-- Explicit `2`-dimensional rank-one PSD factorization of `sqDistMatrix v` with
`A i = vecMulVec ![1, v i] ![1, v i]` and `B j = vecMulVec ![-v j, 1] ![-v j, 1]`. -/
def sqDistPSDFactorization {n : Type*} (v : n → ℝ) : PSDFactorization (sqDistMatrix v) 2 where
  A i := Matrix.vecMulVec ![1, v i] ![1, v i]
  B j := Matrix.vecMulVec ![-v j, 1] ![-v j, 1]
  posSemidef_A := by
    intro i; simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star ![1, v i]
  posSemidef_B := by
    intro j; simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star ![-v j, 1]
  trace_mul_eq := by
    intro i j
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sqDistMatrix_apply]
    ring

@[simp, grind =] lemma sqDistPSDFactorization_A {n : Type*} (v : n → ℝ) (i : n) :
    (sqDistPSDFactorization v).A i = Matrix.vecMulVec ![1, v i] ![1, v i] := rfl

@[simp, grind =] lemma sqDistPSDFactorization_B {n : Type*} (v : n → ℝ) (j : n) :
    (sqDistPSDFactorization v).B j = Matrix.vecMulVec ![-v j, 1] ![-v j, 1] := rfl

/-- Every squared-distance matrix admits a `2`-dimensional PSD factorization. -/
theorem hasPSDFactorization_sqDistMatrix_two {n : Type*} (v : n → ℝ) :
    HasPSDFactorization (sqDistMatrix v) 2 := ⟨sqDistPSDFactorization v⟩

/-- The PSD-rank of `sqDistMatrix v` is at most `2` for every `v : n → ℝ`. -/
theorem psdRank_sqDistMatrix_le_two {n : Type*} (v : n → ℝ) : psdRank (sqDistMatrix v) ≤ 2 :=
  psdRank_le_of_hasPSDFactorization (hasPSDFactorization_sqDistMatrix_two v)

/-- Whenever `v : n → ℝ` takes at least two distinct values (`v i ≠ v j`), the PSD-rank of
`sqDistMatrix v` equals `2`. -/
theorem psdRank_sqDistMatrix_eq_two {n : Type*} {v : n → ℝ} {i j : n} (hij : v i ≠ v j) :
    psdRank (sqDistMatrix v) = 2 := by
  have hle : psdRank (sqDistMatrix v) ≤ 2 := psdRank_sqDistMatrix_le_two v
  have hmem : HasPSDFactorization (sqDistMatrix v) (psdRank (sqDistMatrix v)) :=
    Nat.sInf_mem (s := {r : ℕ | HasPSDFactorization (sqDistMatrix v) r})
      ⟨2, hasPSDFactorization_sqDistMatrix_two v⟩
  have hne0 : psdRank (sqDistMatrix v) ≠ 0 := fun h0 ↦ by
    rw [h0, hasPSDFactorization_zero_iff] at hmem
    exact hij (sub_eq_zero.mp (sq_eq_zero_iff.mp (congrFun (congrFun hmem i) j)))
  have hne1 : psdRank (sqDistMatrix v) ≠ 1 := fun h1 ↦ by
    rw [h1] at hmem; obtain ⟨F⟩ := hmem
    have hii : F.A i 0 0 * F.B i 0 0 = 0 := by
      simpa [Matrix.trace, Matrix.mul_apply] using F.trace_mul_eq i i
    have hjj : F.A j 0 0 * F.B j 0 0 = 0 := by
      simpa [Matrix.trace, Matrix.mul_apply] using F.trace_mul_eq j j
    have hij_tr : F.A i 0 0 * F.B j 0 0 = (v i - v j) ^ 2 := by
      simpa [Matrix.trace, Matrix.mul_apply] using F.trace_mul_eq i j
    have hji_tr : F.A j 0 0 * F.B i 0 0 = (v j - v i) ^ 2 := by
      simpa [Matrix.trace, Matrix.mul_apply] using F.trace_mul_eq j i
    have hprod : (v i - v j) ^ 2 * (v j - v i) ^ 2 = 0 := calc
      (v i - v j) ^ 2 * (v j - v i) ^ 2 =
          (F.A i 0 0 * F.B j 0 0) * (F.A j 0 0 * F.B i 0 0) := by rw [← hij_tr, ← hji_tr]
      _ = (F.A i 0 0 * F.B i 0 0) * (F.A j 0 0 * F.B j 0 0) := by ring
      _ = 0 := by rw [hii, hjj, mul_zero]
    have hpos : 0 < (v i - v j) ^ 2 * (v j - v i) ^ 2 :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hij))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hij.symm))
    exact hpos.ne' hprod
  omega

/-- Exact PSD-rank evaluation `psdRank (sqDistMatrix ![0, 1, 2]) = 2` on `Fin 3`. -/
theorem psdRank_sqDistMatrix_fin_three :
    psdRank (sqDistMatrix (![0, 1, 2] : Fin 3 → ℝ)) = 2 :=
  psdRank_sqDistMatrix_eq_two (i := 0) (j := 1) (by norm_num)

/-- Exact NMF-rank evaluation `nmfRank (sqDistMatrix ![0, 1, 2]) = 3` on `Fin 3`, witnessing strict
separation `psdRank < nmfRank` between positive semidefinite and nonnegative matrix
factorizations. -/
theorem nmfRank_sqDistMatrix_fin_three :
    nmfRank (sqDistMatrix (![0, 1, 2] : Fin 3 → ℝ)) = 3 := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := sqDistMatrix (![0, 1, 2] : Fin 3 → ℝ)
  have hle : nmfRank M ≤ 3 :=
    nmfRank_le_of_hasNMFFactorization
      (hasNMFFactorization_card_right (isEntrywiseNonneg_sqDistMatrix _))
  have hmem : HasNMFFactorization M (nmfRank M) :=
    hasNMFFactorization_nmfRank (isEntrywiseNonneg_sqDistMatrix _)
  have hdetM : M.det = 8 := by rw [Matrix.det_fin_three]; norm_num [M, sqDistMatrix_apply]
  have hnot_le_two : ¬ nmfRank M ≤ 2 := fun hle2 ↦ by
    obtain ⟨A₀, B₀, _, _, hAB₀⟩ := hasNMFFactorization_iff_exists_matrix_mul.mp hmem
    let e := padFinEquiv hle2
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i k ↦ Sum.elim (A₀ i) 0 (e k)
    let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun k j ↦ Sum.elim (fun s ↦ B₀ s j) 0 (e k)
    have hAB : A * B = M := by
      ext i j; rw [Matrix.mul_apply, ← hAB₀, Matrix.mul_apply]; simp only [A, B, Matrix.of_apply]
      rw [e.sum_comp (fun s ↦ Sum.elim (A₀ i) 0 s * Sum.elim (fun s' ↦ B₀ s' j) 0 s)]
      simp [Fintype.sum_sum_type]
    have hdet0 : (A * B).det = 0 := by
      rw [Matrix.det_fin_three]; simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hAB, hdetM] at hdet0; norm_num at hdet0
  omega

end Papers.arxiv_2106_00293
