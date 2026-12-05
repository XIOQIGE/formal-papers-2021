module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiwei Xu, Yingzhou Lee, "New discovery of
   a conversion of generalized singular values", arXiv:2106.04367 (v1),
   https://arxiv.org/abs/2106.04367. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TraceInverse
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Grassmann and Real Matrix Pairs, Generalized Singular Values, GSVD, and Stacked SVD

This module defines the foundational objects for Weiwei Xu and Yingzhou Lee, *New discovery of a
conversion of generalized singular values* (`arXiv:2106.04367v1`), using canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (including `Matrix.IsHermitian.invSqrt` from
`PaperLib.LinearAlgebra.Matrix.TraceInverse` for Hermitian positive-definite inverse square
roots).

## Main declarations

* `Papers.arxiv_2106_04367.IsFullColumnRankPair`,
  `Papers.arxiv_2106_04367.IsGrassmanMatrixPair`,
  `Papers.arxiv_2106_04367.IsRealMatrixPair`: Definition 2.1 (`template.tex:27-28`), together
  with Gram matrix characterizations via `(Aᴴ * A + Bᴴ * B).PosDef` and
  `IsUnit (Aᴴ * A + Bᴴ * B)`.
* `Papers.arxiv_2106_04367.generalizedEigenvalueSet`,
  `Papers.arxiv_2106_04367.unnormalizedGSVSet`, `Papers.arxiv_2106_04367.normalizedGSVSet`,
  `Papers.arxiv_2106_04367.gsvSigmaA`, `Papers.arxiv_2106_04367.gsvSigmaB`,
  `Papers.arxiv_2106_04367.gsvAlpha`, `Papers.arxiv_2106_04367.gsvBeta`,
  `Papers.arxiv_2106_04367.gsvPair`: Definition 2.2 (`template.tex:29-38`) and indexed
  unit-normalized generalized singular values.
* `Papers.arxiv_2106_04367.GSVD`: generalized singular value decomposition
  `A = U * Σ_A * R`, `B = V * Σ_B * R` (`template.tex:75-83`).
* `Papers.arxiv_2106_04367.StackedSVD`, `Papers.arxiv_2106_04367.StackedSVD.L₁`,
  `Papers.arxiv_2106_04367.StackedSVD.L₂`, `Papers.arxiv_2106_04367.StackedSVD.L₁₁`,
  `Papers.arxiv_2106_04367.StackedSVD.L₂₁`, `Papers.arxiv_2106_04367.StackedSVD.gamma`,
  `Papers.arxiv_2106_04367.StackedSVD.theta`: Equation (1) (``, `template.tex:45-64`).

## Formalization Notes

In Definition 2.2 (`template.tex:37`), the displayed set-builder formula for `\sigma\{A,B\}` omits
the unit-normalization constraint `\alpha^2 + \beta^2 = 1` used in Theorem 3.1
(`template.tex:67`) and stated in Remark 3.1 (`template.tex:116`). Both `unnormalizedGSVSet`
(literal `template.tex:37`) and `normalizedGSVSet` (with `\alpha^2 + \beta^2 = 1`) are defined
here; see `README.md#formalization-notes`.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2106_04367

/-! ### 1. Full-Column-Rank, Grassmann, and Real Matrix Pairs (Definition 2.1) -/

section MatrixPairs

/-- A pair of matrices `A : Matrix (Fin m) (Fin n) 𝕜` and `B : Matrix (Fin p) (Fin n) 𝕜` over a
field `𝕜` has full column rank `n` when the vertically stacked matrix `fromRows A B` satisfies
`(fromRows A B).rank = n`. -/
def IsFullColumnRankPair {𝕜 : Type*} [Field 𝕜] {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜) : Prop :=
  (Matrix.fromRows A B).rank = n

/-- Definitional expansion of `IsFullColumnRankPair`. -/
theorem isFullColumnRankPair_def {𝕜 : Type*} [Field 𝕜] {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜) :
    IsFullColumnRankPair A B ↔ (Matrix.fromRows A B).rank = n :=
  Iff.rfl

/-- Equivalence characterizing `IsFullColumnRankPair`. -/
@[simp]
theorem isFullColumnRankPair_iff {𝕜 : Type*} [Field 𝕜] {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜) :
    IsFullColumnRankPair A B ↔ (Matrix.fromRows A B).rank = n :=
  Iff.rfl

/-- An `(m, p, n)`-Grassmann matrix pair (GMP): complex matrices `A : Matrix (Fin m) (Fin n) ℂ`
and `B : Matrix (Fin p) (Fin n) ℂ` whose vertical stack `(Aᴴ, Bᴴ)ᴴ = fromRows A B` has rank `n`
(Definition 2.1, `template.tex:27-28`). -/
def IsGrassmanMatrixPair {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin n) ℂ) : Prop :=
  IsFullColumnRankPair A B

/-- Definitional expansion of `IsGrassmanMatrixPair`. -/
theorem isGrassmanMatrixPair_def {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin n) ℂ) :
    IsGrassmanMatrixPair A B ↔ (Matrix.fromRows A B).rank = n :=
  Iff.rfl

/-- Equivalence characterizing `IsGrassmanMatrixPair`. -/
@[simp]
theorem isGrassmanMatrixPair_iff {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin n) ℂ) :
    IsGrassmanMatrixPair A B ↔ (Matrix.fromRows A B).rank = n :=
  Iff.rfl

/-- An `(m, p, n)`-real matrix pair (RMP): real matrices `A : Matrix (Fin m) (Fin n) ℝ` and
`B : Matrix (Fin p) (Fin n) ℝ` whose vertical stack `(Aᵀ, Bᵀ)ᵀ = fromRows A B` has rank `n`
(Definition 2.1, `template.tex:28`). -/
def IsRealMatrixPair {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  IsFullColumnRankPair A B

/-- Definitional expansion of `IsRealMatrixPair`. -/
theorem isRealMatrixPair_def {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    IsRealMatrixPair A B ↔ (Matrix.fromRows A B).rank = n :=
  Iff.rfl

/-- Equivalence characterizing `IsRealMatrixPair`. -/
@[simp]
theorem isRealMatrixPair_iff {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    IsRealMatrixPair A B ↔ (Matrix.fromRows A B).rank = n :=
  Iff.rfl

/-- Any full-column-rank pair `(A, B)` of sizes `m × n` and `p × n` satisfies `n ≤ m + p`. -/
theorem IsFullColumnRankPair.le_add_rows {𝕜 : Type*} [Field 𝕜] {m p n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) : n ≤ m + p := by
  have hle := (Matrix.fromRows A B).rank_le_card_height
  simp only [Fintype.card_sum, Fintype.card_fin] at hle
  rwa [← hAB]

/-- For an `RCLike` scalar field `𝕜`, the Gram sum `Aᴴ * A + Bᴴ * B` is positive semidefinite. -/
theorem posSemidef_conjTranspose_mul_add {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜) :
    (Aᴴ * A + Bᴴ * B).PosSemidef := by
  have hgram : (Matrix.fromRows A B)ᴴ * Matrix.fromRows A B = Aᴴ * A + Bᴴ * B := by
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  rw [← hgram]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- For an `RCLike` scalar field `𝕜`, `IsFullColumnRankPair A B` holds if and only if
`Aᴴ * A + Bᴴ * B` is positive definite. -/
theorem isFullColumnRankPair_iff_posDef_conjTranspose_mul_add {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜) :
    IsFullColumnRankPair A B ↔ (Aᴴ * A + Bᴴ * B).PosDef := by
  let M : Matrix (Fin m ⊕ Fin p) (Fin n) 𝕜 := Matrix.fromRows A B
  have hgram : Mᴴ * M = Aᴴ * A + Bᴴ * B := by
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  rw [isFullColumnRankPair_def, ← hgram]
  have hrank_iff_inj : M.rank = n ↔ Function.Injective M.mulVecLin := by
    have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at hnull
    change M.rank + Module.finrank 𝕜 (LinearMap.ker M.mulVecLin) = n at hnull
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    omega
  rw [hrank_iff_inj, Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro hinj
    refine ⟨(Matrix.posSemidef_conjTranspose_mul_self M).isHermitian, fun x hx ↦ ?_⟩
    have hMx : M *ᵥ x ≠ 0 :=
      fun h ↦ hx (hinj (by change M *ᵥ x = M *ᵥ 0; rw [h, Matrix.mulVec_zero]))
    have hnonneg := (Matrix.posSemidef_conjTranspose_mul_self M).dotProduct_mulVec_nonneg x
    have hne : star x ⬝ᵥ (Mᴴ * M) *ᵥ x ≠ 0 := by
      intro hzero
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star] at hzero
      exact hMx ((dotProduct_star_self_eq_zero (v := M *ᵥ x)).mp hzero)
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  · intro hpos x y hxy
    have hsub : M *ᵥ (x - y) = 0 := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_sub] at hxy ⊢
      exact sub_eq_zero.mpr hxy
    by_contra hne
    have hlt := hpos.2 (sub_ne_zero.mpr hne)
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      hsub, dotProduct_zero] at hlt
    exact lt_irrefl _ hlt

/-- Extract `(Aᴴ * A + Bᴴ * B).PosDef` from `IsFullColumnRankPair A B`. -/
theorem IsFullColumnRankPair.posDef_conjTranspose_mul_add {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) : (Aᴴ * A + Bᴴ * B).PosDef :=
  (isFullColumnRankPair_iff_posDef_conjTranspose_mul_add A B).mp hAB

/-- For an `RCLike` scalar field `𝕜`, `IsFullColumnRankPair A B` holds if and only if
`Aᴴ * A + Bᴴ * B` is invertible (`IsUnit`). -/
theorem isFullColumnRankPair_iff_isUnit_conjTranspose_mul_add {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜) :
    IsFullColumnRankPair A B ↔ IsUnit (Aᴴ * A + Bᴴ * B) := by
  rw [isFullColumnRankPair_iff_posDef_conjTranspose_mul_add,
    (posSemidef_conjTranspose_mul_add A B).posDef_iff_isUnit]

end MatrixPairs

/-! ### 2. Generalized Eigenvalues and Generalized Singular Values (Definition 2.2) -/

section GeneralizedSingularValues

variable {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}

/-- The generalized eigenvalue set `\lambda(M, N)` of a square matrix pencil `(M, N)`:
`{(\lambda, \mu) \neq (0, 0) \mid \det(\mu M - \lambda N) = 0}` (`template.tex:33`). -/
def generalizedEigenvalueSet (M N : Matrix (Fin n) (Fin n) 𝕜) : Set (𝕜 × 𝕜) :=
  {q | q ≠ (0, 0) ∧ Matrix.det (q.2 • M - q.1 • N) = 0}

/-- Definitional expansion of `generalizedEigenvalueSet`. -/
theorem mem_generalizedEigenvalueSet_def (M N : Matrix (Fin n) (Fin n) 𝕜) (q : 𝕜 × 𝕜) :
    q ∈ generalizedEigenvalueSet M N ↔ q ≠ (0, 0) ∧ Matrix.det (q.2 • M - q.1 • N) = 0 :=
  Iff.rfl

/-- Characterization of `generalizedEigenvalueSet` membership. -/
@[simp]
theorem mem_generalizedEigenvalueSet_iff (M N : Matrix (Fin n) (Fin n) 𝕜) (q : 𝕜 × 𝕜) :
    q ∈ generalizedEigenvalueSet M N ↔ q ≠ (0, 0) ∧ Matrix.det (q.2 • M - q.1 • N) = 0 :=
  Iff.rfl

/-- The homogeneous set of nonnegative nonzero generalized singular value pairs
`{(\alpha, \beta) \neq (0, 0) \mid \det(\beta^2 A^H A - \alpha^2 B^H B) = 0,\; \alpha, \beta \ge 0}`
from Definition 2.2 (`template.tex:37`). -/
def unnormalizedGSVSet (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜) :
    Set (ℝ × ℝ) :=
  {q | q ≠ (0, 0) ∧ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
    Matrix.det ((q.2 ^ 2 : 𝕜) • (Aᴴ * A) - (q.1 ^ 2 : 𝕜) • (Bᴴ * B)) = 0}

/-- Definitional expansion of `unnormalizedGSVSet`. -/
theorem mem_unnormalizedGSVSet_def (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜)
    (q : ℝ × ℝ) :
    q ∈ unnormalizedGSVSet A B ↔
      q ≠ (0, 0) ∧ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
        Matrix.det ((q.2 ^ 2 : 𝕜) • (Aᴴ * A) - (q.1 ^ 2 : 𝕜) • (Bᴴ * B)) = 0 :=
  Iff.rfl

/-- Characterization of `unnormalizedGSVSet` membership. -/
@[simp]
theorem mem_unnormalizedGSVSet_iff (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜)
    (q : ℝ × ℝ) :
    q ∈ unnormalizedGSVSet A B ↔
      q ≠ (0, 0) ∧ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
        Matrix.det ((q.2 ^ 2 : 𝕜) • (Aᴴ * A) - (q.1 ^ 2 : 𝕜) • (Bᴴ * B)) = 0 :=
  Iff.rfl

/-- The unit-normalized set of generalized singular value pairs satisfying `\alpha^2 + \beta^2 = 1`
(Definition 2.2 together with Remark 3.1, `template.tex:37, 116`). -/
def normalizedGSVSet (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜) :
    Set (ℝ × ℝ) :=
  {q ∈ unnormalizedGSVSet A B | q.1 ^ 2 + q.2 ^ 2 = 1}

/-- Definitional expansion of `normalizedGSVSet`. -/
theorem mem_normalizedGSVSet_def (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜)
    (q : ℝ × ℝ) :
    q ∈ normalizedGSVSet A B ↔ q ∈ unnormalizedGSVSet A B ∧ q.1 ^ 2 + q.2 ^ 2 = 1 :=
  Iff.rfl

/-- Characterization of `normalizedGSVSet` membership. -/
@[simp]
theorem mem_normalizedGSVSet_iff (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜)
    (q : ℝ × ℝ) :
    q ∈ normalizedGSVSet A B ↔
      0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 = 1 ∧
        Matrix.det ((q.2 ^ 2 : 𝕜) • (Aᴴ * A) - (q.1 ^ 2 : 𝕜) • (Bᴴ * B)) = 0 := by
  simp only [normalizedGSVSet, mem_unnormalizedGSVSet_iff]
  refine ⟨fun ⟨⟨_, h1, h2, hdet⟩, hnorm⟩ ↦ ⟨h1, h2, hnorm, hdet⟩, ?_⟩
  rintro ⟨h1, h2, hnorm, hdet⟩
  refine ⟨⟨?_, h1, h2, hdet⟩, hnorm⟩
  intro hzero
  rw [hzero] at hnorm
  norm_num at hnorm

/-- Rectangular GSVD diagonal factor `\Sigma_A : Matrix (Fin m) (Fin n) 𝕜` with entries
`\alpha_j` along the leading main diagonal `i = j`. -/
def gsvSigmaA (m n : ℕ) (α : Fin n → ℝ) : Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ if i.1 = j.1 then (α j : 𝕜) else 0

/-- Definitional expansion of `gsvSigmaA`. -/
theorem gsvSigmaA_def (m n : ℕ) (α : Fin n → ℝ) :
    gsvSigmaA (𝕜 := 𝕜) m n α = Matrix.of fun i j ↦ if i.1 = j.1 then (α j : 𝕜) else 0 := by
  rfl

/-- Entry formula for `gsvSigmaA`. -/
@[simp]
theorem gsvSigmaA_apply (m n : ℕ) (α : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    gsvSigmaA (𝕜 := 𝕜) m n α i j = if i.1 = j.1 then (α j : 𝕜) else 0 := by
  rfl

/-- Rectangular GSVD diagonal factor `\Sigma_B : Matrix (Fin p) (Fin n) 𝕜` with entries
`\beta_j` along the shifted diagonal `i + (n - p) = j`. -/
def gsvSigmaB (p n : ℕ) (β : Fin n → ℝ) : Matrix (Fin p) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ if i.1 + (n - p) = j.1 then (β j : 𝕜) else 0

/-- Definitional expansion of `gsvSigmaB`. -/
theorem gsvSigmaB_def (p n : ℕ) (β : Fin n → ℝ) :
    gsvSigmaB (𝕜 := 𝕜) p n β =
      Matrix.of fun i j ↦ if i.1 + (n - p) = j.1 then (β j : 𝕜) else 0 := by
  rfl

/-- Entry formula for `gsvSigmaB`. -/
@[simp]
theorem gsvSigmaB_apply (p n : ℕ) (β : Fin n → ℝ) (i : Fin p) (j : Fin n) :
    gsvSigmaB (𝕜 := 𝕜) p n β i j = if i.1 + (n - p) = j.1 then (β j : 𝕜) else 0 := by
  rfl

/-- The `i`-th normalized generalized singular value `\alpha_i` (`i : Fin n`, in non-increasing
order `\alpha_0 \ge \alpha_1 \ge \dots \ge \alpha_{n-1} \ge 0`) of a full-column-rank pair
`(A, B)`, defined via the canonical positive-definite inverse square root
`(Aᴴ * A + Bᴴ * B)⁻¹/² = hAB.posDef_conjTranspose_mul_add.1.invSqrt`. Uniqueness with
multiplicity from any GSVD and from the generalized eigenvalue pencil is proved in
`GSVD.lean` and `Properties.lean`. -/
noncomputable def gsvAlpha {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) : ℝ :=
  (Matrix.toEuclideanLin (A * hAB.posDef_conjTranspose_mul_add.1.invSqrt)).singularValues i

/-- Definitional expansion of `gsvAlpha`. -/
theorem gsvAlpha_def {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    gsvAlpha hAB i =
      (Matrix.toEuclideanLin
        (A * hAB.posDef_conjTranspose_mul_add.1.invSqrt)).singularValues i := by
  rfl

/-- The `i`-th normalized generalized singular value `\beta_i` (`i : Fin n`, in non-decreasing
order `0 \le \beta_0 \le \beta_1 \le \dots \le \beta_{n-1}`) of a full-column-rank pair `(A, B)`,
defined as the `(n - 1 - i)`-th singular value of `B * (Aᴴ * A + Bᴴ * B)⁻¹/²`. -/
noncomputable def gsvBeta {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) : ℝ :=
  (Matrix.toEuclideanLin
    (B * hAB.posDef_conjTranspose_mul_add.1.invSqrt)).singularValues (n - 1 - i.1)

/-- Definitional expansion of `gsvBeta`. -/
theorem gsvBeta_def {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    gsvBeta hAB i =
      (Matrix.toEuclideanLin
        (B * hAB.posDef_conjTranspose_mul_add.1.invSqrt)).singularValues (n - 1 - i.1) := by
  rfl

/-- The `i`-th normalized generalized singular value pair `(\alpha_i, \beta_i)` of a
full-column-rank pair `(A, B)`. -/
noncomputable def gsvPair {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) : ℝ × ℝ :=
  (gsvAlpha hAB i, gsvBeta hAB i)

/-- Definitional expansion of `gsvPair`. -/
theorem gsvPair_def {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    gsvPair hAB i = (gsvAlpha hAB i, gsvBeta hAB i) := by
  rfl

/-- First coordinate of `gsvPair`. -/
@[simp]
theorem gsvPair_fst {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    (gsvPair hAB i).1 = gsvAlpha hAB i := by
  rfl

/-- Second coordinate of `gsvPair`. -/
@[simp]
theorem gsvPair_snd {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    (gsvPair hAB i).2 = gsvBeta hAB i := by
  rfl

/-- Nonnegativity of `\alpha_i`. -/
theorem gsvAlpha_nonneg {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    0 ≤ gsvAlpha hAB i :=
  LinearMap.singularValues_nonneg _ i

/-- Nonnegativity of `\beta_i`. -/
theorem gsvBeta_nonneg {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) (i : Fin n) :
    0 ≤ gsvBeta hAB i :=
  LinearMap.singularValues_nonneg _ (n - 1 - i.1)

/-- Non-increasing order of `\alpha_i` (`\alpha_0 \ge \alpha_1 \ge \dots`). -/
theorem gsvAlpha_antitone {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) :
    Antitone (gsvAlpha hAB) :=
  fun _ _ hij ↦ LinearMap.singularValues_antitone _ hij

/-- Non-decreasing order of `\beta_i` (`\beta_0 \le \beta_1 \le \dots`). -/
theorem gsvBeta_monotone {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (hAB : IsFullColumnRankPair A B) :
    Monotone (gsvBeta hAB) :=
  fun _ _ hij ↦ LinearMap.singularValues_antitone _ (Nat.sub_le_sub_left hij (n - 1))

end GeneralizedSingularValues

/-! ### 3. Generalized Singular Value Decomposition (`GSVD`) -/

section GSVDStructure

variable {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}

/-- A generalized singular value decomposition (GSVD) of a matrix pair `(A, B)` as used in the
proof of Theorem 3.1 (`template.tex:74-83`): unitary `U ∈ U(m)`, `V ∈ U(p)`, invertible
`R ∈ GL(n, 𝕜)`, and unit-normalized ordered pairs `(\alpha_i, \beta_i)` satisfying
`A = U * \Sigma_A * R` and `B = V * \Sigma_B * R`. -/
structure GSVD (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜) where
  /-- Left unitary factor `U ∈ U(m)` for `A`. -/
  U : Matrix.unitaryGroup (Fin m) 𝕜
  /-- Left unitary factor `V ∈ U(p)` for `B`. -/
  V : Matrix.unitaryGroup (Fin p) 𝕜
  /-- Common invertible right factor `R ∈ GL(n, 𝕜)`. -/
  R : Matrix (Fin n) (Fin n) 𝕜
  /-- Invertibility of `R`. -/
  R_isUnit : IsUnit R
  /-- Non-increasing generalized singular values `\alpha`. -/
  α : Fin n → ℝ
  /-- Non-decreasing generalized singular values `\beta`. -/
  β : Fin n → ℝ
  /-- Nonnegativity of `\alpha`. -/
  α_nonneg : ∀ i, 0 ≤ α i
  /-- Nonnegativity of `\beta`. -/
  β_nonneg : ∀ i, 0 ≤ β i
  /-- Non-increasing order of `\alpha`. -/
  α_antitone : Antitone α
  /-- Non-decreasing order of `\beta`. -/
  β_monotone : Monotone β
  /-- Pythagorean unit normalization `\alpha_i^2 + \beta_i^2 = 1`. -/
  sq_add_sq : ∀ i, α i ^ 2 + β i ^ 2 = 1
  /-- Zero padding of `\alpha` beyond row count `m` (`template.tex:70`). -/
  α_eq_zero_of_ge : ∀ i : Fin n, m ≤ i.1 → α i = 0
  /-- Leading zero padding of `\beta` when `p < n` (`template.tex:73`). -/
  β_eq_zero_of_lt : ∀ i : Fin n, i.1 < n - p → β i = 0
  /-- Factorization `A = U * \Sigma_A * R`. -/
  A_eq : A = (U : Matrix (Fin m) (Fin m) 𝕜) * gsvSigmaA m n α * R
  /-- Factorization `B = V * \Sigma_B * R`. -/
  B_eq : B = (V : Matrix (Fin p) (Fin p) 𝕜) * gsvSigmaB p n β * R

end GSVDStructure

/-! ### 4. Stacked-Matrix SVD Decomposition (Equation (1), ``) -/

section StackedSVDStructure

variable {𝕜 : Type*} [RCLike 𝕜] {m p n : ℕ}

/-- A singular value decomposition of the vertically stacked matrix `fromRows A B` as in
Equation (1) (``, `template.tex:45-63`):
`fromRows A B = L * [diag(υ); 0] * Kᴴ` where `L ∈ U(m + p)`, `K ∈ U(n)`, and `υ : Fin n → ℝ`
has strictly positive non-increasing singular values `υ_0 ≥ υ_1 ≥ ⋯ ≥ υ_{n-1} > 0`. -/
structure StackedSVD (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜) where
  /-- Column count bound `n ≤ m + p`. -/
  hn_le : n ≤ m + p
  /-- Left unitary factor `L ∈ U(m + p)`. -/
  L : Matrix.unitaryGroup (Fin (m + p)) 𝕜
  /-- Right unitary factor `K ∈ U(n)`. -/
  K : Matrix.unitaryGroup (Fin n) 𝕜
  /-- Strictly positive non-increasing singular values `υ` of `fromRows A B`. -/
  υ : Fin n → ℝ
  /-- Strict positivity of every singular value `υ i`. -/
  υ_pos : ∀ i, 0 < υ i
  /-- Non-increasing ordering of `υ`. -/
  υ_antitone : Antitone υ
  /-- Exact SVD factorization `fromRows A B = L * [diag(υ); 0] * Kᴴ`. -/
  eq_mul :
    Matrix.fromRows A B =
      ((L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜).submatrix
          finSumFinEquiv (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn_le)))) *
        Matrix.fromRows
          (Matrix.diagonal fun i ↦ (υ i : 𝕜))
          (0 : Matrix (Fin (m + p - n)) (Fin n) 𝕜) *
        (K : Matrix (Fin n) (Fin n) 𝕜)ᴴ

/-- The `n × m` matrix `L₁` whose conjugate transpose `L₁ᴴ : Matrix (Fin m) (Fin n) 𝕜` is the
top-left `m × n` block of `L` in Equation (1) (`template.tex:51-55`). -/
def StackedSVD.L₁ {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) : Matrix (Fin n) (Fin m) 𝕜 :=
  ((D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜).submatrix
    (finSumFinEquiv ∘ Sum.inl)
    ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le D.hn_le))) ∘ Sum.inl))ᴴ

/-- Definitional expansion of `StackedSVD.L₁`. -/
theorem StackedSVD.L₁_def {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) :
    D.L₁ =
      ((D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜).submatrix
        (finSumFinEquiv ∘ Sum.inl)
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le D.hn_le))) ∘ Sum.inl))ᴴ := by
  rfl

/-- The `n × p` matrix `L₂` whose conjugate transpose `L₂ᴴ : Matrix (Fin p) (Fin n) 𝕜` is the
bottom-left `p × n` block of `L` in Equation (1) (`template.tex:51-55`). -/
def StackedSVD.L₂ {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) : Matrix (Fin n) (Fin p) 𝕜 :=
  ((D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜).submatrix
    (finSumFinEquiv ∘ Sum.inr)
    ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le D.hn_le))) ∘ Sum.inl))ᴴ

/-- Definitional expansion of `StackedSVD.L₂`. -/
theorem StackedSVD.L₂_def {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) :
    D.L₂ =
      ((D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜).submatrix
        (finSumFinEquiv ∘ Sum.inr)
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le D.hn_le))) ∘ Sum.inl))ᴴ := by
  rfl

/-- The top-right `m × (m + p - n)` block `L₁₁` of `L` in Equation (1) (`template.tex:53`). -/
def StackedSVD.L₁₁ {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) : Matrix (Fin m) (Fin (m + p - n)) 𝕜 :=
  (D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜).submatrix
    (finSumFinEquiv ∘ Sum.inl)
    ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le D.hn_le))) ∘ Sum.inr)

/-- Definitional expansion of `StackedSVD.L₁₁`. -/
theorem StackedSVD.L₁₁_def {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) :
    D.L₁₁ =
      (D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜).submatrix
        (finSumFinEquiv ∘ Sum.inl)
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le D.hn_le))) ∘ Sum.inr) := by
  rfl

/-- The bottom-right `p × (m + p - n)` block `L₂₁` of `L` in Equation (1) (`template.tex:54`). -/
def StackedSVD.L₂₁ {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) : Matrix (Fin p) (Fin (m + p - n)) 𝕜 :=
  (D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜).submatrix
    (finSumFinEquiv ∘ Sum.inr)
    ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le D.hn_le))) ∘ Sum.inr)

/-- Definitional expansion of `StackedSVD.L₂₁`. -/
theorem StackedSVD.L₂₁_def {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) :
    D.L₂₁ =
      (D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜).submatrix
        (finSumFinEquiv ∘ Sum.inr)
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le D.hn_le))) ∘ Sum.inr) := by
  rfl

/-- Block decomposition of the reindexed unitary matrix `L` into `fromBlocks L₁ᴴ L₁₁ L₂ᴴ L₂₁`
(`template.tex:51-55`). -/
theorem StackedSVD.L_submatrix_eq_fromBlocks {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : Matrix (Fin p) (Fin n) 𝕜} (D : StackedSVD A B) :
    (D.L : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜).submatrix
        finSumFinEquiv (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le D.hn_le))) =
      Matrix.fromBlocks D.L₁ᴴ D.L₁₁ D.L₂ᴴ D.L₂₁ := by
  ext (i | i) (j | j) <;>
    simp [StackedSVD.L₁, StackedSVD.L₂, StackedSVD.L₁₁, StackedSVD.L₂₁]

/-- The `i`-th singular value `\gamma_i` of `L₁` (`i : Fin (min m n)`), ordered non-increasingly
`\gamma_0 \ge \gamma_1 \ge \dots \ge \gamma_{\min(m, n) - 1} \ge 0` (`template.tex:63`). -/
noncomputable def StackedSVD.gamma {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) (i : Fin (min m n)) : ℝ :=
  (Matrix.toEuclideanLin D.L₁).singularValues i

/-- Definitional expansion of `StackedSVD.gamma`. -/
theorem StackedSVD.gamma_def {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) (i : Fin (min m n)) :
    D.gamma i = (Matrix.toEuclideanLin D.L₁).singularValues i := by
  rfl

/-- Nonnegativity of `\gamma_i`. -/
theorem StackedSVD.gamma_nonneg {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) (i : Fin (min m n)) :
    0 ≤ D.gamma i :=
  LinearMap.singularValues_nonneg _ i

/-- Non-increasing ordering of `\gamma_i`. -/
theorem StackedSVD.gamma_antitone {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) :
    Antitone D.gamma :=
  fun _ _ hij ↦ LinearMap.singularValues_antitone _ hij

/-- The `i`-th singular value `\theta_i` of `L₂` (`i : Fin (min p n)`), ordered non-decreasingly
`0 \le \theta_0 \le \theta_1 \le \dots \le \theta_{\min(p, n) - 1}` (`template.tex:64`). -/
noncomputable def StackedSVD.theta {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) (i : Fin (min p n)) : ℝ :=
  (Matrix.toEuclideanLin D.L₂).singularValues (min p n - 1 - i.1)

/-- Definitional expansion of `StackedSVD.theta`. -/
theorem StackedSVD.theta_def {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) (i : Fin (min p n)) :
    D.theta i = (Matrix.toEuclideanLin D.L₂).singularValues (min p n - 1 - i.1) := by
  rfl

/-- Nonnegativity of `\theta_i`. -/
theorem StackedSVD.theta_nonneg {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) (i : Fin (min p n)) :
    0 ≤ D.theta i :=
  LinearMap.singularValues_nonneg _ (min p n - 1 - i.1)

/-- Non-decreasing ordering of `\theta_i`. -/
theorem StackedSVD.theta_monotone {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin p) (Fin n) 𝕜}
    (D : StackedSVD A B) :
    Monotone D.theta :=
  fun _ _ hij ↦ LinearMap.singularValues_antitone _ (Nat.sub_le_sub_left hij (min p n - 1))

end StackedSVDStructure

end Papers.arxiv_2106_04367
