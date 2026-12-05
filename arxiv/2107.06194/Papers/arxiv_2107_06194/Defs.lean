module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Dalmeyer, Tim Gebbie, "Geometric
   insights into robust portfolio construction", arXiv:2107.06194 (v5),
   https://arxiv.org/abs/2107.06194, DOI: https://doi.org/10.1142/S0219024924500249. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Order

/-!
# Canonical Portfolio Definitions and Quadratic Invariants

This module defines the Euclidean asset-return and portfolio-weight primitives, the
Markowitz-Merton quadratic invariants, the eight unconstrained and gearing-constrained optimal
portfolio allocations, the pairwise relative-alpha operator, diversity-regularized covariance
matrices, and uncertainty-ball / covariance-shrinkage constructions studied in Dalmeyer and
Gebbie (`arXiv:2107.06194v5`).

Asset expected-return vectors `α` and portfolio weight vectors `θ` are represented in
`EuclideanSpace ℝ ι` over a finite asset index type `ι`, and asset return covariance matrices
`S` are represented as `Matrix ι ι ℝ` acting via `Matrix.toEuclideanLin`.

## Main declarations

* `Papers.arxiv_2107_06194.allOnes`, `Papers.arxiv_2107_06194.equalWeightPortfolio`,
  `Papers.arxiv_2107_06194.meanReturn`, `Papers.arxiv_2107_06194.returnVariance`,
  `Papers.arxiv_2107_06194.l2UnitVec`, `Papers.arxiv_2107_06194.sumNormalizedVec`:
  the all-ones vector, the equal-weight `1 / n` portfolio, cross-sectional asset return mean
  and variance, and Euclidean versus sum-normalized direction vectors.
* `Papers.arxiv_2107_06194.portReturn`, `Papers.arxiv_2107_06194.portVariance`,
  `Papers.arxiv_2107_06194.portStdDev`, `Papers.arxiv_2107_06194.sharpeRatio`,
  `Papers.arxiv_2107_06194.portGearing`, `Papers.arxiv_2107_06194.portLeverage`,
  `Papers.arxiv_2107_06194.alphaAngle`, `Papers.arxiv_2107_06194.alphaCos`:
  expected portfolio return, variance, standard deviation, zero-risk-free-rate Sharpe ratio,
  linear gearing, `ℓ₁` leverage, and the `α`-weight angle and its cosine.
* `Papers.arxiv_2107_06194.invQuadA`, `Papers.arxiv_2107_06194.invQuadB`,
  `Papers.arxiv_2107_06194.invQuadC`, `Papers.arxiv_2107_06194.invQuadD`,
  `Papers.arxiv_2107_06194.gmvPortfolio`, `Papers.arxiv_2107_06194.optimalRiskyPortfolio`,
  `Papers.arxiv_2107_06194.equilibriumPortfolio`:
  the quadratic invariants `A, B, C, D` of `S⁻¹` and the canonical global minimum variance,
  optimal risky, and implied equilibrium portfolios.
* `Papers.arxiv_2107_06194.optPortfolioI` through
  `Papers.arxiv_2107_06194.optPortfolioVIII`, `Papers.arxiv_2107_06194.twoFundA`,
  `Papers.arxiv_2107_06194.twoFundB`, `Papers.arxiv_2107_06194.gearingVecZ`,
  `Papers.arxiv_2107_06194.optWeightOmega`, `Papers.arxiv_2107_06194.optWeightMu`,
  `Papers.arxiv_2107_06194.gearingVecW`, `Papers.arxiv_2107_06194.relAlphaMatrix`:
  closed-form optimal controls for all eight portfolio choice problems, two-fund separation
  portfolios, auxiliary gearing vectors and weights, and the skew-symmetric pairwise relative
  alpha matrix.
* `Papers.arxiv_2107_06194.diversityRegCov`,
  `Papers.arxiv_2107_06194.diversityOptPortfolio`,
  `Papers.arxiv_2107_06194.uncertaintyRadius`, `Papers.arxiv_2107_06194.uncertaintyBall`,
  `Papers.arxiv_2107_06194.robustReturn`, `Papers.arxiv_2107_06194.shrunkCov`,
  `Papers.arxiv_2107_06194.angleShrunkCov`:
  quadratic-diversity covariance regularization, spherical expected-return uncertainty sets,
  worst-case portfolio return, and linear / `α`-angle covariance shrinkage toward the identity.

## Source correspondence

* `LDTG-RPC-007-arxiv.tex` (`arXiv:2107.06194v5`), Section 1.2 (`eq:0`–`eq:2` and
  `tab:unconstrainedMV`): portfolio return, variance, `α`-weight angle, and unconstrained
  optimal portfolios I–IV.
* `LDTG-RPC-007-arxiv.tex`, Section 3 (`eq:gearingcon`, `eq:mvgearing`–`eq:gearingz`, `eq:mv4`–
  `eq:gearingw`, `tab:linearcons`, `eq:varphi01`, `eq:fvarphi1`): linear gearing, `ℓ₁` leverage,
  quadratic invariants `A, B, C, D`, global minimum variance and optimal risky portfolios,
  two-fund separation vectors `a, b`, gearing-constrained optimal portfolios V–VIII, and pairwise
  relative-alpha matrix (plus `equilibriumPortfolio` from `arXiv:2107.06194v1` Section 3.5).
* `LDTG-RPC-007-arxiv.tex`, Section 4 (`eq:riskyretmin1`–`eq:Uball`, `eq:cov2`, `eq:shrinkcov`,
  `eq:mvgearingS1`–`eq:uncertain1`) and Appendices E–I (`app:maxretgear`–`app:quadcons`):
  spherical uncertainty ball `U_α`, worst-case return, covariance shrinkage, equal-weight
  portfolio `ê`, cross-sectional return mean `ᾱ` and variance `σ_α²`, and diversity
  regularization.

## Formalization notes

Note that `optPortfolioVII` follows `eq:mv4` (`θ*_7 = S⁻¹ w`), while `gearingVecW` records
the bracketed vector `w` in `eq:gearingw` without the extraneous `1 / γ` prefactor printed
outside `S⁻¹ w` in `eq:gearingw`.
-/

public section

namespace Papers.arxiv_2107_06194

open scoped InnerProductSpace Matrix

/-! ### Unit / Equal-Weight Vectors and Cross-Sectional Return Statistics -/

/-- The all-ones vector `1⃗` in `EuclideanSpace ℝ ι`. -/
def allOnes (ι : Type*) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))

theorem allOnes_def (ι : Type*) :
    allOnes ι = WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)) := by rfl

/-- The equally weighted `1 / n` portfolio `ê = 1⃗ / n`. -/
noncomputable def equalWeightPortfolio (ι : Type*) [Fintype ι] : EuclideanSpace ℝ ι :=
  (Fintype.card ι : ℝ)⁻¹ • allOnes ι

theorem equalWeightPortfolio_def (ι : Type*) [Fintype ι] :
    equalWeightPortfolio ι = (Fintype.card ι : ℝ)⁻¹ • allOnes ι := by rfl

section RelAlpha

variable {ι : Type*}

@[simp, grind =]
theorem allOnes_apply (i : ι) : allOnes ι i = 1 := by rfl

/-- Over a nonempty asset universe, `allOnes ι` is nonzero. -/
@[simp]
theorem allOnes_ne_zero [Nonempty ι] : allOnes ι ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v (Classical.arbitrary ι)) h
  simp at h1

/-- The skew-symmetric pairwise relative-alpha matrix `(α 1⃗' - 1⃗ α')_{ij} = α_i - α_j`. -/
def relAlphaMatrix (α : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ α i - α j

theorem relAlphaMatrix_def (α : EuclideanSpace ℝ ι) :
    relAlphaMatrix α = Matrix.of fun i j ↦ α i - α j := by rfl

@[simp, grind =]
theorem relAlphaMatrix_apply (α : EuclideanSpace ℝ ι) (i j : ι) :
    relAlphaMatrix α i j = α i - α j := by rfl

/-- The diagonal of `relAlphaMatrix α` vanishes identically. -/
@[simp, grind =]
theorem diag_relAlphaMatrix (α : EuclideanSpace ℝ ι) : Matrix.diag (relAlphaMatrix α) = 0 := by
  ext i; simp

/-- `relAlphaMatrix α` is skew-symmetric. -/
theorem transpose_relAlphaMatrix (α : EuclideanSpace ℝ ι) :
    (relAlphaMatrix α)ᵀ = -relAlphaMatrix α := by
  ext i j; simp

end RelAlpha

section ShrunkMatrix

variable {ι : Type*} [DecidableEq ι]

/-- Diversity-constrained regularized covariance matrix `l₁ I + γ S`. -/
def diversityRegCov (S : Matrix ι ι ℝ) (γ l₁ : ℝ) : Matrix ι ι ℝ :=
  l₁ • 1 + γ • S

theorem diversityRegCov_def (S : Matrix ι ι ℝ) (γ l₁ : ℝ) :
    diversityRegCov S γ l₁ = l₁ • 1 + γ • S := by rfl

@[simp, grind =]
theorem diversityRegCov_apply (S : Matrix ι ι ℝ) (γ l₁ : ℝ) (i j : ι) :
    diversityRegCov S γ l₁ i j = l₁ * (1 : Matrix ι ι ℝ) i j + γ * S i j := by rfl

/-- Diversity-regularized covariance `l₁ I + γ S` is positive definite for `γ ≥ 0`, `l₁ > 0`,
and positive semidefinite `S`. -/
theorem diversityRegCov_posDef {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {γ l₁ : ℝ}
    (hγ : 0 ≤ γ) (hl₁ : 0 < l₁) : (diversityRegCov S γ l₁).PosDef := by
  exact (Matrix.PosDef.one.smul hl₁).add_posSemidef (hS.smul hγ)

/-- Linearly shrunk covariance matrix `S̃ = q I + (1 - q) S` toward the identity matrix. -/
def shrunkCov (S : Matrix ι ι ℝ) (q : ℝ) : Matrix ι ι ℝ :=
  q • 1 + (1 - q) • S

theorem shrunkCov_def (S : Matrix ι ι ℝ) (q : ℝ) :
    shrunkCov S q = q • 1 + (1 - q) • S := by rfl

@[simp, grind =]
theorem shrunkCov_apply (S : Matrix ι ι ℝ) (q : ℝ) (i j : ι) :
    shrunkCov S q i j = q * (1 : Matrix ι ι ℝ) i j + (1 - q) * S i j := by rfl

@[simp, grind =]
theorem shrunkCov_zero (S : Matrix ι ι ℝ) : shrunkCov S 0 = S := by simp [shrunkCov_def]

@[simp, grind =]
theorem shrunkCov_one (S : Matrix ι ι ℝ) : shrunkCov S 1 = 1 := by simp [shrunkCov_def]

@[simp, grind =]
theorem shrunkCov_id (q : ℝ) : shrunkCov (1 : Matrix ι ι ℝ) q = 1 := by
  rw [shrunkCov_def, ← add_smul, add_sub_cancel, one_smul]

/-- For positive definite `S` and `q ∈ [0, 1]`, `shrunkCov S q` is positive definite. -/
theorem shrunkCov_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : (shrunkCov S q).PosDef := by
  rcases hq0.eq_or_lt with rfl | hqpos
  · simpa using hS
  · exact diversityRegCov_posDef hS.posSemidef (sub_nonneg.mpr hq1) hqpos

end ShrunkMatrix

section VectorPrimitives

variable {ι : Type*} [Fintype ι]

/-- Taking the Euclidean inner product with `allOnes ι` on the right sums coordinates. -/
theorem inner_allOnes_right (v : EuclideanSpace ℝ ι) : ⟪v, allOnes ι⟫_ℝ = ∑ i : ι, v i := by
  simp [PiLp.inner_apply, allOnes_def]

/-- Taking the Euclidean inner product with `allOnes ι` on the left sums coordinates. -/
theorem inner_allOnes_left (v : EuclideanSpace ℝ ι) : ⟪allOnes ι, v⟫_ℝ = ∑ i : ι, v i := by
  rw [real_inner_comm, inner_allOnes_right]

/-- The Euclidean inner product of `allOnes ι` with itself equals the number of assets. -/
theorem inner_allOnes_self : ⟪allOnes ι, allOnes ι⟫_ℝ = Fintype.card ι := by
  rw [inner_allOnes_right]; simp

/-- The squared Euclidean norm of `allOnes ι` equals the number of assets. -/
@[simp, grind =]
theorem norm_sq_allOnes : ‖allOnes ι‖ ^ 2 = Fintype.card ι := by
  rw [← real_inner_self_eq_norm_sq, inner_allOnes_self]

/-- The Euclidean norm of `allOnes ι` is the square root of the number of assets. -/
theorem norm_allOnes : ‖allOnes ι‖ = Real.sqrt (Fintype.card ι) := by
  rw [← Real.sqrt_sq (norm_nonneg (allOnes ι)), norm_sq_allOnes]

@[simp, grind =]
theorem equalWeightPortfolio_apply (i : ι) :
    equalWeightPortfolio ι i = (Fintype.card ι : ℝ)⁻¹ := by simp [equalWeightPortfolio_def]

/-- Over a nonempty asset universe, the weights of `equalWeightPortfolio ι` sum to `1`. -/
@[simp, grind =]
theorem inner_allOnes_equalWeightPortfolio [Nonempty ι] :
    ⟪allOnes ι, equalWeightPortfolio ι⟫_ℝ = 1 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [equalWeightPortfolio_def, inner_smul_right, inner_allOnes_self, inv_mul_cancel₀ hcard]

/-- Symmetric form of `inner_allOnes_equalWeightPortfolio`. -/
@[simp, grind =]
theorem inner_equalWeightPortfolio_allOnes [Nonempty ι] :
    ⟪equalWeightPortfolio ι, allOnes ι⟫_ℝ = 1 := by
  rw [real_inner_comm, inner_allOnes_equalWeightPortfolio]

/-- Over a nonempty asset universe, `‖equalWeightPortfolio ι‖ ^ 2 = (card ι)⁻¹`. -/
theorem norm_sq_equalWeightPortfolio [Nonempty ι] :
    ‖equalWeightPortfolio ι‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [equalWeightPortfolio_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_allOnes]
  field_simp [hcard]

/-- Over a nonempty asset universe, `equalWeightPortfolio ι` is nonzero. -/
@[simp]
theorem equalWeightPortfolio_ne_zero [Nonempty ι] : equalWeightPortfolio ι ≠ 0 := by
  intro h
  have h1 : ⟪allOnes ι, equalWeightPortfolio ι⟫_ℝ = 0 := by simp [h]
  rw [inner_allOnes_equalWeightPortfolio] at h1
  exact one_ne_zero h1

/-- The cross-sectional mean expected asset return `ᾱ = (1 / n) ⟪α, 1⃗⟫`. -/
noncomputable def meanReturn (α : EuclideanSpace ℝ ι) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ⟪α, allOnes ι⟫_ℝ

theorem meanReturn_def (α : EuclideanSpace ℝ ι) :
    meanReturn α = (Fintype.card ι : ℝ)⁻¹ * ⟪α, allOnes ι⟫_ℝ := by rfl

/-- Cross-sectional mean return equals the inner product with `equalWeightPortfolio ι`. -/
theorem meanReturn_eq_inner_equalWeightPortfolio (α : EuclideanSpace ℝ ι) :
    meanReturn α = ⟪α, equalWeightPortfolio ι⟫_ℝ := by
  rw [meanReturn_def, equalWeightPortfolio_def, inner_smul_right]

/-- Cross-sectional mean return expressed as an explicit coordinate average. -/
theorem meanReturn_eq_sum (α : EuclideanSpace ℝ ι) :
    meanReturn α = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, α i := by
  rw [meanReturn_def, inner_allOnes_right]

/-- Multiplying `meanReturn α` by `card ι` recovers `⟪α, allOnes ι⟫_ℝ`. -/
theorem card_mul_meanReturn [Nonempty ι] (α : EuclideanSpace ℝ ι) :
    (Fintype.card ι : ℝ) * meanReturn α = ⟪α, allOnes ι⟫_ℝ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanReturn_def, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

@[simp, grind =]
theorem meanReturn_zero : meanReturn (0 : EuclideanSpace ℝ ι) = 0 := by simp [meanReturn_def]

@[simp, grind =]
theorem meanReturn_add (α β : EuclideanSpace ℝ ι) :
    meanReturn (α + β) = meanReturn α + meanReturn β := by
  rw [meanReturn_def, meanReturn_def, meanReturn_def, inner_add_left, mul_add]

@[simp, grind =]
theorem meanReturn_smul (c : ℝ) (α : EuclideanSpace ℝ ι) :
    meanReturn (c • α) = c * meanReturn α := by
  rw [meanReturn_def, meanReturn_def, inner_smul_left]; simp [mul_left_comm]

@[simp, grind =]
theorem meanReturn_allOnes [Nonempty ι] : meanReturn (allOnes ι) = 1 := by
  rw [meanReturn_eq_inner_equalWeightPortfolio, inner_allOnes_equalWeightPortfolio]

/-- Cross-sectional asset return variance `σ_α² = n⁻² (n ‖α‖² - ⟪α, 1⃗⟫²)`. -/
noncomputable def returnVariance (α : EuclideanSpace ℝ ι) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ ^ 2 * ((Fintype.card ι : ℝ) * ‖α‖ ^ 2 - ⟪α, allOnes ι⟫_ℝ ^ 2)

theorem returnVariance_def (α : EuclideanSpace ℝ ι) :
    returnVariance α =
      (Fintype.card ι : ℝ)⁻¹ ^ 2 *
        ((Fintype.card ι : ℝ) * ‖α‖ ^ 2 - ⟪α, allOnes ι⟫_ℝ ^ 2) := by rfl

/-- Scaling `returnVariance α` by `(card ι) ^ 2` gives `n ‖α‖² - ⟪α, 1⃗⟫²`. -/
theorem card_sq_mul_returnVariance [Nonempty ι] (α : EuclideanSpace ℝ ι) :
    (Fintype.card ι : ℝ) ^ 2 * returnVariance α =
      (Fintype.card ι : ℝ) * ‖α‖ ^ 2 - ⟪α, allOnes ι⟫_ℝ ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [returnVariance_def, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hcard, one_pow, one_mul]

/-- Over a nonempty asset universe, `returnVariance α` is `(1 / n) ‖α - ᾱ 1⃗‖²`. -/
theorem returnVariance_eq_norm_sub_meanReturn_sq [Nonempty ι] (α : EuclideanSpace ℝ ι) :
    returnVariance α = (Fintype.card ι : ℝ)⁻¹ * ‖α - meanReturn α • allOnes ι‖ ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial, real_inner_self_eq_norm_sq, norm_sq_allOnes]
  rw [real_inner_comm α (allOnes ι), returnVariance_def, meanReturn_def]
  field_simp [hcard]; ring

/-- Cross-sectional return variance is nonnegative by Cauchy-Schwarz on `α` and `allOnes ι`. -/
theorem returnVariance_nonneg (α : EuclideanSpace ℝ ι) : 0 ≤ returnVariance α := by
  rw [returnVariance_def]
  refine mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)
  have hcs := real_inner_mul_inner_self_le α (allOnes ι)
  rw [real_inner_self_eq_norm_sq, inner_allOnes_self, ← sq] at hcs
  linarith

/-- Over a nonempty asset universe, `returnVariance α = 0` iff `α` is collinear with `1⃗`. -/
theorem returnVariance_eq_zero_iff [Nonempty ι] (α : EuclideanSpace ℝ ι) :
    returnVariance α = 0 ↔ ∃ c : ℝ, α = c • allOnes ι := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [returnVariance_eq_norm_sub_meanReturn_sq, mul_eq_zero, inv_eq_zero]
  simp only [hcard, false_or, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ ⟨meanReturn α, h⟩, fun ⟨c, hc⟩ ↦ by
    rw [hc, meanReturn_smul, meanReturn_allOnes, mul_one]⟩

/-- If `α` is not a scalar multiple of `allOnes ι`, then `0 < returnVariance α`. -/
theorem returnVariance_pos_of_not_collinear_allOnes {α : EuclideanSpace ℝ ι}
    (h : ¬ ∃ c : ℝ, α = c • allOnes ι) : 0 < returnVariance α := by
  have hne : Nonempty ι := by
    by_contra hempty; rw [not_nonempty_iff] at hempty; exact h ⟨0, Subsingleton.elim _ _⟩
  exact lt_of_le_of_ne (returnVariance_nonneg α)
    (Ne.symm ((returnVariance_eq_zero_iff α).not.mpr h))

@[simp, grind =]
theorem returnVariance_zero : returnVariance (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [returnVariance_def]

theorem returnVariance_smul (c : ℝ) (α : EuclideanSpace ℝ ι) :
    returnVariance (c • α) = c ^ 2 * returnVariance α := by
  rw [returnVariance_def, returnVariance_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_left]
  simp only [conj_trivial]; ring

@[simp, grind =]
theorem returnVariance_allOnes : returnVariance (allOnes ι) = 0 := by
  rw [returnVariance_def, norm_sq_allOnes, inner_allOnes_self]; ring

/-- The Euclidean unit-norm normalization `v / ‖v‖` of a vector `v`. -/
noncomputable def l2UnitVec (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v

theorem l2UnitVec_def (v : EuclideanSpace ℝ ι) : l2UnitVec v = ‖v‖⁻¹ • v := by rfl

@[simp, grind =]
theorem l2UnitVec_apply (v : EuclideanSpace ℝ ι) (i : ι) : l2UnitVec v i = ‖v‖⁻¹ * v i := by rfl

@[simp, grind =]
theorem l2UnitVec_zero : l2UnitVec (0 : EuclideanSpace ℝ ι) = 0 := by simp [l2UnitVec_def]

/-- For a nonzero vector `v`, `l2UnitVec v` has Euclidean norm `1`. -/
theorem norm_l2UnitVec {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) : ‖l2UnitVec v‖ = 1 := by
  rw [l2UnitVec_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Scaling `l2UnitVec v` by `‖v‖` recovers `v`. -/
theorem norm_smul_l2UnitVec (v : EuclideanSpace ℝ ι) : ‖v‖ • l2UnitVec v = v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [l2UnitVec_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

/-- Positive rescaling preserves `l2UnitVec`. -/
theorem l2UnitVec_smul_of_pos {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ ι) :
    l2UnitVec (c • v) = l2UnitVec v := by
  rw [l2UnitVec_def, l2UnitVec_def, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1; field_simp [hc.ne']

/-- The sum-normalized vector `v / ⟪v, 1⃗⟫`, whose coordinates sum to `1` when `⟪v, 1⃗⟫ ≠ 0`. -/
noncomputable def sumNormalizedVec (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (⟪v, allOnes ι⟫_ℝ)⁻¹ • v

theorem sumNormalizedVec_def (v : EuclideanSpace ℝ ι) :
    sumNormalizedVec v = (⟪v, allOnes ι⟫_ℝ)⁻¹ • v := by rfl

@[simp, grind =]
theorem sumNormalizedVec_apply (v : EuclideanSpace ℝ ι) (i : ι) :
    sumNormalizedVec v i = (⟪v, allOnes ι⟫_ℝ)⁻¹ * v i := by rfl

@[simp, grind =]
theorem sumNormalizedVec_zero : sumNormalizedVec (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [sumNormalizedVec_def]

/-- When `⟪v, allOnes ι⟫_ℝ ≠ 0`, `sumNormalizedVec v` has inner product `1` with `allOnes ι`. -/
theorem inner_sumNormalizedVec_allOnes {v : EuclideanSpace ℝ ι} (hv : ⟪v, allOnes ι⟫_ℝ ≠ 0) :
    ⟪sumNormalizedVec v, allOnes ι⟫_ℝ = 1 := by
  rw [sumNormalizedVec_def, inner_smul_left]; simp [inv_mul_cancel₀ hv]

/-- Symmetric form of `inner_sumNormalizedVec_allOnes`. -/
theorem inner_allOnes_sumNormalizedVec {v : EuclideanSpace ℝ ι} (hv : ⟪v, allOnes ι⟫_ℝ ≠ 0) :
    ⟪allOnes ι, sumNormalizedVec v⟫_ℝ = 1 := by
  rw [real_inner_comm, inner_sumNormalizedVec_allOnes hv]

/-- Scaling `sumNormalizedVec v` by `⟪v, allOnes ι⟫_ℝ` recovers `v` when nonzero. -/
theorem inner_allOnes_smul_sumNormalizedVec {v : EuclideanSpace ℝ ι}
    (hv : ⟪v, allOnes ι⟫_ℝ ≠ 0) : ⟪v, allOnes ι⟫_ℝ • sumNormalizedVec v = v := by
  rw [sumNormalizedVec_def, smul_smul, mul_inv_cancel₀ hv, one_smul]

/-- Nonzero scalar multiples have the same `sumNormalizedVec`. -/
theorem sumNormalizedVec_smul {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ ι) :
    sumNormalizedVec (c • v) = sumNormalizedVec v := by
  rw [sumNormalizedVec_def, sumNormalizedVec_def, inner_smul_left]
  simp only [conj_trivial, smul_smul]; congr 1; field_simp [hc]

/-- Sum-normalizing `allOnes ι` yields `equalWeightPortfolio ι`. -/
@[simp, grind =]
theorem sumNormalizedVec_allOnes : sumNormalizedVec (allOnes ι) = equalWeightPortfolio ι := by
  rw [sumNormalizedVec_def, inner_allOnes_self, equalWeightPortfolio_def]

/-! ### Covariance-Free Portfolio Primitives and Uncertainty Set -/

/-- Expected portfolio return `α_p = ⟪α, θ⟫_ℝ`. -/
noncomputable def portReturn (α θ : EuclideanSpace ℝ ι) : ℝ := ⟪α, θ⟫_ℝ

theorem portReturn_def (α θ : EuclideanSpace ℝ ι) : portReturn α θ = ⟪α, θ⟫_ℝ := by rfl

/-- Portfolio return is symmetric in `α` and `θ`. -/
theorem portReturn_comm (α θ : EuclideanSpace ℝ ι) : portReturn α θ = portReturn θ α := by
  exact real_inner_comm θ α

@[simp, grind =]
theorem portReturn_zero_left (θ : EuclideanSpace ℝ ι) : portReturn 0 θ = 0 := by
  exact inner_zero_left θ

@[simp, grind =]
theorem portReturn_zero_right (α : EuclideanSpace ℝ ι) : portReturn α 0 = 0 := by
  exact inner_zero_right α

@[simp, grind =]
theorem portReturn_add_left (α₁ α₂ θ : EuclideanSpace ℝ ι) :
    portReturn (α₁ + α₂) θ = portReturn α₁ θ + portReturn α₂ θ := by
  exact inner_add_left α₁ α₂ θ

@[simp, grind =]
theorem portReturn_add_right (α θ₁ θ₂ : EuclideanSpace ℝ ι) :
    portReturn α (θ₁ + θ₂) = portReturn α θ₁ + portReturn α θ₂ := by
  exact inner_add_right α θ₁ θ₂

@[simp, grind =]
theorem portReturn_sub_left (α₁ α₂ θ : EuclideanSpace ℝ ι) :
    portReturn (α₁ - α₂) θ = portReturn α₁ θ - portReturn α₂ θ := by
  exact inner_sub_left α₁ α₂ θ

@[simp, grind =]
theorem portReturn_sub_right (α θ₁ θ₂ : EuclideanSpace ℝ ι) :
    portReturn α (θ₁ - θ₂) = portReturn α θ₁ - portReturn α θ₂ := by
  exact inner_sub_right α θ₁ θ₂

@[simp, grind =]
theorem portReturn_neg_left (α θ : EuclideanSpace ℝ ι) :
    portReturn (-α) θ = -portReturn α θ := by exact inner_neg_left α θ

@[simp, grind =]
theorem portReturn_neg_right (α θ : EuclideanSpace ℝ ι) :
    portReturn α (-θ) = -portReturn α θ := by exact inner_neg_right α θ

@[simp, grind =]
theorem portReturn_smul_left (c : ℝ) (α θ : EuclideanSpace ℝ ι) :
    portReturn (c • α) θ = c * portReturn α θ := by simp [portReturn_def, inner_smul_left]

@[simp, grind =]
theorem portReturn_smul_right (c : ℝ) (α θ : EuclideanSpace ℝ ι) :
    portReturn α (c • θ) = c * portReturn α θ := by simp [portReturn_def, inner_smul_right]

@[simp, grind =]
theorem portReturn_equalWeightPortfolio (α : EuclideanSpace ℝ ι) :
    portReturn α (equalWeightPortfolio ι) = meanReturn α := by
  exact (meanReturn_eq_inner_equalWeightPortfolio α).symm

/-- Linear portfolio gearing `g_0 = ⟪1⃗, θ⟫_ℝ = ∑ i, θ_i`. -/
noncomputable def portGearing (θ : EuclideanSpace ℝ ι) : ℝ := ⟪allOnes ι, θ⟫_ℝ

theorem portGearing_def (θ : EuclideanSpace ℝ ι) : portGearing θ = ⟪allOnes ι, θ⟫_ℝ := by rfl

/-- Portfolio gearing equals the sum of portfolio weights. -/
theorem portGearing_eq_sum (θ : EuclideanSpace ℝ ι) : portGearing θ = ∑ i : ι, θ i := by
  exact inner_allOnes_left θ

@[simp, grind =]
theorem portGearing_zero : portGearing (0 : EuclideanSpace ℝ ι) = 0 := by
  exact inner_zero_right (allOnes ι)

@[simp, grind =]
theorem portGearing_add (θ₁ θ₂ : EuclideanSpace ℝ ι) :
    portGearing (θ₁ + θ₂) = portGearing θ₁ + portGearing θ₂ := by
  exact inner_add_right (allOnes ι) θ₁ θ₂

@[simp, grind =]
theorem portGearing_sub (θ₁ θ₂ : EuclideanSpace ℝ ι) :
    portGearing (θ₁ - θ₂) = portGearing θ₁ - portGearing θ₂ := by
  exact inner_sub_right (allOnes ι) θ₁ θ₂

@[simp, grind =]
theorem portGearing_neg (θ : EuclideanSpace ℝ ι) :
    portGearing (-θ) = -portGearing θ := by exact inner_neg_right (allOnes ι) θ

@[simp, grind =]
theorem portGearing_smul (c : ℝ) (θ : EuclideanSpace ℝ ι) :
    portGearing (c • θ) = c * portGearing θ := by simp [portGearing_def, inner_smul_right]

@[simp, grind =]
theorem portGearing_allOnes : portGearing (allOnes ι) = Fintype.card ι := by
  exact inner_allOnes_self

@[simp, grind =]
theorem portGearing_equalWeightPortfolio [Nonempty ι] :
    portGearing (equalWeightPortfolio ι) = 1 := by exact inner_allOnes_equalWeightPortfolio

theorem portGearing_sumNormalizedVec {v : EuclideanSpace ℝ ι} (hv : ⟪v, allOnes ι⟫_ℝ ≠ 0) :
    portGearing (sumNormalizedVec v) = 1 := by exact inner_allOnes_sumNormalizedVec hv

/-- Gross `ℓ₁` portfolio leverage `ℓ_0 = ∑ i, |θ_i|`. -/
noncomputable def portLeverage (θ : EuclideanSpace ℝ ι) : ℝ := ∑ i : ι, |θ i|

theorem portLeverage_def (θ : EuclideanSpace ℝ ι) : portLeverage θ = ∑ i : ι, |θ i| := by rfl

@[simp, grind =]
theorem portLeverage_zero : portLeverage (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [portLeverage_def]

/-- Gross portfolio leverage is nonnegative. -/
theorem portLeverage_nonneg (θ : EuclideanSpace ℝ ι) : 0 ≤ portLeverage θ := by
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (θ i)

@[simp, grind =]
theorem portLeverage_neg (θ : EuclideanSpace ℝ ι) : portLeverage (-θ) = portLeverage θ := by
  simp [portLeverage_def]

theorem portLeverage_smul (c : ℝ) (θ : EuclideanSpace ℝ ι) :
    portLeverage (c • θ) = |c| * portLeverage θ := by
  simp [portLeverage_def, abs_mul, Finset.mul_sum]

/-- The magnitude of net portfolio gearing never exceeds gross `ℓ₁` leverage. -/
theorem abs_portGearing_le_portLeverage (θ : EuclideanSpace ℝ ι) :
    |portGearing θ| ≤ portLeverage θ := by
  rw [portGearing_eq_sum, portLeverage_def]; exact Finset.abs_sum_le_sum_abs _ _

/-- For long-only portfolios (`θ_i ≥ 0`), gearing coincides with leverage. -/
theorem portGearing_eq_portLeverage_of_nonneg {θ : EuclideanSpace ℝ ι}
    (hθ : ∀ i, 0 ≤ θ i) : portGearing θ = portLeverage θ := by
  rw [portGearing_eq_sum, portLeverage_def]
  exact Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (hθ i)).symm

/-- The unoriented Euclidean `α`-weight angle between `α` and `θ`. -/
noncomputable def alphaAngle (α θ : EuclideanSpace ℝ ι) : ℝ := InnerProductGeometry.angle α θ

theorem alphaAngle_def (α θ : EuclideanSpace ℝ ι) :
    alphaAngle α θ = InnerProductGeometry.angle α θ := by rfl

/-- The cosine of the `α`-weight angle between `α` and `θ`. -/
noncomputable def alphaCos (α θ : EuclideanSpace ℝ ι) : ℝ := Real.cos (alphaAngle α θ)

theorem alphaCos_def (α θ : EuclideanSpace ℝ ι) :
    alphaCos α θ = Real.cos (alphaAngle α θ) := by rfl

theorem alphaAngle_comm (α θ : EuclideanSpace ℝ ι) : alphaAngle α θ = alphaAngle θ α := by
  exact InnerProductGeometry.angle_comm α θ

theorem alphaCos_comm (α θ : EuclideanSpace ℝ ι) : alphaCos α θ = alphaCos θ α := by
  rw [alphaCos_def, alphaCos_def, alphaAngle_comm]

theorem alphaAngle_nonneg (α θ : EuclideanSpace ℝ ι) : 0 ≤ alphaAngle α θ := by
  exact InnerProductGeometry.angle_nonneg α θ

theorem alphaAngle_le_pi (α θ : EuclideanSpace ℝ ι) : alphaAngle α θ ≤ Real.pi := by
  exact InnerProductGeometry.angle_le_pi α θ

theorem alphaAngle_smul_right_of_pos (α θ : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 < c) :
    alphaAngle α (c • θ) = alphaAngle α θ := by
  exact InnerProductGeometry.angle_smul_right_of_pos α θ hc

theorem alphaCos_smul_right_of_pos (α θ : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 < c) :
    alphaCos α (c • θ) = alphaCos α θ := by
  rw [alphaCos_def, alphaCos_def, alphaAngle_smul_right_of_pos α θ hc]

/-- Cosine of the `α`-weight angle equals `portReturn α θ / (‖α‖ * ‖θ‖)`. -/
theorem alphaCos_eq (α θ : EuclideanSpace ℝ ι) :
    alphaCos α θ = portReturn α θ / (‖α‖ * ‖θ‖) := by
  exact InnerProductGeometry.cos_angle α θ

/-- Magnitude-direction decomposition `portReturn α θ = ‖α‖ * ‖θ‖ * alphaCos α θ`. -/
theorem portReturn_eq_norm_mul_alphaCos (α θ : EuclideanSpace ℝ ι) :
    portReturn α θ = ‖α‖ * ‖θ‖ * alphaCos α θ := by
  rw [portReturn_def, alphaCos_def, alphaAngle_def,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm α θ]
  ring

theorem abs_alphaCos_le_one (α θ : EuclideanSpace ℝ ι) : |alphaCos α θ| ≤ 1 := by
  exact Real.abs_cos_le_one (alphaAngle α θ)

/-- Radius `r_α = k ‖α‖` of the spherical expected-return uncertainty region. -/
noncomputable def uncertaintyRadius (α : EuclideanSpace ℝ ι) (k : ℝ) : ℝ := k * ‖α‖

theorem uncertaintyRadius_def (α : EuclideanSpace ℝ ι) (k : ℝ) :
    uncertaintyRadius α k = k * ‖α‖ := by rfl

@[simp, grind =]
theorem uncertaintyRadius_zero_left (k : ℝ) :
    uncertaintyRadius (0 : EuclideanSpace ℝ ι) k = 0 := by simp [uncertaintyRadius_def]

@[simp, grind =]
theorem uncertaintyRadius_zero_right (α : EuclideanSpace ℝ ι) :
    uncertaintyRadius α 0 = 0 := by simp [uncertaintyRadius_def]

theorem uncertaintyRadius_nonneg (α : EuclideanSpace ℝ ι) {k : ℝ} (hk : 0 ≤ k) :
    0 ≤ uncertaintyRadius α k := by exact mul_nonneg hk (norm_nonneg α)

/-- Closed Euclidean ball `U_α` of radius `k ‖α‖` centered at `α`. -/
noncomputable def uncertaintyBall (α : EuclideanSpace ℝ ι) (k : ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  Metric.closedBall α (uncertaintyRadius α k)

theorem uncertaintyBall_def (α : EuclideanSpace ℝ ι) (k : ℝ) :
    uncertaintyBall α k = Metric.closedBall α (uncertaintyRadius α k) := by rfl

@[simp, grind =]
theorem mem_uncertaintyBall_iff {α x : EuclideanSpace ℝ ι} {k : ℝ} :
    x ∈ uncertaintyBall α k ↔ dist x α ≤ uncertaintyRadius α k := by exact Metric.mem_closedBall

theorem self_mem_uncertaintyBall (α : EuclideanSpace ℝ ι) {k : ℝ} (hk : 0 ≤ k) :
    α ∈ uncertaintyBall α k := by
  exact Metric.mem_closedBall_self (uncertaintyRadius_nonneg α hk)

/-- Worst-case expected portfolio return `⟪α, θ⟫_ℝ - k ‖α‖ ‖θ‖` over `uncertaintyBall α k`. -/
noncomputable def robustReturn (α θ : EuclideanSpace ℝ ι) (k : ℝ) : ℝ :=
  portReturn α θ - k * ‖α‖ * ‖θ‖

theorem robustReturn_def (α θ : EuclideanSpace ℝ ι) (k : ℝ) :
    robustReturn α θ k = portReturn α θ - k * ‖α‖ * ‖θ‖ := by rfl

@[simp, grind =]
theorem robustReturn_zero_right (α θ : EuclideanSpace ℝ ι) :
    robustReturn α θ 0 = portReturn α θ := by simp [robustReturn_def]

/-- Geometric decomposition `robustReturn α θ k = ‖θ‖ * ‖α‖ * (alphaCos α θ - k)`. -/
theorem robustReturn_eq_norm_mul_sub (α θ : EuclideanSpace ℝ ι) (k : ℝ) :
    robustReturn α θ k = ‖θ‖ * ‖α‖ * (alphaCos α θ - k) := by
  rw [robustReturn_def, portReturn_eq_norm_mul_alphaCos]; ring

end VectorPrimitives

/-! ### Covariance-Based Primitives, Quadratic Invariants, and Canonical Portfolios -/

section CovariancePortfolios

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = star x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  simp [PiLp.inner_apply, dotProduct, Matrix.toLpLin_apply, mul_comm]

private lemma inner_toEuclideanLin_symm {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq,
    real_inner_comm]

private lemma toEuclideanLin_inv_toEuclideanLin {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (x : EuclideanSpace ℝ ι) : M.toEuclideanLin (M⁻¹.toEuclideanLin x) = x := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  calc
    M.toEuclideanLin (M⁻¹.toEuclideanLin x) = (M * M⁻¹).toEuclideanLin x := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    _ = x := by simp [hmul, Matrix.toEuclideanLin]

/-- `relAlphaMatrix α` acts on `EuclideanSpace ℝ ι` as `x ↦ ⟪1⃗, x⟫ α - ⟪α, x⟫ 1⃗`. -/
theorem toEuclideanLin_relAlphaMatrix_apply (α x : EuclideanSpace ℝ ι) :
    (relAlphaMatrix α).toEuclideanLin x = ⟪allOnes ι, x⟫_ℝ • α - ⟪α, x⟫_ℝ • allOnes ι := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, relAlphaMatrix_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  simp_rw [mul_comm (x.ofLp _)]

/-- Portfolio return variance `σ_p² = ⟪θ, S θ⟫_ℝ`. -/
noncomputable def portVariance (S : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  ⟪θ, S.toEuclideanLin θ⟫_ℝ

theorem portVariance_def (S : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) :
    portVariance S θ = ⟪θ, S.toEuclideanLin θ⟫_ℝ := by rfl

@[simp, grind =]
theorem portVariance_zero (S : Matrix ι ι ℝ) : portVariance S 0 = 0 := by
  simp [portVariance_def]

@[simp, grind =]
theorem portVariance_neg (S : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) :
    portVariance S (-θ) = portVariance S θ := by simp [portVariance_def]

@[simp, grind =]
theorem portVariance_smul (S : Matrix ι ι ℝ) (c : ℝ) (θ : EuclideanSpace ℝ ι) :
    portVariance S (c • θ) = c ^ 2 * portVariance S θ := by
  rw [portVariance_def, portVariance_def, map_smul, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]; ring

@[simp, grind =]
theorem portVariance_one (θ : EuclideanSpace ℝ ι) :
    portVariance (1 : Matrix ι ι ℝ) θ = ‖θ‖ ^ 2 := by
  simp [portVariance_def, Matrix.toEuclideanLin]

/-- Under a positive semidefinite covariance `S`, portfolio variance is nonnegative. -/
theorem portVariance_nonneg {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (θ : EuclideanSpace ℝ ι) : 0 ≤ portVariance S θ := by
  rw [portVariance_def, inner_toEuclideanLin_eq_dotProduct]
  exact hS.dotProduct_mulVec_nonneg θ.ofLp

/-- Under a positive definite covariance `S`, any nonzero portfolio has positive variance. -/
theorem portVariance_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ≠ 0) : 0 < portVariance S θ := by
  rw [portVariance_def, inner_toEuclideanLin_eq_dotProduct]
  exact hS.dotProduct_mulVec_pos (by simpa using hθ)

/-- Under a positive definite covariance `S`, portfolio variance vanishes iff `θ = 0`. -/
theorem portVariance_eq_zero_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (θ : EuclideanSpace ℝ ι) : portVariance S θ = 0 ↔ θ = 0 :=
  ⟨fun h ↦ by by_contra hθ; exact (portVariance_pos hS hθ).ne' h,
   fun h ↦ by rw [h, portVariance_zero]⟩

/-- For invertible covariance `S`, the `S`-variance of `S⁻¹ x` is `⟪x, S⁻¹ x⟫_ℝ`. -/
theorem portVariance_inv_toEuclideanLin {S : Matrix ι ι ℝ} (hunit : IsUnit S)
    (x : EuclideanSpace ℝ ι) :
    portVariance S (S⁻¹.toEuclideanLin x) = ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ := by
  rw [portVariance_def, toEuclideanLin_inv_toEuclideanLin hunit, real_inner_comm]

/-- Portfolio standard deviation (volatility) `σ_p = √(portVariance S θ)`. -/
noncomputable def portStdDev (S : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (portVariance S θ)

theorem portStdDev_def (S : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) :
    portStdDev S θ = Real.sqrt (portVariance S θ) := by rfl

@[simp, grind =]
theorem portStdDev_zero (S : Matrix ι ι ℝ) : portStdDev S 0 = 0 := by simp [portStdDev_def]

@[simp, grind =]
theorem portStdDev_neg (S : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) :
    portStdDev S (-θ) = portStdDev S θ := by simp [portStdDev_def]

theorem portStdDev_nonneg (S : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) : 0 ≤ portStdDev S θ := by
  exact Real.sqrt_nonneg _

/-- Under a positive definite covariance `S`, any nonzero portfolio has positive volatility. -/
theorem portStdDev_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ≠ 0) : 0 < portStdDev S θ := by exact Real.sqrt_pos.mpr (portVariance_pos hS hθ)

theorem portStdDev_smul (S : Matrix ι ι ℝ) (c : ℝ) (θ : EuclideanSpace ℝ ι) :
    portStdDev S (c • θ) = |c| * portStdDev S θ := by
  rw [portStdDev_def, portStdDev_def, portVariance_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- Positive rescaling scales `portStdDev` linearly. -/
theorem portStdDev_smul_of_pos (S : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c)
    (θ : EuclideanSpace ℝ ι) : portStdDev S (c • θ) = c * portStdDev S θ := by
  rw [portStdDev_smul, abs_of_pos hc]

/-- Squaring `portStdDev S θ` recovers `portVariance S θ` when `S` is positive semidefinite. -/
theorem sq_portStdDev {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (θ : EuclideanSpace ℝ ι) :
    portStdDev S θ ^ 2 = portVariance S θ := by exact Real.sq_sqrt (portVariance_nonneg hS θ)

@[simp, grind =]
theorem portStdDev_one (θ : EuclideanSpace ℝ ι) : portStdDev (1 : Matrix ι ι ℝ) θ = ‖θ‖ := by
  rw [portStdDev_def, portVariance_one, Real.sqrt_sq (norm_nonneg θ)]

/-- Portfolio Sharpe ratio `portReturn α θ / portStdDev S θ` with zero risk-free rate. -/
noncomputable def sharpeRatio (S : Matrix ι ι ℝ) (α θ : EuclideanSpace ℝ ι) : ℝ :=
  portReturn α θ / portStdDev S θ

theorem sharpeRatio_def (S : Matrix ι ι ℝ) (α θ : EuclideanSpace ℝ ι) :
    sharpeRatio S α θ = portReturn α θ / portStdDev S θ := by rfl

@[simp, grind =]
theorem sharpeRatio_zero_left (S : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) :
    sharpeRatio S 0 θ = 0 := by simp [sharpeRatio_def]

@[simp, grind =]
theorem sharpeRatio_zero_right (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    sharpeRatio S α 0 = 0 := by simp [sharpeRatio_def]

/-- Positive rescaling of portfolio weights preserves the Sharpe ratio. -/
theorem sharpeRatio_smul_right_of_pos (S : Matrix ι ι ℝ) (α θ : EuclideanSpace ℝ ι)
    {c : ℝ} (hc : 0 < c) : sharpeRatio S α (c • θ) = sharpeRatio S α θ := by
  rw [sharpeRatio_def, sharpeRatio_def, portReturn_smul_right, portStdDev_smul_of_pos S hc θ,
    mul_div_mul_left _ _ hc.ne']

/-! ### Markowitz-Merton Quadratic Invariants `A, B, C, D` -/

/-- First Markowitz-Merton quadratic invariant `A = ⟪1⃗, S⁻¹ 1⃗⟫_ℝ`. -/
noncomputable def invQuadA (S : Matrix ι ι ℝ) : ℝ :=
  ⟪allOnes ι, S⁻¹.toEuclideanLin (allOnes ι)⟫_ℝ

theorem invQuadA_def (S : Matrix ι ι ℝ) :
    invQuadA S = ⟪allOnes ι, S⁻¹.toEuclideanLin (allOnes ι)⟫_ℝ := by rfl

/-- Second Markowitz-Merton quadratic invariant `B = ⟪α, S⁻¹ 1⃗⟫_ℝ`. -/
noncomputable def invQuadB (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) : ℝ :=
  ⟪α, S⁻¹.toEuclideanLin (allOnes ι)⟫_ℝ

theorem invQuadB_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    invQuadB S α = ⟪α, S⁻¹.toEuclideanLin (allOnes ι)⟫_ℝ := by rfl

/-- Third Markowitz-Merton quadratic invariant `C = ⟪α, S⁻¹ α⟫_ℝ`. -/
noncomputable def invQuadC (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) : ℝ :=
  ⟪α, S⁻¹.toEuclideanLin α⟫_ℝ

theorem invQuadC_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    invQuadC S α = ⟪α, S⁻¹.toEuclideanLin α⟫_ℝ := by rfl

/-- Markowitz-Merton discriminant `D = A C - B²`. -/
noncomputable def invQuadD (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) : ℝ :=
  invQuadA S * invQuadC S α - invQuadB S α ^ 2

theorem invQuadD_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    invQuadD S α = invQuadA S * invQuadC S α - invQuadB S α ^ 2 := by rfl

/-- When `S` is symmetric (`IsHermitian`), `invQuadB S α = ⟪allOnes ι, S⁻¹ α⟫_ℝ`. -/
theorem invQuadB_eq_inner_left {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (α : EuclideanSpace ℝ ι) : invQuadB S α = ⟪allOnes ι, S⁻¹.toEuclideanLin α⟫_ℝ := by
  exact inner_toEuclideanLin_symm hS.inv α (allOnes ι)

/-- The gearing of `S⁻¹ α` equals `invQuadB S α` when `S` is symmetric. -/
theorem portGearing_inv_toEuclideanLin {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (α : EuclideanSpace ℝ ι) : portGearing (S⁻¹.toEuclideanLin α) = invQuadB S α := by
  exact (invQuadB_eq_inner_left hS α).symm

@[simp, grind =]
theorem invQuadB_zero (S : Matrix ι ι ℝ) : invQuadB S 0 = 0 := by simp [invQuadB_def]

@[simp, grind =]
theorem invQuadB_smul (S : Matrix ι ι ℝ) (c : ℝ) (α : EuclideanSpace ℝ ι) :
    invQuadB S (c • α) = c * invQuadB S α := by simp [invQuadB_def, inner_smul_left]

@[simp, grind =]
theorem invQuadC_zero (S : Matrix ι ι ℝ) : invQuadC S 0 = 0 := by simp [invQuadC_def]

@[simp, grind =]
theorem invQuadC_smul (S : Matrix ι ι ℝ) (c : ℝ) (α : EuclideanSpace ℝ ι) :
    invQuadC S (c • α) = c ^ 2 * invQuadC S α := by
  rw [invQuadC_def, invQuadC_def, map_smul, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]; ring

@[simp, grind =]
theorem invQuadD_zero (S : Matrix ι ι ℝ) : invQuadD S 0 = 0 := by simp [invQuadD_def]

/-- Over a nonempty asset universe, `0 < invQuadA S` for positive definite `S`. -/
theorem invQuadA_pos [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 < invQuadA S := by
  exact portVariance_pos hS.inv allOnes_ne_zero

theorem invQuadA_ne_zero [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) : invQuadA S ≠ 0 := by
  exact (invQuadA_pos hS).ne'

/-- For positive definite `S` and `α ≠ 0`, `0 < invQuadC S α`. -/
theorem invQuadC_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) : 0 < invQuadC S α := by exact portVariance_pos hS.inv hα

theorem invQuadC_nonneg {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (α : EuclideanSpace ℝ ι) :
    0 ≤ invQuadC S α := by exact portVariance_nonneg hS.inv α

/-- Quadratic identity `⟪A α - B 1⃗, S⁻¹ (A α - B 1⃗)⟫_ℝ = A D` for symmetric `S`. -/
theorem inner_inv_sub_allOnes_eq_mul_invQuadD {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (α : EuclideanSpace ℝ ι) :
    ⟪invQuadA S • α - invQuadB S α • allOnes ι,
        S⁻¹.toEuclideanLin (invQuadA S • α - invQuadB S α • allOnes ι)⟫_ℝ =
      invQuadA S * invQuadD S α := by
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, conj_trivial]
  rw [← invQuadB_eq_inner_left hS α, ← invQuadA_def, ← invQuadB_def, ← invQuadC_def,
    invQuadD_def]
  ring

/-- For positive definite `S`, the discriminant `invQuadD S α` is nonnegative. -/
theorem invQuadD_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef) (α : EuclideanSpace ℝ ι) :
    0 ≤ invQuadD S α := by
  by_cases hne : Nonempty ι
  · have hquad : 0 ≤ invQuadA S * invQuadD S α := by
      rw [← inner_inv_sub_allOnes_eq_mul_invQuadD hS.isHermitian α]
      exact portVariance_nonneg hS.inv.posSemidef _
    exact nonneg_of_mul_nonneg_right hquad (invQuadA_pos hS)
  · rw [not_nonempty_iff] at hne
    have h0 : α = 0 := Subsingleton.elim _ _
    simp [h0]

/-- Over a nonempty asset universe and positive definite `S`, `invQuadD S α = 0` iff `α` is
a scalar multiple of `allOnes ι`. -/
theorem invQuadD_eq_zero_iff [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) : invQuadD S α = 0 ↔ ∃ c : ℝ, α = c • allOnes ι := by
  have hA : invQuadA S ≠ 0 := invQuadA_ne_zero hS
  have hiff : invQuadD S α = 0 ↔ invQuadA S • α - invQuadB S α • allOnes ι = 0 := by
    rw [← mul_eq_zero_iff_left hA, ← inner_inv_sub_allOnes_eq_mul_invQuadD hS.isHermitian α]
    exact portVariance_eq_zero_iff hS.inv _
  rw [hiff, sub_eq_zero]
  constructor
  · intro h
    refine ⟨invQuadB S α / invQuadA S, ?_⟩
    calc
      α = (invQuadA S)⁻¹ • (invQuadA S • α) := by rw [smul_smul, inv_mul_cancel₀ hA, one_smul]
      _ = (invQuadB S α / invQuadA S) • allOnes ι := by rw [h, smul_smul, div_eq_inv_mul]
  · rintro ⟨c, rfl⟩
    rw [invQuadB_smul, invQuadB_def, invQuadA_def, smul_smul, mul_comm]

/-- For positive definite `S`, `0 < invQuadD S α` whenever `α` is not collinear with `1⃗`. -/
theorem invQuadD_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hlin : ¬ ∃ c : ℝ, α = c • allOnes ι) : 0 < invQuadD S α := by
  have hne : Nonempty ι := by
    by_contra hempty; rw [not_nonempty_iff] at hempty; exact hlin ⟨0, Subsingleton.elim _ _⟩
  exact lt_of_le_of_ne (invQuadD_nonneg hS α)
    (Ne.symm ((invQuadD_eq_zero_iff hS α).not.mpr hlin))

@[simp, grind =]
theorem invQuadA_one : invQuadA (1 : Matrix ι ι ℝ) = Fintype.card ι := by
  simp [invQuadA_def, Matrix.toEuclideanLin]

@[simp, grind =]
theorem invQuadB_one (α : EuclideanSpace ℝ ι) :
    invQuadB (1 : Matrix ι ι ℝ) α = ⟪α, allOnes ι⟫_ℝ := by
  simp [invQuadB_def, Matrix.toEuclideanLin]

@[simp, grind =]
theorem invQuadC_one (α : EuclideanSpace ℝ ι) : invQuadC (1 : Matrix ι ι ℝ) α = ‖α‖ ^ 2 := by
  simp [invQuadC_def, Matrix.toEuclideanLin]

@[simp, grind =]
theorem invQuadD_one (α : EuclideanSpace ℝ ι) :
    invQuadD (1 : Matrix ι ι ℝ) α = (Fintype.card ι : ℝ) ^ 2 * returnVariance α := by
  by_cases hne : Nonempty ι
  · rw [card_sq_mul_returnVariance α, invQuadD_def, invQuadA_one, invQuadB_one, invQuadC_one]
  · rw [not_nonempty_iff] at hne
    have hα : α = 0 := Subsingleton.elim _ _
    simp [hα]

/-! ### Canonical Portfolios: GMV, Optimal Risky, and Implied Equilibrium -/

/-- The Global Minimum Variance (GMV) portfolio `θ_0 = A⁻¹ S⁻¹ 1⃗`. -/
noncomputable def gmvPortfolio (S : Matrix ι ι ℝ) : EuclideanSpace ℝ ι :=
  (invQuadA S)⁻¹ • S⁻¹.toEuclideanLin (allOnes ι)

theorem gmvPortfolio_def (S : Matrix ι ι ℝ) :
    gmvPortfolio S = (invQuadA S)⁻¹ • S⁻¹.toEuclideanLin (allOnes ι) := by rfl

theorem portGearing_gmvPortfolio_of_ne_zero {S : Matrix ι ι ℝ} (hA : invQuadA S ≠ 0) :
    portGearing (gmvPortfolio S) = 1 := by
  rw [gmvPortfolio_def, portGearing_smul, portGearing_def, ← invQuadA_def, inv_mul_cancel₀ hA]

/-- Over a nonempty asset universe, `gmvPortfolio S` is fully invested for `S.PosDef`. -/
@[simp, grind =]
theorem portGearing_gmvPortfolio [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    portGearing (gmvPortfolio S) = 1 := by
  exact portGearing_gmvPortfolio_of_ne_zero (invQuadA_ne_zero hS)

/-- Expected return of `gmvPortfolio S` equals `invQuadB S α / invQuadA S`. -/
theorem portReturn_gmvPortfolio (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    portReturn α (gmvPortfolio S) = invQuadB S α / invQuadA S := by
  rw [gmvPortfolio_def, portReturn_smul_right, portReturn_def, ← invQuadB_def, div_eq_inv_mul]

/-- Variance of `gmvPortfolio S` equals `(invQuadA S)⁻¹` for positive definite `S`. -/
theorem portVariance_gmvPortfolio {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    portVariance S (gmvPortfolio S) = (invQuadA S)⁻¹ := by
  rw [gmvPortfolio_def, portVariance_smul, portVariance_inv_toEuclideanLin hS.isUnit,
    ← invQuadA_def]
  by_cases hA : invQuadA S = 0 <;> [simp [hA]; field_simp [hA]]

@[simp, grind =]
theorem gmvPortfolio_one : gmvPortfolio (1 : Matrix ι ι ℝ) = equalWeightPortfolio ι := by
  rw [gmvPortfolio_def, invQuadA_one, equalWeightPortfolio_def]; simp [Matrix.toEuclideanLin]

/-- The fully invested optimal risky (tangency) portfolio `θ_α = B⁻¹ S⁻¹ α`. -/
noncomputable def optimalRiskyPortfolio (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (invQuadB S α)⁻¹ • S⁻¹.toEuclideanLin α

theorem optimalRiskyPortfolio_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    optimalRiskyPortfolio S α = (invQuadB S α)⁻¹ • S⁻¹.toEuclideanLin α := by rfl

/-- For symmetric `S` with `invQuadB S α ≠ 0`, `optimalRiskyPortfolio S α` has gearing `1`. -/
theorem portGearing_optimalRiskyPortfolio {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    {α : EuclideanSpace ℝ ι} (hB : invQuadB S α ≠ 0) :
    portGearing (optimalRiskyPortfolio S α) = 1 := by
  rw [optimalRiskyPortfolio_def, portGearing_smul, portGearing_inv_toEuclideanLin hS,
    inv_mul_cancel₀ hB]

/-- Expected return of `optimalRiskyPortfolio S α` equals `invQuadC S α / invQuadB S α`. -/
theorem portReturn_optimalRiskyPortfolio (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    portReturn α (optimalRiskyPortfolio S α) = invQuadC S α / invQuadB S α := by
  rw [optimalRiskyPortfolio_def, portReturn_smul_right, portReturn_def, ← invQuadC_def,
    div_eq_inv_mul]

/-- Variance of `optimalRiskyPortfolio S α` equals `invQuadC S α / invQuadB S α ^ 2`. -/
theorem portVariance_optimalRiskyPortfolio {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) :
    portVariance S (optimalRiskyPortfolio S α) = invQuadC S α / invQuadB S α ^ 2 := by
  rw [optimalRiskyPortfolio_def, portVariance_smul, portVariance_inv_toEuclideanLin hS.isUnit,
    ← invQuadC_def, inv_pow, div_eq_inv_mul]

/-- When `0 < invQuadB S α`, the Sharpe ratio of `optimalRiskyPortfolio S α` is `√C`. -/
theorem sharpeRatio_optimalRiskyPortfolio {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hB : 0 < invQuadB S α) :
    sharpeRatio S α (optimalRiskyPortfolio S α) = Real.sqrt (invQuadC S α) := by
  have hα : α ≠ 0 := by rintro rfl; simp at hB
  have hC : 0 < invQuadC S α := invQuadC_pos hS hα
  rw [sharpeRatio_def, portReturn_optimalRiskyPortfolio, portStdDev_def,
    portVariance_optimalRiskyPortfolio hS, Real.sqrt_div hC.le, Real.sqrt_sq hB.le,
    div_div_div_cancel_right₀ hB.ne', Real.div_sqrt]

@[simp, grind =]
theorem optimalRiskyPortfolio_one (α : EuclideanSpace ℝ ι) :
    optimalRiskyPortfolio (1 : Matrix ι ι ℝ) α = sumNormalizedVec α := by
  rw [optimalRiskyPortfolio_def, invQuadB_one, sumNormalizedVec_def]
  simp [Matrix.toEuclideanLin]

/-- Cash-neutrality of the difference `gmvPortfolio S - optimalRiskyPortfolio S α`. -/
theorem portGearing_gmv_sub_optimalRisky [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hB : invQuadB S α ≠ 0) :
    portGearing (gmvPortfolio S - optimalRiskyPortfolio S α) = 0 := by
  rw [portGearing_sub, portGearing_gmvPortfolio hS,
    portGearing_optimalRiskyPortfolio hS.isHermitian hB, sub_self]

/-- The long-term equilibrium portfolio `θ_π = optimalRiskyPortfolio S π_view`. -/
noncomputable def equilibriumPortfolio (S : Matrix ι ι ℝ)
    (π_view : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  optimalRiskyPortfolio S π_view

theorem equilibriumPortfolio_def (S : Matrix ι ι ℝ) (π_view : EuclideanSpace ℝ ι) :
    equilibriumPortfolio S π_view = optimalRiskyPortfolio S π_view := by rfl

@[simp, grind =]
theorem equilibriumPortfolio_one (π_view : EuclideanSpace ℝ ι) :
    equilibriumPortfolio (1 : Matrix ι ι ℝ) π_view = sumNormalizedVec π_view := by
  exact optimalRiskyPortfolio_one π_view

/-! ### Unconstrained and Gearing-Constrained Optimal Portfolios (I–VIII) -/

/-- Unconstrained maximum-return portfolio under risk bound `σ₀`: `(σ₀ / √C) S⁻¹ α`. -/
noncomputable def optPortfolioI (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (σ₀ : ℝ) :
    EuclideanSpace ℝ ι := (σ₀ / Real.sqrt (invQuadC S α)) • S⁻¹.toEuclideanLin α

theorem optPortfolioI_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (σ₀ : ℝ) :
    optPortfolioI S α σ₀ = (σ₀ / Real.sqrt (invQuadC S α)) • S⁻¹.toEuclideanLin α := by rfl

/-- Unconstrained minimum-variance portfolio with target return `α₀`: `(α₀ / C) S⁻¹ α`. -/
noncomputable def optPortfolioII (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (α₀ : ℝ) :
    EuclideanSpace ℝ ι := (α₀ / invQuadC S α) • S⁻¹.toEuclideanLin α

theorem optPortfolioII_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (α₀ : ℝ) :
    optPortfolioII S α α₀ = (α₀ / invQuadC S α) • S⁻¹.toEuclideanLin α := by rfl

/-- Unconstrained mean-variance optimal portfolio with risk aversion `γ`: `γ⁻¹ S⁻¹ α`. -/
noncomputable def optPortfolioIII (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (γ : ℝ) :
    EuclideanSpace ℝ ι := γ⁻¹ • S⁻¹.toEuclideanLin α

theorem optPortfolioIII_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (γ : ℝ) :
    optPortfolioIII S α γ = γ⁻¹ • S⁻¹.toEuclideanLin α := by rfl

/-- Unconstrained Sharpe-optimal portfolio scaled to gearing `g₀`: `(g₀ / B) S⁻¹ α`. -/
noncomputable def optPortfolioIV (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ : ℝ) :
    EuclideanSpace ℝ ι := (g₀ / invQuadB S α) • S⁻¹.toEuclideanLin α

theorem optPortfolioIV_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ : ℝ) :
    optPortfolioIV S α g₀ = (g₀ / invQuadB S α) • S⁻¹.toEuclideanLin α := by rfl

theorem optPortfolioI_eq_smul_optimalRisky {S : Matrix ι ι ℝ} {α : EuclideanSpace ℝ ι}
    (σ₀ : ℝ) (hB : invQuadB S α ≠ 0) :
    optPortfolioI S α σ₀ =
      (σ₀ * invQuadB S α / Real.sqrt (invQuadC S α)) • optimalRiskyPortfolio S α := by
  rw [optPortfolioI_def, optimalRiskyPortfolio_def, smul_smul]; congr 1; field_simp [hB]

theorem optPortfolioII_eq_smul_optimalRisky {S : Matrix ι ι ℝ} {α : EuclideanSpace ℝ ι}
    (α₀ : ℝ) (hB : invQuadB S α ≠ 0) :
    optPortfolioII S α α₀ = (α₀ * invQuadB S α / invQuadC S α) • optimalRiskyPortfolio S α := by
  rw [optPortfolioII_def, optimalRiskyPortfolio_def, smul_smul]; congr 1; field_simp [hB]

theorem optPortfolioIII_eq_smul_optimalRisky {S : Matrix ι ι ℝ} {α : EuclideanSpace ℝ ι}
    (γ : ℝ) (hB : invQuadB S α ≠ 0) :
    optPortfolioIII S α γ = (invQuadB S α / γ) • optimalRiskyPortfolio S α := by
  rw [optPortfolioIII_def, optimalRiskyPortfolio_def, smul_smul]; congr 1; field_simp [hB]

theorem optPortfolioIV_eq_smul_optimalRisky (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι)
    (g₀ : ℝ) : optPortfolioIV S α g₀ = g₀ • optimalRiskyPortfolio S α := by
  rw [optPortfolioIV_def, optimalRiskyPortfolio_def, smul_smul, div_eq_mul_inv]

/-- Gearing-constrained maximum-return portfolio: `g₀ • optimalRiskyPortfolio S α`. -/
noncomputable def optPortfolioV (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ : ℝ) :
    EuclideanSpace ℝ ι := g₀ • optimalRiskyPortfolio S α

theorem optPortfolioV_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ : ℝ) :
    optPortfolioV S α g₀ = g₀ • optimalRiskyPortfolio S α := by rfl

/-- First two-fund separation portfolio `a⃗ = D⁻¹ S⁻¹ (C 1⃗ - B α)`. -/
noncomputable def twoFundA (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (invQuadD S α)⁻¹ • S⁻¹.toEuclideanLin (invQuadC S α • allOnes ι - invQuadB S α • α)

theorem twoFundA_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    twoFundA S α =
      (invQuadD S α)⁻¹ • S⁻¹.toEuclideanLin (invQuadC S α • allOnes ι - invQuadB S α • α) := by
  rfl

/-- Second two-fund separation portfolio `b⃗ = D⁻¹ S⁻¹ (A α - B 1⃗)`. -/
noncomputable def twoFundB (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (invQuadD S α)⁻¹ • S⁻¹.toEuclideanLin (invQuadA S • α - invQuadB S α • allOnes ι)

theorem twoFundB_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    twoFundB S α =
      (invQuadD S α)⁻¹ • S⁻¹.toEuclideanLin (invQuadA S • α - invQuadB S α • allOnes ι) := by
  rfl

theorem portGearing_twoFundA {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {α : EuclideanSpace ℝ ι}
    (hD : invQuadD S α ≠ 0) : portGearing (twoFundA S α) = 1 := by
  rw [twoFundA_def, map_sub, map_smul, map_smul, portGearing_smul, portGearing_sub,
    portGearing_smul, portGearing_smul, portGearing_def, portGearing_inv_toEuclideanLin hS,
    ← invQuadA_def, mul_comm (invQuadC S α), ← sq, ← invQuadD_def, inv_mul_cancel₀ hD]

theorem portReturn_twoFundA (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    portReturn α (twoFundA S α) = 0 := by
  rw [twoFundA_def, map_sub, map_smul, map_smul, portReturn_smul_right, portReturn_sub_right,
    portReturn_smul_right, portReturn_smul_right, portReturn_def, portReturn_def,
    ← invQuadB_def, ← invQuadC_def]
  ring

theorem portGearing_twoFundB {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (α : EuclideanSpace ℝ ι) :
    portGearing (twoFundB S α) = 0 := by
  rw [twoFundB_def, map_sub, map_smul, map_smul, portGearing_smul, portGearing_sub,
    portGearing_smul, portGearing_smul, portGearing_inv_toEuclideanLin hS, portGearing_def,
    ← invQuadA_def]
  ring

theorem portReturn_twoFundB (S : Matrix ι ι ℝ) {α : EuclideanSpace ℝ ι}
    (hD : invQuadD S α ≠ 0) : portReturn α (twoFundB S α) = 1 := by
  rw [twoFundB_def, map_sub, map_smul, map_smul, portReturn_smul_right, portReturn_sub_right,
    portReturn_smul_right, portReturn_smul_right, portReturn_def, portReturn_def,
    ← invQuadC_def, ← invQuadB_def, ← sq, ← invQuadD_def, inv_mul_cancel₀ hD]

/-- Auxiliary pre-image vector `z⃗ = ((g₀ C - α_p B) / D) 1⃗ + ((α_p A - g₀ B) / D) α`. -/
noncomputable def gearingVecZ (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ α_p : ℝ) :
    EuclideanSpace ℝ ι :=
  ((g₀ * invQuadC S α - α_p * invQuadB S α) / invQuadD S α) • allOnes ι +
    ((α_p * invQuadA S - g₀ * invQuadB S α) / invQuadD S α) • α

theorem gearingVecZ_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ α_p : ℝ) :
    gearingVecZ S α g₀ α_p =
      ((g₀ * invQuadC S α - α_p * invQuadB S α) / invQuadD S α) • allOnes ι +
        ((α_p * invQuadA S - g₀ * invQuadB S α) / invQuadD S α) • α := by rfl

@[simp, grind =]
theorem gearingVecZ_apply (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ α_p : ℝ) (i : ι) :
    gearingVecZ S α g₀ α_p i =
      (g₀ * invQuadC S α - α_p * invQuadB S α) / invQuadD S α +
        (α_p * invQuadA S - g₀ * invQuadB S α) / invQuadD S α * α i := by simp [gearingVecZ_def]

/-- Optimal risky-portfolio weight `ω = (B / D) (α_p A - g₀ B)` in gearing-constrained
minimum-variance optimization. -/
noncomputable def optWeightOmega (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ α_p : ℝ) : ℝ :=
  (invQuadB S α / invQuadD S α) * (α_p * invQuadA S - g₀ * invQuadB S α)

theorem optWeightOmega_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ α_p : ℝ) :
    optWeightOmega S α g₀ α_p =
      (invQuadB S α / invQuadD S α) * (α_p * invQuadA S - g₀ * invQuadB S α) := by rfl

/-- Gearing-constrained minimum-variance portfolio `θ*_6 = S⁻¹ z⃗` with gearing `g₀` and
target return `α_p`. -/
noncomputable def optPortfolioVI (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ α_p : ℝ) :
    EuclideanSpace ℝ ι := S⁻¹.toEuclideanLin (gearingVecZ S α g₀ α_p)

theorem optPortfolioVI_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ α_p : ℝ) :
    optPortfolioVI S α g₀ α_p = S⁻¹.toEuclideanLin (gearingVecZ S α g₀ α_p) := by rfl

/-- Two-fund separation decomposition `optPortfolioVI S α g₀ α_p = g₀ • a⃗ + α_p • b⃗`. -/
theorem optPortfolioVI_eq_twoFund (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ α_p : ℝ) :
    optPortfolioVI S α g₀ α_p = g₀ • twoFundA S α + α_p • twoFundB S α := by
  rw [optPortfolioVI_def, gearingVecZ_def, twoFundA_def, twoFundB_def]
  simp only [map_add, map_sub, map_smul, smul_sub, smul_smul]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem portGearing_optPortfolioVI {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    {α : EuclideanSpace ℝ ι} (hD : invQuadD S α ≠ 0) (g₀ α_p : ℝ) :
    portGearing (optPortfolioVI S α g₀ α_p) = g₀ := by
  rw [optPortfolioVI_eq_twoFund, portGearing_add, portGearing_smul, portGearing_smul,
    portGearing_twoFundA hS hD, portGearing_twoFundB hS]; ring

theorem portReturn_optPortfolioVI (S : Matrix ι ι ℝ)
    {α : EuclideanSpace ℝ ι} (hD : invQuadD S α ≠ 0) (g₀ α_p : ℝ) :
    portReturn α (optPortfolioVI S α g₀ α_p) = α_p := by
  rw [optPortfolioVI_eq_twoFund, portReturn_add_right, portReturn_smul_right,
    portReturn_smul_right, portReturn_twoFundA S, portReturn_twoFundB S hD]; ring

/-- Decomposition of `optPortfolioVI` into `gmvPortfolio` and `optimalRiskyPortfolio`. -/
theorem optPortfolioVI_eq_gmv_optimalRisky {S : Matrix ι ι ℝ} {α : EuclideanSpace ℝ ι}
    (hA : invQuadA S ≠ 0) (hB : invQuadB S α ≠ 0) (hD : invQuadD S α ≠ 0) (g₀ α_p : ℝ) :
    optPortfolioVI S α g₀ α_p =
      (g₀ - optWeightOmega S α g₀ α_p) • gmvPortfolio S +
        optWeightOmega S α g₀ α_p • optimalRiskyPortfolio S α := by
  have hc1 : (g₀ * invQuadC S α - α_p * invQuadB S α) / invQuadD S α =
      (g₀ - optWeightOmega S α g₀ α_p) * (invQuadA S)⁻¹ := by
    rw [optWeightOmega_def, ← div_eq_mul_inv]
    field_simp [hA, hD]
    rw [invQuadD_def]; ring
  have hc2 : (α_p * invQuadA S - g₀ * invQuadB S α) / invQuadD S α =
      optWeightOmega S α g₀ α_p * (invQuadB S α)⁻¹ := by
    rw [optWeightOmega_def, ← div_eq_mul_inv]; field_simp [hB]
  rw [optPortfolioVI_def, gearingVecZ_def, map_add, map_smul, map_smul, hc1, hc2,
    gmvPortfolio_def, optimalRiskyPortfolio_def, smul_smul, smul_smul]

/-- Optimal risky-portfolio weight `μ = γ⁻¹ B` in gearing-constrained mean-variance choice. -/
noncomputable def optWeightMu (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (γ : ℝ) : ℝ :=
  γ⁻¹ * invQuadB S α

theorem optWeightMu_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (γ : ℝ) :
    optWeightMu S α γ = γ⁻¹ * invQuadB S α := by rfl

/-- Auxiliary pre-image vector `w⃗ = ((g₀ - γ⁻¹ B) / A) 1⃗ + γ⁻¹ α` for optimization VII. -/
noncomputable def gearingVecW (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (γ g₀ : ℝ) :
    EuclideanSpace ℝ ι :=
  ((g₀ - γ⁻¹ * invQuadB S α) / invQuadA S) • allOnes ι + γ⁻¹ • α

theorem gearingVecW_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (γ g₀ : ℝ) :
    gearingVecW S α γ g₀ =
      ((g₀ - γ⁻¹ * invQuadB S α) / invQuadA S) • allOnes ι + γ⁻¹ • α := by rfl

@[simp, grind =]
theorem gearingVecW_apply (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (γ g₀ : ℝ) (i : ι) :
    gearingVecW S α γ g₀ i =
      (g₀ - γ⁻¹ * invQuadB S α) / invQuadA S + γ⁻¹ * α i := by simp [gearingVecW_def]

/-- Gearing-constrained mean-variance portfolio `θ*_7 = (g₀ - γ⁻¹ B) θ_0 + γ⁻¹ S⁻¹ α`. -/
noncomputable def optPortfolioVII (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (γ g₀ : ℝ) :
    EuclideanSpace ℝ ι :=
  (g₀ - γ⁻¹ * invQuadB S α) • gmvPortfolio S + γ⁻¹ • S⁻¹.toEuclideanLin α

theorem optPortfolioVII_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (γ g₀ : ℝ) :
    optPortfolioVII S α γ g₀ =
      (g₀ - γ⁻¹ * invQuadB S α) • gmvPortfolio S + γ⁻¹ • S⁻¹.toEuclideanLin α := by rfl

/-- `optPortfolioVII S α γ g₀` equals `S⁻¹.toEuclideanLin (gearingVecW S α γ g₀)`. -/
theorem optPortfolioVII_eq_inv_gearingVecW (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι)
    (γ g₀ : ℝ) : optPortfolioVII S α γ g₀ = S⁻¹.toEuclideanLin (gearingVecW S α γ g₀) := by
  rw [optPortfolioVII_def, gearingVecW_def, gmvPortfolio_def, map_add, map_smul, map_smul,
    smul_smul, div_eq_mul_inv]

/-- Decomposition of `optPortfolioVII` into `gmvPortfolio` and `optimalRiskyPortfolio`. -/
theorem optPortfolioVII_eq_gmv_optimalRisky {S : Matrix ι ι ℝ} {α : EuclideanSpace ℝ ι}
    (hB : invQuadB S α ≠ 0) (γ g₀ : ℝ) :
    optPortfolioVII S α γ g₀ =
      (g₀ - optWeightMu S α γ) • gmvPortfolio S +
        optWeightMu S α γ • optimalRiskyPortfolio S α := by
  rw [optPortfolioVII_def, optWeightMu_def, optimalRiskyPortfolio_def, smul_smul, mul_assoc,
    mul_inv_cancel₀ hB, mul_one]

theorem portGearing_optPortfolioVII [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) (γ g₀ : ℝ) : portGearing (optPortfolioVII S α γ g₀) = g₀ := by
  rw [optPortfolioVII_def, portGearing_add, portGearing_smul, portGearing_smul,
    portGearing_gmvPortfolio hS, portGearing_inv_toEuclideanLin hS.isHermitian]; ring

/-- Gearing-constrained Sharpe-optimal portfolio: `g₀ • optimalRiskyPortfolio S α`. -/
noncomputable def optPortfolioVIII (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ : ℝ) :
    EuclideanSpace ℝ ι := g₀ • optimalRiskyPortfolio S α

theorem optPortfolioVIII_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ : ℝ) :
    optPortfolioVIII S α g₀ = g₀ • optimalRiskyPortfolio S α := by rfl

theorem optPortfolioVIII_eq_optPortfolioV (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι)
    (g₀ : ℝ) : optPortfolioVIII S α g₀ = optPortfolioV S α g₀ := by rfl

/-! ### Diversity-Constrained Portfolio and Angle-Shrunk Covariance -/

/-- Optimal portfolio `(l₁ I + γ S)⁻¹ (α + l₂ 1⃗)` under quadratic diversity and linear gearing
constraints. -/
noncomputable def diversityOptPortfolio (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι)
    (γ l₁ l₂ : ℝ) : EuclideanSpace ℝ ι :=
  (diversityRegCov S γ l₁)⁻¹.toEuclideanLin (α + l₂ • allOnes ι)

theorem diversityOptPortfolio_def (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (γ l₁ l₂ : ℝ) :
    diversityOptPortfolio S α γ l₁ l₂ =
      (diversityRegCov S γ l₁)⁻¹.toEuclideanLin (α + l₂ • allOnes ι) := by rfl

/-- The `α`-angle shrunk covariance matrix `(k / cos φ) I + (1 - k / cos φ) S`. -/
noncomputable def angleShrunkCov (S : Matrix ι ι ℝ) (α θ : EuclideanSpace ℝ ι) (k : ℝ) :
    Matrix ι ι ℝ := shrunkCov S (k / alphaCos α θ)

theorem angleShrunkCov_def (S : Matrix ι ι ℝ) (α θ : EuclideanSpace ℝ ι) (k : ℝ) :
    angleShrunkCov S α θ k = shrunkCov S (k / alphaCos α θ) := by rfl

@[simp, grind =]
theorem angleShrunkCov_apply (S : Matrix ι ι ℝ) (α θ : EuclideanSpace ℝ ι) (k : ℝ) (i j : ι) :
    angleShrunkCov S α θ k i j =
      (k / alphaCos α θ) * (1 : Matrix ι ι ℝ) i j + (1 - k / alphaCos α θ) * S i j := by rfl

@[simp, grind =]
theorem angleShrunkCov_zero (S : Matrix ι ι ℝ) (α θ : EuclideanSpace ℝ ι) :
    angleShrunkCov S α θ 0 = S := by simp [angleShrunkCov_def]

theorem angleShrunkCov_self_alphaCos (S : Matrix ι ι ℝ) {α θ : EuclideanSpace ℝ ι}
    (hcos : alphaCos α θ ≠ 0) : angleShrunkCov S α θ (alphaCos α θ) = 1 := by
  rw [angleShrunkCov_def, div_self hcos, shrunkCov_one]

end CovariancePortfolios

end Papers.arxiv_2107_06194
