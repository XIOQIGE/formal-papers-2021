module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Risk Estimation in the Normal Means Problem via Coupled Bootstrap
   Techniques", arXiv:2111.09447 (v3), https://arxiv.org/abs/2111.09447. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Papers.arxiv_2111_09447.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Calculus.Gradient

/-!
# Structured Errors, Bregman Divergences, and Bootstrap Regression Slopes

Extensions of the coupled bootstrap risk estimator beyond the isotropic squared-error normal means
model, together with the exact ordinary-least-squares (OLS) algebraic characterization of
Breiman's and Ye's parametric bootstrap covariance estimators, formalized under standard Lean
axioms:

1. **Bootstrap covariance & OLS regression-slope identities**: centered noise-increment formulas
   relating `bootstrapSampleCov`, `breimanSampleCov`, and `yeSampleVar`, equivalence of Ye's ratio
   `bootstrapSampleCov / yeSampleVar` with the centered simple-linear-regression slope of fitted
   values onto bootstrap noise increments, and exact orthogonal residual decomposition proving
   unique least-squares optimality when `yeSampleVar ≠ 0`.
2. **Structured Gaussian errors and generalized quadratic loss**: Mahalanobis-type quadratic form
   `quadNormSq A x = ⟪x, A⁻¹.toEuclideanLin x⟫`, precision-matrix inversion under `A.PosDef`,
   the three-point quadratic-form identity, marginal laws and Gaussian independence of structured
   coupled-bootstrap draws `(Y^{*b}, Y^{\dagger b})`, unbiasedness of `cbEstimatorStructured` for
   `elevatedRiskStructured`, and isotropic reductions recovering `cbEstimator` and `elevatedRisk`.
3. **Bregman divergence three-point identities and coupled bootstrap**: Hilbert-space gradient
   representation of `bregmanDivergence`, squared-norm and structured-quadratic specializations,
   expected Bregman prediction error `bregmanPredictionError`, a Gaussian counterexample refuting
   the uncomposed-gradient display, the repaired Bregman three-point identity, and unbiasedness of
   the three-criteria Bregman coupled-bootstrap estimator.

## Main declarations

- `bootstrapSampleCov_eq_centered_increment`, `bootstrapSampleCov_eq_breimanSampleCov_sub`,
  `yeSampleVar_eq_centered_increment_sq`, `bootstrapSampleCov_div_yeSampleVar_eq_ols_slope`,
  `ye_ols_sum_sq_eq_add`, `ye_ols_sum_sq_le`, `ye_ols_sum_sq_eq_iff`
- `quadNormSq`, `quadNormSq_one`, `quadNormSq_nonneg`, `quadNormSq_pos_of_ne_zero`,
  `quadNormSq_inv_of_posDef`, `exists_posSemidef_diag_inv_eq_zero`
- `three_point_quadNormSq_sub`, `three_point_quadNormSq_sub_of_iIndepFun`,
  `three_point_quadNormSq_iid`
- `elevatedStructuredLaw`, `elevatedRiskStructured`, `cbEstimatorStructured`,
  `hasLaw_bootstrapDraw_structured`, `hasLaw_coupledDraw_structured`,
  `indepFun_bootstrapDraw_coupledDraw_structured`, `predictionErrorStructured_eq_risk_add`,
  `integral_cbEstimatorStructured_eq`, `cbEstimatorStructured_one_smul_one`,
  `cbEstimatorStructured_smul_one_self`
- `bregmanDivergence_eq_sub_inner_gradient`, `bregmanDivergence_norm_sq`,
  `bregmanDivergence_quadNormSq`, `bregmanPredictionError`, `bregmanPredictionError_norm_sq`,
  `exists_three_point_bregman_uncomposed_gradient_ne`,
  `integrable_bregmanDivergence_comp_of_indepFun`, `three_point_bregman_sub`,
  `three_point_bregman_sub_of_iIndepFun`, `three_point_bregman_iid`,
  `bregmanCoupledEstimator`, `integral_bregmanDivergence_coupled_eq`,
  `integral_bregmanCoupledEstimator_eq`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_toarxiv.tex`): Sections
  6.1–6.2 & Appendix A (`\label{app:by_estimators}`, `\eqref{eq:data_model_sig}`,
  `\eqref{eq:three_point_a1}`, `\eqref{eq:three_point_a2}`, `\eqref{eq:cb_bootstrap_sig}`,
  `\eqref{eq:cb_risk_sig}`,
  `\eqref{eq:err_bregman}`, `\eqref{eq:three_point_breg1}`,
  `\eqref{eq:three_point_breg2}`).

## Formalization Notes

- In `arXiv:2111.09447v3`, equation `\eqref{eq:three_point_breg1}`
  writes `⟪E[∇φ(U)], E[W] - E[V]⟫` with `∇φ` evaluated at `U` rather than at `g(U)`. Because the
  linear term in `D_φ(a, g(U)) = φ(a) - φ(g(U)) - ⟪∇φ(g(U)), a - g(U)⟫` linearizes `φ` around
  `g(U)`, the uncomposed display fails even for `φ(x) = ‖x‖_2^2`, `g = 0`, and independent Gaussian
  vectors `U, V, W` on `ℝ^1` (`exists_three_point_bregman_uncomposed_gradient_ne`, where the left
  side equals `-1` and the uncomposed right side equals `1`). Replacing `∇φ(U)` by `∇φ(g(U))`
  restores the exact identity (`three_point_bregman_sub`), while the equal-mean specialization
  `\eqref{eq:three_point_breg2}` (`three_point_bregman_iid`) is unaffected because `E[W] - E[V]`
  vanishes. In the prose following `\eqref{eq:three_point_breg2}`, unbiasedness for
  `E[D_φ(Ỹ^{*b}, g(Y^{*b}))]` holds after including the `g`-independent offset
  `φ(Y^{*b}) - φ(Y^{\dagger b})` from `\eqref{eq:three_point_breg2}`.
- In `arXiv:2111.09447v3` Section 6.1, the paper defines `‖x‖_A^2 = x^T A⁻¹ x` for a "positive
  semidefinite matrix `A`". On singular positive semidefinite matrices such as `A = diag(1, 0)`,
  `A⁻¹` is undefined (and Lean's totalized matrix inverse satisfies `A⁻¹ = 0`, collapsing
  `quadNormSq A` identically to `0`; see `exists_posSemidef_diag_inv_eq_zero`). Accordingly, the
  structured-quadratic statements require `A.PosDef` (or invertibility `IsUnit A.det` alongside
  `A.IsHermitian` in `bregmanDivergence_quadNormSq`), while `S.PosSemidef` remains valid for the
  noise covariance `S`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2111_09447

/-! ### 1. Bootstrap covariance centering and Ye's OLS regression-slope equivalence -/

section BootstrapRegressionSlope

variable {Ω : Type*} {n B : ℕ}

private lemma sum_sub_mean_eq_zero {B : ℕ} (hB : 0 < B) (d : Fin B → ℝ) :
    ∑ b : Fin B, (d b - (B : ℝ)⁻¹ * ∑ c : Fin B, d c) = 0 := by
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hB0, one_mul, sub_self]

private lemma sum_centered_mul_centered_eq {B : ℕ} (hB : 0 < B) (d u : Fin B → ℝ) :
    ∑ b : Fin B,
        (d b - (B : ℝ)⁻¹ * ∑ c : Fin B, d c) * (u b - (B : ℝ)⁻¹ * ∑ c : Fin B, u c) =
      ∑ b : Fin B, (d b - (B : ℝ)⁻¹ * ∑ c : Fin B, d c) * u b := by
  have hpt (b : Fin B) :
      (d b - (B : ℝ)⁻¹ * ∑ c : Fin B, d c) * (u b - (B : ℝ)⁻¹ * ∑ c : Fin B, u c) =
        (d b - (B : ℝ)⁻¹ * ∑ c : Fin B, d c) * u b -
          (d b - (B : ℝ)⁻¹ * ∑ c : Fin B, d c) * ((B : ℝ)⁻¹ * ∑ c : Fin B, u c) :=
    mul_sub _ _ _
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_sub_mean_eq_zero hB, zero_mul,
    sub_zero]

private lemma bootstrapDraw_sub_mean_eq_increment {B : ℕ} (hB : 0 < B) (α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (b : Fin B) (i : Fin n) (x : Ω) :
    bootstrapDraw α Y ω b x i - bootstrapMeanCoord α Y ω i x =
      (bootstrapDraw α Y ω b x i - Y x i) -
        (B : ℝ)⁻¹ * ∑ c : Fin B, (bootstrapDraw α Y ω c x i - Y x i) := by
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  rw [bootstrapMeanCoord_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hB0]; ring

/-- Centered noise-increment representation of `bootstrapSampleCov`: subtracting `Y_i` from each
draw `Y_i^{*b}` and from the bootstrap coordinate mean leaves the empirical covariance unchanged.
-/
theorem bootstrapSampleCov_eq_centered_increment (hB : 0 < B) (α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (i : Fin n) (x : Ω) :
    bootstrapSampleCov α Y ω g i x =
      ((B : ℝ) - 1)⁻¹ * ∑ b : Fin B,
        ((bootstrapDraw α Y ω b x i - Y x i) -
          (B : ℝ)⁻¹ * ∑ c : Fin B, (bootstrapDraw α Y ω c x i - Y x i)) *
          g (bootstrapDraw α Y ω b x) i := by
  rw [bootstrapSampleCov_apply]
  congr 1
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [bootstrapDraw_sub_mean_eq_increment hB]

/-- Algebraic difference between the empirical bootstrap covariance `bootstrapSampleCov` and
Breiman's uncentered noise-increment inner product `breimanSampleCov`. -/
theorem bootstrapSampleCov_eq_breimanSampleCov_sub (hB : 0 < B) (α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (i : Fin n) (x : Ω) :
    bootstrapSampleCov α Y ω g i x =
      breimanSampleCov α Y ω g i x -
        ((B : ℝ) - 1)⁻¹ *
          ((B : ℝ)⁻¹ * ∑ c : Fin B, (bootstrapDraw α Y ω c x i - Y x i)) *
          ∑ b : Fin B, g (bootstrapDraw α Y ω b x) i := by
  rw [bootstrapSampleCov_eq_centered_increment hB, breimanSampleCov_apply]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Centered noise-increment representation of Ye's bootstrap variance `yeSampleVar`. -/
theorem yeSampleVar_eq_centered_increment_sq (hB : 0 < B) (α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (i : Fin n) (x : Ω) :
    yeSampleVar α Y ω i x =
      ((B : ℝ) - 1)⁻¹ * ∑ b : Fin B,
        ((bootstrapDraw α Y ω b x i - Y x i) -
          (B : ℝ)⁻¹ * ∑ c : Fin B, (bootstrapDraw α Y ω c x i - Y x i)) ^ 2 := by
  rw [yeSampleVar_apply]
  congr 1
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [bootstrapDraw_sub_mean_eq_increment hB]

/-- Equivalence between Ye's variance-normalized bootstrap covariance ratio
`bootstrapSampleCov / yeSampleVar` and the centered ordinary-least-squares (OLS) regression slope
of fitted values `{g_i(Y^{*b})}_{b=1}^B` onto bootstrap noise increments
`{Y_i^{*b} - Y_i}_{b=1}^B` for `2 ≤ B`. -/
theorem bootstrapSampleCov_div_yeSampleVar_eq_ols_slope (hB : 2 ≤ B) (α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (i : Fin n) (x : Ω) :
    bootstrapSampleCov α Y ω g i x / yeSampleVar α Y ω i x =
      (∑ b : Fin B,
        ((bootstrapDraw α Y ω b x i - Y x i) -
          (B : ℝ)⁻¹ * ∑ c : Fin B, (bootstrapDraw α Y ω c x i - Y x i)) *
        (g (bootstrapDraw α Y ω b x) i -
          (B : ℝ)⁻¹ * ∑ c : Fin B, g (bootstrapDraw α Y ω c x) i)) /
      ∑ b : Fin B,
        ((bootstrapDraw α Y ω b x i - Y x i) -
          (B : ℝ)⁻¹ * ∑ c : Fin B, (bootstrapDraw α Y ω c x i - Y x i)) ^ 2 := by
  have hB_pos : 0 < B := by omega
  have hB1 : ((B : ℝ) - 1)⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_
    have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  rw [bootstrapSampleCov_eq_centered_increment hB_pos, yeSampleVar_eq_centered_increment_sq hB_pos,
    ← sum_centered_mul_centered_eq hB_pos, mul_div_mul_left _ _ hB1]

/-- Exact orthogonal decomposition of the simple-linear-regression residual sum of squares of
`{g_i(Y^{*b})}_{b=1}^B` onto `{Y_i^{*b} - Y_i}_{b=1}^B` around Ye's slope
`bootstrapSampleCov / yeSampleVar` and the corresponding intercept when `2 ≤ B` and
`yeSampleVar ≠ 0`. -/
theorem ye_ols_sum_sq_eq_add (hB : 2 ≤ B) (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (i : Fin n) (x : Ω) (hvar : yeSampleVar α Y ω i x ≠ 0) (β₀ β₁ : ℝ) :
    let d : Fin B → ℝ := fun b ↦ bootstrapDraw α Y ω b x i - Y x i
    let u : Fin B → ℝ := fun b ↦ g (bootstrapDraw α Y ω b x) i
    let dbar : ℝ := (B : ℝ)⁻¹ * ∑ c : Fin B, d c
    let ubar : ℝ := (B : ℝ)⁻¹ * ∑ c : Fin B, u c
    let β₁_hat : ℝ := bootstrapSampleCov α Y ω g i x / yeSampleVar α Y ω i x
    let β₀_hat : ℝ := ubar - β₁_hat * dbar
    ∑ b : Fin B, (u b - β₀ - β₁ * d b) ^ 2 =
      (∑ b : Fin B, (u b - β₀_hat - β₁_hat * d b) ^ 2) +
        (B : ℝ) * (β₀ - (ubar - β₁ * dbar)) ^ 2 +
        (β₁ - β₁_hat) ^ 2 * ∑ b : Fin B, (d b - dbar) ^ 2 := by
  intro d u dbar ubar β₁_hat β₀_hat
  have hB_pos : 0 < B := by omega
  let δ : Fin B → ℝ := fun b ↦ d b - dbar
  let r : Fin B → ℝ := fun b ↦ u b - β₀_hat - β₁_hat * d b
  have hden_ne : ∑ b : Fin B, δ b ^ 2 ≠ 0 := by
    intro h0
    apply hvar
    rw [yeSampleVar_eq_centered_increment_sq hB_pos]
    change ((B : ℝ) - 1)⁻¹ * ∑ b : Fin B, δ b ^ 2 = 0
    rw [h0, mul_zero]
  have hβ₁ : β₁_hat * ∑ b : Fin B, δ b ^ 2 = ∑ b : Fin B, δ b * (u b - ubar) := by
    have hsl := bootstrapSampleCov_div_yeSampleVar_eq_ols_slope hB α Y ω g i x
    change β₁_hat = (∑ b : Fin B, δ b * (u b - ubar)) / ∑ b : Fin B, δ b ^ 2 at hsl
    rw [hsl, div_mul_cancel₀ _ hden_ne]
  have hr_eq (b : Fin B) : r b = (u b - ubar) - β₁_hat * δ b := by
    simp only [r, β₀_hat, δ]; ring
  have hδ_sum : ∑ b : Fin B, δ b = 0 := sum_sub_mean_eq_zero hB_pos d
  have hu_sum : ∑ b : Fin B, (u b - ubar) = 0 := sum_sub_mean_eq_zero hB_pos u
  have hr_sum : ∑ b : Fin B, r b = 0 := by
    simp_rw [hr_eq]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum, hδ_sum, mul_zero, sub_self]
  have hrδ_sum : ∑ b : Fin B, r b * δ b = 0 := by
    have hpt (b : Fin B) : r b * δ b = δ b * (u b - ubar) - β₁_hat * δ b ^ 2 := by
      rw [hr_eq]; ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hβ₁, sub_self]
  let c₀ : ℝ := (ubar - β₁ * dbar) - β₀
  let c₁ : ℝ := β₁_hat - β₁
  have hdecomp (b : Fin B) :
      (u b - β₀ - β₁ * d b) ^ 2 =
        r b ^ 2 + c₀ ^ 2 + c₁ ^ 2 * δ b ^ 2 +
          (2 * c₀ * r b + 2 * c₀ * c₁ * δ b + 2 * c₁ * (r b * δ b)) := by
    have hlin : u b - β₀ - β₁ * d b = r b + c₀ + c₁ * δ b := by
      simp only [r, c₀, c₁, β₀_hat, δ]; ring
    rw [hlin]; ring
  simp_rw [hdecomp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    hr_sum, hδ_sum, hrδ_sum]
  simp only [c₀, c₁, δ, r, mul_zero, add_zero]; ring

/-- Ye's ratio `bootstrapSampleCov / yeSampleVar` (paired with the centered intercept) minimizes
the ordinary-least-squares objective `∑ b, (g_i(Y^{*b}) - β₀ - β₁ * (Y_i^{*b} - Y_i)) ^ 2` over all
`(β₀, β₁) : ℝ × ℝ` when `2 ≤ B` and `yeSampleVar ≠ 0`. -/
theorem ye_ols_sum_sq_le (hB : 2 ≤ B) (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (i : Fin n) (x : Ω) (hvar : yeSampleVar α Y ω i x ≠ 0) (β₀ β₁ : ℝ) :
    let d : Fin B → ℝ := fun b ↦ bootstrapDraw α Y ω b x i - Y x i
    let u : Fin B → ℝ := fun b ↦ g (bootstrapDraw α Y ω b x) i
    let β₁_hat : ℝ := bootstrapSampleCov α Y ω g i x / yeSampleVar α Y ω i x
    let β₀_hat : ℝ := ((B : ℝ)⁻¹ * ∑ c : Fin B, u c) -
      β₁_hat * ((B : ℝ)⁻¹ * ∑ c : Fin B, d c)
    ∑ b : Fin B, (u b - β₀_hat - β₁_hat * d b) ^ 2 ≤
      ∑ b : Fin B, (u b - β₀ - β₁ * d b) ^ 2 := by
  intro d u β₁_hat β₀_hat
  rw [ye_ols_sum_sq_eq_add hB α Y ω g i x hvar β₀ β₁]
  have h1 : 0 ≤ (B : ℝ) *
      (β₀ - (((B : ℝ)⁻¹ * ∑ c : Fin B, u c) - β₁ * ((B : ℝ)⁻¹ * ∑ c : Fin B, d c))) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg B) (sq_nonneg _)
  have h2 : 0 ≤ (β₁ - β₁_hat) ^ 2 *
      ∑ b : Fin B, (d b - (B : ℝ)⁻¹ * ∑ c : Fin B, d c) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Uniqueness of Ye's OLS minimizer when `2 ≤ B` and `yeSampleVar ≠ 0`: any `(β₀, β₁)` achieving
the minimum residual sum of squares equals `(β₀_hat, bootstrapSampleCov / yeSampleVar)`. -/
theorem ye_ols_sum_sq_eq_iff (hB : 2 ≤ B) (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (i : Fin n) (x : Ω) (hvar : yeSampleVar α Y ω i x ≠ 0) (β₀ β₁ : ℝ) :
    let d : Fin B → ℝ := fun b ↦ bootstrapDraw α Y ω b x i - Y x i
    let u : Fin B → ℝ := fun b ↦ g (bootstrapDraw α Y ω b x) i
    let β₁_hat : ℝ := bootstrapSampleCov α Y ω g i x / yeSampleVar α Y ω i x
    let β₀_hat : ℝ := ((B : ℝ)⁻¹ * ∑ c : Fin B, u c) -
      β₁_hat * ((B : ℝ)⁻¹ * ∑ c : Fin B, d c)
    ∑ b : Fin B, (u b - β₀ - β₁ * d b) ^ 2 =
        ∑ b : Fin B, (u b - β₀_hat - β₁_hat * d b) ^ 2 ↔
      β₀ = β₀_hat ∧ β₁ = β₁_hat := by
  intro d u β₁_hat β₀_hat
  have hB_pos : 0 < B := by omega
  have hB_cast_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  let dbar : ℝ := (B : ℝ)⁻¹ * ∑ c : Fin B, d c
  let ubar : ℝ := (B : ℝ)⁻¹ * ∑ c : Fin B, u c
  have hden_pos : 0 < ∑ b : Fin B, (d b - dbar) ^ 2 := by
    have hnonneg : 0 ≤ ∑ b : Fin B, (d b - dbar) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnonneg fun h0 ↦ hvar ?_
    rw [yeSampleVar_eq_centered_increment_sq hB_pos]
    change ((B : ℝ) - 1)⁻¹ * ∑ b : Fin B, (d b - dbar) ^ 2 = 0
    rw [← h0, mul_zero]
  rw [ye_ols_sum_sq_eq_add hB α Y ω g i x hvar β₀ β₁]
  constructor
  · intro heq
    have h1 : 0 ≤ (B : ℝ) * (β₀ - (ubar - β₁ * dbar)) ^ 2 :=
      mul_nonneg hB_cast_pos.le (sq_nonneg _)
    have h2 : 0 ≤ (β₁ - β₁_hat) ^ 2 * ∑ b : Fin B, (d b - dbar) ^ 2 :=
      mul_nonneg (sq_nonneg _) hden_pos.le
    have hβ₁_sq : (β₁ - β₁_hat) ^ 2 = 0 := by nlinarith
    have hβ₁_eq : β₁ = β₁_hat := sub_eq_zero.mp (sq_eq_zero_iff.mp hβ₁_sq)
    have hβ₀_sq : (β₀ - (ubar - β₁ * dbar)) ^ 2 = 0 := by nlinarith
    have hβ₀_eq : β₀ = β₀_hat := by
      have := sub_eq_zero.mp (sq_eq_zero_iff.mp hβ₀_sq)
      rw [hβ₁_eq] at this; exact this
    exact ⟨hβ₀_eq, hβ₁_eq⟩
  · rintro ⟨h0, h1⟩
    rw [h0, h1]
    dsimp only [β₀_hat, ubar, dbar]
    ring

end BootstrapRegressionSlope

/-! ### 2. Structured Gaussian errors and generalized quadratic loss -/

section StructuredErrors

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n B : ℕ}

/-- Generalized quadratic form `‖x‖_A^2 = x^T A⁻¹ x = ⟪x, A⁻¹ x⟫` associated with a matrix
`A ∈ ℝ^{n × n}`. When `A` is positive definite, `A` is invertible and `quadNormSq A` is the
squared Mahalanobis norm induced by precision matrix `A⁻¹`. -/
def quadNormSq (A : Matrix (Fin n) (Fin n) ℝ) (x : Euc n) : ℝ :=
  ⟪x, A⁻¹.toEuclideanLin x⟫

theorem quadNormSq_def (A : Matrix (Fin n) (Fin n) ℝ) :
    quadNormSq A = fun x ↦ ⟪x, A⁻¹.toEuclideanLin x⟫ := by rfl

@[simp, grind =] theorem quadNormSq_apply (A : Matrix (Fin n) (Fin n) ℝ) (x : Euc n) :
    quadNormSq A x = ⟪x, A⁻¹.toEuclideanLin x⟫ := by rfl

/-- Coordinate `dotProduct` / `mulVec` representation `x^T A⁻¹ x` of `quadNormSq A x`. -/
theorem quadNormSq_eq_dotProduct_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (x : Euc n) :
    quadNormSq A x = x.ofLp ⬝ᵥ A⁻¹ *ᵥ x.ofLp := by
  rw [quadNormSq_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.toLpLin_apply, dotProduct_comm]

/-- At the identity matrix `A = 1`, `quadNormSq 1 x` reduces to the squared Euclidean norm
`‖x‖ ^ 2`. -/
theorem quadNormSq_one (x : Euc n) : quadNormSq (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖x‖ ^ 2 := by
  rw [quadNormSq_apply, inv_one, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]

/-- At a nonzero isotropic matrix `c • 1`, `quadNormSq (c • 1) x = c⁻¹ * ‖x‖ ^ 2`. -/
theorem quadNormSq_smul_one {c : ℝ} (hc : c ≠ 0) (x : Euc n) :
    quadNormSq (c • (1 : Matrix (Fin n) (Fin n) ℝ)) x = c⁻¹ * ‖x‖ ^ 2 := by
  have hinv : (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hc, one_smul])
  rw [quadNormSq_apply, hinv, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one,
    LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]

/-- Precision-matrix bridge: for any positive definite weight/precision matrix `W`, evaluating
`quadNormSq (W⁻¹)` recovers the direct quadratic form `⟪x, W.toEuclideanLin x⟫` with zero
singular-matrix totalization. -/
theorem quadNormSq_inv_of_posDef {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) (x : Euc n) :
    quadNormSq W⁻¹ x = ⟪x, W.toEuclideanLin x⟫ := by
  have hinv : (W⁻¹)⁻¹ = W := Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv W hW.det_pos.ne'.isUnit)
  rw [quadNormSq_apply, hinv]

/-- Nonnegativity of `quadNormSq A x` for any positive definite matrix `A`. -/
theorem quadNormSq_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (x : Euc n) :
    0 ≤ quadNormSq A x := by
  rw [quadNormSq_eq_dotProduct_mulVec]
  simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg x.ofLp

/-- Strict positivity of `quadNormSq A x` for `x ≠ 0` when `A` is positive definite. -/
theorem quadNormSq_pos_of_ne_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {x : Euc n}
    (hx : x ≠ 0) : 0 < quadNormSq A x := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx ((WithLp.ofLp_eq_zero _).mp h)
  rw [quadNormSq_eq_dotProduct_mulVec]
  simpa using hA.inv.dotProduct_mulVec_pos hx'

/-- Case-1 source-slip witness: the nonzero singular positive semidefinite matrix
`A = diag(1, 0)` has `¬ IsUnit A.det` and totalized inverse `A⁻¹ = 0`, collapsing
`quadNormSq A x` identically to `0`. Thus `quadNormSq A` requires `A.PosDef` (or invertibility). -/
theorem exists_posSemidef_diag_inv_eq_zero :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosSemidef ∧ A ≠ 0 ∧ ¬ IsUnit A.det ∧ A⁻¹ = 0 ∧ ∀ x : Euc 2, quadNormSq A x = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hPos : A.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hNe : A ≠ 0 := fun h ↦ by
    have h00 := congr_fun₂ h 0 0
    simp [A] at h00
  have hDet : A.det = 0 := by simp [A, Matrix.det_diagonal]
  have hInv : A⁻¹ = 0 := by rw [Matrix.inv_def, hDet, Ring.inverse_zero, zero_smul]
  refine ⟨A, hPos, hNe, ?_, hInv, fun x ↦ ?_⟩
  · rw [hDet]
    exact not_isUnit_zero
  · simp [quadNormSq_apply, hInv]

private lemma inner_toEuclideanLin_symm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (x y : Euc n) : ⟪x, M.toEuclideanLin y⟫ = ⟪M.toEuclideanLin x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := by simpa using congr_fun₂ hM.eq i j
  rw [hij]; ring

private lemma quadNormSq_sub_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x y : Euc n) :
    quadNormSq A (x - y) =
      quadNormSq A x - 2 * ⟪A⁻¹.toEuclideanLin y, x⟫ + quadNormSq A y := by
  have hsym := inner_toEuclideanLin_symm hA.inv
  simp only [quadNormSq_apply, map_sub, inner_sub_left, inner_sub_right]
  rw [real_inner_comm (A⁻¹.toEuclideanLin y) x, hsym y x]
  ring

private lemma quadNormSq_add_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x y : Euc n) :
    quadNormSq A (x + y) =
      quadNormSq A x + 2 * ⟪A⁻¹.toEuclideanLin y, x⟫ + quadNormSq A y := by
  have h := quadNormSq_sub_eq hA x (-y)
  simp only [sub_neg_eq_add, map_neg, inner_neg_left, inner_neg_right, quadNormSq_apply,
    neg_neg] at h ⊢
  linarith

private lemma integrable_quadNormSq_of_memLp (A : Matrix (Fin n) (Fin n) ℝ) {Z : Ω → Euc n}
    (hZ : MemLp Z 2 P) : Integrable (fun x ↦ quadNormSq A (Z x)) P := by
  let L := A⁻¹.toEuclideanLin.toContinuousLinearMap
  have hdom : Integrable (fun x ↦ ‖L‖ * ‖Z x‖ ^ 2) P := hZ.norm.integrable_sq.const_mul ‖L‖
  have haesm : AEStronglyMeasurable (fun x ↦ quadNormSq A (Z x)) P := by
    simp_rw [quadNormSq_apply]
    exact hZ.aestronglyMeasurable.inner (L.comp_memLp' hZ).aestronglyMeasurable
  refine hdom.mono' haesm (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [quadNormSq_apply]
  calc
    ‖⟪Z x, A⁻¹.toEuclideanLin (Z x)⟫‖
      ≤ ‖Z x‖ * ‖L (Z x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖Z x‖ * (‖L‖ * ‖Z x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm (Z x)) (norm_nonneg _)
    _ = ‖L‖ * ‖Z x‖ ^ 2 := by ring

private lemma integral_quadNormSq_sub_comp_indep [IsProbabilityMeasure P]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {U Z : Ω → Euc n} {g : Euc n → Euc n}
    (hUZ : IndepFun U Z P) (hZ : MemLp Z 2 P) (hg_meas : Measurable g) (hgU : MemLp (g ∘ U) 2 P) :
    ∫ x, quadNormSq A (Z x - g (U x)) ∂P =
      (∫ x, quadNormSq A (Z x) ∂P) -
        2 * ⟪A⁻¹.toEuclideanLin (∫ x, g (U x) ∂P), ∫ x, Z x ∂P⟫ +
        ∫ x, quadNormSq A (g (U x)) ∂P := by
  let L := A⁻¹.toEuclideanLin.toContinuousLinearMap
  have hLgU_L2 : MemLp (fun x ↦ L (g (U x))) 2 P := L.comp_memLp' hgU
  have hind : IndepFun (fun x ↦ L (g (U x))) Z P :=
    hUZ.comp (L.continuous.measurable.comp hg_meas) measurable_id
  have hcross_int : Integrable (fun x ↦ 2 * ⟪A⁻¹.toEuclideanLin (g (U x)), Z x⟫) P :=
    (hind.integrable_bilin (hLgU_L2.integrable one_le_two) (hZ.integrable one_le_two)
      (innerSL ℝ)).const_mul 2
  have hcross_eq : ∫ x, ⟪A⁻¹.toEuclideanLin (g (U x)), Z x⟫ ∂P =
      ⟪A⁻¹.toEuclideanLin (∫ x, g (U x) ∂P), ∫ x, Z x ∂P⟫ := by
    have h1 := hind.integral_bilin (hLgU_L2.integrable one_le_two) (hZ.integrable one_le_two)
      (innerSL ℝ)
    have h2 : ∫ x, L (g (U x)) ∂P = L (∫ x, g (U x) ∂P) :=
      L.integral_comp_comm (hgU.integrable one_le_two)
    exact h1.trans (by rw [h2]; rfl)
  have hZ_int := integrable_quadNormSq_of_memLp A hZ
  have hgU_int : Integrable (fun x ↦ quadNormSq A (g (U x))) P :=
    integrable_quadNormSq_of_memLp A hgU
  have hsub_int : Integrable
      (fun x ↦ quadNormSq A (Z x) - 2 * ⟪A⁻¹.toEuclideanLin (g (U x)), Z x⟫) P :=
    hZ_int.sub hcross_int
  have hpt (x : Ω) : quadNormSq A (Z x - g (U x)) =
      (quadNormSq A (Z x) - 2 * ⟪A⁻¹.toEuclideanLin (g (U x)), Z x⟫) + quadNormSq A (g (U x)) :=
    quadNormSq_sub_eq hA (Z x) (g (U x))
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (f := fun x ↦ quadNormSq A (Z x) - 2 * ⟪A⁻¹.toEuclideanLin (g (U x)), Z x⟫)
      hsub_int hgU_int,
    integral_sub hZ_int hcross_int, integral_const_mul, hcross_eq]

/-- Three-point structured-error identity for a positive definite risk matrix `A` (where `A` is
nonsingular so `A⁻¹` is the genuine matrix inverse): if `U` is independent of `V` and of `W` with
`V, W, g ∘ U ∈ L²(P)` and measurable `g`, then the difference of expected `A`-norms from `g(U)`
to `V` and `W` equals the difference of raw `A`-moments plus
`2 * ⟪A⁻¹ E[g(U)], E[W] - E[V]⟫`. -/
theorem three_point_quadNormSq_sub [IsProbabilityMeasure P]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {U V W : Ω → Euc n} {g : Euc n → Euc n}
    (hUV : IndepFun U V P) (hUW : IndepFun U W P) (hV : MemLp V 2 P) (hW : MemLp W 2 P)
    (hg_meas : Measurable g) (hgU : MemLp (g ∘ U) 2 P) :
    (∫ x, quadNormSq A (V x - g (U x)) ∂P) - ∫ x, quadNormSq A (W x - g (U x)) ∂P =
      (∫ x, quadNormSq A (V x) ∂P) - (∫ x, quadNormSq A (W x) ∂P) +
        2 * ⟪A⁻¹.toEuclideanLin (∫ x, g (U x) ∂P), (∫ x, W x ∂P) - ∫ x, V x ∂P⟫ := by
  rw [integral_quadNormSq_sub_comp_indep hA.isHermitian hUV hV hg_meas hgU,
    integral_quadNormSq_sub_comp_indep hA.isHermitian hUW hW hg_meas hgU, inner_sub_right]; ring

/-- Mutual-independence specialization of `three_point_quadNormSq_sub` for
`iIndepFun ![U, V, W] P`. -/
theorem three_point_quadNormSq_sub_of_iIndepFun [IsProbabilityMeasure P]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {U V W : Ω → Euc n} {g : Euc n → Euc n}
    (hUVW : iIndepFun ![U, V, W] P) (hV : MemLp V 2 P) (hW : MemLp W 2 P)
    (hg_meas : Measurable g) (hgU : MemLp (g ∘ U) 2 P) :
    (∫ x, quadNormSq A (V x - g (U x)) ∂P) - ∫ x, quadNormSq A (W x - g (U x)) ∂P =
      (∫ x, quadNormSq A (V x) ∂P) - (∫ x, quadNormSq A (W x) ∂P) +
        2 * ⟪A⁻¹.toEuclideanLin (∫ x, g (U x) ∂P), (∫ x, W x ∂P) - ∫ x, V x ∂P⟫ :=
  three_point_quadNormSq_sub hA
    (by simpa using hUVW.indepFun (by decide : (0 : Fin 3) ≠ 1))
    (by simpa using hUVW.indepFun (by decide : (0 : Fin 3) ≠ 2)) hV hW hg_meas hgU

/-- Equal-mean identically-distributed specialization of the structured three-point identity for
positive definite `A`. -/
theorem three_point_quadNormSq_iid [IsProbabilityMeasure P]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {U V W : Ω → Euc n} {g : Euc n → Euc n}
    (hUV : IndepFun U V P) (hUW : IndepFun U W P) (hV : MemLp V 2 P) (hW : MemLp W 2 P)
    (hg_meas : Measurable g) (hgU : MemLp (g ∘ U) 2 P)
    (hmean : ∫ x, V x ∂P = ∫ x, W x ∂P) (hid : IdentDistrib U V P P) :
    ∫ x, quadNormSq A (V x - g (U x)) ∂P =
      (∫ x, quadNormSq A (W x - g (U x)) ∂P) +
        (∫ x, quadNormSq A (U x) ∂P) - ∫ x, quadNormSq A (W x) ∂P := by
  have hsq := three_point_quadNormSq_sub hA hUV hUW hV hW hg_meas hgU
  have hq_cont : Continuous (quadNormSq A) := by
    rw [quadNormSq_def]
    exact continuous_id.inner A⁻¹.toEuclideanLin.toContinuousLinearMap.continuous
  have hUV_sq : ∫ x, quadNormSq A (U x) ∂P = ∫ x, quadNormSq A (V x) ∂P :=
    (hid.comp hq_cont.measurable).integral_eq
  rw [← hmean, sub_self, inner_zero_right, mul_zero, add_zero, ← hUV_sq] at hsq
  linarith

/-- Noise-elevated structured Gaussian law `N(θ, (1 + α) Σ)` on `Euc n`. -/
def elevatedStructuredLaw (θ : Euc n) (S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : Measure (Euc n) :=
  multivariateGaussian θ ((1 + α) • S)

theorem elevatedStructuredLaw_def (θ : Euc n) (S : Matrix (Fin n) (Fin n) ℝ) :
    elevatedStructuredLaw θ S = fun α ↦ multivariateGaussian θ ((1 + α) • S) := by rfl

@[simp, grind =] theorem elevatedStructuredLaw_apply (θ : Euc n) (S : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) : elevatedStructuredLaw θ S α = multivariateGaussian θ ((1 + α) • S) := by rfl

instance instIsGaussianElevatedStructuredLaw (θ : Euc n) (S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    IsGaussian (elevatedStructuredLaw θ S α) := by
  rw [elevatedStructuredLaw_apply]; infer_instance

instance instIsProbabilityMeasureElevatedStructuredLaw (θ : Euc n) (S : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) : IsProbabilityMeasure (elevatedStructuredLaw θ S α) := by
  rw [elevatedStructuredLaw_apply]; infer_instance

/-- Structured noise-elevated risk `E[‖θ - g(Y_α)‖_A^2]` under `Y_α ~ N(θ, (1 + α) Σ)`. -/
def elevatedRiskStructured (A : Matrix (Fin n) (Fin n) ℝ) (θ : Euc n)
    (S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (g : Euc n → Euc n) : ℝ :=
  ∫ y, quadNormSq A (θ - g y) ∂elevatedStructuredLaw θ S α

theorem elevatedRiskStructured_def (A : Matrix (Fin n) (Fin n) ℝ) (θ : Euc n)
    (S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    elevatedRiskStructured A θ S α =
      fun g ↦ ∫ y, quadNormSq A (θ - g y) ∂elevatedStructuredLaw θ S α := by rfl

@[simp, grind =] theorem elevatedRiskStructured_apply (A : Matrix (Fin n) (Fin n) ℝ) (θ : Euc n)
    (S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (g : Euc n → Euc n) :
    elevatedRiskStructured A θ S α g =
      ∫ y, quadNormSq A (θ - g y) ∂elevatedStructuredLaw θ S α := by rfl

/-- Coupled bootstrap estimator `CB_{A,α}(g)` for structured Gaussian noise covariance `S` and
quadratic loss matrix `A`:
`(1 / B) * ∑ b, (‖Y^{\dagger b} - g(Y^{*b})‖_A^2 - ‖ω^b‖_A^2 / α) - tr(A⁻¹ S)`. -/
def cbEstimatorStructured (A S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) : ℝ :=
  (B : ℝ)⁻¹ * (∑ b : Fin B,
    (quadNormSq A (coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)) -
      quadNormSq A (ω b x) / α)) - (A⁻¹ * S).trace

omit [MeasurableSpace Ω] in
theorem cbEstimatorStructured_def (A S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) :
    cbEstimatorStructured A S α Y ω g = fun x ↦
      (B : ℝ)⁻¹ * (∑ b : Fin B,
        (quadNormSq A (coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)) -
          quadNormSq A (ω b x) / α)) - (A⁻¹ * S).trace := by rfl

omit [MeasurableSpace Ω] in
@[simp, grind =] theorem cbEstimatorStructured_apply (A S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) :
    cbEstimatorStructured A S α Y ω g x =
      (B : ℝ)⁻¹ * (∑ b : Fin B,
        (quadNormSq A (coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)) -
          quadNormSq A (ω b x) / α)) - (A⁻¹ * S).trace := by rfl

private lemma hasLaw_add_smul_structured {θ : Euc n} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (c : ℝ) {Y Z : Ω → Euc n}
    (hY : HasLaw Y (multivariateGaussian θ S) P)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P) (hind : IndepFun Y Z P) :
    HasLaw (fun x ↦ Y x + c • Z x) (multivariateGaussian θ ((1 + c ^ 2) • S)) P := by
  have hcZ : HasLaw (fun x ↦ c • Z x) (multivariateGaussian 0 (c ^ 2 • S)) P := by
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : Euc n) hS 0 c
    simp only [zero_add, smul_zero] at hmap
    refine ⟨(measurable_const_smul c).comp_aemeasurable hZ.aemeasurable, ?_⟩
    change Measure.map ((fun z ↦ c • z) ∘ Z) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_smul c).aemeasurable
      hZ.aemeasurable, hZ.map_eq, hmap]
  have hadd := (hind.comp measurable_id (measurable_const_smul c)).hasLaw_fun_add hY hcZ
  rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian θ 0 hS
      (hS.smul (sq_nonneg c)),
    add_zero, show S + c ^ 2 • S = (1 + c ^ 2) • S by rw [add_smul, one_smul]] at hadd
  exact hadd

/-- Marginal law of each structured bootstrap draw `bootstrapDraw α Y ω b` (`0 ≤ α`): when
`Y ~ N(θ, S)` and `ω b ~ N(0, S)` are independent with `S.PosSemidef`, `Y^{*b}` has law
`elevatedStructuredLaw θ S α = N(θ, (1 + α) • S)`. -/
theorem hasLaw_bootstrapDraw_structured {θ : Euc n} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : 0 ≤ α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} (b : Fin B)
    (hY : HasLaw Y (multivariateGaussian θ S) P)
    (hωb : HasLaw (ω b) (multivariateGaussian 0 S) P) (hind : IndepFun Y (ω b) P) :
    HasLaw (bootstrapDraw α Y ω b) (elevatedStructuredLaw θ S α) P := by
  simpa only [bootstrapDraw_def, elevatedStructuredLaw_apply, Real.sq_sqrt hα] using
    hasLaw_add_smul_structured hS (Real.sqrt α) hY hωb hind

/-- Marginal law of each structured coupled draw `coupledDraw α Y ω b` (`0 < α`): when
`Y ~ N(θ, S)` and `ω b ~ N(0, S)` are independent with `S.PosSemidef`, `Y^{\dagger b}` has law
`N(θ, (1 + α⁻¹) • S)`. -/
theorem hasLaw_coupledDraw_structured {θ : Euc n} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} (b : Fin B)
    (hY : HasLaw Y (multivariateGaussian θ S) P)
    (hωb : HasLaw (ω b) (multivariateGaussian 0 S) P) (hind : IndepFun Y (ω b) P) :
    HasLaw (coupledDraw α Y ω b) (multivariateGaussian θ ((1 + α⁻¹) • S)) P := by
  have h := hasLaw_add_smul_structured hS (-(Real.sqrt α)⁻¹) hY hωb hind
  have hsq : (-(Real.sqrt α)⁻¹) ^ 2 = α⁻¹ := by rw [neg_sq, inv_pow, Real.sq_sqrt hα.le]
  have hfun : (fun x ↦ Y x + (-(Real.sqrt α)⁻¹) • ω b x) = coupledDraw α Y ω b := by
    ext x; simp [coupledDraw_apply, sub_eq_add_neg, neg_smul]
  rwa [hsq, hfun] at h

private lemma cov_inner_of_hasLaw_structured {m : Euc n} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {Z : Ω → Euc n} (hZ : HasLaw Z (multivariateGaussian m S) P)
    (u v : Euc n) :
    cov[fun x ↦ ⟪u, Z x⟫, fun x ↦ ⟪v, Z x⟫; P] = u.ofLp ⬝ᵥ S *ᵥ v.ofLp := by
  have hmap : cov[fun x ↦ ⟪u, Z x⟫, fun x ↦ ⟪v, Z x⟫; P] =
      cov[fun y : Euc n ↦ ⟪u, y⟫, fun y : Euc n ↦ ⟪v, y⟫; multivariateGaussian m S] := by
    rw [← hZ.map_eq]
    exact (covariance_map (X := fun y : Euc n ↦ ⟪u, y⟫) (Y := fun y : Euc n ↦ ⟪v, y⟫)
      (innerSL ℝ u).continuous.aestronglyMeasurable
      (innerSL ℝ v).continuous.aestronglyMeasurable hZ.aemeasurable).symm
  rw [hmap, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hS]

/-- Gaussian independence of structured coupled-bootstrap draws `(Y^{*b}, Y^{\dagger b})` for
`0 < α` and `S.PosSemidef`. -/
theorem indepFun_bootstrapDraw_coupledDraw_structured [IsProbabilityMeasure P] {θ : Euc n}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} (b : Fin B)
    (hY : HasLaw Y (multivariateGaussian θ S) P)
    (hωb : HasLaw (ω b) (multivariateGaussian 0 S) P) (hind : IndepFun Y (ω b) P) :
    IndepFun (bootstrapDraw α Y ω b) (coupledDraw α Y ω b) P := by
  let fstL := ContinuousLinearMap.fst ℝ (Euc n) (Euc n)
  let sndL := ContinuousLinearMap.snd ℝ (Euc n) (Euc n)
  have hYg : HasGaussianLaw Y P := ⟨hY.aemeasurable, hY.map_eq.symm ▸ inferInstance⟩
  have hωg : HasGaussianLaw (ω b) P := ⟨hωb.aemeasurable, hωb.map_eq.symm ▸ inferInstance⟩
  have hpair : HasGaussianLaw (fun x ↦ (bootstrapDraw α Y ω b x, coupledDraw α Y ω b x)) P :=
    (hind.hasGaussianLaw hYg hωg).map_fun
      ((fstL + Real.sqrt α • sndL).prod (fstL - (Real.sqrt α)⁻¹ • sndL))
  refine hpair.indepFun_of_covariance_inner fun u v ↦ ?_
  have hYu : MemLp (fun x ↦ ⟪u, Y x⟫) 2 P :=
    (innerSL ℝ u).comp_memLp' (hY.memLp IsGaussian.memLp_two_id)
  have hYv : MemLp (fun x ↦ ⟪v, Y x⟫) 2 P :=
    (innerSL ℝ v).comp_memLp' (hY.memLp IsGaussian.memLp_two_id)
  have hωu : MemLp (fun x ↦ ⟪u, ω b x⟫) 2 P :=
    (innerSL ℝ u).comp_memLp' (hωb.memLp IsGaussian.memLp_two_id)
  have hωv : MemLp (fun x ↦ ⟪v, ω b x⟫) 2 P :=
    (innerSL ℝ v).comp_memLp' (hωb.memLp IsGaussian.memLp_two_id)
  have hYωv : cov[fun x ↦ ⟪u, Y x⟫, fun x ↦ ⟪v, ω b x⟫; P] = 0 :=
    (hind.comp (innerSL ℝ u).continuous.measurable
      (innerSL ℝ v).continuous.measurable).covariance_eq_zero hYu hωv
  have hωuY : cov[fun x ↦ ⟪u, ω b x⟫, fun x ↦ ⟪v, Y x⟫; P] = 0 :=
    (hind.symm.comp (innerSL ℝ u).continuous.measurable
      (innerSL ℝ v).continuous.measurable).covariance_eq_zero hωu hYv
  have h1 : (fun x ↦ ⟪u, bootstrapDraw α Y ω b x⟫) =
      (fun x ↦ ⟪u, Y x⟫) + fun x ↦ Real.sqrt α * ⟪u, ω b x⟫ := by
    ext x; simp [bootstrapDraw_apply, inner_add_right, inner_smul_right]
  have h2 : (fun x ↦ ⟪v, coupledDraw α Y ω b x⟫) =
      (fun x ↦ ⟪v, Y x⟫) - fun x ↦ (Real.sqrt α)⁻¹ * ⟪v, ω b x⟫ := by
    ext x; simp [coupledDraw_apply, inner_sub_right, inner_smul_right]
  rw [h1, h2, covariance_add_left hYu (hωu.const_mul _) (hYv.sub (hωv.const_mul _)),
    covariance_sub_right hYu hYv (hωv.const_mul _),
    covariance_sub_right (hωu.const_mul _) hYv (hωv.const_mul _),
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left,
    covariance_const_mul_right, hYωv, hωuY,
    cov_inner_of_hasLaw_structured hS hY u v, cov_inner_of_hasLaw_structured hS hωb u v,
    mul_zero, mul_zero, sub_zero, zero_sub, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hα), one_mul, add_neg_cancel]

private lemma trace_mul_vecMulVec_eq_quadNormSq (A : Matrix (Fin n) (Fin n) ℝ) (m : Euc n) :
    (A⁻¹ * Matrix.vecMulVec m.ofLp m.ofLp).trace = quadNormSq A m := by
  rw [quadNormSq_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_quadNormSq_eq_add_trace_covMatrix [IsProbabilityMeasure P]
    (A : Matrix (Fin n) (Fin n) ℝ) {Z : Ω → Euc n} (hZ : MemLp Z 2 P) :
    ∫ x, quadNormSq A (Z x) ∂P =
      quadNormSq A (∫ x, Z x ∂P) + (A⁻¹ * TauCeti.covMatrix (P.map Z)).trace := by
  have htr := ProbabilityTheory.integral_inner_toEuclideanLin_eq_trace_crossSecondMoment
    hZ hZ (1 : Matrix (Fin n) (Fin n) ℝ) A⁻¹
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.transpose_one, one_mul,
    ← ProbabilityTheory.secondMomentMatrix_eq_crossSecondMomentMatrix_self] at htr
  have hlhs : (∫ x, quadNormSq A (Z x) ∂P) = ∫ x, ⟪Z x, A⁻¹.toEuclideanLin (Z x)⟫ ∂P := by
    simp_rw [quadNormSq_apply]
  rw [hlhs, htr, ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hZ, mul_add,
    Matrix.trace_add, trace_mul_vecMulVec_eq_quadNormSq, add_comm]

private lemma integral_quadNormSq_of_hasLaw_gaussian [IsProbabilityMeasure P]
    (A : Matrix (Fin n) (Fin n) ℝ) {m : Euc n} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {Z : Ω → Euc n} (hZ : HasLaw Z (multivariateGaussian m S) P) :
    ∫ x, quadNormSq A (Z x) ∂P = quadNormSq A m + (A⁻¹ * S).trace := by
  rw [integral_quadNormSq_eq_add_trace_covMatrix A (hZ.memLp IsGaussian.memLp_two_id),
    TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hZ, hZ.map_eq,
    TauCeti.Probability.covMatrix_multivariateGaussian m hS]

/-- Structured prediction-error decomposition against an independent test draw
`Ytilde ~ N(θ, S)`: for any positive definite `A` and positive semidefinite `S`,
`E[‖Ytilde - g(Y)‖_A^2] = E[‖θ - g(Y)‖_A^2] + tr(A⁻¹ S)`. -/
theorem predictionErrorStructured_eq_risk_add [IsProbabilityMeasure P]
    {A S : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hS : S.PosSemidef) {θ : Euc n}
    {Y Ytilde : Ω → Euc n} {g : Euc n → Euc n} (hindep : IndepFun Y Ytilde P)
    (hY : HasLaw Y (multivariateGaussian θ S) P)
    (hYtilde : HasLaw Ytilde (multivariateGaussian θ S) P)
    (hg_meas : Measurable g) (hg : MemLp g 2 (multivariateGaussian θ S)) :
    ∫ x, quadNormSq A (Ytilde x - g (Y x)) ∂P =
      (∫ y, quadNormSq A (θ - g y) ∂multivariateGaussian θ S) + (A⁻¹ * S).trace := by
  let Z₁ : Ω → Euc n := fun x ↦ Ytilde x - θ
  let Z₂ : Ω → Euc n := fun x ↦ θ - g (Y x)
  let L := A⁻¹.toEuclideanLin.toContinuousLinearMap
  have hYtilde_L2 : MemLp Ytilde 2 P := hYtilde.memLp IsGaussian.memLp_two_id
  have hZ₁ : MemLp Z₁ 2 P := hYtilde_L2.sub (memLp_const θ)
  have hZ₂ : MemLp Z₂ 2 P := (memLp_const θ).sub (hY.memLp_fun_comp hg)
  have hLZ₂ : MemLp (fun x ↦ L (Z₂ x)) 2 P := L.comp_memLp' hZ₂
  have hindZ : IndepFun (fun x ↦ L (Z₂ x)) Z₁ P :=
    hindep.comp (L.continuous.measurable.comp (measurable_const.sub hg_meas))
      (measurable_id.sub measurable_const)
  have hZ₁_mean : ∫ x, Z₁ x ∂P = 0 := by
    rw [integral_sub (hYtilde_L2.integrable one_le_two) (integrable_const θ),
      TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hYtilde, integral_const,
      probReal_univ, one_smul, sub_self]
  have hcross : ∫ x, ⟪A⁻¹.toEuclideanLin (Z₂ x), Z₁ x⟫ ∂P = 0 := by
    have h := hindZ.integral_bilin (hLZ₂.integrable one_le_two) (hZ₁.integrable one_le_two)
      (innerSL ℝ)
    rw [hZ₁_mean, ContinuousLinearMap.map_zero] at h; exact h
  have hcross_int : Integrable (fun x ↦ 2 * ⟪A⁻¹.toEuclideanLin (Z₂ x), Z₁ x⟫) P :=
    (hindZ.integrable_bilin (hLZ₂.integrable one_le_two) (hZ₁.integrable one_le_two)
      (innerSL ℝ)).const_mul 2
  have hZ₁_law : HasLaw Z₁ (multivariateGaussian 0 S) P := by
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian θ hS (-θ) 1
    simp only [one_smul, neg_add_cancel, one_pow] at hmap
    refine ⟨(measurable_id.sub measurable_const).comp_aemeasurable hYtilde.aemeasurable, ?_⟩
    have hZ₁_eq : Z₁ = (fun y ↦ -θ + y) ∘ Ytilde := by
      ext x; simp [Z₁, sub_eq_add_neg, add_comm]
    rw [hZ₁_eq, ← AEMeasurable.map_map_of_aemeasurable (g := fun y ↦ -θ + y)
      (measurable_const.add measurable_id).aemeasurable hYtilde.aemeasurable,
      hYtilde.map_eq, hmap]
  have hZ₁_sq : ∫ x, quadNormSq A (Z₁ x) ∂P = (A⁻¹ * S).trace := by
    rw [integral_quadNormSq_of_hasLaw_gaussian A hS hZ₁_law, quadNormSq_apply, map_zero,
      inner_zero_left, zero_add]
  have hZ₂_sq : ∫ x, quadNormSq A (Z₂ x) ∂P =
      ∫ y, quadNormSq A (θ - g y) ∂multivariateGaussian θ S :=
    hY.integral_comp (f := fun y ↦ quadNormSq A (θ - g y))
      (integrable_quadNormSq_of_memLp A ((memLp_const θ).sub hg)).aestronglyMeasurable
  have hZ₁_int := integrable_quadNormSq_of_memLp A hZ₁
  have hZ₂_int := integrable_quadNormSq_of_memLp A hZ₂
  have hpt (x : Ω) : quadNormSq A (Ytilde x - g (Y x)) =
      (quadNormSq A (Z₁ x) + 2 * ⟪A⁻¹.toEuclideanLin (Z₂ x), Z₁ x⟫) + quadNormSq A (Z₂ x) := by
    rw [show Ytilde x - g (Y x) = Z₁ x + Z₂ x by simp [Z₁, Z₂]]
    exact quadNormSq_add_eq hA.isHermitian (Z₁ x) (Z₂ x)
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (f := fun x ↦ quadNormSq A (Z₁ x) + 2 * ⟪A⁻¹.toEuclideanLin (Z₂ x), Z₁ x⟫)
      (g := fun x ↦ quadNormSq A (Z₂ x)) (hZ₁_int.add hcross_int) hZ₂_int,
    integral_add (f := fun x ↦ quadNormSq A (Z₁ x))
      (g := fun x ↦ 2 * ⟪A⁻¹.toEuclideanLin (Z₂ x), Z₁ x⟫) hZ₁_int hcross_int,
    integral_const_mul, hZ₁_sq, hcross, hZ₂_sq]; ring

private lemma integral_cbEstimatorStructured_single [IsProbabilityMeasure P]
    {A S : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hS : S.PosSemidef) {θ : Euc n}
    {α : ℝ} (hα : 0 < α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} (b : Fin B)
    {g : Euc n → Euc n} (hY : HasLaw Y (multivariateGaussian θ S) P)
    (hωb : HasLaw (ω b) (multivariateGaussian 0 S) P) (hind : IndepFun Y (ω b) P)
    (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedStructuredLaw θ S α)) :
    Integrable (fun x ↦
      quadNormSq A (coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)) -
        quadNormSq A (ω b x) / α) P ∧
      ∫ x, (quadNormSq A (coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)) -
        quadNormSq A (ω b x) / α) ∂P =
        elevatedRiskStructured A θ S α g + (A⁻¹ * S).trace := by
  let U := bootstrapDraw α Y ω b
  let W := coupledDraw α Y ω b
  have h1α : 0 ≤ 1 + α := by linarith
  have h1α_inv : 0 ≤ 1 + α⁻¹ := by positivity
  have hU_law := hasLaw_bootstrapDraw_structured hS hα.le b hY hωb hind
  have hW_law := hasLaw_coupledDraw_structured hS hα b hY hωb hind
  have hW_L2 : MemLp W 2 P := hW_law.memLp IsGaussian.memLp_two_id
  have hgU_L2 : MemLp (fun x ↦ g (U x)) 2 P := hU_law.memLp_fun_comp hg
  have hWU_int := integrable_quadNormSq_of_memLp A (hW_L2.sub hgU_L2)
  have hω_int := (integrable_quadNormSq_of_memLp A
    (hωb.memLp IsGaussian.memLp_two_id)).div_const α
  refine ⟨hWU_int.sub hω_int, ?_⟩
  let Q := P.prod (elevatedStructuredLaw θ S α)
  let U' : Ω × Euc n → Euc n := fun p ↦ U p.1
  let V' : Ω × Euc n → Euc n := Prod.snd
  let W' : Ω × Euc n → Euc n := fun p ↦ W p.1
  have hfst_Q : HasLaw Prod.fst P Q := MeasureTheory.measurePreserving_fst.hasLaw
  have hU'_law : HasLaw U' (elevatedStructuredLaw θ S α) Q := hU_law.fun_comp hfst_Q
  have hV'_law : HasLaw V' (elevatedStructuredLaw θ S α) Q :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hW'_law : HasLaw W' (multivariateGaussian θ ((1 + α⁻¹) • S)) Q :=
    hW_law.fun_comp hfst_Q
  have hU'V'_ind : IndepFun U' V' Q := indepFun_prod₀ hU_law.aemeasurable measurable_id.aemeasurable
  have hUW_pair := hU_law.aemeasurable.prodMk hW_law.aemeasurable
  have hU'W'_ind : IndepFun U' W' Q := indepFun_of_identDistrib_pair
    (indepFun_bootstrapDraw_coupledDraw_structured hS hα b hY hωb hind)
    (((hasLaw_map hUW_pair).fun_comp hfst_Q).identDistrib (hasLaw_map hUW_pair)).symm
  have hVW_mean : ∫ p, V' p ∂Q = ∫ p, W' p ∂Q := by
    rw [TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
      (by rwa [elevatedStructuredLaw_apply] at hV'_law),
      TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hW'_law]
  have h3pt := three_point_quadNormSq_iid hA hU'V'_ind hU'W'_ind
    (hV'_law.memLp IsGaussian.memLp_two_id) (hW'_law.memLp IsGaussian.memLp_two_id)
    hg_meas (hU'_law.memLp_comp hg) hVW_mean (hU'_law.identDistrib hV'_law)
  have hpred := predictionErrorStructured_eq_risk_add hA (hS.smul h1α) hU'V'_ind
    (by rwa [elevatedStructuredLaw_apply] at hU'_law)
    (by rwa [elevatedStructuredLaw_apply] at hV'_law)
    hg_meas (by rwa [elevatedStructuredLaw_apply] at hg)
  rw [← elevatedStructuredLaw_apply, ← elevatedRiskStructured_apply, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul] at hpred
  have hWU_eq : ∫ p, quadNormSq A (W' p - g (U' p)) ∂Q = ∫ x, quadNormSq A (W x - g (U x)) ∂P :=
    hfst_Q.integral_comp (f := fun x ↦ quadNormSq A (W x - g (U x))) hWU_int.aestronglyMeasurable
  have hU_sq := integral_quadNormSq_of_hasLaw_gaussian A (hS.smul h1α)
    (by rwa [elevatedStructuredLaw_apply] at hU'_law)
  have hW_sq := integral_quadNormSq_of_hasLaw_gaussian A (hS.smul h1α_inv) hW'_law
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hU_sq hW_sq
  have hω_sq : ∫ x, quadNormSq A (ω b x) / α ∂P = α⁻¹ * (A⁻¹ * S).trace := by
    rw [integral_div, integral_quadNormSq_of_hasLaw_gaussian A hS hωb, quadNormSq_apply,
      map_zero, inner_zero_left, zero_add, div_eq_inv_mul]
  rw [integral_sub
      (f := fun x ↦ quadNormSq A (coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)))
      (g := fun x ↦ quadNormSq A (ω b x) / α) hWU_int hω_int, hω_sq]
  rw [hpred, hWU_eq, hU_sq, hW_sq] at h3pt
  linarith

/-- Unbiasedness of the structured coupled bootstrap estimator `cbEstimatorStructured` for
`elevatedRiskStructured A θ S α g` for a positive definite risk matrix `A` (`A` invertible) and
positive semidefinite noise covariance `S`, `0 < α`, `0 < B`, and measurable
`g ∈ L²(elevatedStructuredLaw θ S α)`. -/
theorem integral_cbEstimatorStructured_eq [IsProbabilityMeasure P]
    {A S : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hS : S.PosSemidef) {θ : Euc n}
    {α : ℝ} (hα : 0 < α) (hB : 0 < B) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n}
    {g : Euc n → Euc n} (hY : HasLaw Y (multivariateGaussian θ S) P)
    (hω : ∀ b, HasLaw (ω b) (multivariateGaussian 0 S) P)
    (hYω : ∀ b, IndepFun Y (ω b) P) (hg_meas : Measurable g)
    (hg : MemLp g 2 (elevatedStructuredLaw θ S α)) :
    ∫ x, cbEstimatorStructured A S α Y ω g x ∂P = elevatedRiskStructured A θ S α g := by
  have hsingle (b : Fin B) :=
    integral_cbEstimatorStructured_single hA hS hα b hY (hω b) (hYω b) hg_meas hg
  have hsum_int : Integrable (fun x ↦ (B : ℝ)⁻¹ * ∑ b : Fin B,
      (quadNormSq A (coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)) -
        quadNormSq A (ω b x) / α)) P :=
    (integrable_finsetSum Finset.univ fun b _ ↦ (hsingle b).1).const_mul (B : ℝ)⁻¹
  rw [cbEstimatorStructured_def, integral_sub hsum_int (integrable_const _), integral_const_mul,
    integral_finsetSum _ fun b _ ↦ (hsingle b).1, integral_const, probReal_univ, one_smul,
    Finset.sum_congr rfl fun b _ ↦ (hsingle b).2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  field_simp [hB0]; ring

omit [MeasurableSpace Ω] in
/-- Isotropic specialization (`A = 1`, `S = (σ ^ 2) • 1`): `elevatedStructuredLaw`,
`elevatedRiskStructured`, and `cbEstimatorStructured` reduce identically to `elevatedNormalLaw`,
`elevatedRisk`, and `cbEstimator`. -/
theorem cbEstimatorStructured_one_smul_one (θ : Euc n) (σ α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) :
    elevatedStructuredLaw θ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) α =
        elevatedNormalLaw θ σ α ∧
      elevatedRiskStructured (1 : Matrix (Fin n) (Fin n) ℝ) θ
        ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) α g = elevatedRisk θ σ α g ∧
      cbEstimatorStructured (1 : Matrix (Fin n) (Fin n) ℝ)
        ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) α Y ω g x = cbEstimator σ α Y ω g x := by
  have hlaw : elevatedStructuredLaw θ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) α =
      elevatedNormalLaw θ σ α := by
    rw [elevatedStructuredLaw_apply, elevatedNormalLaw_def, smul_smul]
  refine ⟨hlaw, ?_, ?_⟩
  · rw [elevatedRiskStructured_apply, elevatedRisk_def, hlaw]
    simp_rw [quadNormSq_one]
  · rw [cbEstimatorStructured_apply, cbEstimator_apply]
    simp_rw [quadNormSq_one]
    rw [inv_one, one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring

omit [MeasurableSpace Ω] in
/-- Curvature-matched isotropic specialization (`A = S = (σ ^ 2) • 1`, `σ ≠ 0`): measuring loss in
`‖·‖_Σ^2` scales both `elevatedRisk` and `cbEstimator` by `(σ ^ 2)⁻¹`. -/
theorem cbEstimatorStructured_smul_one_self (θ : Euc n) {σ : ℝ} (hσ : σ ≠ 0) (α : ℝ)
    (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) :
    elevatedRiskStructured ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) θ
        ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) α g =
        (σ ^ 2)⁻¹ * elevatedRisk θ σ α g ∧
      cbEstimatorStructured ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) α Y ω g x =
        (σ ^ 2)⁻¹ * cbEstimator σ α Y ω g x := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  refine ⟨?_, ?_⟩
  · rw [elevatedRiskStructured_apply, elevatedRisk_def, elevatedStructuredLaw_apply,
      elevatedNormalLaw_def, smul_smul]
    simp_rw [quadNormSq_smul_one hσ2]
    exact integral_const_mul (σ ^ 2)⁻¹ _
  · have hinv : ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
        ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 :=
      Matrix.nonsing_inv_mul _ (by simp [hσ2])
    rw [cbEstimatorStructured_apply, cbEstimator_apply]
    simp_rw [quadNormSq_smul_one hσ2]
    have hsum : ∑ b : Fin B,
        ((σ ^ 2)⁻¹ * ‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 -
          (σ ^ 2)⁻¹ * ‖ω b x‖ ^ 2 / α) =
        (σ ^ 2)⁻¹ * ∑ b : Fin B,
          (‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 - ‖ω b x‖ ^ 2 / α) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hinv, Matrix.trace_one, Fintype.card_fin]
    field_simp [hσ2]

end StructuredErrors

/-! ### 3. Bregman divergence three-point identities, counterexample, and coupled bootstrap -/

section BregmanDivergence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n B : ℕ}

/-- Hilbert-space gradient formula for `bregmanDivergence`: if `φ` is differentiable at `b`, then
`bregmanDivergence φ a b = φ a - φ b - ⟪gradient φ b, a - b⟫`. -/
theorem bregmanDivergence_eq_sub_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {b : H} (hφ : DifferentiableAt ℝ φ b)
    (a : H) :
    bregmanDivergence φ a b = φ a - φ b - ⟪gradient φ b, a - b⟫ := by
  rw [(hasGradientAt_iff_hasFDerivAt.mp hφ.hasGradientAt).bregmanDivergence_eq a]
  rfl

/-- Squared Euclidean norm specialization: `D_{‖·‖²}(a, b) = ‖a - b‖ ^ 2`. -/
theorem bregmanDivergence_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) :
    bregmanDivergence (fun x : H ↦ ‖x‖ ^ 2) a b = ‖a - b‖ ^ 2 := by
  have h := bregmanDivergence_const_mul (2 : ℝ) (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) a b
  simp only [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
    bregmanDivergence_half_norm_sq] at h
  exact h

/-- Structured quadratic specialization: for any invertible symmetric matrix `A` (`A.IsHermitian`
and `IsUnit A.det`, including every `A.PosDef`), the Bregman divergence of `quadNormSq A` equals
`quadNormSq A (a - b)`. -/
theorem bregmanDivergence_quadNormSq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hA_det : IsUnit A.det) (a b : Euc n) :
    bregmanDivergence (quadNormSq A) a b = quadNormSq A (a - b) := by
  let L := A⁻¹.toEuclideanLin.toContinuousLinearMap
  have hB : HasFDerivAt (fun x : Euc n ↦ ⟪x, L x⟫)
      ((innerSL ℝ b).comp L + (innerSL ℝ (L b))) b := by
    have hpair : HasFDerivAt (fun x : Euc n ↦ (x, L x))
        ((ContinuousLinearMap.id ℝ (Euc n)).prod L) b :=
      (hasFDerivAt_id b).prodMk L.hasFDerivAt
    refine (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc n)).hasFDerivAt
      (b, L b)).comp b hpair).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply, add_apply,
      innerSL_apply_apply]
    rw [real_inner_comm (L b) v, add_comm]
  have hlin : (((innerSL ℝ b).comp L + innerSL ℝ (L b)) (a - b)) =
      ⟪b, A⁻¹.toEuclideanLin (a - b)⟫ + ⟪A⁻¹.toEuclideanLin b, a - b⟫ := by
    simp [L]
  have hinv_herm : A⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian]
    calc
      A⁻¹ᴴ = A⁻¹ᴴ * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hA_det, Matrix.mul_one]
      _ = A⁻¹ᴴ * Aᴴ * A⁻¹ := by rw [hA.eq, Matrix.mul_assoc]
      _ = (A * A⁻¹)ᴴ * A⁻¹ := by rw [Matrix.conjTranspose_mul]
      _ = A⁻¹ := by rw [Matrix.mul_nonsing_inv A hA_det, Matrix.conjTranspose_one, Matrix.one_mul]
  change bregmanDivergence (fun x : Euc n ↦ ⟪x, L x⟫) a b = _
  rw [hB.bregmanDivergence_eq a, quadNormSq_sub_eq hA a b, hlin]
  simp only [L, quadNormSq_apply, LinearMap.coe_toContinuousLinearMap']
  rw [inner_toEuclideanLin_symm hinv_herm b (a - b), inner_sub_right,
    real_inner_comm (A⁻¹.toEuclideanLin b) b]
  ring

/-- Expected out-of-sample Bregman prediction error `Err_φ(g) = E[D_φ(Ytilde, g(Y))]`. -/
def bregmanPredictionError (φ : Euc n → ℝ) (P : Measure Ω) (Y Ytilde : Ω → Euc n)
    (g : Euc n → Euc n) : ℝ :=
  ∫ x, bregmanDivergence φ (Ytilde x) (g (Y x)) ∂P

theorem bregmanPredictionError_def (φ : Euc n → ℝ) (P : Measure Ω) (Y Ytilde : Ω → Euc n) :
    bregmanPredictionError φ P Y Ytilde =
      fun g ↦ ∫ x, bregmanDivergence φ (Ytilde x) (g (Y x)) ∂P := by rfl

@[simp, grind =] theorem bregmanPredictionError_apply (φ : Euc n → ℝ) (P : Measure Ω)
    (Y Ytilde : Ω → Euc n) (g : Euc n → Euc n) :
    bregmanPredictionError φ P Y Ytilde g =
      ∫ x, bregmanDivergence φ (Ytilde x) (g (Y x)) ∂P := by rfl

/-- When `φ(x) = ‖x‖ ^ 2`, `bregmanPredictionError` reduces to squared-loss prediction error
`∫ x, ‖Ytilde x - g (Y x)‖ ^ 2 ∂P`. -/
theorem bregmanPredictionError_norm_sq (P : Measure Ω) (Y Ytilde : Ω → Euc n)
    (g : Euc n → Euc n) :
    bregmanPredictionError (fun x : Euc n ↦ ‖x‖ ^ 2) P Y Ytilde g =
      ∫ x, ‖Ytilde x - g (Y x)‖ ^ 2 ∂P := by
  rw [bregmanPredictionError_apply]
  simp_rw [bregmanDivergence_norm_sq]

/-- Counterexample to the uncomposed-gradient display in `prop:three_point_breg`: on `Euc 1` with
`φ(x) = ‖x‖ ^ 2` (strictly convex and differentiable everywhere), `g = 0`, and mutually
independent Gaussian vectors `U ~ N(e₀, I₁)`, `V ~ N(0, I₁)`, `W ~ N(e₀, I₁)`, the difference
`E[D_φ(V, g(U))] - E[D_φ(W, g(U))]` equals `-1`, whereas
`E[φ(V)] - E[φ(W)] + ⟪E[∇φ(U)], E[W] - E[V]⟫` with `∇φ` evaluated at `U` instead of `g(U)` equals
`1`. -/
theorem exists_three_point_bregman_uncomposed_gradient_ne :
    ∃ (P : Measure (Fin 3 → Euc 1)) (_ : IsProbabilityMeasure P)
      (φ : Euc 1 → ℝ) (g : Euc 1 → Euc 1) (U V W : (Fin 3 → Euc 1) → Euc 1),
      StrictConvexOn ℝ Set.univ φ ∧
      Differentiable ℝ φ ∧
      Measurable g ∧
      iIndepFun ![U, V, W] P ∧
      HasGaussianLaw U P ∧ HasGaussianLaw V P ∧ HasGaussianLaw W P ∧
      Integrable (φ ∘ V) P ∧ Integrable (φ ∘ W) P ∧ Integrable (gradient φ ∘ U) P ∧
      Integrable (fun x ↦ bregmanDivergence φ (V x) (g (U x))) P ∧
      Integrable (fun x ↦ bregmanDivergence φ (W x) (g (U x))) P ∧
      (∫ x, bregmanDivergence φ (V x) (g (U x)) ∂P) -
          ∫ x, bregmanDivergence φ (W x) (g (U x)) ∂P ≠
        (∫ x, φ (V x) ∂P) - (∫ x, φ (W x) ∂P) +
          ⟪∫ x, gradient φ (U x) ∂P, (∫ x, W x ∂P) - ∫ x, V x ∂P⟫ := by
  let e₀ : Euc 1 := EuclideanSpace.single 0 1
  let μs : Fin 3 → Measure (Euc 1) :=
    ![normalMeansLaw e₀ 1, normalMeansLaw 0 1, normalMeansLaw e₀ 1]
  have hprob : ∀ i : Fin 3, IsProbabilityMeasure (μs i) := by
    intro i; fin_cases i <;> dsimp [μs] <;> infer_instance
  let P : Measure (Fin 3 → Euc 1) := Measure.pi μs
  let φ : Euc 1 → ℝ := fun x ↦ ‖x‖ ^ 2
  let g : Euc 1 → Euc 1 := fun _ ↦ 0
  let U : (Fin 3 → Euc 1) → Euc 1 := fun p ↦ p 0
  let V : (Fin 3 → Euc 1) → Euc 1 := fun p ↦ p 1
  let W : (Fin 3 → Euc 1) → Euc 1 := fun p ↦ p 2
  have hφ_grad (x : Euc 1) : HasGradientAt φ ((2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := (hasFDerivAt_half_norm_sq x).const_mul (2 : ℝ)
    simp only [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] at h
    convert h using 1
    ext y; simp
  have hφ_diff : Differentiable ℝ φ := fun x ↦ (hφ_grad x).differentiableAt
  have hgrad_eq : gradient φ = fun x : Euc 1 ↦ (2 : ℝ) • x := by
    ext x : 1; exact (hφ_grad x).gradient
  have hφ_strict : StrictConvexOn ℝ Set.univ φ := by
    rw [strictConvexOn_univ_iff_bregmanDivergence_pos hφ_diff]
    intro x y hxy
    rw [bregmanDivergence_norm_sq]
    exact sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  have hU_law : HasLaw U (normalMeansLaw e₀ 1) P :=
    (MeasureTheory.measurePreserving_eval μs 0).hasLaw
  have hV_law : HasLaw V (normalMeansLaw 0 1) P :=
    (MeasureTheory.measurePreserving_eval μs 1).hasLaw
  have hW_law : HasLaw W (normalMeansLaw e₀ 1) P :=
    (MeasureTheory.measurePreserving_eval μs 2).hasLaw
  have hUVW : iIndepFun ![U, V, W] P := by
    have hpi := iIndepFun_pi (μ := μs) (fun _ ↦ measurable_id.aemeasurable)
    convert hpi using 1
    ext i p; fin_cases i <;> rfl
  have hU_L2 : MemLp U 2 P := hU_law.memLp IsGaussian.memLp_two_id
  have hV_L2 : MemLp V 2 P := hV_law.memLp IsGaussian.memLp_two_id
  have hW_L2 : MemLp W 2 P := hW_law.memLp IsGaussian.memLp_two_id
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
  have hV_sq : ∫ x, ‖V x‖ ^ 2 ∂P = 1 := by
    have h := integral_quadNormSq_of_hasLaw_gaussian (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.PosSemidef.one.smul (sq_nonneg (1 : ℝ)))
      (by rwa [normalMeansLaw_def] at hV_law)
    simp only [quadNormSq_one, norm_zero, inv_one, one_mul, one_pow, one_smul,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_one] at h
    linarith
  have hW_sq : ∫ x, ‖W x‖ ^ 2 ∂P = 2 := by
    have h := integral_quadNormSq_of_hasLaw_gaussian (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.PosSemidef.one.smul (sq_nonneg (1 : ℝ)))
      (by rwa [normalMeansLaw_def] at hW_law)
    simp only [quadNormSq_one, he₀_sq, inv_one, one_mul, one_pow, one_smul,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_one] at h
    linarith
  have hU_mean : ∫ x, U x ∂P = e₀ :=
    TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
      (by rwa [normalMeansLaw_def] at hU_law)
  have hV_mean : ∫ x, V x ∂P = 0 :=
    TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
      (by rwa [normalMeansLaw_def] at hV_law)
  have hW_mean : ∫ x, W x ∂P = e₀ :=
    TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
      (by rwa [normalMeansLaw_def] at hW_law)
  refine ⟨P, inferInstance, φ, g, U, V, W, hφ_strict, hφ_diff, measurable_const, hUVW,
    ⟨hU_law.aemeasurable, hU_law.map_eq.symm ▸ inferInstance⟩,
    ⟨hV_law.aemeasurable, hV_law.map_eq.symm ▸ inferInstance⟩,
    ⟨hW_law.aemeasurable, hW_law.map_eq.symm ▸ inferInstance⟩,
    hV_L2.norm.integrable_sq, hW_L2.norm.integrable_sq,
    by rw [hgrad_eq, Function.comp_def]; exact (hU_L2.integrable one_le_two).smul (2 : ℝ),
    by simp_rw [φ, g, bregmanDivergence_norm_sq, sub_zero]; exact hV_L2.norm.integrable_sq,
    by simp_rw [φ, g, bregmanDivergence_norm_sq, sub_zero]; exact hW_L2.norm.integrable_sq, ?_⟩
  simp_rw [hgrad_eq, φ, g, bregmanDivergence_norm_sq, sub_zero]
  rw [integral_smul, hV_sq, hW_sq, hU_mean, hV_mean, hW_mean, sub_zero, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀_sq]
  norm_num

/-- Integrability of `x ↦ bregmanDivergence φ (Z x) (g (U x))` under independence of `U` and `Z`
from integrability of `Z`, `φ ∘ Z`, `φ ∘ g ∘ U`, `gradient φ ∘ g ∘ U`, and
`x ↦ ⟪gradient φ (g (U x)), g (U x)⟫`. -/
theorem integrable_bregmanDivergence_comp_of_indepFun {φ : Euc n → ℝ}
    (hφ : Differentiable ℝ φ) {U Z : Ω → Euc n} {g : Euc n → Euc n}
    (hg_meas : Measurable g) (hUZ : IndepFun U Z P) (hZ : Integrable Z P)
    (hφZ : Integrable (φ ∘ Z) P) (hφgU : Integrable (φ ∘ g ∘ U) P)
    (hgrad : Integrable (gradient φ ∘ g ∘ U) P)
    (hgrad_inner : Integrable (fun x ↦ ⟪gradient φ (g (U x)), g (U x)⟫) P) :
    Integrable (fun x ↦ bregmanDivergence φ (Z x) (g (U x))) P := by
  have hind : IndepFun (gradient φ ∘ g ∘ U) Z P :=
    hUZ.comp ((TauCeti.measurable_gradient φ).comp hg_meas) measurable_id
  have hcross : Integrable (fun x ↦ ⟪gradient φ (g (U x)), Z x⟫) P :=
    hind.integrable_bilin hgrad hZ (innerSL ℝ)
  have hpt (x : Ω) : bregmanDivergence φ (Z x) (g (U x)) =
      ((φ ∘ Z) x - (φ ∘ g ∘ U) x - ⟪gradient φ (g (U x)), Z x⟫) +
        ⟪gradient φ (g (U x)), g (U x)⟫ := by
    rw [bregmanDivergence_eq_sub_inner_gradient (hφ (g (U x))), inner_sub_right]
    simp only [Function.comp_apply]; ring
  exact (((hφZ.sub hφgU).sub hcross).add hgrad_inner).congr
    (Filter.Eventually.of_forall fun x ↦ (hpt x).symm)

private lemma integral_bregmanDivergence_comp_indep {φ : Euc n → ℝ}
    (hφ : Differentiable ℝ φ) {U Z : Ω → Euc n} {g : Euc n → Euc n}
    (hg_meas : Measurable g) (hUZ : IndepFun U Z P) (hZ : Integrable Z P)
    (hφZ : Integrable (φ ∘ Z) P) (hφgU : Integrable (φ ∘ g ∘ U) P)
    (hgrad : Integrable (gradient φ ∘ g ∘ U) P)
    (hgrad_inner : Integrable (fun x ↦ ⟪gradient φ (g (U x)), g (U x)⟫) P) :
    ∫ x, bregmanDivergence φ (Z x) (g (U x)) ∂P =
      (∫ x, φ (Z x) ∂P) - (∫ x, φ (g (U x)) ∂P) -
        ⟪∫ x, gradient φ (g (U x)) ∂P, ∫ x, Z x ∂P⟫ +
        ∫ x, ⟪gradient φ (g (U x)), g (U x)⟫ ∂P := by
  have hind : IndepFun (gradient φ ∘ g ∘ U) Z P :=
    hUZ.comp ((TauCeti.measurable_gradient φ).comp hg_meas) measurable_id
  have hcross_int : Integrable (fun x ↦ ⟪gradient φ (g (U x)), Z x⟫) P :=
    hind.integrable_bilin hgrad hZ (innerSL ℝ)
  have hcross_eq : ∫ x, ⟪gradient φ (g (U x)), Z x⟫ ∂P =
      ⟪∫ x, gradient φ (g (U x)) ∂P, ∫ x, Z x ∂P⟫ :=
    hind.integral_bilin hgrad hZ (innerSL ℝ)
  have hpt (x : Ω) : bregmanDivergence φ (Z x) (g (U x)) =
      ((φ (Z x) - φ (g (U x))) - ⟪gradient φ (g (U x)), Z x⟫) +
        ⟪gradient φ (g (U x)), g (U x)⟫ := by
    rw [bregmanDivergence_eq_sub_inner_gradient (hφ (g (U x))), inner_sub_right]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (f := fun x ↦ (φ (Z x) - φ (g (U x))) - ⟪gradient φ (g (U x)), Z x⟫)
      (g := fun x ↦ ⟪gradient φ (g (U x)), g (U x)⟫) ((hφZ.sub hφgU).sub hcross_int) hgrad_inner,
    integral_sub (f := fun x ↦ φ (Z x) - φ (g (U x)))
      (g := fun x ↦ ⟪gradient φ (g (U x)), Z x⟫) (hφZ.sub hφgU) hcross_int,
    integral_sub (f := fun x ↦ φ (Z x)) (g := fun x ↦ φ (g (U x))) hφZ hφgU, hcross_eq]

/-- Repaired three-point Bregman-divergence identity: for differentiable `φ`, measurable `g`, and
`U` independent of `V` and of `W`,
`E[D_φ(V, g(U))] - E[D_φ(W, g(U))] = E[φ(V)] - E[φ(W)] + ⟪E[∇φ(g(U))], E[W] - E[V]⟫`. -/
theorem three_point_bregman_sub {φ : Euc n → ℝ}
    (hφ : Differentiable ℝ φ) {U V W : Ω → Euc n} {g : Euc n → Euc n}
    (hg_meas : Measurable g) (hUV : IndepFun U V P) (hUW : IndepFun U W P)
    (hV : Integrable V P) (hW : Integrable W P)
    (hφV : Integrable (φ ∘ V) P) (hφW : Integrable (φ ∘ W) P)
    (hφgU : Integrable (φ ∘ g ∘ U) P) (hgrad : Integrable (gradient φ ∘ g ∘ U) P)
    (hgrad_inner : Integrable (fun x ↦ ⟪gradient φ (g (U x)), g (U x)⟫) P) :
    (∫ x, bregmanDivergence φ (V x) (g (U x)) ∂P) -
        ∫ x, bregmanDivergence φ (W x) (g (U x)) ∂P =
      (∫ x, φ (V x) ∂P) - (∫ x, φ (W x) ∂P) +
        ⟪∫ x, gradient φ (g (U x)) ∂P, (∫ x, W x ∂P) - ∫ x, V x ∂P⟫ := by
  rw [integral_bregmanDivergence_comp_indep hφ hg_meas hUV hV hφV hφgU hgrad hgrad_inner,
     integral_bregmanDivergence_comp_indep hφ hg_meas hUW hW hφW hφgU hgrad hgrad_inner,
    inner_sub_right]; ring

/-- Mutual-independence specialization of `three_point_bregman_sub` for `iIndepFun ![U, V, W] P`. -/
theorem three_point_bregman_sub_of_iIndepFun {φ : Euc n → ℝ}
    (hφ : Differentiable ℝ φ) {U V W : Ω → Euc n} {g : Euc n → Euc n}
    (hg_meas : Measurable g) (hUVW : iIndepFun ![U, V, W] P)
    (hV : Integrable V P) (hW : Integrable W P)
    (hφV : Integrable (φ ∘ V) P) (hφW : Integrable (φ ∘ W) P)
    (hφgU : Integrable (φ ∘ g ∘ U) P) (hgrad : Integrable (gradient φ ∘ g ∘ U) P)
    (hgrad_inner : Integrable (fun x ↦ ⟪gradient φ (g (U x)), g (U x)⟫) P) :
    (∫ x, bregmanDivergence φ (V x) (g (U x)) ∂P) -
        ∫ x, bregmanDivergence φ (W x) (g (U x)) ∂P =
      (∫ x, φ (V x) ∂P) - (∫ x, φ (W x) ∂P) +
        ⟪∫ x, gradient φ (g (U x)) ∂P, (∫ x, W x ∂P) - ∫ x, V x ∂P⟫ :=
  three_point_bregman_sub hφ hg_meas
    (by simpa using hUVW.indepFun (by decide : (0 : Fin 3) ≠ 1))
    (by simpa using hUVW.indepFun (by decide : (0 : Fin 3) ≠ 2))
    hV hW hφV hφW hφgU hgrad hgrad_inner

/-- Equal-mean identically-distributed Bregman three-point identity: when `E[V] = E[W]` and `U` has
the same distribution as `V`, `E[D_φ(V, g(U))] = E[D_φ(W, g(U))] + E[φ(U)] - E[φ(W)]`. -/
theorem three_point_bregman_iid {φ : Euc n → ℝ}
    (hφ : Differentiable ℝ φ) {U V W : Ω → Euc n} {g : Euc n → Euc n}
    (hg_meas : Measurable g) (hUV : IndepFun U V P) (hUW : IndepFun U W P)
    (hV : Integrable V P) (hW : Integrable W P)
    (hφV : Integrable (φ ∘ V) P) (hφW : Integrable (φ ∘ W) P)
    (hφgU : Integrable (φ ∘ g ∘ U) P) (hgrad : Integrable (gradient φ ∘ g ∘ U) P)
    (hgrad_inner : Integrable (fun x ↦ ⟪gradient φ (g (U x)), g (U x)⟫) P)
    (hmean : ∫ x, V x ∂P = ∫ x, W x ∂P) (hid : IdentDistrib U V P P) :
    ∫ x, bregmanDivergence φ (V x) (g (U x)) ∂P =
      (∫ x, bregmanDivergence φ (W x) (g (U x)) ∂P) +
        (∫ x, φ (U x) ∂P) - ∫ x, φ (W x) ∂P := by
  have hsub := three_point_bregman_sub hφ hg_meas hUV hUW hV hW hφV hφW hφgU hgrad hgrad_inner
  have hUV_φ : ∫ x, φ (U x) ∂P = ∫ x, φ (V x) ∂P :=
    (hid.comp hφ.continuous.measurable).integral_eq
  rw [← hmean, sub_self, inner_zero_right, add_zero, ← hUV_φ] at hsub
  linarith

/-- General `B`-draw coupled-bootstrap Bregman prediction-error estimator
`(1 / B) * ∑ b, (D_φ(Y^{\dagger b}, g(Y^{*b})) + φ(Y^{*b}) - φ(Y^{\dagger b}))` associated with
coupled draw pairs `(Y^{*b}, Y^{\dagger b})`. -/
def bregmanCoupledEstimator (φ : Euc n → ℝ) (Ystar Ydag : Fin B → Ω → Euc n) (g : Euc n → Euc n)
    (x : Ω) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B,
    (bregmanDivergence φ (Ydag b x) (g (Ystar b x)) + φ (Ystar b x) - φ (Ydag b x))

omit [MeasurableSpace Ω] in
theorem bregmanCoupledEstimator_def (φ : Euc n → ℝ) (Ystar Ydag : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) :
    bregmanCoupledEstimator φ Ystar Ydag g = fun x ↦
      (B : ℝ)⁻¹ * ∑ b : Fin B,
        (bregmanDivergence φ (Ydag b x) (g (Ystar b x)) + φ (Ystar b x) - φ (Ydag b x)) := by rfl

omit [MeasurableSpace Ω] in
@[simp, grind =] theorem bregmanCoupledEstimator_apply (φ : Euc n → ℝ)
    (Ystar Ydag : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) :
    bregmanCoupledEstimator φ Ystar Ydag g x =
      (B : ℝ)⁻¹ * ∑ b : Fin B,
        (bregmanDivergence φ (Ydag b x) (g (Ystar b x)) + φ (Ystar b x) - φ (Ydag b x)) := by rfl

/-- Single-draw three-criteria coupled-bootstrap unbiasedness under Bregman divergence: if
`Ystar` and `Ydag` are independent with equal means `E[Ystar] = E[Ydag]` and `YtildeStar` is an
independent identically-distributed copy of `Ystar`, then
`D_φ(Ydag, g(Ystar)) + φ(Ystar) - φ(Ydag)` is unbiased for the elevated Bregman prediction error
`bregmanPredictionError φ P Ystar YtildeStar g`. -/
theorem integral_bregmanDivergence_coupled_eq {φ : Euc n → ℝ}
    (hφ : Differentiable ℝ φ) {Ystar YtildeStar Ydag : Ω → Euc n} {g : Euc n → Euc n}
    (hg_meas : Measurable g) (hind_coupled : IndepFun Ystar Ydag P)
    (hind_copy : IndepFun Ystar YtildeStar P) (hid_copy : IdentDistrib Ystar YtildeStar P P)
    (hmean_eq : ∫ x, Ystar x ∂P = ∫ x, Ydag x ∂P)
    (hYstar : Integrable Ystar P) (hYdag : Integrable Ydag P)
    (hφYstar : Integrable (φ ∘ Ystar) P) (hφYdag : Integrable (φ ∘ Ydag) P)
    (hφg : Integrable (φ ∘ g ∘ Ystar) P) (hgrad : Integrable (gradient φ ∘ g ∘ Ystar) P)
    (hgrad_inner : Integrable (fun x ↦ ⟪gradient φ (g (Ystar x)), g (Ystar x)⟫) P) :
    ∫ x, (bregmanDivergence φ (Ydag x) (g (Ystar x)) + φ (Ystar x) - φ (Ydag x)) ∂P =
      bregmanPredictionError φ P Ystar YtildeStar g := by
  have hYtilde : Integrable YtildeStar P := hid_copy.integrable_iff.mp hYstar
  have hφYtilde : Integrable (φ ∘ YtildeStar) P :=
    (hid_copy.comp hφ.continuous.measurable).integrable_iff.mp hφYstar
  have hmean_tilde : ∫ x, YtildeStar x ∂P = ∫ x, Ydag x ∂P :=
    hid_copy.integral_eq.symm.trans hmean_eq
  have hiid := three_point_bregman_iid hφ hg_meas hind_copy hind_coupled hYtilde hYdag
    hφYtilde hφYdag hφg hgrad hgrad_inner hmean_tilde hid_copy
  have hD_int := integrable_bregmanDivergence_comp_of_indepFun hφ hg_meas hind_coupled hYdag
    hφYdag hφg hgrad hgrad_inner
  rw [bregmanPredictionError_apply,
    integral_sub (f := fun x ↦ bregmanDivergence φ (Ydag x) (g (Ystar x)) + φ (Ystar x))
      (g := fun x ↦ φ (Ydag x)) (hD_int.add hφYstar) hφYdag,
    integral_add (f := fun x ↦ bregmanDivergence φ (Ydag x) (g (Ystar x)))
      (g := fun x ↦ φ (Ystar x)) hD_int hφYstar, hiid]

/-- Unbiasedness of the `B`-draw coupled-bootstrap Bregman estimator `bregmanCoupledEstimator` for
`bregmanPredictionError φ P (Ystar b₀) YtildeStar g` when each draw `(Ystar b, Ydag b)` satisfies
the three coupled-bootstrap criteria (`0 < B`). -/
theorem integral_bregmanCoupledEstimator_eq [IsProbabilityMeasure P] {φ : Euc n → ℝ}
    (hφ : Differentiable ℝ φ) (hB : 0 < B) {Ystar Ydag : Fin B → Ω → Euc n}
    {YtildeStar : Ω → Euc n} {g : Euc n → Euc n} (hg_meas : Measurable g)
    (hind_coupled : ∀ b, IndepFun (Ystar b) (Ydag b) P)
    (hind_copy : ∀ b, IndepFun (Ystar b) YtildeStar P)
    (hid_copy : ∀ b, IdentDistrib (Ystar b) YtildeStar P P)
    (hmean_eq : ∀ b, ∫ x, Ystar b x ∂P = ∫ x, Ydag b x ∂P)
    (hYstar : ∀ b, Integrable (Ystar b) P) (hYdag : ∀ b, Integrable (Ydag b) P)
    (hφYstar : ∀ b, Integrable (φ ∘ Ystar b) P) (hφYdag : ∀ b, Integrable (φ ∘ Ydag b) P)
    (hφg : ∀ b, Integrable (φ ∘ g ∘ Ystar b) P)
    (hgrad : ∀ b, Integrable (gradient φ ∘ g ∘ Ystar b) P)
    (hgrad_inner : ∀ b, Integrable (fun x ↦ ⟪gradient φ (g (Ystar b x)), g (Ystar b x)⟫) P)
    (b₀ : Fin B) :
    ∫ x, bregmanCoupledEstimator φ Ystar Ydag g x ∂P =
      bregmanPredictionError φ P (Ystar b₀) YtildeStar g := by
  have hterm_int (b : Fin B) : Integrable
      (fun x ↦ bregmanDivergence φ (Ydag b x) (g (Ystar b x)) + φ (Ystar b x) - φ (Ydag b x)) P :=
    ((integrable_bregmanDivergence_comp_of_indepFun hφ hg_meas (hind_coupled b) (hYdag b)
      (hφYdag b) (hφg b) (hgrad b) (hgrad_inner b)).add (hφYstar b)).sub (hφYdag b)
  have hpair_eq (b : Fin B) :
      bregmanPredictionError φ P (Ystar b) YtildeStar g =
        bregmanPredictionError φ P (Ystar b₀) YtildeStar g := by
    have h1 : P.map (fun x ↦ (Ystar b x, YtildeStar x)) =
        P.map (fun x ↦ (Ystar b₀ x, YtildeStar x)) := by
      rw [(hind_copy b).map_prod_eq_prod_map_map (hid_copy b).aemeasurable_fst
          (hid_copy b).aemeasurable_snd,
        (hind_copy b₀).map_prod_eq_prod_map_map (hid_copy b₀).aemeasurable_fst
          (hid_copy b₀).aemeasurable_snd,
        (hid_copy b).map_eq, (hid_copy b₀).map_eq]
    have hmeas_D : Measurable (fun p : Euc n × Euc n ↦ bregmanDivergence φ p.2 (g p.1)) := by
      have hpt : (fun p : Euc n × Euc n ↦ bregmanDivergence φ p.2 (g p.1)) =
          fun p ↦ φ p.2 - φ (g p.1) - ⟪gradient φ (g p.1), p.2 - g p.1⟫ := by
        ext p; exact bregmanDivergence_eq_sub_inner_gradient (hφ (g p.1)) p.2
      rw [hpt]
      exact ((hφ.continuous.measurable.comp measurable_snd).sub
        (hφ.continuous.measurable.comp (hg_meas.comp measurable_fst))).sub
        (continuous_inner.measurable.comp
          (((TauCeti.measurable_gradient φ).comp (hg_meas.comp measurable_fst)).prodMk
            (measurable_snd.sub (hg_meas.comp measurable_fst))))
    have hident : IdentDistrib (fun x ↦ (Ystar b x, YtildeStar x))
        (fun x ↦ (Ystar b₀ x, YtildeStar x)) P P :=
      ⟨(hid_copy b).aemeasurable_fst.prodMk (hid_copy b).aemeasurable_snd,
        (hid_copy b₀).aemeasurable_fst.prodMk (hid_copy b₀).aemeasurable_snd, h1⟩
    simpa only [bregmanPredictionError_apply, Function.comp_def] using
      (hident.comp hmeas_D).integral_eq
  rw [bregmanCoupledEstimator_def, integral_const_mul, integral_finsetSum _ fun b _ ↦ hterm_int b]
  have hsum : ∑ b : Fin B,
      ∫ x, (bregmanDivergence φ (Ydag b x) (g (Ystar b x)) + φ (Ystar b x) - φ (Ydag b x)) ∂P =
      ∑ _ : Fin B, bregmanPredictionError φ P (Ystar b₀) YtildeStar g :=
    Finset.sum_congr rfl fun b _ ↦
      (integral_bregmanDivergence_coupled_eq hφ hg_meas (hind_coupled b) (hind_copy b)
        (hid_copy b) (hmean_eq b) (hYstar b) (hYdag b) (hφYstar b) (hφYdag b) (hφg b)
        (hgrad b) (hgrad_inner b)).trans (hpair_eq b)
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  field_simp [hB0]

end BregmanDivergence

end Papers.arxiv_2111_09447
