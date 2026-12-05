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

public import PaperLib.Analysis.Matrix.BauerHouseholder
public import Papers.arxiv_2107_06194.Defs
import Mathlib.Order.Filter.Extr

/-!
# Unconstrained Portfolio Optimizations and Kantorovich Angle Bounds

Global optimality, strict uniqueness, moments, Lagrange stationarity, and Capital Market Line
identities for unconstrained portfolio optimizations I–IV, together with the Kantorovich
inequality, whitening derivation of unconstrained `α`-weight cosine and angle bounds, portfolio
specializations, identity-covariance alignment, and signed extremal-eigenvector attainment.

## Main declarations

* `Papers.arxiv_2107_06194.portReturn_sq_le_invQuadC_mul_portVariance`,
  `Papers.arxiv_2107_06194.isMinOn_optPortfolioII_eq`,
  `Papers.arxiv_2107_06194.isMinOn_optPortfolioII_ge`,
  `Papers.arxiv_2107_06194.isMaxOn_optPortfolioI`,
  `Papers.arxiv_2107_06194.isMaxOn_optPortfolioIII`,
  `Papers.arxiv_2107_06194.isMaxOn_optPortfolioIV`,
  `Papers.arxiv_2107_06194.sharpeRatio_eq_sqrt_invQuadC_iff`
* `Papers.arxiv_2107_06194.kantorovich_quadratic_ratio_ge`,
  `Papers.arxiv_2107_06194.alphaCos_smul_inv_ge_minimaxDegeneracy`,
  `Papers.arxiv_2107_06194.unconstrained_minimax_angle_attainment_signed`,
  `Papers.arxiv_2107_06194.exists_unconstrained_minimax_angle_attainment`

## Source correspondence

* `LDTG-RPC-007-arxiv.tex` (`arXiv:2107.06194v5`), Sections 1.2–1.3, Table 1
  (`tab:unconstrainedMV`),
  Theorem 1 (`thm:kant`, `eq:kant1`), eqs. (`eq:0`)–(`eq:12`), (`eq:goltjones3`), Figure 1
  (`fig:geometry1`), Appendix C (`eq:G1`, `eq:G2`), and Appendix E (`eq:mrg16`–`eq:mrg23`).

## Formalization notes

In `isMinOn_optPortfolioII_ge`, `eq_optPortfolioII_of_portReturn_ge_of_le`, and
`portReturn_optPortfolioII_eq_cml`, the inequality-constrained Problem II includes the sharp
nonnegativity guard `0 ≤ α₀` so the return floor binds.
-/

public section

namespace Papers.arxiv_2107_06194

open scoped InnerProductSpace Matrix MatrixOrder

/-! ### Unconstrained Optimizations I–IV, Moments, and Capital Market Line -/

section UnconstrainedOptimality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ ι) : ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq,
    real_inner_comm]

private lemma toEuclideanLin_inv_cancel {S : Matrix ι ι ℝ} (hS : IsUnit S)
    (x : EuclideanSpace ℝ ι) : S.toEuclideanLin (S⁻¹.toEuclideanLin x) = x := by
  have hmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  calc S.toEuclideanLin (S⁻¹.toEuclideanLin x) = (S * S⁻¹).toEuclideanLin x := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    _ = x := by simp [hmul, Matrix.toEuclideanLin]

private lemma portVariance_sub_smul_inv {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α θ : EuclideanSpace ℝ ι) (c : ℝ) : portVariance S (θ - c • S⁻¹.toEuclideanLin α) =
      portVariance S θ - 2 * c * portReturn α θ + c ^ 2 * invQuadC S α := by
  rw [portVariance_def, map_sub, map_smul, toEuclideanLin_inv_cancel hS.isUnit]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
  rw [inner_toEuclideanLin_symm hS.isHermitian (S⁻¹.toEuclideanLin α) θ,
    toEuclideanLin_inv_cancel hS.isUnit, real_inner_comm α θ,
    real_inner_comm α (S⁻¹.toEuclideanLin α), ← portVariance_def, ← portReturn_def, ← invQuadC_def]
  ring

/-- Cauchy-Schwarz inequality in the positive-definite covariance metric `S`. -/
theorem portReturn_sq_le_invQuadC_mul_portVariance {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α θ : EuclideanSpace ℝ ι) : portReturn α θ ^ 2 ≤ invQuadC S α * portVariance S θ := by
  by_cases hα : α = 0
  · simp [hα]
  · have hC : 0 < invQuadC S α := invQuadC_pos hS hα
    have h0 := mul_nonneg hC.le (portVariance_nonneg hS.posSemidef
      (θ - (portReturn α θ / invQuadC S α) • S⁻¹.toEuclideanLin α))
    rw [portVariance_sub_smul_inv hS] at h0
    have hexp : invQuadC S α * (portVariance S θ - 2 * (portReturn α θ / invQuadC S α) *
        portReturn α θ + (portReturn α θ / invQuadC S α) ^ 2 * invQuadC S α) =
        invQuadC S α * portVariance S θ - portReturn α θ ^ 2 := by field_simp [hC.ne']; ring
    linarith

/-- For positive-definite `S` and nonzero `α`, `optPortfolioII S α α_p` achieves return `α_p`. -/
theorem portReturn_optPortfolioII {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) (α_p : ℝ) : portReturn α (optPortfolioII S α α_p) = α_p := by
  rw [optPortfolioII_def, portReturn_smul_right, portReturn_def, ← invQuadC_def,
    div_mul_cancel₀ _ (invQuadC_pos hS hα).ne']

/-- Variance `α_p ^ 2 / invQuadC S α` of `optPortfolioII S α α_p` for `S.PosDef` and `α ≠ 0`. -/
theorem portVariance_optPortfolioII {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) (α_p : ℝ) : portVariance S (optPortfolioII S α α_p) = α_p ^ 2 / invQuadC S α := by
  rw [optPortfolioII_def, portVariance_smul, portVariance_inv_toEuclideanLin hS.isUnit,
    ← invQuadC_def]; field_simp [(invQuadC_pos hS hα).ne']

private lemma portVariance_sub_optPortfolioII {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {α_p : ℝ} {θ : EuclideanSpace ℝ ι}
    (hret : portReturn α θ = α_p) : portVariance S (θ - optPortfolioII S α α_p) =
      portVariance S θ - portVariance S (optPortfolioII S α α_p) := by
  rw [portVariance_optPortfolioII hS hα, optPortfolioII_def, portVariance_sub_smul_inv hS, hret]
  field_simp [(invQuadC_pos hS hα).ne']; ring

/-- Global minimum-variance optimality under `portReturn α θ = α_p` (`S.PosDef`, `α ≠ 0`). -/
theorem isMinOn_optPortfolioII_eq {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) (α_p : ℝ) : IsMinOn (fun θ ↦ (1 / 2 : ℝ) * portVariance S θ)
      {θ | portReturn α θ = α_p} (optPortfolioII S α α_p) := by
  rw [isMinOn_iff]; intro θ hθ
  linarith [portVariance_nonneg hS.posSemidef (θ - optPortfolioII S α α_p),
    portVariance_sub_optPortfolioII hS hα hθ]

/-- Strict uniqueness for minimum-variance portfolio choice under `portReturn α θ = α_p`. -/
theorem eq_optPortfolioII_of_portReturn_eq_of_le {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {α_p : ℝ} {θ : EuclideanSpace ℝ ι}
    (hret : portReturn α θ = α_p) (hle : (1 / 2 : ℝ) * portVariance S θ ≤
      (1 / 2 : ℝ) * portVariance S (optPortfolioII S α α_p)) : θ = optPortfolioII S α α_p :=
  sub_eq_zero.mp ((portVariance_eq_zero_iff hS _).mp (by
    linarith [portVariance_nonneg hS.posSemidef (θ - optPortfolioII S α α_p),
      portVariance_sub_optPortfolioII hS hα hret]))

/-- Global minimum-variance optimality on `{θ | α₀ ≤ portReturn α θ}` (`S.PosDef`, `0 ≤ α₀`). -/
theorem isMinOn_optPortfolioII_ge {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) : IsMinOn (fun θ ↦ (1 / 2 : ℝ) * portVariance S θ)
      {θ | α₀ ≤ portReturn α θ} (optPortfolioII S α α₀) := by
  rw [isMinOn_iff]; intro θ hθ; have hC : 0 < invQuadC S α := invQuadC_pos hS hα
  have hsq := (pow_le_pow_left₀ hα₀ hθ 2).trans (portReturn_sq_le_invQuadC_mul_portVariance hS α θ)
  linarith [show portVariance S (optPortfolioII S α α₀) ≤ portVariance S θ by
    rw [portVariance_optPortfolioII hS hα, div_le_iff₀ hC]; linarith]

/-- Strict uniqueness of `optPortfolioII S α α₀` over `{θ | α₀ ≤ portReturn α θ}` (`0 ≤ α₀`). -/
theorem eq_optPortfolioII_of_portReturn_ge_of_le {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) {θ : EuclideanSpace ℝ ι}
    (hret : α₀ ≤ portReturn α θ) (hle : (1 / 2 : ℝ) * portVariance S θ ≤
      (1 / 2 : ℝ) * portVariance S (optPortfolioII S α α₀)) : θ = optPortfolioII S α α₀ := by
  have hC : 0 < invQuadC S α := invQuadC_pos hS hα
  have hvar : portVariance S θ ≤ α₀ ^ 2 / invQuadC S α := by
    rw [← portVariance_optPortfolioII hS hα]; linarith
  have hcs := (portReturn_sq_le_invQuadC_mul_portVariance hS α θ).trans
    ((mul_le_mul_of_nonneg_left hvar hC.le).trans_eq (mul_div_cancel₀ _ hC.ne'))
  exact eq_optPortfolioII_of_portReturn_eq_of_le hS hα
    (le_antisymm ((sq_le_sq₀ (hα₀.trans hret) hα₀).mp hcs) hret) hle

/-- For positive-definite `S` and nonzero `α`, `portVariance S (optPortfolioI S α σ₀) = σ₀ ^ 2`. -/
theorem portVariance_optPortfolioI {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) (σ₀ : ℝ) : portVariance S (optPortfolioI S α σ₀) = σ₀ ^ 2 := by
  have hC : 0 < invQuadC S α := invQuadC_pos hS hα
  rw [optPortfolioI_def, portVariance_smul, portVariance_inv_toEuclideanLin hS.isUnit,
    ← invQuadC_def, div_pow, Real.sq_sqrt hC.le, div_mul_cancel₀ _ hC.ne']

/-- Volatility `portStdDev S (optPortfolioI S α σ₀) = σ₀` for `S.PosDef`, `α ≠ 0`, `0 ≤ σ₀`. -/
theorem portStdDev_optPortfolioI {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) : portStdDev S (optPortfolioI S α σ₀) = σ₀ := by
  rw [portStdDev_def, portVariance_optPortfolioI hS hα, Real.sqrt_sq hσ₀]

/-- Expected return `σ₀ * √(invQuadC S α)` of `optPortfolioI S α σ₀` for `S.PosDef` and `α ≠ 0`. -/
theorem portReturn_optPortfolioI {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) (σ₀ : ℝ) : portReturn α (optPortfolioI S α σ₀) =
      σ₀ * Real.sqrt (invQuadC S α) := by
  have hC : 0 < invQuadC S α := invQuadC_pos hS hα
  rw [optPortfolioI_def, portReturn_smul_right, portReturn_def, ← invQuadC_def, div_mul_eq_mul_div,
    div_eq_iff (Real.sqrt_pos.mpr hC).ne', mul_assoc, Real.mul_self_sqrt hC.le]

/-- Gearing `σ₀ * invQuadB S α / √(invQuadC S α)` of `optPortfolioI S α σ₀` (`S.IsHermitian`). -/
theorem portGearing_optPortfolioI {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (α : EuclideanSpace ℝ ι) (σ₀ : ℝ) : portGearing (optPortfolioI S α σ₀) =
      σ₀ * invQuadB S α / Real.sqrt (invQuadC S α) := by
  rw [optPortfolioI_def, portGearing_smul, portGearing_inv_toEuclideanLin hS, div_mul_eq_mul_div]

/-- First-order Lagrange stationarity and multiplier relations for `optPortfolioI S α σ₀`. -/
theorem optPortfolioI_lagrange_stationarity {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    let l := Real.sqrt (invQuadC S α) / (2 * σ₀)
    0 < l ∧ -α + (2 * l) • S.toEuclideanLin (optPortfolioI S α σ₀) = 0 ∧
      (2 * l) * portReturn α (optPortfolioI S α σ₀) = invQuadC S α ∧
      (2 * l) ^ 2 * σ₀ ^ 2 = invQuadC S α := by
  intro l; have hC := invQuadC_pos hS hα; have hsC := Real.sqrt_pos.mpr hC
  have h2l : 2 * l = Real.sqrt (invQuadC S α) / σ₀ := by dsimp only [l]; field_simp [hσ₀.ne']
  refine ⟨div_pos hsC (by linarith), ?_, ?_, ?_⟩
  · rw [h2l, optPortfolioI_def, map_smul, toEuclideanLin_inv_cancel hS.isUnit, smul_smul,
      div_mul_div_cancel₀ hσ₀.ne', div_self hsC.ne', one_smul, neg_add_cancel]
  · rw [h2l, portReturn_optPortfolioI hS hα, div_mul_eq_mul_div,
      mul_comm (Real.sqrt (invQuadC S α)), mul_assoc, mul_div_cancel_left₀ _ hσ₀.ne',
      Real.mul_self_sqrt hC.le]
  · rw [h2l, div_pow, Real.sq_sqrt hC.le, div_mul_cancel₀ _ (pow_ne_zero 2 hσ₀.ne')]

/-- Global return-maximization optimality on `{θ | portVariance S θ ≤ σ₀ ^ 2}` for `0 ≤ σ₀`. -/
theorem isMaxOn_optPortfolioI {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) :
    IsMaxOn (portReturn α) {θ | portVariance S θ ≤ σ₀ ^ 2} (optPortfolioI S α σ₀) := by
  rw [isMaxOn_iff]; intro θ hθ; have hC : 0 ≤ invQuadC S α := (invQuadC_pos hS hα).le
  have hsq : portReturn α θ ^ 2 ≤ (σ₀ * Real.sqrt (invQuadC S α)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC, mul_comm]
    exact (portReturn_sq_le_invQuadC_mul_portVariance hS α θ).trans
      (mul_le_mul_of_nonneg_left hθ hC)
  rw [portReturn_optPortfolioI hS hα]; exact (le_abs_self _).trans
    ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg hσ₀ (Real.sqrt_nonneg _))).mp (by simpa using hsq))

/-- Strict uniqueness of `optPortfolioI S α σ₀` on `{θ | portVariance S θ ≤ σ₀ ^ 2}` (`0 < σ₀`). -/
theorem eq_optPortfolioI_of_portVariance_le_of_le {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {θ : EuclideanSpace ℝ ι}
    (hvar : portVariance S θ ≤ σ₀ ^ 2)
    (hret : portReturn α (optPortfolioI S α σ₀) ≤ portReturn α θ) : θ = optPortfolioI S α σ₀ := by
  have hC := invQuadC_pos hS hα
  have hret_eq : portReturn α θ = σ₀ * Real.sqrt (invQuadC S α) := by
    have hle := isMaxOn_optPortfolioI hS hα hσ₀.le hvar
    rw [portReturn_optPortfolioI hS hα] at hret hle; exact le_antisymm hle hret
  have hexp : portVariance S (θ - optPortfolioI S α σ₀) = portVariance S θ - σ₀ ^ 2 := by
    rw [optPortfolioI_def, portVariance_sub_smul_inv hS, hret_eq, div_pow, Real.sq_sqrt hC.le]
    field_simp [(Real.sqrt_pos.mpr hC).ne', hC.ne']; ring
  exact sub_eq_zero.mp ((portVariance_eq_zero_iff hS _).mp
    (by linarith [portVariance_nonneg hS.posSemidef (θ - optPortfolioI S α σ₀)]))

/-- Expected return of `optPortfolioIII S α γ` equals `invQuadC S α / γ`. -/
theorem portReturn_optPortfolioIII (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (γ : ℝ) :
    portReturn α (optPortfolioIII S α γ) = invQuadC S α / γ := by
  rw [optPortfolioIII_def, portReturn_smul_right, portReturn_def, ← invQuadC_def, inv_mul_eq_div]

/-- For positive-definite `S`, `portVariance S (optPortfolioIII S α γ) = invQuadC S α / γ ^ 2`. -/
theorem portVariance_optPortfolioIII {S : Matrix ι ι ℝ} (hS : S.PosDef) (α : EuclideanSpace ℝ ι)
    (γ : ℝ) : portVariance S (optPortfolioIII S α γ) = invQuadC S α / γ ^ 2 := by
  rw [optPortfolioIII_def, portVariance_smul, portVariance_inv_toEuclideanLin hS.isUnit,
    ← invQuadC_def, inv_pow, inv_mul_eq_div]

/-- For symmetric `S`, `portGearing (optPortfolioIII S α γ) = invQuadB S α / γ`. -/
theorem portGearing_optPortfolioIII {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (α : EuclideanSpace ℝ ι) (γ : ℝ) : portGearing (optPortfolioIII S α γ) = invQuadB S α / γ := by
  rw [optPortfolioIII_def, portGearing_smul, portGearing_inv_toEuclideanLin hS, inv_mul_eq_div]

/-- Optimal mean-variance utility `invQuadC S α / (2 * γ)` attained at `optPortfolioIII S α γ`. -/
theorem meanVarianceObj_optPortfolioIII {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) {γ : ℝ} (hγ : γ ≠ 0) : portReturn α (optPortfolioIII S α γ) -
      (γ / 2) * portVariance S (optPortfolioIII S α γ) = invQuadC S α / (2 * γ) := by
  rw [portReturn_optPortfolioIII, portVariance_optPortfolioIII hS]; field_simp [hγ]; ring

private lemma meanVarianceObj_sub_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α θ : EuclideanSpace ℝ ι) {γ : ℝ} (hγ : γ ≠ 0) :
    (portReturn α (optPortfolioIII S α γ) - (γ / 2) * portVariance S (optPortfolioIII S α γ)) -
      (portReturn α θ - (γ / 2) * portVariance S θ) =
      (γ / 2) * portVariance S (θ - optPortfolioIII S α γ) := by
  rw [meanVarianceObj_optPortfolioIII hS α hγ, optPortfolioIII_def, portVariance_sub_smul_inv hS]
  field_simp [hγ]; ring

/-- Global optimality of `optPortfolioIII S α γ` for mean-variance utility over `Set.univ`. -/
theorem isMaxOn_optPortfolioIII {S : Matrix ι ι ℝ} (hS : S.PosDef) (α : EuclideanSpace ℝ ι)
    {γ : ℝ} (hγ : 0 < γ) : IsMaxOn (fun θ ↦ portReturn α θ - (γ / 2) * portVariance S θ)
      Set.univ (optPortfolioIII S α γ) := by
  rw [isMaxOn_iff]; intro θ _
  linarith [meanVarianceObj_sub_eq hS α θ hγ.ne', mul_nonneg (show (0 : ℝ) ≤ γ / 2 by linarith)
    (portVariance_nonneg hS.posSemidef (θ - optPortfolioIII S α γ))]

/-- Strict global uniqueness of `optPortfolioIII S α γ` for mean-variance utility when `0 < γ`. -/
theorem eq_optPortfolioIII_of_le {S : Matrix ι ι ℝ} (hS : S.PosDef) (α : EuclideanSpace ℝ ι)
    {γ : ℝ} (hγ : 0 < γ) {θ : EuclideanSpace ℝ ι} (hle : portReturn α (optPortfolioIII S α γ) -
      (γ / 2) * portVariance S (optPortfolioIII S α γ) ≤
      portReturn α θ - (γ / 2) * portVariance S θ) : θ = optPortfolioIII S α γ := by
  have hprod : (γ / 2) * portVariance S (θ - optPortfolioIII S α γ) ≤ 0 := by
    linarith [meanVarianceObj_sub_eq hS α θ hγ.ne']
  exact sub_eq_zero.mp ((portVariance_eq_zero_iff hS _).mp (le_antisymm
    (nonpos_of_mul_nonpos_right hprod (by linarith)) (portVariance_nonneg hS.posSemidef _)))

/-- Global upper bound `sharpeRatio S α θ ≤ √(invQuadC S α)` on the Sharpe ratio. -/
theorem sharpeRatio_le_sqrt_invQuadC {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α θ : EuclideanSpace ℝ ι) : sharpeRatio S α θ ≤ Real.sqrt (invQuadC S α) := by
  by_cases hθ : θ = 0
  · simp [hθ, Real.sqrt_nonneg]
  · have hσ : 0 < portStdDev S θ := portStdDev_pos hS hθ
    rw [sharpeRatio_def, div_le_iff₀ hσ]
    have hsq : portReturn α θ ^ 2 ≤ (Real.sqrt (invQuadC S α) * portStdDev S θ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (invQuadC_nonneg hS.posSemidef α), sq_portStdDev hS.posSemidef]
      exact portReturn_sq_le_invQuadC_mul_portVariance hS α θ
    exact (le_abs_self _).trans
      ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hσ.le)).mp (by simpa using hsq))

/-- Any positive scalar multiple `c • S⁻¹ α` (`0 < c`) attains Sharpe ratio `√(invQuadC S α)`. -/
theorem sharpeRatio_smul_inv_toEuclideanLin {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 < c) :
    sharpeRatio S α (c • S⁻¹.toEuclideanLin α) = Real.sqrt (invQuadC S α) := by
  rw [sharpeRatio_smul_right_of_pos S α _ hc, sharpeRatio_def, portReturn_def, portStdDev_def,
    portVariance_inv_toEuclideanLin hS.isUnit, ← invQuadC_def, Real.div_sqrt]

/-- When `0 < g₀ / invQuadB S α`, `optPortfolioIV S α g₀` maximizes `sharpeRatio S α`. -/
theorem isMaxOn_optPortfolioIV {S : Matrix ι ι ℝ} (hS : S.PosDef) (α : EuclideanSpace ℝ ι)
    {g₀ : ℝ} (hg : 0 < g₀ / invQuadB S α) :
    sharpeRatio S α (optPortfolioIV S α g₀) = Real.sqrt (invQuadC S α) ∧
      IsMaxOn (sharpeRatio S α) Set.univ (optPortfolioIV S α g₀) := by
  have hatt := optPortfolioIV_def S α g₀ ▸ sharpeRatio_smul_inv_toEuclideanLin hS α hg
  exact ⟨hatt, isMaxOn_iff.mpr fun θ _ ↦ hatt ▸ sharpeRatio_le_sqrt_invQuadC hS α θ⟩

/-- Positive-ray uniqueness for Sharpe ratio maximization (`S.PosDef`, `α ≠ 0`). -/
theorem sharpeRatio_eq_sqrt_invQuadC_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) (θ : EuclideanSpace ℝ ι) :
    sharpeRatio S α θ = Real.sqrt (invQuadC S α) ↔
      ∃ c : ℝ, 0 < c ∧ θ = c • S⁻¹.toEuclideanLin α := by
  refine ⟨fun hSR ↦ ?_, fun ⟨c, hc, hθ⟩ ↦ hθ ▸ sharpeRatio_smul_inv_toEuclideanLin hS α hc⟩
  have hC := invQuadC_pos hS hα; have hsC := Real.sqrt_pos.mpr hC
  have hθ : θ ≠ 0 := by rintro rfl; rw [sharpeRatio_zero_right] at hSR; exact hsC.ne hSR
  have hσ : 0 < portStdDev S θ := portStdDev_pos hS hθ
  have hret : portReturn α θ = Real.sqrt (invQuadC S α) * portStdDev S θ :=
    (div_eq_iff hσ.ne').mp (by rwa [← sharpeRatio_def])
  have hret_sq : portReturn α θ ^ 2 = invQuadC S α * portVariance S θ := by
    rw [hret, mul_pow, Real.sq_sqrt hC.le, sq_portStdDev hS.posSemidef]
  refine ⟨portReturn α θ / invQuadC S α, div_pos (by rw [hret]; exact mul_pos hsC hσ) hC, ?_⟩
  exact sub_eq_zero.mp ((portVariance_eq_zero_iff hS _).mp (by
    rw [portVariance_sub_smul_inv hS]; field_simp [hC.ne']; linarith))

private lemma portReturn_smul_inv_eq_cml {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 ≤ c) : portReturn α (c • S⁻¹.toEuclideanLin α) =
      Real.sqrt (invQuadC S α) * portStdDev S (c • S⁻¹.toEuclideanLin α) := by
  rw [portReturn_smul_right, portReturn_def, ← invQuadC_def, portStdDev_smul, abs_of_nonneg hc,
    portStdDev_def, portVariance_inv_toEuclideanLin hS.isUnit, ← invQuadC_def,
    mul_left_comm (Real.sqrt (invQuadC S α)), Real.mul_self_sqrt (invQuadC_nonneg hS.posSemidef α)]

/-- Capital Market Line relation for `optPortfolioI S α σ₀` (`S.PosDef`, `α ≠ 0`, `0 ≤ σ₀`). -/
theorem portReturn_optPortfolioI_eq_cml {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) : portReturn α (optPortfolioI S α σ₀) =
      Real.sqrt (invQuadC S α) * portStdDev S (optPortfolioI S α σ₀) := by
  rw [portReturn_optPortfolioI hS hα, portStdDev_optPortfolioI hS hα hσ₀, mul_comm]

/-- Capital Market Line for `optPortfolioII S α α₀` (`S.PosDef`, `α ≠ 0`, `0 ≤ α₀`). -/
theorem portReturn_optPortfolioII_eq_cml {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) : portReturn α (optPortfolioII S α α₀) =
      Real.sqrt (invQuadC S α) * portStdDev S (optPortfolioII S α α₀) :=
  optPortfolioII_def S α α₀ ▸
    portReturn_smul_inv_eq_cml hS α (div_nonneg hα₀ (invQuadC_pos hS hα).le)

/-- Capital Market Line for `optPortfolioIII S α γ` (`S.PosDef`, `0 < γ`). -/
theorem portReturn_optPortfolioIII_eq_cml {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) {γ : ℝ} (hγ : 0 < γ) : portReturn α (optPortfolioIII S α γ) =
      Real.sqrt (invQuadC S α) * portStdDev S (optPortfolioIII S α γ) :=
  optPortfolioIII_def S α γ ▸ portReturn_smul_inv_eq_cml hS α (inv_nonneg.mpr hγ.le)

/-- Capital Market Line for `optPortfolioIV S α g₀` (`S.PosDef`, `0 < g₀ / invQuadB S α`). -/
theorem portReturn_optPortfolioIV_eq_cml {S : Matrix ι ι ℝ} (hS : S.PosDef) (α : EuclideanSpace ℝ ι)
    {g₀ : ℝ} (hg : 0 < g₀ / invQuadB S α) : portReturn α (optPortfolioIV S α g₀) =
      Real.sqrt (invQuadC S α) * portStdDev S (optPortfolioIV S α g₀) :=
  optPortfolioIV_def S α g₀ ▸ portReturn_smul_inv_eq_cml hS α hg.le

/-! ### Whitening Angle Identities and Identity-Covariance Alignment -/

private lemma alphaCos_smul_inv_eq_norm_ratio (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι)
    {c : ℝ} (hc : 0 < c) :
    alphaCos α (c • S⁻¹.toEuclideanLin α) = invQuadC S α / (‖α‖ * ‖S⁻¹.toEuclideanLin α‖) := by
  rw [alphaCos_smul_right_of_pos α _ hc, alphaCos_eq, portReturn_def, ← invQuadC_def]

/-- Quadratic-form ratio `invQuadC S α / (‖α‖ * √⟪α, S⁻² α⟫_ℝ)` (`S.IsHermitian`, `0 < c`). -/
theorem alphaCos_smul_inv_eq_quad_ratio {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (α : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 < c) : alphaCos α (c • S⁻¹.toEuclideanLin α) =
      invQuadC S α / (‖α‖ * Real.sqrt ⟪α, (S⁻¹ * S⁻¹).toEuclideanLin α⟫_ℝ) := by
  have hnorm_sq : ‖S⁻¹.toEuclideanLin α‖ ^ 2 = ⟪α, (S⁻¹ * S⁻¹).toEuclideanLin α⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_symm hS.inv]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [alphaCos_smul_inv_eq_norm_ratio S α hc,
    ← Real.sqrt_sq (norm_nonneg (S⁻¹.toEuclideanLin α)), hnorm_sq]

/-- Whitening formula for `alphaCos α (c • S⁻¹ α)` via `x = (CFC.sqrt S⁻¹) α` (`0 < c`). -/
theorem alphaCos_smul_inv_eq_sqrt_whitened_ratio {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 < c) :
    let x := (CFC.sqrt S⁻¹).toEuclideanLin α
    alphaCos α (c • S⁻¹.toEuclideanLin α) =
      ‖x‖ ^ 2 / (Real.sqrt (portVariance S x) * Real.sqrt (invQuadC S x)) := by
  dsimp only; rw [alphaCos_smul_right_of_pos α _ hc, alphaCos_def, alphaAngle_def,
    hS.cos_angle_toEuclideanLin_inv_eq_sqrt_ratio α, ← portVariance_def, ← invQuadC_def,
    Real.sqrt_mul (portVariance_nonneg hS.posSemidef ((CFC.sqrt S⁻¹).toEuclideanLin α))]

/-- Acute `α`-weight angle `alphaAngle α (c • S⁻¹ α) < π / 2` (`S.PosDef`, `α ≠ 0`, `0 < c`). -/
theorem alphaAngle_smul_inv_lt_pi_div_two {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {c : ℝ} (hc : 0 < c) :
    alphaAngle α (c • S⁻¹.toEuclideanLin α) < Real.pi / 2 := by
  have hC := invQuadC_pos hS hα
  have hinv_ne : S⁻¹.toEuclideanLin α ≠ 0 := fun h0 ↦ by
    rw [invQuadC_def, h0, inner_zero_right] at hC; exact lt_irrefl _ hC
  have hcos_pos : 0 < Real.cos (alphaAngle α (c • S⁻¹.toEuclideanLin α)) := by
    rw [← alphaCos_def, alphaCos_smul_inv_eq_norm_ratio S α hc]
    exact div_pos hC (mul_pos (norm_pos_iff.mpr hα) (norm_pos_iff.mpr hinv_ne))
  by_contra hge; push Not at hge
  linarith [Real.cos_pi_div_two, Real.antitoneOn_cos ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩ ⟨alphaAngle_nonneg _ _, alphaAngle_le_pi _ _⟩ hge]

/-- At unit covariance `S = 1`, `alphaCos α (c • 1⁻¹ α) = 1` for nonzero `α` and `0 < c`. -/
theorem alphaCos_smul_one_inv {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {c : ℝ} (hc : 0 < c) :
    alphaCos α (c • (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin α) = 1 := by
  rw [show (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin α = α by simp [Matrix.toEuclideanLin],
    alphaCos_smul_right_of_pos α α hc, alphaCos_eq, portReturn_def, real_inner_self_eq_norm_sq,
    ← sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hα))]

/-- At unit covariance `S = 1`, `alphaAngle α (c • 1⁻¹ α) = 0` for nonzero `α` and `0 < c`. -/
theorem alphaAngle_smul_one_inv {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {c : ℝ} (hc : 0 < c) :
    alphaAngle α (c • (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin α) = 0 := by
  rw [show (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin α = α by simp [Matrix.toEuclideanLin],
    alphaAngle_smul_right_of_pos α α hc, alphaAngle_def, InnerProductGeometry.angle_self hα]

end UnconstrainedOptimality

/-! ### Kantorovich Inequality, Condition-Number Bounds, and Eigenvector Attainment -/

section KantorovichAndAngleBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Kantorovich quadratic-form inequality in `EuclideanSpace` (`T.PosDef`, `v ≠ 0`). -/
theorem kantorovich_quadratic_ratio_ge {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    4 * hT.isHermitian.maxEigenvalue * hT.isHermitian.minEigenvalue /
      (hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) ^ 2 ≤
      ‖v‖ ^ 4 / (⟪v, T.toEuclideanLin v⟫_ℝ * ⟪v, T⁻¹.toEuclideanLin v⟫_ℝ) :=
  hT.kantorovich_inequality hv

/-- Coordinate `dotProduct` form of the Kantorovich inequality (`T.PosDef`, `v ≠ 0`). -/
theorem kantorovich_dotProduct_ratio_ge {T : Matrix ι ι ℝ} (hT : T.PosDef) {v : ι → ℝ}
    (hv : v ≠ 0) :
    4 * hT.isHermitian.maxEigenvalue * hT.isHermitian.minEigenvalue /
      (hT.isHermitian.maxEigenvalue + hT.isHermitian.minEigenvalue) ^ 2 ≤
      (v ⬝ᵥ v) ^ 2 / ((v ⬝ᵥ T *ᵥ v) * (v ⬝ᵥ T⁻¹ *ᵥ v)) :=
  hT.kantorovich_dotProduct_inequality hv

/-- Squared `α`-weight cosine lower bound via extreme eigenvalues of `S` (`α ≠ 0`, `0 < c`). -/
theorem alphaCos_sq_smul_inv_ge_eigenvalues {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {c : ℝ} (hc : 0 < c) :
    4 * hS.isHermitian.maxEigenvalue * hS.isHermitian.minEigenvalue /
      (hS.isHermitian.maxEigenvalue + hS.isHermitian.minEigenvalue) ^ 2 ≤
      alphaCos α (c • S⁻¹.toEuclideanLin α) ^ 2 := by
  rw [alphaCos_smul_right_of_pos α _ hc, alphaCos_def, alphaAngle_def, ← hS.sq_minimaxDegeneracy_eq]
  exact hS.cos_sq_angle_toEuclideanLin_inv hα

/-- Squared `α`-weight cosine lower bound `4 κ / (κ + 1) ^ 2 ≤ alphaCos α (c • S⁻¹ α) ^ 2`. -/
theorem alphaCos_sq_smul_inv_ge_condNumber {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {c : ℝ} (hc : 0 < c) :
    4 * hS.isHermitian.spectralCondNumber / (hS.isHermitian.spectralCondNumber + 1) ^ 2 ≤
      alphaCos α (c • S⁻¹.toEuclideanLin α) ^ 2 := by
  rw [alphaCos_smul_right_of_pos α _ hc, alphaCos_def, alphaAngle_def,
    ← hS.sq_minimaxDegeneracy_eq_spectralCondNumber]; exact hS.cos_sq_angle_toEuclideanLin_inv hα

/-- Minimax lower bound `minimaxDegeneracy ≤ alphaCos α (c • S⁻¹ α)` (`α ≠ 0`, `0 < c`). -/
theorem alphaCos_smul_inv_ge_minimaxDegeneracy {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {c : ℝ} (hc : 0 < c) :
    hS.isHermitian.minimaxDegeneracy ≤ alphaCos α (c • S⁻¹.toEuclideanLin α) := by
  rw [alphaCos_smul_right_of_pos α _ hc, alphaCos_def, alphaAngle_def]
  exact hS.minimaxDegeneracy_le_cos_angle_toEuclideanLin_inv hα

/-- Spectral condition-number cosine lower bound `2 √κ / (κ + 1) ≤ alphaCos α (c • S⁻¹ α)`. -/
theorem alphaCos_smul_inv_ge_condNumber {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {c : ℝ} (hc : 0 < c) :
    2 * Real.sqrt hS.isHermitian.spectralCondNumber / (hS.isHermitian.spectralCondNumber + 1) ≤
      alphaCos α (c • S⁻¹.toEuclideanLin α) :=
  hS.minimaxDegeneracy_eq_spectralCondNumber ▸ alphaCos_smul_inv_ge_minimaxDegeneracy hS hα hc

/-- Condition-number bound `2 √(κ / (κ + 1) ^ 2) ≤ alphaCos α (c • S⁻¹ α)` (`α ≠ 0`, `0 < c`). -/
theorem alphaCos_smul_inv_ge_goltsJones {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {c : ℝ} (hc : 0 < c) :
    2 * Real.sqrt (hS.isHermitian.spectralCondNumber /
      (hS.isHermitian.spectralCondNumber + 1) ^ 2) ≤ alphaCos α (c • S⁻¹.toEuclideanLin α) := by
  rw [Real.sqrt_div hS.spectralCondNumber_pos.le,
    Real.sqrt_sq (by linarith [hS.spectralCondNumber_pos]), ← mul_div_assoc]
  exact alphaCos_smul_inv_ge_condNumber hS hα hc

/-- Upper bound `alphaAngle α (c • S⁻¹ α) ≤ arccos (minimaxDegeneracy)` (`α ≠ 0`, `0 < c`). -/
theorem alphaAngle_smul_inv_le_arccos_minimaxDegeneracy {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {c : ℝ} (hc : 0 < c) :
    alphaAngle α (c • S⁻¹.toEuclideanLin α) ≤ Real.arccos hS.isHermitian.minimaxDegeneracy := by
  rw [← Real.arccos_cos (alphaAngle_nonneg α _) (alphaAngle_le_pi α _), ← alphaCos_def]
  exact Real.arccos_le_arccos (alphaCos_smul_inv_ge_minimaxDegeneracy hS hα hc)

/-- Minimax cosine lower bound for `optimalRiskyPortfolio S α` (`S.PosDef`, `0 < invQuadB S α`). -/
theorem alphaCos_optimalRiskyPortfolio_ge_minimaxDegeneracy {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hB : 0 < invQuadB S α) :
    hS.isHermitian.minimaxDegeneracy ≤ alphaCos α (optimalRiskyPortfolio S α) :=
  optimalRiskyPortfolio_def S α ▸
    alphaCos_smul_inv_ge_minimaxDegeneracy hS (by rintro rfl; simp at hB) (inv_pos.mpr hB)

/-- Minimax cosine lower bound for `optPortfolioI S α σ₀` (`S.PosDef`, `α ≠ 0`, `0 < σ₀`). -/
theorem alphaCos_optPortfolioI_ge_minimaxDegeneracy {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    hS.isHermitian.minimaxDegeneracy ≤ alphaCos α (optPortfolioI S α σ₀) :=
  optPortfolioI_def S α σ₀ ▸ alphaCos_smul_inv_ge_minimaxDegeneracy hS hα
    (div_pos hσ₀ (Real.sqrt_pos.mpr (invQuadC_pos hS hα)))

/-- Minimax cosine lower bound for `optPortfolioII S α α₀` (`S.PosDef`, `α ≠ 0`, `0 < α₀`). -/
theorem alphaCos_optPortfolioII_ge_minimaxDegeneracy {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    hS.isHermitian.minimaxDegeneracy ≤ alphaCos α (optPortfolioII S α α₀) :=
  optPortfolioII_def S α α₀ ▸
    alphaCos_smul_inv_ge_minimaxDegeneracy hS hα (div_pos hα₀ (invQuadC_pos hS hα))

/-- Minimax cosine lower bound for `optPortfolioIII S α γ` (`S.PosDef`, `α ≠ 0`, `0 < γ`). -/
theorem alphaCos_optPortfolioIII_ge_minimaxDegeneracy {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    hS.isHermitian.minimaxDegeneracy ≤ alphaCos α (optPortfolioIII S α γ) :=
  optPortfolioIII_def S α γ ▸ alphaCos_smul_inv_ge_minimaxDegeneracy hS hα (inv_pos.mpr hγ)

/-- Minimax cosine lower bound for `optPortfolioIV S α g₀` (`S.PosDef`, `0 < g₀ / invQuadB S α`). -/
theorem alphaCos_optPortfolioIV_ge_minimaxDegeneracy {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} {g₀ : ℝ} (hg : 0 < g₀ / invQuadB S α) :
    hS.isHermitian.minimaxDegeneracy ≤ alphaCos α (optPortfolioIV S α g₀) :=
  optPortfolioIV_def S α g₀ ▸
    alphaCos_smul_inv_ge_minimaxDegeneracy hS (by rintro rfl; simp at hg) hg

/-- Exact attainment of the unconstrained minimax bound across all four sign choices `s₁ ^ 2 = 1`,
`sₙ ^ 2 = 1` on orthonormal extremal eigenvectors `(q₁, qₙ)` of `S`. -/
theorem unconstrained_minimax_angle_attainment_signed {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {q₁ qₙ : EuclideanSpace ℝ ι} (hq₁ : ‖q₁‖ = 1) (hqₙ : ‖qₙ‖ = 1) (horth : ⟪q₁, qₙ⟫_ℝ = 0)
    (heig₁ : S.toEuclideanLin q₁ = hS.isHermitian.maxEigenvalue • q₁)
    (heigₙ : S.toEuclideanLin qₙ = hS.isHermitian.minEigenvalue • qₙ)
    {s₁ sₙ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hsₙ : sₙ ^ 2 = 1) :
    let α := (s₁ * Real.sqrt hS.isHermitian.maxEigenvalue) • q₁ +
      (sₙ * Real.sqrt hS.isHermitian.minEigenvalue) • qₙ
    α ≠ 0 ∧ S⁻¹.toEuclideanLin α = (s₁ / Real.sqrt hS.isHermitian.maxEigenvalue) • q₁ +
        (sₙ / Real.sqrt hS.isHermitian.minEigenvalue) • qₙ ∧
      alphaCos α (S⁻¹.toEuclideanLin α) = hS.isHermitian.minimaxDegeneracy := by
  intro α; have hnorm : ∀ {s : ℝ} {q : EuclideanSpace ℝ ι}, s ^ 2 = 1 → ‖q‖ = 1 → ‖s • q‖ = 1 :=
    fun {s q} hs hq ↦ by
      rw [norm_smul, Real.norm_eq_abs, hq, mul_one]
      exact (sq_eq_one_iff.mp (by rwa [sq_abs])).resolve_right (by linarith [abs_nonneg s])
  have horth' : ⟪s₁ • q₁, sₙ • qₙ⟫_ℝ = 0 := by rw [inner_smul_left, inner_smul_right, horth]; simp
  obtain ⟨hα_ne, hinv, hcos⟩ := hS.kantorovich_angle_attainment (hnorm hs₁ hq₁) (hnorm hsₙ hqₙ)
    horth' (by rw [map_smul, heig₁, smul_comm]) (by rw [map_smul, heigₙ, smul_comm])
  have hα_eq : Real.sqrt hS.isHermitian.maxEigenvalue • (s₁ • q₁) +
      Real.sqrt hS.isHermitian.minEigenvalue • (sₙ • qₙ) = α := by
    simp only [α, smul_smul, mul_comm s₁, mul_comm sₙ]
  have hinv_eq : (Real.sqrt hS.isHermitian.maxEigenvalue)⁻¹ • (s₁ • q₁) +
      (Real.sqrt hS.isHermitian.minEigenvalue)⁻¹ • (sₙ • qₙ) =
      (s₁ / Real.sqrt hS.isHermitian.maxEigenvalue) • q₁ +
        (sₙ / Real.sqrt hS.isHermitian.minEigenvalue) • qₙ := by simp [smul_smul, div_eq_inv_mul]
  rw [hα_eq] at hα_ne hinv hcos; rw [hinv_eq] at hinv
  exact ⟨hα_ne, hinv, by rwa [alphaCos_def, alphaAngle_def]⟩

end KantorovichAndAngleBounds

section NontrivialAttainment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- With at least two assets, every `S.PosDef` admits `α ≠ 0` attaining `minimaxDegeneracy` for
`alphaCos α (S⁻¹ α)` and `arccos (minimaxDegeneracy)` for `alphaAngle α (S⁻¹ α)`. -/
theorem exists_unconstrained_minimax_angle_attainment {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ α : EuclideanSpace ℝ ι, α ≠ 0 ∧
      alphaCos α (S⁻¹.toEuclideanLin α) = hS.isHermitian.minimaxDegeneracy ∧
      alphaAngle α (S⁻¹.toEuclideanLin α) = Real.arccos hS.isHermitian.minimaxDegeneracy := by
  obtain ⟨α, hα, hcos⟩ := hS.exists_kantorovich_angle_attainment
  rw [← alphaAngle_def, ← alphaCos_def] at hcos
  exact ⟨α, hα, hcos, by
    rw [← hcos, alphaCos_def, Real.arccos_cos (alphaAngle_nonneg _ _) (alphaAngle_le_pi _ _)]⟩

end NontrivialAttainment

end Papers.arxiv_2107_06194
