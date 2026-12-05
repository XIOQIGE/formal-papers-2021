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
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Topology.Instances.Matrix

/-!
# Robust Portfolio Optimizations and Covariance Shrinkage

Formalizes spherical return-uncertainty balls, worst-case portfolio return minimization, ray vs.
two-fund robust scaling, eigenvalue and spectral-conditioning bounds under linear covariance
shrinkage toward the identity, angle-shrunk Sharpe portfolios and their zero-uncertainty and
full-shrinkage limits, and identity-covariance portfolios (`arXiv:2107.06194v5`).

## Main declarations

* `Papers.arxiv_2107_06194.isLeast_image_portReturn_uncertaintyBall`,
  `Papers.arxiv_2107_06194.csInf_image_portReturn_uncertaintyBall`,
  `Papers.arxiv_2107_06194.robustReturn_le_twoFund_sum`,
  `Papers.arxiv_2107_06194.robustReturn_div_portStdDev_smul_of_pos`,
  `Papers.arxiv_2107_06194.robustSharpe_le_sqrt_invQuadC`,
  `Papers.arxiv_2107_06194.maxEigenvalue_shrunkCov`,
  `Papers.arxiv_2107_06194.minEigenvalue_shrunkCov`,
  `Papers.arxiv_2107_06194.spectralCondNumber_shrunkCov_strictAnti`,
  `Papers.arxiv_2107_06194.minimaxDegeneracy_shrunkCov_mono`.
* `Papers.arxiv_2107_06194.appendixHShrunkPortfolio`,
  `Papers.arxiv_2107_06194.robustShrunkMatrix_eq_smul_angleShrunkCov`,
  `Papers.arxiv_2107_06194.tendsto_appendixHShrunkPortfolio_zero`,
  `Papers.arxiv_2107_06194.tendsto_appendixHShrunkPortfolio_alphaCos`,
  `Papers.arxiv_2107_06194.tendsto_appendixHShrunkPortfolio_one`,
  `Papers.arxiv_2107_06194.tendsto_optimalRiskyPortfolio_one`,
  `Papers.arxiv_2107_06194.tendsto_gmvPortfolio_angleShrunkCov_alphaCos`,
  `Papers.arxiv_2107_06194.optPortfolioVII_one_eq_sumNormalizedVec`,
  `Papers.arxiv_2107_06194.optPortfolioVI_one_eq_meanReturn`,
  `Papers.arxiv_2107_06194.erratum_tab3_IV_variance_unbounded`,
  `Papers.arxiv_2107_06194.erratum_L606_constrained_robustReturn_ne_fin2`.

## Source correspondence

* `LDTG-RPC-007-arxiv.tex` (`arXiv:2107.06194v5`), Section 4.1 (L589, `eq:riskyretmin1`–
  `eq:Uball`, `tab:robust`), Section 4.2 (`eq:cov2` [folding in v1 Appendix H], `eq:shrinkcov`,
  `eq:mvgearingS1`–`eq:uncertain1`), and Figure 4 (`fig:geometry3`).

## Formalization notes

* Section 4.1 (L589): `α_p = α_r` fails in `VI`/`VII`; under `g₀ = 1`, `optPortfolioVII` and
  `optimalRiskyPortfolio` differ in robust return
  (`erratum_L606_constrained_robustReturn_ne_fin2`).
* Section 4.1 (Table 3 `IV, VIII`, L617–621): dividing `min_{U_α} α_p` by variance `θ' Σ θ`
  instead of `σ_p` is unbounded above, while `robustReturn α θ k / portStdDev S θ ≤ √C`
  (`erratum_tab3_IV_variance_unbounded`, `robustSharpe_le_sqrt_invQuadC`).
* Section 4.2 (L654–667) conflates `‖α‖` with `⟪α, 1⃗⟫ = n ᾱ` alongside swapped subscripts
  `θ̃*_6`/`θ̃*_7` (see `erratum_L686_norm_vs_sum_counterexample`).
* Section 4.2 (`eq:uncertain1`, L675–685) prints inverted weight sign `g₀ ᾱ² - α₀ ᾱ` instead of
  `α₀ ᾱ - g₀ ᾱ²` (see `erratum_eq_uncertain1_sign_counterexample`).
-/

public section

namespace Papers.arxiv_2107_06194

open scoped InnerProductSpace Matrix

/-! ### Spherical Uncertainty Ball and Worst-Case Portfolio Return -/

section UncertaintyBall
variable {ι : Type*} [Fintype ι]

/-- Over `uncertaintyBall α k`, `robustReturn α θ k` bounds `portReturn α' θ` from below. -/
theorem robustReturn_le_portReturn_of_mem_uncertaintyBall (α θ : EuclideanSpace ℝ ι) {k : ℝ}
    {α' : EuclideanSpace ℝ ι} (hα' : α' ∈ uncertaintyBall α k) :
    robustReturn α θ k ≤ portReturn α' θ := by
  have hdist : ‖α - α'‖ ≤ k * ‖α‖ := by
    rw [← dist_eq_norm, dist_comm, ← uncertaintyRadius_def]; exact mem_uncertaintyBall_iff.mp hα'
  have hcs : portReturn α θ - portReturn α' θ ≤ ‖α - α'‖ * ‖θ‖ := by
    rw [← portReturn_sub_left, portReturn_def]; exact real_inner_le_norm (α - α') θ
  rw [robustReturn_def]; linarith [mul_le_mul_of_nonneg_right hdist (norm_nonneg θ)]

/-- For `0 ≤ k`, `robustReturn α θ k` attains the minimum of `portReturn · θ` on the ball. -/
theorem isLeast_image_portReturn_uncertaintyBall (α θ : EuclideanSpace ℝ ι) {k : ℝ} (hk : 0 ≤ k) :
    IsLeast ((fun α' ↦ portReturn α' θ) '' uncertaintyBall α k) (robustReturn α θ k) := by
  refine ⟨?_, fun _ ⟨α', hα', h⟩ ↦ h ▸ robustReturn_le_portReturn_of_mem_uncertaintyBall α θ hα'⟩
  by_cases hθ : θ = 0
  · exact ⟨α, self_mem_uncertaintyBall α hk, by simp [hθ, robustReturn_def]⟩
  · have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
    have hc : 0 ≤ k * ‖α‖ / ‖θ‖ := div_nonneg (mul_nonneg hk (norm_nonneg α)) hθ_pos.le
    refine ⟨α - (k * ‖α‖ / ‖θ‖) • θ, ?_, ?_⟩
    · rw [mem_uncertaintyBall_iff, uncertaintyRadius_def, dist_eq_norm, sub_sub_cancel_left,
        norm_neg, norm_smul, Real.norm_of_nonneg hc, div_mul_cancel₀ _ hθ_pos.ne']
    · dsimp only; rw [portReturn_sub_left, portReturn_smul_left, portReturn_def θ θ,
        real_inner_self_eq_norm_sq, robustReturn_def]; field_simp [hθ_pos.ne']

/-- Infimum representation of `robustReturn α θ k` over `uncertaintyBall α k` for `0 ≤ k`. -/
theorem csInf_image_portReturn_uncertaintyBall (α θ : EuclideanSpace ℝ ι) {k : ℝ} (hk : 0 ≤ k) :
    sInf ((fun α' ↦ portReturn α' θ) '' uncertaintyBall α k) = robustReturn α θ k :=
  (isLeast_image_portReturn_uncertaintyBall α θ hk).csInf_eq

/-- Worst-case portfolio return is positively homogeneous in the portfolio weights `θ`. -/
theorem robustReturn_smul_right_of_nonneg (α θ : EuclideanSpace ℝ ι) (k : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    robustReturn α (c • θ) k = c * robustReturn α θ k := by
  rw [robustReturn_def, robustReturn_def, portReturn_smul_right, norm_smul, Real.norm_of_nonneg hc]
  ring

/-- Along any open positive ray `{c • θ | 0 < c}`, positivity of `robustReturn` is invariant. -/
theorem robustReturn_smul_pos_iff (α θ : EuclideanSpace ℝ ι) (k : ℝ) {c : ℝ} (hc : 0 < c) :
    0 < robustReturn α (c • θ) k ↔ 0 < robustReturn α θ k := by
  rw [robustReturn_smul_right_of_nonneg α θ k hc.le, mul_pos_iff_of_pos_left hc]

/-- Worst-case portfolio return is superadditive in `θ` for `0 ≤ k` by the triangle inequality. -/
theorem robustReturn_add_ge (α θ₁ θ₂ : EuclideanSpace ℝ ι) {k : ℝ} (hk : 0 ≤ k) :
    robustReturn α θ₁ k + robustReturn α θ₂ k ≤ robustReturn α (θ₁ + θ₂) k := by
  have htri := mul_le_mul_of_nonneg_left (norm_add_le θ₁ θ₂) (mul_nonneg hk (norm_nonneg α))
  rw [robustReturn_def, robustReturn_def, robustReturn_def, portReturn_add_right]; linarith

end UncertaintyBall

/-! ### Ray Scaling, Two-Fund Mixing, and Angle-Shrunk Sharpe Portfolios -/

private lemma tendsto_div_const {c : ℝ} (x₀ : ℝ) (hc : c ≠ 0) :
    Filter.Tendsto (fun k : ℝ ↦ k / c) (nhds x₀) (nhds (x₀ / c)) := by
  simpa only [Pi.div_def, id_eq] using Filter.Tendsto.div Filter.tendsto_id tendsto_const_nhds hc

private lemma toEuclideanLin_inv_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : ((1 : Matrix ι ι ℝ)⁻¹).toEuclideanLin v = v := by ext i; simp

section AngleShrinkage
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Along `c • optimalRiskyPortfolio S α` (`0 < c`), `robustReturn` scales linearly with `c`. -/
theorem robustReturn_smul_optimalRiskyPortfolio (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι)
    (k : ℝ) {c : ℝ} (hc : 0 < c) :
    robustReturn α (c • optimalRiskyPortfolio S α) k =
        c * robustReturn α (optimalRiskyPortfolio S α) k ∧
      (0 < robustReturn α (c • optimalRiskyPortfolio S α) k ↔
        0 < robustReturn α (optimalRiskyPortfolio S α) k) :=
  ⟨robustReturn_smul_right_of_nonneg α _ k hc.le, robustReturn_smul_pos_iff α _ k hc⟩

/-- Expected portfolio return of `(g₀ - w) θ₀ + w θ_α` splits linearly. -/
theorem portReturn_twoFund_combination (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ w : ℝ) :
    portReturn α ((g₀ - w) • gmvPortfolio S + w • optimalRiskyPortfolio S α) =
      (g₀ - w) * portReturn α (gmvPortfolio S) + w * portReturn α (optimalRiskyPortfolio S α) := by
  rw [portReturn_add_right, portReturn_smul_right, portReturn_smul_right]

/-- Worst-case return of `(g₀ - w) θ₀ + w θ_α` dominates the weighted sum of worst-case returns. -/
theorem robustReturn_le_twoFund_sum (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) {g₀ w k : ℝ}
    (hgw : 0 ≤ g₀ - w) (hw : 0 ≤ w) (hk : 0 ≤ k) :
    (g₀ - w) * robustReturn α (gmvPortfolio S) k +
        w * robustReturn α (optimalRiskyPortfolio S α) k ≤
      robustReturn α ((g₀ - w) • gmvPortfolio S + w • optimalRiskyPortfolio S α) k := by
  rw [← robustReturn_smul_right_of_nonneg α (gmvPortfolio S) k hgw,
    ← robustReturn_smul_right_of_nonneg α (optimalRiskyPortfolio S α) k hw]
  exact robustReturn_add_ge α _ _ hk

/-- The robust Sharpe ratio `robustReturn α u k / portStdDev S u` is scale-invariant on rays. -/
theorem robustReturn_div_portStdDev_smul_of_pos (S : Matrix ι ι ℝ) (α u : EuclideanSpace ℝ ι)
    (k : ℝ) {c : ℝ} (hc : 0 < c) :
    robustReturn α (c • u) k / portStdDev S (c • u) = robustReturn α u k / portStdDev S u := by
  rw [robustReturn_smul_right_of_nonneg α u k hc.le, portStdDev_smul_of_pos S hc u,
    mul_div_mul_left _ _ hc.ne']

private lemma portReturn_sq_le_invQuadC_mul_portVariance {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α θ : EuclideanSpace ℝ ι) : portReturn α θ ^ 2 ≤ invQuadC S α * portVariance S θ := by
  by_cases hα : α = 0
  · simp [hα]
  · have hC : 0 < invQuadC S α := invQuadC_pos hS hα
    have hinv (x : EuclideanSpace ℝ ι) : S.toEuclideanLin (S⁻¹.toEuclideanLin x) = x := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using congrArg
        (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin x)
        (Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit))
    have hsymm : ⟪S⁻¹.toEuclideanLin α, S.toEuclideanLin θ⟫_ℝ = portReturn α θ := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hS.isHermitian.eq, hinv, portReturn_def]
    set c := portReturn α θ / invQuadC S α
    have h0 := mul_nonneg hC.le (portVariance_nonneg hS.posSemidef (θ - c • S⁻¹.toEuclideanLin α))
    rw [portVariance_def, map_sub, map_smul, hinv] at h0
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial] at h0
    rw [hsymm, real_inner_comm α θ, real_inner_comm α (S⁻¹.toEuclideanLin α),
      ← portVariance_def, ← portReturn_def, ← invQuadC_def] at h0
    linarith [show invQuadC S α * (portVariance S θ - c * portReturn α θ - c * (portReturn α θ -
      c * invQuadC S α)) = invQuadC S α * portVariance S θ - portReturn α θ ^ 2 by
      dsimp only [c]; field_simp [hC.ne']; ring]

/-- For positive definite `S`, nonzero `θ`, and `0 ≤ k`, the robust Sharpe ratio is bounded above
by `√(invQuadC S α)`. -/
theorem robustSharpe_le_sqrt_invQuadC {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) {θ : EuclideanSpace ℝ ι} (hθ : θ ≠ 0) {k : ℝ} (hk : 0 ≤ k) :
    robustReturn α θ k / portStdDev S θ ≤ Real.sqrt (invQuadC S α) := by
  refine (div_le_iff₀ (portStdDev_pos hS hθ)).mpr (le_trans (b := portReturn α θ) ?_ ?_)
  · rw [robustReturn_def]; linarith [mul_nonneg (mul_nonneg hk (norm_nonneg α)) (norm_nonneg θ)]
  · rw [portStdDev_def, ← Real.sqrt_mul (invQuadC_nonneg hS.posSemidef α)]
    exact Real.le_sqrt_of_sq_le (portReturn_sq_le_invQuadC_mul_portVariance hS α θ)

/-- Shrinking `S` to `shrunkCov S q` (`q ∈ [0, 1]`) preserves `g₀` and `α₀` for `optPortfolioVI`. -/
theorem portGearing_and_return_optPortfolioVI_shrunkCov {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : EuclideanSpace ℝ ι} (hD : invQuadD (shrunkCov S q) α ≠ 0)
    (g₀ α₀ : ℝ) : portGearing (optPortfolioVI (shrunkCov S q) α g₀ α₀) = g₀ ∧
      portReturn α (optPortfolioVI (shrunkCov S q) α g₀ α₀) = α₀ :=
  ⟨portGearing_optPortfolioVI (shrunkCov_posDef hS hq0 hq1).isHermitian hD g₀ α₀,
    portReturn_optPortfolioVI (shrunkCov S q) hD g₀ α₀⟩

/-- Shrinking `S` to `shrunkCov S q` (`q ∈ [0, 1]`) preserves gearing `g₀` for `optPortfolioVII`. -/
theorem portGearing_optPortfolioVII_shrunkCov [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (α : EuclideanSpace ℝ ι) (γ g₀ : ℝ) :
    portGearing (optPortfolioVII (shrunkCov S q) α γ g₀) = g₀ :=
  portGearing_optPortfolioVII (shrunkCov_posDef hS hq0 hq1) α γ g₀

/-- Angle-shrunk Sharpe portfolio `(σ_p / α_p) • (angleShrunkCov S α θ k)⁻¹ α`. -/
noncomputable def appendixHShrunkPortfolio (S : Matrix ι ι ℝ) (α θ : EuclideanSpace ℝ ι) (k : ℝ) :
    EuclideanSpace ℝ ι :=
  (portStdDev S θ / portReturn α θ) • (angleShrunkCov S α θ k)⁻¹.toEuclideanLin α

/-- Definitional unfolding of `appendixHShrunkPortfolio`. -/
theorem appendixHShrunkPortfolio_def (S : Matrix ι ι ℝ) (α θ : EuclideanSpace ℝ ι) (k : ℝ) :
    appendixHShrunkPortfolio S α θ k =
      (portStdDev S θ / portReturn α θ) • (angleShrunkCov S α θ k)⁻¹.toEuclideanLin α := by rfl

/-- When `portReturn α θ ≠ 0`, the uncertainty-penalized covariance combination factors as
`(portReturn α θ / σ_p) • angleShrunkCov S α θ k`. -/
theorem robustShrunkMatrix_eq_smul_angleShrunkCov {S : Matrix ι ι ℝ} {α θ : EuclideanSpace ℝ ι}
    (hret : portReturn α θ ≠ 0) (k : ℝ) :
    (k * ‖α‖ * ‖θ‖ / portStdDev S θ) • (1 : Matrix ι ι ℝ) +
        (robustReturn α θ k / portStdDev S θ) • S =
      (portReturn α θ / portStdDev S θ) • angleShrunkCov S α θ k := by
  have hprod := portReturn_eq_norm_mul_alphaCos α θ
  have hcos : alphaCos α θ ≠ 0 := fun hc ↦ hret (by rw [hprod, hc, mul_zero])
  ext i j; rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    angleShrunkCov_apply, robustReturn_def, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_assoc k ‖α‖ ‖θ‖, eq_div_of_mul_eq hcos hprod.symm]; ring

/-- Applying the inverse of the uncertainty-penalized matrix to `α` gives the shrunk portfolio. -/
theorem appendixHShrunkPortfolio_eq_inv_robustMatrix {S : Matrix ι ι ℝ}
    {α θ : EuclideanSpace ℝ ι} (hret : portReturn α θ ≠ 0) (hstd : portStdDev S θ ≠ 0) {k : ℝ}
    (hpos : (angleShrunkCov S α θ k).PosDef) :
    (((k * ‖α‖ * ‖θ‖ / portStdDev S θ) • (1 : Matrix ι ι ℝ) +
        (robustReturn α θ k / portStdDev S θ) • S)⁻¹).toEuclideanLin α =
      appendixHShrunkPortfolio S α θ k := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hinv : ((portReturn α θ / portStdDev S θ) • angleShrunkCov S α θ k)⁻¹ =
      (portReturn α θ / portStdDev S θ)⁻¹ • (angleShrunkCov S α θ k)⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (div_ne_zero hret hstd), one_smul, Matrix.mul_nonsing_inv _ hdet])
  rw [robustShrunkMatrix_eq_smul_angleShrunkCov hret k, hinv, inv_div,
    appendixHShrunkPortfolio_def]; ext i; simp [Matrix.toLpLin_apply]

/-- Zero-uncertainty boundary evaluations at `k = 0`. -/
theorem angleShrunkCov_portfolios_at_zero (S : Matrix ι ι ℝ) (α θ : EuclideanSpace ℝ ι) :
    appendixHShrunkPortfolio S α θ 0 =
        (portStdDev S θ / portReturn α θ) • S⁻¹.toEuclideanLin α ∧
      gmvPortfolio (angleShrunkCov S α θ 0) = gmvPortfolio S ∧
      optimalRiskyPortfolio (angleShrunkCov S α θ 0) α = optimalRiskyPortfolio S α := by
  simp [appendixHShrunkPortfolio_def, angleShrunkCov_zero]

/-- At `S = 1` along `θ = c • α` (`0 < c`, `α ≠ 0`), `appendixHShrunkPortfolio` is `l2UnitVec α`. -/
theorem appendixHShrunkPortfolio_one_smul {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {c : ℝ}
    (hc : 0 < c) (k : ℝ) :
    appendixHShrunkPortfolio (1 : Matrix ι ι ℝ) α (c • α) k = l2UnitVec α := by
  rw [appendixHShrunkPortfolio_def, angleShrunkCov_def, shrunkCov_id, portStdDev_one, norm_smul,
    Real.norm_of_nonneg hc.le, portReturn_smul_right, portReturn_def, real_inner_self_eq_norm_sq,
    l2UnitVec_def, toEuclideanLin_inv_one]; congr 1; field_simp [hc.ne', norm_ne_zero_iff.mpr hα]

/-- Full-shrinkage boundary evaluations at `k = alphaCos α θ` (`alphaCos α θ ≠ 0`). -/
theorem angleShrunkCov_portfolios_at_alphaCos (S : Matrix ι ι ℝ) {α θ : EuclideanSpace ℝ ι}
    (hcos : alphaCos α θ ≠ 0) :
    appendixHShrunkPortfolio S α θ (alphaCos α θ) = (portStdDev S θ / portReturn α θ) • α ∧
      gmvPortfolio (angleShrunkCov S α θ (alphaCos α θ)) = equalWeightPortfolio ι ∧
      optimalRiskyPortfolio (angleShrunkCov S α θ (alphaCos α θ)) α = sumNormalizedVec α := by
  rw [appendixHShrunkPortfolio_def, angleShrunkCov_self_alphaCos S hcos, gmvPortfolio_one,
    optimalRiskyPortfolio_one, toEuclideanLin_inv_one]; exact ⟨rfl, rfl, rfl⟩

/-- At `k = alphaCos α θ` (`0 < portReturn α θ`, `0 < portStdDev S θ`), unit direction is `α̂`. -/
theorem l2UnitVec_appendixHShrunkPortfolio_alphaCos (S : Matrix ι ι ℝ) {α θ : EuclideanSpace ℝ ι}
    (hret : 0 < portReturn α θ) (hstd : 0 < portStdDev S θ) :
    l2UnitVec (appendixHShrunkPortfolio S α θ (alphaCos α θ)) = l2UnitVec α := by
  have hcos : alphaCos α θ ≠ 0 := fun hc ↦
    hret.ne' (by rw [portReturn_eq_norm_mul_alphaCos, hc, mul_zero])
  rw [(angleShrunkCov_portfolios_at_alphaCos S hcos).1, l2UnitVec_smul_of_pos (div_pos hstd hret)]

/-- At full shrinkage `k = alphaCos α θ`, `gmvPortfolio - optimalRiskyPortfolio` is cash-neutral. -/
theorem portGearing_gmv_sub_optimalRisky_at_alphaCos [Nonempty ι] (S : Matrix ι ι ℝ)
    {α θ : EuclideanSpace ℝ ι} (hcos : alphaCos α θ ≠ 0) (hsum : ⟪α, allOnes ι⟫_ℝ ≠ 0) :
    portGearing (gmvPortfolio (angleShrunkCov S α θ (alphaCos α θ)) -
        optimalRiskyPortfolio (angleShrunkCov S α θ (alphaCos α θ)) α) = 0 := by
  rw [angleShrunkCov_self_alphaCos S hcos, gmvPortfolio_one, optimalRiskyPortfolio_one,
    portGearing_sub, portGearing_equalWeightPortfolio, portGearing_sumNormalizedVec hsum, sub_self]

private lemma tendsto_matrix_inv_toEuclideanLin {M₀ : Matrix ι ι ℝ} (hu : IsUnit M₀)
    (v : EuclideanSpace ℝ ι) : Filter.Tendsto (fun M : Matrix ι ι ℝ ↦ M⁻¹.toEuclideanLin v)
      (nhds M₀) (nhds (M₀⁻¹.toEuclideanLin v)) := by
  have hinv := continuousAt_id.matrix_inv ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hact : Continuous (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin v) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.comp (continuous_id.matrix_mulVec continuous_const)
  exact (hact.continuousAt.comp hinv).tendsto

omit [DecidableEq ι] in
private lemma continuousAt_l2UnitVec {v₀ : EuclideanSpace ℝ ι} (hv : v₀ ≠ 0) :
    ContinuousAt l2UnitVec v₀ := by
  have h : (l2UnitVec : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = fun v ↦ ‖v‖⁻¹ • v :=
    funext l2UnitVec_def
  rw [h]; exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id

private lemma tendsto_shrunkCov_inv_toEuclideanLin {S : Matrix ι ι ℝ} {q₀ : ℝ}
    (hu : IsUnit (shrunkCov S q₀)) (v : EuclideanSpace ℝ ι) :
    Filter.Tendsto (fun q : ℝ ↦ (shrunkCov S q)⁻¹.toEuclideanLin v) (nhds q₀)
      (nhds ((shrunkCov S q₀)⁻¹.toEuclideanLin v)) := by
  have hcont : Continuous (shrunkCov S) := continuous_pi_iff.mpr fun i ↦
    continuous_pi_iff.mpr fun j ↦ by simp only [shrunkCov_apply]; fun_prop
  exact (tendsto_matrix_inv_toEuclideanLin hu v).comp hcont.continuousAt.tendsto

private lemma tendsto_optimalRiskyPortfolio_shrunkCov {S : Matrix ι ι ℝ}
    {α : EuclideanSpace ℝ ι} {q₀ : ℝ} (hu : IsUnit (shrunkCov S q₀))
    (hB : invQuadB (shrunkCov S q₀) α ≠ 0) :
    Filter.Tendsto (fun q : ℝ ↦ optimalRiskyPortfolio (shrunkCov S q) α) (nhds q₀)
      (nhds (optimalRiskyPortfolio (shrunkCov S q₀) α)) := by
  have hB_lim : Filter.Tendsto (fun q : ℝ ↦ invQuadB (shrunkCov S q) α) (nhds q₀)
      (nhds (invQuadB (shrunkCov S q₀) α)) := by
    simp only [invQuadB_def]
    exact tendsto_const_nhds.inner (tendsto_shrunkCov_inv_toEuclideanLin hu (allOnes ι))
  simp only [optimalRiskyPortfolio_def]
  exact (hB_lim.inv₀ hB).smul (tendsto_shrunkCov_inv_toEuclideanLin hu α)

private lemma tendsto_angleShrunkCov_one (α θ : EuclideanSpace ℝ ι) (k : ℝ) :
    Filter.Tendsto (fun S : Matrix ι ι ℝ ↦ angleShrunkCov S α θ k)
      (nhds (1 : Matrix ι ι ℝ)) (nhds (1 : Matrix ι ι ℝ)) := by
  have hcont : Continuous (fun S : Matrix ι ι ℝ ↦ angleShrunkCov S α θ k) := by
    simp only [angleShrunkCov_def, shrunkCov_def]; fun_prop
  simpa only [angleShrunkCov_def, shrunkCov_id] using
    hcont.continuousAt.tendsto (x := (1 : Matrix ι ι ℝ))

/-- As `k → 0`, `appendixHShrunkPortfolio S α θ k` converges to `(σ_p / α_p) • S⁻¹ α`. -/
theorem tendsto_appendixHShrunkPortfolio_zero {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α θ : EuclideanSpace ℝ ι} (hcos : alphaCos α θ ≠ 0) :
    Filter.Tendsto (fun k ↦ appendixHShrunkPortfolio S α θ k) (nhds 0)
      (nhds ((portStdDev S θ / portReturn α θ) • S⁻¹.toEuclideanLin α)) := by
  have hu0 : IsUnit (shrunkCov S 0) := by simpa only [shrunkCov_zero] using hS.isUnit
  have hg := tendsto_const_nhds.smul (tendsto_shrunkCov_inv_toEuclideanLin hu0 α)
    (c := portStdDev S θ / portReturn α θ)
  simpa only [Function.comp_def, appendixHShrunkPortfolio_def, angleShrunkCov_def, shrunkCov_zero]
    using hg.comp (by simpa only [zero_div] using tendsto_div_const 0 hcos)

/-- As `k → 0`, `optimalRiskyPortfolio (angleShrunkCov S α θ k) α` converges to `θ_α`. -/
theorem tendsto_optimalRiskyPortfolio_angleShrunkCov_zero {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α θ : EuclideanSpace ℝ ι} (hB : invQuadB S α ≠ 0) (hcos : alphaCos α θ ≠ 0) :
    Filter.Tendsto (fun k ↦ optimalRiskyPortfolio (angleShrunkCov S α θ k) α) (nhds 0)
      (nhds (optimalRiskyPortfolio S α)) := by
  have hu0 : IsUnit (shrunkCov S 0) := by simpa only [shrunkCov_zero] using hS.isUnit
  have hB0 : invQuadB (shrunkCov S 0) α ≠ 0 := by simpa only [shrunkCov_zero] using hB
  simpa only [Function.comp_def, angleShrunkCov_def, shrunkCov_zero] using
    (tendsto_optimalRiskyPortfolio_shrunkCov hu0 hB0).comp
      (by simpa only [zero_div] using tendsto_div_const 0 hcos)

/-- As `k → alphaCos α θ`, `appendixHShrunkPortfolio S α θ k` converges to
`(portStdDev S θ / portReturn α θ) • α`. -/
theorem tendsto_appendixHShrunkPortfolio_alphaCos (S : Matrix ι ι ℝ)
    {α θ : EuclideanSpace ℝ ι} (hcos : alphaCos α θ ≠ 0) :
    Filter.Tendsto (fun k ↦ appendixHShrunkPortfolio S α θ k) (nhds (alphaCos α θ))
      (nhds ((portStdDev S θ / portReturn α θ) • α)) := by
  have hu1 : IsUnit (shrunkCov S 1) := by simpa only [shrunkCov_one] using Matrix.PosDef.one.isUnit
  have hg := tendsto_const_nhds.smul (tendsto_shrunkCov_inv_toEuclideanLin hu1 α)
    (c := portStdDev S θ / portReturn α θ)
  simpa only [Function.comp_def, appendixHShrunkPortfolio_def, angleShrunkCov_def,
    shrunkCov_one, toEuclideanLin_inv_one] using
    hg.comp (by simpa only [div_self hcos] using tendsto_div_const (alphaCos α θ) hcos)

/-- As `k → alphaCos α θ` (`0 < portReturn α θ`, `0 < portStdDev S θ`), the unit direction
`l2UnitVec (appendixHShrunkPortfolio S α θ k)` converges to `l2UnitVec α`. -/
theorem tendsto_l2UnitVec_appendixHShrunkPortfolio_alphaCos (S : Matrix ι ι ℝ)
    {α θ : EuclideanSpace ℝ ι} (hret : 0 < portReturn α θ) (hstd : 0 < portStdDev S θ) :
    Filter.Tendsto (fun k ↦ l2UnitVec (appendixHShrunkPortfolio S α θ k)) (nhds (alphaCos α θ))
      (nhds (l2UnitVec α)) := by
  have hcos : alphaCos α θ ≠ 0 := fun hc ↦
    hret.ne' (by rw [portReturn_eq_norm_mul_alphaCos, hc, mul_zero])
  have hα : α ≠ 0 := by rintro rfl; rw [portReturn_zero_left] at hret; exact hret.false
  have hlim : (portStdDev S θ / portReturn α θ) • α ≠ 0 :=
    smul_ne_zero (div_pos hstd hret).ne' hα
  simpa only [Function.comp_def, l2UnitVec_smul_of_pos (div_pos hstd hret)] using
    (continuousAt_l2UnitVec hlim).tendsto.comp (tendsto_appendixHShrunkPortfolio_alphaCos S hcos)

/-- As `S → 1`, `appendixHShrunkPortfolio S α θ k` converges to `(‖θ‖ / portReturn α θ) • α`. -/
theorem tendsto_appendixHShrunkPortfolio_one (α θ : EuclideanSpace ℝ ι) (k : ℝ) :
    Filter.Tendsto (fun S : Matrix ι ι ℝ ↦ appendixHShrunkPortfolio S α θ k)
      (nhds (1 : Matrix ι ι ℝ)) (nhds ((‖θ‖ / portReturn α θ) • α)) := by
  have hact : Continuous (fun S : Matrix ι ι ℝ ↦ S.toEuclideanLin θ) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.comp (continuous_id.matrix_mulVec continuous_const)
  have hstd : Filter.Tendsto (fun S : Matrix ι ι ℝ ↦ portStdDev S θ)
      (nhds (1 : Matrix ι ι ℝ)) (nhds ‖θ‖) := by
    have hcont : Continuous (fun S : Matrix ι ι ℝ ↦ √⟪θ, S.toEuclideanLin θ⟫_ℝ) :=
      (continuous_const.inner hact).sqrt
    have hlim : √⟪θ, (1 : Matrix ι ι ℝ).toEuclideanLin θ⟫_ℝ = ‖θ‖ := by
      rw [← portVariance_def, ← portStdDev_def, portStdDev_one]
    simp_rw [portStdDev_def, portVariance_def]
    exact hlim ▸ hcont.continuousAt.tendsto (x := (1 : Matrix ι ι ℝ))
  have hinv := (tendsto_matrix_inv_toEuclideanLin Matrix.PosDef.one.isUnit α).comp
    (tendsto_angleShrunkCov_one α θ k)
  simp_rw [appendixHShrunkPortfolio_def]
  simpa only [Function.comp_def, toEuclideanLin_inv_one] using
    (hstd.div_const (portReturn α θ)).smul hinv

/-- As `S → 1` along `θ = c • α` (`α ≠ 0`, `0 < c`), `appendixHShrunkPortfolio` converges to
`l2UnitVec α`. -/
theorem tendsto_appendixHShrunkPortfolio_one_smul {α : EuclideanSpace ℝ ι} (hα : α ≠ 0)
    {c : ℝ} (hc : 0 < c) (k : ℝ) :
    Filter.Tendsto (fun S : Matrix ι ι ℝ ↦ appendixHShrunkPortfolio S α (c • α) k)
      (nhds (1 : Matrix ι ι ℝ)) (nhds (l2UnitVec α)) := by
  have heq : (‖c • α‖ / portReturn α (c • α)) • α = l2UnitVec α := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, portReturn_smul_right, portReturn_def,
      real_inner_self_eq_norm_sq, l2UnitVec_def]
    congr 1; field_simp [hc.ne', norm_ne_zero_iff.mpr hα]
  simpa only [heq] using tendsto_appendixHShrunkPortfolio_one α (c • α) k

/-- As `S → 1` (`0 < portReturn α θ`), the unit direction
`l2UnitVec (appendixHShrunkPortfolio S α θ k)` converges to `l2UnitVec α`. -/
theorem tendsto_l2UnitVec_appendixHShrunkPortfolio_one {α θ : EuclideanSpace ℝ ι}
    (hret : 0 < portReturn α θ) (k : ℝ) :
    Filter.Tendsto (fun S : Matrix ι ι ℝ ↦ l2UnitVec (appendixHShrunkPortfolio S α θ k))
      (nhds (1 : Matrix ι ι ℝ)) (nhds (l2UnitVec α)) := by
  have hα : α ≠ 0 := by rintro rfl; rw [portReturn_zero_left] at hret; exact hret.false
  have hθ : θ ≠ 0 := by rintro rfl; rw [portReturn_zero_right] at hret; exact hret.false
  have hlim : (‖θ‖ / portReturn α θ) • α ≠ 0 :=
    smul_ne_zero (div_pos (norm_pos_iff.mpr hθ) hret).ne' hα
  simpa only [Function.comp_def, l2UnitVec_smul_of_pos (div_pos (norm_pos_iff.mpr hθ) hret)] using
    (continuousAt_l2UnitVec hlim).tendsto.comp (tendsto_appendixHShrunkPortfolio_one α θ k)

/-- As `S → 1`, `optimalRiskyPortfolio S α` converges to `sumNormalizedVec α`. -/
theorem tendsto_optimalRiskyPortfolio_one {α : EuclideanSpace ℝ ι} (hsum : ⟪α, allOnes ι⟫_ℝ ≠ 0) :
    Filter.Tendsto (fun S : Matrix ι ι ℝ ↦ optimalRiskyPortfolio S α)
      (nhds (1 : Matrix ι ι ℝ)) (nhds (sumNormalizedVec α)) := by
  have hB1 : invQuadB (1 : Matrix ι ι ℝ) α ≠ 0 := by simpa only [invQuadB_one] using hsum
  have hB_lim : Filter.Tendsto (fun S : Matrix ι ι ℝ ↦ invQuadB S α)
      (nhds (1 : Matrix ι ι ℝ)) (nhds (invQuadB (1 : Matrix ι ι ℝ) α)) := by
    simp_rw [invQuadB_def]
    exact tendsto_const_nhds.inner
      (tendsto_matrix_inv_toEuclideanLin Matrix.PosDef.one.isUnit (allOnes ι))
  simp_rw [optimalRiskyPortfolio_def]
  have hlim_eq : (invQuadB (1 : Matrix ι ι ℝ) α)⁻¹ • (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin α =
      sumNormalizedVec α := by
    rw [← optimalRiskyPortfolio_def, optimalRiskyPortfolio_one]
  simpa only [hlim_eq] using
    (hB_lim.inv₀ hB1).smul (tendsto_matrix_inv_toEuclideanLin Matrix.PosDef.one.isUnit α)

/-- As `S → 1`, `optimalRiskyPortfolio (angleShrunkCov S α θ k) α` converges to
`sumNormalizedVec α`. -/
theorem tendsto_optimalRiskyPortfolio_angleShrunkCov_one {α : EuclideanSpace ℝ ι}
    (hsum : ⟪α, allOnes ι⟫_ℝ ≠ 0) (θ : EuclideanSpace ℝ ι) (k : ℝ) :
    Filter.Tendsto (fun S : Matrix ι ι ℝ ↦ optimalRiskyPortfolio (angleShrunkCov S α θ k) α)
      (nhds (1 : Matrix ι ι ℝ)) (nhds (sumNormalizedVec α)) :=
  (tendsto_optimalRiskyPortfolio_one hsum).comp (tendsto_angleShrunkCov_one α θ k)

/-- As `k → alphaCos α θ`, `gmvPortfolio (angleShrunkCov S α θ k)` converges to `ê`. -/
theorem tendsto_gmvPortfolio_angleShrunkCov_alphaCos [Nonempty ι] (S : Matrix ι ι ℝ)
    {α θ : EuclideanSpace ℝ ι} (hcos : alphaCos α θ ≠ 0) :
    Filter.Tendsto (fun k ↦ gmvPortfolio (angleShrunkCov S α θ k)) (nhds (alphaCos α θ))
      (nhds (equalWeightPortfolio ι)) := by
  have hu1 : IsUnit (shrunkCov S 1) := by simpa only [shrunkCov_one] using Matrix.PosDef.one.isUnit
  have hA1 : invQuadA (shrunkCov S 1) ≠ 0 := by
    rw [shrunkCov_one, invQuadA_one]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hA_lim : Filter.Tendsto (fun q : ℝ ↦ invQuadA (shrunkCov S q)) (nhds 1)
      (nhds (invQuadA (shrunkCov S 1))) := by
    simp only [invQuadA_def]
    exact tendsto_const_nhds.inner (tendsto_shrunkCov_inv_toEuclideanLin hu1 (allOnes ι))
  have hg : Filter.Tendsto (fun q : ℝ ↦ gmvPortfolio (shrunkCov S q)) (nhds 1)
      (nhds (gmvPortfolio (shrunkCov S 1))) := by
    simp only [gmvPortfolio_def]
    exact (hA_lim.inv₀ hA1).smul (tendsto_shrunkCov_inv_toEuclideanLin hu1 (allOnes ι))
  simpa only [Function.comp_def, angleShrunkCov_def, shrunkCov_one, gmvPortfolio_one]
    using hg.comp (by simpa only [div_self hcos] using tendsto_div_const (alphaCos α θ) hcos)

/-- As `k → alphaCos α θ`, `optimalRiskyPortfolio (angleShrunkCov S α θ k) α` converges to
`sumNormalizedVec α` whenever `⟪α, allOnes ι⟫_ℝ ≠ 0`. -/
theorem tendsto_optimalRiskyPortfolio_angleShrunkCov_alphaCos (S : Matrix ι ι ℝ)
    {α θ : EuclideanSpace ℝ ι} (hsum : ⟪α, allOnes ι⟫_ℝ ≠ 0) (hcos : alphaCos α θ ≠ 0) :
    Filter.Tendsto (fun k ↦ optimalRiskyPortfolio (angleShrunkCov S α θ k) α)
      (nhds (alphaCos α θ)) (nhds (sumNormalizedVec α)) := by
  have hu1 : IsUnit (shrunkCov S 1) := by simpa only [shrunkCov_one] using Matrix.PosDef.one.isUnit
  have hB1 : invQuadB (shrunkCov S 1) α ≠ 0 := by
    simpa only [shrunkCov_one, invQuadB_one] using hsum
  simpa only [Function.comp_def, angleShrunkCov_def, shrunkCov_one, optimalRiskyPortfolio_one] using
    (tendsto_optimalRiskyPortfolio_shrunkCov hu1 hB1).comp
      (by simpa only [div_self hcos] using tendsto_div_const (alphaCos α θ) hcos)

end AngleShrinkage

/-! ### Shrunk Spectrum, Conditioning Bounds, and Identity-Covariance Portfolios -/

section ShrunkSpectrumAndIdentity
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
private lemma eigenvalues₀_shrunkCov {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (i : Fin (Fintype.card ι)) :
    (shrunkCov_posDef hS hq0 hq1).isHermitian.eigenvalues₀ i =
      q + (1 - q) * hS.isHermitian.eigenvalues₀ i := by
  have hSymmS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  have hSymmSq :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (shrunkCov_posDef hS hq0 hq1).isHermitian
  set b := hSymmS.eigenvectorBasis finrank_euclideanSpace
  have heig : ∀ r, (shrunkCov S q).toEuclideanLin (b r) =
      (q + (1 - q) * hS.isHermitian.eigenvalues₀ r) • b r := fun r ↦ by
    have hact : (shrunkCov S q).toEuclideanLin (b r) = q • b r + (1 - q) • S.toEuclideanLin (b r) :=
      by ext j; simp [shrunkCov_def, Matrix.toLpLin_apply]
    have hSr : S.toEuclideanLin (b r) = (hSymmS.eigenvalues finrank_euclideanSpace r : ℝ) • b r :=
      hSymmS.apply_eigenvectorBasis finrank_euclideanSpace r
    rw [hact, hSr, smul_smul, ← add_smul]; rfl
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hSymmSq finrank_euclideanSpace
    b (fun _ _ hrs ↦ add_le_add_right (mul_le_mul_of_nonneg_left
      (hS.isHermitian.eigenvalues₀_antitone hrs) (sub_nonneg.mpr hq1)) q) heig) i

/-- Largest eigenvalue of `shrunkCov S q` equals `q + (1 - q) * λ_max(S)` for `q ∈ [0, 1]`. -/
theorem maxEigenvalue_shrunkCov {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : (shrunkCov_posDef hS hq0 hq1).isHermitian.maxEigenvalue =
      q + (1 - q) * hS.isHermitian.maxEigenvalue := by
  rw [Matrix.IsHermitian.maxEigenvalue_def, eigenvalues₀_shrunkCov hS hq0 hq1,
    Matrix.IsHermitian.maxEigenvalue_def]

/-- Smallest eigenvalue of `shrunkCov S q` equals `q + (1 - q) * λ_min(S)` for `q ∈ [0, 1]`. -/
theorem minEigenvalue_shrunkCov {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : (shrunkCov_posDef hS hq0 hq1).isHermitian.minEigenvalue =
      q + (1 - q) * hS.isHermitian.minEigenvalue := by
  rw [Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last, eigenvalues₀_shrunkCov hS hq0 hq1,
    Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]

/-- Closed-form spectral condition number of `shrunkCov S q` on `[0, 1]`. -/
theorem spectralCondNumber_shrunkCov {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : (shrunkCov_posDef hS hq0 hq1).isHermitian.spectralCondNumber =
      (q + (1 - q) * hS.isHermitian.maxEigenvalue) /
        (q + (1 - q) * hS.isHermitian.minEigenvalue) := by
  rw [Matrix.IsHermitian.spectralCondNumber_def, maxEigenvalue_shrunkCov hS hq0 hq1,
    minEigenvalue_shrunkCov hS hq0 hq1]

private lemma shrunk_minEigenvalue_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : 0 < q + (1 - q) * hS.isHermitian.minEigenvalue := by
  nlinarith [hS.minEigenvalue_pos, mul_nonneg (sub_nonneg.mpr hq1) hS.minEigenvalue_pos.le]

/-- Increasing `q ∈ [0, 1]` monotonically decreases the spectral condition number. -/
theorem spectralCondNumber_shrunkCov_antitone {S : Matrix ι ι ℝ} (hS : S.PosDef) {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (h₁₂ : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) :
    (shrunkCov_posDef hS (hq₁.trans h₁₂) hq₂).isHermitian.spectralCondNumber ≤
      (shrunkCov_posDef hS hq₁ (h₁₂.trans hq₂)).isHermitian.spectralCondNumber := by
  rw [spectralCondNumber_shrunkCov hS (hq₁.trans h₁₂) hq₂,
    spectralCondNumber_shrunkCov hS hq₁ (h₁₂.trans hq₂),
    div_le_div_iff₀ (shrunk_minEigenvalue_pos hS (hq₁.trans h₁₂) hq₂)
      (shrunk_minEigenvalue_pos hS hq₁ (h₁₂.trans hq₂))]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁₂)
    (sub_nonneg.mpr hS.isHermitian.minEigenvalue_le_maxEigenvalue)]

/-- For `1 < spectralCondNumber(S)` and `q₁ < q₂` in `[0, 1]`, shrinkage strictly decreases it. -/
theorem spectralCondNumber_shrunkCov_strictAnti {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hcond : 1 < hS.isHermitian.spectralCondNumber) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (h₁₂ : q₁ < q₂)
    (hq₂ : q₂ ≤ 1) : (shrunkCov_posDef hS (hq₁.trans h₁₂.le) hq₂).isHermitian.spectralCondNumber <
      (shrunkCov_posDef hS hq₁ (h₁₂.le.trans hq₂)).isHermitian.spectralCondNumber := by
  have hlt : hS.isHermitian.minEigenvalue < hS.isHermitian.maxEigenvalue := by
    rwa [Matrix.IsHermitian.spectralCondNumber_def, one_lt_div hS.minEigenvalue_pos] at hcond
  rw [spectralCondNumber_shrunkCov hS (hq₁.trans h₁₂.le) hq₂,
    spectralCondNumber_shrunkCov hS hq₁ (h₁₂.le.trans hq₂),
    div_lt_div_iff₀ (shrunk_minEigenvalue_pos hS (hq₁.trans h₁₂.le) hq₂)
      (shrunk_minEigenvalue_pos hS hq₁ (h₁₂.le.trans hq₂))]
  nlinarith [mul_pos (sub_pos.mpr h₁₂) (sub_pos.mpr hlt)]

/-- Increasing `q ∈ [0, 1]` monotonically increases Kantorovich's minimax cosine degeneracy. -/
theorem minimaxDegeneracy_shrunkCov_mono {S : Matrix ι ι ℝ} (hS : S.PosDef) {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (h₁₂ : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) :
    (shrunkCov_posDef hS hq₁ (h₁₂.trans hq₂)).isHermitian.minimaxDegeneracy ≤
      (shrunkCov_posDef hS (hq₁.trans h₁₂) hq₂).isHermitian.minimaxDegeneracy := by
  set hSq₁ := shrunkCov_posDef hS hq₁ (h₁₂.trans hq₂)
  set hSq₂ := shrunkCov_posDef hS (hq₁.trans h₁₂) hq₂
  have hκ₂_ge : 1 ≤ hSq₂.isHermitian.spectralCondNumber := hSq₂.one_le_spectralCondNumber
  have hκ_le := spectralCondNumber_shrunkCov_antitone hS hq₁ h₁₂ hq₂
  have hsq : hSq₁.isHermitian.minimaxDegeneracy ^ 2 ≤ hSq₂.isHermitian.minimaxDegeneracy ^ 2 := by
    rw [hSq₁.sq_minimaxDegeneracy_eq_spectralCondNumber,
      hSq₂.sq_minimaxDegeneracy_eq_spectralCondNumber,
      div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))]
    nlinarith [mul_nonneg (sub_nonneg.mpr hκ_le) (show 0 ≤
      hSq₁.isHermitian.spectralCondNumber * hSq₂.isHermitian.spectralCondNumber - 1 by nlinarith)]
  exact (sq_le_sq₀ hSq₁.minimaxDegeneracy_pos.le hSq₂.minimaxDegeneracy_pos.le).mp hsq

/-- Shrinkage `shrunkCov S q` (`q ∈ [0, 1]`) raises `minimaxDegeneracy` above `S` and bounds
`alphaCos α ((shrunkCov S q)⁻¹ α)` from below. -/
theorem minimaxDegeneracy_le_shrunkCov_and_alphaCos {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) :
    hS.isHermitian.minimaxDegeneracy ≤
        (shrunkCov_posDef hS hq0 hq1).isHermitian.minimaxDegeneracy ∧
      (shrunkCov_posDef hS hq0 hq1).isHermitian.minimaxDegeneracy ≤
        alphaCos α ((shrunkCov S q)⁻¹.toEuclideanLin α) := by
  refine ⟨?_, by rw [alphaCos_def, alphaAngle_def]; exact
    (shrunkCov_posDef hS hq0 hq1).minimaxDegeneracy_le_cos_angle_toEuclideanLin_inv hα⟩
  have h01 : (0 : ℝ) ≤ 1 := hq0.trans hq1
  have heq : (shrunkCov_posDef hS le_rfl h01).isHermitian.minimaxDegeneracy =
      hS.isHermitian.minimaxDegeneracy := by
    rw [Matrix.IsHermitian.minimaxDegeneracy_def, maxEigenvalue_shrunkCov hS le_rfl h01,
      minEigenvalue_shrunkCov hS le_rfl h01, Matrix.IsHermitian.minimaxDegeneracy_def]; simp
  exact heq ▸ minimaxDegeneracy_shrunkCov_mono hS le_rfl hq0 hq1

/-- At `S = 1`, `optPortfolioVII` is `g₀ • ê + γ⁻¹ • (relAlphaMatrix α).toEuclideanLin ê`. -/
theorem optPortfolioVII_one_eq_relAlpha (α : EuclideanSpace ℝ ι) (γ g₀ : ℝ) :
    optPortfolioVII (1 : Matrix ι ι ℝ) α γ g₀ = g₀ • equalWeightPortfolio ι +
      γ⁻¹ • (relAlphaMatrix α).toEuclideanLin (equalWeightPortfolio ι) := by
  rw [optPortfolioVII_def, invQuadB_one, gmvPortfolio_one, toEuclideanLin_relAlphaMatrix_apply,
    inner_allOnes_equalWeightPortfolio, one_smul, ← meanReturn_eq_inner_equalWeightPortfolio,
    meanReturn_def, equalWeightPortfolio_def, toEuclideanLin_inv_one]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- At `S = 1`, `optPortfolioVII` equals `g₀ • equalWeightPortfolio ι + γ⁻¹ • (α - ᾱ • 1⃗)`. -/
theorem optPortfolioVII_one_eq_sub_meanReturn (α : EuclideanSpace ℝ ι) (γ g₀ : ℝ) :
    optPortfolioVII (1 : Matrix ι ι ℝ) α γ g₀ =
      g₀ • equalWeightPortfolio ι + γ⁻¹ • (α - meanReturn α • allOnes ι) := by
  rw [optPortfolioVII_one_eq_relAlpha, toEuclideanLin_relAlphaMatrix_apply,
    inner_allOnes_equalWeightPortfolio, one_smul, ← meanReturn_eq_inner_equalWeightPortfolio]

omit [DecidableEq ι] in
/-- The cross-sectional demeaned return vector `α - meanReturn α • allOnes ι` is cash-neutral. -/
theorem portGearing_sub_meanReturn_allOnes (α : EuclideanSpace ℝ ι) :
    portGearing (α - meanReturn α • allOnes ι) = 0 := by
  rw [portGearing_sub, portGearing_smul, portGearing_allOnes, portGearing_def,
    real_inner_comm α (allOnes ι), mul_comm (meanReturn α), card_mul_meanReturn, sub_self]

/-- At `S = 1` with `⟪α, allOnes ι⟫_ℝ ≠ 0`, `optPortfolioVII` decomposes along
`sumNormalizedVec α - equalWeightPortfolio ι` with weight `⟪α, 1⃗⟫ / γ = n ᾱ / γ`. -/
theorem optPortfolioVII_one_eq_sumNormalizedVec {α : EuclideanSpace ℝ ι}
    (hsum : ⟪α, allOnes ι⟫_ℝ ≠ 0) (γ g₀ : ℝ) :
    optPortfolioVII (1 : Matrix ι ι ℝ) α γ g₀ = g₀ • equalWeightPortfolio ι +
        (⟪α, allOnes ι⟫_ℝ / γ) • (sumNormalizedVec α - equalWeightPortfolio ι) ∧
      optPortfolioVII (1 : Matrix ι ι ℝ) α γ g₀ = g₀ • equalWeightPortfolio ι +
        ((Fintype.card ι : ℝ) * meanReturn α / γ) •
          (sumNormalizedVec α - equalWeightPortfolio ι) := by
  have h1 : optPortfolioVII (1 : Matrix ι ι ℝ) α γ g₀ = g₀ • equalWeightPortfolio ι +
      (⟪α, allOnes ι⟫_ℝ / γ) • (sumNormalizedVec α - equalWeightPortfolio ι) := by
    rw [optPortfolioVII_one_eq_sub_meanReturn]; congr 1; ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sumNormalizedVec_apply,
      equalWeightPortfolio_apply, allOnes_apply, meanReturn_def, div_eq_mul_inv]; field_simp [hsum]
  exact ⟨h1, by rwa [card_mul_meanReturn]⟩

/-- When `α = c • allOnes ι`, `optPortfolioVII` at `S = 1` is `g₀ • equalWeightPortfolio ι`. -/
theorem optPortfolioVII_one_of_collinear_allOnes {α : EuclideanSpace ℝ ι} {c : ℝ}
    (hα : α = c • allOnes ι) (γ g₀ : ℝ) :
    optPortfolioVII (1 : Matrix ι ι ℝ) α γ g₀ = g₀ • equalWeightPortfolio ι := by
  rw [optPortfolioVII_one_eq_sub_meanReturn, hα, meanReturn_smul, meanReturn_allOnes, mul_one,
    sub_self, smul_zero, add_zero]

/-- Inner-product ratio formula for `optPortfolioVI` at `S = 1`. -/
theorem optPortfolioVI_one_eq_inner_ratio {α : EuclideanSpace ℝ ι} (hsum : ⟪α, allOnes ι⟫_ℝ ≠ 0)
    (hvar : returnVariance α ≠ 0) (g₀ α₀ : ℝ) :
    optPortfolioVI (1 : Matrix ι ι ℝ) α g₀ α₀ = g₀ • equalWeightPortfolio ι +
      (((Fintype.card ι : ℝ) * α₀ * ⟪α, allOnes ι⟫_ℝ - g₀ * ⟪α, allOnes ι⟫_ℝ ^ 2) /
        ((Fintype.card ι : ℝ) * ‖α‖ ^ 2 - ⟪α, allOnes ι⟫_ℝ ^ 2)) •
          (sumNormalizedVec α - equalWeightPortfolio ι) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hD : invQuadD (1 : Matrix ι ι ℝ) α ≠ 0 := by
    rw [invQuadD_one]; exact mul_ne_zero (pow_ne_zero 2 hcard) hvar
  rw [optPortfolioVI_eq_gmv_optimalRisky (by rwa [invQuadA_one]) (by rwa [invQuadB_one]) hD g₀ α₀,
    gmvPortfolio_one, optimalRiskyPortfolio_one, optWeightOmega_def, invQuadA_one, invQuadB_one,
    invQuadD_def, invQuadA_one, invQuadB_one, invQuadC_one]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Equal-weight inner-product form of `optPortfolioVI` at `S = 1`. -/
theorem optPortfolioVI_one_eq_equalWeight_inner {α : EuclideanSpace ℝ ι}
    (hsum : ⟪α, allOnes ι⟫_ℝ ≠ 0) (hvar : returnVariance α ≠ 0) (g₀ α₀ : ℝ) :
    optPortfolioVI (1 : Matrix ι ι ℝ) α g₀ α₀ = g₀ • equalWeightPortfolio ι +
      ((α₀ * ⟪α, equalWeightPortfolio ι⟫_ℝ - g₀ * ⟪α, equalWeightPortfolio ι⟫_ℝ ^ 2) /
        returnVariance α) • (sumNormalizedVec α - equalWeightPortfolio ι) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [optPortfolioVI_one_eq_inner_ratio hsum hvar g₀ α₀]; congr 2
  rw [← card_sq_mul_returnVariance α, ← meanReturn_eq_inner_equalWeightPortfolio, meanReturn_def]
  field_simp [hcard, hvar]

/-- Cross-sectional mean/variance form of `optPortfolioVI` at `S = 1`. -/
theorem optPortfolioVI_one_eq_meanReturn {α : EuclideanSpace ℝ ι} (hsum : ⟪α, allOnes ι⟫_ℝ ≠ 0)
    (hvar : returnVariance α ≠ 0) (g₀ α₀ : ℝ) :
    optPortfolioVI (1 : Matrix ι ι ℝ) α g₀ α₀ = g₀ • equalWeightPortfolio ι +
      ((α₀ * meanReturn α - g₀ * meanReturn α ^ 2) / returnVariance α) •
        (sumNormalizedVec α - equalWeightPortfolio ι) := by
  rw [optPortfolioVI_one_eq_equalWeight_inner hsum hvar g₀ α₀,
    meanReturn_eq_inner_equalWeightPortfolio]

/-- Orthogonal case `⟪α, equalWeightPortfolio ι⟫_ℝ = 0` (`α ≠ 0`) of `optPortfolioVI` at `S = 1`. -/
theorem optPortfolioVI_one_of_inner_equalWeight_eq_zero {α : EuclideanSpace ℝ ι}
    (horth : ⟪α, equalWeightPortfolio ι⟫_ℝ = 0) (hα : α ≠ 0) (g₀ α₀ : ℝ) :
    optPortfolioVI (1 : Matrix ι ι ℝ) α g₀ α₀ =
      g₀ • equalWeightPortfolio ι + (α₀ / ‖α‖ ^ 2) • α := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnorm_sq : ‖α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hα)
  have hsum0 : ⟪α, allOnes ι⟫_ℝ = 0 := by
    rw [equalWeightPortfolio_def, inner_smul_right, mul_eq_zero, inv_eq_zero] at horth
    exact horth.resolve_left hcard
  rw [optPortfolioVI_def, gearingVecZ_def, invQuadA_one, invQuadB_one, invQuadC_one, invQuadD_def,
    invQuadA_one, invQuadB_one, invQuadC_one, hsum0, equalWeightPortfolio_def,
    toEuclideanLin_inv_one]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hcard, hnorm_sq]; ring

end ShrunkSpectrumAndIdentity

/-! ### Two-Asset Errata Counterexamples -/

private lemma finTwoThreeOne_stats :
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
    ‖α‖ ^ 2 = 10 ∧ ⟪α, allOnes (Fin 2)⟫_ℝ = 4 ∧ meanReturn α = 2 ∧ returnVariance α = 1 ∧
      ¬ ∃ c : ℝ, α = c • allOnes (Fin 2) := by
  dsimp only; set α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
  have hnsq : ‖α‖ ^ 2 = 10 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [α, Fin.sum_univ_two, Real.norm_eq_abs]; norm_num
  have hsum : ⟪α, allOnes (Fin 2)⟫_ℝ = 4 := by
    rw [inner_allOnes_right]; simp [α, Fin.sum_univ_two]; norm_num
  have hmean : meanReturn α = 2 := by rw [meanReturn_def, hsum]; norm_num
  have hvar : returnVariance α = 1 := by rw [returnVariance_def, hnsq, hsum]; norm_num
  exact ⟨hnsq, hsum, hmean, hvar, by rw [← returnVariance_eq_zero_iff, hvar]; norm_num⟩

/-- Two-asset counterexample (`S = I₂`, `α = ![3, 1]`, `k = 1 / 2`) showing that normalizing
`robustReturn` by `portVariance` instead of `portStdDev` yields an objective unbounded above. -/
theorem erratum_tab3_IV_variance_unbounded :
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
    let k : ℝ := 1 / 2
    ∀ M : ℝ, ∃ c : ℝ, 0 < c ∧ c • α ≠ 0 ∧
      M < robustReturn α (c • α) k / portVariance (1 : Matrix (Fin 2) (Fin 2) ℝ) (c • α) := by
  dsimp only; obtain ⟨hnsq, _⟩ := finTwoThreeOne_stats
  set α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
  intro M; set c : ℝ := (2 * (|M| + 1))⁻¹; have hc : 0 < c := by positivity
  refine ⟨c, hc, smul_ne_zero hc.ne' fun h ↦ by simp [h] at hnsq, ?_⟩
  rw [robustReturn_smul_right_of_nonneg α α (1 / 2) hc.le, robustReturn_def, portReturn_def,
    real_inner_self_eq_norm_sq, mul_assoc, ← sq, hnsq, portVariance_smul, portVariance_one]
  rw [hnsq, show c * (10 - 1 / 2 * 10) / (c ^ 2 * 10) = |M| + 1 by
    dsimp only [c]; field_simp [hc.ne']; ring]; linarith [le_abs_self M]

/-- Two-asset witness (`S = diag(4, 1)`, `α = ![3, 1]`, `g₀ = 1`, `γ = 2`, `k = 1 / 4`) showing
that `optPortfolioVII` and `optimalRiskyPortfolio` have unequal robust returns despite equal unit
gearing `g₀ = 1`. -/
theorem erratum_L606_constrained_robustReturn_ne_fin2 :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(4 : ℝ), 1]
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
    let g₀ : ℝ := 1; let γ : ℝ := 2; let k : ℝ := 1 / 4
    S.PosDef ∧ portGearing (optPortfolioVII S α γ g₀) = g₀ ∧
      robustReturn α (optPortfolioVII S α γ g₀) k ≠
        robustReturn α (optimalRiskyPortfolio S α) k := by
  dsimp only; obtain ⟨hnsq, _⟩ := finTwoThreeOne_stats
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(4 : ℝ), 1]
  set α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
  have hS : S.PosDef := Matrix.PosDef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  have hinner (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hinv (v : EuclideanSpace ℝ (Fin 2)) :
      S⁻¹.toEuclideanLin v = WithLp.toLp 2 ![v 0 / 4, v 1] := by
    have hSinv : S⁻¹ = Matrix.diagonal ![(4 : ℝ)⁻¹, 1] := Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S])
    ext i; fin_cases i <;>
      simp [hSinv, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, div_eq_inv_mul]
  have hA : invQuadA S = 5 / 4 := by rw [invQuadA_def, hinv, hinner]; simp; norm_num
  have hB : invQuadB S α = 7 / 4 := by rw [invQuadB_def, hinv, hinner]; simp [α]; norm_num
  set θ₇ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ) / 5, 3 / 5]
  set θᵣ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ) / 7, 4 / 7]
  have hVII : optPortfolioVII S α 2 1 = θ₇ := by
    rw [optPortfolioVII_def, gmvPortfolio_def, hA, hB, hinv, hinv]
    ext i; fin_cases i <;> simp [α, θ₇] <;> norm_num
  have hrisky : optimalRiskyPortfolio S α = θᵣ := by
    rw [optimalRiskyPortfolio_def, hB, hinv]; ext i; fin_cases i <;> simp [α, θᵣ]
  have hnormᵣ : ‖θᵣ‖ = 5 / 7 := by
    nlinarith [norm_nonneg θᵣ, (show ‖θᵣ‖ ^ 2 = (5 / 7) ^ 2 by
      rw [← real_inner_self_eq_norm_sq, hinner]; simp [θᵣ]; norm_num)]
  have hprod_lb : (11 / 5 : ℝ) < ‖α‖ * ‖θ₇‖ := by
    by_contra! h; nlinarith [mul_nonneg (norm_nonneg α) (norm_nonneg θ₇),
      (show (‖α‖ * ‖θ₇‖) ^ 2 = 26 / 5 by
        rw [mul_pow, hnsq, ← real_inner_self_eq_norm_sq, hinner]; simp [θ₇]; norm_num)]
  have hα_ub : ‖α‖ < 16 / 5 := by by_contra! h; nlinarith
  refine ⟨hS, portGearing_optPortfolioVII hS α 2 1, ?_⟩
  rw [hVII, hrisky, robustReturn_def, robustReturn_def, hnormᵣ,
    (show portReturn α θ₇ = 9 / 5 by rw [portReturn_def, hinner]; simp [α, θ₇]; norm_num),
    (show portReturn α θᵣ = 13 / 7 by rw [portReturn_def, hinner]; simp [α, θᵣ]; norm_num)]
  linarith

/-- Two-asset counterexample (`α = ![3, 1]`, `γ = 1`, `g₀ = 1`) refuting `‖α‖ = ⟪α, 1⃗⟫` under both
`l2UnitVec α` and `sumNormalizedVec α` normalizations. -/
theorem erratum_L686_norm_vs_sum_counterexample :
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
    let γ : ℝ := 1; let g₀ : ℝ := 1
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧ 0 < α 0 ∧ 0 < α 1 ∧
      (¬ ∃ c : ℝ, α = c • allOnes (Fin 2)) ∧ ‖α‖ ≠ ⟪α, allOnes (Fin 2)⟫_ℝ ∧
      optPortfolioVII (1 : Matrix (Fin 2) (Fin 2) ℝ) α γ g₀ ≠ g₀ • equalWeightPortfolio (Fin 2) +
        (‖α‖ / γ) • (l2UnitVec α - equalWeightPortfolio (Fin 2)) ∧
      optPortfolioVII (1 : Matrix (Fin 2) (Fin 2) ℝ) α γ g₀ ≠ g₀ • equalWeightPortfolio (Fin 2) +
        (‖α‖ / γ) • (sumNormalizedVec α - equalWeightPortfolio (Fin 2)) := by
  dsimp only; obtain ⟨hnorm_sq, hsum, hmean, _, hnot_col⟩ := finTwoThreeOne_stats
  set α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
  have h4 : ‖α‖ ≠ 4 := fun h ↦ by rw [h] at hnorm_sq; norm_num at hnorm_sq
  have h0_ne : ‖α‖ ≠ 0 := fun h ↦ by rw [h] at hnorm_sq; norm_num at hnorm_sq
  have hVII : optPortfolioVII (1 : Matrix (Fin 2) (Fin 2) ℝ) α 1 1 0 = 3 / 2 := by
    rw [optPortfolioVII_one_eq_sub_meanReturn, hmean]; simp [α]; norm_num
  refine ⟨Matrix.PosDef.one, by simp, by simp, hnot_col, hsum ▸ h4, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have hunit : ‖α‖ * l2UnitVec α 0 = 3 := by
      rw [l2UnitVec_apply]; simp only [α]; field_simp [h0_ne]; rfl
    rw [hVII] at h0; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      equalWeightPortfolio_apply, Fintype.card_fin, Nat.cast_ofNat, div_one, one_mul, mul_sub,
      hunit] at h0; exact h4 (by linarith)
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [hVII] at h0; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      equalWeightPortfolio_apply, sumNormalizedVec_apply, hsum, Fintype.card_fin, Nat.cast_ofNat,
      div_one, one_mul, α] at h0; norm_num at h0; exact h4 (by linarith)

/-- Two-asset counterexample (`α = ![3, 1]`, `g₀ = 1`, `α₀ = 3`) refuting the inverted sign
`g₀ ᾱ² - α₀ ᾱ`: `optPortfolioVI` achieves return `3`, whereas the printed formula achieves `1`. -/
theorem erratum_eq_uncertain1_sign_counterexample :
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
    let g₀ : ℝ := 1; let α₀ : ℝ := 3
    let θ_printed : EuclideanSpace ℝ (Fin 2) := g₀ • equalWeightPortfolio (Fin 2) +
      ((g₀ * meanReturn α ^ 2 - α₀ * meanReturn α) / returnVariance α) •
        (sumNormalizedVec α - equalWeightPortfolio (Fin 2))
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧ g₀ * meanReturn α < α₀ ∧
      (¬ ∃ c : ℝ, α = c • allOnes (Fin 2)) ∧
      portReturn α (optPortfolioVI (1 : Matrix (Fin 2) (Fin 2) ℝ) α g₀ α₀) = 3 ∧
      portReturn α θ_printed = 1 ∧
      optPortfolioVI (1 : Matrix (Fin 2) (Fin 2) ℝ) α g₀ α₀ ≠ θ_printed := by
  dsimp only; obtain ⟨hnorm_sq, hsum, hmean, hvar, hnot_col⟩ := finTwoThreeOne_stats
  set α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
  have hD : invQuadD (1 : Matrix (Fin 2) (Fin 2) ℝ) α ≠ 0 := by rw [invQuadD_one, hvar]; norm_num
  have hret_opt := portReturn_optPortfolioVI 1 hD 1 3
  have hret_sumnorm : portReturn α (sumNormalizedVec α) = 5 / 2 := by
    rw [sumNormalizedVec_def, hsum, portReturn_smul_right, portReturn_def,
      real_inner_self_eq_norm_sq, hnorm_sq]; norm_num
  have hret_printed : portReturn α ((1 : ℝ) • equalWeightPortfolio (Fin 2) +
      (((1 : ℝ) * meanReturn α ^ 2 - 3 * meanReturn α) / returnVariance α) •
        (sumNormalizedVec α - equalWeightPortfolio (Fin 2))) = 1 := by
    rw [portReturn_add_right, portReturn_smul_right, portReturn_smul_right, portReturn_sub_right,
      portReturn_equalWeightPortfolio, hret_sumnorm, hmean, hvar]; norm_num
  exact ⟨Matrix.PosDef.one, by linarith, hnot_col, hret_opt, hret_printed,
    fun heq ↦ by linarith [congrArg (portReturn α) heq]⟩

end Papers.arxiv_2107_06194
