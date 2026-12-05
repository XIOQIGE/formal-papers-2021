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
import Papers.arxiv_2107_06194.ConstrainedAngle

/-!
# Gearing-Constrained Extensions, Diversity Regularization, and Non-Vacuity Witnesses

Formalizes gearing-constrained maximum-return and Sharpe-ratio optimizations, quadratic portfolio
diversity regularization with its Bauer–Householder angle bound, `Fin 2` errata counterexamples,
and a joint two-asset benchmark (`arXiv:2107.06194v5`).

## Main declarations
* Maximum return: `maxReturn_hessian_allOnes_nonneg_imp`, `optPortfolioV_eq_smul_inv`,
  `portGearing_optPortfolioV`, `optPortfolioV_eq_optPortfolioI_of_gearing`,
  `isMaxOn_optPortfolioV_tangency`, `alphaCos_optPortfolioV_ge_minimaxDegeneracy`,
  `portVariance_optimalRisky_div_gmv`, `isMaxOn_optPortfolioVI_maxReturn`,
  `erratum_optPortfolioV_uncoupled_suboptimal`.
* Sharpe ratio: `sharpe_kkt_multiplier_mul_gearing_eq_zero`, `portGearing_optPortfolioVIII`,
  `kkt_stationarity_optPortfolioVIII`, `optPortfolioVIII_variance_return_scaling`,
  `isMaxOn_optPortfolioVIII`, `alphaCos_optPortfolioVIII_ge_minimaxDegeneracy`,
  `erratum_eq_risky5_exponent_counterexample`, `erratum_optPortfolioVIII_neg_B_suboptimal`.
* Diversity & benchmark: `kkt_stationarity_diversityOptPortfolio`,
  `diversityOptPortfolio_multiplier_identity`, `isMaxOn_diversityOptPortfolio_le`,
  `isMaxOn_diversityOptPortfolio_eq`, `alphaCos_sq_diversityOptPortfolio_ge`,
  `diversity_entrywise_nonneg_imp_le`, `erratum_appG_L1097_counterexample`,
  `erratum_appG_eq_C3_2_counterexample`, `intended_domain_joint_nonvacuity`.

## Source correspondence
* `LDTG-RPC-007-arxiv.tex` (`arXiv:2107.06194v5`), Table 2 (`tab:linearcons` V & VIII) and
  Appendices E (`app:maxretgear`, `eq:mrg1`–`eq:mrg23`), H (`app:risky`, `eq:risky1`–`eq:risky7`),
  and I (`app:quadcons`, `eq:divcons`–`eq:C6`).

## Formalization notes
* Table 2 V (L440–441) & Appendix E (`L1186`–`L1192`): `optPortfolioV` solves the max-return
  problem along `g₀ = σ₀ B / √C` while uncoupled feasible `(σ₀, g₀)` uses `optPortfolioVI`, and
  `σ_α ^ 2 / σ_0 ^ 2 = A C / B ^ 2 ≠ B / A`.
* Appendix H (`eq:risky5`–`eq:risky6`, L1290–1298) & Table 2 VIII: stationarity at `λ = 0` gives
  prefactor `σ_p ^ 2 / α_p` rather than `σ_p / α_p`, and Sharpe maximization requires `0 < g₀ / B`.
* Appendix I (`L1317`, `eq:C3.2` L1321): contracting KKT gives
  `g₀ l₂ = γ σ_p ^ 2 + l₁ / n₀ - α_p`, and `γ S 1⃗ - l₁ 1⃗ ≥ 0` implies
  `l₁ ≤ (γ / n) ⟪1⃗, S 1⃗⟫_ℝ`.
-/

public section
namespace Papers.arxiv_2107_06194
open scoped InnerProductSpace Matrix MatrixOrder

section ConstrainedExtensions
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin v = v := WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)
private lemma inner_toEuclideanLin_symm_aux {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ ι) : ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hM x y, real_inner_comm]
private lemma toEuclideanLin_mul_inv_aux {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (x : EuclideanSpace ℝ ι) : M.toEuclideanLin (M⁻¹.toEuclideanLin x) = x :=
  WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)])
private lemma portVariance_sub_smul_inv_aux {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α θ : EuclideanSpace ℝ ι) (c : ℝ) : portVariance S (θ - c • S⁻¹.toEuclideanLin α) =
      portVariance S θ - 2 * c * portReturn α θ + c ^ 2 * invQuadC S α := by
  rw [portVariance_def, map_sub, map_smul, toEuclideanLin_mul_inv_aux hS.isUnit]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
  rw [inner_toEuclideanLin_symm_aux hS.isHermitian (S⁻¹.toEuclideanLin α) θ,
    toEuclideanLin_mul_inv_aux hS.isUnit, real_inner_comm α θ,
    real_inner_comm α (S⁻¹.toEuclideanLin α), ← portVariance_def, ← portReturn_def,
    ← invQuadC_def]; ring
private lemma portReturn_sq_le_invQuadC_mul_portVariance_aux {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α θ : EuclideanSpace ℝ ι) : portReturn α θ ^ 2 ≤ invQuadC S α * portVariance S θ := by
  by_cases hα : α = 0; · simp [hα]
  have hC : 0 < invQuadC S α := invQuadC_pos hS hα
  have h0 := mul_nonneg hC.le (portVariance_nonneg hS.posSemidef
    (θ - (portReturn α θ / invQuadC S α) • S⁻¹.toEuclideanLin α))
  rw [portVariance_sub_smul_inv_aux hS] at h0
  have hexp : invQuadC S α * (portVariance S θ - 2 * (portReturn α θ / invQuadC S α) *
      portReturn α θ + (portReturn α θ / invQuadC S α) ^ 2 * invQuadC S α) =
      invQuadC S α * portVariance S θ - portReturn α θ ^ 2 := by field_simp [hC.ne']; ring
  linarith
private lemma sharpeRatio_le_sqrt_invQuadC_aux {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α θ : EuclideanSpace ℝ ι) : sharpeRatio S α θ ≤ Real.sqrt (invQuadC S α) := by
  by_cases hθ : θ = 0; · simp [hθ, Real.sqrt_nonneg]
  have hσ : 0 < portStdDev S θ := portStdDev_pos hS hθ
  rw [sharpeRatio_def, div_le_iff₀ hσ]
  have hsq : portReturn α θ ^ 2 ≤ (Real.sqrt (invQuadC S α) * portStdDev S θ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (invQuadC_nonneg hS.posSemidef α), sq_portStdDev hS.posSemidef]
    exact portReturn_sq_le_invQuadC_mul_portVariance_aux hS α θ
  exact (le_abs_self _).trans
    ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hσ.le)).mp (by simpa using hsq))

/-! ### Gearing-Constrained Maximum Return -/

/-- For positive definite `S`, entrywise nonnegativity of `(2 * l) • S 1⃗` implies `0 ≤ l`. -/
theorem maxReturn_hessian_allOnes_nonneg_imp [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {l : ℝ} (hnonneg : ∀ i : ι, 0 ≤ ((2 * l) • S.toEuclideanLin (allOnes ι)) i) : 0 ≤ l := by
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hnonneg i
  rw [← inner_allOnes_left, inner_smul_right, ← portVariance_def] at hsum
  linarith [nonneg_of_mul_nonneg_left hsum (portVariance_pos hS allOnes_ne_zero)]

/-- Scaling expansion `optPortfolioV S α g₀ = (g₀ / invQuadB S α) • S⁻¹ α`. -/
theorem optPortfolioV_eq_smul_inv (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ : ℝ) :
    optPortfolioV S α g₀ = (g₀ / invQuadB S α) • S⁻¹.toEuclideanLin α := by
  rw [optPortfolioV_def, optimalRiskyPortfolio_def, smul_smul, div_eq_mul_inv]

/-- For symmetric `S` and `invQuadB S α ≠ 0`, `optPortfolioV S α g₀` has gearing `g₀`. -/
theorem portGearing_optPortfolioV {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    {α : EuclideanSpace ℝ ι} (hB : invQuadB S α ≠ 0) (g₀ : ℝ) :
    portGearing (optPortfolioV S α g₀) = g₀ := by
  rw [optPortfolioV_def, portGearing_smul, portGearing_optimalRiskyPortfolio hS hB, mul_one]

/-- Along `g₀ = σ₀ * invQuadB S α / √(invQuadC S α)`, `optPortfolioV` equals `optPortfolioI`. -/
theorem optPortfolioV_eq_optPortfolioI_of_gearing {S : Matrix ι ι ℝ} {α : EuclideanSpace ℝ ι}
    (hB : invQuadB S α ≠ 0) {σ₀ g₀ : ℝ}
    (hg₀ : g₀ = σ₀ * invQuadB S α / Real.sqrt (invQuadC S α)) :
    optPortfolioV S α g₀ = optPortfolioI S α σ₀ := by
  rw [optPortfolioV_def, hg₀, ← optPortfolioI_eq_smul_optimalRisky σ₀ hB]

/-- Tangency optimality and strict uniqueness of `optPortfolioV S α g₀` when `0 < σ₀`. -/
theorem isMaxOn_optPortfolioV_tangency {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hB : invQuadB S α ≠ 0) {σ₀ g₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hg₀ : g₀ = σ₀ * invQuadB S α / Real.sqrt (invQuadC S α)) :
    portGearing (optPortfolioV S α g₀) = g₀ ∧ portVariance S (optPortfolioV S α g₀) = σ₀ ^ 2 ∧
      portReturn α (optPortfolioV S α g₀) = σ₀ * Real.sqrt (invQuadC S α) ∧
      IsMaxOn (portReturn α) {θ | portVariance S θ ≤ σ₀ ^ 2 ∧ portGearing θ = g₀}
        (optPortfolioV S α g₀) ∧
      ∀ θ ∈ {θ | portVariance S θ ≤ σ₀ ^ 2 ∧ portGearing θ = g₀},
        θ ≠ optPortfolioV S α g₀ → portReturn α θ < portReturn α (optPortfolioV S α g₀) := by
  have hC : 0 < invQuadC S α := invQuadC_pos hS (by rintro rfl; exact hB (invQuadB_zero S))
  have heq := optPortfolioV_eq_optPortfolioI_of_gearing hB hg₀
  have hvar : portVariance S (optPortfolioV S α g₀) = σ₀ ^ 2 := by
    rw [heq, optPortfolioI_def, portVariance_smul, portVariance_inv_toEuclideanLin hS.isUnit,
      ← invQuadC_def, div_pow, Real.sq_sqrt hC.le, div_mul_cancel₀ _ hC.ne']
  have hret : portReturn α (optPortfolioV S α g₀) = σ₀ * Real.sqrt (invQuadC S α) := by
    rw [heq, optPortfolioI_def, portReturn_smul_right, portReturn_def, ← invQuadC_def,
      div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hC).ne', mul_assoc,
      Real.mul_self_sqrt hC.le]
  set F := {θ | portVariance S θ ≤ σ₀ ^ 2 ∧ portGearing θ = g₀}
  have hmax : IsMaxOn (portReturn α) F (optPortfolioV S α g₀) := isMaxOn_iff.mpr fun θ ⟨hv, _⟩ ↦ by
    have hsq : portReturn α θ ^ 2 ≤ (σ₀ * Real.sqrt (invQuadC S α)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC.le, mul_comm]
      exact (portReturn_sq_le_invQuadC_mul_portVariance_aux hS α θ).trans
        (mul_le_mul_of_nonneg_left hv hC.le)
    rw [hret]; exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg hσ₀.le (Real.sqrt_nonneg _))).mp (by simpa using hsq))
  refine ⟨portGearing_optPortfolioV hS.isHermitian hB g₀, hvar, hret, hmax,
    fun θ hfeas hne ↦ lt_of_le_of_ne (hmax hfeas) fun hret_eq ↦ hne ?_⟩
  have hexp : portVariance S (θ - optPortfolioV S α g₀) = portVariance S θ - σ₀ ^ 2 := by
    rw [heq, optPortfolioI_def, portVariance_sub_smul_inv_aux hS, hret_eq, hret, div_pow,
      Real.sq_sqrt hC.le]; field_simp [(Real.sqrt_pos.mpr hC).ne', hC.ne']; ring
  exact sub_eq_zero.mp ((portVariance_eq_zero_iff hS _).mp
    (le_antisymm (by linarith [hfeas.1]) (portVariance_nonneg hS.posSemidef _)))

/-- Kantorovich cosine lower bound `minimaxDegeneracy ≤ alphaCos α (optPortfolioV S α g₀)`. -/
theorem alphaCos_optPortfolioV_ge_minimaxDegeneracy [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {α : EuclideanSpace ℝ ι} {g₀ : ℝ} (hsign : 0 < g₀ / invQuadB S α) :
    hS.isHermitian.minimaxDegeneracy ≤ alphaCos α (optPortfolioV S α g₀) := by
  rw [optPortfolioV_eq_smul_inv, alphaCos_smul_right_of_pos α _ hsign, alphaCos_def,
    alphaAngle_def]
  exact hS.minimaxDegeneracy_le_cos_angle_toEuclideanLin_inv (by rintro rfl; simp at hsign)

/-- Optimal-risky-to-GMV variance ratio `A C / B ^ 2` and GMV expected return `B / A`. -/
theorem portVariance_optimalRisky_div_gmv {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) :
    portVariance S (optimalRiskyPortfolio S α) / portVariance S (gmvPortfolio S) =
      invQuadA S * invQuadC S α / invQuadB S α ^ 2 ∧
      invQuadB S α / invQuadA S = portReturn α (gmvPortfolio S) := by
  rw [portVariance_optimalRiskyPortfolio hS, portVariance_gmvPortfolio hS, div_inv_eq_mul]
  exact ⟨by ring, (portReturn_gmvPortfolio S α).symm⟩

/-- Unique return maximization by `optPortfolioVI S α g₀ α_max` for general feasible `(σ₀, g₀)`. -/
theorem isMaxOn_optPortfolioVI_maxReturn [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hlin : ¬ ∃ c : ℝ, α = c • allOnes ι) {σ₀ g₀ : ℝ}
    (hfeas : g₀ ^ 2 / invQuadA S ≤ σ₀ ^ 2) :
    let α_max := g₀ * (invQuadB S α / invQuadA S) +
      Real.sqrt ((invQuadD S α / invQuadA S) * (σ₀ ^ 2 - g₀ ^ 2 / invQuadA S))
    portGearing (optPortfolioVI S α g₀ α_max) = g₀ ∧
      portVariance S (optPortfolioVI S α g₀ α_max) = σ₀ ^ 2 ∧
      portReturn α (optPortfolioVI S α g₀ α_max) = α_max ∧
      IsMaxOn (portReturn α) {θ | portVariance S θ ≤ σ₀ ^ 2 ∧ portGearing θ = g₀}
        (optPortfolioVI S α g₀ α_max) ∧
      ∀ θ ∈ {θ | portVariance S θ ≤ σ₀ ^ 2 ∧ portGearing θ = g₀},
        θ ≠ optPortfolioVI S α g₀ α_max →
          portReturn α θ < portReturn α (optPortfolioVI S α g₀ α_max) := by
  intro α_max; have hA := invQuadA_pos hS; have hD := invQuadD_pos hS hlin
  set r := Real.sqrt ((invQuadD S α / invQuadA S) * (σ₀ ^ 2 - g₀ ^ 2 / invQuadA S))
  have hrad := mul_nonneg (div_pos hD hA).le (sub_nonneg.mpr hfeas)
  have hret := portReturn_optPortfolioVI S hD.ne' g₀ α_max
  have hvar : portVariance S (optPortfolioVI S α g₀ α_max) = σ₀ ^ 2 := by
    rw [portVariance_optPortfolioVI_eq_completed_sq hS hD.ne' g₀ α_max,
      show α_max - g₀ * (invQuadB S α / invQuadA S) = r by dsimp [α_max]; ring, Real.sq_sqrt hrad]
    field_simp [hA.ne', hD.ne']; ring
  set F := {θ | portVariance S θ ≤ σ₀ ^ 2 ∧ portGearing θ = g₀}
  have hmax : IsMaxOn (portReturn α) F (optPortfolioVI S α g₀ α_max) :=
    isMaxOn_iff.mpr fun θ ⟨hθvar, hθgear⟩ ↦ by
      have hmin : (1 / 2 : ℝ) * portVariance S (optPortfolioVI S α g₀ (portReturn α θ)) ≤
          (1 / 2 : ℝ) * portVariance S θ :=
        isMinOn_optPortfolioVI_eq hS hD.ne' g₀ (portReturn α θ) ⟨rfl, hθgear⟩
      have hpar : portVariance S (optPortfolioVI S α g₀ (portReturn α θ)) ≤ σ₀ ^ 2 := by linarith
      rw [portVariance_optPortfolioVI_eq_completed_sq hS hD.ne' g₀ (portReturn α θ)] at hpar
      have hsq : (portReturn α θ - g₀ * (invQuadB S α / invQuadA S)) ^ 2 ≤ r ^ 2 := by
        rw [Real.sq_sqrt hrad]
        have hm := mul_le_mul_of_nonneg_left (show (invQuadA S / invQuadD S α) *
          (portReturn α θ - g₀ * (invQuadB S α / invQuadA S)) ^ 2 ≤
            σ₀ ^ 2 - g₀ ^ 2 / invQuadA S by linarith) (div_pos hD hA).le
        rwa [← mul_assoc, div_mul_div_cancel₀ hA.ne', div_self hD.ne', one_mul] at hm
      have hdle := (le_abs_self _).trans
        ((sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by simpa using hsq))
      rw [hret]; dsimp [α_max]; linarith
  refine ⟨portGearing_optPortfolioVI hS.isHermitian hD.ne' g₀ α_max, hvar, hret, hmax,
    fun θ hθ hne ↦ lt_of_le_of_ne (hmax hθ) fun hret_eq ↦ ?_⟩
  rw [hret] at hret_eq; linarith [optPortfolioVI_eq_strict_min hS hD.ne' hret_eq hθ.2 hne, hθ.1]

/-! ### Gearing-Constrained Sharpe Ratio Maximization -/

/-- Contracting the first-order Sharpe stationarity equation with `θ` yields `l * g₀ = 0`. -/
theorem sharpe_kkt_multiplier_mul_gearing_eq_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {α θ : EuclideanSpace ℝ ι} {g₀ l : ℝ} (hg : portGearing θ = g₀) (hstd : 0 < portStdDev S θ)
    (hstat : -((portStdDev S θ)⁻¹ • α) +
      (portReturn α θ / portStdDev S θ ^ 3) • S.toEuclideanLin θ - l • allOnes ι = 0) :
    l * g₀ = 0 ∧ (g₀ ≠ 0 → l = 0) := by
  have h0 := congrArg (fun v ↦ ⟪θ, v⟫_ℝ) hstat
  simp only [inner_sub_right, inner_add_right, inner_neg_right, inner_smul_right,
    inner_zero_right] at h0
  rw [real_inner_comm α θ, ← portReturn_def, ← portVariance_def, ← sq_portStdDev hS θ,
    real_inner_comm (allOnes ι) θ, ← portGearing_def, hg] at h0
  have hc : -(portStdDev S θ)⁻¹ * portReturn α θ +
      portReturn α θ / portStdDev S θ ^ 3 * portStdDev S θ ^ 2 = 0 := by
    field_simp [hstd.ne']; ring
  exact ⟨by linarith, fun hg₀ ↦ (mul_eq_zero.mp (by linarith : l * g₀ = 0)).resolve_right hg₀⟩

/-- For symmetric `S` and `invQuadB S α ≠ 0`, `optPortfolioVIII S α g₀` has gearing `g₀`. -/
theorem portGearing_optPortfolioVIII {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    {α : EuclideanSpace ℝ ι} (hB : invQuadB S α ≠ 0) (g₀ : ℝ) :
    portGearing (optPortfolioVIII S α g₀) = g₀ :=
  optPortfolioVIII_eq_optPortfolioV S α g₀ ▸ portGearing_optPortfolioV hS hB g₀

/-- First-order Sharpe stationarity of `optPortfolioVIII S α g₀` at zero gearing multiplier. -/
theorem kkt_stationarity_optPortfolioVIII {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} {g₀ : ℝ} (hsign : 0 < g₀ / invQuadB S α) :
    let θ₈ := optPortfolioVIII S α g₀;
    -((portStdDev S θ₈)⁻¹ • α) +
      (portReturn α θ₈ / portStdDev S θ₈ ^ 3) • S.toEuclideanLin θ₈ = 0 := by
  intro θ₈; have hC : 0 < invQuadC S α := invQuadC_pos hS (by rintro rfl; simp at hsign)
  set c := g₀ / invQuadB S α
  have hθ₈ : θ₈ = c • S⁻¹.toEuclideanLin α := by
    dsimp [θ₈, c]; rw [optPortfolioVIII_eq_optPortfolioV, optPortfolioV_eq_smul_inv]
  have hSθ : S.toEuclideanLin θ₈ = c • α := by
    rw [hθ₈, map_smul, toEuclideanLin_mul_inv_aux hS.isUnit]
  have hret : portReturn α θ₈ = c * Real.sqrt (invQuadC S α) ^ 2 := by
    rw [hθ₈, portReturn_smul_right, portReturn_def, ← invQuadC_def, Real.sq_sqrt hC.le]
  have hstd : portStdDev S θ₈ = c * Real.sqrt (invQuadC S α) := by
    rw [hθ₈, portStdDev_smul_of_pos S hsign, portStdDev_def,
      portVariance_inv_toEuclideanLin hS.isUnit, ← invQuadC_def]
  have halg {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
      (x * y)⁻¹ - x * y ^ 2 / (x * y) ^ 3 * x = 0 := by field_simp [hx, hy]; ring
  rw [hSθ, hret, hstd, smul_smul, neg_add_eq_zero, ← sub_eq_zero, ← sub_smul,
    halg hsign.ne' (Real.sqrt_pos.mpr hC).ne', zero_smul]

/-- Repaired scaling identities for `optPortfolioVIII S α g₀` with prefactor `σ_p ^ 2 / α_p`. -/
theorem optPortfolioVIII_variance_return_scaling {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} {g₀ : ℝ} (hB : invQuadB S α ≠ 0) (hg₀ : g₀ ≠ 0) :
    let θ₈ := optPortfolioVIII S α g₀
    θ₈ = (portVariance S θ₈ / portReturn α θ₈) • S⁻¹.toEuclideanLin α ∧
      g₀ = (portVariance S θ₈ / portReturn α θ₈) * invQuadB S α := by
  intro θ₈; set c := g₀ / invQuadB S α; have hc : c ≠ 0 := div_ne_zero hg₀ hB
  have hC : invQuadC S α ≠ 0 := (invQuadC_pos hS (by rintro rfl; exact hB (invQuadB_zero S))).ne'
  have hθ₈ : θ₈ = c • S⁻¹.toEuclideanLin α := by
    dsimp [θ₈, c]; rw [optPortfolioVIII_eq_optPortfolioV, optPortfolioV_eq_smul_inv]
  have hratio : portVariance S θ₈ / portReturn α θ₈ = c := by
    rw [hθ₈, portVariance_smul, portVariance_inv_toEuclideanLin hS.isUnit, portReturn_smul_right,
      portReturn_def, ← invQuadC_def]; field_simp [hc, hC]
  exact ⟨by rw [hratio, ← hθ₈], by rw [hratio]; dsimp [c]; exact (div_mul_cancel₀ g₀ hB).symm⟩

/-- Unique maximization of `sharpeRatio S α` by `optPortfolioVIII S α g₀` when `0 < g₀ / B`. -/
theorem isMaxOn_optPortfolioVIII {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} {g₀ : ℝ} (hsign : 0 < g₀ / invQuadB S α) :
    portGearing (optPortfolioVIII S α g₀) = g₀ ∧
      sharpeRatio S α (optPortfolioVIII S α g₀) = Real.sqrt (invQuadC S α) ∧
      IsMaxOn (sharpeRatio S α) {θ | portGearing θ = g₀} (optPortfolioVIII S α g₀) ∧
      ∀ θ, portGearing θ = g₀ → θ ≠ optPortfolioVIII S α g₀ →
        sharpeRatio S α θ < sharpeRatio S α (optPortfolioVIII S α g₀) := by
  have hB : invQuadB S α ≠ 0 := fun h ↦ by simp [h] at hsign
  have hC : 0 < invQuadC S α := invQuadC_pos hS (by rintro rfl; exact hB (invQuadB_zero S))
  have hSR : sharpeRatio S α (optPortfolioVIII S α g₀) = Real.sqrt (invQuadC S α) := by
    rw [optPortfolioVIII_eq_optPortfolioV, optPortfolioV_eq_smul_inv,
      sharpeRatio_smul_right_of_pos S α _ hsign, sharpeRatio_def, portReturn_def, portStdDev_def,
      portVariance_inv_toEuclideanLin hS.isUnit, ← invQuadC_def, Real.div_sqrt]
  refine ⟨portGearing_optPortfolioVIII hS.isHermitian hB g₀, hSR,
    isMaxOn_iff.mpr fun θ _ ↦ hSR ▸ sharpeRatio_le_sqrt_invQuadC_aux hS α θ, fun θ hgear hne ↦ ?_⟩
  rw [hSR]; refine lt_of_le_of_ne (sharpeRatio_le_sqrt_invQuadC_aux hS α θ) fun hSRθ ↦ hne ?_
  have hσ : 0 < portStdDev S θ := portStdDev_pos hS fun h0 ↦ by
    rw [h0, sharpeRatio_zero_right] at hSRθ; exact (Real.sqrt_pos.mpr hC).ne hSRθ
  have hret : portReturn α θ = Real.sqrt (invQuadC S α) * portStdDev S θ :=
    (div_eq_iff hσ.ne').mp (by rwa [← sharpeRatio_def])
  have hret_sq : portReturn α θ ^ 2 = invQuadC S α * portVariance S θ := by
    rw [hret, mul_pow, Real.sq_sqrt hC.le, sq_portStdDev hS.posSemidef]
  have hray : θ = (portReturn α θ / invQuadC S α) • S⁻¹.toEuclideanLin α :=
    sub_eq_zero.mp ((portVariance_eq_zero_iff hS _).mp (by
      rw [portVariance_sub_smul_inv_aux hS]; field_simp [hC.ne']; linarith))
  have hg_eq : g₀ = (portReturn α θ / invQuadC S α) * invQuadB S α := by
    simpa only [hgear, portGearing_smul, portGearing_inv_toEuclideanLin hS.isHermitian] using
      congrArg portGearing hray
  rw [hray, (eq_div_iff hB).mpr hg_eq.symm, ← optPortfolioV_eq_smul_inv,
    ← optPortfolioVIII_eq_optPortfolioV]

/-- Kantorovich cosine lower bound `minimaxDegeneracy ≤ alphaCos α (optPortfolioVIII S α g₀)`. -/
theorem alphaCos_optPortfolioVIII_ge_minimaxDegeneracy [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {α : EuclideanSpace ℝ ι} {g₀ : ℝ} (hsign : 0 < g₀ / invQuadB S α) :
    hS.isHermitian.minimaxDegeneracy ≤ alphaCos α (optPortfolioVIII S α g₀) :=
  optPortfolioVIII_eq_optPortfolioV S α g₀ ▸ alphaCos_optPortfolioV_ge_minimaxDegeneracy hS hsign

/-! ### Quadratic Portfolio Diversity Regularization -/

private lemma toEuclideanLin_diversityRegCov (S : Matrix ι ι ℝ) (γ l₁ : ℝ)
    (v : EuclideanSpace ℝ ι) :
    (diversityRegCov S γ l₁).toEuclideanLin v = l₁ • v + γ • S.toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  change (diversityRegCov S γ l₁) *ᵥ v.ofLp = l₁ • v.ofLp + γ • (S *ᵥ v.ofLp)
  rw [diversityRegCov_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Linear KKT equation and stationarity `-α + γ • S θ* + l₁ • θ* - l₂ • 1⃗ = 0`. -/
theorem kkt_stationarity_diversityOptPortfolio {S : Matrix ι ι ℝ} {α : EuclideanSpace ℝ ι}
    {γ l₁ l₂ : ℝ} (hreg : (diversityRegCov S γ l₁).PosDef) :
    let θ_opt := diversityOptPortfolio S α γ l₁ l₂
    (diversityRegCov S γ l₁).toEuclideanLin θ_opt = α + l₂ • allOnes ι ∧
      -α + γ • S.toEuclideanLin θ_opt + l₁ • θ_opt - l₂ • allOnes ι = 0 := by
  intro θ_opt
  have hlin : (diversityRegCov S γ l₁).toEuclideanLin θ_opt = α + l₂ • allOnes ι := by
    dsimp [θ_opt]; rw [diversityOptPortfolio_def, toEuclideanLin_mul_inv_aux hreg.isUnit]
  have hexp := toEuclideanLin_diversityRegCov S γ l₁ θ_opt; rw [hlin] at hexp
  exact ⟨hlin, by rw [show -α + γ • S.toEuclideanLin θ_opt + l₁ • θ_opt - l₂ • allOnes ι =
    (l₁ • θ_opt + γ • S.toEuclideanLin θ_opt) - (α + l₂ • allOnes ι) by abel, ← hexp, sub_self]⟩

/-- Repaired Lagrange multiplier identity for `diversityOptPortfolio S α γ l₁ l₂`. -/
theorem diversityOptPortfolio_multiplier_identity {S : Matrix ι ι ℝ} {α : EuclideanSpace ℝ ι}
    {γ l₁ l₂ : ℝ} (hreg : (diversityRegCov S γ l₁).PosDef) :
    let θ_opt := diversityOptPortfolio S α γ l₁ l₂
    portGearing θ_opt * l₂ = γ * portVariance S θ_opt + l₁ * ‖θ_opt‖ ^ 2 - portReturn α θ_opt ∧
      ∀ {n₀ g₀ : ℝ}, ‖θ_opt‖ ^ 2 = n₀⁻¹ → portGearing θ_opt = g₀ →
        g₀ * l₂ = γ * portVariance S θ_opt + l₁ / n₀ - portReturn α θ_opt := by
  intro θ_opt; obtain ⟨hlin, _⟩ := kkt_stationarity_diversityOptPortfolio hreg (α := α) (l₂ := l₂)
  have hinner := congrArg (fun v ↦ ⟪θ_opt, v⟫_ℝ) hlin
  rw [toEuclideanLin_diversityRegCov, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, ← portVariance_def,
    real_inner_comm α θ_opt, ← portReturn_def, real_inner_comm (allOnes ι) θ_opt,
    ← portGearing_def] at hinner
  have hid : portGearing θ_opt * l₂ =
      γ * portVariance S θ_opt + l₁ * ‖θ_opt‖ ^ 2 - portReturn α θ_opt := by linarith
  exact ⟨hid, fun hn hg ↦ by rw [← hg, hid, hn, div_eq_mul_inv]⟩

private lemma diversity_strict_lt {S : Matrix ι ι ℝ} {α : EuclideanSpace ℝ ι} {γ l₁ l₂ : ℝ}
    (hreg : (diversityRegCov S γ l₁).PosDef) {θ : EuclideanSpace ℝ ι}
    (hpen : (l₁ / 2) * (‖θ‖ ^ 2 - ‖diversityOptPortfolio S α γ l₁ l₂‖ ^ 2) ≤ 0)
    (hg : portGearing θ = portGearing (diversityOptPortfolio S α γ l₁ l₂))
    (hne : θ ≠ diversityOptPortfolio S α γ l₁ l₂) :
    portReturn α θ - (γ / 2) * portVariance S θ <
      portReturn α (diversityOptPortfolio S α γ l₁ l₂) -
        (γ / 2) * portVariance S (diversityOptPortfolio S α γ l₁ l₂) := by
  set θ_opt := diversityOptPortfolio S α γ l₁ l₂; set R := diversityRegCov S γ l₁
  obtain ⟨hlin, _⟩ := kkt_stationarity_diversityOptPortfolio hreg (α := α) (l₂ := l₂)
  have hquad : portVariance R θ = portVariance R θ_opt +
      2 * ⟪θ - θ_opt, R.toEuclideanLin θ_opt⟫_ℝ + portVariance R (θ - θ_opt) := by
    conv_lhs => rw [(add_sub_cancel θ_opt θ).symm]
    rw [portVariance_def, portVariance_def, portVariance_def, map_add, inner_add_left,
      inner_add_right, inner_add_right,
      inner_toEuclideanLin_symm_aux hreg.isHermitian θ_opt (θ - θ_opt)]; ring
  have hcross : ⟪θ - θ_opt, R.toEuclideanLin θ_opt⟫_ℝ = portReturn α θ - portReturn α θ_opt := by
    rw [hlin, inner_add_right, inner_smul_right, inner_sub_left, inner_sub_left,
      real_inner_comm α θ, real_inner_comm α θ_opt, real_inner_comm (allOnes ι) θ,
      real_inner_comm (allOnes ι) θ_opt, ← portReturn_def, ← portReturn_def, ← portGearing_def,
      ← portGearing_def, hg, sub_self, mul_zero, add_zero]
  have hR (v : EuclideanSpace ℝ ι) : portVariance R v = l₁ * ‖v‖ ^ 2 + γ * portVariance S v := by
    rw [portVariance_def, portVariance_def, toEuclideanLin_diversityRegCov, inner_add_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  linarith [hR θ, hR θ_opt, portVariance_pos hreg (sub_ne_zero.mpr hne)]

/-- Global maximization and strict uniqueness of `diversityOptPortfolio` when `0 ≤ l₁`. -/
theorem isMaxOn_diversityOptPortfolio_le {S : Matrix ι ι ℝ} {α : EuclideanSpace ℝ ι}
    {γ l₁ l₂ : ℝ} (hreg : (diversityRegCov S γ l₁).PosDef) (hl₁ : 0 ≤ l₁) :
    let θ_opt := diversityOptPortfolio S α γ l₁ l₂
    IsMaxOn (fun θ ↦ portReturn α θ - (γ / 2) * portVariance S θ)
        {θ | ‖θ‖ ^ 2 ≤ ‖θ_opt‖ ^ 2 ∧ portGearing θ = portGearing θ_opt} θ_opt ∧
      ∀ θ, ‖θ‖ ^ 2 ≤ ‖θ_opt‖ ^ 2 → portGearing θ = portGearing θ_opt → θ ≠ θ_opt →
        portReturn α θ - (γ / 2) * portVariance S θ <
          portReturn α θ_opt - (γ / 2) * portVariance S θ_opt := by
  intro θ_opt; have hst := fun (θ : EuclideanSpace ℝ ι) (hn : ‖θ‖ ^ 2 ≤ ‖θ_opt‖ ^ 2) =>
    diversity_strict_lt hreg (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hl₁ zero_le_two)
      (sub_nonpos.mpr hn))
  exact ⟨isMaxOn_iff.mpr fun θ ⟨hn, hg⟩ ↦ (eq_or_ne θ θ_opt).elim (fun h ↦ by rw [h])
    fun hne ↦ (hst θ hn hg hne).le, hst⟩

/-- Global maximization and strict uniqueness of `diversityOptPortfolio` under equality norm. -/
theorem isMaxOn_diversityOptPortfolio_eq {S : Matrix ι ι ℝ} {α : EuclideanSpace ℝ ι}
    {γ l₁ l₂ : ℝ} (hreg : (diversityRegCov S γ l₁).PosDef) :
    let θ_opt := diversityOptPortfolio S α γ l₁ l₂
    IsMaxOn (fun θ ↦ portReturn α θ - (γ / 2) * portVariance S θ)
        {θ | ‖θ‖ ^ 2 = ‖θ_opt‖ ^ 2 ∧ portGearing θ = portGearing θ_opt} θ_opt ∧
      (∀ θ, ‖θ‖ ^ 2 = ‖θ_opt‖ ^ 2 → portGearing θ = portGearing θ_opt → θ ≠ θ_opt →
        portReturn α θ - (γ / 2) * portVariance S θ <
          portReturn α θ_opt - (γ / 2) * portVariance S θ_opt) ∧
      ∀ {n₀ g₀ : ℝ}, ‖θ_opt‖ ^ 2 = n₀⁻¹ → portGearing θ_opt = g₀ →
        IsMaxOn (fun θ ↦ portReturn α θ - (γ / 2) * portVariance S θ)
          {θ | ‖θ‖ ^ 2 = n₀⁻¹ ∧ portGearing θ = g₀} θ_opt := by
  intro θ_opt; have hst := fun (θ : EuclideanSpace ℝ ι) (hn : ‖θ‖ ^ 2 = ‖θ_opt‖ ^ 2) =>
    diversity_strict_lt hreg (by dsimp [θ_opt] at hn; rw [hn, sub_self, mul_zero])
  have hmax : IsMaxOn (fun θ ↦ portReturn α θ - (γ / 2) * portVariance S θ)
      {θ | ‖θ‖ ^ 2 = ‖θ_opt‖ ^ 2 ∧ portGearing θ = portGearing θ_opt} θ_opt :=
    isMaxOn_iff.mpr fun θ ⟨hn, hg⟩ ↦ (eq_or_ne θ θ_opt).elim (fun h ↦ by rw [h])
      fun hne ↦ (hst θ hn hg hne).le
  exact ⟨hmax, hst, fun hn hg ↦ by simpa only [hn, hg] using hmax⟩

/-- Regularized Bauer–Householder squared `α`-weight cosine bound for `diversityOptPortfolio`. -/
theorem alphaCos_sq_diversityOptPortfolio_ge [Nonempty ι] {S : Matrix ι ι ℝ}
    {α : EuclideanSpace ℝ ι} {γ l₁ l₂ : ℝ} (hreg : (diversityRegCov S γ l₁).PosDef)
    (hα : α ≠ 0) (hz : α + l₂ • allOnes ι ≠ 0) {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2)
    (hxy : Real.cos ψ ≤
      ⟪(CFC.sqrt (diversityRegCov S γ l₁)⁻¹).toEuclideanLin α,
          (CFC.sqrt (diversityRegCov S γ l₁)⁻¹).toEuclideanLin (α + l₂ • allOnes ι)⟫_ℝ /
        (‖(CFC.sqrt (diversityRegCov S γ l₁)⁻¹).toEuclideanLin α‖ *
          ‖(CFC.sqrt (diversityRegCov S γ l₁)⁻¹).toEuclideanLin (α + l₂ • allOnes ι)‖)) :
    4 * hreg.isHermitian.tiltedCondNumber ψ / (hreg.isHermitian.tiltedCondNumber ψ + 1) ^ 2 ≤
      alphaCos α (diversityOptPortfolio S α γ l₁ l₂) ^ 2 :=
  diversityOptPortfolio_def S α γ l₁ l₂ ▸
    alphaCos_sq_inv_ge_tiltedCondNumber hreg hα hz hψ0 hψ1 hxy

/-- Summing `0 ≤ (γ • S 1⃗ - l₁ • 1⃗) i` yields `l₁ ≤ (γ / card ι) * ⟪1⃗, S 1⃗⟫_ℝ`. -/
theorem diversity_entrywise_nonneg_imp_le [Nonempty ι] {S : Matrix ι ι ℝ} {γ l₁ : ℝ}
    (hnonneg : ∀ i : ι, 0 ≤ (γ • S.toEuclideanLin (allOnes ι) - l₁ • allOnes ι) i) :
    l₁ ≤ (γ / (Fintype.card ι : ℝ)) * ⟪allOnes ι, S.toEuclideanLin (allOnes ι)⟫_ℝ := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hnonneg i
  rw [← inner_allOnes_left, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_allOnes_self] at hsum
  rw [div_mul_eq_mul_div, le_div_iff₀ hcard]; linarith

end ConstrainedExtensions

/-! ### Concrete `Fin 2` Errata Counterexamples and Joint Non-Vacuity Benchmark -/

private lemma fin2_ne_zero {a b : ℝ} (ha : a ≠ 0) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
  fun h ↦ ha (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
private lemma not_collinear_three_one :
    ¬ ∃ c : ℝ, (WithLp.toLp 2 ![(3 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) =
      c • allOnes (Fin 2) := by
  rintro ⟨c, hc⟩
  have h0 : (3 : ℝ) = c := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  have h1 : (1 : ℝ) = c := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  linarith
private lemma invQuadBC_one_fin2 (a b : ℝ) :
    invQuadB (1 : Matrix (Fin 2) (Fin 2) ℝ) (WithLp.toLp 2 ![a, b]) = a + b ∧
      invQuadC (1 : Matrix (Fin 2) (Fin 2) ℝ) (WithLp.toLp 2 ![a, b]) = a ^ 2 + b ^ 2 := by
  rw [invQuadB_one, inner_allOnes_right, invQuadC_one, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma portReturn_fin2 (a b c d : ℝ) :
    portReturn (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![c, d]) =
      a * c + b * d := by rw [portReturn_def, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Counterexample on `Fin 2` for uncoupled `optPortfolioV` suboptimality and `σ_α² / σ_0²`. -/
theorem erratum_optPortfolioV_uncoupled_suboptimal :
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
    let θ_alt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    I₂.PosDef ∧ (¬ ∃ c : ℝ, α = c • allOnes (Fin 2)) ∧
      portVariance I₂ (optPortfolioV I₂ α 1) ≤ (1 : ℝ) ^ 2 ∧
      portGearing (optPortfolioV I₂ α 1) = 1 ∧ portVariance I₂ θ_alt ≤ (1 : ℝ) ^ 2 ∧
      portGearing θ_alt = 1 ∧ portReturn α (optPortfolioV I₂ α 1) < portReturn α θ_alt ∧
      portVariance I₂ (optimalRiskyPortfolio I₂ α) / portVariance I₂ (gmvPortfolio I₂) ≠
        invQuadB I₂ α / invQuadA I₂ := by
  intro I₂ α θ_alt; obtain ⟨hB, hC⟩ := invQuadBC_one_fin2 3 1
  refine ⟨Matrix.PosDef.one, not_collinear_three_one, ?_,
    portGearing_optPortfolioV Matrix.isHermitian_one (by dsimp [I₂, α]; linarith) 1,
    by dsimp [I₂, θ_alt]; rw [portVariance_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
       norm_num,
    by rw [portGearing_eq_sum, Fin.sum_univ_two]; norm_num [θ_alt], ?_, ?_⟩
  · dsimp [I₂, α]; rw [optPortfolioV_def, portVariance_smul,
      portVariance_optimalRiskyPortfolio Matrix.PosDef.one, hB, hC]; norm_num
  · dsimp [I₂, α, θ_alt]; rw [optPortfolioV_def, portReturn_smul_right,
      portReturn_optimalRiskyPortfolio, hB, hC, portReturn_fin2]; norm_num
  · dsimp [I₂, α]; rw [(portVariance_optimalRisky_div_gmv Matrix.PosDef.one _).1, invQuadA_one,
      hB, hC]; norm_num

/-- Counterexample on `Fin 2` refuting `portStdDev / portReturn` scaling in `optPortfolioVIII`. -/
theorem erratum_eq_risky5_exponent_counterexample :
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 1]
    let θ₈ := optPortfolioVIII I₂ α 1
    I₂.PosDef ∧ α ≠ 0 ∧ 0 < 1 / invQuadB I₂ α ∧
      θ₈ ≠ (portStdDev I₂ θ₈ / portReturn α θ₈) • I₂⁻¹.toEuclideanLin α ∧
      (1 : ℝ) ≠ (portStdDev I₂ θ₈ / portReturn α θ₈) * invQuadB I₂ α := by
  intro I₂ α θ₈; obtain ⟨hB, hC⟩ := invQuadBC_one_fin2 2 1
  have hret : portReturn α θ₈ = 5 / 3 := by
    dsimp [θ₈, I₂, α]; rw [optPortfolioVIII_def, portReturn_smul_right,
      portReturn_optimalRiskyPortfolio, hB, hC]; norm_num
  have hstd : portStdDev I₂ θ₈ = Real.sqrt 5 / 3 := by
    dsimp [θ₈, I₂, α]; rw [optPortfolioVIII_def, portStdDev_smul_of_pos _ (by norm_num),
      portStdDev_def, portVariance_optimalRiskyPortfolio Matrix.PosDef.one, hB, hC]; norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hg_ne : (1 : ℝ) ≠ (portStdDev I₂ θ₈ / portReturn α θ₈) * invQuadB I₂ α := by
    rw [hstd, hret]; dsimp [I₂, α]; rw [hB]; intro heq
    have hsq : Real.sqrt 5 ^ 2 = (5 / 3 : ℝ) ^ 2 := by rw [show Real.sqrt 5 = 5 / 3 by linarith]
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  refine ⟨Matrix.PosDef.one, fin2_ne_zero (by norm_num), by dsimp [I₂, α]; rw [hB]; norm_num,
    fun hθ_eq ↦ hg_ne ?_, hg_ne⟩
  have hgear := congrArg portGearing hθ_eq
  rwa [portGearing_optPortfolioVIII Matrix.isHermitian_one (by dsimp [I₂, α]; linarith) 1,
    portGearing_smul, portGearing_inv_toEuclideanLin Matrix.isHermitian_one] at hgear

/-- Counterexample on `Fin 2` showing `optPortfolioVIII` is suboptimal when `invQuadB < 0`. -/
theorem erratum_optPortfolioVIII_neg_B_suboptimal :
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -3]
    let θ_alt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), -1]
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧ invQuadB (1 : Matrix (Fin 2) (Fin 2) ℝ) α < 0 ∧
      portGearing (optPortfolioVIII 1 α 1) = 1 ∧ portGearing θ_alt = 1 ∧
      sharpeRatio 1 α (optPortfolioVIII 1 α 1) < 0 ∧ 0 < sharpeRatio 1 α θ_alt := by
  intro α θ_alt; obtain ⟨hB, hC⟩ := invQuadBC_one_fin2 1 (-3)
  have hgear8 := portGearing_optPortfolioVIII Matrix.isHermitian_one (by dsimp [α]; linarith) 1
  have hgearAlt : portGearing θ_alt = 1 := by
    rw [portGearing_eq_sum, Fin.sum_univ_two]; norm_num [θ_alt]
  have hstd_pos {v : EuclideanSpace ℝ (Fin 2)} (hg : portGearing v = 1) : 0 < portStdDev 1 v :=
    portStdDev_pos Matrix.PosDef.one fun h0 ↦ by rw [h0, portGearing_zero] at hg; norm_num at hg
  have hret8 : portReturn α (optPortfolioVIII 1 α 1) = -5 := by
    dsimp [α]; rw [optPortfolioVIII_def, portReturn_smul_right, portReturn_optimalRiskyPortfolio,
      hB, hC]; norm_num
  have hretAlt : portReturn α θ_alt = 5 := by dsimp [α, θ_alt]; rw [portReturn_fin2]; norm_num
  exact ⟨Matrix.PosDef.one, by dsimp [α]; linarith, hgear8, hgearAlt,
    sharpeRatio_def 1 α _ ▸ hret8 ▸ div_neg_of_neg_of_pos (by norm_num) (hstd_pos hgear8),
    sharpeRatio_def 1 α _ ▸ hretAlt ▸ div_pos (by norm_num) (hstd_pos hgearAlt)⟩

/-- Counterexample on `Fin 2` refuting `l₂ = portReturn - γ⁻¹ * portVariance - l₁ * ‖θ*‖ ^ 2`. -/
theorem erratum_appG_L1097_counterexample :
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
    let θ_opt := diversityOptPortfolio (1 : Matrix (Fin 2) (Fin 2) ℝ) α 2 1 (1 / 2)
    (diversityRegCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 1).PosDef ∧ portGearing θ_opt = 1 ∧
      ‖θ_opt‖ ^ 2 = (18 / 13 : ℝ)⁻¹ ∧
      (1 / 2 : ℝ) ≠ portReturn α θ_opt - (2 : ℝ)⁻¹ * portVariance 1 θ_opt - 1 * ‖θ_opt‖ ^ 2 := by
  intro α θ_opt; have hreg : (diversityRegCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 1).PosDef :=
    diversityRegCov_posDef Matrix.PosDef.one.posSemidef (by norm_num) (by norm_num)
  obtain ⟨hlin, _⟩ := kkt_stationarity_diversityOptPortfolio hreg (α := α) (l₂ := 1 / 2)
  change (diversityRegCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 1).toEuclideanLin θ_opt =
    α + (1 / 2 : ℝ) • allOnes (Fin 2) at hlin
  rw [toEuclideanLin_diversityRegCov, toEuclideanLin_one_apply, ← add_smul] at hlin
  have hθ : θ_opt = WithLp.toLp 2 ![(5 / 6 : ℝ), 1 / 6] := by
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hlin
    fin_cases i <;> simp [α] at hi ⊢ <;> linarith
  have hnorm : ‖θ_opt‖ ^ 2 = (18 / 13 : ℝ)⁻¹ := by
    rw [hθ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  exact ⟨hreg, by rw [hθ, portGearing_eq_sum, Fin.sum_univ_two]; norm_num, hnorm, by
    rw [portVariance_one, hnorm, hθ]; dsimp [α]; rw [portReturn_fin2]; norm_num⟩

/-- Counterexamples on `Fin 2` showing `0 ≤ (γ • S 1⃗ - l₁ • 1⃗) i` fails at `2`, holds at `0`. -/
theorem erratum_appG_eq_C3_2_counterexample :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1; let γ : ℝ := 1
    ((2 : ℝ) ≥ (γ / 2) * ⟪allOnes (Fin 2), S.toEuclideanLin (allOnes (Fin 2))⟫_ℝ ∧
      ¬ ∀ i : Fin 2, 0 ≤ (γ • S.toEuclideanLin (allOnes (Fin 2)) - (2 : ℝ) • allOnes (Fin 2)) i) ∧
    ((∀ i : Fin 2, 0 ≤ (γ • S.toEuclideanLin (allOnes (Fin 2)) - (0 : ℝ) • allOnes (Fin 2)) i) ∧
      (0 : ℝ) < (γ / 2) * ⟪allOnes (Fin 2), S.toEuclideanLin (allOnes (Fin 2))⟫_ℝ) := by
  intro S γ; have hS : S = 1 := rfl; have hS1 := toEuclideanLin_one_apply (allOnes (Fin 2))
  have hinner : ⟪allOnes (Fin 2), S.toEuclideanLin (allOnes (Fin 2))⟫_ℝ = 2 := by
    rw [hS, hS1, inner_allOnes_self]; norm_num
  refine ⟨⟨by rw [hinner]; norm_num [γ], fun hall ↦ ?_⟩,
    ⟨fun i ↦ by rw [hS, hS1]; simp [γ], by rw [hinner]; norm_num [γ]⟩⟩
  have h0 := hall 0; rw [hS, hS1] at h0; simp [γ] at h0

/-- Joint non-vacuity witness on a two-asset market with `S = diagonal ![4, 1]`, `α = ![3, 1]`. -/
theorem intended_domain_joint_nonvacuity :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(4 : ℝ), 1]
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
    let g₀ : ℝ := 1; let γ : ℝ := 2; let α₀ : ℝ := 5 / 2; let k : ℝ := 1 / 4
    (∃ hS : S.PosDef, hS.isHermitian.spectralCondNumber = 4 ∧
        hS.isHermitian.minimaxDegeneracy = 4 / 5) ∧
      (α ≠ 0 ∧ (¬ ∃ c : ℝ, α = c • allOnes (Fin 2)) ∧
        0 < invQuadA S ∧ 0 < invQuadB S α ∧ 0 < invQuadC S α ∧ 0 < invQuadD S α) ∧
      (portGearing (gmvPortfolio S) = 1 ∧ portGearing (optimalRiskyPortfolio S α) = 1) ∧
      (portGearing (optPortfolioVI S α g₀ α₀) = g₀ ∧
        portReturn α (optPortfolioVI S α g₀ α₀) = α₀ ∧ g₀ * (invQuadB S α / invQuadA S) < α₀) ∧
      (portGearing (optPortfolioVII S α γ g₀) = g₀ ∧
        0 < portReturn α (optPortfolioVII S α γ g₀)) ∧
      (0 < alphaCos α (optPortfolioVI S α g₀ α₀) ∧ 0 < alphaCos α (optPortfolioVII S α γ g₀)) ∧
      ((shrunkCov S (1 / 2)).PosDef ∧ 0 < robustReturn α (optimalRiskyPortfolio S α) k) := by
  intro S α g₀ γ α₀ k
  obtain ⟨hS, _, _, hcond, hdeg, _⟩ := Matrix.bauerHouseholder_diagonal_four_one_witness
  change S.PosDef at hS; have hα : α ≠ 0 := fin2_ne_zero (by norm_num)
  have hSinv : S⁻¹ = Matrix.diagonal ![(1 / 4 : ℝ), 1] :=
    Matrix.inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [S])
  have hdiag (u v : EuclideanSpace ℝ (Fin 2)) :
      ⟪u, (Matrix.diagonal ![(1 / 4 : ℝ), 1]).toEuclideanLin v⟫_ℝ =
        4⁻¹ * v 0 * u 0 + v 1 * u 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hA : invQuadA S = 5 / 4 := by rw [invQuadA_def, hSinv, hdiag]; norm_num
  have hB : invQuadB S α = 7 / 4 := by rw [invQuadB_def, hSinv, hdiag]; norm_num [α]
  have hC : invQuadC S α = 13 / 4 := by rw [invQuadC_def, hSinv, hdiag]; norm_num [α]
  have hD : invQuadD S α = 1 := by rw [invQuadD_def, hA, hB, hC]; norm_num
  have hretVI := portReturn_optPortfolioVI S (by linarith) g₀ α₀
  have hretVII : portReturn α (optPortfolioVII S α γ g₀) = 9 / 5 := by
    rw [optPortfolioVII_def, portReturn_add_right, portReturn_smul_right, portReturn_smul_right,
      portReturn_gmvPortfolio, portReturn_def, ← invQuadC_def, hA, hB, hC]; norm_num [γ, g₀]
  have hcos_pos {θ : EuclideanSpace ℝ (Fin 2)} (hret : 0 < portReturn α θ) : 0 < alphaCos α θ :=
    alphaCos_eq α _ ▸ div_pos hret (mul_pos (norm_pos_iff.mpr hα)
      (norm_pos_iff.mpr (by rintro rfl; rw [portReturn_zero_right] at hret; linarith)))
  have hgearORP := portGearing_optimalRiskyPortfolio hS.isHermitian (by linarith)
  have horp_ne : optimalRiskyPortfolio S α ≠ 0 := fun h0 ↦ by
    rw [h0, portGearing_zero] at hgearORP; norm_num at hgearORP
  have hcosORP : 4 / 5 ≤ alphaCos α (optimalRiskyPortfolio S α) := by
    rw [← hdeg, optimalRiskyPortfolio_def, alphaCos_smul_right_of_pos α _ (by rw [hB]; norm_num),
      alphaCos_def, alphaAngle_def]
    exact hS.minimaxDegeneracy_le_cos_angle_toEuclideanLin_inv hα
  exact ⟨⟨hS, hcond, hdeg⟩,
    ⟨hα, not_collinear_three_one, by linarith, by linarith, by linarith, by linarith⟩,
    ⟨portGearing_gmvPortfolio hS, hgearORP⟩, ⟨portGearing_optPortfolioVI hS.isHermitian
      (by linarith) g₀ α₀, hretVI, by rw [hA, hB]; norm_num [g₀, α₀]⟩,
    ⟨portGearing_optPortfolioVII hS α γ g₀, by linarith⟩,
    ⟨hcos_pos (by rw [hretVI]; norm_num [α₀]), hcos_pos (by linarith)⟩,
    ⟨shrunkCov_posDef hS (by norm_num) (by norm_num),
      robustReturn_eq_norm_mul_sub α _ k ▸ mul_pos (mul_pos (norm_pos_iff.mpr horp_ne)
        (norm_pos_iff.mpr hα)) (by dsimp [k]; linarith)⟩⟩

end Papers.arxiv_2107_06194
