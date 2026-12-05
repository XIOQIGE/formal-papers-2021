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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.Extr

/-!
# Gearing-Constrained Optimal Portfolios and Bauer–Householder Angle Bounds

Formalizes Bauer–Householder quadratic-ratio and inverse-image `α`-angle bounds, signed extremal
eigenvector attainment, global optimality and strict uniqueness of geared GMV, minimum-variance
(`optPortfolioVI`), and mean-variance (`optPortfolioVII`) portfolios, two-fund separation,
relative-alpha and two-angle decompositions, and equilibrium views (`arXiv:2107.06194v5`, plus
the v1 Section 3.5 equilibrium split).

## Main declarations
* `bauer_householder_quadratic_ratio_ge`, `tiltedCondNumber_ge_and_bound_le`,
  `alphaCos_inv_eq_whitened_ratio`, `alphaCos_sq_inv_ge_tiltedCondNumber`,
  `alphaCos_inv_ge_sqrt_tiltedCondNumber`, `alphaAngle_inv_lt_pi_div_two`,
  `alphaCos_optPortfolioVI_ge`, `alphaCos_optPortfolioVII_ge`, `constrained_alphaCos_attainment`.
* `portVariance_smul_gmvPortfolio`, `isMinOn_half_portVariance_gmvPortfolio`,
  `half_portVariance_gmvPortfolio_strict_min`, `lagrangeMultipliers_optPortfolioVI_unique`,
  `optPortfolioVI_eq_lagrange_lincomb`, `kkt_stationarity_optPortfolioVI`,
  `isMinOn_optPortfolioVI_eq`, `optPortfolioVI_eq_strict_min`, `isMinOn_optPortfolioVI_le`,
  `optPortfolioVI_le_strict_min`, `optPortfolioVI_eq_gmv_sub_cashNeutral`,
  `portVariance_optPortfolioVI_eq_lagrange`, `portVariance_optPortfolioVI_eq`,
  `portVariance_optPortfolioVI_eq_completed_sq`, `hasDerivAt_portVariance_optPortfolioVI`,
  `deriv_portVariance_optPortfolioVI_eq_zero_iff`, `gearingVecZ_at_gmv_return`,
  `optPortfolioVI_at_gmv_return`, `optPortfolioVI_one_eq_twoFund_affine`,
  `twoFund_frontier_spanning`.
* `kkt_stationarity_optPortfolioVII`, `isMaxOn_optPortfolioVII`, `optPortfolioVII_strict_max`,
  `optPortfolioVII_eq_optPortfolioVI_portReturn`, `optPortfolioVII_eq_gmv_add_relAlpha`,
  `portGearing_inv_relAlpha_gmvPortfolio`, `tendsto_optPortfolioVII_atTop`,
  `optPortfolioVII_ne_smul_inv_gearingVecW_fin2`, `portReturn_gmv_optimalRisky_comb`,
  `alphaCos_gmv_optimalRisky_comb`, `levelSet_deriv_two_angle`, `portGearing_tactical_leg`,
  `equilibriumPortfolio_implied_views`, `optPortfolioVII_strategic_tactical_split`,
  `cml_tangent_optPortfolioVI`, `erratum_eq_24_multiplier_counterexample`,
  `erratum_L432_omega_sign_counterexample`.

## Source correspondence
* `LDTG-RPC-007-arxiv.tex` (`arXiv:2107.06194v5`), Section 2 (`thm:bah`, `eq:39`, `eq:37`,
  `eq:bahangle`) and Appendix C (`eq:G3`, `eq:G4`).
* `LDTG-RPC-007-arxiv.tex`, Section 3 (`ssec:minriskgearing`, `eq:portvar`,
  `ssec:meanvariancegearing`,
  `tab:linearcons` VI–VII, `eq:varphi01`, `eq:fvarphi1`), Section 5.1 (`fig:efffront`),
  Appendices D (`app:2fund`), F (`app:gearing`), and G (`app:mvgearing`), plus `eq:pi` from
  `arXiv:2107.06194v1` Section 3.5.

## Formalization notes
* `eq:bahangle` (L352): replaces the unwhitened printed condition `ψ < φ` with Theorem 2's
  whitened-angle guard `cos ψ ≤ ⟪S⁻¹/² α, S⁻¹/² z⟫ / (‖S⁻¹/² α‖ ‖S⁻¹/² z‖)`.
* `isMinOn_optPortfolioVI_le`: includes the sharp return-floor guard `g₀ B / A ≤ α₀` so the
  return constraint binds above the geared GMV return.
* `eq:gearingw` (L558) prints an extraneous `1 / γ` outside `S⁻¹ w` although `1 / γ` is already
  inside `w`; `θ*_7 = S⁻¹ w` (`optPortfolioVII_eq_inv_gearingVecW`, counterexample in
  `optPortfolioVII_ne_smul_inv_gearingVecW_fin2`).
* Appendix F (L1238) repeats `α_p A - g_0 B` for `λ₂`, corrected to `(g_0 C - α_p B) / D`
  (`lagrangeMultipliers_optPortfolioVI_unique`, `erratum_eq_24_multiplier_counterexample`).
* L488 writes `ω = (B / D)(g_0 B - α_p A)` instead of `(B / D)(α_p A - g_0 B)` (`optWeightOmega`,
  `optPortfolioVI_eq_gmv_optimalRisky`, `erratum_L432_omega_sign_counterexample`).
-/

public section

namespace Papers.arxiv_2107_06194

open scoped InnerProductSpace Matrix MatrixOrder

section ConstrainedPortfolios
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ ι) : ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hM x y, real_inner_comm]

private lemma toEuclideanLin_mul_inv {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (x : EuclideanSpace ℝ ι) : M.toEuclideanLin (M⁻¹.toEuclideanLin x) = x := by
  apply WithLp.ofLp_injective 2; change M *ᵥ (M⁻¹ *ᵥ x.ofLp) = x.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.one_mulVec]

private lemma toEuclideanLin_inv_mul {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (x : EuclideanSpace ℝ ι) : M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
  apply WithLp.ofLp_injective 2; change M⁻¹ *ᵥ (M *ᵥ x.ofLp) = x.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.one_mulVec]

private lemma portVariance_add_sub {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (θ₀ θ : EuclideanSpace ℝ ι) : portVariance S θ =
      portVariance S θ₀ + 2 * ⟪θ - θ₀, S.toEuclideanLin θ₀⟫_ℝ + portVariance S (θ - θ₀) := by
  conv_lhs => rw [(add_sub_cancel θ₀ θ).symm]
  rw [portVariance_def, portVariance_def, portVariance_def, map_add, inner_add_left,
    inner_add_right, inner_add_right, inner_toEuclideanLin_symm hS θ₀ (θ - θ₀)]; ring

/-! ### Bauer–Householder Inequality and Constrained `α`-Weight Angle Bounds -/

/-- Bauer–Householder reciprocal-sum lower bound on `⟪p, q⟫_ℝ ^ 2 / (⟪p, T p⟫_ℝ * ⟪q, T⁻¹ q⟫_ℝ)`
for nonzero `p, q` with angle cosine at least `cos ψ` (`0 ≤ ψ < π / 2`). -/
theorem bauer_householder_quadratic_ratio_ge [Nonempty ι] {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {p q : EuclideanSpace ℝ ι} (hp : p ≠ 0) (hq : q ≠ 0) {ψ : ℝ} (hψ0 : 0 ≤ ψ)
    (hψ1 : ψ < Real.pi / 2) (hcos : Real.cos ψ ≤ ⟪p, q⟫_ℝ / (‖p‖ * ‖q‖)) :
    4 / (hT.isHermitian.tiltedCondNumber ψ + 2 + (hT.isHermitian.tiltedCondNumber ψ)⁻¹) ≤
      ⟪p, q⟫_ℝ ^ 2 / (⟪p, T.toEuclideanLin p⟫_ℝ * ⟪q, T⁻¹.toEuclideanLin q⟫_ℝ) :=
  hT.bauer_householder_inv_sum_inequality hp hq hψ0 hψ1 hcos

/-- On `[0, π / 2)`, `tiltedCondNumber ψ` exceeds `spectralCondNumber` and weakens Kantorovich. -/
theorem tiltedCondNumber_ge_and_bound_le [Nonempty ι] {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) :
    hT.isHermitian.spectralCondNumber ≤ hT.isHermitian.tiltedCondNumber ψ ∧
      4 * hT.isHermitian.tiltedCondNumber ψ / (hT.isHermitian.tiltedCondNumber ψ + 1) ^ 2 ≤
        4 * hT.isHermitian.spectralCondNumber / (hT.isHermitian.spectralCondNumber + 1) ^ 2 :=
  ⟨hT.spectralCondNumber_le_tiltedCondNumber hψ0 hψ1,
    hT.sq_minimaxDegeneracy_eq_spectralCondNumber ▸
      hT.tiltedCondNumber_bound_le_sq_minimaxDegeneracy hψ0 hψ1⟩

/-- Whitened ratio `alphaCos α (S⁻¹ z) = ⟪x, y⟫_ℝ / (√(portVariance S x) * √(invQuadC S y))`. -/
theorem alphaCos_inv_eq_whitened_ratio {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α z : EuclideanSpace ℝ ι) :
    let x := (CFC.sqrt S⁻¹).toEuclideanLin α; let y := (CFC.sqrt S⁻¹).toEuclideanLin z
    alphaCos α (S⁻¹.toEuclideanLin z) =
      ⟪x, y⟫_ℝ / (Real.sqrt (portVariance S x) * Real.sqrt (invQuadC S y)) := by
  intro x y; have hx : 0 ≤ portVariance S x := portVariance_nonneg hS.posSemidef x
  rw [alphaCos_def, alphaAngle_def, hS.cos_angle_toEuclideanLin_inv_pair_eq_sqrt_ratio α z,
    ← portVariance_def, ← invQuadC_def]; dsimp only [x, y] at hx ⊢; rw [Real.sqrt_mul hx]

/-- Squared `α`-weight cosine lower bound `4 κ_ψ / (κ_ψ + 1) ^ 2 ≤ alphaCos α (S⁻¹ z) ^ 2`. -/
theorem alphaCos_sq_inv_ge_tiltedCondNumber [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α z : EuclideanSpace ℝ ι} (hα : α ≠ 0) (hz : z ≠ 0) {ψ : ℝ} (hψ0 : 0 ≤ ψ)
    (hψ1 : ψ < Real.pi / 2) (hxy : Real.cos ψ ≤
      ⟪(CFC.sqrt S⁻¹).toEuclideanLin α, (CFC.sqrt S⁻¹).toEuclideanLin z⟫_ℝ /
        (‖(CFC.sqrt S⁻¹).toEuclideanLin α‖ * ‖(CFC.sqrt S⁻¹).toEuclideanLin z‖)) :
    4 * hS.isHermitian.tiltedCondNumber ψ / (hS.isHermitian.tiltedCondNumber ψ + 1) ^ 2 ≤
      alphaCos α (S⁻¹.toEuclideanLin z) ^ 2 := by
  rw [alphaCos_def, alphaAngle_def]
  exact hS.cos_sq_angle_toEuclideanLin_inv_of_cos_le hα hz hψ0 hψ1 hxy

/-- Constrained `α`-weight cosine lower bound `√(4 κ_ψ / (κ_ψ + 1) ^ 2) ≤ alphaCos α (S⁻¹ z)`. -/
theorem alphaCos_inv_ge_sqrt_tiltedCondNumber [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α z : EuclideanSpace ℝ ι} (hα : α ≠ 0) (hz : z ≠ 0) {ψ : ℝ} (hψ0 : 0 ≤ ψ)
    (hψ1 : ψ < Real.pi / 2) (hxy : Real.cos ψ ≤
      ⟪(CFC.sqrt S⁻¹).toEuclideanLin α, (CFC.sqrt S⁻¹).toEuclideanLin z⟫_ℝ /
        (‖(CFC.sqrt S⁻¹).toEuclideanLin α‖ * ‖(CFC.sqrt S⁻¹).toEuclideanLin z‖)) :
    Real.sqrt (4 * hS.isHermitian.tiltedCondNumber ψ /
        (hS.isHermitian.tiltedCondNumber ψ + 1) ^ 2) ≤ alphaCos α (S⁻¹.toEuclideanLin z) := by
  rw [alphaCos_def, alphaAngle_def]
  exact hS.cos_angle_toEuclideanLin_inv_ge_of_cos_le hα hz hψ0 hψ1 hxy

/-- Under the whitened acute-angle condition `0 ≤ ψ < π / 2`, `alphaAngle α (S⁻¹ z) < π / 2`. -/
theorem alphaAngle_inv_lt_pi_div_two [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α z : EuclideanSpace ℝ ι} (hα : α ≠ 0) (hz : z ≠ 0) {ψ : ℝ} (hψ0 : 0 ≤ ψ)
    (hψ1 : ψ < Real.pi / 2) (hxy : Real.cos ψ ≤
      ⟪(CFC.sqrt S⁻¹).toEuclideanLin α, (CFC.sqrt S⁻¹).toEuclideanLin z⟫_ℝ /
        (‖(CFC.sqrt S⁻¹).toEuclideanLin α‖ * ‖(CFC.sqrt S⁻¹).toEuclideanLin z‖)) :
    alphaAngle α (S⁻¹.toEuclideanLin z) < Real.pi / 2 := by
  have hκ : 0 < hS.isHermitian.tiltedCondNumber ψ := hS.tiltedCondNumber_pos hψ0 hψ1
  have hpos : 0 < Real.sqrt (4 * hS.isHermitian.tiltedCondNumber ψ /
      (hS.isHermitian.tiltedCondNumber ψ + 1) ^ 2) :=
    Real.sqrt_pos.mpr (div_pos (by linarith) (sq_pos_of_pos (by linarith)))
  have hcos : 0 < Real.cos (alphaAngle α (S⁻¹.toEuclideanLin z)) :=
    hpos.trans_le (alphaCos_def α _ ▸ alphaCos_inv_ge_sqrt_tiltedCondNumber hS hα hz hψ0 hψ1 hxy)
  by_contra hge; push Not at hge
  have hle := Real.antitoneOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨alphaAngle_nonneg _ _, alphaAngle_le_pi _ _⟩ hge
  rw [Real.cos_pi_div_two] at hle; linarith

/-- Constrained `α`-angle cosine bound and acuteness specialized to `optPortfolioVI`. -/
theorem alphaCos_optPortfolioVI_ge [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {g₀ α_p : ℝ} (hz : gearingVecZ S α g₀ α_p ≠ 0)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) (hxy : Real.cos ψ ≤
      ⟪(CFC.sqrt S⁻¹).toEuclideanLin α,
          (CFC.sqrt S⁻¹).toEuclideanLin (gearingVecZ S α g₀ α_p)⟫_ℝ /
        (‖(CFC.sqrt S⁻¹).toEuclideanLin α‖ *
          ‖(CFC.sqrt S⁻¹).toEuclideanLin (gearingVecZ S α g₀ α_p)‖)) :
    Real.sqrt (4 * hS.isHermitian.tiltedCondNumber ψ /
        (hS.isHermitian.tiltedCondNumber ψ + 1) ^ 2) ≤ alphaCos α (optPortfolioVI S α g₀ α_p) ∧
      alphaAngle α (optPortfolioVI S α g₀ α_p) < Real.pi / 2 := by
  rw [optPortfolioVI_def]; exact ⟨alphaCos_inv_ge_sqrt_tiltedCondNumber hS hα hz hψ0 hψ1 hxy,
    alphaAngle_inv_lt_pi_div_two hS hα hz hψ0 hψ1 hxy⟩

/-- Constrained `α`-angle cosine bound and acuteness specialized to `optPortfolioVII S α γ g₀`. -/
theorem alphaCos_optPortfolioVII_ge [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hα : α ≠ 0) {γ g₀ : ℝ} (hw : gearingVecW S α γ g₀ ≠ 0)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) (hxy : Real.cos ψ ≤
      ⟪(CFC.sqrt S⁻¹).toEuclideanLin α,
          (CFC.sqrt S⁻¹).toEuclideanLin (gearingVecW S α γ g₀)⟫_ℝ /
        (‖(CFC.sqrt S⁻¹).toEuclideanLin α‖ *
          ‖(CFC.sqrt S⁻¹).toEuclideanLin (gearingVecW S α γ g₀)‖)) :
    Real.sqrt (4 * hS.isHermitian.tiltedCondNumber ψ /
        (hS.isHermitian.tiltedCondNumber ψ + 1) ^ 2) ≤ alphaCos α (optPortfolioVII S α γ g₀) ∧
      alphaAngle α (optPortfolioVII S α γ g₀) < Real.pi / 2 := by
  rw [optPortfolioVII_eq_inv_gearingVecW]
  exact ⟨alphaCos_inv_ge_sqrt_tiltedCondNumber hS hα hw hψ0 hψ1 hxy,
    alphaAngle_inv_lt_pi_div_two hS hα hw hψ0 hψ1 hxy⟩

/-- Exact attainment of the Bauer–Householder constrained `α`-angle lower bound on signed
extremal orthonormal eigenvectors `(q₁, qₙ)` with `s₁ ^ 2 = 1` and `sₙ ^ 2 = 1`. -/
theorem constrained_alphaCos_attainment [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {q₁ qₙ : EuclideanSpace ℝ ι} (hq₁ : ‖q₁‖ = 1) (hqₙ : ‖qₙ‖ = 1) (horth : ⟪q₁, qₙ⟫_ℝ = 0)
    (heig₁ : S.toEuclideanLin q₁ = hS.isHermitian.maxEigenvalue • q₁)
    (heigₙ : S.toEuclideanLin qₙ = hS.isHermitian.minEigenvalue • qₙ)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ < Real.pi / 2) {s₁ sₙ : ℝ} (hs₁ : s₁ ^ 2 = 1)
    (hsₙ : sₙ ^ 2 = 1) :
    let η := (1 + Real.sin ψ) / (1 - Real.sin ψ)
    let α := (s₁ * Real.sqrt (η * hS.isHermitian.maxEigenvalue)) • q₁ +
      (sₙ * Real.sqrt hS.isHermitian.minEigenvalue) • qₙ
    let z := (s₁ * Real.sqrt (hS.isHermitian.maxEigenvalue / η)) • q₁ +
      (sₙ * Real.sqrt hS.isHermitian.minEigenvalue) • qₙ
    α ≠ 0 ∧ z ≠ 0 ∧
      S⁻¹.toEuclideanLin z = (s₁ / Real.sqrt (η * hS.isHermitian.maxEigenvalue)) • q₁ +
        (sₙ / Real.sqrt hS.isHermitian.minEigenvalue) • qₙ ∧
      ⟪(CFC.sqrt S⁻¹).toEuclideanLin α, (CFC.sqrt S⁻¹).toEuclideanLin z⟫_ℝ /
          (‖(CFC.sqrt S⁻¹).toEuclideanLin α‖ * ‖(CFC.sqrt S⁻¹).toEuclideanLin z‖) = Real.cos ψ ∧
      alphaCos α (S⁻¹.toEuclideanLin z) =
        2 * Real.sqrt (hS.isHermitian.tiltedCondNumber ψ) /
          (hS.isHermitian.tiltedCondNumber ψ + 1) := by
  intro η α z
  have hq₁' : ‖s₁ • q₁‖ = 1 := by rcases sq_eq_one_iff.mp hs₁ with rfl | rfl <;> simp [hq₁]
  have hqₙ' : ‖sₙ • qₙ‖ = 1 := by rcases sq_eq_one_iff.mp hsₙ with rfl | rfl <;> simp [hqₙ]
  have horth' : ⟪s₁ • q₁, sₙ • qₙ⟫_ℝ = 0 := by simp [inner_smul_left, inner_smul_right, horth]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS.bauer_householder_angle_attainment hq₁' hqₙ' horth'
    (by rw [map_smul, heig₁, smul_comm]) (by rw [map_smul, heigₙ, smul_comm]) hψ0 hψ1
  simp only [smul_smul, mul_comm _ s₁, mul_comm _ sₙ, ← div_eq_mul_inv] at h1 h2 h3 h4 h5
  rw [InnerProductGeometry.cos_angle] at h4; rw [← alphaAngle_def, ← alphaCos_def] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Geared GMV, Gearing-Constrained Minimum Variance, and Two-Fund Separation -/

private lemma portVariance_sub_gmvPortfolio [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (g₀ : ℝ) (θ : EuclideanSpace ℝ ι) : portVariance S θ =
      portVariance S (g₀ • gmvPortfolio S) + 2 * (g₀ / invQuadA S) * (portGearing θ - g₀) +
        portVariance S (θ - g₀ • gmvPortfolio S) := by
  have hSgmv : S.toEuclideanLin (g₀ • gmvPortfolio S) = (g₀ / invQuadA S) • allOnes ι := by
    rw [gmvPortfolio_def, smul_smul, map_smul, toEuclideanLin_mul_inv hS.isUnit, div_eq_mul_inv]
  rw [portVariance_add_sub hS.isHermitian (g₀ • gmvPortfolio S) θ, hSgmv, inner_smul_right,
    inner_sub_left, real_inner_comm (allOnes ι) θ,
    real_inner_comm (allOnes ι) (g₀ • gmvPortfolio S), ← portGearing_def, ← portGearing_def,
    portGearing_smul, portGearing_gmvPortfolio hS, mul_one, mul_assoc]

/-- Variance of the geared GMV portfolio `g₀ • gmvPortfolio S` equals `g₀ ^ 2 / invQuadA S`. -/
theorem portVariance_smul_gmvPortfolio {S : Matrix ι ι ℝ} (hS : S.PosDef) (g₀ : ℝ) :
    portVariance S (g₀ • gmvPortfolio S) = g₀ ^ 2 / invQuadA S := by
  rw [portVariance_smul, portVariance_gmvPortfolio hS, div_eq_mul_inv]

/-- Strict uniqueness of `g₀ • gmvPortfolio S` among portfolios with gearing `g₀`. -/
theorem half_portVariance_gmvPortfolio_strict_min [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {g₀ : ℝ} {θ : EuclideanSpace ℝ ι} (hgear : portGearing θ = g₀)
    (hne : θ ≠ g₀ • gmvPortfolio S) :
    (1 / 2 : ℝ) * portVariance S (g₀ • gmvPortfolio S) < (1 / 2 : ℝ) * portVariance S θ := by
  have hdecomp := portVariance_sub_gmvPortfolio hS g₀ θ
  rw [hgear, sub_self] at hdecomp; linarith [portVariance_pos hS (sub_ne_zero.mpr hne)]

/-- Global minimum of `(1 / 2) * portVariance S θ` at gearing `g₀` is `g₀ • gmvPortfolio S`. -/
theorem isMinOn_half_portVariance_gmvPortfolio [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (g₀ : ℝ) : IsMinOn (fun θ ↦ (1 / 2 : ℝ) * portVariance S θ) {θ | portGearing θ = g₀}
      (g₀ • gmvPortfolio S) := by
  rw [isMinOn_iff]; intro θ hgear
  exact (eq_or_ne θ (g₀ • gmvPortfolio S)).elim (fun h ↦ by rw [h])
    fun hne ↦ (half_portVariance_gmvPortfolio_strict_min hS hgear hne).le

/-- Unique solution of the `2 × 2` Lagrange multiplier system when `invQuadD S α ≠ 0`. -/
theorem lagrangeMultipliers_optPortfolioVI_unique {S : Matrix ι ι ℝ} {α : EuclideanSpace ℝ ι}
    (hD : invQuadD S α ≠ 0) (g₀ α_p l₁' l₂' : ℝ) :
    (l₁' * invQuadB S α + l₂' * invQuadA S = g₀ ∧
        l₁' * invQuadC S α + l₂' * invQuadB S α = α_p) ↔
      (l₁' = (α_p * invQuadA S - g₀ * invQuadB S α) / invQuadD S α ∧
        l₂' = (g₀ * invQuadC S α - α_p * invQuadB S α) / invQuadD S α) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(eq_div_iff hD).mpr ?_, (eq_div_iff hD).mpr ?_⟩, ?_⟩
  · rw [invQuadD_def]; linear_combination invQuadA S * h2 - invQuadB S α * h1
  · rw [invQuadD_def]; linear_combination invQuadC S α * h1 - invQuadB S α * h2
  · rintro ⟨rfl, rfl⟩; refine ⟨?_, ?_⟩ <;> { field_simp [hD]; rw [invQuadD_def]; ring }

/-- Lagrange-multiplier expansion of `optPortfolioVI S α g₀ α_p` along `S⁻¹ α` and `S⁻¹ 1⃗`. -/
theorem optPortfolioVI_eq_lagrange_lincomb (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι)
    (g₀ α_p : ℝ) : optPortfolioVI S α g₀ α_p =
      ((α_p * invQuadA S - g₀ * invQuadB S α) / invQuadD S α) • S⁻¹.toEuclideanLin α +
        ((g₀ * invQuadC S α - α_p * invQuadB S α) / invQuadD S α) •
          S⁻¹.toEuclideanLin (allOnes ι) := by
  rw [optPortfolioVI_def, gearingVecZ_def, map_add, map_smul, map_smul, add_comm]

/-- First-order KKT stationarity `S θ*_6 - l₁ α - l₂ 1⃗ = 0` for `optPortfolioVI S α g₀ α_p`. -/
theorem kkt_stationarity_optPortfolioVI {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) (g₀ α_p : ℝ) : S.toEuclideanLin (optPortfolioVI S α g₀ α_p) -
      ((α_p * invQuadA S - g₀ * invQuadB S α) / invQuadD S α) • α -
        ((g₀ * invQuadC S α - α_p * invQuadB S α) / invQuadD S α) • allOnes ι = 0 := by
  rw [optPortfolioVI_def, toEuclideanLin_mul_inv hS.isUnit, gearingVecZ_def]; abel

private lemma portVariance_sub_optPortfolioVI {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hD : invQuadD S α ≠ 0) (g₀ α_p : ℝ) (θ : EuclideanSpace ℝ ι) :
    portVariance S θ = portVariance S (optPortfolioVI S α g₀ α_p) +
        2 * (((α_p * invQuadA S - g₀ * invQuadB S α) / invQuadD S α) * (portReturn α θ - α_p) +
          ((g₀ * invQuadC S α - α_p * invQuadB S α) / invQuadD S α) * (portGearing θ - g₀)) +
        portVariance S (θ - optPortfolioVI S α g₀ α_p) := by
  have hSθ : S.toEuclideanLin (optPortfolioVI S α g₀ α_p) =
      ((α_p * invQuadA S - g₀ * invQuadB S α) / invQuadD S α) • α +
        ((g₀ * invQuadC S α - α_p * invQuadB S α) / invQuadD S α) • allOnes ι := by
    rw [optPortfolioVI_def, toEuclideanLin_mul_inv hS.isUnit, gearingVecZ_def, add_comm]
  rw [portVariance_add_sub hS.isHermitian (optPortfolioVI S α g₀ α_p) θ, hSθ, inner_add_right,
    inner_smul_right, inner_smul_right, inner_sub_left, inner_sub_left, real_inner_comm α θ,
    real_inner_comm α (optPortfolioVI S α g₀ α_p), real_inner_comm (allOnes ι) θ,
    real_inner_comm (allOnes ι) (optPortfolioVI S α g₀ α_p), ← portReturn_def, ← portReturn_def,
    ← portGearing_def, ← portGearing_def, portReturn_optPortfolioVI S hD,
    portGearing_optPortfolioVI hS.isHermitian hD]

/-- Strict uniqueness of `optPortfolioVI` on `{portReturn = α_p ∧ portGearing = g₀}`. -/
theorem optPortfolioVI_eq_strict_min {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hD : invQuadD S α ≠ 0) {g₀ α_p : ℝ} {θ : EuclideanSpace ℝ ι}
    (hret : portReturn α θ = α_p) (hgear : portGearing θ = g₀)
    (hne : θ ≠ optPortfolioVI S α g₀ α_p) : (1 / 2 : ℝ) *
      portVariance S (optPortfolioVI S α g₀ α_p) < (1 / 2 : ℝ) * portVariance S θ := by
  have hdecomp := portVariance_sub_optPortfolioVI hS hD g₀ α_p θ
  rw [hret, hgear, sub_self, sub_self] at hdecomp
  linarith [portVariance_pos hS (sub_ne_zero.mpr hne)]

/-- Global optimality of `optPortfolioVI` on `{portReturn = α_p ∧ portGearing = g₀}`. -/
theorem isMinOn_optPortfolioVI_eq {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ ι}
    (hD : invQuadD S α ≠ 0) (g₀ α_p : ℝ) : IsMinOn (fun θ ↦ (1 / 2 : ℝ) * portVariance S θ)
      {θ | portReturn α θ = α_p ∧ portGearing θ = g₀} (optPortfolioVI S α g₀ α_p) := by
  rw [isMinOn_iff]; rintro θ ⟨hret, hgear⟩
  exact (eq_or_ne θ (optPortfolioVI S α g₀ α_p)).elim (fun h ↦ by rw [h])
    fun hne ↦ (optPortfolioVI_eq_strict_min hS hD hret hgear hne).le

/-- Strict uniqueness of `optPortfolioVI S α g₀ α₀` on `{α₀ ≤ portReturn ∧ portGearing = g₀}`. -/
theorem optPortfolioVI_le_strict_min [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hlin : ¬ ∃ c : ℝ, α = c • allOnes ι) {g₀ α₀ : ℝ}
    (hα₀ : g₀ * (invQuadB S α / invQuadA S) ≤ α₀) {θ : EuclideanSpace ℝ ι}
    (hret : α₀ ≤ portReturn α θ) (hgear : portGearing θ = g₀)
    (hne : θ ≠ optPortfolioVI S α g₀ α₀) : (1 / 2 : ℝ) *
      portVariance S (optPortfolioVI S α g₀ α₀) < (1 / 2 : ℝ) * portVariance S θ := by
  have hD : 0 < invQuadD S α := invQuadD_pos hS hlin
  have hl₁ : 0 ≤ (α₀ * invQuadA S - g₀ * invQuadB S α) / invQuadD S α := div_nonneg
    (sub_nonneg.mpr ((div_le_iff₀ (invQuadA_pos hS)).mp (by rwa [← mul_div_assoc] at hα₀))) hD.le
  have hdecomp := portVariance_sub_optPortfolioVI hS hD.ne' g₀ α₀ θ
  rw [hgear, sub_self, mul_zero, add_zero] at hdecomp
  linarith [mul_nonneg hl₁ (sub_nonneg.mpr hret), portVariance_pos hS (sub_ne_zero.mpr hne)]

/-- Global optimality of `optPortfolioVI S α g₀ α₀` on `{α₀ ≤ portReturn ∧ portGearing = g₀}`. -/
theorem isMinOn_optPortfolioVI_le [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hlin : ¬ ∃ c : ℝ, α = c • allOnes ι) (g₀ α₀ : ℝ)
    (hα₀ : g₀ * (invQuadB S α / invQuadA S) ≤ α₀) :
    IsMinOn (fun θ ↦ (1 / 2 : ℝ) * portVariance S θ)
      {θ | α₀ ≤ portReturn α θ ∧ portGearing θ = g₀} (optPortfolioVI S α g₀ α₀) := by
  rw [isMinOn_iff]; rintro θ ⟨hret, hgear⟩
  exact (eq_or_ne θ (optPortfolioVI S α g₀ α₀)).elim (fun h ↦ by rw [h])
    fun hne ↦ (optPortfolioVI_le_strict_min hS hlin hα₀ hret hgear hne).le

/-- Cash-neutral decomposition of `optPortfolioVI` into `g₀ • gmvPortfolio` and `θ_0 - θ_α`. -/
theorem optPortfolioVI_eq_gmv_sub_cashNeutral {S : Matrix ι ι ℝ} {α : EuclideanSpace ℝ ι}
    (hA : invQuadA S ≠ 0) (hB : invQuadB S α ≠ 0) (hD : invQuadD S α ≠ 0) (g₀ α_p : ℝ) :
    optPortfolioVI S α g₀ α_p = g₀ • gmvPortfolio S +
      ((invQuadB S α / invQuadD S α) * (g₀ * invQuadB S α - α_p * invQuadA S)) •
        (gmvPortfolio S - optimalRiskyPortfolio S α) := by
  rw [optPortfolioVI_eq_gmv_optimalRisky hA hB hD g₀ α_p, optWeightOmega_def]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Lagrange-multiplier identity `σ_p² = λ₁ α_p + λ₂ g₀` for `optPortfolioVI S α g₀ α_p`. -/
theorem portVariance_optPortfolioVI_eq_lagrange {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hD : invQuadD S α ≠ 0) (g₀ α_p : ℝ) :
    portVariance S (optPortfolioVI S α g₀ α_p) =
      ((α_p * invQuadA S - g₀ * invQuadB S α) / invQuadD S α) * α_p +
        ((g₀ * invQuadC S α - α_p * invQuadB S α) / invQuadD S α) * g₀ := by
  rw [portVariance_def]; nth_rw 2 [optPortfolioVI_def]
  rw [toEuclideanLin_mul_inv hS.isUnit, gearingVecZ_def, inner_add_right, inner_smul_right,
    inner_smul_right, real_inner_comm (allOnes ι) _, real_inner_comm α _, ← portGearing_def,
    ← portReturn_def, portGearing_optPortfolioVI hS.isHermitian hD,
    portReturn_optPortfolioVI S hD, add_comm]

/-- Efficient-frontier parabola for `portVariance S (optPortfolioVI S α g₀ α_p)`. -/
theorem portVariance_optPortfolioVI_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hD : invQuadD S α ≠ 0) (g₀ α_p : ℝ) :
    portVariance S (optPortfolioVI S α g₀ α_p) =
      (α_p ^ 2 * invQuadA S - 2 * g₀ * α_p * invQuadB S α + g₀ ^ 2 * invQuadC S α) /
        invQuadD S α := by
  rw [optPortfolioVI_def, portVariance_inv_toEuclideanLin hS.isUnit, gearingVecZ_def]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial]
  rw [← invQuadA_def, ← invQuadB_eq_inner_left hS.isHermitian α, ← invQuadB_def, ← invQuadC_def]
  field_simp [hD]; rw [invQuadD_def]; ring

/-- Completed-square vertex form of the minimum-variance parabola around `g₀ * (B / A)`. -/
theorem portVariance_optPortfolioVI_eq_completed_sq [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {α : EuclideanSpace ℝ ι} (hD : invQuadD S α ≠ 0) (g₀ α_p : ℝ) :
    portVariance S (optPortfolioVI S α g₀ α_p) = g₀ ^ 2 / invQuadA S +
      (invQuadA S / invQuadD S α) * (α_p - g₀ * (invQuadB S α / invQuadA S)) ^ 2 := by
  rw [portVariance_optPortfolioVI_eq hS hD]
  field_simp [invQuadA_ne_zero hS, hD]; rw [invQuadD_def]; ring

/-- Derivative of `α_p ↦ portVariance S (optPortfolioVI S α g₀ α_p)` with respect to `α_p`. -/
theorem hasDerivAt_portVariance_optPortfolioVI {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hD : invQuadD S α ≠ 0) (g₀ α_p : ℝ) :
    HasDerivAt (fun t ↦ portVariance S (optPortfolioVI S α g₀ t))
      ((2 * α_p * invQuadA S - 2 * g₀ * invQuadB S α) / invQuadD S α) α_p := by
  simp_rw [portVariance_optPortfolioVI_eq hS hD g₀]
  convert ((((hasDerivAt_pow 2 α_p).mul_const (invQuadA S)).sub
    (((hasDerivAt_id α_p).const_mul (2 * g₀)).mul_const (invQuadB S α))).add
      (hasDerivAt_const α_p (g₀ ^ 2 * invQuadC S α))).mul_const (invQuadD S α)⁻¹ using 1
  · ext t; simp only [Pi.add_apply, Pi.sub_apply, id_eq, div_eq_mul_inv]
  · simp only [Nat.cast_ofNat, mul_one, add_zero, div_eq_mul_inv]; ring

/-- Vanishing of the minimum-variance parabola derivative iff `α_p = g₀ * (B / A)`. -/
theorem deriv_portVariance_optPortfolioVI_eq_zero_iff [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {α : EuclideanSpace ℝ ι} (hD : invQuadD S α ≠ 0) (g₀ α_p : ℝ) :
    deriv (fun t ↦ portVariance S (optPortfolioVI S α g₀ t)) α_p = 0 ↔
      α_p = g₀ * (invQuadB S α / invQuadA S) := by
  rw [(hasDerivAt_portVariance_optPortfolioVI hS hD g₀ α_p).deriv, div_eq_zero_iff,
    or_iff_left hD, sub_eq_zero, ← mul_div_assoc, eq_div_iff (invQuadA_ne_zero hS)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At `α_p = g₀ * (invQuadB S α / invQuadA S)`, `gearingVecZ` simplifies to `(g₀ / A) • 1⃗`. -/
theorem gearingVecZ_at_gmv_return [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hD : invQuadD S α ≠ 0) (g₀ : ℝ) :
    gearingVecZ S α g₀ (g₀ * (invQuadB S α / invQuadA S)) = (g₀ / invQuadA S) • allOnes ι := by
  ext i; simp only [gearingVecZ_apply, PiLp.smul_apply, allOnes_apply, smul_eq_mul, mul_one]
  field_simp [invQuadA_ne_zero hS, hD]; rw [invQuadD_def]; ring

/-- At `α_p = g₀ * (invQuadB S α / invQuadA S)`, `optPortfolioVI` equals `g₀ • gmvPortfolio S`. -/
theorem optPortfolioVI_at_gmv_return [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hD : invQuadD S α ≠ 0) (g₀ : ℝ) :
    optPortfolioVI S α g₀ (g₀ * (invQuadB S α / invQuadA S)) = g₀ • gmvPortfolio S := by
  rw [optPortfolioVI_def, gearingVecZ_at_gmv_return hS hD g₀, map_smul, gmvPortfolio_def,
    smul_smul, div_eq_mul_inv]

/-- Affine two-fund identity `optPortfolioVI S α 1 α_p = (1 - α_p) • a⃗ + α_p • (a⃗ + b⃗)`. -/
theorem optPortfolioVI_one_eq_twoFund_affine (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι)
    (α_p : ℝ) : optPortfolioVI S α 1 α_p =
      (1 - α_p) • twoFundA S α + α_p • (twoFundA S α + twoFundB S α) := by
  rw [optPortfolioVI_eq_twoFund]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Markowitz two-fund frontier spanning for any two distinct target returns `α_g ≠ α_h`. -/
theorem twoFund_frontier_spanning (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ : ℝ)
    {α_g α_h : ℝ} (hgh : α_g ≠ α_h) (α_q : ℝ) :
    ∃! μ : ℝ, α_q = μ * α_g + (1 - μ) * α_h ∧
      μ • optPortfolioVI S α g₀ α_g + (1 - μ) • optPortfolioVI S α g₀ α_h =
        optPortfolioVI S α g₀ α_q := by
  have hsub : α_g - α_h ≠ 0 := sub_ne_zero.mpr hgh
  set μ : ℝ := (α_q - α_h) / (α_g - α_h)
  have hμ : α_q = μ * α_g + (1 - μ) * α_h := by dsimp only [μ]; field_simp [hsub]; ring
  refine ⟨μ, ⟨hμ, ?_⟩, fun μ' ⟨hμ', _⟩ ↦ (eq_div_iff hsub).mpr (by linarith)⟩
  rw [optPortfolioVI_eq_twoFund S α g₀ α_g, optPortfolioVI_eq_twoFund S α g₀ α_h,
    optPortfolioVI_eq_twoFund S α g₀ α_q, hμ]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-! ### Gearing-Constrained Mean-Variance Optimization and Relative-Alpha Representation -/

private lemma gamma_smul_toEuclideanLin_optPortfolioVII [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (α : EuclideanSpace ℝ ι) {γ : ℝ} (hγ : 0 < γ) (g₀ : ℝ) :
    γ • S.toEuclideanLin (optPortfolioVII S α γ g₀) =
      α + ((γ * g₀ - invQuadB S α) / invQuadA S) • allOnes ι := by
  rw [optPortfolioVII_def, gmvPortfolio_def, map_add, map_smul, map_smul, map_smul,
    toEuclideanLin_mul_inv hS.isUnit, toEuclideanLin_mul_inv hS.isUnit]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one]
  field_simp [invQuadA_ne_zero hS, hγ.ne']; ring

/-- First-order KKT stationarity `-α + γ • S θ*_7 - ((γ g₀ - B) / A) • 1⃗ = 0`. -/
theorem kkt_stationarity_optPortfolioVII [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) {γ : ℝ} (hγ : 0 < γ) (g₀ : ℝ) :
    -α + γ • S.toEuclideanLin (optPortfolioVII S α γ g₀) -
      ((γ * g₀ - invQuadB S α) / invQuadA S) • allOnes ι = 0 := by
  rw [gamma_smul_toEuclideanLin_optPortfolioVII hS α hγ g₀]; abel

private lemma meanVariance_obj_sub_optPortfolioVII [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (α : EuclideanSpace ℝ ι) {γ : ℝ} (hγ : 0 < γ) (g₀ : ℝ)
    (θ : EuclideanSpace ℝ ι) :
    (portReturn α θ - (γ / 2) * portVariance S θ) -
        (portReturn α (optPortfolioVII S α γ g₀) -
          (γ / 2) * portVariance S (optPortfolioVII S α γ g₀)) =
      -((γ * g₀ - invQuadB S α) / invQuadA S) * (portGearing θ - g₀) -
        (γ / 2) * portVariance S (θ - optPortfolioVII S α γ g₀) := by
  have hinner : γ * ⟪θ - optPortfolioVII S α γ g₀,
      S.toEuclideanLin (optPortfolioVII S α γ g₀)⟫_ℝ =
      (portReturn α θ - portReturn α (optPortfolioVII S α γ g₀)) +
        ((γ * g₀ - invQuadB S α) / invQuadA S) * (portGearing θ - g₀) := by
    rw [← inner_smul_right, gamma_smul_toEuclideanLin_optPortfolioVII hS α hγ g₀, inner_add_right,
      inner_smul_right, inner_sub_left, inner_sub_left, real_inner_comm α θ,
      real_inner_comm α (optPortfolioVII S α γ g₀), real_inner_comm (allOnes ι) θ,
      real_inner_comm (allOnes ι) (optPortfolioVII S α γ g₀), ← portReturn_def, ← portReturn_def,
      ← portGearing_def, ← portGearing_def, portGearing_optPortfolioVII hS]
  rw [portVariance_add_sub hS.isHermitian (optPortfolioVII S α γ g₀) θ]; linarith

/-- Strict uniqueness of `optPortfolioVII S α γ g₀` on `{θ | portGearing θ = g₀}` for `γ > 0`. -/
theorem optPortfolioVII_strict_max [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) {γ : ℝ} (hγ : 0 < γ) {g₀ : ℝ} {θ : EuclideanSpace ℝ ι}
    (hgear : portGearing θ = g₀) (hne : θ ≠ optPortfolioVII S α γ g₀) :
    portReturn α θ - (γ / 2) * portVariance S θ < portReturn α (optPortfolioVII S α γ g₀) -
      (γ / 2) * portVariance S (optPortfolioVII S α γ g₀) := by
  have hdiff := meanVariance_obj_sub_optPortfolioVII hS α hγ g₀ θ
  rw [hgear, sub_self, mul_zero] at hdiff
  linarith [mul_pos (show 0 < γ / 2 by linarith) (portVariance_pos hS (sub_ne_zero.mpr hne))]

/-- Global maximization of mean-variance utility on `{portGearing = g₀}` at `optPortfolioVII`. -/
theorem isMaxOn_optPortfolioVII [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) {γ : ℝ} (hγ : 0 < γ) (g₀ : ℝ) :
    IsMaxOn (fun θ ↦ portReturn α θ - (γ / 2) * portVariance S θ)
      {θ | portGearing θ = g₀} (optPortfolioVII S α γ g₀) := by
  rw [isMaxOn_iff]; intro θ hgear
  exact (eq_or_ne θ (optPortfolioVII S α γ g₀)).elim (fun h ↦ by rw [h])
    fun hne ↦ (optPortfolioVII_strict_max hS α hγ hgear hne).le

/-- Efficient-frontier identity equating `optPortfolioVII` with `optPortfolioVI` at its return. -/
theorem optPortfolioVII_eq_optPortfolioVI_portReturn [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {α : EuclideanSpace ℝ ι} (hD : invQuadD S α ≠ 0) (γ g₀ : ℝ) :
    optPortfolioVII S α γ g₀ =
      optPortfolioVI S α g₀ (portReturn α (optPortfolioVII S α γ g₀)) := by
  have hA : invQuadA S ≠ 0 := invQuadA_ne_zero hS
  have hret : portReturn α (optPortfolioVII S α γ g₀) =
      (g₀ * invQuadB S α + γ⁻¹ * invQuadD S α) / invQuadA S := by
    rw [optPortfolioVII_def, portReturn_add_right, portReturn_smul_right, portReturn_smul_right,
      portReturn_gmvPortfolio, portReturn_def, ← invQuadC_def]
    field_simp [hA]; rw [invQuadD_def]; ring
  rw [hret, optPortfolioVII_eq_inv_gearingVecW, optPortfolioVI_def]; congr 1; ext i
  simp only [gearingVecZ_apply, gearingVecW_apply]; field_simp [hA, hD]; rw [invQuadD_def]; ring

/-- Pairwise relative-alpha decomposition of `optPortfolioVII S α γ g₀`. -/
theorem optPortfolioVII_eq_gmv_add_relAlpha [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) (γ g₀ : ℝ) : optPortfolioVII S α γ g₀ = g₀ • gmvPortfolio S +
      γ⁻¹ • S⁻¹.toEuclideanLin ((relAlphaMatrix α).toEuclideanLin (gmvPortfolio S)) := by
  rw [toEuclideanLin_relAlphaMatrix_apply, ← portGearing_def, ← portReturn_def,
    portGearing_gmvPortfolio hS, portReturn_gmvPortfolio, one_smul, map_sub, map_smul,
    optPortfolioVII_def, gmvPortfolio_def]; ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

/-- Cash-neutrality of the relative-alpha leg `S⁻¹ ((relAlphaMatrix α) (gmvPortfolio S))`. -/
theorem portGearing_inv_relAlpha_gmvPortfolio [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ ι) : portGearing
      (S⁻¹.toEuclideanLin ((relAlphaMatrix α).toEuclideanLin (gmvPortfolio S))) = 0 := by
  rw [toEuclideanLin_relAlphaMatrix_apply, ← portGearing_def, ← portReturn_def,
    portGearing_gmvPortfolio hS, portReturn_gmvPortfolio, one_smul, map_sub, map_smul,
    portGearing_sub, portGearing_smul, portGearing_inv_toEuclideanLin hS.isHermitian,
    portGearing_def, ← invQuadA_def, div_mul_cancel₀ _ (invQuadA_ne_zero hS), sub_self]

/-- As risk aversion `γ → ∞`, `optPortfolioVII S α γ g₀` converges to `g₀ • gmvPortfolio S`. -/
theorem tendsto_optPortfolioVII_atTop (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (g₀ : ℝ) :
    Filter.Tendsto (fun γ : ℝ ↦ optPortfolioVII S α γ g₀)
      Filter.atTop (nhds (g₀ • gmvPortfolio S)) := by
  simp_rw [optPortfolioVII_def]
  have hcoef := (tendsto_const_nhds (x := g₀)).sub
    (tendsto_inv_atTop_zero.mul_const (invQuadB S α))
  simpa only [zero_mul, sub_zero, zero_smul, add_zero] using
    (hcoef.smul (tendsto_const_nhds (x := gmvPortfolio S))).add
      (tendsto_inv_atTop_zero.smul (tendsto_const_nhds (x := S⁻¹.toEuclideanLin α)))

/-! ### Two-Angle Decomposition and Long-Term Equilibrium Views -/

/-- Return decomposition of `(g₀ - w) • gmvPortfolio S + w • optimalRiskyPortfolio S α`. -/
theorem portReturn_gmv_optimalRisky_comb (S : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι)
    (g₀ w : ℝ) : portReturn α ((g₀ - w) • gmvPortfolio S + w • optimalRiskyPortfolio S α) =
      (g₀ - w) * portReturn α (gmvPortfolio S) +
        w * portReturn α (optimalRiskyPortfolio S α) := by
  rw [portReturn_add_right, portReturn_smul_right, portReturn_smul_right]

/-- Two-angle cosine decomposition for `(g₀ - w) • θ_0 + w • θ_α` when `α ≠ 0` and `θ ≠ 0`. -/
theorem alphaCos_gmv_optimalRisky_comb (S : Matrix ι ι ℝ) {α : EuclideanSpace ℝ ι} (hα : α ≠ 0)
    {g₀ w : ℝ} (hθ : (g₀ - w) • gmvPortfolio S + w • optimalRiskyPortfolio S α ≠ 0) :
    let θ := (g₀ - w) • gmvPortfolio S + w • optimalRiskyPortfolio S α
    alphaCos α θ = (g₀ - w) * (‖gmvPortfolio S‖ / ‖θ‖) * alphaCos α (gmvPortfolio S) +
      w * (‖optimalRiskyPortfolio S α‖ / ‖θ‖) * alphaCos α (optimalRiskyPortfolio S α) := by
  intro θ; have hθn : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  rw [alphaCos_eq α θ, portReturn_gmv_optimalRisky_comb,
    portReturn_eq_norm_mul_alphaCos α (gmvPortfolio S),
    portReturn_eq_norm_mul_alphaCos α (optimalRiskyPortfolio S α),
    div_eq_iff (mul_ne_zero (norm_ne_zero_iff.mpr hα) hθn)]; field_simp [hθn]

/-- Equilibrium view inversion: `equilibriumPortfolio S (c • S θ) = θ` for `portGearing θ = 1`. -/
theorem equilibriumPortfolio_implied_views {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {θ : EuclideanSpace ℝ ι} (hθ : portGearing θ = 1) {c : ℝ} (hc : c ≠ 0) :
    equilibriumPortfolio S (c • S.toEuclideanLin θ) = θ := by
  have hB : invQuadB S (S.toEuclideanLin θ) = 1 := by
    rw [invQuadB_eq_inner_left hS.isHermitian, toEuclideanLin_inv_mul hS.isUnit,
      ← portGearing_def, hθ]
  rw [equilibriumPortfolio_def, optimalRiskyPortfolio_def, invQuadB_smul, hB, mul_one, map_smul,
    toEuclideanLin_inv_mul hS.isUnit, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Strategic-tactical split of `optPortfolioVII S α γ g₀` around long-term views `π_view`. -/
theorem optPortfolioVII_strategic_tactical_split [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α π_view : EuclideanSpace ℝ ι) (γ g₀ : ℝ) :
    optPortfolioVII S α γ g₀ = optPortfolioVII S π_view γ g₀ + γ⁻¹ •
      S⁻¹.toEuclideanLin ((relAlphaMatrix (α - π_view)).toEuclideanLin (gmvPortfolio S)) := by
  have hrel : (relAlphaMatrix α).toEuclideanLin (gmvPortfolio S) =
      (relAlphaMatrix π_view).toEuclideanLin (gmvPortfolio S) +
        (relAlphaMatrix (α - π_view)).toEuclideanLin (gmvPortfolio S) := by
    rw [toEuclideanLin_relAlphaMatrix_apply, toEuclideanLin_relAlphaMatrix_apply,
      toEuclideanLin_relAlphaMatrix_apply, inner_sub_left]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [optPortfolioVII_eq_gmv_add_relAlpha hS α γ g₀,
    optPortfolioVII_eq_gmv_add_relAlpha hS π_view γ g₀, hrel, map_add, smul_add, add_assoc]

/-- Cash-neutrality of the tactical relative-view leg for `α - π_view`. -/
theorem portGearing_tactical_leg [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α π_view : EuclideanSpace ℝ ι) (γ : ℝ) : portGearing (γ⁻¹ • S⁻¹.toEuclideanLin
      ((relAlphaMatrix (α - π_view)).toEuclideanLin (gmvPortfolio S))) = 0 := by
  rw [portGearing_smul, portGearing_inv_relAlpha_gmvPortfolio hS (α - π_view), mul_zero]

/-- Capital Market plane tangency: `C σ_p² - α_p² = (B α_p - C g₀)² / D` on the constrained
Pareto surface, touching `g₀ • θ_α = optPortfolioVIII S α g₀` uniquely at `α_p = g₀ C / B`. -/
theorem cml_tangent_optPortfolioVI {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ ι} (hD : invQuadD S α ≠ 0) (g₀ α_p : ℝ) :
    invQuadC S α * portVariance S (optPortfolioVI S α g₀ α_p) - α_p ^ 2 =
        (invQuadB S α * α_p - invQuadC S α * g₀) ^ 2 / invQuadD S α ∧
      α_p ^ 2 ≤ invQuadC S α * portVariance S (optPortfolioVI S α g₀ α_p) ∧
      (invQuadB S α ≠ 0 → (α_p ^ 2 = invQuadC S α * portVariance S
          (optPortfolioVI S α g₀ α_p) ↔ α_p = g₀ * invQuadC S α / invQuadB S α) ∧
        optPortfolioVI S α g₀ (g₀ * invQuadC S α / invQuadB S α) =
          g₀ • optimalRiskyPortfolio S α ∧
        optPortfolioVI S α g₀ (g₀ * invQuadC S α / invQuadB S α) = optPortfolioVIII S α g₀) := by
  have hid : invQuadC S α * portVariance S (optPortfolioVI S α g₀ α_p) - α_p ^ 2 =
      (invQuadB S α * α_p - invQuadC S α * g₀) ^ 2 / invQuadD S α := by
    rw [portVariance_optPortfolioVI_eq hS hD]; field_simp [hD]; rw [invQuadD_def]; ring
  refine ⟨hid, ?_, fun hB ↦ ⟨?_, ?_⟩⟩
  · rw [← sub_nonneg, hid]; exact div_nonneg (sq_nonneg _) (invQuadD_nonneg hS α)
  · nth_rw 1 [eq_comm]; rw [← sub_eq_zero, hid, div_eq_zero_iff, or_iff_left hD,
      sq_eq_zero_iff, sub_eq_zero, mul_comm (invQuadB S α), eq_div_iff hB, mul_comm g₀]
  · have htan : optPortfolioVI S α g₀ (g₀ * invQuadC S α / invQuadB S α) =
        g₀ • optimalRiskyPortfolio S α := by
      rw [optPortfolioVI_eq_lagrange_lincomb, optimalRiskyPortfolio_def, smul_smul,
        show (g₀ * invQuadC S α - g₀ * invQuadC S α / invQuadB S α * invQuadB S α) /
          invQuadD S α = 0 by rw [div_mul_cancel₀ _ hB, sub_self, zero_div], zero_smul, add_zero]
      congr 1; field_simp [hB, hD]; rw [invQuadD_def]; ring
    exact ⟨htan, htan.trans (optPortfolioVIII_def S α g₀).symm⟩

end ConstrainedPortfolios

private lemma fin2_invQuads_three_one :
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
    invQuadA (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 ∧
      invQuadB 1 α = 4 ∧ invQuadC 1 α = 10 ∧ invQuadD 1 α = 4 := by
  intro α
  have hB : invQuadB 1 α = 4 := by simp [invQuadB_one, inner_allOnes_right, α]; norm_num
  have hC : invQuadC 1 α = 10 := by simp [invQuadC_one, EuclideanSpace.norm_sq_eq, α]; norm_num
  exact ⟨by simp, hB, hC, by rw [invQuadD_def, invQuadA_one, hB, hC]; norm_num⟩

/-- Concrete `Fin 2` counterexample showing `optPortfolioVII 1 α γ g₀ ≠ γ⁻¹ • 1⁻¹ w`. -/
theorem optPortfolioVII_ne_smul_inv_gearingVecW_fin2 :
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
    let γ : ℝ := 2; let g₀ : ℝ := 1
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧ (¬ ∃ c : ℝ, α = c • allOnes (Fin 2)) ∧ (0 : ℝ) < γ ∧
      optPortfolioVII 1 α γ g₀ ≠
        γ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin (gearingVecW 1 α γ g₀) := by
  intro α γ g₀; refine ⟨Matrix.PosDef.one, ?_, by norm_num [γ], ?_⟩
  · rintro ⟨c, hc⟩; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp only [α, PiLp.smul_apply, allOnes_apply, smul_eq_mul, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1; linarith
  · intro heq; rw [optPortfolioVII_eq_inv_gearingVecW] at heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have hB : invQuadB (1 : Matrix (Fin 2) (Fin 2) ℝ) α = 4 := fin2_invQuads_three_one.2.1
    simp only [inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      PiLp.smul_apply, smul_eq_mul, gearingVecW_apply, invQuadA_one, Fintype.card_fin,
      Nat.cast_ofNat, hB, α, Matrix.cons_val_zero, γ, g₀] at h0; norm_num at h0

/-- Implicit level-set derivative `φ₀' = -(w / (g₀ - w)) * (sin φ₁ / sin (φ₀ φ₁)) * (n₁ / n₀)`. -/
theorem levelSet_deriv_two_angle {φ₀ : ℝ → ℝ} {φ₀' φ₁ g₀ w n₀ n₁ n : ℝ}
    (hφ₀ : HasDerivAt φ₀ φ₀' φ₁) (hlevel : HasDerivAt
      (fun t ↦ (g₀ - w) * (n₀ / n) * Real.cos (φ₀ t) + w * (n₁ / n) * Real.cos t) 0 φ₁)
    (hgw : g₀ - w ≠ 0) (hn₀ : n₀ ≠ 0) (hn : n ≠ 0) (hsin : Real.sin (φ₀ φ₁) ≠ 0) :
    φ₀' = -(w / (g₀ - w)) * (Real.sin φ₁ / Real.sin (φ₀ φ₁)) * (n₁ / n₀) := by
  have heq := ((((Real.hasDerivAt_cos (φ₀ φ₁)).comp φ₁ hφ₀).const_mul ((g₀ - w) * (n₀ / n))).add
    ((Real.hasDerivAt_cos φ₁).const_mul (w * (n₁ / n)))).unique hlevel
  have hscaled : ((g₀ - w) * (n₀ / n) * (-Real.sin (φ₀ φ₁) * φ₀') +
      w * (n₁ / n) * (-Real.sin φ₁)) * n = 0 * n := congrArg (· * n) heq
  field_simp [hn] at hscaled; field_simp [hgw, hsin, hn₀]; linarith

/-- Concrete `Fin 2` counterexample refuting the repeated formula for `λ₂` in `eq:24` (L1018). -/
theorem erratum_eq_24_multiplier_counterexample :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
    let g₀ : ℝ := 1; let α_p : ℝ := 3
    let l₁ := (α_p * invQuadA S - g₀ * invQuadB S α) / invQuadD S α; let l₂_bad := l₁
    S.PosDef ∧ invQuadD S α ≠ 0 ∧ l₁ * invQuadB S α + l₂_bad * invQuadA S ≠ g₀ ∧
      l₂_bad ≠ (g₀ * invQuadC S α - α_p * invQuadB S α) / invQuadD S α := by
  intro S α g₀ α_p l₁ l₂_bad; obtain ⟨hA, hB, hC, hD⟩ := fin2_invQuads_three_one
  refine ⟨Matrix.PosDef.one, by rw [hD]; norm_num, ?_, ?_⟩ <;>
    · dsimp [l₁, l₂_bad, g₀, α_p, S, α]; simp only [hA, hB, hC, hD]; norm_num

/-- Concrete `Fin 2` counterexample refuting the sign-flipped weight `ω` at L432. -/
theorem erratum_L432_omega_sign_counterexample :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 1]
    let g₀ : ℝ := 1; let α_p : ℝ := 3
    let ω_bad := (invQuadB S α / invQuadD S α) * (g₀ * invQuadB S α - α_p * invQuadA S)
    let θ_bad := (g₀ - ω_bad) • gmvPortfolio S + ω_bad • optimalRiskyPortfolio S α
    S.PosDef ∧ invQuadD S α ≠ 0 ∧ portReturn α θ_bad = 1 ∧ portReturn α θ_bad ≠ α_p ∧
      θ_bad ≠ optPortfolioVI S α g₀ α_p := by
  intro S α g₀ α_p ω_bad θ_bad; obtain ⟨hA, hB, hC, hD⟩ := fin2_invQuads_three_one
  have hDne : invQuadD S α ≠ 0 := by rw [hD]; norm_num
  have hret : portReturn α θ_bad = 1 := by
    dsimp [θ_bad, ω_bad, g₀, α_p]; rw [portReturn_gmv_optimalRisky_comb,
      portReturn_gmvPortfolio, portReturn_optimalRiskyPortfolio, hA, hB, hC, hD]; norm_num
  have hne : portReturn α θ_bad ≠ α_p := by rw [hret]; norm_num [α_p]
  refine ⟨Matrix.PosDef.one, hDne, hret, hne, fun heq ↦ hne
    (by rw [heq, portReturn_optPortfolioVI S hDne])⟩

end Papers.arxiv_2107_06194
