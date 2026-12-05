module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "A Unified Convergence Rate
   Analysis of The Accelerated Smoothed Gap Reduction Algorithm", arXiv:2104.01314 (v2),
   https://arxiv.org/abs/2104.01314. Original paper copyright (c) 2021 Quoc Tran-Dinh, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import Papers.arxiv_2104_01314.SaddleSmoothing

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Representative Nonsmooth Composite Models for Smoothed Primal-Dual Optimization

Formalization of the concrete nonsmooth composite convex optimization models associated with
Quoc Tran-Dinh, *A Unified Convergence Rate Analysis of The Accelerated Smoothed Gap Reduction
Algorithm* (`arXiv:2104.01314v2`):

1. **Square-Root LASSO and Elastic-Net Square-Root Regression**: the representative composite model
   from Section 4 on `EuclideanSpace ℝ (Fin p)` and `EuclideanSpace ℝ (Fin n)`, decomposing
   `F(x) = ‖K x - b‖₂ + λ ‖x‖₁ + (ρ / 2) ‖x‖₂²` (using `EuclideanSpace.l1Norm` from
   `PaperLib.Optimization.SparseSphere.Basic`) into `f = elasticNetReg lam ρ` and
   `g = shiftedNormLoss b`, with proper closed convexity, `ρ`-strong convexity of `f` (covering
   both `ρ = 0` for square-root LASSO and `ρ > 0` for elastic-net square-root regression),
   `1`-Lipschitz continuity of `g`, closed-form Fenchel conjugate `g⋆` on the unit Euclidean ball,
   Slater qualification, global primal attainment, and primal-dual saddle-point existence.
2. **Ball-Constrained Quadratic and Huber-Conjugate Composite Model**: the Hilbert-space functional
   `quadBallIndicator μ R` (`(μ / 2) ‖x‖²` on the closed ball of radius `R` and `⊤` outside) and
   its Fenchel conjugate `huberBallLoss μg Mg`, providing concrete Hilbert and Euclidean models
   with tunable primal and dual strong-convexity moduli `(μf, μg)` together with globally Lipschitz
   dual/primal terms `(Mf, Mg)`, Slater qualification, and saddle-point existence.

## Main declarations

* **Square-root LASSO and elastic-net regression model**:
  `Papers.arxiv_2104_01314.elasticNetReg`, `Papers.arxiv_2104_01314.elasticNetReg_def`,
  `Papers.arxiv_2104_01314.elasticNetReg_apply`,
  `Papers.arxiv_2104_01314.elasticNetReg_ne_bot`,
  `Papers.arxiv_2104_01314.elasticNetReg_ne_top`,
  `Papers.arxiv_2104_01314.shiftedNormLoss`,
  `Papers.arxiv_2104_01314.shiftedNormLoss_def`,
  `Papers.arxiv_2104_01314.shiftedNormLoss_apply`,
  `Papers.arxiv_2104_01314.shiftedNormLoss_ne_bot`,
  `Papers.arxiv_2104_01314.shiftedNormLoss_ne_top`,
  `Papers.arxiv_2104_01314.primalObj_elasticNetReg_shiftedNormLoss`,
  `Papers.arxiv_2104_01314.isStronglyConvexWith_elasticNetReg`,
  `Papers.arxiv_2104_01314.inGamma0_elasticNetReg`,
  `Papers.arxiv_2104_01314.inGamma0_shiftedNormLoss`,
  `Papers.arxiv_2104_01314.lipschitzWith_one_toReal_shiftedNormLoss`,
  `Papers.arxiv_2104_01314.fenchelConjugate_shiftedNormLoss_of_norm_le_one`,
  `Papers.arxiv_2104_01314.fenchelConjugate_shiftedNormLoss_of_one_lt_norm`,
  `Papers.arxiv_2104_01314.fenchelConjugate_shiftedNormLoss`,
  `Papers.arxiv_2104_01314.fenchelConjugate_shiftedNormLoss_ne_top_iff`,
  `Papers.arxiv_2104_01314.isStronglyConvexWith_zero_fenchelConjugate_shiftedNormLoss`,
  `Papers.arxiv_2104_01314.slater_elasticNet_shiftedNormLoss`,
  `Papers.arxiv_2104_01314.exists_isMinOn_elasticNet_shiftedNormLoss`,
  `Papers.arxiv_2104_01314.exists_isSaddlePoint_elasticNet_shiftedNormLoss`.
* **Ball-constrained quadratic and Huber-like conjugate loss model**:
  `Papers.arxiv_2104_01314.quadBallIndicator`,
  `Papers.arxiv_2104_01314.quadBallIndicator_def`,
  `Papers.arxiv_2104_01314.quadBallIndicator_of_le`,
  `Papers.arxiv_2104_01314.quadBallIndicator_of_lt`,
  `Papers.arxiv_2104_01314.quadBallIndicator_zero`,
  `Papers.arxiv_2104_01314.quadBallIndicator_zero_mem`,
  `Papers.arxiv_2104_01314.quadBallIndicator_ne_bot`,
  `Papers.arxiv_2104_01314.quadBallIndicator_ne_top_iff`,
  `Papers.arxiv_2104_01314.isStronglyConvexWith_quadBallIndicator`,
  `Papers.arxiv_2104_01314.inGamma0_quadBallIndicator`,
  `Papers.arxiv_2104_01314.fenchelConjugate_quadBallIndicator_le_mul_norm`,
  `Papers.arxiv_2104_01314.fenchelConjugate_quadBallIndicator_ne_top`,
  `Papers.arxiv_2104_01314.lipschitzWith_toReal_fenchelConjugate_quadBallIndicator`,
  `Papers.arxiv_2104_01314.huberBallLoss`, `Papers.arxiv_2104_01314.huberBallLoss_def`,
  `Papers.arxiv_2104_01314.inGamma0_huberBallLoss`,
  `Papers.arxiv_2104_01314.huberBallLoss_ne_bot`,
  `Papers.arxiv_2104_01314.huberBallLoss_ne_top`,
  `Papers.arxiv_2104_01314.lipschitzWith_toReal_huberBallLoss`,
  `Papers.arxiv_2104_01314.fenchelConjugate_huberBallLoss`,
  `Papers.arxiv_2104_01314.fenchelConjugate_huberBallLoss_ne_top_iff`,
  `Papers.arxiv_2104_01314.isStronglyConvexWith_fenchelConjugate_huberBallLoss`,
  `Papers.arxiv_2104_01314.slater_quadBallIndicator_huberBallLoss`,
  `Papers.arxiv_2104_01314.exists_isMinOn_quadBallIndicator_huberBallLoss`,
  `Papers.arxiv_2104_01314.exists_isSaddlePoint_quadBallIndicator_huberBallLoss`.

## Source correspondence

* `\label{sec:num_exp}`, `\eqref{eq:LAD}`, `\eqref{eq:primal_prob}` (Section 4, lines 719–743):
  `EuclideanSpace.l1Norm`, `Papers.arxiv_2104_01314.elasticNetReg`,
  `Papers.arxiv_2104_01314.shiftedNormLoss`,
  `Papers.arxiv_2104_01314.primalObj_elasticNetReg_shiftedNormLoss`,
  `Papers.arxiv_2104_01314.isStronglyConvexWith_elasticNetReg`,
  `Papers.arxiv_2104_01314.inGamma0_elasticNetReg`,
  `Papers.arxiv_2104_01314.inGamma0_shiftedNormLoss`,
  `Papers.arxiv_2104_01314.lipschitzWith_one_toReal_shiftedNormLoss`,
  `Papers.arxiv_2104_01314.fenchelConjugate_shiftedNormLoss`,
  `Papers.arxiv_2104_01314.exists_isSaddlePoint_elasticNet_shiftedNormLoss`.
* `\label{as:A1}`,
  `\label{th:convergence_1b}` (Sections 2.1 and 3.3, composite assumptions across general convex,
  primal-strongly-convex, primal-and-dual-strongly-convex, and Lipschitz-conjugate regimes):
  `Papers.arxiv_2104_01314.quadBallIndicator`, `Papers.arxiv_2104_01314.huberBallLoss`,
  `Papers.arxiv_2104_01314.inGamma0_quadBallIndicator`,
  `Papers.arxiv_2104_01314.isStronglyConvexWith_quadBallIndicator`,
  `Papers.arxiv_2104_01314.lipschitzWith_toReal_fenchelConjugate_quadBallIndicator`,
  `Papers.arxiv_2104_01314.inGamma0_huberBallLoss`,
  `Papers.arxiv_2104_01314.lipschitzWith_toReal_huberBallLoss`,
  `Papers.arxiv_2104_01314.fenchelConjugate_huberBallLoss`,
  `Papers.arxiv_2104_01314.isStronglyConvexWith_fenchelConjugate_huberBallLoss`,
  `Papers.arxiv_2104_01314.exists_isSaddlePoint_quadBallIndicator_huberBallLoss`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2104_01314

/-! ### Square-Root LASSO (`ρ = 0`) and Elastic-Net Square-Root Regression (`ρ > 0`) -/

section ElasticNetSqrtLasso

/-- Elastic-net primal regularizer `f(x) = λ ‖x‖₁ + (ρ / 2) ‖x‖₂²` on `EuclideanSpace ℝ (Fin p)`
valued in `EReal` (`ρ = 0` yields the `ℓ₁` regularizer of square-root LASSO). -/
def elasticNetReg {p : ℕ} (lam ρ : ℝ) (x : EuclideanSpace ℝ (Fin p)) : EReal :=
  ((lam * EuclideanSpace.l1Norm x + ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `elasticNetReg`. -/
theorem elasticNetReg_def {p : ℕ} (lam ρ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    elasticNetReg lam ρ x = ((lam * EuclideanSpace.l1Norm x + ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem elasticNetReg_apply {p : ℕ} (lam ρ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    elasticNetReg lam ρ x = ((lam * EuclideanSpace.l1Norm x + ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- `elasticNetReg` never takes the value `⊥`. -/
theorem elasticNetReg_ne_bot {p : ℕ} (lam ρ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    elasticNetReg lam ρ x ≠ ⊥ :=
  EReal.coe_ne_bot _

/-- `elasticNetReg` is finite everywhere (`≠ ⊤`). -/
theorem elasticNetReg_ne_top {p : ℕ} (lam ρ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    elasticNetReg lam ρ x ≠ ⊤ :=
  EReal.coe_ne_top _

/-- Shifted Euclidean norm data-fidelity loss `g(y) = ‖y - b‖₂` on `EuclideanSpace ℝ (Fin n)`
valued in `EReal`. -/
def shiftedNormLoss {n : ℕ} (b y : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((‖y - b‖ : ℝ) : EReal)

/-- Definitional unfolding of `shiftedNormLoss`. -/
theorem shiftedNormLoss_def {n : ℕ} (b y : EuclideanSpace ℝ (Fin n)) :
    shiftedNormLoss b y = ((‖y - b‖ : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem shiftedNormLoss_apply {n : ℕ} (b y : EuclideanSpace ℝ (Fin n)) :
    shiftedNormLoss b y = ((‖y - b‖ : ℝ) : EReal) := by rfl

/-- `shiftedNormLoss` never takes the value `⊥`. -/
theorem shiftedNormLoss_ne_bot {n : ℕ} (b y : EuclideanSpace ℝ (Fin n)) :
    shiftedNormLoss b y ≠ ⊥ :=
  EReal.coe_ne_bot _

/-- `shiftedNormLoss` is finite everywhere (`≠ ⊤`). -/
theorem shiftedNormLoss_ne_top {n : ℕ} (b y : EuclideanSpace ℝ (Fin n)) :
    shiftedNormLoss b y ≠ ⊤ :=
  EReal.coe_ne_top _

/-- Composite primal objective decomposition for square-root LASSO and elastic-net square-root
regression: `primalObj (elasticNetReg lam ρ) (shiftedNormLoss b) K x = ‖K x - b‖ + λ ‖x‖₁ +
(ρ / 2) ‖x‖²`. -/
theorem primalObj_elasticNetReg_shiftedNormLoss {p n : ℕ} (lam ρ : ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (K : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin p)) :
    primalObj (elasticNetReg lam ρ) (shiftedNormLoss b) K x =
      ((‖K x - b‖ + lam * EuclideanSpace.l1Norm x + ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rw [primalObj_apply, elasticNetReg_apply, shiftedNormLoss_apply, ← EReal.coe_add]
  congr 1
  ring

/-- When `0 ≤ lam`, `elasticNetReg lam ρ` is `ρ`-strongly convex on `EuclideanSpace ℝ (Fin p)`
(covering both `ρ = 0` and `ρ > 0`). -/
theorem isStronglyConvexWith_elasticNetReg {p : ℕ} {lam ρ : ℝ} (hlam : 0 ≤ lam) :
    VariationalAnalysis.IsStronglyConvexWith ρ (elasticNetReg (p := p) lam ρ) := by
  rw [funext (elasticNetReg_def lam ρ), VariationalAnalysis.isStronglyConvexWith_coe_iff,
    strongConvexOn_iff_convex]
  have hfun : (fun x : EuclideanSpace ℝ (Fin p) ↦
      lam * EuclideanSpace.l1Norm x + ρ / 2 * ‖x‖ ^ 2 - ρ / 2 * ‖x‖ ^ 2) =
      fun x ↦ lam * EuclideanSpace.l1Norm x :=
    funext fun _ ↦ add_sub_cancel_right _ _
  have hconv_l1 : ConvexOn ℝ Set.univ (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin p) → ℝ) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simpa only [smul_eq_mul, abs_of_nonneg ha, abs_of_nonneg hb, EuclideanSpace.l1Norm_smul] using
      EuclideanSpace.l1Norm_add_le (a • x) (b • y)
  rw [hfun]
  simpa only [Pi.smul_apply, smul_eq_mul] using hconv_l1.smul hlam

/-- When `0 ≤ lam` and `0 ≤ ρ`, `elasticNetReg lam ρ` belongs to `VariationalAnalysis.InGamma0`
(proper, lower semicontinuous, and convex). -/
theorem inGamma0_elasticNetReg {p : ℕ} {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) :
    VariationalAnalysis.InGamma0 (elasticNetReg (p := p) lam ρ) := by
  refine VariationalAnalysis.inGamma0_iff.2
    ⟨⟨elasticNetReg_ne_bot lam ρ, 0, elasticNetReg_ne_top lam ρ 0⟩, ?_,
      (isStronglyConvexWith_elasticNetReg hlam).convex_epigraph hρ⟩
  have hcont : Continuous (elasticNetReg (p := p) lam ρ) := by
    rw [funext (elasticNetReg_def lam ρ)]
    exact continuous_coe_real_ereal.comp
      ((continuous_const.mul EuclideanSpace.continuous_l1Norm).add
        (continuous_const.mul (continuous_norm.pow 2)))
  exact hcont.lowerSemicontinuous

/-- For any observation vector `b`, `shiftedNormLoss b` belongs to `VariationalAnalysis.InGamma0`
(proper, lower semicontinuous, and convex). -/
theorem inGamma0_shiftedNormLoss {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.InGamma0 (shiftedNormLoss b) := by
  refine VariationalAnalysis.inGamma0_iff.2
    ⟨⟨shiftedNormLoss_ne_bot b, 0, shiftedNormLoss_ne_top b 0⟩, ?_, ?_⟩
  · have hcont : Continuous (shiftedNormLoss b) := by
      rw [funext (shiftedNormLoss_def b)]
      exact continuous_coe_real_ereal.comp
        (continuous_norm.comp (continuous_id.sub continuous_const))
    exact hcont.lowerSemicontinuous
  · refine VariationalAnalysis.isStronglyConvexWith_zero_iff.1 ?_
    rw [funext (shiftedNormLoss_def b), VariationalAnalysis.isStronglyConvexWith_coe_iff,
      strongConvexOn_zero]
    refine ⟨convex_univ, fun y₁ _ y₂ _ a c ha hc hac ↦ ?_⟩
    dsimp only
    simp only [smul_eq_mul]
    have hcomb : a • y₁ + c • y₂ - b = a • (y₁ - b) + c • (y₂ - b) := by
      calc a • y₁ + c • y₂ - b
          = a • y₁ + c • y₂ - (a + c) • b := by rw [hac, one_smul]
        _ = a • (y₁ - b) + c • (y₂ - b) := by module
    rw [hcomb]
    calc ‖a • (y₁ - b) + c • (y₂ - b)‖
        ≤ ‖a • (y₁ - b)‖ + ‖c • (y₂ - b)‖ := norm_add_le _ _
      _ = a * ‖y₁ - b‖ + c * ‖y₂ - b‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]

/-- The real-valued shifted norm loss `y ↦ (shiftedNormLoss b y).toReal = ‖y - b‖` is
`1`-Lipschitz (`M_g = 1`). -/
theorem lipschitzWith_one_toReal_shiftedNormLoss {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) :
    LipschitzWith 1 (fun y ↦ (shiftedNormLoss b y).toReal) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  simp only [shiftedNormLoss_apply, EReal.toReal_coe, NNReal.coe_one, one_mul, dist_eq_norm,
    Real.norm_eq_abs]
  calc |‖y₁ - b‖ - ‖y₂ - b‖|
      ≤ ‖(y₁ - b) - (y₂ - b)‖ := abs_norm_sub_norm_le _ _
    _ = ‖y₁ - y₂‖ := by rw [sub_sub_sub_cancel_right]

/-- Inside the closed unit Euclidean ball (`‖y‖ ≤ 1`), the Fenchel conjugate of
`shiftedNormLoss b` evaluates to `⟪b, y⟫`. -/
theorem fenchelConjugate_shiftedNormLoss_of_norm_le_one {n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (shiftedNormLoss b) y =
      ((⟪b, y⟫ : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin n))) fun u ↦ ?_
    rw [innerₗ_apply_apply, shiftedNormLoss_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hdiff : ⟪u, y⟫ - ⟪b, y⟫ = ⟪u - b, y⟫ := (inner_sub_left u b y).symm
    have hcs : ⟪u - b, y⟫ ≤ ‖u - b‖ := by
      calc ⟪u - b, y⟫
          ≤ ‖u - b‖ * ‖y‖ := real_inner_le_norm (u - b) y
        _ ≤ ‖u - b‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
        _ = ‖u - b‖ := mul_one _
    linarith
  · have h := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (shiftedNormLoss b) b y
    simpa only [innerₗ_apply_apply, shiftedNormLoss_apply, sub_self, norm_zero, EReal.coe_zero,
      sub_zero] using h

/-- Outside the closed unit Euclidean ball (`1 < ‖y‖`), the Fenchel conjugate of
`shiftedNormLoss b` equals `⊤`. -/
theorem fenchelConjugate_shiftedNormLoss_of_one_lt_norm {n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : 1 < ‖y‖) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (shiftedNormLoss b) y = ⊤ := by
  by_contra hne
  have hbot := TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin n)))
    (shiftedNormLoss_ne_top b b) y
  set c : ℝ := (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
    (shiftedNormLoss b) y).toReal
  have hc_eq : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (shiftedNormLoss b) y = (c : EReal) := (EReal.coe_toReal hne hbot).symm
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy
  have hden_pos : 0 < ‖y‖ * (‖y‖ - 1) := mul_pos hy_pos (sub_pos.2 hy)
  set t : ℝ := (max (c - ⟪b, y⟫) 0 + 1) / (‖y‖ * (‖y‖ - 1))
  have ht_pos : 0 < t := div_pos (by positivity) hden_pos
  have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
    (shiftedNormLoss b) (b + t • y) y
  rw [hc_eq, innerₗ_apply_apply, shiftedNormLoss_apply, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg ht_pos.le, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
  have hprod : t * ‖y‖ ^ 2 - t * ‖y‖ = max (c - ⟪b, y⟫) 0 + 1 := by
    calc t * ‖y‖ ^ 2 - t * ‖y‖
        = t * (‖y‖ * (‖y‖ - 1)) := by ring
      _ = max (c - ⟪b, y⟫) 0 + 1 := div_mul_cancel₀ _ hden_pos.ne'
  linarith [le_max_left (c - ⟪b, y⟫) 0]

/-- Closed-form Fenchel conjugate of `shiftedNormLoss b` on `EuclideanSpace ℝ (Fin n)`:
`g⋆(y) = ⟪b, y⟫` if `‖y‖ ≤ 1`, and `⊤` otherwise. -/
theorem fenchelConjugate_shiftedNormLoss {n : ℕ} (b y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (shiftedNormLoss b) y =
      by classical exact if ‖y‖ ≤ 1 then ((⟪b, y⟫ : ℝ) : EReal) else ⊤ := by
  classical
  by_cases hy : ‖y‖ ≤ 1
  · rw [ite_eq_left hy, fenchelConjugate_shiftedNormLoss_of_norm_le_one b hy]
  · rw [ite_eq_right hy, fenchelConjugate_shiftedNormLoss_of_one_lt_norm b (not_le.1 hy)]

@[simp, grind =]
theorem fenchelConjugate_shiftedNormLoss_ne_top_iff {n : ℕ}
    (b y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (shiftedNormLoss b) y ≠ ⊤ ↔
      ‖y‖ ≤ 1 := by
  rw [fenchelConjugate_shiftedNormLoss b y]
  classical
  by_cases hy : ‖y‖ ≤ 1 <;> simp [hy]

/-- The Fenchel conjugate of `shiftedNormLoss b` is `0`-strongly convex (convex). -/
theorem isStronglyConvexWith_zero_fenchelConjugate_shiftedNormLoss {n : ℕ}
    (b : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.IsStronglyConvexWith 0
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (shiftedNormLoss b)) :=
  VariationalAnalysis.isStronglyConvexWith_zero_iff.2
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (shiftedNormLoss b))

/-- Full-space domain difference and Slater qualification `0 ∈ ri(dom(g) - K dom(f))` for
`elasticNetReg` and `shiftedNormLoss`. -/
theorem slater_elasticNet_shiftedNormLoss {p n : ℕ} (lam ρ : ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (K : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    {u : EuclideanSpace ℝ (Fin n) | shiftedNormLoss b u ≠ ⊤} -
        K '' {x : EuclideanSpace ℝ (Fin p) | elasticNetReg lam ρ x ≠ ⊤} = Set.univ ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ intrinsicInterior ℝ
        ({u : EuclideanSpace ℝ (Fin n) | shiftedNormLoss b u ≠ ⊤} -
          K '' {x : EuclideanSpace ℝ (Fin p) | elasticNetReg lam ρ x ≠ ⊤}) := by
  have huniv : {u : EuclideanSpace ℝ (Fin n) | shiftedNormLoss b u ≠ ⊤} -
      K '' {x : EuclideanSpace ℝ (Fin p) | elasticNetReg lam ρ x ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall fun y ↦
      ⟨y, shiftedNormLoss_ne_top b y, 0, ⟨0, elasticNetReg_ne_top lam ρ 0, K.map_zero⟩, sub_zero y⟩
  refine ⟨huniv, ?_⟩
  rw [huniv, TauCeti.intrinsicInterior_univ]
  exact mem_univ 0

/-- Global primal attainment for square-root LASSO (`ρ = 0`) and elastic-net square-root regression
(`ρ > 0`) whenever `0 < lam` and `0 ≤ ρ`. -/
theorem exists_isMinOn_elasticNet_shiftedNormLoss {p n : ℕ} {lam ρ : ℝ}
    (hlam : 0 < lam) (hρ : 0 ≤ ρ) (b : EuclideanSpace ℝ (Fin n))
    (K : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ xStar : EuclideanSpace ℝ (Fin p),
      IsMinOn (primalObj (elasticNetReg lam ρ) (shiftedNormLoss b) K) Set.univ xStar := by
  let obj : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun x ↦ ‖K x - b‖ + lam * EuclideanSpace.l1Norm x + ρ / 2 * ‖x‖ ^ 2
  have hcont : Continuous obj :=
    ((continuous_norm.comp (K.continuous.sub continuous_const)).add
      (continuous_const.mul EuclideanSpace.continuous_l1Norm)).add
      (continuous_const.mul (continuous_norm.pow 2))
  let S : Set (EuclideanSpace ℝ (Fin p)) := {x | obj x ≤ obj 0}
  have hS_closed : IsClosed S := isClosed_le hcont continuous_const
  have hS_sub : S ⊆ closedBall 0 (obj 0 / lam) := fun x hx ↦ by
    rw [mem_closedBall_zero_iff, le_div_iff₀' hlam]
    have h1 : lam * ‖x‖ ≤ lam * EuclideanSpace.l1Norm x :=
      mul_le_mul_of_nonneg_left (EuclideanSpace.norm_le_l1Norm x) hlam.le
    have h2 : 0 ≤ ‖K x - b‖ := norm_nonneg _
    have h3 : 0 ≤ ρ / 2 * ‖x‖ ^ 2 := mul_nonneg (div_nonneg hρ zero_le_two) (sq_nonneg _)
    change ‖K x - b‖ + lam * EuclideanSpace.l1Norm x + ρ / 2 * ‖x‖ ^ 2 ≤ obj 0 at hx
    linarith
  have hS_compact : IsCompact S := (isCompact_closedBall 0 (obj 0 / lam)).of_isClosed_subset
    hS_closed hS_sub
  obtain ⟨xStar, hxStar_S, hmin_S⟩ :=
    hS_compact.exists_isMinOn ⟨0, show obj 0 ≤ obj 0 from le_rfl⟩ hcont.continuousOn
  refine ⟨xStar, fun x _ ↦ ?_⟩
  change primalObj (elasticNetReg lam ρ) (shiftedNormLoss b) K xStar ≤
    primalObj (elasticNetReg lam ρ) (shiftedNormLoss b) K x
  rw [primalObj_elasticNetReg_shiftedNormLoss, primalObj_elasticNetReg_shiftedNormLoss,
    EReal.coe_le_coe_iff]
  change obj xStar ≤ obj x
  by_cases hx : obj x ≤ obj 0
  · exact hmin_S hx
  · exact le_trans (show obj xStar ≤ obj 0 from hxStar_S) (le_of_not_ge hx)

/-- Existence of a primal-dual saddle point `(xStar, yStar)` for the representative nonsmooth
composite model (`0 < lam`, `0 ≤ ρ`, covering both square-root LASSO at `ρ = 0` and elastic-net
square-root regression at `ρ > 0`). -/
theorem exists_isSaddlePoint_elasticNet_shiftedNormLoss {p n : ℕ} {lam ρ : ℝ}
    (hlam : 0 < lam) (hρ : 0 ≤ ρ) (b : EuclideanSpace ℝ (Fin n))
    (K : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ (xStar : EuclideanSpace ℝ (Fin p)) (yStar : EuclideanSpace ℝ (Fin n)),
      IsSaddlePoint (elasticNetReg lam ρ) (shiftedNormLoss b) K xStar yStar := by
  obtain ⟨xStar, hmin⟩ := exists_isMinOn_elasticNet_shiftedNormLoss hlam hρ b K
  obtain ⟨yStar, hsp⟩ := exists_isSaddlePoint_of_slater
    (inGamma0_elasticNetReg hlam.le hρ)
    (inGamma0_shiftedNormLoss b)
    (slater_elasticNet_shiftedNormLoss lam ρ b K).2
    (elasticNetReg_ne_top lam ρ xStar)
    (shiftedNormLoss_ne_top b (K xStar))
    hmin
  exact ⟨xStar, yStar, hsp⟩

end ElasticNetSqrtLasso

/-! ### Bounded-Domain Quadratic and Huber-Conjugate Composite Model -/

section QuadBallNormed

variable {H : Type*} [NormedAddCommGroup H]

/-- Ball-constrained quadratic functional on `H`: `(μ / 2) ‖x‖²` for `‖x‖ ≤ R`, and `⊤` outside
the closed ball of radius `R`. -/
def quadBallIndicator (μ R : ℝ) (x : H) : EReal :=
  by classical exact if ‖x‖ ≤ R then ((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `quadBallIndicator`. -/
theorem quadBallIndicator_def (μ R : ℝ) (x : H) :
    quadBallIndicator μ R x =
      @ite EReal (‖x‖ ≤ R) (Classical.propDecidable _)
        ((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ⊤ := by rfl

@[simp, grind =]
theorem quadBallIndicator_of_le (μ : ℝ) {R : ℝ} {x : H} (hx : ‖x‖ ≤ R) :
    quadBallIndicator μ R x = ((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rw [quadBallIndicator_def]
  exact ite_eq_left hx

@[simp, grind =]
theorem quadBallIndicator_of_lt (μ : ℝ) {R : ℝ} {x : H} (hx : R < ‖x‖) :
    quadBallIndicator μ R x = ⊤ := by
  rw [quadBallIndicator_def]
  exact ite_eq_right (not_le.2 hx)

/-- `quadBallIndicator` never takes the value `⊥`. -/
theorem quadBallIndicator_ne_bot (μ R : ℝ) (x : H) :
    quadBallIndicator μ R x ≠ ⊥ := by
  by_cases hx : ‖x‖ ≤ R
  · rw [quadBallIndicator_of_le μ hx]
    exact EReal.coe_ne_bot _
  · rw [quadBallIndicator_of_lt μ (not_le.1 hx)]
    exact top_ne_bot

@[simp, grind =]
theorem quadBallIndicator_ne_top_iff {μ R : ℝ} {x : H} :
    quadBallIndicator μ R x ≠ ⊤ ↔ ‖x‖ ≤ R := by
  by_cases hx : ‖x‖ ≤ R
  · rw [quadBallIndicator_of_le μ hx]
    exact iff_of_true (EReal.coe_ne_top _) hx
  · rw [quadBallIndicator_of_lt μ (not_le.1 hx)]
    exact iff_of_false (not_not_intro rfl) hx

/-- When `0 ≤ R`, `quadBallIndicator μ R` vanishes at the origin. -/
theorem quadBallIndicator_zero (μ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    quadBallIndicator μ R (0 : H) = 0 := by
  have h0 : ‖(0 : H)‖ ≤ R := by simpa only [norm_zero] using hR
  rw [quadBallIndicator_of_le μ h0, norm_zero, sq, mul_zero, mul_zero, EReal.coe_zero]

/-- When `0 ≤ R`, the origin lies in the effective domain of `quadBallIndicator μ R`. -/
theorem quadBallIndicator_zero_mem (μ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    quadBallIndicator μ R (0 : H) ≠ ⊤ := by
  rw [quadBallIndicator_zero μ hR]
  exact EReal.coe_ne_top 0

end QuadBallNormed

section QuadBallInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For every `μ, R : ℝ`, `quadBallIndicator μ R` is `μ`-strongly convex on `H`. -/
theorem isStronglyConvexWith_quadBallIndicator (μ R : ℝ) :
    VariationalAnalysis.IsStronglyConvexWith μ (quadBallIndicator (H := H) μ R) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn (quadBallIndicator_ne_bot μ R),
    strongConvexOn_iff_convex]
  have hdom : {x : H | quadBallIndicator μ R x ≠ ⊤} = closedBall (0 : H) R := by
    ext x
    simp
  rw [hdom]
  refine (convexOn_const (0 : ℝ) (convex_closedBall (0 : H) R)).congr fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff] at hx
  rw [quadBallIndicator_of_le μ hx, EReal.toReal_coe, sub_self]

/-- When `0 ≤ μ` and `0 ≤ R`, `quadBallIndicator μ R` belongs to
`VariationalAnalysis.InGamma0` (proper, lower semicontinuous, and convex). -/
theorem inGamma0_quadBallIndicator {μ R : ℝ} (hμ : 0 ≤ μ) (hR : 0 ≤ R) :
    VariationalAnalysis.InGamma0 (quadBallIndicator (H := H) μ R) := by
  refine VariationalAnalysis.inGamma0_iff.2
    ⟨⟨quadBallIndicator_ne_bot μ R, 0, quadBallIndicator_zero_mem μ hR⟩, ?_,
      (isStronglyConvexWith_quadBallIndicator μ R).convex_epigraph hμ⟩
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | top =>
    have huniv : quadBallIndicator (H := H) μ R ⁻¹' Iic ⊤ = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ show quadBallIndicator μ R _ ≤ ⊤ from le_top
    rw [huniv]
    exact isClosed_univ
  | bot =>
    have hempty : quadBallIndicator (H := H) μ R ⁻¹' Iic ⊥ = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦
        quadBallIndicator_ne_bot μ R x (le_bot_iff.1 hx)
    rw [hempty]
    exact isClosed_empty
  | coe r =>
    have hset : quadBallIndicator (H := H) μ R ⁻¹' Iic (r : EReal) =
        closedBall (0 : H) R ∩ {x : H | μ / 2 * ‖x‖ ^ 2 ≤ r} := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq]
      by_cases hx : ‖x‖ ≤ R
      · rw [quadBallIndicator_of_le μ hx, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
      · rw [quadBallIndicator_of_lt μ (not_le.1 hx)]
        exact iff_of_false (not_le_of_gt (EReal.coe_lt_top r)) fun h ↦ hx h.1
    rw [hset]
    exact isClosed_closedBall.inter
      (isClosed_le (continuous_const.mul (continuous_norm.pow 2)) continuous_const)

/-- When `0 ≤ μ`, the Fenchel conjugate of `quadBallIndicator μ R` is bounded above by
`z ↦ R * ‖z‖`. -/
theorem fenchelConjugate_quadBallIndicator_le_mul_norm {μ : ℝ} (hμ : 0 ≤ μ) (R : ℝ) (z : H) :
    TauCeti.fenchelConjugate (innerₗ H) (quadBallIndicator μ R) z ≤
      ((R * ‖z‖ : ℝ) : EReal) := by
  refine TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_
  by_cases hx : ‖x‖ ≤ R
  · rw [innerₗ_apply_apply, quadBallIndicator_of_le μ hx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hq : 0 ≤ μ / 2 * ‖x‖ ^ 2 := mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg _)
    have hcs : ⟪x, z⟫ ≤ R * ‖z‖ :=
      (real_inner_le_norm x z).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg z))
    linarith
  · rw [quadBallIndicator_of_lt μ (not_le.1 hx), EReal.sub_top]
    exact bot_le

/-- When `0 ≤ μ` and `R : ℝ≥0`, the Fenchel conjugate of `quadBallIndicator μ R` has full
effective domain (`≠ ⊤` everywhere). -/
theorem fenchelConjugate_quadBallIndicator_ne_top {μ : ℝ} (hμ : 0 ≤ μ) (R : ℝ≥0) (z : H) :
    TauCeti.fenchelConjugate (innerₗ H) (quadBallIndicator μ (R : ℝ)) z ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _)
    (fenchelConjugate_quadBallIndicator_le_mul_norm hμ (R : ℝ) z)

private lemma fenchelConjugate_quadBallIndicator_le_add_norm_sub (μ : ℝ) (R : ℝ≥0)
    (z₁ z₂ : H) :
    TauCeti.fenchelConjugate (innerₗ H) (quadBallIndicator μ (R : ℝ)) z₁ ≤
      TauCeti.fenchelConjugate (innerₗ H) (quadBallIndicator μ (R : ℝ)) z₂ +
        (((R : ℝ) * ‖z₁ - z₂‖ : ℝ) : EReal) := by
  refine TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_
  by_cases hx : ‖x‖ ≤ (R : ℝ)
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ H) (quadBallIndicator μ (R : ℝ)) x z₂
    rw [innerₗ_apply_apply, quadBallIndicator_of_le μ hx, ← EReal.coe_sub] at hsub
    rw [innerₗ_apply_apply, quadBallIndicator_of_le μ hx, ← EReal.coe_sub]
    have hcs : ⟪x, z₁⟫ - μ / 2 * ‖x‖ ^ 2 ≤
        (⟪x, z₂⟫ - μ / 2 * ‖x‖ ^ 2) + (R : ℝ) * ‖z₁ - z₂‖ := by
      have hid : ⟪x, z₁⟫ - ⟪x, z₂⟫ = ⟪x, z₁ - z₂⟫ := (inner_sub_right x z₁ z₂).symm
      have hle : ⟪x, z₁ - z₂⟫ ≤ (R : ℝ) * ‖z₁ - z₂‖ :=
        (real_inner_le_norm x (z₁ - z₂)).trans
          (mul_le_mul_of_nonneg_right hx (norm_nonneg (z₁ - z₂)))
      linarith
    exact (EReal.coe_le_coe_iff.2 hcs).trans
      (by rw [EReal.coe_add]; exact add_le_add_left hsub _)
  · rw [quadBallIndicator_of_lt μ (not_le.1 hx), EReal.sub_top]
    exact bot_le

/-- When `0 ≤ μ` and `R : ℝ≥0`, the real-valued Fenchel conjugate of `quadBallIndicator μ R` is
globally `R`-Lipschitz on `H`. -/
theorem lipschitzWith_toReal_fenchelConjugate_quadBallIndicator {μ : ℝ} (hμ : 0 ≤ μ)
    (R : ℝ≥0) :
    LipschitzWith R (fun z : H ↦
      (TauCeti.fenchelConjugate (innerₗ H) (quadBallIndicator μ (R : ℝ)) z).toReal) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  have ht₁ := fenchelConjugate_quadBallIndicator_ne_top hμ R z₁
  have ht₂ := fenchelConjugate_quadBallIndicator_ne_top hμ R z₂
  have hb₁ := TauCeti.fenchelConjugate_ne_bot (innerₗ H)
    (quadBallIndicator_zero_mem μ R.coe_nonneg) z₁
  have hb₂ := TauCeti.fenchelConjugate_ne_bot (innerₗ H)
    (quadBallIndicator_zero_mem μ R.coe_nonneg) z₂
  have h12 := fenchelConjugate_quadBallIndicator_le_add_norm_sub μ R z₁ z₂
  have h21 := fenchelConjugate_quadBallIndicator_le_add_norm_sub μ R z₂ z₁
  rw [← EReal.coe_toReal ht₁ hb₁, ← EReal.coe_toReal ht₂ hb₂, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h12
  rw [← EReal.coe_toReal ht₂ hb₂, ← EReal.coe_toReal ht₁ hb₁, ← EReal.coe_add,
    EReal.coe_le_coe_iff, norm_sub_rev z₂ z₁] at h21
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Huber-like conjugate loss `huberBallLoss μg Mg y = (quadBallIndicator μg Mg)⋆(y)` on `H`. -/
def huberBallLoss (μg : ℝ) (Mg : ℝ≥0) (y : H) : EReal :=
  TauCeti.fenchelConjugate (innerₗ H) (quadBallIndicator μg (Mg : ℝ)) y

/-- Definitional unfolding of `huberBallLoss`. -/
theorem huberBallLoss_def (μg : ℝ) (Mg : ℝ≥0) (y : H) :
    huberBallLoss μg Mg y =
      TauCeti.fenchelConjugate (innerₗ H) (quadBallIndicator μg (Mg : ℝ)) y := by rfl

/-- `huberBallLoss` never takes the value `⊥`. -/
theorem huberBallLoss_ne_bot (μg : ℝ) (Mg : ℝ≥0) (u : H) :
    huberBallLoss μg Mg u ≠ ⊥ := by
  rw [huberBallLoss_def]
  exact TauCeti.fenchelConjugate_ne_bot (innerₗ H)
    (quadBallIndicator_zero_mem μg Mg.coe_nonneg) u

/-- When `0 ≤ μg`, `huberBallLoss μg Mg` is finite everywhere (`≠ ⊤`). -/
theorem huberBallLoss_ne_top {μg : ℝ} (hμg : 0 ≤ μg) (Mg : ℝ≥0) (u : H) :
    huberBallLoss μg Mg u ≠ ⊤ := by
  rw [huberBallLoss_def]
  exact fenchelConjugate_quadBallIndicator_ne_top hμg Mg u

/-- When `0 ≤ μg`, `huberBallLoss μg Mg` belongs to `VariationalAnalysis.InGamma0`
(proper, lower semicontinuous, and convex) on `H`. -/
theorem inGamma0_huberBallLoss {μg : ℝ} (hμg : 0 ≤ μg) (Mg : ℝ≥0) :
    VariationalAnalysis.InGamma0 (huberBallLoss (H := H) μg Mg) := by
  refine VariationalAnalysis.inGamma0_iff.2
    ⟨⟨huberBallLoss_ne_bot μg Mg, 0, huberBallLoss_ne_top hμg Mg 0⟩, ?_, ?_⟩
  · rw [funext (huberBallLoss_def μg Mg)]
    exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (quadBallIndicator μg (Mg : ℝ))
  · rw [funext (huberBallLoss_def μg Mg)]
    exact TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) (quadBallIndicator μg (Mg : ℝ))

/-- When `0 ≤ μg`, the real-valued Huber-like loss `u ↦ (huberBallLoss μg Mg u).toReal` is
globally `Mg`-Lipschitz on `H`. -/
theorem lipschitzWith_toReal_huberBallLoss {μg : ℝ} (hμg : 0 ≤ μg) (Mg : ℝ≥0) :
    LipschitzWith Mg (fun u : H ↦ (huberBallLoss μg Mg u).toReal) := by
  rw [funext fun u ↦ congrArg EReal.toReal (huberBallLoss_def μg Mg u)]
  exact lipschitzWith_toReal_fenchelConjugate_quadBallIndicator hμg Mg

end QuadBallInnerProduct

section QuadBallHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a real Hilbert space `H`, for `0 ≤ μg` and `Mg : ℝ≥0`, the Fenchel conjugate of
`huberBallLoss μg Mg` recovers `quadBallIndicator μg Mg` by Fenchel–Moreau biconjugation. -/
theorem fenchelConjugate_huberBallLoss {μg : ℝ} (hμg : 0 ≤ μg) (Mg : ℝ≥0) :
    TauCeti.fenchelConjugate (innerₗ H) (huberBallLoss μg Mg) =
      quadBallIndicator μg (Mg : ℝ) := by
  rw [funext (huberBallLoss_def μg Mg)]
  exact (inGamma0_quadBallIndicator hμg Mg.coe_nonneg).biconjugate_eq

/-- On a real Hilbert space `H`, for `0 ≤ μg`, `y` lies in the effective domain of
`(huberBallLoss μg Mg)⋆` if and only if `‖y‖ ≤ Mg`. -/
theorem fenchelConjugate_huberBallLoss_ne_top_iff {μg : ℝ} (hμg : 0 ≤ μg) (Mg : ℝ≥0) (y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (huberBallLoss μg Mg) y ≠ ⊤ ↔ ‖y‖ ≤ (Mg : ℝ) := by
  rw [fenchelConjugate_huberBallLoss hμg Mg, quadBallIndicator_ne_top_iff]

/-- On a real Hilbert space `H`, for `0 ≤ μg` and `Mg : ℝ≥0`, the Fenchel conjugate of
`huberBallLoss μg Mg` is `μg`-strongly convex. -/
theorem isStronglyConvexWith_fenchelConjugate_huberBallLoss {μg : ℝ} (hμg : 0 ≤ μg) (Mg : ℝ≥0) :
    VariationalAnalysis.IsStronglyConvexWith μg
      (TauCeti.fenchelConjugate (innerₗ H) (huberBallLoss (H := H) μg Mg)) := by
  rw [fenchelConjugate_huberBallLoss hμg Mg]
  exact isStronglyConvexWith_quadBallIndicator μg (Mg : ℝ)

end QuadBallHilbert

section QuadBallSaddleExistence

/-- Full-space domain difference and Slater qualification `0 ∈ ri(dom(g) - K dom(f))` for
`quadBallIndicator μf Mf` and `huberBallLoss μg Mg` when `0 ≤ μg`. -/
theorem slater_quadBallIndicator_huberBallLoss {p n : ℕ} (μf : ℝ) {μg : ℝ} (hμg : 0 ≤ μg)
    (Mf Mg : ℝ≥0) (K : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    {u : EuclideanSpace ℝ (Fin n) | huberBallLoss μg Mg u ≠ ⊤} -
        K '' {x : EuclideanSpace ℝ (Fin p) | quadBallIndicator μf (Mf : ℝ) x ≠ ⊤} = Set.univ ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ intrinsicInterior ℝ
        ({u : EuclideanSpace ℝ (Fin n) | huberBallLoss μg Mg u ≠ ⊤} -
          K '' {x : EuclideanSpace ℝ (Fin p) | quadBallIndicator μf (Mf : ℝ) x ≠ ⊤}) := by
  have huniv : {u : EuclideanSpace ℝ (Fin n) | huberBallLoss μg Mg u ≠ ⊤} -
      K '' {x : EuclideanSpace ℝ (Fin p) | quadBallIndicator μf (Mf : ℝ) x ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall fun y ↦
      ⟨y, huberBallLoss_ne_top hμg Mg y, 0,
        ⟨0, quadBallIndicator_zero_mem μf Mf.coe_nonneg, K.map_zero⟩, sub_zero y⟩
  refine ⟨huniv, ?_⟩
  rw [huniv, TauCeti.intrinsicInterior_univ]
  exact mem_univ 0

/-- Global primal attainment on `EuclideanSpace ℝ (Fin p)` for the composite model
`f = quadBallIndicator μf Mf` and `g = huberBallLoss μg Mg` when `0 ≤ μg`. -/
theorem exists_isMinOn_quadBallIndicator_huberBallLoss {p n : ℕ} (μf : ℝ) {μg : ℝ}
    (hμg : 0 ≤ μg) (Mf Mg : ℝ≥0)
    (K : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ xStar : EuclideanSpace ℝ (Fin p),
      ‖xStar‖ ≤ (Mf : ℝ) ∧
        IsMinOn (primalObj (quadBallIndicator μf (Mf : ℝ)) (huberBallLoss μg Mg) K)
          Set.univ xStar := by
  let obj : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun x ↦ μf / 2 * ‖x‖ ^ 2 + (huberBallLoss μg Mg (K x)).toReal
  have hcont : Continuous obj :=
    (continuous_const.mul (continuous_norm.pow 2)).add
      ((lipschitzWith_toReal_huberBallLoss hμg Mg).continuous.comp K.continuous)
  obtain ⟨xStar, hxStar_B, hmin_B⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) (Mf : ℝ)).exists_isMinOn
      ⟨0, mem_closedBall_self Mf.coe_nonneg⟩ hcont.continuousOn
  have hxStar_norm : ‖xStar‖ ≤ (Mf : ℝ) := mem_closedBall_zero_iff.1 hxStar_B
  have hval {x : EuclideanSpace ℝ (Fin p)} (hx : ‖x‖ ≤ (Mf : ℝ)) :
      primalObj (quadBallIndicator μf (Mf : ℝ)) (huberBallLoss μg Mg) K x =
        ((obj x : ℝ) : EReal) := by
    rw [primalObj_apply, quadBallIndicator_of_le μf hx,
      ← EReal.coe_toReal (huberBallLoss_ne_top hμg Mg (K x)) (huberBallLoss_ne_bot μg Mg (K x)),
      ← EReal.coe_add]
  refine ⟨xStar, hxStar_norm, fun x _ ↦ ?_⟩
  change primalObj (quadBallIndicator μf (Mf : ℝ)) (huberBallLoss μg Mg) K xStar ≤
    primalObj (quadBallIndicator μf (Mf : ℝ)) (huberBallLoss μg Mg) K x
  rw [hval hxStar_norm]
  by_cases hx : ‖x‖ ≤ (Mf : ℝ)
  · rw [hval hx, EReal.coe_le_coe_iff]
    exact hmin_B (mem_closedBall_zero_iff.2 hx)
  · rw [primalObj_apply, quadBallIndicator_of_lt μf (not_le.1 hx),
      EReal.top_add_of_ne_bot (huberBallLoss_ne_bot μg Mg (K x))]
    exact le_top

/-- Joint primal-dual saddle-point existence for `quadBallIndicator μf Mf` and
`huberBallLoss μg Mg` on `EuclideanSpace ℝ (Fin p)` and `EuclideanSpace ℝ (Fin n)` for any
`0 ≤ μf`, `0 ≤ μg`, `Mf, Mg : ℝ≥0`, and continuous linear operator `K`. -/
theorem exists_isSaddlePoint_quadBallIndicator_huberBallLoss {p n : ℕ} {μf μg : ℝ}
    (hμf : 0 ≤ μf) (hμg : 0 ≤ μg) (Mf Mg : ℝ≥0)
    (K : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ (xStar : EuclideanSpace ℝ (Fin p)) (yStar : EuclideanSpace ℝ (Fin n)),
      IsSaddlePoint (quadBallIndicator μf (Mf : ℝ)) (huberBallLoss μg Mg) K xStar yStar := by
  obtain ⟨xStar, hxStar_norm, hmin⟩ :=
    exists_isMinOn_quadBallIndicator_huberBallLoss μf hμg Mf Mg K
  obtain ⟨yStar, hsp⟩ := exists_isSaddlePoint_of_slater
    (inGamma0_quadBallIndicator hμf Mf.coe_nonneg)
    (inGamma0_huberBallLoss hμg Mg)
    (slater_quadBallIndicator_huberBallLoss μf hμg Mf Mg K).2
    (quadBallIndicator_ne_top_iff.2 hxStar_norm)
    (huberBallLoss_ne_top hμg Mg (K xStar))
    hmin
  exact ⟨xStar, yStar, hsp⟩

end QuadBallSaddleExistence

end Papers.arxiv_2104_01314

end
