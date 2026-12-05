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

public import Papers.arxiv_2104_01314.Algorithm
public import Papers.arxiv_2104_01314.Models

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Sublinear $O(1/k)$ and $O(1/k^2)$ Convergence Rates of ASGARD+ and Composite Applications

Formalization of Sections 3.2, 3.3, and 4 (together with restricted-Lipschitz domain sharpness
counterexamples) of Quoc Tran-Dinh, *A Unified Convergence Rate Analysis of The Accelerated
Smoothed Gap Reduction Algorithm* (`arXiv:2104.01314v2`).

## Main declarations

* **Case 1 — General convex $O(1/k)$ convergence (`μf = μg = 0`, `τ = asgardCubicTau`)**:
  `Papers.arxiv_2104_01314.asgardCubicTau_param_cond`,
  `Papers.arxiv_2104_01314.asgardLyapunov_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.saddleLagrangian_sub_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.erealGapFunc_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.gapFunc_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.gapFunc_nonneg_and_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.toReal_primalObj_sub_asgardCubicTau_le_of_slater`,
  `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardCubicTau_le`.
* **Case 2 — Strongly convex $O(1/k^2)$ convergence (`0 < μf`, `μg = 0`, `τ = asgardQuadTau 1`)**:
  `Papers.arxiv_2104_01314.asgardQuadTau_param_cond_of_sharp`,
  `Papers.arxiv_2104_01314.asgardQuadTau_param_cond`,
  `Papers.arxiv_2104_01314.asgardLyapunov_asgardQuadTau_le_of_sharp`,
  `Papers.arxiv_2104_01314.asgardLyapunov_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.saddleLagrangian_sub_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.erealGapFunc_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.gapFunc_asgardQuadTau_le_of_sharp`,
  `Papers.arxiv_2104_01314.gapFunc_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.gapFunc_nonneg_and_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardQuadTau_le_of_sharp`,
  `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardQuadTau_le_of_sharp`,
  `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardQuadTau_le_of_lipschitzWith`.
* **Restricted-domain Lipschitz counterexamples**:
  `Papers.arxiv_2104_01314.erratum_restricted_lipschitz_primal_infinite`,
  `Papers.arxiv_2104_01314.erratum_restricted_lipschitz_dual_infinite`.
* **Composite regression applications and joint three-criterion witness**:
  `Papers.arxiv_2104_01314.sqrtLasso_primal_rate`,
  `Papers.arxiv_2104_01314.elasticNetSqrtLasso_primal_rate`,
  `Papers.arxiv_2104_01314.joint_sublinear_rates_quadBallIndicator_shiftedNormLoss`.

## Source correspondence

Anchored to `OptLetter2021_Revision_June.tex` (`arXiv:2104.01314v2`):
* `\label{subsec:general_cvx_ccv}`, `\eqref{eq:main_result1}`,
  `\eqref{eq:main_result1b}`, `\eqref{eq:main_result1c}`, `\eqref{eq:proof_th1_01}` (Section 3.2,
  lines 480–559): `Papers.arxiv_2104_01314.asgardCubicTau_param_cond`,
  `Papers.arxiv_2104_01314.asgardLyapunov_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.saddleLagrangian_sub_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.erealGapFunc_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.gapFunc_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.gapFunc_nonneg_and_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardCubicTau_le`,
  `Papers.arxiv_2104_01314.toReal_primalObj_sub_asgardCubicTau_le_of_slater`,
  `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardCubicTau_le`.
* `\label{subsect:f_or_gstar_strongly_convex}`,
  `\eqref{eq:main_est300}`, `\eqref{eq:main_est300b}`, `\eqref{eq:main_est300c}` (Section 3.3,
  lines 562–630): `Papers.arxiv_2104_01314.asgardQuadTau_param_cond_of_sharp`,
  `Papers.arxiv_2104_01314.asgardQuadTau_param_cond`,
  `Papers.arxiv_2104_01314.asgardLyapunov_asgardQuadTau_le_of_sharp`,
  `Papers.arxiv_2104_01314.asgardLyapunov_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.saddleLagrangian_sub_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.erealGapFunc_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.gapFunc_asgardQuadTau_le_of_sharp`,
  `Papers.arxiv_2104_01314.gapFunc_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.gapFunc_nonneg_and_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardQuadTau_le_of_sharp`,
  `Papers.arxiv_2104_01314.toReal_primalObj_sub_primalOptVal_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardQuadTau_le_of_sharp`,
  `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardQuadTau_le`,
  `Papers.arxiv_2104_01314.toReal_dualObj_sub_dualOptVal_asgardQuadTau_le_of_lipschitzWith`.
* `\label{sec:num_exp}`, `\eqref{eq:LAD}` (Section 4, lines 719–809):
  `Papers.arxiv_2104_01314.sqrtLasso_primal_rate`,
  `Papers.arxiv_2104_01314.elasticNetSqrtLasso_primal_rate`,
  `Papers.arxiv_2104_01314.joint_sublinear_rates_quadBallIndicator_shiftedNormLoss`.

## Formalization Notes

* In `\label{th:convergence1}`(b)–(c) and `\label{th:convergence_1a}`(b)–(c) (`lines 497–505` and
  `584–593` of `arXiv:2104.01314v2`), the hypotheses state Lipschitz continuity of `g` on `dom(g)`
  (respectively `f⋆` on `dom(f⋆)`). Because the primal iterate `x^k` satisfies `x^k ∈ dom(f)` via
  `\prox_{f / L_{k-1}}` without enforcing `K x^k ∈ dom(g)`, and the averaged dual iterate `ỹ^k`
  satisfies `ỹ^k ∈ dom(g⋆)` without enforcing `-K⋆ ỹ^k ∈ dom(f⋆)` when `μ_f = 0`, Lipschitz
  continuity restricted to a proper effective domain allows `F(x^k) = +∞` (`k = 1`) in both Case 1
  and Case 2 (`Papers.arxiv_2104_01314.erratum_restricted_lipschitz_primal_infinite`) and
  `D(ỹ^k) = +∞` (`k = 1`) in Case 1
  (`Papers.arxiv_2104_01314.erratum_restricted_lipschitz_dual_infinite`) while every standing and
  local assumption holds. Requiring full-domain finiteness (`dom(g) = F`, and `dom(f⋆) = E` when
  `μ_f = 0`; for `μ_f > 0`, `dom(f⋆) = E` holds automatically by strong convexity) repairs all
  bounds.
-/

public section

noncomputable section

open Bornology Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2104_01314

/-! ### Shared Gap Helpers -/

section GapHelpers

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma erealGapFunc_le_of_pointwise {f : E → EReal} {g : F → EReal} {K : E →L[ℝ] F}
    {X : Set E} {Y : Set F} {xBar : E} {yBar : F} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (φ : E → ℝ) (ψ : F → ℝ)
    (hpt : ∀ x ∈ X, ∀ y ∈ Y,
      saddleLagrangian f g K xBar y - saddleLagrangian f g K x yBar ≤ a * φ x + b * ψ y) :
    erealGapFunc f g K X Y xBar yBar ≤
      (a : EReal) * (⨆ x ∈ X, (φ x : EReal)) + (b : EReal) * (⨆ y ∈ Y, (ψ y : EReal)) := by
  rw [erealGapFunc_def]
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
  have hx_sup : (φ x : EReal) ≤ ⨆ z ∈ X, (φ z : EReal) := le_biSup (fun z ↦ (φ z : EReal)) hx
  have hy_sup : (ψ y : EReal) ≤ ⨆ z ∈ Y, (ψ z : EReal) := le_biSup (fun z ↦ (ψ z : EReal)) hy
  calc ((saddleLagrangian f g K xBar y - saddleLagrangian f g K x yBar : ℝ) : EReal)
      ≤ ((a * φ x + b * ψ y : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (hpt x hx y hy)
    _ = (a : EReal) * (φ x : EReal) + (b : EReal) * (ψ y : EReal) := by
        rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
    _ ≤ (a : EReal) * (⨆ z ∈ X, (φ z : EReal)) + (b : EReal) * (⨆ z ∈ Y, (ψ z : EReal)) :=
        add_le_add (mul_le_mul_of_nonneg_left hx_sup (EReal.coe_nonneg.2 ha))
          (mul_le_mul_of_nonneg_left hy_sup (EReal.coe_nonneg.2 hb))

private lemma zero_le_gapFunc_of_pointwise {f : E → EReal} {g : F → EReal} {K : E →L[ℝ] F}
    {X : Set E} {Y : Set F} (hXb : IsBounded X) (hYb : IsBounded Y)
    {x₀ xBar : E} {yDot yBar : F} (hxBar : xBar ∈ X) (hyBar : yBar ∈ Y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpt : ∀ x ∈ X, ∀ y ∈ Y,
      saddleLagrangian f g K xBar y - saddleLagrangian f g K x yBar ≤
        a * ‖x₀ - x‖ ^ 2 + b * ‖y - yDot‖ ^ 2) :
    0 ≤ gapFunc f g K X Y xBar yBar := by
  obtain ⟨rX, hrX⟩ := hXb.subset_closedBall x₀
  obtain ⟨rY, hrY⟩ := hYb.subset_closedBall yDot
  refine zero_le_gapFunc hxBar hyBar ⟨a * (max rX 0) ^ 2 + b * (max rY 0) ^ 2, ?_⟩
  rintro _ ⟨xTilde, hxTilde, yTilde, hyTilde, rfl⟩
  have hx_r : ‖x₀ - xTilde‖ ^ 2 ≤ (max rX 0) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_sub_rev]
    exact (mem_closedBall_iff_norm.1 (hrX hxTilde)).trans (le_max_left _ _)
  have hy_r : ‖yTilde - yDot‖ ^ 2 ≤ (max rY 0) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      ((mem_closedBall_iff_norm.1 (hrY hyTilde)).trans (le_max_left _ _)) 2
  linarith [hpt xTilde hxTilde yTilde hyTilde,
    mul_le_mul_of_nonneg_left hx_r ha, mul_le_mul_of_nonneg_left hy_r hb]

end GapHelpers

/-! ### Section 3.2 — Case 1: General Convex $O(1/k)$ Convergence -/

section Case1ParamCond

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Unified ASGARD+ parameter conditions at `μf = 0`, `μg = 0` for the cubic step-size sequence
`asgardCubicTau` and every step `1 ≤ j`. -/
theorem asgardCubicTau_param_cond (K : E →L[ℝ] F) {β₀ : ℝ} (hβ₀ : 0 < β₀) {j : ℕ} (hj : 1 ≤ j) :
    asgardL K 0 asgardCubicTau β₀ j * (asgardCubicTau j) ^ 2 ≤
        (asgardL K 0 asgardCubicTau β₀ (j - 1) + 0) * (1 - asgardCubicTau j) *
          (asgardCubicTau (j - 1)) ^ 2 + 0 * (1 - asgardCubicTau j) * asgardCubicTau j ∧
      (asgardL K 0 asgardCubicTau β₀ (j - 1) + 0) * asgardL K 0 asgardCubicTau β₀ j *
          (asgardCubicTau (j - 1)) ^ 2 ≤
        (asgardL K 0 asgardCubicTau β₀ (j - 1) + 0) *
            (asgardL K 0 asgardCubicTau β₀ j + 0) * asgardCubicTau j *
            (asgardCubicTau (j - 1)) ^ 2 +
          (asgardL K 0 asgardCubicTau β₀ j + 0) ^ 2 * (asgardCubicTau j) ^ 2 := by
  rcases j with _ | m
  · exact absurd hj (by omega)
  · simp only [Nat.add_sub_cancel, add_zero, zero_mul]
    have hβm : 0 < asgardBeta asgardCubicTau β₀ m :=
      asgardBeta_pos hβ₀ (fun i ↦ by linarith [asgardCubicTau_pos (i + 1)]) m
    have h1t : 0 < 1 + asgardCubicTau (m + 1) := by linarith [asgardCubicTau_pos (m + 1)]
    have hL_rel : asgardL K 0 asgardCubicTau β₀ (m + 1) =
        (1 + asgardCubicTau (m + 1)) * asgardL K 0 asgardCubicTau β₀ m := by
      rw [asgardL_def, asgardL_def, asgardBeta_succ, zero_add, zero_add]
      field_simp [hβm.ne', h1t.ne']
    have hcub := asgardCubicTau_one_add_mul_sq m
    rw [hL_rel]
    exact ⟨le_of_eq (by linear_combination asgardL K 0 asgardCubicTau β₀ m * hcub),
      le_of_eq (by
        linear_combination
          -(asgardL K 0 asgardCubicTau β₀ m) ^ 2 * (1 + asgardCubicTau (m + 1)) * hcub)⟩

end Case1ParamCond

section Case1GeneralConvex

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma half_asgardBeta_asgardCubicTau_pred_le {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {k : ℕ}
    (hk : 1 ≤ k) :
    asgardBeta asgardCubicTau β₀ (k - 1) / 2 ≤ β₀ / ((k : ℝ) + 1) := by
  have h := asgardBeta_asgardCubicTau_pred_le hβ₀ hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc asgardBeta asgardCubicTau β₀ (k - 1) / 2
      ≤ (2 * β₀ / ((k : ℝ) + 1)) / 2 := div_le_div_of_nonneg_right h zero_le_two
    _ = β₀ / ((k : ℝ) + 1) := by field_simp [hk1.ne']

/-- General convex Lyapunov rate bound: for proper closed convex `f` and `g`, `K ≠ 0`, `β₀ > 0`,
`x₀, x ∈ dom(f)`, `yTilde₀ ∈ dom(g⋆)`, and `1 ≤ k`,
`𝒱_k(x) ≤ ‖K‖ ^ 2 / (2 * β₀ * k) * ‖x₀ - x‖ ^ 2`. -/
theorem asgardLyapunov_asgardCubicTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {x : E} (hx : f x ≠ ⊤) :
    asgardLyapunov f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k x ≤
      ‖K‖ ^ 2 / (2 * β₀ * (k : ℝ)) * ‖x₀ - x‖ ^ 2 := by
  have hf_sc := VariationalAnalysis.isStronglyConvexWith_zero_iff.2 hf.convex_epigraph
  have hg_sc :=
    VariationalAnalysis.isStronglyConvexWith_zero_iff.2 hg.fenchelConjugate.convex_epigraph
  have hrec := asgardLyapunov_le_stepProdOneSub_mul_one hf hg hK le_rfl hf_sc le_rfl hg_sc hβ₀ hk
    (fun i _ ↦ asgardCubicTau_mem_Ioc i) x₀ hyTilde₀ yDot
    (fun j h1j _ ↦ (asgardCubicTau_param_cond K hβ₀ h1j).1)
    (fun j h1j _ ↦ (asgardCubicTau_param_cond K hβ₀ h1j).2) hx
  have h1 := asgardLyapunov_one_le_of_tau_zero_eq_one_mu_zero hf hg hK le_rfl hf_sc hg_sc hβ₀
    asgardCubicTau_zero hx₀ hyTilde₀ yDot hx
  have hprod_nn : 0 ≤ stepProdOneSub asgardCubicTau 1 (k - 1) :=
    stepProdOneSub_nonneg fun i _ ↦ asgardCubicTau_le_one i
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  calc asgardLyapunov f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k x
      ≤ stepProdOneSub asgardCubicTau 1 (k - 1) * (‖K‖ ^ 2 / (2 * β₀) * ‖x₀ - x‖ ^ 2) :=
        hrec.trans (mul_le_mul_of_nonneg_left h1 hprod_nn)
    _ ≤ (1 / (k : ℝ)) * (‖K‖ ^ 2 / (2 * β₀) * ‖x₀ - x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (stepProdOneSub_asgardCubicTau_pred_le hk) (by positivity)
    _ = ‖K‖ ^ 2 / (2 * β₀ * (k : ℝ)) * ‖x₀ - x‖ ^ 2 := by field_simp [hβ₀.ne', hk_pos.ne']

/-- Pointwise saddle-Lagrangian $O(1/k)$ bound for general convex `f` and `g⋆` under the cubic
step-size schedule `asgardCubicTau` (`1 ≤ k`). -/
theorem saddleLagrangian_sub_asgardCubicTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {x : E} (hx : f x ≠ ⊤)
    {y : F} (hy : TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤) :
    saddleLagrangian f g K (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).x y -
        saddleLagrangian f g K x
          (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).yTilde ≤
      ‖K‖ ^ 2 / (2 * β₀ * (k : ℝ)) * ‖x₀ - x‖ ^ 2 + β₀ / ((k : ℝ) + 1) * ‖y - yDot‖ ^ 2 := by
  have hβ_pos : 0 < asgardBeta asgardCubicTau β₀ (k - 1) :=
    asgardBeta_pos hβ₀ (fun i ↦ by linarith [asgardCubicTau_pos (i + 1)]) (k - 1)
  linarith [saddleLagrangian_sub_le_asgardLyapunov_add f hg K le_rfl le_rfl x₀ yTilde₀ yDot
      hβ_pos x hy,
    asgardLyapunov_asgardCubicTau_le hf hg hK hβ₀ hx₀ hyTilde₀ yDot hk hx,
    mul_le_mul_of_nonneg_right (half_asgardBeta_asgardCubicTau_pred_le hβ₀.le hk)
      (sq_nonneg ‖y - yDot‖)]

/-- Unconditional extended-real restricted gap $O(1/k)$ bound over arbitrary subsets
`X ⊆ dom(f)` and `Y ⊆ dom(g⋆)` (`1 ≤ k`). -/
theorem erealGapFunc_asgardCubicTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {X : Set E} {Y : Set F}
    (hX_dom : X ⊆ {x : E | f x ≠ ⊤})
    (hY_dom : Y ⊆ {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤}) :
    erealGapFunc f g K X Y
        (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).x
        (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).yTilde ≤
      (((‖K‖ ^ 2 / (2 * β₀ * (k : ℝ))) : ℝ) : EReal) * (⨆ x ∈ X, ((‖x₀ - x‖ ^ 2 : ℝ) : EReal)) +
        (((β₀ / ((k : ℝ) + 1)) : ℝ) : EReal) * (⨆ y ∈ Y, ((‖y - yDot‖ ^ 2 : ℝ) : EReal)) := by
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact erealGapFunc_le_of_pointwise (by positivity) (by positivity)
    (fun x ↦ ‖x₀ - x‖ ^ 2) (fun y ↦ ‖y - yDot‖ ^ 2) fun x hx y hy ↦
    saddleLagrangian_sub_asgardCubicTau_le hf hg hK hβ₀ hx₀ hyTilde₀ yDot hk (hX_dom hx) (hY_dom hy)

/-- Real-valued restricted gap $O(1/k)$ convergence bound over nonempty bounded subsets
`X ⊆ dom(f)` and `Y ⊆ dom(g⋆)` for general convex `f` and `g⋆` (`1 ≤ k`). -/
theorem gapFunc_asgardCubicTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {X : Set E} {Y : Set F}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hXb : IsBounded X) (hYb : IsBounded Y)
    (hX_dom : X ⊆ {x : E | f x ≠ ⊤})
    (hY_dom : Y ⊆ {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤}) :
    gapFunc f g K X Y
        (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).x
        (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).yTilde ≤
      ‖K‖ ^ 2 / (2 * β₀ * (k : ℝ)) * sSup ((fun x ↦ ‖x₀ - x‖ ^ 2) '' X) +
        β₀ / ((k : ℝ) + 1) * sSup ((fun y ↦ ‖y - yDot‖ ^ 2) '' Y) := by
  have hβ_pos : 0 < asgardBeta asgardCubicTau β₀ (k - 1) :=
    asgardBeta_pos hβ₀ (fun i ↦ by linarith [asgardCubicTau_pos (i + 1)]) (k - 1)
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact gapFunc_asgardState_le_add_sup_norm_sq f hg K le_rfl le_rfl x₀ yTilde₀ yDot hβ_pos
    hX hY hXb hYb hY_dom (by positivity)
    (fun x hx ↦ asgardLyapunov_asgardCubicTau_le hf hg hK hβ₀ hx₀ hyTilde₀ yDot hk (hX_dom hx))
    (half_asgardBeta_asgardCubicTau_pred_le hβ₀.le hk)

/-- Two-sided restricted gap $O(1/k)$ sandwich when `X × Y` contains a saddle point `(xStar, yStar)`
and the iterate pair `(x^k, ỹ^k)`: `G_{X×Y}(xStar, yStar) = 0` and
`0 ≤ G_{X×Y}(x^k, ỹ^k) ≤ O(1/k)`. -/
theorem gapFunc_nonneg_and_asgardCubicTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {X : Set E} {Y : Set F}
    (hXb : IsBounded X) (hYb : IsBounded Y) (hX_dom : X ⊆ {x : E | f x ≠ ⊤})
    (hY_dom : Y ⊆ {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤})
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y)
    (hxk : (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).x ∈ X)
    (hyTildek : (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).yTilde ∈ Y) :
    gapFunc f g K X Y xStar yStar = 0 ∧
      0 ≤ gapFunc f g K X Y
        (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).x
        (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).yTilde ∧
      gapFunc f g K X Y
        (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).x
        (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).yTilde ≤
        ‖K‖ ^ 2 / (2 * β₀ * (k : ℝ)) * sSup ((fun x ↦ ‖x₀ - x‖ ^ 2) '' X) +
          β₀ / ((k : ℝ) + 1) * sSup ((fun y ↦ ‖y - yDot‖ ^ 2) '' Y) := by
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨gapFunc_eq_zero_of_isSaddlePoint hX_dom hY_dom hxStar hyStar hsp,
    zero_le_gapFunc_of_pointwise hXb hYb hxk hyTildek
      (a := ‖K‖ ^ 2 / (2 * β₀ * (k : ℝ))) (b := β₀ / ((k : ℝ) + 1))
      (by positivity) (by positivity) fun x hx y hy ↦
      saddleLagrangian_sub_asgardCubicTau_le hf hg hK hβ₀ hx₀ hyTilde₀ yDot hk
        (hX_dom hx) (hY_dom hy),
    gapFunc_asgardCubicTau_le hf hg hK hβ₀ hx₀ hyTilde₀ yDot hk ⟨xStar, hxStar⟩ ⟨yStar, hyStar⟩
      hXb hYb hX_dom hY_dom⟩

/-- Primal objective residual $O(1/k)$ convergence bound on the last primal iterate `x^k` for
general convex `f` and finite `Mg`-Lipschitz `g` (`1 ≤ k`). -/
theorem toReal_primalObj_sub_primalOptVal_asgardCubicTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    (hg_fin : ∀ u : F, g u ≠ ⊤) {Mg : ℝ≥0} (hg_Lip : LipschitzWith Mg (fun u ↦ (g u).toReal))
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) :
    primalObj f g K (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).x ≠ ⊤ ∧
      (primalObj f g K (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).x).toReal -
          (primalOptVal f g K).toReal ≤
        ‖K‖ ^ 2 / (2 * β₀ * (k : ℝ)) * ‖x₀ - xStar‖ ^ 2 +
          β₀ / ((k : ℝ) + 1) * (‖yDot‖ + (Mg : ℝ)) ^ 2 := by
  have hβ_pos : 0 < asgardBeta asgardCubicTau β₀ (k - 1) :=
    asgardBeta_pos hβ₀ (fun i ↦ by linarith [asgardCubicTau_pos (i + 1)]) (k - 1)
  have hxk := asgardState_x_ne_top hf g hK 0 le_rfl hβ₀ asgardCubicTau_mem_Ioc hx₀ yTilde₀ yDot k
  have hyTilde := asgardState_yTilde_ne_top f hg K 0 0 hβ₀ asgardCubicTau_mem_Ioc x₀ hyTilde₀
    yDot k
  obtain ⟨hpr_top, hopt_eq, hconv⟩ := toReal_primalObj_sub_le_asgardLyapunov_add hf hg K le_rfl
    le_rfl hg_fin hg_Lip hsp x₀ yTilde₀ yDot hβ_pos hxk hyTilde
  refine ⟨hpr_top, ?_⟩
  rw [hopt_eq]
  linarith [asgardLyapunov_asgardCubicTau_le hf hg hK hβ₀ hx₀ hyTilde₀ yDot hk
      (isSaddlePoint_iff.1 hsp).1,
    mul_le_mul_of_nonneg_right (half_asgardBeta_asgardCubicTau_pred_le hβ₀.le hk)
      (sq_nonneg (‖yDot‖ + (Mg : ℝ)))]

/-- Finite-dimensional Slater corollary for the Case 1 $O(1/k)$ primal objective residual when
`xStar ∈ dom(f)` is a global minimizer of `primalObj f g K` and `0 ∈ ri(dom(g) - K dom(f))`. -/
theorem toReal_primalObj_sub_asgardCubicTau_le_of_slater
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {K : E →L[ℝ] F} (hK : K ≠ 0)
    (hslater : (0 : F) ∈ intrinsicInterior ℝ ({u : F | g u ≠ ⊤} - K '' {x : E | f x ≠ ⊤}))
    {xStar : E} (hxStar : f xStar ≠ ⊤) (hmin : IsMinOn (primalObj f g K) Set.univ xStar)
    (hg_fin : ∀ u : F, g u ≠ ⊤) {Mg : ℝ≥0} (hg_Lip : LipschitzWith Mg (fun u ↦ (g u).toReal))
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) :
    primalObj f g K (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).x ≠ ⊤ ∧
      (primalObj f g K (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).x).toReal -
          (primalOptVal f g K).toReal ≤
        ‖K‖ ^ 2 / (2 * β₀ * (k : ℝ)) * ‖x₀ - xStar‖ ^ 2 +
          β₀ / ((k : ℝ) + 1) * (‖yDot‖ + (Mg : ℝ)) ^ 2 := by
  obtain ⟨yStar, hsp⟩ := exists_isSaddlePoint_of_slater hf hg hslater hxStar (hg_fin (K xStar)) hmin
  exact toReal_primalObj_sub_primalOptVal_asgardCubicTau_le hf hg hK hsp hg_fin hg_Lip hβ₀ hx₀
    hyTilde₀ yDot hk

/-- Dual objective residual $O(1/k)$ convergence bound on the averaged dual iterate `ỹ^k` for
general convex `f, g` when `f⋆` is finite everywhere and `MfStar`-Lipschitz (`1 ≤ k`). -/
theorem toReal_dualObj_sub_dualOptVal_asgardCubicTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    (hfc_fin : ∀ z : E, TauCeti.fenchelConjugate (innerₗ E) f z ≠ ⊤) {MfStar : ℝ≥0}
    (hfc_Lip : LipschitzWith MfStar (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) f z).toReal))
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) :
    dualObj f g K (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).yTilde ≠ ⊤ ∧
      (dualObj f g K (asgardState f g K 0 0 asgardCubicTau β₀ x₀ yTilde₀ yDot k).yTilde).toReal -
          (dualOptVal f g K).toReal ≤
        ‖K‖ ^ 2 / (2 * β₀ * (k : ℝ)) * (‖x₀‖ + (MfStar : ℝ)) ^ 2 +
          β₀ / ((k : ℝ) + 1) * ‖yDot - yStar‖ ^ 2 := by
  have hβ_pos : 0 < asgardBeta asgardCubicTau β₀ (k - 1) :=
    asgardBeta_pos hβ₀ (fun i ↦ by linarith [asgardCubicTau_pos (i + 1)]) (k - 1)
  have hxk := asgardState_x_ne_top hf g hK 0 le_rfl hβ₀ asgardCubicTau_mem_Ioc hx₀ yTilde₀ yDot k
  have hyTilde := asgardState_yTilde_ne_top f hg K 0 0 hβ₀ asgardCubicTau_mem_Ioc x₀ hyTilde₀
    yDot k
  obtain ⟨hd_top, hd_opt_eq, xTilde, hxTilde_dom, -, hx₀_sub_norm, hd_le⟩ :=
    exists_subgrad_and_toReal_dualObj_sub_le_asgardLyapunov_add hf hg K le_rfl le_rfl hfc_fin
      hfc_Lip hsp x₀ yTilde₀ yDot hβ_pos hxk hyTilde
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hnorm_sq :
      ‖K‖ ^ 2 / (2 * β₀ * (k : ℝ)) * ‖x₀ - xTilde‖ ^ 2 ≤
        ‖K‖ ^ 2 / (2 * β₀ * (k : ℝ)) * (‖x₀‖ + (MfStar : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx₀_sub_norm 2) (by positivity)
  refine ⟨hd_top, ?_⟩
  rw [hd_opt_eq]
  linarith [asgardLyapunov_asgardCubicTau_le hf hg hK hβ₀ hx₀ hyTilde₀ yDot hk hxTilde_dom,
    mul_le_mul_of_nonneg_right (half_asgardBeta_asgardCubicTau_pred_le hβ₀.le hk)
      (sq_nonneg ‖yDot - yStar‖)]

end Case1GeneralConvex

/-! ### Section 3.3 — Case 2: Strongly Convex $O(1/k^2)$ Convergence -/

section Case2ParamCond

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma beta_zero_pos_of_sharp {K : E →L[ℝ] F} (hK : K ≠ 0) {μf β₀ : ℝ} (hμf : 0 < μf)
    (hβ₀ : (3 - Real.sqrt 5) / 2 * ‖K‖ ^ 2 / μf ≤ β₀) : 0 < β₀ := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have ht1_sq_pos : 0 < (3 - Real.sqrt 5) / 2 := by
    rw [← asgardQuadTau_one_one_sq]; exact pow_pos (asgardQuadTau_pos h1_mem 1) 2
  exact lt_of_lt_of_le (div_pos (mul_pos ht1_sq_pos (pow_pos (norm_pos_iff.mpr hK) 2)) hμf) hβ₀

private lemma sharp_beta_le_of_382 {K : E →L[ℝ] F} {μf β₀ : ℝ} (hμf : 0 < μf)
    (hβ₀ : 382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀) :
    (3 - Real.sqrt 5) / 2 * ‖K‖ ^ 2 / μf ≤ β₀ := by
  have hc : (3 - Real.sqrt 5) / 2 ≤ 382 / 1000 := by
    rw [← asgardQuadTau_one_one_sq]; exact asgardQuadTau_one_one_sq_le
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖K‖)) hμf.le).trans
    hβ₀

/-- Unified ASGARD+ parameter conditions at `0 < μf`, `μg = 0` for `τ = asgardQuadTau 1` under the
sharp golden-ratio threshold `((3 - √5) / 2) * ‖K‖ ^ 2 / μf ≤ β₀` (`1 ≤ j`). -/
theorem asgardQuadTau_param_cond_of_sharp {K : E →L[ℝ] F} (hK : K ≠ 0) {μf β₀ : ℝ}
    (hμf : 0 < μf) (hβ₀ : (3 - Real.sqrt 5) / 2 * ‖K‖ ^ 2 / μf ≤ β₀) {j : ℕ} (hj : 1 ≤ j) :
    asgardL K 0 (asgardQuadTau 1) β₀ j * (asgardQuadTau 1 j) ^ 2 ≤
        (asgardL K 0 (asgardQuadTau 1) β₀ (j - 1) + μf) * (1 - asgardQuadTau 1 j) *
          (asgardQuadTau 1 (j - 1)) ^ 2 + μf * (1 - asgardQuadTau 1 j) * asgardQuadTau 1 j ∧
      (asgardL K 0 (asgardQuadTau 1) β₀ (j - 1) + μf) * asgardL K 0 (asgardQuadTau 1) β₀ j *
          (asgardQuadTau 1 (j - 1)) ^ 2 ≤
        (asgardL K 0 (asgardQuadTau 1) β₀ (j - 1) + μf) *
            (asgardL K 0 (asgardQuadTau 1) β₀ j + μf) * asgardQuadTau 1 j *
            (asgardQuadTau 1 (j - 1)) ^ 2 +
          (asgardL K 0 (asgardQuadTau 1) β₀ j + μf) ^ 2 * (asgardQuadTau 1 j) ^ 2 := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hβ₀_pos : 0 < β₀ := beta_zero_pos_of_sharp hK hμf hβ₀
  rcases j with _ | m
  · exact absurd hj (by omega)
  · simp only [Nat.add_sub_cancel]
    set tPrev := asgardQuadTau 1 m
    set tCurr := asgardQuadTau 1 (m + 1)
    have htCurr_pos : 0 < tCurr := asgardQuadTau_pos h1_mem (m + 1)
    have hβm_pos : 0 < asgardBeta (asgardQuadTau 1) β₀ m :=
      asgardBeta_pos hβ₀_pos (fun i ↦ by linarith [asgardQuadTau_pos h1_mem (i + 1)]) m
    have hsq_rec : tCurr ^ 2 = (1 - tCurr) * tPrev ^ 2 := asgardQuadTau_succ_sq 1 m
    constructor
    · have ht1_pos : 0 < (asgardQuadTau 1 1) ^ 2 := pow_pos (asgardQuadTau_pos h1_mem 1) 2
      have hβ₀_div : ‖K‖ ^ 2 / μf ≤ β₀ / (asgardQuadTau 1 1) ^ 2 := by
        rw [asgardQuadTau_one_one_sq] at ht1_pos ⊢
        rw [le_div_iff₀' ht1_pos, ← mul_div_assoc]; exact hβ₀
      have hβm_low : ‖K‖ ^ 2 / μf * tCurr ^ 2 ≤ asgardBeta (asgardQuadTau 1) β₀ m :=
        (mul_le_mul_of_nonneg_right hβ₀_div (sq_nonneg tCurr)).trans
          (by rw [div_mul_eq_mul_div]; exact mul_asgardQuadTau_sq_le_asgardBeta hβ₀_pos h1_mem m)
      have hK_le : ‖K‖ ^ 2 * tCurr ^ 2 / asgardBeta (asgardQuadTau 1) β₀ m ≤ μf := by
        rw [div_le_iff₀ hβm_pos]
        have hmul := mul_le_mul_of_nonneg_left hβm_low hμf.le
        rw [← mul_assoc, mul_div_cancel₀ _ hμf.ne'] at hmul
        linarith
      have h1t_pos : 0 < 1 + tCurr := by linarith
      have hL_succ : asgardL K 0 (asgardQuadTau 1) β₀ (m + 1) * tCurr ^ 2 =
          asgardL K 0 (asgardQuadTau 1) β₀ m * tCurr ^ 2 +
            (‖K‖ ^ 2 * tCurr ^ 2 / asgardBeta (asgardQuadTau 1) β₀ m) * tCurr := by
        dsimp only [tCurr]
        rw [asgardL_def, asgardL_def, asgardBeta_succ, zero_add, zero_add]
        field_simp [hβm_pos.ne', h1t_pos.ne']
      have hrhs_eq :
          (asgardL K 0 (asgardQuadTau 1) β₀ m + μf) * (1 - tCurr) * tPrev ^ 2 +
              μf * (1 - tCurr) * tCurr =
            asgardL K 0 (asgardQuadTau 1) β₀ m * tCurr ^ 2 + μf * tCurr := by
        linear_combination -(asgardL K 0 (asgardQuadTau 1) β₀ m + μf) * hsq_rec
      rw [hL_succ, hrhs_eq]
      nlinarith
    · set Lm := asgardL K 0 (asgardQuadTau 1) β₀ m
      set Lsucc := asgardL K 0 (asgardQuadTau 1) β₀ (m + 1)
      have hLm_pos : 0 < Lm := asgardL_pos_of_asgardBeta_pos hK le_rfl hβm_pos
      have hLm_le : Lm ≤ Lsucc := asgardL_le_asgardL_succ K le_rfl hβm_pos htCurr_pos.le
      have h3 : tPrev ^ 2 = tCurr * tPrev ^ 2 + tCurr ^ 2 := by linarith [hsq_rec]
      calc (Lm + μf) * Lsucc * tPrev ^ 2
          ≤ (Lm + μf) * (Lsucc + μf) * tPrev ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (sq_nonneg tPrev)
        _ = (Lm + μf) * (Lsucc + μf) * tCurr * tPrev ^ 2 +
              (Lm + μf) * (Lsucc + μf) * tCurr ^ 2 := by
            linear_combination (Lm + μf) * (Lsucc + μf) * h3
        _ ≤ (Lm + μf) * (Lsucc + μf) * tCurr * tPrev ^ 2 + (Lsucc + μf) ^ 2 * tCurr ^ 2 := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg tCurr))
            rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

/-- Unified ASGARD+ parameter conditions at `0 < μf`, `μg = 0` for `τ = asgardQuadTau 1` under the
rational condition `382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀` (`1 ≤ j`). -/
theorem asgardQuadTau_param_cond {K : E →L[ℝ] F} (hK : K ≠ 0) {μf β₀ : ℝ}
    (hμf : 0 < μf) (hβ₀ : 382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀) {j : ℕ} (hj : 1 ≤ j) :
    asgardL K 0 (asgardQuadTau 1) β₀ j * (asgardQuadTau 1 j) ^ 2 ≤
        (asgardL K 0 (asgardQuadTau 1) β₀ (j - 1) + μf) * (1 - asgardQuadTau 1 j) *
          (asgardQuadTau 1 (j - 1)) ^ 2 + μf * (1 - asgardQuadTau 1 j) * asgardQuadTau 1 j ∧
      (asgardL K 0 (asgardQuadTau 1) β₀ (j - 1) + μf) * asgardL K 0 (asgardQuadTau 1) β₀ j *
          (asgardQuadTau 1 (j - 1)) ^ 2 ≤
        (asgardL K 0 (asgardQuadTau 1) β₀ (j - 1) + μf) *
            (asgardL K 0 (asgardQuadTau 1) β₀ j + μf) * asgardQuadTau 1 j *
            (asgardQuadTau 1 (j - 1)) ^ 2 +
          (asgardL K 0 (asgardQuadTau 1) β₀ j + μf) ^ 2 * (asgardQuadTau 1 j) ^ 2 :=
  asgardQuadTau_param_cond_of_sharp hK hμf (sharp_beta_le_of_382 hμf hβ₀) hj

end Case2ParamCond

section Case2StronglyConvex

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma half_asgardBeta_asgardQuadTau_pred_le {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {k : ℕ} (hk : 1 ≤ k) :
    asgardBeta (asgardQuadTau 1) β₀ (k - 1) / 2 ≤ 10 * β₀ / ((k : ℝ) + 3) ^ 2 := by
  have h := asgardBeta_asgardQuadTau_one_pred_le hβ₀ hk
  have hk3 : (0 : ℝ) < ((k : ℝ) + 3) ^ 2 := by positivity
  calc asgardBeta (asgardQuadTau 1) β₀ (k - 1) / 2
      ≤ (20 * β₀ / ((k : ℝ) + 3) ^ 2) / 2 := div_le_div_of_nonneg_right h zero_le_two
    _ = 10 * β₀ / ((k : ℝ) + 3) ^ 2 := by field_simp [hk3.ne']; ring

/-- Strongly convex $O(1/k^2)$ Lyapunov bound under the sharp golden-ratio threshold
`((3 - √5) / 2) * ‖K‖ ^ 2 / μf ≤ β₀` (`1 ≤ k`). -/
theorem asgardLyapunov_asgardQuadTau_le_of_sharp
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {μf : ℝ} (hμf : 0 < μf) (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {β₀ : ℝ} (hβ₀ : (3 - Real.sqrt 5) / 2 * ‖K‖ ^ 2 / μf ≤ β₀)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {x : E} (hx : f x ≠ ⊤) :
    asgardLyapunov f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k x ≤
      2 * ‖K‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) * ‖x₀ - x‖ ^ 2 := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hβ₀_pos : 0 < β₀ := beta_zero_pos_of_sharp hK hμf hβ₀
  have hg_sc :=
    VariationalAnalysis.isStronglyConvexWith_zero_iff.2 hg.fenchelConjugate.convex_epigraph
  have hrec := asgardLyapunov_le_stepProdOneSub_mul_one hf hg hK hμf.le hf_sc le_rfl hg_sc
    hβ₀_pos hk (fun i _ ↦ asgardQuadTau_mem_Ioc h1_mem i) x₀ hyTilde₀ yDot
    (fun j h1j _ ↦ (asgardQuadTau_param_cond_of_sharp hK hμf hβ₀ h1j).1)
    (fun j h1j _ ↦ (asgardQuadTau_param_cond_of_sharp hK hμf hβ₀ h1j).2) hx
  have h1 := asgardLyapunov_one_le_of_tau_zero_eq_one_mu_zero hf hg hK hμf.le hf_sc hg_sc hβ₀_pos
    (asgardQuadTau_zero 1) hx₀ hyTilde₀ yDot hx
  have hprod_nn : 0 ≤ stepProdOneSub (asgardQuadTau 1) 1 (k - 1) :=
    stepProdOneSub_nonneg fun i _ ↦ asgardQuadTau_le_one h1_mem i
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc asgardLyapunov f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k x
      ≤ stepProdOneSub (asgardQuadTau 1) 1 (k - 1) * (‖K‖ ^ 2 / (2 * β₀) * ‖x₀ - x‖ ^ 2) :=
        hrec.trans (mul_le_mul_of_nonneg_left h1 hprod_nn)
    _ ≤ (4 / ((k : ℝ) + 1) ^ 2) * (‖K‖ ^ 2 / (2 * β₀) * ‖x₀ - x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (stepProdOneSub_asgardQuadTau_one_pred_le hk) (by positivity)
    _ = 2 * ‖K‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) * ‖x₀ - x‖ ^ 2 := by
        field_simp [hβ₀_pos.ne', hk1_pos.ne']; ring

/-- Strongly convex $O(1/k^2)$ Lyapunov bound under `382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀` (`1 ≤ k`). -/
theorem asgardLyapunov_asgardQuadTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {μf : ℝ} (hμf : 0 < μf) (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {β₀ : ℝ} (hβ₀ : 382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {x : E} (hx : f x ≠ ⊤) :
    asgardLyapunov f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k x ≤
      2 * ‖K‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) * ‖x₀ - x‖ ^ 2 :=
  asgardLyapunov_asgardQuadTau_le_of_sharp hf hg hμf hf_sc hK (sharp_beta_le_of_382 hμf hβ₀)
    hx₀ hyTilde₀ yDot hk hx

/-- Pointwise saddle-Lagrangian $O(1/k^2)$ bound for `μf`-strongly convex `f` and convex `g⋆`
under `τ = asgardQuadTau 1` and `382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀` (`1 ≤ k`). -/
theorem saddleLagrangian_sub_asgardQuadTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {μf : ℝ} (hμf : 0 < μf) (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {β₀ : ℝ} (hβ₀ : 382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {x : E} (hx : f x ≠ ⊤)
    {y : F} (hy : TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤) :
    saddleLagrangian f g K
          (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).x y -
        saddleLagrangian f g K x
          (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).yTilde ≤
      2 * ‖K‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) * ‖x₀ - x‖ ^ 2 +
        10 * β₀ / ((k : ℝ) + 3) ^ 2 * ‖yDot - y‖ ^ 2 := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hβ₀_pos : 0 < β₀ := beta_zero_pos_of_sharp hK hμf (sharp_beta_le_of_382 hμf hβ₀)
  have hβ_pos : 0 < asgardBeta (asgardQuadTau 1) β₀ (k - 1) :=
    asgardBeta_pos hβ₀_pos (fun i ↦ by linarith [asgardQuadTau_pos h1_mem (i + 1)]) (k - 1)
  have hlag := saddleLagrangian_sub_le_asgardLyapunov_add f hg K hμf.le le_rfl x₀ yTilde₀ yDot
    hβ_pos x hy
  rw [norm_sub_rev y yDot] at hlag
  linarith [asgardLyapunov_asgardQuadTau_le hf hg hμf hf_sc hK hβ₀ hx₀ hyTilde₀ yDot hk hx,
    mul_le_mul_of_nonneg_right (half_asgardBeta_asgardQuadTau_pred_le hβ₀_pos.le hk)
      (sq_nonneg ‖yDot - y‖)]

/-- Unconditional extended-real restricted gap $O(1/k^2)$ bound over arbitrary subsets
`X ⊆ dom(f)` and `Y ⊆ dom(g⋆)` for `μf`-strongly convex `f` (`1 ≤ k`). -/
theorem erealGapFunc_asgardQuadTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {μf : ℝ} (hμf : 0 < μf) (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {β₀ : ℝ} (hβ₀ : 382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {X : Set E} {Y : Set F}
    (hX_dom : X ⊆ {x : E | f x ≠ ⊤})
    (hY_dom : Y ⊆ {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤}) :
    erealGapFunc f g K X Y
        (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).x
        (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).yTilde ≤
      (((2 * ‖K‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2)) : ℝ) : EReal) *
          (⨆ x ∈ X, ((‖x₀ - x‖ ^ 2 : ℝ) : EReal)) +
        (((10 * β₀ / ((k : ℝ) + 3) ^ 2) : ℝ) : EReal) *
          (⨆ y ∈ Y, ((‖yDot - y‖ ^ 2 : ℝ) : EReal)) := by
  have hβ₀_pos : 0 < β₀ := beta_zero_pos_of_sharp hK hμf (sharp_beta_le_of_382 hμf hβ₀)
  exact erealGapFunc_le_of_pointwise (by positivity) (by positivity)
    (fun x ↦ ‖x₀ - x‖ ^ 2) (fun y ↦ ‖yDot - y‖ ^ 2) fun x hx y hy ↦
    saddleLagrangian_sub_asgardQuadTau_le hf hg hμf hf_sc hK hβ₀ hx₀ hyTilde₀ yDot hk
      (hX_dom hx) (hY_dom hy)

/-- Real-valued restricted gap $O(1/k^2)$ convergence bound under the sharp golden-ratio threshold
`((3 - √5) / 2) * ‖K‖ ^ 2 / μf ≤ β₀` (`1 ≤ k`). -/
theorem gapFunc_asgardQuadTau_le_of_sharp
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {μf : ℝ} (hμf : 0 < μf) (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {β₀ : ℝ} (hβ₀ : (3 - Real.sqrt 5) / 2 * ‖K‖ ^ 2 / μf ≤ β₀)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {X : Set E} {Y : Set F}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hXb : IsBounded X) (hYb : IsBounded Y)
    (hX_dom : X ⊆ {x : E | f x ≠ ⊤})
    (hY_dom : Y ⊆ {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤}) :
    gapFunc f g K X Y
        (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).x
        (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).yTilde ≤
      2 * ‖K‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) * sSup ((fun x ↦ ‖x₀ - x‖ ^ 2) '' X) +
        10 * β₀ / ((k : ℝ) + 3) ^ 2 * sSup ((fun y ↦ ‖yDot - y‖ ^ 2) '' Y) := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hβ₀_pos : 0 < β₀ := beta_zero_pos_of_sharp hK hμf hβ₀
  have hβ_pos : 0 < asgardBeta (asgardQuadTau 1) β₀ (k - 1) :=
    asgardBeta_pos hβ₀_pos (fun i ↦ by linarith [asgardQuadTau_pos h1_mem (i + 1)]) (k - 1)
  have hset : (fun y : F ↦ ‖y - yDot‖ ^ 2) = fun y ↦ ‖yDot - y‖ ^ 2 :=
    funext fun y ↦ by rw [norm_sub_rev]
  rw [← hset]
  exact gapFunc_asgardState_le_add_sup_norm_sq f hg K hμf.le le_rfl x₀ yTilde₀ yDot hβ_pos
    hX hY hXb hYb hY_dom (by positivity)
    (fun x hx ↦ asgardLyapunov_asgardQuadTau_le_of_sharp hf hg hμf hf_sc hK hβ₀ hx₀ hyTilde₀
      yDot hk (hX_dom hx))
    (half_asgardBeta_asgardQuadTau_pred_le hβ₀_pos.le hk)

/-- Real-valued restricted gap $O(1/k^2)$ convergence bound for `μf`-strongly convex `f` and
convex `g⋆` under `382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀` (`1 ≤ k`). -/
theorem gapFunc_asgardQuadTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {μf : ℝ} (hμf : 0 < μf) (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {β₀ : ℝ} (hβ₀ : 382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) {yTilde₀ : F}
    (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {X : Set E} {Y : Set F}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hXb : IsBounded X) (hYb : IsBounded Y)
    (hX_dom : X ⊆ {x : E | f x ≠ ⊤})
    (hY_dom : Y ⊆ {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤}) :
    gapFunc f g K X Y
        (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).x
        (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).yTilde ≤
      2 * ‖K‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) * sSup ((fun x ↦ ‖x₀ - x‖ ^ 2) '' X) +
        10 * β₀ / ((k : ℝ) + 3) ^ 2 * sSup ((fun y ↦ ‖yDot - y‖ ^ 2) '' Y) :=
  gapFunc_asgardQuadTau_le_of_sharp hf hg hμf hf_sc hK (sharp_beta_le_of_382 hμf hβ₀) hx₀
    hyTilde₀ yDot hk hX hY hXb hYb hX_dom hY_dom

/-- Two-sided restricted gap $O(1/k^2)$ sandwich when `X × Y` contains a saddle point
`(xStar, yStar)` and the iterate pair `(x^k, ỹ^k)` (`1 ≤ k`). -/
theorem gapFunc_nonneg_and_asgardQuadTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {μf : ℝ} (hμf : 0 < μf) (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {β₀ : ℝ} (hβ₀ : 382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) {X : Set E} {Y : Set F}
    (hXb : IsBounded X) (hYb : IsBounded Y) (hX_dom : X ⊆ {x : E | f x ≠ ⊤})
    (hY_dom : Y ⊆ {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤})
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y)
    (hxk : (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).x ∈ X)
    (hyTildek : (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).yTilde ∈ Y) :
    gapFunc f g K X Y xStar yStar = 0 ∧
      0 ≤ gapFunc f g K X Y
        (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).x
        (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).yTilde ∧
      gapFunc f g K X Y
        (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).x
        (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).yTilde ≤
        2 * ‖K‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) * sSup ((fun x ↦ ‖x₀ - x‖ ^ 2) '' X) +
          10 * β₀ / ((k : ℝ) + 3) ^ 2 * sSup ((fun y ↦ ‖yDot - y‖ ^ 2) '' Y) := by
  have hβ₀_pos : 0 < β₀ := beta_zero_pos_of_sharp hK hμf (sharp_beta_le_of_382 hμf hβ₀)
  refine ⟨gapFunc_eq_zero_of_isSaddlePoint hX_dom hY_dom hxStar hyStar hsp,
    zero_le_gapFunc_of_pointwise hXb hYb hxk hyTildek
      (a := 2 * ‖K‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2)) (b := 10 * β₀ / ((k : ℝ) + 3) ^ 2)
      (by positivity) (by positivity) fun x hx y hy ↦ by
      rw [norm_sub_rev y yDot]
      exact saddleLagrangian_sub_asgardQuadTau_le hf hg hμf hf_sc hK hβ₀ hx₀ hyTilde₀ yDot hk
        (hX_dom hx) (hY_dom hy),
    gapFunc_asgardQuadTau_le hf hg hμf hf_sc hK hβ₀ hx₀ hyTilde₀ yDot hk ⟨xStar, hxStar⟩
      ⟨yStar, hyStar⟩ hXb hYb hX_dom hY_dom⟩

/-- Primal objective residual $O(1/k^2)$ convergence bound on the last primal iterate `x^k` under
the sharp golden-ratio threshold `((3 - √5) / 2) * ‖K‖ ^ 2 / μf ≤ β₀` (`1 ≤ k`). -/
theorem toReal_primalObj_sub_primalOptVal_asgardQuadTau_le_of_sharp
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {μf : ℝ} (hμf : 0 < μf) (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    (hg_fin : ∀ u : F, g u ≠ ⊤) {Mg : ℝ≥0} (hg_Lip : LipschitzWith Mg (fun u ↦ (g u).toReal))
    {β₀ : ℝ} (hβ₀ : (3 - Real.sqrt 5) / 2 * ‖K‖ ^ 2 / μf ≤ β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) :
    primalObj f g K (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).x ≠ ⊤ ∧
      (primalObj f g K (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).x).toReal -
          (primalOptVal f g K).toReal ≤
        2 * ‖K‖ ^ 2 * ‖x₀ - xStar‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) +
          10 * β₀ * (‖yDot‖ + (Mg : ℝ)) ^ 2 / ((k : ℝ) + 3) ^ 2 := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hβ₀_pos : 0 < β₀ := beta_zero_pos_of_sharp hK hμf hβ₀
  have hβ_pos : 0 < asgardBeta (asgardQuadTau 1) β₀ (k - 1) :=
    asgardBeta_pos hβ₀_pos (fun i ↦ by linarith [asgardQuadTau_pos h1_mem (i + 1)]) (k - 1)
  have hxk := asgardState_x_ne_top hf g hK μf le_rfl hβ₀_pos (asgardQuadTau_mem_Ioc h1_mem) hx₀
    yTilde₀ yDot k
  have hyTilde := asgardState_yTilde_ne_top f hg K μf 0 hβ₀_pos (asgardQuadTau_mem_Ioc h1_mem) x₀
    hyTilde₀ yDot k
  obtain ⟨hpr_top, hopt_eq, hconv⟩ := toReal_primalObj_sub_le_asgardLyapunov_add hf hg K hμf.le
    le_rfl hg_fin hg_Lip hsp x₀ yTilde₀ yDot hβ_pos hxk hyTilde
  have hlyap :
      asgardLyapunov f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k xStar ≤
        2 * ‖K‖ ^ 2 * ‖x₀ - xStar‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) :=
    (asgardLyapunov_asgardQuadTau_le_of_sharp hf hg hμf hf_sc hK hβ₀ hx₀ hyTilde₀ yDot hk
      (isSaddlePoint_iff.1 hsp).1).trans_eq (div_mul_eq_mul_div _ _ _)
  have hβ_term :
      asgardBeta (asgardQuadTau 1) β₀ (k - 1) / 2 * (‖yDot‖ + (Mg : ℝ)) ^ 2 ≤
        10 * β₀ * (‖yDot‖ + (Mg : ℝ)) ^ 2 / ((k : ℝ) + 3) ^ 2 :=
    (mul_le_mul_of_nonneg_right (half_asgardBeta_asgardQuadTau_pred_le hβ₀_pos.le hk)
      (sq_nonneg _)).trans_eq (div_mul_eq_mul_div _ _ _)
  refine ⟨hpr_top, ?_⟩
  rw [hopt_eq]
  linarith

/-- Primal objective residual $O(1/k^2)$ convergence bound on the last primal iterate `x^k` for
`μf`-strongly convex `f` and finite `Mg`-Lipschitz `g` under `382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀`
(`1 ≤ k`). -/
theorem toReal_primalObj_sub_primalOptVal_asgardQuadTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {μf : ℝ} (hμf : 0 < μf) (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    (hg_fin : ∀ u : F, g u ≠ ⊤) {Mg : ℝ≥0} (hg_Lip : LipschitzWith Mg (fun u ↦ (g u).toReal))
    {β₀ : ℝ} (hβ₀ : 382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) :
    primalObj f g K (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).x ≠ ⊤ ∧
      (primalObj f g K (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).x).toReal -
          (primalOptVal f g K).toReal ≤
        2 * ‖K‖ ^ 2 * ‖x₀ - xStar‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) +
          10 * β₀ * (‖yDot‖ + (Mg : ℝ)) ^ 2 / ((k : ℝ) + 3) ^ 2 :=
  toReal_primalObj_sub_primalOptVal_asgardQuadTau_le_of_sharp hf hg hμf hf_sc hK hsp hg_fin hg_Lip
    (sharp_beta_le_of_382 hμf hβ₀) hx₀ hyTilde₀ yDot hk

/-- Dual objective residual $O(1/k^2)$ convergence bound on the averaged dual iterate `ỹ^k` under
the sharp golden-ratio threshold `((3 - √5) / 2) * ‖K‖ ^ 2 / μf ≤ β₀` and `MfStar`-Lipschitz `f⋆`
on `dom(f⋆)` (`f⋆` is automatically finite everywhere by `μf`-strong convexity of `f`, `1 ≤ k`). -/
theorem toReal_dualObj_sub_dualOptVal_asgardQuadTau_le_of_sharp
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {μf : ℝ} (hμf : 0 < μf) (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {MfStar : ℝ≥0}
    (hfc_Lip : LipschitzOnWith MfStar
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) f z).toReal)
      {z : E | TauCeti.fenchelConjugate (innerₗ E) f z ≠ ⊤})
    {β₀ : ℝ} (hβ₀ : (3 - Real.sqrt 5) / 2 * ‖K‖ ^ 2 / μf ≤ β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) :
    dualObj f g K (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).yTilde ≠ ⊤ ∧
      (dualObj f g K
            (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).yTilde).toReal -
          (dualOptVal f g K).toReal ≤
        2 * ‖K‖ ^ 2 * (‖x₀‖ + (MfStar : ℝ)) ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) +
          10 * β₀ * ‖yDot - yStar‖ ^ 2 / ((k : ℝ) + 3) ^ 2 := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hβ₀_pos : 0 < β₀ := beta_zero_pos_of_sharp hK hμf hβ₀
  have hfc_fin : ∀ z : E, TauCeti.fenchelConjugate (innerₗ E) f z ≠ ⊤ :=
    fenchelConjugate_ne_top_of_isStronglyConvexWith hf hμf hf_sc
  have hdom_univ : {z : E | TauCeti.fenchelConjugate (innerₗ E) f z ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall hfc_fin
  have hfc_glob : LipschitzWith MfStar
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) f z).toReal) := by
    rwa [hdom_univ, lipschitzOnWith_univ] at hfc_Lip
  have hβ_pos : 0 < asgardBeta (asgardQuadTau 1) β₀ (k - 1) :=
    asgardBeta_pos hβ₀_pos (fun i ↦ by linarith [asgardQuadTau_pos h1_mem (i + 1)]) (k - 1)
  have hxk := asgardState_x_ne_top hf g hK μf le_rfl hβ₀_pos (asgardQuadTau_mem_Ioc h1_mem) hx₀
    yTilde₀ yDot k
  have hyTilde := asgardState_yTilde_ne_top f hg K μf 0 hβ₀_pos (asgardQuadTau_mem_Ioc h1_mem) x₀
    hyTilde₀ yDot k
  obtain ⟨hd_top, hd_opt_eq, xTilde, hxTilde_dom, -, hx₀_sub_norm, hd_le⟩ :=
    exists_subgrad_and_toReal_dualObj_sub_le_asgardLyapunov_add hf hg K hμf.le le_rfl hfc_fin
      hfc_glob hsp x₀ yTilde₀ yDot hβ_pos hxk hyTilde
  have hlyap := asgardLyapunov_asgardQuadTau_le_of_sharp hf hg hμf hf_sc hK hβ₀ hx₀ hyTilde₀ yDot
    hk hxTilde_dom
  have hnorm_sq :
      2 * ‖K‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) * ‖x₀ - xTilde‖ ^ 2 ≤
        2 * ‖K‖ ^ 2 * (‖x₀‖ + (MfStar : ℝ)) ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx₀_sub_norm 2)
      (by positivity)).trans_eq (div_mul_eq_mul_div _ _ _)
  have hβ_term :
      asgardBeta (asgardQuadTau 1) β₀ (k - 1) / 2 * ‖yDot - yStar‖ ^ 2 ≤
        10 * β₀ * ‖yDot - yStar‖ ^ 2 / ((k : ℝ) + 3) ^ 2 :=
    (mul_le_mul_of_nonneg_right (half_asgardBeta_asgardQuadTau_pred_le hβ₀_pos.le hk)
      (sq_nonneg _)).trans_eq (div_mul_eq_mul_div _ _ _)
  refine ⟨hd_top, ?_⟩
  rw [hd_opt_eq]
  linarith

/-- Dual objective residual $O(1/k^2)$ convergence bound on the averaged dual iterate `ỹ^k` for
`μf`-strongly convex `f` and `MfStar`-Lipschitz `f⋆` on `dom(f⋆)` under
`382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀` (`1 ≤ k`). -/
theorem toReal_dualObj_sub_dualOptVal_asgardQuadTau_le
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {μf : ℝ} (hμf : 0 < μf) (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {MfStar : ℝ≥0}
    (hfc_Lip : LipschitzOnWith MfStar
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) f z).toReal)
      {z : E | TauCeti.fenchelConjugate (innerₗ E) f z ≠ ⊤})
    {β₀ : ℝ} (hβ₀ : 382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) :
    dualObj f g K (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).yTilde ≠ ⊤ ∧
      (dualObj f g K
            (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).yTilde).toReal -
          (dualOptVal f g K).toReal ≤
        2 * ‖K‖ ^ 2 * (‖x₀‖ + (MfStar : ℝ)) ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) +
          10 * β₀ * ‖yDot - yStar‖ ^ 2 / ((k : ℝ) + 3) ^ 2 :=
  toReal_dualObj_sub_dualOptVal_asgardQuadTau_le_of_sharp hf hg hμf hf_sc hK hsp hfc_Lip
    (sharp_beta_le_of_382 hμf hβ₀) hx₀ hyTilde₀ yDot hk

/-- Global `LipschitzWith` specialization of `toReal_dualObj_sub_dualOptVal_asgardQuadTau_le`. -/
theorem toReal_dualObj_sub_dualOptVal_asgardQuadTau_le_of_lipschitzWith
    {f : E → EReal} {g : F →
      EReal} (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {μf : ℝ} (hμf : 0 < μf) (hf_sc : VariationalAnalysis.IsStronglyConvexWith μf f)
    {K : E →L[ℝ] F} (hK : K ≠ 0) {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {MfStar : ℝ≥0}
    (hfc_Lip : LipschitzWith MfStar (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) f z).toReal))
    {β₀ : ℝ} (hβ₀ : 382 / 1000 * ‖K‖ ^ 2 / μf ≤ β₀) {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {yTilde₀ : F} (hyTilde₀ : TauCeti.fenchelConjugate (innerₗ F) g yTilde₀ ≠ ⊤)
    (yDot : F) {k : ℕ} (hk : 1 ≤ k) :
    dualObj f g K (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).yTilde ≠ ⊤ ∧
      (dualObj f g K
            (asgardState f g K μf 0 (asgardQuadTau 1) β₀ x₀ yTilde₀ yDot k).yTilde).toReal -
          (dualOptVal f g K).toReal ≤
        2 * ‖K‖ ^ 2 * (‖x₀‖ + (MfStar : ℝ)) ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) +
          10 * β₀ * ‖yDot - yStar‖ ^ 2 / ((k : ℝ) + 3) ^ 2 :=
  toReal_dualObj_sub_dualOptVal_asgardQuadTau_le hf hg hμf hf_sc hK hsp hfc_Lip.lipschitzOnWith
    hβ₀ hx₀ hyTilde₀ yDot hk

end Case2StronglyConvex

/-! ### Restricted-Domain Lipschitz Sharpness Counterexamples -/

section ErrataCounterexamples

/-- One-dimensional counterexample showing that restricting `Mg`-Lipschitz continuity of `g` to a
proper effective domain `dom(g) = [0, 1]` allows `primalObj f g K x^1 = ⊤` (`x^1 = -5`) in both
the general convex schedule (`μf = 0`, `asgardCubicTau`) and the strongly convex schedule
(`μf = 1`, `asgardQuadTau 1`), even when `f` is `1`-strongly convex, Slater's condition holds,
`(0, -10)` is a saddle point, and `g` is `0`-Lipschitz on `dom(g)`. -/
theorem erratum_restricted_lipschitz_primal_infinite :
    let f : ℝ → EReal := fun x ↦ ((1 / 2 * (x + 10) ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun u ↦ if u ∈ Set.Icc (0 : ℝ) 1 then 0 else ⊤
    let K : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    VariationalAnalysis.InGamma0 f ∧ VariationalAnalysis.InGamma0 g ∧
      VariationalAnalysis.IsStronglyConvexWith 1 f ∧
      (0 : ℝ) ∈ intrinsicInterior ℝ ({u : ℝ | g u ≠ ⊤} - K '' {x : ℝ | f x ≠ ⊤}) ∧
      IsSaddlePoint f g K 0 (-10) ∧
      LipschitzOnWith 0 (fun u ↦ (g u).toReal) {u : ℝ | g u ≠ ⊤} ∧
      K ≠ 0 ∧ 382 / 1000 * ‖K‖ ^ 2 / 1 ≤ 1 ∧
      f 0 ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ ℝ) g 0 ≠ ⊤ ∧
      (asgardState f g K 0 0 asgardCubicTau 1 0 0 0 1).x = -5 ∧
      primalObj f g K (asgardState f g K 0 0 asgardCubicTau 1 0 0 0 1).x = ⊤ ∧
      (asgardState f g K 1 0 (asgardQuadTau 1) 1 0 0 0 1).x = -5 ∧
      primalObj f g K (asgardState f g K 1 0 (asgardQuadTau 1) 1 0 0 0 1).x = ⊤ := by
  dsimp only
  set f : ℝ → EReal := fun x ↦ ((1 / 2 * (x + 10) ^ 2 : ℝ) : EReal)
  set g : ℝ → EReal := fun u ↦ if u ∈ Set.Icc (0 : ℝ) 1 then 0 else ⊤
  set K : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hg_of_mem {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : g u = 0 := ite_eq_left hu
  have hg_of_notMem {u : ℝ} (hu : u ∉ Set.Icc (0 : ℝ) 1) : g u = ⊤ := ite_eq_right hu
  have hf_sc : VariationalAnalysis.IsStronglyConvexWith 1 f := by
    rw [VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
    have hlin (z : ℝ) : 1 / 2 * (z + 10) ^ 2 - 1 / 2 * z ^ 2 = 10 * z + 50 := by ring
    rw [hlin, hlin, hlin]; linarith
  have hf : VariationalAnalysis.InGamma0 f := by
    refine VariationalAnalysis.inGamma0_iff.2
      ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_, hf_sc.convex_epigraph zero_le_one⟩
    exact (continuous_coe_real_ereal.comp
      (continuous_const.mul ((continuous_id.add continuous_const).pow 2))).lowerSemicontinuous
  have hg_bot : ∀ u, g u ≠ ⊥ := fun u ↦ by
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · rw [hg_of_mem hu]; exact EReal.coe_ne_bot 0
    · rw [hg_of_notMem hu]; exact top_ne_bot
  have hg0 : g 0 = 0 := hg_of_mem ⟨le_rfl, zero_le_one⟩
  have hg : VariationalAnalysis.InGamma0 g := by
    refine VariationalAnalysis.inGamma0_iff.2
      ⟨⟨hg_bot, 0, by rw [hg0]; exact EReal.coe_ne_top 0⟩, ?_, ?_⟩
    · rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro y
      induction y with
      | top =>
        have huniv : g ⁻¹' Iic ⊤ = Set.univ :=
          Set.eq_univ_of_forall fun _ ↦ (show g _ ≤ ⊤ from le_top)
        rw [huniv]; exact isClosed_univ
      | bot =>
        have hempty : g ⁻¹' Iic ⊥ = ∅ :=
          Set.eq_empty_of_forall_notMem fun u (hu : g u ≤ ⊥) ↦ hg_bot u (le_bot_iff.1 hu)
        rw [hempty]; exact isClosed_empty
      | coe r =>
        by_cases hr : 0 ≤ r
        · have hset : g ⁻¹' Iic (r : EReal) = Set.Icc (0 : ℝ) 1 := by
            ext u; change g u ≤ (r : EReal) ↔ u ∈ Set.Icc (0 : ℝ) 1
            by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
            · rw [hg_of_mem hu]; exact iff_of_true (EReal.coe_nonneg.2 hr) hu
            · rw [hg_of_notMem hu]; exact iff_of_false (not_le_of_gt (EReal.coe_lt_top r)) hu
          rw [hset]; exact isClosed_Icc
        · have hset : g ⁻¹' Iic (r : EReal) = ∅ := by
            ext u; change g u ≤ (r : EReal) ↔ u ∈ (∅ : Set ℝ)
            by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
            · rw [hg_of_mem hu]
              exact iff_of_false (not_le.2 (EReal.coe_lt_coe_iff.2 (not_le.1 hr))) id
            · rw [hg_of_notMem hu]
              exact iff_of_false (not_le_of_gt (EReal.coe_lt_top r)) id
          rw [hset]; exact isClosed_empty
    · have hepi : {p : ℝ × ℝ | g p.1 ≤ p.2} = Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici 0 := by
        ext ⟨u, r⟩; change g u ≤ (r : EReal) ↔ u ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ r
        by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
        · rw [hg_of_mem hu]
          exact ⟨fun h ↦ ⟨hu, EReal.coe_le_coe_iff.1 h⟩, fun h ↦ EReal.coe_nonneg.2 h.2⟩
        · rw [hg_of_notMem hu]
          exact iff_of_false (not_le_of_gt (EReal.coe_lt_top r)) fun h ↦ hu h.1
      rw [hepi]; exact (convex_Icc 0 1).prod (convex_Ici 0)
  have hslater : (0 : ℝ) ∈ intrinsicInterior ℝ ({u : ℝ | g u ≠ ⊤} - K '' {x : ℝ | f x ≠ ⊤}) := by
    have huniv : {u : ℝ | g u ≠ ⊤} - K '' {x : ℝ | f x ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun v ↦
        ⟨0, show g 0 ≠ ⊤ by rw [hg0]; exact EReal.coe_ne_top 0,
          -v, ⟨-v, EReal.coe_ne_top _, rfl⟩, by ring⟩
    rw [huniv, TauCeti.intrinsicInterior_univ]; exact mem_univ 0
  have hsp : IsSaddlePoint f g K 0 (-10) := by
    rw [isSaddlePoint_iff_mem_subdifferential hf hg K 0 (-10)]
    constructor
    · refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) hf.ne_bot
        (EReal.coe_ne_top _)).2 fun x _ ↦ ?_
      have hadj : ContinuousLinearMap.adjoint K (-10) = -10 := by
        simpa [K] using ContinuousLinearMap.adjoint_inner_right K (1 : ℝ) (-10)
      simp only [f, EReal.toReal_coe, hadj, neg_neg, innerₗ_apply_apply, RCLike.inner_apply,
        conj_trivial]
      nlinarith [sq_nonneg x]
    · refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) hg.ne_bot
        (by rw [show K 0 = 0 from rfl, hg0]; exact EReal.coe_ne_top 0)).2 fun u hu ↦ ?_
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
        by_contra hnot; exact hu (hg_of_notMem hnot)
      rw [show K 0 = 0 from rfl, hg0, hg_of_mem hu_mem]
      simp only [EReal.toReal_zero, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
      linarith [hu_mem.1]
  have hg_lip : LipschitzOnWith 0 (fun u ↦ (g u).toReal) {u : ℝ | g u ≠ ⊤} := by
    refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_
    have h1 : u₁ ∈ Set.Icc (0 : ℝ) 1 := by by_contra h; exact hu₁ (hg_of_notMem h)
    have h2 : u₂ ∈ Set.Icc (0 : ℝ) 1 := by by_contra h; exact hu₂ (hg_of_notMem h)
    simp [hg_of_mem h1, hg_of_mem h2]
  have hK_ne : K ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [K] using DFunLike.congr_fun h0 (1 : ℝ))
  have hK_norm : ‖K‖ = 1 := ContinuousLinearMap.norm_id
  have hβ_cond : 382 / 1000 * ‖K‖ ^ 2 / 1 ≤ 1 := by rw [hK_norm]; norm_num
  have hgc0_eq : TauCeti.fenchelConjugate (innerₗ ℝ) g 0 = 0 := by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun u ↦ ?_) ?_
    · by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
      · rw [hg_of_mem hu]; simp
      · rw [hg_of_notMem hu]; simp
    · simpa [hg0] using TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) g 0 0
  have hgc0_top : TauCeti.fenchelConjugate (innerₗ ℝ) g 0 ≠ ⊤ := by
    rw [hgc0_eq]; exact EReal.coe_ne_top 0
  have hstep_x (μf : ℝ) (τ : ℕ → ℝ) :
      (asgardState f g K μf 0 τ 1 0 0 0 1).x = -5 ∧
        primalObj f g K (asgardState f g K μf 0 τ 1 0 0 0 1).x = ⊤ := by
    have hy1 : asgardDualStep g K 0 (asgardBeta τ 1 0) 0 = 0 := by
      rw [asgardBeta_zero, asgardDualStep_eq_smoothedGrad, show K 0 = 0 from rfl]
      have hsm_le : smoothedFunc g 1 0 0 ≤ 0 := by
        simpa [hg0] using smoothedFunc_le_toReal hg zero_lt_one 0 (u := 0)
          (by rw [hg0]; exact EReal.coe_ne_top 0)
      exact (eq_smoothedGrad_of_smoothedFunc_le hg zero_lt_one 0 0 0 hgc0_top
        (by simpa [hgc0_eq] using hsm_le)).symm
    have hL0 : asgardL K 0 τ 1 0 = 1 := by rw [asgardL_zero, hK_norm]; norm_num
    have hx1_eq : (asgardState f g K μf 0 τ 1 0 0 0 1).x = asgardPrimalStep f K 1 0 0 := by
      rw [asgardState_succ_x, asgardState_zero, hy1, hL0]
    set x₁ := asgardPrimalStep f K 1 0 0
    have hsub := smul_sub_mem_subdifferential_asgardPrimalStep hf K zero_lt_one 0 0
    rw [one_smul, zero_sub, map_zero, sub_zero] at hsub
    have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hsub
      (show f (-5) ≠ ⊤ from EReal.coe_ne_top _)
    change (f x₁).toReal + innerₗ ℝ (-5 - x₁) (-x₁) ≤ (f (-5)).toReal at hineq
    simp only [f, EReal.toReal_coe, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hineq
    have hx_res : (asgardState f g K μf 0 τ 1 0 0 0 1).x = -5 :=
      hx1_eq.trans (by nlinarith [sq_nonneg (x₁ + 5)])
    refine ⟨hx_res, ?_⟩
    rw [hx_res, primalObj_apply, show K (-5) = -5 from rfl,
      hg_of_notMem (fun h ↦ by linarith [h.1])]
    exact EReal.add_top_of_ne_bot (hf.ne_bot (-5))
  obtain ⟨hcub_x, hcub_top⟩ := hstep_x 0 asgardCubicTau
  obtain ⟨hquad_x, hquad_top⟩ := hstep_x 1 (asgardQuadTau 1)
  exact ⟨hf, hg, hf_sc, hslater, hsp, hg_lip, hK_ne, hβ_cond, EReal.coe_ne_top _, hgc0_top,
    hcub_x, hcub_top, hquad_x, hquad_top⟩

/-- One-dimensional counterexample showing that restricting `MfStar`-Lipschitz continuity of `f⋆`
to `dom(f⋆)` in the general convex schedule (`μf = 0`, `asgardCubicTau`) allows
`dualObj f g K ỹ^1 = ⊤` (`ỹ^1 = 1`), even when `f ≡ 0` and `g(y) = y^2 / 2` are proper, closed,
and convex, Slater's condition holds, `(0, 0)` is a saddle point, and `f⋆` (`0` at `0`, `⊤`
elsewhere) is `0`-Lipschitz on `dom(f⋆) = {0}`. -/
theorem erratum_restricted_lipschitz_dual_infinite :
    let f : ℝ → EReal := fun _ ↦ 0
    let g : ℝ → EReal := fun y ↦ ((1 / 2 * y ^ 2 : ℝ) : EReal)
    let K : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    VariationalAnalysis.InGamma0 f ∧ VariationalAnalysis.InGamma0 g ∧
      (0 : ℝ) ∈ intrinsicInterior ℝ ({u : ℝ | g u ≠ ⊤} - K '' {x : ℝ | f x ≠ ⊤}) ∧
      IsSaddlePoint f g K 0 0 ∧
      LipschitzOnWith 0 (fun z ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) f z).toReal)
        {z : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) f z ≠ ⊤} ∧
      K ≠ 0 ∧ f 2 ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ ℝ) g 0 ≠ ⊤ ∧
      (asgardState f g K 0 0 asgardCubicTau 1 2 0 0 1).yTilde = 1 ∧
      dualObj f g K (asgardState f g K 0 0 asgardCubicTau 1 2 0 0 1).yTilde = ⊤ := by
  dsimp only
  set f : ℝ → EReal := fun _ ↦ 0
  set g : ℝ → EReal := fun y ↦ ((1 / 2 * y ^ 2 : ℝ) : EReal)
  set K : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hf : VariationalAnalysis.InGamma0 f := by
    refine VariationalAnalysis.inGamma0_iff.2
      ⟨⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩, continuous_const.lowerSemicontinuous,
        ?_⟩
    have hepi : {p : ℝ × ℝ | f p.1 ≤ p.2} = Set.univ ×ˢ Set.Ici 0 := by ext ⟨_, r⟩; simp [f]
    rw [hepi]; exact convex_univ.prod (convex_Ici 0)
  have hg_sc : VariationalAnalysis.IsStronglyConvexWith 1 g := by
    rw [VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
    exact ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]⟩
  have hg : VariationalAnalysis.InGamma0 g := by
    refine VariationalAnalysis.inGamma0_iff.2
      ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_, hg_sc.convex_epigraph zero_le_one⟩
    exact (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_id.pow 2))).lowerSemicontinuous
  have hslater : (0 : ℝ) ∈ intrinsicInterior ℝ ({u : ℝ | g u ≠ ⊤} - K '' {x : ℝ | f x ≠ ⊤}) := by
    have huniv : {u : ℝ | g u ≠ ⊤} - K '' {x : ℝ | f x ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun v ↦
        ⟨v, EReal.coe_ne_top _, 0, ⟨0, EReal.coe_ne_top 0, rfl⟩, sub_zero v⟩
    rw [huniv, TauCeti.intrinsicInterior_univ]; exact mem_univ 0
  have hsp : IsSaddlePoint f g K 0 0 := by
    rw [isSaddlePoint_iff_mem_subdifferential hf hg K 0 0]
    refine ⟨(TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) hf.ne_bot
        (EReal.coe_ne_top 0)).2 fun _ _ ↦ by simp [f],
      (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) hg.ne_bot
        (EReal.coe_ne_top _)).2 fun u _ ↦ ?_⟩
    simp only [g, K, ContinuousLinearMap.id_apply, EReal.toReal_coe, innerₗ_apply_apply,
      inner_zero_right]
    nlinarith [sq_nonneg u]
  have hfc_ne : ∀ {z : ℝ}, z ≠ 0 → TauCeti.fenchelConjugate (innerₗ ℝ) f z = ⊤ := fun {z} hz ↦ by
    by_contra htop
    have hbot := TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) (show f 0 ≠ ⊤ from EReal.coe_ne_top 0) z
    set c : ℝ := (TauCeti.fenchelConjugate (innerₗ ℝ) f z).toReal
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) f ((c + 1) / z) z
    rw [(EReal.coe_toReal htop hbot).symm] at hle
    simp only [f, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, sub_zero,
      EReal.coe_le_coe_iff] at hle
    linarith [mul_div_cancel₀ (c + 1) hz]
  have hfc_lip : LipschitzOnWith 0 (fun z ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) f z).toReal)
      {z : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) f z ≠ ⊤} := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have hz₁0 : z₁ = 0 := by by_contra h; exact hz₁ (hfc_ne h)
    have hz₂0 : z₂ = 0 := by by_contra h; exact hz₂ (hfc_ne h)
    subst hz₁0 hz₂0; simp
  have hK_ne : K ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [K] using DFunLike.congr_fun h0 (1 : ℝ))
  have hgc_eq : ∀ y : ℝ, TauCeti.fenchelConjugate (innerₗ ℝ) g y = ((1 / 2 * y ^ 2 : ℝ) : EReal) :=
    fun y ↦ le_antisymm
      (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun u ↦ by
        simp only [g, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        nlinarith [sq_nonneg (u - y)])
      (by
        have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) g y y
        simp only [g, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub] at h
        exact (EReal.coe_le_coe_iff.2 (by linarith)).trans h)
  have hgc0_top : TauCeti.fenchelConjugate (innerₗ ℝ) g 0 ≠ ⊤ := by
    rw [hgc_eq 0]; exact EReal.coe_ne_top _
  have hy1_eq : smoothedGrad g 1 0 2 = 1 := by
    set y₁ := smoothedGrad g 1 0 2
    have hsub := sub_smul_smoothedGrad_mem_subdifferential_fenchelConjugate hg zero_lt_one 0 2
    change 2 - (1 : ℝ) • (y₁ - 0) ∈
      TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) g) y₁ at hsub
    have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hsub
      (by rw [hgc_eq 1]; exact EReal.coe_ne_top _)
    rw [hgc_eq y₁, hgc_eq 1] at hineq
    simp only [one_smul, sub_zero, EReal.toReal_coe, innerₗ_apply_apply, RCLike.inner_apply,
      conj_trivial] at hineq
    nlinarith [sq_nonneg (y₁ - 1)]
  have hyTilde1 : (asgardState f g K 0 0 asgardCubicTau 1 2 0 0 1).yTilde = 1 := by
    rw [asgardState_succ_yTilde, asgardState_zero, asgardCubicTau_zero, asgardState_succ_y,
      asgardState_zero, asgardBeta_zero, asgardDualStep_eq_smoothedGrad]
    simpa [K] using hy1_eq
  have hd_top : dualObj f g K (asgardState f g K 0 0 asgardCubicTau 1 2 0 0 1).yTilde = ⊤ := by
    rw [hyTilde1, dualObj_apply]
    have hadj1 : -ContinuousLinearMap.adjoint K 1 ≠ 0 := fun h0 ↦ by
      have h := ContinuousLinearMap.adjoint_inner_right K (1 : ℝ) (1 : ℝ)
      rw [neg_eq_zero.mp h0] at h; simp [K] at h
    rw [hfc_ne hadj1]; exact EReal.top_add_of_ne_bot (hg.fenchelConjugate.ne_bot 1)
  exact ⟨hf, hg, hslater, hsp, hfc_lip, hK_ne, EReal.coe_ne_top 0, hgc0_top, hyTilde1, hd_top⟩

end ErrataCounterexamples

/-! ### Section 4 — Concrete Composite Regression Rates and Intended-Domain Witness -/

section ConcreteApplications

/-- **Square-root LASSO $O(1/k)$ primal convergence rate**: for any `K ≠ 0`, `b`, `lam > 0`, and
`β₀ > 0`, there exists a global minimizer `xStar` of `‖K x - b‖₂ + lam * ‖x‖₁` such that the last
primal iterate `x^k` of ASGARD+ (`ρ = 0`, `asgardCubicTau`, `yTilde₀ = 0`) achieves the explicit
$O(1/k)$ objective residual bound for all `1 ≤ k`. -/
theorem sqrtLasso_primal_rate {p n : ℕ}
    {K : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hK : K ≠ 0)
    (b : EuclideanSpace ℝ (Fin n)) {lam β₀ : ℝ} (hlam : 0 < lam) (hβ₀ : 0 < β₀)
    (x₀ : EuclideanSpace ℝ (Fin p)) (yDot : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar : EuclideanSpace ℝ (Fin p),
      IsMinOn (primalObj (elasticNetReg lam 0) (shiftedNormLoss b) K) Set.univ xStar ∧
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        ‖K (asgardState (elasticNetReg lam 0) (shiftedNormLoss b) K 0 0
            asgardCubicTau β₀ x₀ 0 yDot k).x - b‖ +
          lam * EuclideanSpace.l1Norm (asgardState (elasticNetReg lam 0) (shiftedNormLoss b) K 0 0
            asgardCubicTau β₀ x₀ 0 yDot k).x -
          (‖K xStar - b‖ + lam * EuclideanSpace.l1Norm xStar) ≤
        ‖K‖ ^ 2 / (2 * β₀ * (k : ℝ)) * ‖x₀ - xStar‖ ^ 2 +
          β₀ / ((k : ℝ) + 1) * (‖yDot‖ + 1) ^ 2 := by
  have hf := inGamma0_elasticNetReg (p := p) hlam.le le_rfl
  have hg := inGamma0_shiftedNormLoss b
  obtain ⟨xStar, yStar, hsp⟩ := exists_isSaddlePoint_elasticNet_shiftedNormLoss hlam le_rfl b K
  have hyTilde₀ := (fenchelConjugate_shiftedNormLoss_ne_top_iff b 0).2 (by simp)
  refine ⟨xStar, hsp.isMinOn_primalObj hf hg, fun k hk ↦ ?_⟩
  obtain ⟨-, hrate⟩ := toReal_primalObj_sub_primalOptVal_asgardCubicTau_le hf hg hK hsp
    (shiftedNormLoss_ne_top b) (lipschitzWith_one_toReal_shiftedNormLoss b) hβ₀
    (elasticNetReg_ne_top lam 0 x₀) hyTilde₀ yDot hk
  have hopt_eq := (hsp.primalOptVal_eq_coe_saddleLagrangian hf hg).trans
    (hsp.primalObj_eq_coe_saddleLagrangian hf hg).symm
  rw [hopt_eq, primalObj_elasticNetReg_shiftedNormLoss, primalObj_elasticNetReg_shiftedNormLoss,
    EReal.toReal_coe, EReal.toReal_coe, NNReal.coe_one] at hrate
  linarith

/-- **Elastic-net square-root regression $O(1/k^2)$ primal convergence rate**: for any `K ≠ 0`, `b`,
`lam > 0`, `ρ > 0`, and `382 / 1000 * ‖K‖ ^ 2 / ρ ≤ β₀`, there exists a global minimizer `xStar`
of `‖K x - b‖₂ + lam * ‖x‖₁ + (ρ / 2) * ‖x‖₂²` such that the last primal iterate `x^k` of ASGARD+
(`μf = ρ`, `asgardQuadTau 1`, `yTilde₀ = 0`) achieves the explicit $O(1/k^2)$ objective residual
bound for all `1 ≤ k`. -/
theorem elasticNetSqrtLasso_primal_rate {p n : ℕ}
    {K : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hK : K ≠ 0)
    (b : EuclideanSpace ℝ (Fin n)) {lam ρ β₀ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    (hβ₀ : 382 / 1000 * ‖K‖ ^ 2 / ρ ≤ β₀)
    (x₀ : EuclideanSpace ℝ (Fin p)) (yDot : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar : EuclideanSpace ℝ (Fin p),
      IsMinOn (primalObj (elasticNetReg lam ρ) (shiftedNormLoss b) K) Set.univ xStar ∧
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        (‖K (asgardState (elasticNetReg lam ρ) (shiftedNormLoss b) K ρ 0
            (asgardQuadTau 1) β₀ x₀ 0 yDot k).x - b‖ +
          lam * EuclideanSpace.l1Norm (asgardState (elasticNetReg lam ρ) (shiftedNormLoss b) K ρ 0
            (asgardQuadTau 1) β₀ x₀ 0 yDot k).x +
          ρ / 2 * ‖(asgardState (elasticNetReg lam ρ) (shiftedNormLoss b) K ρ 0
            (asgardQuadTau 1) β₀ x₀ 0 yDot k).x‖ ^ 2) -
          (‖K xStar - b‖ + lam * EuclideanSpace.l1Norm xStar + ρ / 2 * ‖xStar‖ ^ 2) ≤
        2 * ‖K‖ ^ 2 * ‖x₀ - xStar‖ ^ 2 / (β₀ * ((k : ℝ) + 1) ^ 2) +
          10 * β₀ * (‖yDot‖ + 1) ^ 2 / ((k : ℝ) + 3) ^ 2 := by
  have hf := inGamma0_elasticNetReg (p := p) hlam.le hρ.le
  have hg := inGamma0_shiftedNormLoss b
  have hf_sc := isStronglyConvexWith_elasticNetReg (p := p) (ρ := ρ) hlam.le
  obtain ⟨xStar, yStar, hsp⟩ := exists_isSaddlePoint_elasticNet_shiftedNormLoss hlam hρ.le b K
  have hyTilde₀ := (fenchelConjugate_shiftedNormLoss_ne_top_iff b 0).2 (by simp)
  refine ⟨xStar, hsp.isMinOn_primalObj hf hg, fun k hk ↦ ?_⟩
  obtain ⟨-, hrate⟩ := toReal_primalObj_sub_primalOptVal_asgardQuadTau_le hf hg hρ hf_sc hK hsp
    (shiftedNormLoss_ne_top b) (lipschitzWith_one_toReal_shiftedNormLoss b) hβ₀
    (elasticNetReg_ne_top lam ρ x₀) hyTilde₀ yDot hk
  have hopt_eq := (hsp.primalOptVal_eq_coe_saddleLagrangian hf hg).trans
    (hsp.primalObj_eq_coe_saddleLagrangian hf hg).symm
  rw [hopt_eq, primalObj_elasticNetReg_shiftedNormLoss, primalObj_elasticNetReg_shiftedNormLoss,
    EReal.toReal_coe, EReal.toReal_coe, NNReal.coe_one] at hrate
  exact hrate

private lemma exists_saddle_quadBallIndicator_two_shiftedNormLoss
    {μ : ℝ} (hμ : 0 ≤ μ) (b : EuclideanSpace ℝ (Fin 2)) :
    ∃ (xStar yStar : EuclideanSpace ℝ (Fin 2)),
      xStar ∈ closedBall 0 2 ∧ yStar ∈ closedBall 0 1 ∧
      IsSaddlePoint (quadBallIndicator μ 2) (shiftedNormLoss b)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) xStar yStar := by
  set K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let obj : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ μ / 2 * ‖x‖ ^ 2 + ‖K x - b‖
  have hcont : Continuous obj :=
    (continuous_const.mul (continuous_norm.pow 2)).add
      (continuous_norm.comp (K.continuous.sub continuous_const))
  obtain ⟨xStar, hxStar_B, hmin_B⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).exists_isMinOn
      ⟨0, mem_closedBall_self (by norm_num)⟩ hcont.continuousOn
  have hxStar_le : ‖xStar‖ ≤ 2 := mem_closedBall_zero_iff.1 hxStar_B
  have hmin : IsMinOn (primalObj (quadBallIndicator μ 2) (shiftedNormLoss b) K) Set.univ xStar := by
    intro x _
    change primalObj (quadBallIndicator μ 2) (shiftedNormLoss b) K xStar ≤
      primalObj (quadBallIndicator μ 2) (shiftedNormLoss b) K x
    rw [primalObj_apply, quadBallIndicator_of_le μ hxStar_le, shiftedNormLoss_apply,
      ← EReal.coe_add]
    by_cases hx : ‖x‖ ≤ 2
    · rw [primalObj_apply, quadBallIndicator_of_le μ hx, shiftedNormLoss_apply, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact hmin_B (mem_closedBall_zero_iff.2 hx)
    · rw [primalObj_apply, quadBallIndicator_of_lt μ (not_le.1 hx),
        EReal.top_add_of_ne_bot (shiftedNormLoss_ne_bot b (K x))]
      exact le_top
  have hslater :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ intrinsicInterior ℝ
        ({u : EuclideanSpace ℝ (Fin 2) | shiftedNormLoss b u ≠ ⊤} -
          K '' {x : EuclideanSpace ℝ (Fin 2) | quadBallIndicator μ 2 x ≠ ⊤}) := by
    have huniv : {u : EuclideanSpace ℝ (Fin 2) | shiftedNormLoss b u ≠ ⊤} -
        K '' {x : EuclideanSpace ℝ (Fin 2) | quadBallIndicator μ 2 x ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun y ↦
        ⟨y, shiftedNormLoss_ne_top b y, 0,
          ⟨0, quadBallIndicator_zero_mem μ (by norm_num), K.map_zero⟩, sub_zero y⟩
    rw [huniv, TauCeti.intrinsicInterior_univ]; exact mem_univ 0
  obtain ⟨yStar, hsp⟩ := exists_isSaddlePoint_of_slater
    (inGamma0_quadBallIndicator hμ (by norm_num))
    (inGamma0_shiftedNormLoss b) hslater
    (quadBallIndicator_ne_top_iff.2 hxStar_le) (shiftedNormLoss_ne_top b (K xStar)) hmin
  exact ⟨xStar, yStar, hxStar_B,
    mem_closedBall_zero_iff.2
      ((fenchelConjugate_shiftedNormLoss_ne_top_iff b yStar).1 (isSaddlePoint_iff.1 hsp).2.1),
    hsp⟩

/-- **Joint three-criterion sublinear convergence on `EuclideanSpace ℝ (Fin 2)`**: for any
observation vector `b`, dual center `yDot`, and initial primal point `x₀ ∈ closedBall 0 2`, with
`K = id ≠ 0`, `X = closedBall 0 2`, `Y = closedBall 0 1`, and `g = shiftedNormLoss b`, both the
general convex model `f₀ = quadBallIndicator 0 2` (`asgardCubicTau`, `β₀ = 1`) and the `1`-strongly
convex model `f₁ = quadBallIndicator 1 2` (`asgardQuadTau 1`, `β₀ = 1`) simultaneously satisfy all
three gap, primal-residual, and dual-residual convergence bounds for every `1 ≤ k`. -/
theorem joint_sublinear_rates_quadBallIndicator_shiftedNormLoss
    (b yDot : EuclideanSpace ℝ (Fin 2)) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ closedBall 0 2) :
    let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let X : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 2
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    let g := shiftedNormLoss b
    let f₀ := quadBallIndicator (H := EuclideanSpace ℝ (Fin 2)) 0 2
    let f₁ := quadBallIndicator (H := EuclideanSpace ℝ (Fin 2)) 1 2
    K ≠ 0 ∧
      (∃ xStar₀ ∈ X, ∃ yStar₀ ∈ Y, IsSaddlePoint f₀ g K xStar₀ yStar₀ ∧
        ∀ ⦃k : ℕ⦄, 1 ≤ k →
          let s₀ := asgardState f₀ g K 0 0 asgardCubicTau 1 x₀ 0 yDot k
          0 ≤ gapFunc f₀ g K X Y s₀.x s₀.yTilde ∧
            gapFunc f₀ g K X Y s₀.x s₀.yTilde ≤
              1 / (2 * (k : ℝ)) * sSup ((fun x ↦ ‖x₀ - x‖ ^ 2) '' X) +
                1 / ((k : ℝ) + 1) * sSup ((fun y ↦ ‖y - yDot‖ ^ 2) '' Y) ∧
            primalObj f₀ g K s₀.x ≠ ⊤ ∧
            (primalObj f₀ g K s₀.x).toReal - (primalOptVal f₀ g K).toReal ≤
              1 / (2 * (k : ℝ)) * ‖x₀ - xStar₀‖ ^ 2 +
                1 / ((k : ℝ) + 1) * (‖yDot‖ + 1) ^ 2 ∧
            dualObj f₀ g K s₀.yTilde ≠ ⊤ ∧
            (dualObj f₀ g K s₀.yTilde).toReal - (dualOptVal f₀ g K).toReal ≤
              1 / (2 * (k : ℝ)) * (‖x₀‖ + 2) ^ 2 +
                1 / ((k : ℝ) + 1) * ‖yDot - yStar₀‖ ^ 2) ∧
      (∃ xStar₁ ∈ X, ∃ yStar₁ ∈ Y, IsSaddlePoint f₁ g K xStar₁ yStar₁ ∧
        ∀ ⦃k : ℕ⦄, 1 ≤ k →
          let s₁ := asgardState f₁ g K 1 0 (asgardQuadTau 1) 1 x₀ 0 yDot k
          0 ≤ gapFunc f₁ g K X Y s₁.x s₁.yTilde ∧
            gapFunc f₁ g K X Y s₁.x s₁.yTilde ≤
              2 / ((k : ℝ) + 1) ^ 2 * sSup ((fun x ↦ ‖x₀ - x‖ ^ 2) '' X) +
                10 / ((k : ℝ) + 3) ^ 2 * sSup ((fun y ↦ ‖yDot - y‖ ^ 2) '' Y) ∧
            primalObj f₁ g K s₁.x ≠ ⊤ ∧
            (primalObj f₁ g K s₁.x).toReal - (primalOptVal f₁ g K).toReal ≤
              2 * ‖x₀ - xStar₁‖ ^ 2 / ((k : ℝ) + 1) ^ 2 +
                10 * (‖yDot‖ + 1) ^ 2 / ((k : ℝ) + 3) ^ 2 ∧
            dualObj f₁ g K s₁.yTilde ≠ ⊤ ∧
            (dualObj f₁ g K s₁.yTilde).toReal - (dualOptVal f₁ g K).toReal ≤
              2 * (‖x₀‖ + 2) ^ 2 / ((k : ℝ) + 1) ^ 2 +
                10 * ‖yDot - yStar₁‖ ^ 2 / ((k : ℝ) + 3) ^ 2) := by
  dsimp only
  set K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  set X : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 2
  set Y : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  set g := shiftedNormLoss b
  set f₀ := quadBallIndicator (H := EuclideanSpace ℝ (Fin 2)) 0 2
  set f₁ := quadBallIndicator (H := EuclideanSpace ℝ (Fin 2)) 1 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; simp [e₀] at this
  have hK_ne : K ≠ 0 := fun h0 ↦ he₀_ne (by simpa [K] using DFunLike.congr_fun h0 e₀)
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin 2)) := ⟨⟨e₀, 0, he₀_ne⟩⟩
  have hK_norm : ‖K‖ = 1 := ContinuousLinearMap.norm_id
  have hg := inGamma0_shiftedNormLoss b
  have hyTilde₀ := (fenchelConjugate_shiftedNormLoss_ne_top_iff b 0).2 (by simp)
  have hY_dom : Y ⊆ {y | TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) g y ≠ ⊤} :=
    fun y hy ↦ (fenchelConjugate_shiftedNormLoss_ne_top_iff b y).2 (mem_closedBall_zero_iff.1 hy)
  have hx₀_le : ‖x₀‖ ≤ 2 := mem_closedBall_zero_iff.1 hx₀
  refine ⟨hK_ne, ?_, ?_⟩
  · have hf₀ := inGamma0_quadBallIndicator (H := EuclideanSpace ℝ (Fin 2))
      le_rfl (by norm_num : (0 : ℝ) ≤ 2)
    have hx₀_f₀ : f₀ x₀ ≠ ⊤ := quadBallIndicator_ne_top_iff.2 hx₀_le
    have hX_dom₀ : X ⊆ {x | f₀ x ≠ ⊤} :=
      fun _ hx ↦ quadBallIndicator_ne_top_iff.2 (mem_closedBall_zero_iff.1 hx)
    obtain ⟨xStar₀, yStar₀, hxStar₀, hyStar₀, hsp₀⟩ :=
      exists_saddle_quadBallIndicator_two_shiftedNormLoss (μ := 0) le_rfl b
    refine ⟨xStar₀, hxStar₀, yStar₀, hyStar₀, hsp₀, fun k hk ↦ ?_⟩
    set s₀ := asgardState f₀ g K 0 0 asgardCubicTau 1 x₀ 0 yDot k
    have hs₀_x : s₀.x ∈ X := mem_closedBall_zero_iff.2 (quadBallIndicator_ne_top_iff.1
      (asgardState_x_ne_top hf₀ g hK_ne 0 le_rfl zero_lt_one asgardCubicTau_mem_Ioc hx₀_f₀ 0 yDot
        k))
    have hs₀_y : s₀.yTilde ∈ Y := mem_closedBall_zero_iff.2
      ((fenchelConjugate_shiftedNormLoss_ne_top_iff b s₀.yTilde).1
        (asgardState_yTilde_ne_top f₀ hg K 0 0 zero_lt_one asgardCubicTau_mem_Ioc x₀ hyTilde₀
          yDot k))
    obtain ⟨-, hgap_nn, hgap_le⟩ := gapFunc_nonneg_and_asgardCubicTau_le hf₀ hg hK_ne hsp₀
      zero_lt_one hx₀_f₀ hyTilde₀ yDot hk isBounded_closedBall isBounded_closedBall
      hX_dom₀ hY_dom hxStar₀ hyStar₀ hs₀_x hs₀_y
    obtain ⟨hpr_top, hpr_le⟩ := toReal_primalObj_sub_primalOptVal_asgardCubicTau_le hf₀ hg hK_ne
      hsp₀ (shiftedNormLoss_ne_top b) (lipschitzWith_one_toReal_shiftedNormLoss b) zero_lt_one
      hx₀_f₀ hyTilde₀ yDot hk
    obtain ⟨hd_top, hd_le⟩ := toReal_dualObj_sub_dualOptVal_asgardCubicTau_le hf₀ hg hK_ne hsp₀
      (fenchelConjugate_quadBallIndicator_ne_top le_rfl (2 : ℝ≥0))
      (lipschitzWith_toReal_fenchelConjugate_quadBallIndicator le_rfl (2 : ℝ≥0)) zero_lt_one
      hx₀_f₀ hyTilde₀ yDot hk
    rw [hK_norm, one_pow, mul_one] at hgap_le hpr_le hd_le
    rw [NNReal.coe_one] at hpr_le; rw [NNReal.coe_ofNat] at hd_le
    exact ⟨hgap_nn, hgap_le, hpr_top, hpr_le, hd_top, hd_le⟩
  · have hf₁ := inGamma0_quadBallIndicator (H := EuclideanSpace ℝ (Fin 2))
      zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
    have hf₁_sc := isStronglyConvexWith_quadBallIndicator (H := EuclideanSpace ℝ (Fin 2)) 1 2
    have hx₀_f₁ : f₁ x₀ ≠ ⊤ := quadBallIndicator_ne_top_iff.2 hx₀_le
    have hX_dom₁ : X ⊆ {x | f₁ x ≠ ⊤} :=
      fun _ hx ↦ quadBallIndicator_ne_top_iff.2 (mem_closedBall_zero_iff.1 hx)
    have hβ_cond : 382 / 1000 * ‖K‖ ^ 2 / 1 ≤ 1 := by rw [hK_norm]; norm_num
    obtain ⟨xStar₁, yStar₁, hxStar₁, hyStar₁, hsp₁⟩ :=
      exists_saddle_quadBallIndicator_two_shiftedNormLoss (μ := 1) zero_le_one b
    refine ⟨xStar₁, hxStar₁, yStar₁, hyStar₁, hsp₁, fun k hk ↦ ?_⟩
    have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
    set s₁ := asgardState f₁ g K 1 0 (asgardQuadTau 1) 1 x₀ 0 yDot k
    have hs₁_x : s₁.x ∈ X := mem_closedBall_zero_iff.2 (quadBallIndicator_ne_top_iff.1
      (asgardState_x_ne_top hf₁ g hK_ne 1 le_rfl zero_lt_one (asgardQuadTau_mem_Ioc h1_mem)
        hx₀_f₁ 0 yDot k))
    have hs₁_y : s₁.yTilde ∈ Y := mem_closedBall_zero_iff.2
      ((fenchelConjugate_shiftedNormLoss_ne_top_iff b s₁.yTilde).1
        (asgardState_yTilde_ne_top f₁ hg K 1 0 zero_lt_one (asgardQuadTau_mem_Ioc h1_mem) x₀
          hyTilde₀ yDot k))
    obtain ⟨-, hgap_nn, hgap_le⟩ := gapFunc_nonneg_and_asgardQuadTau_le hf₁ hg zero_lt_one hf₁_sc
      hK_ne hsp₁ hβ_cond hx₀_f₁ hyTilde₀ yDot hk isBounded_closedBall isBounded_closedBall
      hX_dom₁ hY_dom hxStar₁ hyStar₁ hs₁_x hs₁_y
    obtain ⟨hpr_top, hpr_le⟩ := toReal_primalObj_sub_primalOptVal_asgardQuadTau_le hf₁ hg
      zero_lt_one hf₁_sc hK_ne hsp₁ (shiftedNormLoss_ne_top b)
      (lipschitzWith_one_toReal_shiftedNormLoss b) hβ_cond hx₀_f₁ hyTilde₀ yDot hk
    obtain ⟨hd_top, hd_le⟩ := toReal_dualObj_sub_dualOptVal_asgardQuadTau_le_of_lipschitzWith hf₁
      hg zero_lt_one hf₁_sc hK_ne hsp₁
      (lipschitzWith_toReal_fenchelConjugate_quadBallIndicator zero_le_one (2 : ℝ≥0)) hβ_cond
      hx₀_f₁ hyTilde₀ yDot hk
    rw [hK_norm, one_pow, mul_one, one_mul, mul_one] at hgap_le hpr_le hd_le
    rw [NNReal.coe_one] at hpr_le; rw [NNReal.coe_ofNat] at hd_le
    exact ⟨hgap_nn, hgap_le, hpr_top, hpr_le, hd_top, hd_le⟩

end ConcreteApplications

end Papers.arxiv_2104_01314

end
