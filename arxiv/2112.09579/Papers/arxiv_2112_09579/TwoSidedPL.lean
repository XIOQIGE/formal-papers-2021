module

/- Source paper attribution (adapted work):
Author: Thinh T. Doan, "Convergence Rates of Two-Time-Scale Gradient Descent-Ascent Dynamics for
Solving Nonconvex Min-Max Problems", arXiv:2112.09579 (v1), https://arxiv.org/abs/2112.09579.
Copyright © 2021 Thinh T. Doan. Source paper licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties per Section 5
(Disclaimer of Warranties and Limitation of Liability). Adaptation notice: this Lean 4 module is
an AI-generated formalization adapted from the source preprint. Non-endorsement notice: nothing in
this adaptation implies endorsement by the original author. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Papers.arxiv_2112_09579.GradientDescentAscent

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Optimization.Minimax.PolyakLojasiewiczEnvelope

/-!
# Two-Sided Polyak–Łojasiewicz Min-Max Dynamics and Exponential Convergence

Continuous-time convergence rate analysis of two-time-scale gradient descent-ascent dynamics (GDAD)
under two-sided Polyak–Łojasiewicz (PŁ) conditions on complete real inner product spaces, adapting
Subsection 3.1, Subsection 4.1, and Row 1 of Table 1 of Thinh T. Doan, *Convergence Rates of
Two-Time-Scale Gradient Descent-Ascent Dynamics for Solving Nonconvex Min-Max Problems*
(`arXiv:2112.09579v1`).

## Main declarations

* `Papers.arxiv_2112_09579.SatisfiesTwoSidedPL` (`satisfiesTwoSidedPL_def`,
  `satisfiesTwoSidedPL_iff`, `SatisfiesTwoSidedPL.hasNonemptyArgmax`,
  `SatisfiesTwoSidedPL.nonempty_argminSet`),
  `Papers.arxiv_2112_09579.twoSidedPL_exists_argmax_quadratic_growth`,
  `Papers.arxiv_2112_09579.twoSidedPL_half_mul_infDist_sq_le`,
  `Papers.arxiv_2112_09579.twoSidedPL_exists_nearest_argmax_quadratic_growth`: two-sided PŁ and
  quadratic growth toward `argmaxSet f x`.
* `Papers.arxiv_2112_09579.hasGradientAt_primalMaxVal_of_twoSidedPL`,
  `Papers.arxiv_2112_09579.gradient_primalMaxVal_eq_of_twoSidedPL`,
  `Papers.arxiv_2112_09579.gradX_eq_of_mem_argmaxSet_of_twoSidedPL`,
  `Papers.arxiv_2112_09579.hasLipschitzGrad_primalMaxVal_of_twoSidedPL`,
  `Papers.arxiv_2112_09579.hasLipschitzGrad_primalMaxVal_selection_of_twoSidedPL`,
  `Papers.arxiv_2112_09579.exists_twoSidedPL_not_hasLipschitzGrad_printed_lemma1_fin_two`, and
  `Papers.arxiv_2112_09579.exists_twoSidedPL_not_lipschitz_gradX_selection_printed_lemma1_fin_two`
  (Danskin envelope differentiability, sharp `Lx + Lxy ^ 2 / μy` smoothness, and 2D counterexamples
  to `Lx + Lxy / μy` for both `gradient (primalMaxVal f)` and `x ↦ gradX f x (yStar x)`).
* `Papers.arxiv_2112_09579.twoSidedPLV1`, `Papers.arxiv_2112_09579.twoSidedPLV2`,
  `Papers.arxiv_2112_09579.twoSidedPLLyapunov`,
  `Papers.arxiv_2112_09579.hasDerivAt_twoSidedPLV1_and_le`,
  `Papers.arxiv_2112_09579.deriv_twoSidedPLV1_le`,
  `Papers.arxiv_2112_09579.hasDerivAt_twoSidedPLV2_and_le`,
  `Papers.arxiv_2112_09579.deriv_twoSidedPLV2_le`: Lyapunov potentials and trajectory derivative
  bounds.
* `Papers.arxiv_2112_09579.twoSidedPLMu`, `Papers.arxiv_2112_09579.twoSidedPLKappa`,
  `Papers.arxiv_2112_09579.one_le_twoSidedPLKappa`,
  `Papers.arxiv_2112_09579.twoSidedPLGamma`, `Papers.arxiv_2112_09579.twoSidedPLAlpha`,
  `Papers.arxiv_2112_09579.twoSidedPLBeta`,
  `Papers.arxiv_2112_09579.twoSidedPL_lyapunov_exp_decay_of_isGDADTrajectory`,
  `Papers.arxiv_2112_09579.twoSidedPL_lyapunov_gdad_exp_decay`,
  `Papers.arxiv_2112_09579.twoSidedPL_lyapunov_gdad_le_eps`,
  `Papers.arxiv_2112_09579.twoSidedPL_primalMaxVal_sub_minimaxVal_exp_decay`,
  `Papers.arxiv_2112_09579.twoSidedPL_v2_exp_decay`,
  `Papers.arxiv_2112_09579.twoSidedPL_infDist_argmaxSet_sq_exp_decay`,
  `Papers.arxiv_2112_09579.twoSidedPL_infDist_argminSet_sq_exp_decay`,
  `Papers.arxiv_2112_09579.exists_nonconvex_nonconcave_twoSidedPL_witness_fin_two`: condition
  number, step sizes, exponential contraction (Lyapunov, primal suboptimality, fast gap, and
  squared distances to `argmaxSet f (x t)` and `argminSet f yStar`), `O(κ² log(1 / ε))` horizon,
  and 2D witness.

## Source correspondence

* `\label{subsec:2-sided-PL}`, `\label{def:two-sided-PL}`, `\label{def:two-sided-PL:ineq}`,
  `\label{eq:QG}` (`two-sided-PL.tex`): `SatisfiesTwoSidedPL`,
  `SatisfiesTwoSidedPL.hasNonemptyArgmax`, `SatisfiesTwoSidedPL.nonempty_argminSet`,
  `twoSidedPL_exists_argmax_quadratic_growth`, `twoSidedPL_half_mul_infDist_sq_le`,
  `twoSidedPL_exists_nearest_argmax_quadratic_growth`.
* `\label{lem:Nouiehed_NEURIPS2019}` (`two-sided-PL.tex:35–37`):
  `hasGradientAt_primalMaxVal_of_twoSidedPL`, `gradient_primalMaxVal_eq_of_twoSidedPL`,
  `gradX_eq_of_mem_argmaxSet_of_twoSidedPL`, `hasLipschitzGrad_primalMaxVal_of_twoSidedPL`,
  `hasLipschitzGrad_primalMaxVal_selection_of_twoSidedPL`,
  `exists_twoSidedPL_not_hasLipschitzGrad_printed_lemma1_fin_two`,
  `exists_twoSidedPL_not_lipschitz_gradX_selection_printed_lemma1_fin_two`.
* `\label{two-sided-PLLyapunov_V1}`, `\label{two-sided-PLLyapunov_V2}`,
  `\label{two-sided-PL:lem:V12_dot}`, `\label{two-sided-PLlem:V12_dot:ineq1}`,
  `\label{two-sided-PLlem:V12_dot:ineq2}` (`two-sided-PL.tex`), and
  `\label{analysis:proof:two-sided-PL:lem:V12_dot}`, `\label{two-sided-PLlem:V12_dot:Eq1}`
  (`analysis.tex`): `twoSidedPLV1`, `twoSidedPLV2`, `twoSidedPLLyapunov`,
  `hasDerivAt_twoSidedPLV1_and_le`, `deriv_twoSidedPLV1_le`, `hasDerivAt_twoSidedPLV2_and_le`,
  `deriv_twoSidedPLV2_le`.
* `\label{def:condition_number}`, `\label{two-sided-PL:thm:stepsize}`, `\label{thm:PL}`,
  `\label{two-sided-PLthm:rate}`, `\label{two-sided-PLthm:Eq1}` (`two-sided-PL.tex:22`), and
  `\label{table:comparison}` Row 1 (`results.tex`): `twoSidedPLMu`, `twoSidedPLKappa`,
  `one_le_twoSidedPLKappa`, `twoSidedPLGamma`, `twoSidedPLAlpha`, `twoSidedPLBeta`,
  `twoSidedPL_lyapunov_exp_decay_of_isGDADTrajectory`, `twoSidedPL_lyapunov_gdad_exp_decay`,
  `twoSidedPL_lyapunov_gdad_le_eps`, `twoSidedPL_primalMaxVal_sub_minimaxVal_exp_decay`,
  `twoSidedPL_v2_exp_decay`, `twoSidedPL_infDist_argmaxSet_sq_exp_decay`,
  `twoSidedPL_infDist_argminSet_sq_exp_decay`.

## Formalization notes

* In `\label{lem:Nouiehed_NEURIPS2019}` (`two-sided-PL.tex:35–37`), the gradient Lipschitz constant
  of `x ↦ max_y f(x, y)` is printed as `Lx + Lxy / μy` rather than `Lx + Lxy ^ 2 / μy`
  (Nouiehed et al.). `hasLipschitzGrad_primalMaxVal_of_twoSidedPL` proves `Lx + Lxy ^ 2 / μy`;
  `exists_twoSidedPL_not_hasLipschitzGrad_printed_lemma1_fin_two` refutes `4 + 4 / 1 = 8` for
  `gradient (primalMaxVal f)` on `EuclideanSpace ℝ (Fin 2)`, and
  `exists_twoSidedPL_not_lipschitz_gradX_selection_printed_lemma1_fin_two` directly refutes
  `(4 + 4 / 1)`-Lipschitz continuity of `x ↦ gradX f x (yStar x)` for every fiberwise maximizer
  selection `yStar`. `\label{two-sided-PL:lem:V12_dot}` and `\label{thm:PL}` are unaffected
  because `\label{eq:QG}` and cross-Lipschitzness directly yield `Lxy ^ 2 / μy`.
-/

@[expose] public section
noncomputable section
open Filter Metric Set Topology
open scoped NNReal InnerProductSpace
namespace Papers.arxiv_2112_09579

open Optimization

/-! ### 1. Two-Sided Polyak–Łojasiewicz Condition and Fiberwise Quadratic Growth -/

section TwoSidedPL
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Two-sided Polyak–Łojasiewicz condition (`\label{def:two-sided-PL}`,
`\label{def:two-sided-PL:ineq}`): positive constants `0 < μx, μy ≤ min Lx (min Ly Lxy)`, fiberwise
boundedness below in `x` and above in `y`, and global PŁ gradient dominance in both variables. -/
def SatisfiesTwoSidedPL (Lx Ly Lxy μx μy : ℝ) (f : E₁ → E₂ → ℝ) : Prop :=
  0 < μx ∧ 0 < μy ∧ μx ≤ min Lx (min Ly Lxy) ∧ μy ≤ min Lx (min Ly Lxy) ∧
    (∀ y, BddBelow (Set.range (fun x ↦ f x y))) ∧ (∀ x, BddAbove (Set.range (f x))) ∧
    (∀ x y, 2 * μx * (f x y - dualMinVal f y) ≤ ‖gradX f x y‖ ^ 2) ∧
    ∀ x y, 2 * μy * (primalMaxVal f x - f x y) ≤ ‖gradY f x y‖ ^ 2
theorem satisfiesTwoSidedPL_def (Lx Ly Lxy μx μy : ℝ) (f : E₁ → E₂ → ℝ) :
    SatisfiesTwoSidedPL Lx Ly Lxy μx μy f =
      (0 < μx ∧ 0 < μy ∧ μx ≤ min Lx (min Ly Lxy) ∧ μy ≤ min Lx (min Ly Lxy) ∧
        (∀ y, BddBelow (Set.range (fun x ↦ f x y))) ∧ (∀ x, BddAbove (Set.range (f x))) ∧
        (∀ x y, 2 * μx * (f x y - dualMinVal f y) ≤ ‖gradX f x y‖ ^ 2) ∧
        ∀ x y, 2 * μy * (primalMaxVal f x - f x y) ≤ ‖gradY f x y‖ ^ 2) := rfl
@[simp, grind =] theorem satisfiesTwoSidedPL_iff {Lx Ly Lxy μx μy : ℝ} {f : E₁ → E₂ → ℝ} :
    SatisfiesTwoSidedPL Lx Ly Lxy μx μy f ↔
      0 < μx ∧ 0 < μy ∧ μx ≤ min Lx (min Ly Lxy) ∧ μy ≤ min Lx (min Ly Lxy) ∧
        (∀ y, BddBelow (Set.range (fun x ↦ f x y))) ∧ (∀ x, BddAbove (Set.range (f x))) ∧
        (∀ x y, 2 * μx * (f x y - dualMinVal f y) ≤ ‖gradX f x y‖ ^ 2) ∧
        ∀ x y, 2 * μy * (primalMaxVal f x - f x y) ≤ ‖gradY f x y‖ ^ 2 := Iff.rfl

namespace SatisfiesTwoSidedPL
variable {Lx Ly Lxy μx μy : ℝ} {f : E₁ → E₂ → ℝ}

/-- Positivity `0 < μx` of the primal Polyak–Łojasiewicz constant. -/
theorem μx_pos (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) : 0 < μx := h.1
/-- Positivity `0 < μy` of the dual Polyak–Łojasiewicz constant. -/
theorem μy_pos (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) : 0 < μy := h.2.1
/-- Upper bound `μx ≤ min Lx (min Ly Lxy)` on the primal PŁ constant. -/
theorem μx_le_min (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) :
    μx ≤ min Lx (min Ly Lxy) := h.2.2.1
/-- Upper bound `μy ≤ min Lx (min Ly Lxy)` on the dual PŁ constant. -/
theorem μy_le_min (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) :
    μy ≤ min Lx (min Ly Lxy) := h.2.2.2.1
/-- Derived bound `μx ≤ Lxy` under `SatisfiesTwoSidedPL`. -/
theorem μx_le_lxy (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) : μx ≤ Lxy :=
  h.μx_le_min.trans ((min_le_right _ _).trans (min_le_right _ _))
/-- Derived bound `μy ≤ Lxy` under `SatisfiesTwoSidedPL`. -/
theorem μy_le_lxy (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) : μy ≤ Lxy :=
  h.μy_le_min.trans ((min_le_right _ _).trans (min_le_right _ _))
/-- Fiberwise lower boundedness `BddBelow (Set.range (fun x ↦ f x y))` in `x`. -/
theorem bddBelow_x (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) (y : E₂) :
    BddBelow (Set.range (fun x ↦ f x y)) := h.2.2.2.2.1 y
/-- Fiberwise upper boundedness `BddAbove (Set.range (f x))` in `y`. -/
theorem bddAbove_y (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) (x : E₁) :
    BddAbove (Set.range (f x)) := h.2.2.2.2.2.1 x
/-- Pointwise primal Polyak–Łojasiewicz inequality in `x`. -/
theorem pl_x (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) (x : E₁) (y : E₂) :
    2 * μx * (f x y - dualMinVal f y) ≤ ‖gradX f x y‖ ^ 2 := h.2.2.2.2.2.2.1 x y
/-- Pointwise dual Polyak–Łojasiewicz inequality in `y`. -/
theorem pl_y (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) (x : E₁) (y : E₂) :
    2 * μy * (primalMaxVal f x - f x y) ≤ ‖gradY f x y‖ ^ 2 := h.2.2.2.2.2.2.2 x y

/-- Each primal slice `x ↦ f x y` satisfies `TauCeti.IsPolyakLojasiewicz` with parameter `μx` and
optimal value `dualMinVal f y`. -/
theorem isPolyakLojasiewicz_x (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) (y : E₂) :
    TauCeti.IsPolyakLojasiewicz μx (dualMinVal f y) (fun x ↦ f x y) (fun x ↦ gradX f x y) :=
  TauCeti.isPolyakLojasiewicz_iff.2
    ⟨h.μx_pos, fun x ↦ ⟨dualMinVal_le_of_bddBelow (h.bddBelow_x y) x, h.pl_x x y⟩⟩

private lemma pl_y_sSup (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) (x : E₁) (y : E₂) :
    2 * μy * (sSup (Set.range (f x)) - f x y) ≤ ‖gradY f x y‖ ^ 2 := by
  rw [← primalMaxVal_def]; exact h.pl_y x y

/-- Under `HasBlockLipschitzGrad`, two-sided PŁ implies `HasNonemptyArgmax f`. -/
theorem hasNonemptyArgmax (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) : HasNonemptyArgmax f :=
  hasNonemptyArgmax_iff.2 fun x ↦
    let ⟨yStar, hyStar, _⟩ := exists_isMaxOn_univ_of_pl
      hLip.hasLipschitzGrad_y h.μy_pos h.bddAbove_y h.pl_y_sSup x
    ⟨yStar, mem_argmaxSet_iff.2 fun y' ↦ hyStar (mem_univ y')⟩

/-- Under `HasBlockLipschitzGrad`, two-sided PŁ implies `(argminSet f y).Nonempty` for all `y`. -/
theorem nonempty_argminSet (h : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (y : E₂) : (argminSet f y).Nonempty :=
  let ⟨xStar, _, hmin, _⟩ := exists_isMin_and_quadratic_growth_of_isPolyakLojasiewicz
    (hLip.hasLipschitzGrad_x y) (h.isPolyakLojasiewicz_x y) 0
  ⟨xStar, mem_argminSet_iff.2 hmin⟩

end SatisfiesTwoSidedPL

/-- Quadratic growth toward an attained fiberwise maximizer (`\label{eq:QG}`). -/
theorem twoSidedPL_exists_argmax_quadratic_growth {Lx Ly Lxy μx μy : ℝ} {f : E₁ → E₂ → ℝ}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (x : E₁) (y : E₂) :
    ∃ yStar ∈ argmaxSet f x, (μy / 2) * ‖y - yStar‖ ^ 2 ≤ primalMaxVal f x - f x y := by
  obtain ⟨yStar, _, hmax, hqg⟩ := exists_isMax_and_quadratic_growth_of_max_pl_sSup
    (hLip.hasLipschitzGrad_y x) hPL.μy_pos (hPL.bddAbove_y x) (hPL.pl_y_sSup x) y
  rw [← primalMaxVal_def] at hqg
  exact ⟨yStar, mem_argmaxSet_iff.2 fun z ↦ hmax (mem_univ z), hqg⟩

/-- Metric-distance quadratic growth (`\label{eq:QG}`) toward `argmaxSet f x`. -/
theorem twoSidedPL_half_mul_infDist_sq_le {Lx Ly Lxy μx μy : ℝ} {f : E₁ → E₂ → ℝ}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (x : E₁) (y : E₂) :
    (μy / 2) * Metric.infDist y (argmaxSet f x) ^ 2 ≤ primalMaxVal f x - f x y := by
  rw [argmaxSet_def, primalMaxVal_def]
  exact half_mul_infDist_sq_le_sub_of_max_pl
    (hLip.hasLipschitzGrad_y x) hPL.μy_pos (hPL.bddAbove_y x) (hPL.pl_y_sSup x) y

end TwoSidedPL

section ProperQuadraticGrowth
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [ProperSpace E₂]

/-- Nearest-maximizer attainment and quadratic growth (`\label{eq:QG}`) on proper `E₂`. -/
theorem twoSidedPL_exists_nearest_argmax_quadratic_growth {Lx Ly Lxy μx μy : ℝ} {f : E₁ → E₂ → ℝ}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (x : E₁) (y : E₂) :
    ∃ yProj ∈ argmaxSet f x, (∀ z ∈ argmaxSet f x, ‖y - yProj‖ ≤ ‖y - z‖) ∧
      (μy / 2) * ‖y - yProj‖ ^ 2 ≤ primalMaxVal f x - f x y := by
  obtain ⟨yProj, hmax, hnear, _, hqg⟩ := exists_isMax_nearest_of_max_pl
    (hLip.hasLipschitzGrad_y x) hPL.μy_pos (hPL.bddAbove_y x) (hPL.pl_y_sSup x) y
  rw [← primalMaxVal_def] at hqg
  exact ⟨yProj, by rwa [argmaxSet_def], fun z hz ↦ hnear z (by rwa [argmaxSet_def] at hz), hqg⟩
end ProperQuadraticGrowth

/-! ### 2. Envelope Differentiability, Sharp Gradient Smoothness, and Counterexamples -/

section EnvelopeSmoothness
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {Lx Ly Lxy μx μy : ℝ} {f : E₁ → E₂ → ℝ}

/-- Selection invariance `gradX f x y₁ = gradX f x y₂` across maximizers `y₁, y₂ ∈ argmaxSet f x`
(`\label{lem:Nouiehed_NEURIPS2019}`). -/
theorem gradX_eq_of_mem_argmaxSet_of_twoSidedPL
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) {x : E₁} {y₁ y₂ : E₂}
    (hy₁ : y₁ ∈ argmaxSet f x) (hy₂ : y₂ ∈ argmaxSet f x) : gradX f x y₁ = gradX f x y₂ := by
  rw [argmaxSet_def] at hy₁ hy₂
  exact gx_eq_of_isMaxOn_of_pl hLip.hasLipschitzGrad_x hLip.norm_gradX_sub_le_right
    hLip.hasLipschitzGrad_y hLip.norm_gradY_sub_le_left hLip.lxy_pos.le hPL.μy_pos
    hMax.bddAbove hPL.pl_y_sSup hy₁ hy₂

/-- Danskin differentiability of `primalMaxVal f` at `x` with gradient `gradX f x yMax` for any
`yMax ∈ argmaxSet f x` (`\label{lem:Nouiehed_NEURIPS2019}`). -/
theorem hasGradientAt_primalMaxVal_of_twoSidedPL
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) {x : E₁} {yMax : E₂}
    (hyMax : yMax ∈ argmaxSet f x) : HasGradientAt (primalMaxVal f) (gradX f x yMax) x := by
  rw [argmaxSet_def] at hyMax
  rw [show primalMaxVal f = fun x' ↦ sSup (Set.range (f x')) from funext (primalMaxVal_def f)]
  exact hasGradientAt_sSup_range_of_pl hLip.hasLipschitzGrad_x hLip.norm_gradX_sub_le_right
    hLip.hasLipschitzGrad_y hLip.norm_gradY_sub_le_left hLip.lxy_pos.le hPL.μy_pos
    hMax.bddAbove hPL.pl_y_sSup hyMax

/-- Envelope `gradient` identity `gradient (primalMaxVal f) x = gradX f x yMax`
(`\label{lem:Nouiehed_NEURIPS2019}`). -/
theorem gradient_primalMaxVal_eq_of_twoSidedPL
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) {x : E₁} {yMax : E₂}
    (hyMax : yMax ∈ argmaxSet f x) : gradient (primalMaxVal f) x = gradX f x yMax :=
  (hasGradientAt_primalMaxVal_of_twoSidedPL hLip hMax hPL hyMax).gradient

/-- Repaired `(Lx + Lxy ^ 2 / μy)`-smoothness of `primalMaxVal f` with selection `ySel`
(`\label{lem:Nouiehed_NEURIPS2019}`). -/
theorem hasLipschitzGrad_primalMaxVal_selection_of_twoSidedPL {ySel : E₁ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) (hySel : ∀ x, ySel x ∈ argmaxSet f x) :
    TauCeti.HasLipschitzGrad (Lx + Lxy ^ 2 / μy) (primalMaxVal f)
      (fun x ↦ gradX f x (ySel x)) := by
  have hyMax : ∀ x, IsMaxOn (f x) Set.univ (ySel x) := fun x ↦ by
    have hx := hySel x; rwa [argmaxSet_def] at hx
  rw [show primalMaxVal f = fun x' ↦ sSup (Set.range (f x')) from funext (primalMaxVal_def f)]
  exact hasLipschitzGrad_sSup_range_of_pl_selection hLip.hasLipschitzGrad_x
    hLip.norm_gradX_sub_le_right hLip.hasLipschitzGrad_y hLip.norm_gradY_sub_le_left
    hLip.lxy_pos.le hPL.μy_pos hMax.bddAbove hPL.pl_y_sSup hyMax

/-- Repaired `(Lx + Lxy ^ 2 / μy)`-smoothness of `primalMaxVal f`
(`\label{lem:Nouiehed_NEURIPS2019}`). -/
theorem hasLipschitzGrad_primalMaxVal_of_twoSidedPL
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) :
    TauCeti.HasLipschitzGrad (Lx + Lxy ^ 2 / μy) (primalMaxVal f) (gradient (primalMaxVal f)) := by
  rw [show primalMaxVal f = fun x' ↦ sSup (Set.range (f x')) from funext (primalMaxVal_def f)]
  exact hasLipschitzGrad_sSup_range_of_pl hLip.hasLipschitzGrad_x hLip.norm_gradX_sub_le_right
    hLip.hasLipschitzGrad_y hLip.norm_gradY_sub_le_left hLip.lxy_pos.le hPL.μy_pos
    hMax.bddAbove hPL.pl_y_sSup
end EnvelopeSmoothness

section Lemma1Counterexample

/-- Existence on `EuclideanSpace ℝ (Fin 2)` of a smooth quadratic saddle satisfying all standing
assumptions with `Lx = Ly = Lxy = 4` and `μx = μy = 1`, while refuting
`TauCeti.HasLipschitzGrad (4 + 4 / 1)` for `primalMaxVal f`. -/
theorem exists_twoSidedPL_not_hasLipschitzGrad_printed_lemma1_fin_two :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      HasBlockLipschitzGrad 4 4 4 f ∧ HasNonemptyArgmax f ∧ IsGlobalMinMax f 0 0 ∧
      SatisfiesTwoSidedPL 4 4 4 1 1 f ∧
      ¬ TauCeti.HasLipschitzGrad (4 + 4 / (1 : ℝ))
        (primalMaxVal f) (gradient (primalMaxVal f)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → E → ℝ := fun x y ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 4 * ⟪x, y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2
  refine ⟨f, ?_⟩
  obtain ⟨hFx, hGxy, hFy, hGyx, hbdd_y, hpl_y_sup, _, _, _, hnot8⟩ :=
    plDanskinSharpness_fin2_witness
  have hgx_eq : ∀ x y : E, gradX f x y = x + (4 : ℝ) • y := fun x y ↦
    gradX_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 ((hFx y).hasFDerivAt x))
  have hgy_eq : ∀ x y : E, gradY f x y = (4 : ℝ) • x - y := fun x y ↦
    gradY_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 ((hFy x).hasFDerivAt y))
  have hLip : HasBlockLipschitzGrad 4 4 4 f := hasBlockLipschitzGrad_iff.2
    ⟨by norm_num, by norm_num, by norm_num, fun x y ↦
      ⟨((hFx y).hasFDerivAt x).differentiableAt, ((hFy x).hasFDerivAt y).differentiableAt⟩,
      fun x₁ x₂ y₁ y₂ ↦ by
        rw [hgx_eq, hgx_eq]; exact (norm_sub_le_norm_sub_add_norm_sub _ (x₂ + (4 : ℝ) • y₁) _).trans
          (add_le_add ((hFx y₁).lipschitz x₁ x₂) (hGxy x₂ y₁ y₂)),
      fun x₁ x₂ y₁ y₂ ↦ by
        rw [hgy_eq, hgy_eq]; exact (norm_sub_le_norm_sub_add_norm_sub _ ((4 : ℝ) • x₂ - y₁) _).trans
          (add_le_add (hGyx x₁ x₂ y₁) ((hFy x₂).lipschitz y₁ y₂))⟩
  have hcomp_x : ∀ x y : E,
      f x y = (1 / 2 : ℝ) * ‖x + (4 : ℝ) • y‖ ^ 2 - (17 / 2 : ℝ) * ‖y‖ ^ 2 := fun x y ↦ by
    have hexp := norm_add_sq_real x ((4 : ℝ) • y)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow] at hexp
    dsimp only [f]; linarith
  have hmin_x : ∀ y : E, (-((4 : ℝ) • y)) ∈ argminSet f y := fun y ↦ mem_argminSet_iff.2 fun x ↦ by
    rw [hcomp_x (-((4 : ℝ) • y)) y, hcomp_x x y, neg_add_cancel, norm_zero, zero_pow two_ne_zero,
      mul_zero, zero_sub]
    linarith [sq_nonneg ‖x + (4 : ℝ) • y‖]
  have hdual_eq : ∀ y : E, dualMinVal f y = -(17 / 2 : ℝ) * ‖y‖ ^ 2 := fun y ↦ by
    rw [dualMinVal_eq_of_mem_argminSet (hmin_x y), hcomp_x (-((4 : ℝ) • y)) y, neg_add_cancel]; simp
  have hbdd_x : ∀ y : E, BddBelow (Set.range (fun x ↦ f x y)) := fun y ↦ ⟨f (-((4 : ℝ) • y)) y,
    by rintro _ ⟨x, rfl⟩; exact mem_argminSet_iff.1 (hmin_x y) x⟩
  have hPL : SatisfiesTwoSidedPL 4 4 4 1 1 f := satisfiesTwoSidedPL_iff.2
    ⟨one_pos, one_pos, by norm_num, by norm_num, hbdd_x, hbdd_y,
      fun x y ↦ by rw [hdual_eq y, hcomp_x x y, hgx_eq x y]; linarith,
      fun x y ↦ by rw [primalMaxVal_def, hgy_eq x y]; exact hpl_y_sup x y⟩
  have hMinMax : IsGlobalMinMax f 0 0 := isGlobalMinMax_iff.2
    ⟨fun x ↦ by simp [f, sq_nonneg ‖x‖], fun y ↦ by simp [f, sq_nonneg ‖y‖]⟩
  rw [← show primalMaxVal f = fun x ↦ sSup (Set.range (f x)) from funext (primalMaxVal_def f)]
    at hnot8
  exact ⟨hLip, hPL.hasNonemptyArgmax hLip, hMinMax, hPL, hnot8⟩

/-- Direct selection-level refutation of `\label{lem:Nouiehed_NEURIPS2019}`
(`two-sided-PL.tex:35–37`): for the quadratic saddle `f` with `Lx = Ly = Lxy = 4` and
`μx = μy = 1`, every fiberwise maximizer selection `yStar` fails `(4 + 4 / 1)`-Lipschitz
continuity of `x ↦ gradX f x (yStar x)`. -/
theorem exists_twoSidedPL_not_lipschitz_gradX_selection_printed_lemma1_fin_two :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      HasBlockLipschitzGrad 4 4 4 f ∧ HasNonemptyArgmax f ∧ IsGlobalMinMax f 0 0 ∧
      SatisfiesTwoSidedPL 4 4 4 1 1 f ∧
      ∀ yStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        (∀ x, yStar x ∈ argmaxSet f x) →
        ∃ x₁ x₂, (4 + 4 / (1 : ℝ)) * ‖x₁ - x₂‖ <
          ‖gradX f x₁ (yStar x₁) - gradX f x₂ (yStar x₂)‖ := by
  obtain ⟨f, hLip, hMax, hMinMax, hPL, hnot8⟩ :=
    exists_twoSidedPL_not_hasLipschitzGrad_printed_lemma1_fin_two
  refine ⟨f, hLip, hMax, hMinMax, hPL, fun yStar hyStar ↦ ?_⟩
  by_contra! hle
  apply hnot8
  refine ⟨by norm_num, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · exact hasGradientAt_iff_hasFDerivAt_innerSL.1
      (hasGradientAt_primalMaxVal_of_twoSidedPL
        hLip hMax hPL (hyStar x)).differentiableAt.hasGradientAt
  · rw [gradient_primalMaxVal_eq_of_twoSidedPL hLip hMax hPL (hyStar x₁),
      gradient_primalMaxVal_eq_of_twoSidedPL hLip hMax hPL (hyStar x₂)]
    exact hle x₁ x₂
end Lemma1Counterexample

/-! ### 3. Two-Time-Scale Lyapunov Potentials and Trajectory Derivative Bounds -/

section LyapunovDefs
variable {E₁ E₂ : Type*}

/-- Slow-variable primal suboptimality potential `V₁(x) = primalMaxVal f x - minimaxVal f`
(`\label{two-sided-PLLyapunov_V1}`). -/
def twoSidedPLV1 (f : E₁ → E₂ → ℝ) (x : E₁) : ℝ := primalMaxVal f x - minimaxVal f
theorem twoSidedPLV1_def (f : E₁ → E₂ → ℝ) (x : E₁) :
    twoSidedPLV1 f x = primalMaxVal f x - minimaxVal f := rfl
/-- Fast-variable inner maximization gap `V₂(x, y) = primalMaxVal f x - f x y`
(`\label{two-sided-PLLyapunov_V2}`). -/
def twoSidedPLV2 (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : ℝ := primalMaxVal f x - f x y
theorem twoSidedPLV2_def (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    twoSidedPLV2 f x y = primalMaxVal f x - f x y := rfl
/-- Coupled singular-perturbation Lyapunov function `V(x, y) = V₁(x) + (γ * α / β) * V₂(x, y)`
(`\label{def:Lyapunov_V}`). -/
def twoSidedPLLyapunov (f : E₁ → E₂ → ℝ) (γ α β : ℝ) (x : E₁) (y : E₂) : ℝ :=
  coupledLyapunov (fun x' _ ↦ twoSidedPLV1 f x') (twoSidedPLV2 f) γ α β x y
theorem twoSidedPLLyapunov_def (f : E₁ → E₂ → ℝ) (γ α β : ℝ) (x : E₁) (y : E₂) :
    twoSidedPLLyapunov f γ α β x y =
      coupledLyapunov (fun x' _ ↦ twoSidedPLV1 f x') (twoSidedPLV2 f) γ α β x y := rfl
@[simp, grind =] theorem twoSidedPLLyapunov_apply (f : E₁ → E₂ → ℝ) (γ α β : ℝ) (x : E₁) (y : E₂) :
    twoSidedPLLyapunov f γ α β x y = twoSidedPLV1 f x + (γ * α / β) * twoSidedPLV2 f x y := by
  rw [twoSidedPLLyapunov_def, coupledLyapunov_apply]

/-- Nonnegativity `0 ≤ twoSidedPLV1 f x` whenever `Set.range (primalMaxVal f)` is bounded below. -/
theorem twoSidedPLV1_nonneg {f : E₁ → E₂ → ℝ} (hbdd : BddBelow (Set.range (primalMaxVal f)))
    (x : E₁) : 0 ≤ twoSidedPLV1 f x := by
  rw [twoSidedPLV1_def, minimaxVal_def, sub_nonneg]; exact csInf_le hbdd ⟨x, rfl⟩
/-- Nonnegativity `0 ≤ twoSidedPLV2 f x y` whenever `Set.range (f x)` is bounded above. -/
theorem twoSidedPLV2_nonneg {f : E₁ → E₂ → ℝ} {x : E₁} (hbdd : BddAbove (Set.range (f x)))
    (y : E₂) : 0 ≤ twoSidedPLV2 f x y := by
  rw [twoSidedPLV2_def, sub_nonneg]; exact le_primalMaxVal_of_bddAbove hbdd y
/-- At any fiberwise maximizer `y ∈ argmaxSet f x`, `twoSidedPLV2 f x y = 0`. -/
theorem twoSidedPLV2_eq_zero_of_mem_argmaxSet {f : E₁ → E₂ → ℝ} {x : E₁} {y : E₂}
    (hy : y ∈ argmaxSet f x) : twoSidedPLV2 f x y = 0 := by
  rw [twoSidedPLV2_def, primalMaxVal_eq_of_mem_argmaxSet hy, sub_self]
/-- Nonnegativity `0 ≤ twoSidedPLLyapunov f γ α β x y` when `0 ≤ γ * α / β`. -/
theorem twoSidedPLLyapunov_nonneg {f : E₁ → E₂ → ℝ} {γ α β : ℝ} {x : E₁}
    (hbdd₁ : BddBelow (Set.range (primalMaxVal f))) (hbdd₂ : BddAbove (Set.range (f x)))
    (hcoef : 0 ≤ γ * α / β) (y : E₂) : 0 ≤ twoSidedPLLyapunov f γ α β x y := by
  rw [twoSidedPLLyapunov_apply]
  exact add_nonneg (twoSidedPLV1_nonneg hbdd₁ x) (mul_nonneg hcoef (twoSidedPLV2_nonneg hbdd₂ y))
/-- Primal suboptimality bound `twoSidedPLV1 f x ≤ twoSidedPLLyapunov f γ α β x y` (`0 ≤ γ*α/β`). -/
theorem twoSidedPLV1_le_twoSidedPLLyapunov {f : E₁ → E₂ → ℝ} {γ α β : ℝ} {x : E₁}
    (hbdd : BddAbove (Set.range (f x))) (hcoef : 0 ≤ γ * α / β) (y : E₂) :
    twoSidedPLV1 f x ≤ twoSidedPLLyapunov f γ α β x y := by
  rw [twoSidedPLLyapunov_apply]
  exact le_add_of_nonneg_right (mul_nonneg hcoef (twoSidedPLV2_nonneg hbdd y))
end LyapunovDefs

section LyapunovDerivatives
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {Lx Ly Lxy μx μy α β : ℝ} {f : E₁ → E₂ → ℝ} {x : ℝ → E₁} {y : ℝ → E₂}

private lemma norm_gradX_sub_sq_le_twoSidedPLV2
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    {x₀ : E₁} {y₀ yMax : E₂} (hyMax : yMax ∈ argmaxSet f x₀) :
    ‖gradX f x₀ y₀ - gradX f x₀ yMax‖ ^ 2 ≤ (2 * Lxy ^ 2 / μy) * twoSidedPLV2 f x₀ y₀ := by
  obtain ⟨yQG, hyQG, hqg⟩ := twoSidedPL_exists_argmax_quadratic_growth hLip hPL x₀ y₀
  rw [gradX_eq_of_mem_argmaxSet_of_twoSidedPL hLip hMax hPL hyMax hyQG]
  have hlip := pow_le_pow_left₀ (norm_nonneg _) (hLip.norm_gradX_sub_le_right x₀ y₀ yQG) 2
  have hdist : ‖y₀ - yQG‖ ^ 2 ≤ (2 / μy) * twoSidedPLV2 f x₀ y₀ := by
    rw [twoSidedPLV2_def, div_mul_eq_mul_div, le_div_iff₀' hPL.μy_pos]; linarith
  calc ‖gradX f x₀ y₀ - gradX f x₀ yQG‖ ^ 2 ≤ Lxy ^ 2 * ‖y₀ - yQG‖ ^ 2 := by
        rwa [mul_pow] at hlip
    _ ≤ Lxy ^ 2 * ((2 / μy) * twoSidedPLV2 f x₀ y₀) :=
        mul_le_mul_of_nonneg_left hdist (sq_nonneg Lxy)
    _ = (2 * Lxy ^ 2 / μy) * twoSidedPLV2 f x₀ y₀ := by ring

/-- Slow-potential dissipation inequality (`\label{two-sided-PL:lem:V12_dot}`,
`\label{two-sided-PLlem:V12_dot:ineq1}`) along a GDAD trajectory with `0 ≤ α`. -/
theorem hasDerivAt_twoSidedPLV1_and_le {xStar : E₁} {yStar : E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hMinMax : IsGlobalMinMax f xStar yStar) (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (htraj : IsGDADTrajectory f α β x y) (hα : 0 ≤ α) (t : ℝ)
    {yMax : E₂} (hyMax : yMax ∈ argmaxSet f (x t)) :
    ∃ dV₁ : ℝ, HasDerivAt (fun s ↦ twoSidedPLV1 f (x s)) dV₁ t ∧
      dV₁ ≤ -(α / 2) * ‖gradX f (x t) yMax‖ ^ 2 +
        (Lxy ^ 2 * α / μy) * twoSidedPLV2 f (x t) (y t) := by
  have hminimax := hMinMax.minimaxVal_eq hMax.bddAbove
  have hfderiv := hasGradientAt_iff_hasFDerivAt_innerSL.1
    (hasGradientAt_primalMaxVal_of_twoSidedPL hLip hMax hPL hyMax)
  have hcomp := (hfderiv.comp_hasDerivAt t (htraj.hasDerivAt_x t)).sub_const (f xStar yStar)
  have hd : HasDerivAt (fun s ↦ twoSidedPLV1 f (x s))
      (-α * ⟪gradX f (x t) yMax, gradX f (x t) (y t)⟫_ℝ) t := by
    rw [show (fun s ↦ twoSidedPLV1 f (x s)) = fun s ↦ primalMaxVal f (x s) - f xStar yStar from
      funext fun s ↦ (twoSidedPLV1_def f (x s)).trans (by rw [hminimax])]
    exact hcomp.congr_deriv (by
      simp only [innerSL_apply_apply, neg_smul, inner_neg_right, real_inner_smul_right, neg_mul])
  refine ⟨_, hd, ?_⟩
  set gMax := gradX f (x t) yMax; set g := gradX f (x t) (y t)
  have hsub := norm_sub_sq_real g gMax; rw [real_inner_comm gMax g] at hsub
  have hin : -⟪gMax, g⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖gMax‖ ^ 2 + (1 / 2 : ℝ) * ‖g - gMax‖ ^ 2 := by
    linarith [sq_nonneg ‖g‖]
  have hmul := mul_le_mul_of_nonneg_left hin hα
  have hdiff : (α / 2) * ‖g - gMax‖ ^ 2 ≤ (Lxy ^ 2 * α / μy) * twoSidedPLV2 f (x t) (y t) :=
    (mul_le_mul_of_nonneg_left
      (norm_gradX_sub_sq_le_twoSidedPLV2 hLip hMax hPL (y₀ := y t) hyMax)
      (div_nonneg hα zero_le_two)).trans_eq (by ring)
  linarith

/-- `deriv` form of the slow-potential dissipation inequality
(`\label{two-sided-PLlem:V12_dot:ineq1}`). -/
theorem deriv_twoSidedPLV1_le {xStar : E₁} {yStar : E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hMinMax : IsGlobalMinMax f xStar yStar) (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (htraj : IsGDADTrajectory f α β x y) (hα : 0 ≤ α) (t : ℝ)
    {yMax : E₂} (hyMax : yMax ∈ argmaxSet f (x t)) :
    deriv (fun s ↦ twoSidedPLV1 f (x s)) t ≤ -(α / 2) * ‖gradX f (x t) yMax‖ ^ 2 +
      (Lxy ^ 2 * α / μy) * twoSidedPLV2 f (x t) (y t) := by
  obtain ⟨_, hd, hle⟩ := hasDerivAt_twoSidedPLV1_and_le hLip hMax hMinMax hPL htraj hα t hyMax
  rwa [hd.deriv]

/-- Fast-potential dissipation inequality (`\label{two-sided-PL:lem:V12_dot}`,
`\label{two-sided-PLlem:V12_dot:ineq2}`) along a GDAD trajectory with `0 ≤ α`. -/
theorem hasDerivAt_twoSidedPLV2_and_le
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (htraj : IsGDADTrajectory f α β x y) (hα : 0 ≤ α) (t : ℝ)
    {yMax : E₂} (hyMax : yMax ∈ argmaxSet f (x t)) :
    ∃ dV₂ : ℝ, HasDerivAt (fun s ↦ twoSidedPLV2 f (x s) (y s)) dV₂ t ∧
      dV₂ ≤ -β * ‖gradY f (x t) (y t)‖ ^ 2 + (3 * α / 2) * ‖gradX f (x t) yMax‖ ^ 2 +
        (5 * Lxy ^ 2 * α / μy) * twoSidedPLV2 f (x t) (y t) := by
  have hfderiv := hasGradientAt_iff_hasFDerivAt_innerSL.1
    (hasGradientAt_primalMaxVal_of_twoSidedPL hLip hMax hPL hyMax)
  have hmax_d := hfderiv.comp_hasDerivAt t (htraj.hasDerivAt_x t)
  have heval_d := hLip.hasDerivAt_eval_along_gdad htraj t
  have hd : HasDerivAt (fun s ↦ twoSidedPLV2 f (x s) (y s))
      (-α * ⟪gradX f (x t) yMax, gradX f (x t) (y t)⟫_ℝ +
        α * ‖gradX f (x t) (y t)‖ ^ 2 - β * ‖gradY f (x t) (y t)‖ ^ 2) t := by
    rw [show (fun s ↦ twoSidedPLV2 f (x s) (y s)) = fun s ↦ primalMaxVal f (x s) - f (x s) (y s)
      from funext fun s ↦ twoSidedPLV2_def f (x s) (y s)]
    exact (hmax_d.sub heval_d).congr_deriv (by
      simp only [innerSL_apply_apply, neg_smul, inner_neg_right, real_inner_smul_right]; ring)
  refine ⟨_, hd, ?_⟩
  set gMax := gradX f (x t) yMax; set g := gradX f (x t) (y t)
  have hsub1 := norm_sub_sq_real g gMax; rw [real_inner_comm gMax g] at hsub1
  have hsub2 := norm_sub_sq_real ((2 : ℝ) • gMax) g
  rw [norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow, real_inner_smul_left] at hsub2
  have hquad : -⟪gMax, g⟫_ℝ + ‖g‖ ^ 2 ≤
      (3 / 2 : ℝ) * ‖gMax‖ ^ 2 + (5 / 2 : ℝ) * ‖g - gMax‖ ^ 2 := by
    linarith [sq_nonneg ‖(2 : ℝ) • gMax - g‖, sq_nonneg ‖g‖]
  have hmul := mul_le_mul_of_nonneg_left hquad hα
  have h5α : 0 ≤ 5 * α / 2 := by positivity
  have hdiff : (5 * α / 2) * ‖g - gMax‖ ^ 2 ≤
      (5 * Lxy ^ 2 * α / μy) * twoSidedPLV2 f (x t) (y t) :=
    (mul_le_mul_of_nonneg_left
      (norm_gradX_sub_sq_le_twoSidedPLV2 hLip hMax hPL (y₀ := y t) hyMax) h5α).trans_eq (by ring)
  linarith

/-- `deriv` form of the fast-potential dissipation inequality
(`\label{two-sided-PLlem:V12_dot:ineq2}`). -/
theorem deriv_twoSidedPLV2_le
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (htraj : IsGDADTrajectory f α β x y) (hα : 0 ≤ α) (t : ℝ)
    {yMax : E₂} (hyMax : yMax ∈ argmaxSet f (x t)) :
    deriv (fun s ↦ twoSidedPLV2 f (x s) (y s)) t ≤
      -β * ‖gradY f (x t) (y t)‖ ^ 2 + (3 * α / 2) * ‖gradX f (x t) yMax‖ ^ 2 +
        (5 * Lxy ^ 2 * α / μy) * twoSidedPLV2 f (x t) (y t) := by
  obtain ⟨_, hd, hle⟩ := hasDerivAt_twoSidedPLV2_and_le hLip hMax hPL htraj hα t hyMax
  rwa [hd.deriv]

end LyapunovDerivatives

/-! ### 4. Condition Number, Two-Time-Scale Step Sizes, and Exponential Convergence -/

section Parameters

/-- Minimum Polyak–Łojasiewicz modulus `μ = min μx μy` for two-sided PŁ objectives. -/
def twoSidedPLMu (μx μy : ℝ) : ℝ := min μx μy
theorem twoSidedPLMu_def (μx μy : ℝ) : twoSidedPLMu μx μy = min μx μy := rfl
@[simp, grind =] theorem twoSidedPLMu_self (μ : ℝ) : twoSidedPLMu μ μ = μ := min_self μ
/-- Condition number `κ = Lxy / min μx μy` (`\label{def:condition_number}`). -/
def twoSidedPLKappa (Lxy μx μy : ℝ) : ℝ := Lxy / twoSidedPLMu μx μy
theorem twoSidedPLKappa_def (Lxy μx μy : ℝ) :
    twoSidedPLKappa Lxy μx μy = Lxy / twoSidedPLMu μx μy := rfl
/-- Coupling weight `γ = Lxy ^ 2 / μy ^ 2` (`\label{two-sided-PL:thm:stepsize}`). -/
def twoSidedPLGamma (Lxy μy : ℝ) : ℝ := Lxy ^ 2 / μy ^ 2
theorem twoSidedPLGamma_def (Lxy μy : ℝ) : twoSidedPLGamma Lxy μy = Lxy ^ 2 / μy ^ 2 := rfl
/-- Slow primal step size `α = μ ^ 2 / (10*μx*Lxy ^ 2)` (`\label{two-sided-PL:thm:stepsize}`). -/
def twoSidedPLAlpha (Lxy μx μy : ℝ) : ℝ := twoSidedPLMu μx μy ^ 2 / (10 * μx * Lxy ^ 2)
theorem twoSidedPLAlpha_def (Lxy μx μy : ℝ) :
    twoSidedPLAlpha Lxy μx μy = twoSidedPLMu μx μy ^ 2 / (10 * μx * Lxy ^ 2) := rfl
/-- Fast dual step size `β = μ ^ 2 / (μx * μy ^ 2)` (`\label{two-sided-PL:thm:stepsize}`). -/
def twoSidedPLBeta (μx μy : ℝ) : ℝ := twoSidedPLMu μx μy ^ 2 / (μx * μy ^ 2)
theorem twoSidedPLBeta_def (μx μy : ℝ) :
    twoSidedPLBeta μx μy = twoSidedPLMu μx μy ^ 2 / (μx * μy ^ 2) := rfl

/-- Positivity `0 < twoSidedPLMu μx μy` when `0 < μx` and `0 < μy`. -/
theorem twoSidedPLMu_pos {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy) : 0 < twoSidedPLMu μx μy :=
  lt_min hμx hμy
/-- Positivity `0 < twoSidedPLGamma Lxy μy` when `0 < Lxy` and `0 < μy`. -/
theorem twoSidedPLGamma_pos {Lxy μy : ℝ} (hLxy : 0 < Lxy) (hμy : 0 < μy) :
    0 < twoSidedPLGamma Lxy μy := by rw [twoSidedPLGamma_def]; positivity
/-- Positivity `0 < twoSidedPLAlpha Lxy μx μy` when `0 < Lxy`, `0 < μx`, and `0 < μy`. -/
theorem twoSidedPLAlpha_pos {Lxy μx μy : ℝ} (hLxy : 0 < Lxy) (hμx : 0 < μx) (hμy : 0 < μy) :
    0 < twoSidedPLAlpha Lxy μx μy := by
  have hμ := twoSidedPLMu_pos hμx hμy; rw [twoSidedPLAlpha_def]; positivity
/-- Positivity `0 < twoSidedPLBeta μx μy` when `0 < μx` and `0 < μy`. -/
theorem twoSidedPLBeta_pos {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy) :
    0 < twoSidedPLBeta μx μy := by
  have hμ := twoSidedPLMu_pos hμx hμy; rw [twoSidedPLBeta_def]; positivity
/-- Exact coupling ratio `γ * α / β = 1 / 10` for positive parameters. -/
theorem twoSidedPL_coupling_ratio {Lxy μx μy : ℝ} (hLxy : 0 < Lxy) (hμx : 0 < μx) (hμy : 0 < μy) :
    twoSidedPLGamma Lxy μy * twoSidedPLAlpha Lxy μx μy / twoSidedPLBeta μx μy = 1 / 10 := by
  have hμ : twoSidedPLMu μx μy ≠ 0 := (twoSidedPLMu_pos hμx hμy).ne'
  rw [twoSidedPLGamma_def, twoSidedPLAlpha_def, twoSidedPLBeta_def]
  field_simp [hLxy.ne', hμx.ne', hμy.ne', hμ]
end Parameters

section ExponentialConvergence
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {Lx Ly Lxy μx μy : ℝ} {f : E₁ → E₂ → ℝ}

/-- Condition number lower bound `1 ≤ twoSidedPLKappa Lxy μx μy` (`\label{def:condition_number}`)
for any function satisfying `SatisfiesTwoSidedPL`. -/
theorem one_le_twoSidedPLKappa (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f) :
    1 ≤ twoSidedPLKappa Lxy μx μy := by
  rw [twoSidedPLKappa_def, twoSidedPLMu_def, one_le_div (lt_min hPL.μx_pos hPL.μy_pos)]
  exact (min_le_left _ _).trans hPL.μx_le_lxy

private lemma hasDerivAt_twoSidedPLLyapunov_and_le {xStar : E₁} {yStar : E₂}
    {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hMinMax : IsGlobalMinMax f xStar yStar) (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (htraj : IsGDADTrajectory f (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) x y) (t : ℝ) :
    ∃ dV : ℝ,
      HasDerivAt (fun s ↦ twoSidedPLLyapunov f (twoSidedPLGamma Lxy μy)
        (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) (x s) (y s)) dV t ∧
      dV ≤ -(1 / (20 * twoSidedPLKappa Lxy μx μy ^ 2)) *
        twoSidedPLLyapunov f (twoSidedPLGamma Lxy μy) (twoSidedPLAlpha Lxy μx μy)
          (twoSidedPLBeta μx μy) (x t) (y t) := by
  set γ := twoSidedPLGamma Lxy μy; set α := twoSidedPLAlpha Lxy μx μy
  set β := twoSidedPLBeta μx μy; set κ := twoSidedPLKappa Lxy μx μy
  have hLxy := hLip.lxy_pos; have hμx := hPL.μx_pos; have hμy := hPL.μy_pos
  have hμ := twoSidedPLMu_pos hμx hμy
  have hα_pos : 0 < α := twoSidedPLAlpha_pos hLxy hμx hμy
  have hβ_pos : 0 < β := twoSidedPLBeta_pos hμx hμy
  have hratio : γ * α / β = 1 / 10 := twoSidedPL_coupling_ratio hLxy hμx hμy
  obtain ⟨yMax, hyMax⟩ := hMax (x t)
  obtain ⟨dV₁, hdV₁, hle₁⟩ :=
    hasDerivAt_twoSidedPLV1_and_le hLip hMax hMinMax hPL htraj hα_pos.le t hyMax
  obtain ⟨dV₂, hdV₂, hle₂⟩ := hasDerivAt_twoSidedPLV2_and_le hLip hMax hPL htraj hα_pos.le t hyMax
  refine ⟨dV₁ + (γ * α / β) * dV₂, ?_, ?_⟩
  · rw [show (fun s ↦ twoSidedPLLyapunov f γ α β (x s) (y s)) =
      fun s ↦ twoSidedPLV1 f (x s) + (γ * α / β) * twoSidedPLV2 f (x s) (y s) from
      funext fun s ↦ twoSidedPLLyapunov_apply f γ α β (x s) (y s)]
    exact hdV₁.add (hdV₂.const_mul (γ * α / β))
  · set V₁ := twoSidedPLV1 f (x t); set V₂ := twoSidedPLV2 f (x t) (y t)
    have hV₂_nn : 0 ≤ V₂ := twoSidedPLV2_nonneg (hMax.bddAbove (x t)) (y t)
    have hply : 2 * μy * V₂ ≤ ‖gradY f (x t) (y t)‖ ^ 2 := by
      dsimp only [V₂]; rw [twoSidedPLV2_def]; exact hPL.pl_y (x t) (y t)
    have hplx : 2 * μx * V₁ ≤ ‖gradX f (x t) yMax‖ ^ 2 := by
      have hd_le := (dualMinVal_le_of_bddBelow (hPL.bddBelow_x yMax) xStar).trans
        ((isGlobalMinMax_iff.1 hMinMax).2 yMax)
      have hv1_le : V₁ ≤ f (x t) yMax - dualMinVal f yMax := by
        dsimp only [V₁]; rw [twoSidedPLV1_def, primalMaxVal_eq_of_mem_argmaxSet hyMax,
          hMinMax.minimaxVal_eq hMax.bddAbove]; linarith
      exact (mul_le_mul_of_nonneg_left hv1_le (by positivity)).trans (hPL.pl_x (x t) yMax)
    have hdV₂_scaled : (γ * α / β) * dV₂ ≤ -(2 * Lxy ^ 2 * α / μy) * V₂ +
        (3 / 20 : ℝ) * α * ‖gradX f (x t) yMax‖ ^ 2 + (Lxy ^ 2 * α / (2 * μy)) * V₂ := by
      have hstep : dV₂ ≤ -(2 * μy * β) * V₂ + (3 * α / 2) * ‖gradX f (x t) yMax‖ ^ 2 +
          (5 * Lxy ^ 2 * α / μy) * V₂ := by nlinarith [hβ_pos, hply]
      have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ γ * α / β by rw [hratio]; norm_num)
      have h1 : (γ * α / β) * (-(2 * μy * β) * V₂) = -(2 * Lxy ^ 2 * α / μy) * V₂ := by
        dsimp only [γ]; rw [twoSidedPLGamma_def]; field_simp [hβ_pos.ne', hμy.ne']
      calc (γ * α / β) * dV₂ ≤ (γ * α / β) * (-(2 * μy * β) * V₂) + (γ * α / β) *
            ((3 * α / 2) * ‖gradX f (x t) yMax‖ ^ 2 + (5 * Lxy ^ 2 * α / μy) * V₂) := by linarith
        _ = -(2 * Lxy ^ 2 * α / μy) * V₂ + (3 / 20 : ℝ) * α * ‖gradX f (x t) yMax‖ ^ 2 +
            (Lxy ^ 2 * α / (2 * μy)) * V₂ := by rw [h1, hratio]; ring
    have hc : (Lxy ^ 2 * α / μy) * V₂ - (2 * Lxy ^ 2 * α / μy) * V₂ +
        (Lxy ^ 2 * α / (2 * μy)) * V₂ = -(Lxy ^ 2 * α / (2 * μy)) * V₂ := by ring
    have hv2_bound : -(Lxy ^ 2 * α / (2 * μy)) * V₂ ≤ -(μx * α / 2) * ((γ * α / β) * V₂) := by
      rw [hratio]
      have hxy := mul_le_mul hPL.μx_le_lxy hPL.μy_le_lxy hμy.le hLxy.le
      have hdiv : μx / 20 ≤ Lxy ^ 2 / (2 * μy) :=
        (div_le_div_iff₀ (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg Lxy])
      have hmul := mul_le_mul_of_nonneg_right hdiv (mul_nonneg hα_pos.le hV₂_nn)
      linarith [show μx / 20 * (α * V₂) = μx * α / 2 * (1 / 10 * V₂) by ring,
        show Lxy ^ 2 / (2 * μy) * (α * V₂) = Lxy ^ 2 * α / (2 * μy) * V₂ by ring]
    have hrate : μx * α / 2 = 1 / (20 * κ ^ 2) := by
      dsimp only [α, κ]; rw [twoSidedPLAlpha_def, twoSidedPLKappa_def]
      field_simp [hμx.ne', hLxy.ne', hμ.ne']; ring
    rw [twoSidedPLLyapunov_apply, ← hrate]
    nlinarith [hα_pos, sq_nonneg ‖gradX f (x t) yMax‖, hplx]

/-- Exponential Lyapunov convergence of any GDAD trajectory under two-sided PŁ conditions
(`\label{thm:PL}`, `\label{two-sided-PLthm:rate}`). -/
theorem twoSidedPL_lyapunov_exp_decay_of_isGDADTrajectory {xStar : E₁} {yStar : E₂}
    {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hMinMax : IsGlobalMinMax f xStar yStar) (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (htraj : IsGDADTrajectory f (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) x y)
    {t : ℝ} (ht : 0 ≤ t) :
    twoSidedPLLyapunov f (twoSidedPLGamma Lxy μy) (twoSidedPLAlpha Lxy μx μy)
      (twoSidedPLBeta μx μy) (x t) (y t) ≤
    Real.exp (-t / (20 * twoSidedPLKappa Lxy μx μy ^ 2)) *
      twoSidedPLLyapunov f (twoSidedPLGamma Lxy μy) (twoSidedPLAlpha Lxy μx μy)
        (twoSidedPLBeta μx μy) (x 0) (y 0) := by
  let V : ℝ → ℝ := fun s ↦ twoSidedPLLyapunov f (twoSidedPLGamma Lxy μy)
    (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) (x s) (y s)
  choose V' hVd hVle using
    fun s ↦ hasDerivAt_twoSidedPLLyapunov_and_le hLip hMax hMinMax hPL htraj s
  have hcont : ContinuousOn V (Ici 0) :=
    (continuous_iff_continuousAt.2 fun s ↦ (hVd s).continuousAt).continuousOn
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hcont
    (fun s _ ↦ (hVd s).hasDerivWithinAt) (fun s _ ↦ hVle s) ht
  have hexp : -(1 / (20 * twoSidedPLKappa Lxy μx μy ^ 2)) * (t - 0) =
      -t / (20 * twoSidedPLKappa Lxy μx μy ^ 2) := by ring
  rwa [hexp, mul_comm] at hgron

/-- Exponential Lyapunov convergence of the canonical GDAD flow `(gdadX, gdadY)` starting at
`(x₀, y₀)` under two-sided PŁ conditions (`\label{thm:PL}`, `\label{two-sided-PLthm:rate}`). -/
theorem twoSidedPL_lyapunov_gdad_exp_decay {xStar : E₁} {yStar : E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hMinMax : IsGlobalMinMax f xStar yStar) (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (x₀ : E₁) (y₀ : E₂) {t : ℝ} (ht : 0 ≤ t) :
    twoSidedPLLyapunov f (twoSidedPLGamma Lxy μy) (twoSidedPLAlpha Lxy μx μy)
      (twoSidedPLBeta μx μy)
      (gdadX f (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) x₀ y₀ t)
      (gdadY f (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) x₀ y₀ t) ≤
    Real.exp (-t / (20 * twoSidedPLKappa Lxy μx μy ^ 2)) *
      twoSidedPLLyapunov f (twoSidedPLGamma Lxy μy) (twoSidedPLAlpha Lxy μx μy)
        (twoSidedPLBeta μx μy) x₀ y₀ := by
  simpa only [gdadX_zero, gdadY_zero] using twoSidedPL_lyapunov_exp_decay_of_isGDADTrajectory hLip
    hMax hMinMax hPL
    (hLip.isGDADTrajectory_gdad (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) x₀ y₀) ht

/-- `O(κ ^ 2 * log (1 / ε))` convergence horizon bound (`\label{table:comparison}`, Row 1):
for `0 < ε` and `0 ≤ t`, whenever `20 * κ ^ 2 * Real.log (V(x₀, y₀) / ε) ≤ t`, both the coupled
Lyapunov function and `primalMaxVal f (gdadX ... t) - minimaxVal f` are at most `ε`. -/
theorem twoSidedPL_lyapunov_gdad_le_eps {ε t : ℝ} {xStar : E₁} {yStar : E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hMinMax : IsGlobalMinMax f xStar yStar) (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (x₀ : E₁) (y₀ : E₂) (hε : 0 < ε) (ht0 : 0 ≤ t)
    (ht : 20 * twoSidedPLKappa Lxy μx μy ^ 2 *
      Real.log (twoSidedPLLyapunov f (twoSidedPLGamma Lxy μy)
        (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) x₀ y₀ / ε) ≤ t) :
    twoSidedPLLyapunov f (twoSidedPLGamma Lxy μy) (twoSidedPLAlpha Lxy μx μy)
      (twoSidedPLBeta μx μy)
      (gdadX f (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) x₀ y₀ t)
      (gdadY f (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) x₀ y₀ t) ≤ ε ∧
    primalMaxVal f (gdadX f (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) x₀ y₀ t) -
      minimaxVal f ≤ ε := by
  set γ := twoSidedPLGamma Lxy μy; set α := twoSidedPLAlpha Lxy μx μy
  set β := twoSidedPLBeta μx μy; set κ := twoSidedPLKappa Lxy μx μy
  set xt := gdadX f α β x₀ y₀ t; set yt := gdadY f α β x₀ y₀ t
  set V₀ := twoSidedPLLyapunov f γ α β x₀ y₀
  have hcoef : 0 ≤ γ * α / β := by
    rw [twoSidedPL_coupling_ratio hLip.lxy_pos hPL.μx_pos hPL.μy_pos]; norm_num
  have hV₀_nn := twoSidedPLLyapunov_nonneg
    (hMinMax.bddBelow_primalMaxVal hMax.bddAbove) (hMax.bddAbove x₀) hcoef y₀
  have hκ_ge := one_le_twoSidedPLKappa hPL; have h20κ : 0 < 20 * κ ^ 2 := by positivity
  have hdec := twoSidedPL_lyapunov_gdad_exp_decay hLip hMax hMinMax hPL x₀ y₀ ht0
  have hVt_le : twoSidedPLLyapunov f γ α β xt yt ≤ ε := by
    rcases le_or_gt V₀ ε with hle | hgt
    · have hexp_le :=
        Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht0) h20κ.le)
      exact hdec.trans ((mul_le_of_le_one_left hV₀_nn hexp_le).trans hle)
    · have hV₀_pos : 0 < V₀ := hε.trans hgt
      have hlog_le : Real.log (V₀ / ε) ≤ t / (20 * κ ^ 2) := (le_div_iff₀' h20κ).2 ht
      have hneg_le : -t / (20 * κ ^ 2) ≤ Real.log (ε / V₀) := by
        rw [neg_div, Real.log_div hε.ne' hV₀_pos.ne']
        rw [Real.log_div hV₀_pos.ne' hε.ne'] at hlog_le; linarith
      exact hdec.trans ((mul_le_mul_of_nonneg_right
        ((Real.exp_le_exp.2 hneg_le).trans_eq (Real.exp_log (div_pos hε hV₀_pos)))
        hV₀_pos.le).trans_eq (div_mul_cancel₀ ε hV₀_pos.ne'))
  exact ⟨hVt_le, by rw [← twoSidedPLV1_def]; exact
    (twoSidedPLV1_le_twoSidedPLLyapunov (hMax.bddAbove xt) hcoef yt).trans hVt_le⟩

/-- Exponential primal suboptimality convergence
`primalMaxVal f (x t) - minimaxVal f ≤ exp (-t / (20 * κ ^ 2)) * V(x 0, y 0)` along any GDAD
trajectory under two-sided PŁ conditions (`two-sided-PL.tex:22`, `\label{thm:PL}`). -/
theorem twoSidedPL_primalMaxVal_sub_minimaxVal_exp_decay {xStar : E₁} {yStar : E₂}
    {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hMinMax : IsGlobalMinMax f xStar yStar) (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (htraj : IsGDADTrajectory f (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) x y)
    {t : ℝ} (ht : 0 ≤ t) :
    primalMaxVal f (x t) - minimaxVal f ≤
      Real.exp (-t / (20 * twoSidedPLKappa Lxy μx μy ^ 2)) *
        twoSidedPLLyapunov f (twoSidedPLGamma Lxy μy) (twoSidedPLAlpha Lxy μx μy)
          (twoSidedPLBeta μx μy) (x 0) (y 0) := by
  have hcoef :
      0 ≤ twoSidedPLGamma Lxy μy * twoSidedPLAlpha Lxy μx μy / twoSidedPLBeta μx μy := by
    rw [twoSidedPL_coupling_ratio hLip.lxy_pos hPL.μx_pos hPL.μy_pos]; norm_num
  rw [← twoSidedPLV1_def]
  exact (twoSidedPLV1_le_twoSidedPLLyapunov (hMax.bddAbove (x t)) hcoef (y t)).trans
    (twoSidedPL_lyapunov_exp_decay_of_isGDADTrajectory hLip hMax hMinMax hPL htraj ht)

/-- Exponential convergence of the fast-variable maximization gap
`twoSidedPLV2 f (x t) (y t) ≤ 10 * exp (-t / (20 * κ ^ 2)) * V(x 0, y 0)` along any GDAD
trajectory under two-sided PŁ conditions (`two-sided-PL.tex:22`, `\label{thm:PL}`). -/
theorem twoSidedPL_v2_exp_decay {xStar : E₁} {yStar : E₂}
    {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hMinMax : IsGlobalMinMax f xStar yStar) (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (htraj : IsGDADTrajectory f (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) x y)
    {t : ℝ} (ht : 0 ≤ t) :
    twoSidedPLV2 f (x t) (y t) ≤
      10 * Real.exp (-t / (20 * twoSidedPLKappa Lxy μx μy ^ 2)) *
        twoSidedPLLyapunov f (twoSidedPLGamma Lxy μy) (twoSidedPLAlpha Lxy μx μy)
          (twoSidedPLBeta μx μy) (x 0) (y 0) := by
  have hV₁ : 0 ≤ twoSidedPLV1 f (x t) :=
    twoSidedPLV1_nonneg (hMinMax.bddBelow_primalMaxVal hMax.bddAbove) (x t)
  have hratio := twoSidedPL_coupling_ratio hLip.lxy_pos hPL.μx_pos hPL.μy_pos
  have hdec := twoSidedPL_lyapunov_exp_decay_of_isGDADTrajectory hLip hMax hMinMax hPL htraj ht
  rw [twoSidedPLLyapunov_apply, hratio] at hdec
  rw [mul_assoc]
  linarith

/-- Exponential convergence of `(μy / 2) * Metric.infDist (y t) (argmaxSet f (x t)) ^ 2`
to the instantaneous fiberwise maximizer set along any GDAD trajectory under two-sided PŁ
conditions (`two-sided-PL.tex:22`, `\label{thm:PL}`). -/
theorem twoSidedPL_infDist_argmaxSet_sq_exp_decay {xStar : E₁} {yStar : E₂}
    {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hMinMax : IsGlobalMinMax f xStar yStar) (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (htraj : IsGDADTrajectory f (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) x y)
    {t : ℝ} (ht : 0 ≤ t) :
    (μy / 2) * Metric.infDist (y t) (argmaxSet f (x t)) ^ 2 ≤
      10 * Real.exp (-t / (20 * twoSidedPLKappa Lxy μx μy ^ 2)) *
        twoSidedPLLyapunov f (twoSidedPLGamma Lxy μy) (twoSidedPLAlpha Lxy μx μy)
          (twoSidedPLBeta μx μy) (x 0) (y 0) :=
  ((twoSidedPL_half_mul_infDist_sq_le hLip hPL (x t) (y t)).trans_eq
    (twoSidedPLV2_def f (x t) (y t)).symm).trans
    (twoSidedPL_v2_exp_decay hLip hMax hMinMax hPL htraj ht)

/-- Exponential convergence of `(μx / 2) * Metric.infDist (x t) (argminSet f yStar) ^ 2`
to the global primal solution set `argminSet f yStar` along any GDAD trajectory under
two-sided PŁ conditions (`two-sided-PL.tex:22`, `\label{thm:PL}`). -/
theorem twoSidedPL_infDist_argminSet_sq_exp_decay {xStar : E₁} {yStar : E₂}
    {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hMax : HasNonemptyArgmax f)
    (hMinMax : IsGlobalMinMax f xStar yStar) (hPL : SatisfiesTwoSidedPL Lx Ly Lxy μx μy f)
    (htraj : IsGDADTrajectory f (twoSidedPLAlpha Lxy μx μy) (twoSidedPLBeta μx μy) x y)
    {t : ℝ} (ht : 0 ≤ t) :
    (μx / 2) * Metric.infDist (x t) (argminSet f yStar) ^ 2 ≤
      Real.exp (-t / (20 * twoSidedPLKappa Lxy μx μy ^ 2)) *
        twoSidedPLLyapunov f (twoSidedPLGamma Lxy μy) (twoSidedPLAlpha Lxy μx μy)
          (twoSidedPLBeta μx μy) (x 0) (y 0) := by
  have hqg := half_mul_infDist_isMinOn_sq_le_sub_of_isPolyakLojasiewicz
    (hLip.hasLipschitzGrad_x yStar) (hPL.isPolyakLojasiewicz_x yStar) (x t)
  rw [← argminSet_def] at hqg
  have hdual : dualMinVal f yStar = minimaxVal f :=
    (dualMinVal_eq_of_mem_argminSet hMinMax.1).trans (hMinMax.minimaxVal_eq hMax.bddAbove).symm
  have hgap : f (x t) yStar - dualMinVal f yStar ≤ primalMaxVal f (x t) - minimaxVal f := by
    rw [hdual]
    exact sub_le_sub_right (le_primalMaxVal_of_bddAbove (hMax.bddAbove (x t)) yStar) _
  exact (hqg.trans hgap).trans
    (twoSidedPL_primalMaxVal_sub_minimaxVal_exp_decay hLip hMax hMinMax hPL htraj ht)
end ExponentialConvergence

/-! ### 5. Coupled 2D Nonconvex-Nonconcave Intended-Domain Witness -/

section NonconvexWitness
private lemma fin2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; exact (Fin.forall_fin_two (p := fun j ↦ u j = v j)).2 ⟨h0, h1⟩ i
private lemma fin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma hasFDerivAt_coord1_mul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ 2 * c * u 1)
      (innerSL ℝ (WithLp.toLp 2 ![0, 2 * c])) v := by
  rw [← show (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪WithLp.toLp 2 ![0, 2 * c], u⟫_ℝ) =
      fun u ↦ 2 * c * u 1 by
    ext u; rw [PiLp.inner_apply, Fin.sum_univ_two]; change u 0 * 0 + u 1 * (2 * c) = _; ring]
  exact (innerSL ℝ (WithLp.toLp 2 ![0, 2 * c])).hasFDerivAt

/-- Existence on `EuclideanSpace ℝ (Fin 2)` of the coupled nonconvex-nonconcave objective
`f x y = plNonconvexWitness (x 0) + x 1 ^ 2 + 2 * x 1 * y 1 - plNonconvexWitness (y 0) - y 1 ^ 2`
satisfying `HasBlockLipschitzGrad 8 8 2`, `HasNonemptyArgmax`, `IsGlobalMinMax` at `(0, 0)`, and
`SatisfiesTwoSidedPL 8 8 2 (1 / 32) (1 / 32)`. -/
theorem exists_nonconvex_nonconcave_twoSidedPL_witness_fin_two :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      ¬ ConvexOn ℝ Set.univ (fun x ↦ f x 0) ∧ ¬ ConcaveOn ℝ Set.univ (f 0) ∧
      (∃ x y₁ y₂, gradX f x y₁ ≠ gradX f x y₂) ∧ HasBlockLipschitzGrad 8 8 2 f ∧
      HasNonemptyArgmax f ∧ IsGlobalMinMax f 0 0 ∧
      SatisfiesTwoSidedPL 8 8 2 (1 / 32) (1 / 32) f := by
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → E → ℝ := fun x y ↦ TauCeti.plNonconvexWitness (x 0) + x 1 ^ 2 + 2 * x 1 * y 1 -
    TauCeti.plNonconvexWitness (y 0) - y 1 ^ 2
  refine ⟨f, ?_⟩
  let dpl : ℝ → ℝ := fun t ↦ 2 * t + 3 * Real.sin (2 * t)
  let g : E → ℝ := fun v ↦ TauCeti.plNonconvexWitness (v 0) + v 1 ^ 2
  let dg : E → E := fun v ↦ WithLp.toLp 2 ![dpl (v 0), 2 * v 1]
  let gx : E → E → E := fun x y ↦ dg x + WithLp.toLp 2 ![0, 2 * y 1]
  let gy : E → E → E := fun x y ↦ WithLp.toLp 2 ![0, 2 * x 1] - dg y
  obtain ⟨hnc0, _, _, hFy0, _, _, _, _, _⟩ := plDanskinNonconcave_fin2_witness
  have hg_eq : -(fun y : E ↦ (1 / 2 : ℝ) * ‖(0 : E)‖ ^ 2 -
      TauCeti.plNonconvexWitness (y 0 - (0 : E) 0) - (y 1 - (0 : E) 1) ^ 2) = g := by
    ext v; change -((1 / 2 : ℝ) * ‖(0 : E)‖ ^ 2 - TauCeti.plNonconvexWitness (v 0 - 0) -
      (v 1 - 0) ^ 2) = TauCeti.plNonconvexWitness (v 0) + v 1 ^ 2; simp; ring
  have hdg_eq : -(fun y : E ↦ (WithLp.toLp 2
      ![-dpl (y 0 - (0 : E) 0), -2 * (y 1 - (0 : E) 1)] : E)) = dg := by
    ext v i; refine (Fin.forall_fin_two (p := fun j ↦ _ = dg v j)).2 ⟨?_, ?_⟩ i
    · change -(-dpl (v 0 - 0)) = dpl (v 0); simp
    · change -(-2 * (v 1 - 0)) = 2 * v 1; ring
  have hgsmooth : TauCeti.HasLipschitzGrad 8 g dg := by
    have h0 := (hFy0 0).neg; rwa [hg_eq, hdg_eq] at h0
  have hfdx : ∀ x y : E, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x := fun x y ↦ by
    have hfn : (fun x' ↦ f x' y) = fun x' ↦ (g x' + 2 * y 1 * x' 1) - g y := by
      ext x'; dsimp only [f, g]; ring
    rw [hfn]; exact (((hgsmooth.hasFDerivAt x).add
      (hasFDerivAt_coord1_mul (y 1) x)).sub_const (g y)).congr_fderiv
        (by ext u; simp [gx, innerSL_apply_apply])
  have hfdy : ∀ x y : E, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y := fun x y ↦ by
    have hfn : f x = fun y' ↦ (g x + 2 * x 1 * y' 1) - g y' := by ext y'; dsimp only [f, g]; ring
    rw [hfn]; exact (((hasFDerivAt_coord1_mul (x 1) y).const_add (g x)).sub
      (hgsmooth.hasFDerivAt y)).congr_fderiv (by ext u; simp [gy, innerSL_apply_apply])
  have hgx_eq : ∀ x y : E, gradX f x y = gx x y := fun x y ↦
    gradX_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfdx x y))
  have hgy_eq : ∀ x y : E, gradY f x y = gy x y := fun x y ↦
    gradY_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfdy x y))
  have hnot_conc_neg_g : ¬ ConcaveOn ℝ Set.univ (-g) := by rw [← hg_eq, neg_neg]; exact hnc0 0
  have hf0_eq : f 0 = -g := by
    ext y; change TauCeti.plNonconvexWitness 0 + (0 : ℝ) ^ 2 + 2 * 0 * y 1 - _ - _ = -(_ + _)
    rw [TauCeti.plNonconvexWitness_zero]; ring
  have hfx0_eq : (fun x ↦ f x 0) = g := by
    ext x; change _ + _ + 2 * x 1 * 0 - TauCeti.plNonconvexWitness 0 - (0 : ℝ) ^ 2 = _ + _
    rw [TauCeti.plNonconvexWitness_zero]; ring
  have hcoupled : ∃ x y₁ y₂ : E, gradX f x y₁ ≠ gradX f x y₂ := by
    refine ⟨0, 0, WithLp.toLp 2 ![0, 1], fun h ↦ ?_⟩
    rw [hgx_eq, hgx_eq] at h
    have h1 := congr_arg (fun u : E ↦ u 1) (add_left_cancel h)
    change 2 * (0 : E) 1 = 2 * (1 : ℝ) at h1
    have hz1 : (0 : E) 1 = 0 := rfl
    rw [hz1] at h1; norm_num at h1
  have hcross_norm : ∀ u₁ u₂ : E,
      ‖(WithLp.toLp 2 ![0, 2 * u₁ 1] : E) - WithLp.toLp 2 ![0, 2 * u₂ 1]‖ ≤ 2 * ‖u₁ - u₂‖ := by
    intro u₁ u₂; refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg _))
    rw [mul_pow, fin2_norm_sq, fin2_norm_sq]
    change (0 - 0 : ℝ) ^ 2 + (2 * u₁ 1 - 2 * u₂ 1) ^ 2 ≤ 2 ^ 2 * ((u₁ - u₂) 0 ^ 2 + (u₁ - u₂) 1 ^ 2)
    have heq : (u₁ - u₂) 1 = u₁ 1 - u₂ 1 := rfl
    rw [heq]; nlinarith [sq_nonneg ((u₁ - u₂) 0)]
  have hLip : HasBlockLipschitzGrad 8 8 2 f := hasBlockLipschitzGrad_iff.2
    ⟨by norm_num, by norm_num, by norm_num, fun x y ↦
      ⟨(hfdx x y).differentiableAt, (hfdy x y).differentiableAt⟩,
      fun x₁ x₂ y₁ y₂ ↦ by
        rw [hgx_eq, hgx_eq, show gx x₁ y₁ - gx x₂ y₂ = (dg x₁ - dg x₂) +
          ((WithLp.toLp 2 ![0, 2 * y₁ 1] : E) - WithLp.toLp 2 ![0, 2 * y₂ 1]) by dsimp [gx]; abel]
        exact (norm_add_le _ _).trans (add_le_add (hgsmooth.lipschitz x₁ x₂) (hcross_norm y₁ y₂)),
      fun x₁ x₂ y₁ y₂ ↦ by
        rw [hgy_eq, hgy_eq, show gy x₁ y₁ - gy x₂ y₂ =
          ((WithLp.toLp 2 ![0, 2 * x₁ 1] : E) - WithLp.toLp 2 ![0, 2 * x₂ 1]) - (dg y₁ - dg y₂) by
          dsimp [gy]; abel]
        exact (norm_sub_le _ _).trans (add_le_add (hcross_norm x₁ x₂) (hgsmooth.lipschitz y₁ y₂))⟩
  have hgap_y : ∀ x y : E,
      f x (WithLp.toLp 2 ![0, x 1]) - f x y = g y - 2 * y 1 * x 1 + x 1 ^ 2 := fun x y ↦ by
    change (TauCeti.plNonconvexWitness (x 0) + x 1 ^ 2 + 2 * x 1 * x 1 -
      TauCeti.plNonconvexWitness 0 - x 1 ^ 2) - f x y = _
    rw [TauCeti.plNonconvexWitness_zero]; dsimp only [f, g]; ring
  have hgap_x : ∀ x y : E,
      f x y - f (WithLp.toLp 2 ![0, -y 1]) y = g x + 2 * x 1 * y 1 + y 1 ^ 2 := fun x y ↦ by
    change f x y - (TauCeti.plNonconvexWitness 0 + (-y 1) ^ 2 + 2 * (-y 1) * y 1 -
      TauCeti.plNonconvexWitness (y 0) - y 1 ^ 2) = _
    rw [TauCeti.plNonconvexWitness_zero]; dsimp only [f, g]; ring
  have hmax_y : ∀ x : E, (WithLp.toLp 2 ![0, x 1] : E) ∈ argmaxSet f x := fun x ↦
    mem_argmaxSet_iff.2 fun y ↦ by
      have h := hgap_y x y; dsimp only [g] at h
      nlinarith [TauCeti.plNonconvexWitness_nonneg (y 0), sq_nonneg (y 1 - x 1)]
  have hmin_x : ∀ y : E, (WithLp.toLp 2 ![0, -y 1] : E) ∈ argminSet f y := fun y ↦
    mem_argminSet_iff.2 fun x ↦ by
      have h := hgap_x x y; dsimp only [g] at h
      nlinarith [TauCeti.plNonconvexWitness_nonneg (x 0), sq_nonneg (x 1 + y 1)]
  have hMax : HasNonemptyArgmax f := hasNonemptyArgmax_iff.2 fun x ↦ ⟨_, hmax_y x⟩
  have hMinMax : IsGlobalMinMax f 0 0 := by
    have hz : (WithLp.toLp 2 ![0, (0 : E) 1] : E) = 0 := fin2_ext rfl rfl
    have hz_neg : (WithLp.toLp 2 ![0, -(0 : E) 1] : E) = 0 := fin2_ext rfl (by change -0 = _; simp)
    exact ⟨by have h1 := hmin_x 0; rwa [hz_neg] at h1, by have h2 := hmax_y 0; rwa [hz] at h2⟩
  have hPL : SatisfiesTwoSidedPL 8 8 2 (1 / 32) (1 / 32) f := satisfiesTwoSidedPL_iff.2
    ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      fun y ↦ ⟨f (WithLp.toLp 2 ![0, -y 1]) y,
        by rintro _ ⟨x, rfl⟩; exact mem_argminSet_iff.1 (hmin_x y) x⟩, hMax.bddAbove,
      fun x y ↦ by
        rw [dualMinVal_eq_of_mem_argminSet (hmin_x y), hgap_x x y, hgx_eq x y, fin2_norm_sq]
        have hpl0 := TauCeti.isPolyakLojasiewicz_plNonconvexWitness.two_mul_sub_le_norm_sq (x 0)
        rw [sub_zero, Real.norm_eq_abs, sq_abs] at hpl0
        change 2 * (1 / 32 : ℝ) * (TauCeti.plNonconvexWitness (x 0) + x 1 ^ 2 +
          2 * x 1 * y 1 + y 1 ^ 2) ≤ (dpl (x 0) + 0) ^ 2 + (2 * x 1 + 2 * y 1) ^ 2
        dsimp only [dpl] at hpl0 ⊢; nlinarith [sq_nonneg (x 1 + y 1)],
      fun x y ↦ by
        rw [primalMaxVal_eq_of_mem_argmaxSet (hmax_y x), hgap_y x y, hgy_eq x y, fin2_norm_sq]
        have hpl0 := TauCeti.isPolyakLojasiewicz_plNonconvexWitness.two_mul_sub_le_norm_sq (y 0)
        rw [sub_zero, Real.norm_eq_abs, sq_abs] at hpl0
        change 2 * (1 / 32 : ℝ) * (TauCeti.plNonconvexWitness (y 0) + y 1 ^ 2 -
          2 * y 1 * x 1 + x 1 ^ 2) ≤ (0 - dpl (y 0)) ^ 2 + (2 * x 1 - 2 * y 1) ^ 2
        dsimp only [dpl] at hpl0 ⊢; nlinarith [sq_nonneg (y 1 - x 1)]⟩
  exact ⟨by rw [hfx0_eq]; exact fun hc ↦ hnot_conc_neg_g hc.neg, by rwa [hf0_eq],
    hcoupled, hLip, hMax, hMinMax, hPL⟩
end NonconvexWitness

end Papers.arxiv_2112_09579
end
