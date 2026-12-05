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

public import Papers.arxiv_2112_09579.GradientDescentAscent

import PaperLib.Optimization.Minimax.PolyakLojasiewiczEnvelope

/-!
# One-Sided Polyak–Łojasiewicz Min-Max Dynamics and Stationary-Point Convergence

Two-time-scale gradient descent-ascent dynamics (GDAD) for nonconvex–Polyak–Łojasiewicz min-max
optimization on complete real inner product spaces, adapting Subsections 3.2 and 4.2 (and Row 2 of
Table 1) of Thinh T. Doan, *Convergence Rates of Two-Time-Scale Gradient Descent-Ascent Dynamics
for Solving Nonconvex Min-Max Problems* (`arXiv:2112.09579v1`).

## Main declarations

* `Papers.arxiv_2112_09579.SatisfiesOneSidedPL` (`hasNonemptyArgmax`,
  `oneSidedPL_exists_argmax_quadratic_growth`, `oneSidedPL_hasGradientAt_primalMaxVal`,
  `oneSidedPL_hasLipschitzGrad_primalMaxVal`): fiberwise PŁ maximization and Danskin API.
* `Papers.arxiv_2112_09579.gradY_eq_zero_of_oneSidedPL_of_bddBelow_uncurry`,
  `Papers.arxiv_2112_09579.exists_oneSidedPL_bddBelow_primalMaxVal_not_bddBelow_uncurry_fin_two`:
  joint lower-boundedness rigidity and two-dimensional disproof.
* `Papers.arxiv_2112_09579.oneSidedPLV1`, `Papers.arxiv_2112_09579.oneSidedPLV2`,
  `Papers.arxiv_2112_09579.oneSidedPLLyapunov` (`oneSidedPLV2_nonneg`,
  `oneSidedPLV1_add_mul_oneSidedPLV2`, `oneSidedPLV1_add_mul_oneSidedPLV2_nonneg`,
  `oneSidedPLLyapunov_nonneg`): repaired Lyapunov API.
* `Papers.arxiv_2112_09579.hasDerivAt_oneSidedPLV1` (`deriv_oneSidedPLV1_le`),
  `Papers.arxiv_2112_09579.hasDerivAt_oneSidedPLV2_and_le_of_pos`
  (`hasDerivAt_oneSidedPLV2_and_le`, `deriv_oneSidedPLV2_le`,
  `hasDerivAt_oneSidedPLV2_and_le_quarter`, `deriv_oneSidedPLV2_le_quarter`): GDAD derivatives.
* `Papers.arxiv_2112_09579.oneSidedPLGamma`, `Papers.arxiv_2112_09579.oneSidedPLAlpha`,
  `Papers.arxiv_2112_09579.oneSidedPLBeta`,
  `Papers.arxiv_2112_09579.hasDerivAt_oneSidedPLLyapunov_and_le`,
  `Papers.arxiv_2112_09579.oneSidedPL_mul_integral_jointGradNorm_sq_le`,
  `Papers.arxiv_2112_09579.oneSidedPL_sInf_jointGradNorm_le_unconditional`,
  `Papers.arxiv_2112_09579.oneSidedPL_exists_isLeast_jointGradNorm_le`,
  `Papers.arxiv_2112_09579.oneSidedPL_sInf_jointGradNorm_le`
  (`oneSidedPL_sInf_jointGradNorm_le_of_le`, `oneSidedPL_sInf_jointGradNorm_gdad_le`,
  `oneSidedPL_sInf_jointGradNorm_gdad_le_eps`): rates.
* `Papers.arxiv_2112_09579.exists_oneSidedPL_printed_thm2_false_fin_two`,
  `Papers.arxiv_2112_09579.exists_nonconvex_nonconcave_oneSidedPL_witness_fin_two`: 2D
  counterexample and witness.

## Source correspondence

* `\label{subsec:One-Sided-PL}`, `\label{assump:one-sided-PL}`, `\label{assump:one-sided-PL:ineq}`
  (`one-sided-PL.tex`): `SatisfiesOneSidedPL`, `oneSidedPL_exists_argmax_quadratic_growth`,
  `oneSidedPL_hasGradientAt_primalMaxVal`, `oneSidedPL_hasLipschitzGrad_primalMaxVal`.
* `\label{One_sided_PL:Lyapunov_V1}`, `\label{One_sided_PL:Lyapunov_V2}`,
  `\label{One_sided_PL:Lyapunov_V}`: `oneSidedPLV1`, `oneSidedPLV2`, `oneSidedPLLyapunov`,
  `oneSidedPLLyapunov_nonneg`, `gradY_eq_zero_of_oneSidedPL_of_bddBelow_uncurry`,
  `exists_oneSidedPL_bddBelow_primalMaxVal_not_bddBelow_uncurry_fin_two`.
* `\label{One_sided_PL:lem:V12_dot}`, `\label{One_sided_PL:lem:V12_dot:ineq1}`,
  `\label{One_sided_PL:lem:V12_dot:ineq2}`, `\label{analysis:proof:one-sided-PL:lem:V12_dot}`:
  `hasDerivAt_oneSidedPLV1` (`deriv_oneSidedPLV1_le`), `hasDerivAt_oneSidedPLV2_and_le_of_pos`
  (`hasDerivAt_oneSidedPLV2_and_le`, `deriv_oneSidedPLV2_le`,
  `hasDerivAt_oneSidedPLV2_and_le_quarter`, `deriv_oneSidedPLV2_le_quarter`).
* `\label{one_sided_PL:thm}`, `\label{one_sided_PL:thm:stepsize}`, `\label{one_sided_PL:thm:rate}`,
  `\label{one_sided_PL:thm:Eq1}`, `\label{table:comparison}`: `oneSidedPLGamma`, `oneSidedPLAlpha`,
  `oneSidedPLBeta`, `oneSidedPL_sInf_jointGradNorm_le_unconditional`,
  `oneSidedPL_sInf_jointGradNorm_le` (`oneSidedPL_sInf_jointGradNorm_gdad_le_eps`),
  `exists_oneSidedPL_printed_thm2_false_fin_two`,
  `exists_nonconvex_nonconcave_oneSidedPL_witness_fin_two`.

## Formalization notes

* Envelope Lipschitz constant (`one-sided-PL.tex`, citing `\label{lem:Nouiehed_NEURIPS2019}`):
  `primalMaxVal f` is `(Lx + Lxy ^ 2 / μy)`-smooth rather than `(Lx + Lxy / μy)`-smooth.
* Baseline in `\label{One_sided_PL:Lyapunov_V1}` (`arXiv:2112.09579v1`): joint lower boundedness
  forces `gradY f ≡ 0`; replacing `min_{x, y} f(x, y)` by `minimaxVal f` restores nonnegativity.
* Young parameter in `\label{One_sided_PL:lem:V12_dot:ineq2}` (`η = 1`) vs.
  `\label{analysis:proof:one-sided-PL:lem:V12_dot}` (`η = 1 / 4`).
* Missing regime hypothesis `μy ^ 2 ≤ 32 * Lxy ^ 2` (`γ ≥ 1`) in `\label{one_sided_PL:thm}`
  (`arXiv:2112.09579v1`), refuted without it in `exists_oneSidedPL_printed_thm2_false_fin_two`.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2112_09579

open Optimization

/-! ### 1. One-Sided Polyak–Łojasiewicz Condition, Danskin Envelope, and Joint-Minimum Rigidity -/

section OneSidedPLDef
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- One-sided Polyak–Łojasiewicz condition in `y` (`\label{assump:one-sided-PL}`,
`\label{assump:one-sided-PL:ineq}`): `0 < μy`, every fiber `Set.range (f x)` is bounded above, and
`2 * μy * (primalMaxVal f x - f x y) ≤ ‖gradY f x y‖ ^ 2` for all `x` and `y`. -/
def SatisfiesOneSidedPL (μy : ℝ) (f : E₁ → E₂ → ℝ) : Prop :=
  0 < μy ∧ (∀ x, BddAbove (Set.range (f x))) ∧
    ∀ x y, 2 * μy * (primalMaxVal f x - f x y) ≤ ‖gradY f x y‖ ^ 2
theorem satisfiesOneSidedPL_def (μy : ℝ) (f : E₁ → E₂ → ℝ) :
    SatisfiesOneSidedPL μy f = (0 < μy ∧ (∀ x, BddAbove (Set.range (f x))) ∧
      ∀ x y, 2 * μy * (primalMaxVal f x - f x y) ≤ ‖gradY f x y‖ ^ 2) := rfl
@[simp, grind =] theorem satisfiesOneSidedPL_iff {μy : ℝ} {f : E₁ → E₂ → ℝ} :
    SatisfiesOneSidedPL μy f ↔ 0 < μy ∧ (∀ x, BddAbove (Set.range (f x))) ∧
      ∀ x y, 2 * μy * (primalMaxVal f x - f x y) ≤ ‖gradY f x y‖ ^ 2 := Iff.rfl
/-- Positivity `0 < μy` of the fiberwise Polyak–Łojasiewicz parameter. -/
theorem SatisfiesOneSidedPL.μy_pos {μy : ℝ} {f : E₁ → E₂ → ℝ} (h : SatisfiesOneSidedPL μy f) :
    0 < μy := h.1
/-- Fiberwise upper boundedness `BddAbove (Set.range (f x))` under `SatisfiesOneSidedPL`. -/
theorem SatisfiesOneSidedPL.bddAbove_y {μy : ℝ} {f : E₁ → E₂ → ℝ} (h : SatisfiesOneSidedPL μy f)
    (x : E₁) : BddAbove (Set.range (f x)) := h.2.1 x
/-- Pointwise fiberwise Polyak–Łojasiewicz inequality. -/
theorem SatisfiesOneSidedPL.pl_y {μy : ℝ} {f : E₁ → E₂ → ℝ} (h : SatisfiesOneSidedPL μy f)
    (x : E₁) (y : E₂) : 2 * μy * (primalMaxVal f x - f x y) ≤ ‖gradY f x y‖ ^ 2 := h.2.2 x y
end OneSidedPLDef

section OneSidedPLDanskin
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Fiberwise maximizer attainment and quadratic growth (`\label{eq:QG}`) under block-Lipschitz
smoothness and `SatisfiesOneSidedPL`. -/
theorem oneSidedPL_exists_argmax_quadratic_growth {Lx Ly Lxy μy : ℝ} {f : E₁ → E₂ → ℝ}
    (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f) (hpl : SatisfiesOneSidedPL μy f) (x : E₁)
    (y : E₂) : ∃ yStar ∈ argmaxSet f x, f x yStar = primalMaxVal f x ∧
      (μy / 2) * ‖y - yStar‖ ^ 2 ≤ primalMaxVal f x - f x y := by
  obtain ⟨yStar, hyStar_eq, hyStar_max, hqg⟩ := exists_isMax_and_quadratic_growth_of_max_pl_sSup
    (hsmooth.hasLipschitzGrad_y x) hpl.μy_pos (hpl.bddAbove_y x)
    (fun y' ↦ by rw [← primalMaxVal_def]; exact hpl.pl_y x y') y
  rw [← primalMaxVal_def] at hyStar_eq hqg
  exact ⟨yStar, mem_argmaxSet_iff.2 fun y' ↦ hyStar_max (mem_univ y'), hyStar_eq, hqg⟩
/-- Fiberwise maximizer sets `argmaxSet f x` are nonempty (`\label{assump:max}`) under
`HasBlockLipschitzGrad` and `SatisfiesOneSidedPL`. -/
theorem SatisfiesOneSidedPL.hasNonemptyArgmax {Lx Ly Lxy μy : ℝ} {f : E₁ → E₂ → ℝ}
    (hpl : SatisfiesOneSidedPL μy f) (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f) :
    HasNonemptyArgmax f :=
  hasNonemptyArgmax_iff.2 fun x ↦
    let ⟨yStar, hyStar, _, _⟩ := oneSidedPL_exists_argmax_quadratic_growth hsmooth hpl x 0
    ⟨yStar, hyStar⟩
/-- Parametric Danskin gradient identity for `primalMaxVal f` at any `yStar ∈ argmaxSet f x`. -/
theorem oneSidedPL_hasGradientAt_primalMaxVal {Lx Ly Lxy μy : ℝ} {f : E₁ → E₂ → ℝ}
    (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f) (hpl : SatisfiesOneSidedPL μy f)
    {x : E₁} {yStar : E₂} (hyStar : yStar ∈ argmaxSet f x) :
    HasGradientAt (primalMaxVal f) (gradX f x yStar) x := by
  have hgrad := hasGradientAt_sSup_range_of_pl hsmooth.hasLipschitzGrad_x
    hsmooth.norm_gradX_sub_le_right hsmooth.hasLipschitzGrad_y hsmooth.norm_gradY_sub_le_left
    hsmooth.lxy_pos.le hpl.μy_pos hpl.bddAbove_y
    (fun x' y' ↦ by rw [← primalMaxVal_def]; exact hpl.pl_y x' y')
    (fun y' _ ↦ mem_argmaxSet_iff.1 hyStar y')
  rwa [show (fun x' ↦ sSup (Set.range (f x'))) = primalMaxVal f from
    funext fun x' ↦ (primalMaxVal_def f x').symm] at hgrad
/-- Global `(Lx + Lxy ^ 2 / μy)`-smoothness of `primalMaxVal f` under `HasBlockLipschitzGrad` and
`SatisfiesOneSidedPL`. -/
theorem oneSidedPL_hasLipschitzGrad_primalMaxVal {Lx Ly Lxy μy : ℝ} {f : E₁ → E₂ → ℝ}
    (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f) (hpl : SatisfiesOneSidedPL μy f) :
    TauCeti.HasLipschitzGrad (Lx + Lxy ^ 2 / μy) (primalMaxVal f) (gradient (primalMaxVal f)) := by
  have hlip := hasLipschitzGrad_sSup_range_of_pl hsmooth.hasLipschitzGrad_x
    hsmooth.norm_gradX_sub_le_right hsmooth.hasLipschitzGrad_y hsmooth.norm_gradY_sub_le_left
    hsmooth.lxy_pos.le hpl.μy_pos hpl.bddAbove_y
    (fun x' y' ↦ by rw [← primalMaxVal_def]; exact hpl.pl_y x' y')
  rwa [show (fun x' ↦ sSup (Set.range (f x'))) = primalMaxVal f from
    funext fun x' ↦ (primalMaxVal_def f x').symm] at hlip
/-- Joint lower-boundedness rigidity: if `Function.uncurry f` is bounded below under smoothness and
`SatisfiesOneSidedPL`, then `f x y = primalMaxVal f x` and `gradY f x y = 0` everywhere. -/
theorem gradY_eq_zero_of_oneSidedPL_of_bddBelow_uncurry {Lx Ly Lxy μy : ℝ} {f : E₁ → E₂ → ℝ}
    (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f) (hpl : SatisfiesOneSidedPL μy f)
    (hbdd : BddBelow (Set.range (Function.uncurry f))) (x : E₁) (y : E₂) :
    f x y = primalMaxVal f x ∧ gradY f x y = 0 :=
  let ⟨m, hm⟩ := hbdd
  eq_const_of_max_pl_of_bddBelow (hsmooth.hasLipschitzGrad_y x) hpl.μy_pos
    (le_primalMaxVal_of_bddAbove (hpl.bddAbove_y x)) (hpl.pl_y x)
    ⟨m, by rintro _ ⟨y', rfl⟩; exact hm ⟨(x, y'), rfl⟩⟩ y
end OneSidedPLDanskin

/-! ### 2. Repaired Lyapunov Functions and Unconditional Nonnegativity -/

section LyapunovFunctions
variable {E₁ E₂ : Type*}

/-- Repaired primary Lyapunov component `V₁(x, y) = f(x, y) - minimaxVal f`
(`\label{One_sided_PL:Lyapunov_V1}`). -/
def oneSidedPLV1 (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : ℝ := f x y - minimaxVal f
theorem oneSidedPLV1_def (f : E₁ → E₂ → ℝ) :
    oneSidedPLV1 f = fun x y ↦ f x y - minimaxVal f := rfl
@[simp, grind =] theorem oneSidedPLV1_apply (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    oneSidedPLV1 f x y = f x y - minimaxVal f := rfl
/-- Dual maximization-gap Lyapunov component `V₂(x, y) = primalMaxVal f x - f(x, y)`
(`\label{One_sided_PL:Lyapunov_V2}`). -/
def oneSidedPLV2 (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : ℝ := primalMaxVal f x - f x y
theorem oneSidedPLV2_def (f : E₁ → E₂ → ℝ) :
    oneSidedPLV2 f = fun x y ↦ primalMaxVal f x - f x y := rfl
@[simp, grind =] theorem oneSidedPLV2_apply (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    oneSidedPLV2 f x y = primalMaxVal f x - f x y := rfl
/-- Coupled Lyapunov function `V(x, y) = oneSidedPLV1 f x y + (γ * α / β) * oneSidedPLV2 f x y`
(`\label{One_sided_PL:Lyapunov_V}`). -/
def oneSidedPLLyapunov (f : E₁ → E₂ → ℝ) (γ α β : ℝ) (x : E₁) (y : E₂) : ℝ :=
  coupledLyapunov (oneSidedPLV1 f) (oneSidedPLV2 f) γ α β x y
theorem oneSidedPLLyapunov_def (f : E₁ → E₂ → ℝ) (γ α β : ℝ) :
    oneSidedPLLyapunov f γ α β = coupledLyapunov (oneSidedPLV1 f) (oneSidedPLV2 f) γ α β := rfl
@[simp, grind =] theorem oneSidedPLLyapunov_apply (f : E₁ → E₂ → ℝ) (γ α β : ℝ) (x : E₁) (y : E₂) :
    oneSidedPLLyapunov f γ α β x y =
      oneSidedPLV1 f x y + (γ * α / β) * oneSidedPLV2 f x y := rfl
/-- Nonnegativity `0 ≤ oneSidedPLV2 f x y` whenever `Set.range (f x)` is bounded above. -/
theorem oneSidedPLV2_nonneg {f : E₁ → E₂ → ℝ} {x : E₁}
    (hbdd : BddAbove (Set.range (f x))) (y : E₂) : 0 ≤ oneSidedPLV2 f x y :=
  sub_nonneg.2 (le_primalMaxVal_of_bddAbove hbdd y)
/-- Key cancellation identity writing `oneSidedPLV1 f x y + c * oneSidedPLV2 f x y` as the sum of
`primalMaxVal f x - minimaxVal f` and `(c - 1) * oneSidedPLV2 f x y`. -/
theorem oneSidedPLV1_add_mul_oneSidedPLV2 (f : E₁ → E₂ → ℝ) (c : ℝ) (x : E₁) (y : E₂) :
    oneSidedPLV1 f x y + c * oneSidedPLV2 f x y =
      (primalMaxVal f x - minimaxVal f) + (c - 1) * oneSidedPLV2 f x y := by
  simp only [oneSidedPLV1_apply, oneSidedPLV2_apply]; ring
/-- Nonnegativity of `oneSidedPLV1 f x y + c * oneSidedPLV2 f x y` for `1 ≤ c`. -/
theorem oneSidedPLV1_add_mul_oneSidedPLV2_nonneg {f : E₁ → E₂ → ℝ} {c : ℝ}
    (hbdd_min : BddBelow (Set.range (primalMaxVal f)))
    (hbdd_max : ∀ x, BddAbove (Set.range (f x))) (hc : 1 ≤ c) (x : E₁) (y : E₂) :
    0 ≤ oneSidedPLV1 f x y + c * oneSidedPLV2 f x y := by
  rw [oneSidedPLV1_add_mul_oneSidedPLV2]
  have h1 : 0 ≤ primalMaxVal f x - minimaxVal f := by
    rw [minimaxVal_def]; exact sub_nonneg.2 (csInf_le hbdd_min ⟨x, rfl⟩)
  linarith [mul_nonneg (sub_nonneg.2 hc) (oneSidedPLV2_nonneg (hbdd_max x) y)]
/-- Unconditional nonnegativity `0 ≤ oneSidedPLLyapunov f γ α β x y` for `1 ≤ γ * α / β`. -/
theorem oneSidedPLLyapunov_nonneg {f : E₁ → E₂ → ℝ} {γ α β : ℝ}
    (hbdd_min : BddBelow (Set.range (primalMaxVal f)))
    (hbdd_max : ∀ x, BddAbove (Set.range (f x))) (hc : 1 ≤ γ * α / β) (x : E₁) (y : E₂) :
    0 ≤ oneSidedPLLyapunov f γ α β x y := by
  rw [oneSidedPLLyapunov_apply]
  exact oneSidedPLV1_add_mul_oneSidedPLV2_nonneg hbdd_min hbdd_max hc x y
end LyapunovFunctions

/-! ### 3. Componentwise Time Derivatives along GDAD Trajectories -/

section LyapunovDerivatives
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Time derivative of `oneSidedPLV1` along GDAD (`\label{One_sided_PL:lem:V12_dot:ineq1}`). -/
theorem hasDerivAt_oneSidedPLV1 {Lx Ly Lxy α β : ℝ} {f : E₁ → E₂ → ℝ} {x : ℝ → E₁} {y : ℝ → E₂}
    (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f) (htraj : IsGDADTrajectory f α β x y) (t : ℝ) :
    HasDerivAt (fun s ↦ oneSidedPLV1 f (x s) (y s))
      (-α * ‖gradX f (x t) (y t)‖ ^ 2 + β * ‖gradY f (x t) (y t)‖ ^ 2) t :=
  (hsmooth.hasDerivAt_eval_along_gdad htraj t).sub_const (minimaxVal f)
/-- `deriv` form of the time derivative of `oneSidedPLV1` along GDAD
(`\label{One_sided_PL:lem:V12_dot:ineq1}`). -/
theorem deriv_oneSidedPLV1_le {Lx Ly Lxy α β : ℝ} {f : E₁ → E₂ → ℝ} {x : ℝ → E₁} {y : ℝ → E₂}
    (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f) (htraj : IsGDADTrajectory f α β x y) (t : ℝ) :
    deriv (fun s ↦ oneSidedPLV1 f (x s) (y s)) t ≤
      -α * ‖gradX f (x t) (y t)‖ ^ 2 + β * ‖gradY f (x t) (y t)‖ ^ 2 :=
  (hasDerivAt_oneSidedPLV1 hsmooth htraj t).deriv.le
/-- Parametric Young-inequality dissipation bound for `oneSidedPLV2` along GDAD (`0 ≤ α`, `0 < η`,
`\label{analysis:proof:one-sided-PL:lem:V12_dot}`). -/
theorem hasDerivAt_oneSidedPLV2_and_le_of_pos {Lx Ly Lxy μy α β η : ℝ} {f : E₁ → E₂ → ℝ}
    {x : ℝ → E₁} {y : ℝ → E₂} (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f)
    (hpl : SatisfiesOneSidedPL μy f) (hα : 0 ≤ α) (hη : 0 < η)
    (htraj : IsGDADTrajectory f α β x y) (t : ℝ) :
    ∃ dV₂ : ℝ, HasDerivAt (fun s ↦ oneSidedPLV2 f (x s) (y s)) dV₂ t ∧
      dV₂ ≤ -β * ‖gradY f (x t) (y t)‖ ^ 2 + (η * α / 2) * ‖gradX f (x t) (y t)‖ ^ 2 +
        (Lxy ^ 2 * α / (η * μy)) * oneSidedPLV2 f (x t) (y t) := by
  obtain ⟨yStar, hyStar, _, hqg⟩ :=
    oneSidedPL_exists_argmax_quadratic_growth hsmooth hpl (x t) (y t)
  have hΦ_deriv : HasDerivAt (fun s ↦ primalMaxVal f (x s))
      (-α * ⟪gradX f (x t) yStar, gradX f (x t) (y t)⟫_ℝ) t :=
    ((hasGradientAt_iff_hasFDerivAt_innerSL.1
      (oneSidedPL_hasGradientAt_primalMaxVal hsmooth hpl hyStar)).comp_hasDerivAt t
        (htraj.hasDerivAt_x t)).congr_deriv <| by
      simp only [innerSL_apply_apply, neg_smul, inner_neg_right, real_inner_smul_right, neg_mul]
  let u : E₁ := gradX f (x t) (y t); let w : E₁ := gradX f (x t) yStar - u
  have hdV₂ : HasDerivAt (fun s ↦ oneSidedPLV2 f (x s) (y s))
      (-β * ‖gradY f (x t) (y t)‖ ^ 2 - α * ⟪w, u⟫_ℝ) t := by
    refine (hΦ_deriv.sub (hsmooth.hasDerivAt_eval_along_gdad htraj t)).congr_deriv ?_
    have hsplit : ⟪gradX f (x t) yStar, u⟫_ℝ = ‖u‖ ^ 2 + ⟪w, u⟫_ℝ := by
      rw [show gradX f (x t) yStar = u + w by dsimp only [w]; abel, inner_add_left,
        real_inner_self_eq_norm_sq]
    dsimp only [u] at hsplit ⊢; rw [hsplit]; ring
  refine ⟨-β * ‖gradY f (x t) (y t)‖ ^ 2 - α * ⟪w, u⟫_ℝ, hdV₂, ?_⟩
  have hcs : -⟪w, u⟫_ℝ ≤ ‖w‖ * ‖u‖ := by
    simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-w) u
  have hyoung : ‖w‖ * ‖u‖ ≤ (η / 2) * ‖u‖ ^ 2 + (1 / (2 * η)) * ‖w‖ ^ 2 := by
    have hmul : 2 * η * (‖w‖ * ‖u‖) ≤ η ^ 2 * ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg (η * ‖u‖ - ‖w‖)]
    exact ((le_div_iff₀' (mul_pos two_pos hη)).2 hmul).trans_eq (by have hη0 := hη.ne'; field_simp)
  have hw_norm : ‖w‖ ≤ Lxy * ‖y t - yStar‖ := by
    simpa only [w, u, norm_sub_rev yStar (y t)] using
      hsmooth.norm_gradX_sub_le_right (x t) yStar (y t)
  have hw_sq : ‖w‖ ^ 2 ≤ Lxy ^ 2 * ‖y t - yStar‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2).trans_eq (by ring)
  have hμy := hpl.μy_pos
  have hdist_sq : ‖y t - yStar‖ ^ 2 ≤ (2 / μy) * oneSidedPLV2 f (x t) (y t) := by
    rw [← oneSidedPLV2_apply] at hqg
    have hmul : μy * ‖y t - yStar‖ ^ 2 ≤ 2 * oneSidedPLV2 f (x t) (y t) := by linarith
    exact ((le_div_iff₀' hμy).2 hmul).trans_eq (by ring)
  have hw_v2 : (α / (2 * η)) * ‖w‖ ^ 2 ≤ (Lxy ^ 2 * α / (η * μy)) * oneSidedPLV2 f (x t) (y t) :=
    (mul_le_mul_of_nonneg_left (hw_sq.trans (mul_le_mul_of_nonneg_left hdist_sq (sq_nonneg Lxy)))
      (div_nonneg hα (by positivity))).trans_eq
        (by have hη0 := hη.ne'; have hμ0 := hμy.ne'; field_simp)
  have hcross : -α * ⟪w, u⟫_ℝ ≤ (η * α / 2) * ‖u‖ ^ 2 + (α / (2 * η)) * ‖w‖ ^ 2 := by
    calc -α * ⟪w, u⟫_ℝ = α * (-⟪w, u⟫_ℝ) := by ring
      _ ≤ α * ((η / 2) * ‖u‖ ^ 2 + (1 / (2 * η)) * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hcs.trans hyoung) hα
      _ = (η * α / 2) * ‖u‖ ^ 2 + (α / (2 * η)) * ‖w‖ ^ 2 := by ring
  dsimp only [u] at hcross; linarith
/-- Time-derivative upper bound for `oneSidedPLV2` (`\label{One_sided_PL:lem:V12_dot:ineq2}`). -/
theorem hasDerivAt_oneSidedPLV2_and_le {Lx Ly Lxy μy α β : ℝ} {f : E₁ → E₂ → ℝ}
    {x : ℝ → E₁} {y : ℝ → E₂} (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f)
    (hpl : SatisfiesOneSidedPL μy f) (hα : 0 ≤ α) (htraj : IsGDADTrajectory f α β x y) (t : ℝ) :
    ∃ dV₂ : ℝ, HasDerivAt (fun s ↦ oneSidedPLV2 f (x s) (y s)) dV₂ t ∧
      dV₂ ≤ -β * ‖gradY f (x t) (y t)‖ ^ 2 + (α / 2) * ‖gradX f (x t) (y t)‖ ^ 2 +
        (Lxy ^ 2 * α / μy) * oneSidedPLV2 f (x t) (y t) := by
  simpa only [one_mul] using hasDerivAt_oneSidedPLV2_and_le_of_pos hsmooth hpl hα one_pos htraj t
/-- `deriv` form of the time-derivative upper bound for `oneSidedPLV2`
(`\label{One_sided_PL:lem:V12_dot:ineq2}`). -/
theorem deriv_oneSidedPLV2_le {Lx Ly Lxy μy α β : ℝ} {f : E₁ → E₂ → ℝ}
    {x : ℝ → E₁} {y : ℝ → E₂} (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f)
    (hpl : SatisfiesOneSidedPL μy f) (hα : 0 ≤ α) (htraj : IsGDADTrajectory f α β x y) (t : ℝ) :
    deriv (fun s ↦ oneSidedPLV2 f (x s) (y s)) t ≤
      -β * ‖gradY f (x t) (y t)‖ ^ 2 + (α / 2) * ‖gradX f (x t) (y t)‖ ^ 2 +
        (Lxy ^ 2 * α / μy) * oneSidedPLV2 f (x t) (y t) := by
  obtain ⟨_, hd, hle⟩ := hasDerivAt_oneSidedPLV2_and_le hsmooth hpl hα htraj t
  rwa [hd.deriv]
/-- Sharpened time-derivative bound for `oneSidedPLV2` at `η = 1 / 4` (`analysis.tex`). -/
theorem hasDerivAt_oneSidedPLV2_and_le_quarter {Lx Ly Lxy μy α β : ℝ} {f : E₁ → E₂ → ℝ}
    {x : ℝ → E₁} {y : ℝ → E₂} (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f)
    (hpl : SatisfiesOneSidedPL μy f) (hα : 0 ≤ α) (htraj : IsGDADTrajectory f α β x y) (t : ℝ) :
    ∃ dV₂ : ℝ, HasDerivAt (fun s ↦ oneSidedPLV2 f (x s) (y s)) dV₂ t ∧
      dV₂ ≤ -β * ‖gradY f (x t) (y t)‖ ^ 2 + (α / 8) * ‖gradX f (x t) (y t)‖ ^ 2 +
        (4 * Lxy ^ 2 * α / μy) * oneSidedPLV2 f (x t) (y t) := by
  obtain ⟨dV₂, hdV₂, hle⟩ := hasDerivAt_oneSidedPLV2_and_le_of_pos hsmooth hpl hα
    (by norm_num : (0 : ℝ) < 1 / 4) htraj t
  exact ⟨dV₂, hdV₂, hle.trans_eq (by have hμ0 := hpl.μy_pos.ne'; field_simp; ring)⟩
/-- `deriv` form of the sharpened time-derivative bound for `oneSidedPLV2` at `η = 1 / 4`
(`analysis.tex`). -/
theorem deriv_oneSidedPLV2_le_quarter {Lx Ly Lxy μy α β : ℝ} {f : E₁ → E₂ → ℝ}
    {x : ℝ → E₁} {y : ℝ → E₂} (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f)
    (hpl : SatisfiesOneSidedPL μy f) (hα : 0 ≤ α) (htraj : IsGDADTrajectory f α β x y) (t : ℝ) :
    deriv (fun s ↦ oneSidedPLV2 f (x s) (y s)) t ≤
      -β * ‖gradY f (x t) (y t)‖ ^ 2 + (α / 8) * ‖gradX f (x t) (y t)‖ ^ 2 +
        (4 * Lxy ^ 2 * α / μy) * oneSidedPLV2 f (x t) (y t) := by
  obtain ⟨_, hd, hle⟩ := hasDerivAt_oneSidedPLV2_and_le_quarter hsmooth hpl hα htraj t
  rwa [hd.deriv]
end LyapunovDerivatives

/-! ### 4. Two-Time-Scale Step Sizes and Stationary-Point Convergence Rates -/

section StepSizes
/-- Coupling weight `γ = 32 * Lxy ^ 2 / μy ^ 2` (`\label{one_sided_PL:thm:stepsize}`). -/
def oneSidedPLGamma (Lxy μy : ℝ) : ℝ := 32 * Lxy ^ 2 / μy ^ 2
theorem oneSidedPLGamma_def (Lxy μy : ℝ) : oneSidedPLGamma Lxy μy = 32 * Lxy ^ 2 / μy ^ 2 := rfl
/-- Primal descent step size `α = 1 / (8 * Lxy ^ 2)` (`\label{one_sided_PL:thm:stepsize}`). -/
def oneSidedPLAlpha (Lxy : ℝ) : ℝ := 1 / (8 * Lxy ^ 2)
theorem oneSidedPLAlpha_def (Lxy : ℝ) : oneSidedPLAlpha Lxy = 1 / (8 * Lxy ^ 2) := rfl
/-- Dual ascent step size `β = 1 / μy ^ 2` (`\label{one_sided_PL:thm:stepsize}`). -/
def oneSidedPLBeta (μy : ℝ) : ℝ := 1 / μy ^ 2
theorem oneSidedPLBeta_def (μy : ℝ) : oneSidedPLBeta μy = 1 / μy ^ 2 := rfl
/-- Positivity `0 < oneSidedPLGamma Lxy μy` for `0 < Lxy` and `0 < μy`. -/
theorem oneSidedPLGamma_pos {Lxy μy : ℝ} (hLxy : 0 < Lxy) (hμy : 0 < μy) :
    0 < oneSidedPLGamma Lxy μy := by rw [oneSidedPLGamma_def]; positivity
/-- Positivity `0 < oneSidedPLAlpha Lxy` for `0 < Lxy`. -/
theorem oneSidedPLAlpha_pos {Lxy : ℝ} (hLxy : 0 < Lxy) : 0 < oneSidedPLAlpha Lxy := by
  rw [oneSidedPLAlpha_def]; positivity
/-- Positivity `0 < oneSidedPLBeta μy` for `0 < μy`. -/
theorem oneSidedPLBeta_pos {μy : ℝ} (hμy : 0 < μy) : 0 < oneSidedPLBeta μy := by
  rw [oneSidedPLBeta_def]; positivity
/-- Exact coupling ratio `oneSidedPLGamma Lxy μy * oneSidedPLAlpha Lxy / oneSidedPLBeta μy = 4`. -/
theorem oneSidedPLGamma_mul_alpha_div_beta {Lxy μy : ℝ} (hLxy : Lxy ≠ 0) (hμy : μy ≠ 0) :
    oneSidedPLGamma Lxy μy * oneSidedPLAlpha Lxy / oneSidedPLBeta μy = 4 := by
  rw [oneSidedPLGamma_def, oneSidedPLAlpha_def, oneSidedPLBeta_def]; field_simp; norm_num
/-- At the canonical step sizes (`Lxy ≠ 0`, `μy ≠ 0`), `oneSidedPLLyapunov` equals `V₁ + 4 * V₂`. -/
theorem oneSidedPLLyapunov_stepsize_eq {E₁ E₂ : Type*} (f : E₁ → E₂ → ℝ) {Lxy μy : ℝ}
    (hLxy : Lxy ≠ 0) (hμy : μy ≠ 0) (x : E₁) (y : E₂) :
    oneSidedPLLyapunov f (oneSidedPLGamma Lxy μy) (oneSidedPLAlpha Lxy) (oneSidedPLBeta μy) x y =
      oneSidedPLV1 f x y + 4 * oneSidedPLV2 f x y := by
  rw [oneSidedPLLyapunov_apply, oneSidedPLGamma_mul_alpha_div_beta hLxy hμy]
end StepSizes

section ConvergenceRates
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Coupled Lyapunov dissipation (`\label{one_sided_PL:thm:Eq1}`) along GDAD at step sizes
`(oneSidedPLAlpha Lxy, oneSidedPLBeta μy)`, valid unconditionally for `Lxy > 0, μy > 0`. -/
theorem hasDerivAt_oneSidedPLLyapunov_and_le {Lx Ly Lxy μy : ℝ} {f : E₁ → E₂ → ℝ}
    {x : ℝ → E₁} {y : ℝ → E₂} (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f)
    (hpl : SatisfiesOneSidedPL μy f)
    (htraj : IsGDADTrajectory f (oneSidedPLAlpha Lxy) (oneSidedPLBeta μy) x y) (t : ℝ) :
    ∃ dV : ℝ, HasDerivAt (fun s ↦ oneSidedPLLyapunov f (oneSidedPLGamma Lxy μy)
        (oneSidedPLAlpha Lxy) (oneSidedPLBeta μy) (x s) (y s)) dV t ∧
      dV ≤ -(oneSidedPLAlpha Lxy / 2) * ‖gradX f (x t) (y t)‖ ^ 2 -
        (oneSidedPLGamma Lxy μy * oneSidedPLAlpha Lxy / 2) * ‖gradY f (x t) (y t)‖ ^ 2 := by
  have hLxy := hsmooth.lxy_pos; have hμy := hpl.μy_pos
  have hdV₁ := hasDerivAt_oneSidedPLV1 hsmooth htraj t
  obtain ⟨dV₂, hdV₂, hle₂⟩ := hasDerivAt_oneSidedPLV2_and_le_quarter hsmooth hpl
    (oneSidedPLAlpha_pos hLxy).le htraj t
  refine ⟨(-oneSidedPLAlpha Lxy * ‖gradX f (x t) (y t)‖ ^ 2 +
      oneSidedPLBeta μy * ‖gradY f (x t) (y t)‖ ^ 2) + 4 * dV₂, ?_, ?_⟩
  · rw [show (fun s ↦ oneSidedPLLyapunov f (oneSidedPLGamma Lxy μy) (oneSidedPLAlpha Lxy)
        (oneSidedPLBeta μy) (x s) (y s)) = fun s ↦ oneSidedPLV1 f (x s) (y s) +
        4 * oneSidedPLV2 f (x s) (y s) from
      funext fun s ↦ oneSidedPLLyapunov_stepsize_eq f hLxy.ne' hμy.ne' (x s) (y s)]
    exact hdV₁.add (hdV₂.const_mul 4)
  · have hpl_t : 2 * μy * oneSidedPLV2 f (x t) (y t) ≤ ‖gradY f (x t) (y t)‖ ^ 2 := by
      rw [oneSidedPLV2_apply]; exact hpl.pl_y (x t) (y t)
    have hcoef : 16 * Lxy ^ 2 * oneSidedPLAlpha Lxy / μy = oneSidedPLBeta μy * (2 * μy) := by
      rw [oneSidedPLAlpha_def, oneSidedPLBeta_def]
      have hL0 := hLxy.ne'; have hμ0 := hμy.ne'; field_simp; ring
    have hv2_bound : (16 * Lxy ^ 2 * oneSidedPLAlpha Lxy / μy) * oneSidedPLV2 f (x t) (y t) ≤
        oneSidedPLBeta μy * ‖gradY f (x t) (y t)‖ ^ 2 := by
      rw [hcoef, mul_assoc]; exact mul_le_mul_of_nonneg_left hpl_t (oneSidedPLBeta_pos hμy).le
    have hγ_beta : oneSidedPLGamma Lxy μy * oneSidedPLAlpha Lxy / 2 = 2 * oneSidedPLBeta μy := by
      rw [oneSidedPLGamma_def, oneSidedPLAlpha_def, oneSidedPLBeta_def]
      have hL0 := hLxy.ne'; have hμ0 := hμy.ne'; field_simp; ring
    have h16 : 4 * ((4 * Lxy ^ 2 * oneSidedPLAlpha Lxy / μy) * oneSidedPLV2 f (x t) (y t)) =
        (16 * Lxy ^ 2 * oneSidedPLAlpha Lxy / μy) * oneSidedPLV2 f (x t) (y t) := by ring
    rw [hγ_beta]; linarith
/-- Integrated squared joint-gradient energy bound on `[0, T]` (`0 ≤ T`) along GDAD. -/
theorem oneSidedPL_mul_integral_jointGradNorm_sq_le {Lx Ly Lxy μy T : ℝ} {f : E₁ → E₂ → ℝ}
    {x : ℝ → E₁} {y : ℝ → E₂} (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f)
    (hpl : SatisfiesOneSidedPL μy f) (hbdd : BddBelow (Set.range (primalMaxVal f))) (hT : 0 ≤ T)
    (htraj : IsGDADTrajectory f (oneSidedPLAlpha Lxy) (oneSidedPLBeta μy) x y) :
    (min (oneSidedPLAlpha Lxy) (oneSidedPLGamma Lxy μy * oneSidedPLAlpha Lxy) / 2) *
        ∫ s in (0 : ℝ)..T, jointGradNorm f (x s) (y s) ^ 2 ≤
      oneSidedPLV1 f (x 0) (y 0) + 4 * oneSidedPLV2 f (x 0) (y 0) := by
  let γ := oneSidedPLGamma Lxy μy; let α := oneSidedPLAlpha Lxy; let β := oneSidedPLBeta μy
  let V : ℝ → ℝ := fun s ↦ oneSidedPLLyapunov f γ α β (x s) (y s)
  have hLxy := hsmooth.lxy_pos; have hμy := hpl.μy_pos
  choose V' hVd hVle using fun t : ℝ ↦ hasDerivAt_oneSidedPLLyapunov_and_le hsmooth hpl htraj t
  have hV_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ V t := fun t _ ↦ by
    dsimp only [V]; rw [oneSidedPLLyapunov_stepsize_eq f hLxy.ne' hμy.ne']
    exact oneSidedPLV1_add_mul_oneSidedPLV2_nonneg hbdd hpl.bddAbove_y (by norm_num) (x t) (y t)
  have hdiss : ∀ t ∈ Set.Ico 0 T, V' t ≤ -(min α (γ * α) / 2) * jointGradNorm f (x t) (y t) ^ 2 :=
    fun t _ ↦ by
      rw [jointGradNorm_sq]; dsimp only [γ, α]
      nlinarith [hVle t, min_le_left α (γ * α), min_le_right α (γ * α),
        sq_nonneg ‖gradX f (x t) (y t)‖, sq_nonneg ‖gradY f (x t) (y t)‖]
  have hint := mul_integral_sq_le_of_hasDerivAt hT
    (hsmooth.continuous_jointGradNorm.comp₂ htraj.continuous_x htraj.continuous_y).continuousOn
    hV_nonneg (fun t _ ↦ hVd t) hdiss
  rwa [show V 0 = oneSidedPLV1 f (x 0) (y 0) + 4 * oneSidedPLV2 f (x 0) (y 0) from
    oneSidedPLLyapunov_stepsize_eq f hLxy.ne' hμy.ne' (x 0) (y 0)] at hint
private lemma min_alpha_gamma_pos {Lxy μy : ℝ} (hLxy : 0 < Lxy) (hμy : 0 < μy) :
    0 < min (oneSidedPLAlpha Lxy) (oneSidedPLGamma Lxy μy * oneSidedPLAlpha Lxy) :=
  lt_min (oneSidedPLAlpha_pos hLxy)
    (mul_pos (oneSidedPLGamma_pos hLxy hμy) (oneSidedPLAlpha_pos hLxy))
/-- Unconditional stationary-point convergence bound on `[0, T]` (`0 < T`) for all `Lxy, μy > 0`. -/
theorem oneSidedPL_sInf_jointGradNorm_le_unconditional {Lx Ly Lxy μy T : ℝ} {f : E₁ → E₂ → ℝ}
    {x : ℝ → E₁} {y : ℝ → E₂} (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f)
    (hpl : SatisfiesOneSidedPL μy f) (hbdd : BddBelow (Set.range (primalMaxVal f))) (hT : 0 < T)
    (htraj : IsGDADTrajectory f (oneSidedPLAlpha Lxy) (oneSidedPLBeta μy) x y) :
    sInf ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T) ≤
      Real.sqrt (2 * (oneSidedPLV1 f (x 0) (y 0) + 4 * oneSidedPLV2 f (x 0) (y 0)) /
        (min (oneSidedPLAlpha Lxy) (oneSidedPLGamma Lxy μy * oneSidedPLAlpha Lxy) * T)) := by
  have hm_pos := min_alpha_gamma_pos hsmooth.lxy_pos hpl.μy_pos
  have hle := sInf_image_Icc_le_sqrt_of_mul_integral_sq_le hT (half_pos hm_pos)
    (hsmooth.continuous_jointGradNorm.comp₂ htraj.continuous_x htraj.continuous_y).continuousOn
    (fun t _ ↦ jointGradNorm_nonneg f (x t) (y t))
    (oneSidedPL_mul_integral_jointGradNorm_sq_le hsmooth hpl hbdd hT.le htraj)
  refine hle.trans_eq (congr_arg Real.sqrt ?_)
  have hm0 := hm_pos.ne'; have hT0 := hT.ne'; field_simp
private lemma sqrt_rate_eq_of_regime {Lxy μy T B₀ : ℝ}
    (hLxy : 0 < Lxy) (hμy : 0 < μy) (hT : 0 < T) (hB₀ : 0 ≤ B₀) (hregime : μy ^ 2 ≤ 32 * Lxy ^ 2) :
    Real.sqrt (B₀ / ((min (oneSidedPLAlpha Lxy)
        (oneSidedPLGamma Lxy μy * oneSidedPLAlpha Lxy) / 2) * T)) =
      4 * Lxy * Real.sqrt B₀ / Real.sqrt T := by
  have hγ_ge_one : 1 ≤ oneSidedPLGamma Lxy μy := by
    rw [oneSidedPLGamma_def, one_le_div (sq_pos_of_pos hμy)]; exact hregime
  have hmin := min_eq_left (le_mul_of_one_le_left (oneSidedPLAlpha_pos hLxy).le hγ_ge_one)
  have harg : B₀ / ((oneSidedPLAlpha Lxy / 2) * T) = ((4 * Lxy) ^ 2 * B₀) / T := by
    rw [oneSidedPLAlpha_def]; have hL0 := hLxy.ne'; have hT0 := hT.ne'; field_simp; ring
  rw [hmin, harg, Real.sqrt_div (mul_nonneg (sq_nonneg _) hB₀),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 4 * Lxy)]
/-- Minimum-norm attainment and `O(1 / √T)` convergence bound under `μy ^ 2 ≤ 32 * Lxy ^ 2`
(`\label{one_sided_PL:thm}`, `\label{one_sided_PL:thm:rate}`). -/
theorem oneSidedPL_exists_isLeast_jointGradNorm_le {Lx Ly Lxy μy T : ℝ} {f : E₁ → E₂ → ℝ}
    {x : ℝ → E₁} {y : ℝ → E₂} (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f)
    (hpl : SatisfiesOneSidedPL μy f) (hbdd : BddBelow (Set.range (primalMaxVal f)))
    (hregime : μy ^ 2 ≤ 32 * Lxy ^ 2) (hT : 0 < T)
    (htraj : IsGDADTrajectory f (oneSidedPLAlpha Lxy) (oneSidedPLBeta μy) x y) :
    ∃ tStar ∈ Set.Icc 0 T,
      IsLeast ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T)
        (jointGradNorm f (x tStar) (y tStar)) ∧
      jointGradNorm f (x tStar) (y tStar) ≤
        4 * Lxy * Real.sqrt (oneSidedPLV1 f (x 0) (y 0) + 4 * oneSidedPLV2 f (x 0) (y 0)) /
          Real.sqrt T := by
  obtain ⟨tStar, htStar, hLeast, hle⟩ := exists_isLeast_Icc_and_le_sqrt_of_mul_integral_sq_le
    hT (half_pos (min_alpha_gamma_pos hsmooth.lxy_pos hpl.μy_pos))
    (hsmooth.continuous_jointGradNorm.comp₂ htraj.continuous_x htraj.continuous_y).continuousOn
    (fun t _ ↦ jointGradNorm_nonneg f (x t) (y t))
    (oneSidedPL_mul_integral_jointGradNorm_sq_le hsmooth hpl hbdd hT.le htraj)
  have hB₀ := oneSidedPLV1_add_mul_oneSidedPLV2_nonneg hbdd hpl.bddAbove_y
    (by norm_num : (1 : ℝ) ≤ 4) (x 0) (y 0)
  exact ⟨tStar, htStar, hLeast,
    hle.trans_eq (sqrt_rate_eq_of_regime hsmooth.lxy_pos hpl.μy_pos hT hB₀ hregime)⟩
/-- Repaired stationary-point convergence rate (`\label{one_sided_PL:thm}`) under
`μy ^ 2 ≤ 32 * Lxy ^ 2`. -/
theorem oneSidedPL_sInf_jointGradNorm_le {Lx Ly Lxy μy T : ℝ} {f : E₁ → E₂ → ℝ}
    {x : ℝ → E₁} {y : ℝ → E₂} (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f)
    (hpl : SatisfiesOneSidedPL μy f) (hbdd : BddBelow (Set.range (primalMaxVal f)))
    (hregime : μy ^ 2 ≤ 32 * Lxy ^ 2) (hT : 0 < T)
    (htraj : IsGDADTrajectory f (oneSidedPLAlpha Lxy) (oneSidedPLBeta μy) x y) :
    sInf ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T) ≤
      4 * Lxy * Real.sqrt (oneSidedPLV1 f (x 0) (y 0) + 4 * oneSidedPLV2 f (x 0) (y 0)) /
        Real.sqrt T := by
  obtain ⟨_, _, hLeast, hle⟩ :=
    oneSidedPL_exists_isLeast_jointGradNorm_le hsmooth hpl hbdd hregime hT htraj
  rwa [hLeast.csInf_eq]
/-- Stationary-point convergence rate under `μy ≤ Lxy`. -/
theorem oneSidedPL_sInf_jointGradNorm_le_of_le {Lx Ly Lxy μy T : ℝ} {f : E₁ → E₂ → ℝ}
    {x : ℝ → E₁} {y : ℝ → E₂} (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f)
    (hpl : SatisfiesOneSidedPL μy f) (hbdd : BddBelow (Set.range (primalMaxVal f)))
    (hμL : μy ≤ Lxy) (hT : 0 < T)
    (htraj : IsGDADTrajectory f (oneSidedPLAlpha Lxy) (oneSidedPLBeta μy) x y) :
    sInf ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T) ≤
      4 * Lxy * Real.sqrt (oneSidedPLV1 f (x 0) (y 0) + 4 * oneSidedPLV2 f (x 0) (y 0)) /
        Real.sqrt T :=
  oneSidedPL_sInf_jointGradNorm_le hsmooth hpl hbdd
    (by nlinarith [pow_le_pow_left₀ hpl.μy_pos.le hμL 2, sq_nonneg Lxy]) hT htraj
/-- Canonical `(gdadX, gdadY)` flow specialization of `\label{one_sided_PL:thm:rate}`. -/
theorem oneSidedPL_sInf_jointGradNorm_gdad_le {Lx Ly Lxy μy T : ℝ} {f : E₁ → E₂ → ℝ}
    (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f) (hpl : SatisfiesOneSidedPL μy f)
    (hbdd : BddBelow (Set.range (primalMaxVal f))) (hregime : μy ^ 2 ≤ 32 * Lxy ^ 2)
    (hT : 0 < T) (x₀ : E₁) (y₀ : E₂) :
    sInf ((fun t ↦ jointGradNorm f
        (gdadX f (oneSidedPLAlpha Lxy) (oneSidedPLBeta μy) x₀ y₀ t)
        (gdadY f (oneSidedPLAlpha Lxy) (oneSidedPLBeta μy) x₀ y₀ t)) '' Set.Icc 0 T) ≤
      4 * Lxy * Real.sqrt (oneSidedPLV1 f x₀ y₀ + 4 * oneSidedPLV2 f x₀ y₀) / Real.sqrt T := by
  simpa only [gdadX_zero, gdadY_zero] using oneSidedPL_sInf_jointGradNorm_le hsmooth hpl hbdd
    hregime hT (hsmooth.isGDADTrajectory_gdad (oneSidedPLAlpha Lxy) (oneSidedPLBeta μy) x₀ y₀)
/-- `O(Lxy ^ 2 * ε ^ (-2))` complexity guarantee (`\label{table:comparison}`) along GDAD flow. -/
theorem oneSidedPL_sInf_jointGradNorm_gdad_le_eps {Lx Ly Lxy μy ε T : ℝ} {f : E₁ → E₂ → ℝ}
    (hsmooth : HasBlockLipschitzGrad Lx Ly Lxy f) (hpl : SatisfiesOneSidedPL μy f)
    (hbdd : BddBelow (Set.range (primalMaxVal f))) (hregime : μy ^ 2 ≤ 32 * Lxy ^ 2)
    (hε : 0 < ε) (hT : 0 < T) (x₀ : E₁) (y₀ : E₂)
    (hTh : 16 * Lxy ^ 2 * (oneSidedPLV1 f x₀ y₀ + 4 * oneSidedPLV2 f x₀ y₀) / ε ^ 2 ≤ T) :
    sInf ((fun t ↦ jointGradNorm f
        (gdadX f (oneSidedPLAlpha Lxy) (oneSidedPLBeta μy) x₀ y₀ t)
        (gdadY f (oneSidedPLAlpha Lxy) (oneSidedPLBeta μy) x₀ y₀ t)) '' Set.Icc 0 T) ≤ ε := by
  refine (oneSidedPL_sInf_jointGradNorm_gdad_le hsmooth hpl hbdd hregime hT x₀ y₀).trans ?_
  set B₀ : ℝ := oneSidedPLV1 f x₀ y₀ + 4 * oneSidedPLV2 f x₀ y₀
  have hB₀ := oneSidedPLV1_add_mul_oneSidedPLV2_nonneg hbdd hpl.bddAbove_y
    (by norm_num : (1 : ℝ) ≤ 4) x₀ y₀
  have hmul : 16 * Lxy ^ 2 * B₀ ≤ ε ^ 2 * T := by linarith [(div_le_iff₀ (sq_pos_of_pos hε)).1 hTh]
  have hsq : (4 * Lxy * Real.sqrt B₀) ^ 2 ≤ (ε * Real.sqrt T) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hB₀, mul_pow, Real.sq_sqrt hT.le]; linarith
  have hle : 4 * Lxy * Real.sqrt B₀ ≤ ε * Real.sqrt T := by
    by_contra! hlt
    nlinarith [pow_lt_pow_left₀ hlt (by positivity : 0 ≤ ε * Real.sqrt T) two_ne_zero]
  exact (div_le_iff₀ (Real.sqrt_pos.2 hT)).2 hle
end ConvergenceRates

/-! ### 5. Two-Dimensional Counterexamples and Nonconvex–Nonconcave Witness -/

section Fin2Witnesses
private lemma fin2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; exact (Fin.forall_fin_two (p := fun j ↦ u j = v j)).2 ⟨h0, h1⟩ i
private lemma fin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma fin2_inner (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma norm_toLp_fin2_le {a b r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ r := by
  have hsq : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ r ^ 2 := by
    rw [fin2_norm_sq]; exact h
  by_contra! hlt; nlinarith [pow_lt_pow_left₀ hlt hr two_ne_zero]
private lemma hasGradientAt_fin2_add {φ₀ φ₁ : ℝ → ℝ} {d₀ d₁ : ℝ}
    (v : EuclideanSpace ℝ (Fin 2)) (h₀ : HasDerivAt φ₀ d₀ (v 0)) (h₁ : HasDerivAt φ₁ d₁ (v 1)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ φ₀ (u 0) + φ₁ (u 1))
      (WithLp.toLp 2 ![d₀, d₁]) v := by
  refine hasGradientAt_iff_hasFDerivAt_innerSL.2 ?_
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) (innerSL ℝ e₀) v := by
    rw [← show (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, u⟫_ℝ) = fun u ↦ u 0 by
      ext u; rw [fin2_inner]; change 1 * u 0 + 0 * u 1 = u 0; ring]
    exact (innerSL ℝ e₀).hasFDerivAt
  have hp1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) (innerSL ℝ e₁) v := by
    rw [← show (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₁, u⟫_ℝ) = fun u ↦ u 1 by
      ext u; rw [fin2_inner]; change 0 * u 0 + 1 * u 1 = u 1; ring]
    exact (innerSL ℝ e₁).hasFDerivAt
  refine ((h₀.comp_hasFDerivAt v hp0).add (h₁.comp_hasFDerivAt v hp1)).congr_fderiv ?_
  ext u; rw [add_apply, smul_apply, smul_apply, innerSL_apply_apply, innerSL_apply_apply,
    innerSL_apply_apply, fin2_inner e₀ u, fin2_inner e₁ u, fin2_inner _ u]
  change d₀ * (1 * u 0 + 0 * u 1) + d₁ * (0 * u 0 + 1 * u 1) = d₀ * u 0 + d₁ * u 1; ring
private lemma hasDerivAt_sq_real (s : ℝ) : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
  have h := HasDerivAt.mul (hasDerivAt_id' s) (hasDerivAt_id' s)
  rwa [show ((fun r : ℝ ↦ r) * fun r : ℝ ↦ r) = fun r : ℝ ↦ r ^ 2 by ext r; simp [sq],
    show 1 * s + s * 1 = 2 * s by ring] at h
private lemma hasDerivAt_half_sq (s : ℝ) : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) s s :=
  ((hasDerivAt_sq_real s).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
private lemma abs_mul_sub_le {a L : ℝ} (h : |a| ≤ L) (s t : ℝ) :
    |a * s - a * t| ≤ L * |s - t| := by
  rw [show a * s - a * t = a * (s - t) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
private lemma abs_id_sub_le {L : ℝ} (h : (1 : ℝ) ≤ L) (s t : ℝ) : |s - t| ≤ L * |s - t| := by
  simpa only [one_mul] using abs_mul_sub_le (a := 1) (by rwa [abs_one]) s t
private lemma hasBlockLipschitzGrad_fin2_coupled {p₀ p₁ dp₀ dp₁ q₀ q₁ dq₀ dq₁ : ℝ → ℝ}
    {c₀ c₁ Lx Ly Lxy : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLxy : 0 < Lxy)
    (hp₀ : ∀ t, HasDerivAt p₀ (dp₀ t) t) (hp₁ : ∀ t, HasDerivAt p₁ (dp₁ t) t)
    (hq₀ : ∀ t, HasDerivAt q₀ (dq₀ t) t) (hq₁ : ∀ t, HasDerivAt q₁ (dq₁ t) t)
    (hlip_p₀ : ∀ s t, |dp₀ s - dp₀ t| ≤ Lx * |s - t|)
    (hlip_p₁ : ∀ s t, |dp₁ s - dp₁ t| ≤ Lx * |s - t|)
    (hlip_q₀ : ∀ s t, |dq₀ s - dq₀ t| ≤ Ly * |s - t|)
    (hlip_q₁ : ∀ s t, |dq₁ s - dq₁ t| ≤ Ly * |s - t|)
    (hc₀ : |c₀| ≤ Lxy) (hc₁ : |c₁| ≤ Lxy) :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → E → ℝ := fun x y ↦
      p₀ (x 0) + p₁ (x 1) + c₀ * x 0 * y 0 + c₁ * x 1 * y 1 - q₀ (y 0) - q₁ (y 1)
    (∀ x y : E, gradX f x y = WithLp.toLp 2 ![dp₀ (x 0) + c₀ * y 0, dp₁ (x 1) + c₁ * y 1]) ∧
      (∀ x y : E, gradY f x y = WithLp.toLp 2 ![c₀ * x 0 - dq₀ (y 0), c₁ * x 1 - dq₁ (y 1)]) ∧
      HasBlockLipschitzGrad Lx Ly Lxy f := by
  intro E f
  have hgx : ∀ x y : E, HasGradientAt (fun x' ↦ f x' y)
      (WithLp.toLp 2 ![dp₀ (x 0) + c₀ * y 0, dp₁ (x 1) + c₁ * y 1]) x := fun x y ↦ by
    have h0 : HasDerivAt (fun r : ℝ ↦ p₀ r + c₀ * r * y 0) (dp₀ (x 0) + c₀ * y 0) (x 0) :=
      ((hp₀ (x 0)).add (((hasDerivAt_id' (x 0)).const_mul c₀).mul_const (y 0))).congr_deriv
        (by ring)
    have h1 : HasDerivAt (fun r : ℝ ↦ p₁ r + c₁ * r * y 1 - q₀ (y 0) - q₁ (y 1))
        (dp₁ (x 1) + c₁ * y 1) (x 1) :=
      ((((hp₁ (x 1)).add (((hasDerivAt_id' (x 1)).const_mul c₁).mul_const (y 1))).sub_const
        _).sub_const _).congr_deriv (by ring)
    have hg := hasGradientAt_fin2_add x h0 h1
    rwa [show (fun u : E ↦ (p₀ (u 0) + c₀ * u 0 * y 0) +
      (p₁ (u 1) + c₁ * u 1 * y 1 - q₀ (y 0) - q₁ (y 1))) = fun u ↦ f u y by ext u; dsimp [f]; ring]
      at hg
  have hgy : ∀ x y : E, HasGradientAt (f x)
      (WithLp.toLp 2 ![c₀ * x 0 - dq₀ (y 0), c₁ * x 1 - dq₁ (y 1)]) y := fun x y ↦ by
    have h0 : HasDerivAt (fun r : ℝ ↦ c₀ * x 0 * r - q₀ r) (c₀ * x 0 - dq₀ (y 0)) (y 0) :=
      (((hasDerivAt_id' (y 0)).const_mul (c₀ * x 0)).sub (hq₀ (y 0))).congr_deriv (by ring)
    have h1 : HasDerivAt (fun r : ℝ ↦ p₀ (x 0) + p₁ (x 1) + c₁ * x 1 * r - q₁ r)
        (c₁ * x 1 - dq₁ (y 1)) (y 1) :=
      (((hasDerivAt_const (y 1) (p₀ (x 0) + p₁ (x 1))).add
        ((hasDerivAt_id' (y 1)).const_mul (c₁ * x 1))).sub (hq₁ (y 1))).congr_deriv (by ring)
    have hg := hasGradientAt_fin2_add y h0 h1
    rwa [show (fun u : E ↦ (c₀ * x 0 * u 0 - q₀ (u 0)) +
      (p₀ (x 0) + p₁ (x 1) + c₁ * x 1 * u 1 - q₁ (u 1))) = f x by ext u; dsimp [f]; ring] at hg
  have hgradX : ∀ x y : E, gradX f x y = _ := fun x y ↦ gradX_eq_of_hasGradientAt (hgx x y)
  have hgradY : ∀ x y : E, gradY f x y = _ := fun x y ↦ gradY_eq_of_hasGradientAt (hgy x y)
  have hdiag : ∀ (d₀ d₁ : ℝ → ℝ) (L : ℝ), 0 ≤ L →
      (∀ s t, |d₀ s - d₀ t| ≤ L * |s - t|) → (∀ s t, |d₁ s - d₁ t| ≤ L * |s - t|) →
      ∀ u v : E, ‖(WithLp.toLp 2 ![d₀ (u 0) - d₀ (v 0), d₁ (u 1) - d₁ (v 1)] : E)‖ ≤
        L * ‖u - v‖ := fun d₀ d₁ L hL hl₀ hl₁ u v ↦ by
    refine norm_toLp_fin2_le (mul_nonneg hL (norm_nonneg _)) ?_
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hl₀ (u 0) (v 0)) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hl₁ (u 1) (v 1)) 2
    rw [sq_abs, mul_pow, sq_abs] at h0 h1; rw [mul_pow L ‖u - v‖, fin2_norm_sq]
    change (d₀ (u 0) - d₀ (v 0)) ^ 2 + (d₁ (u 1) - d₁ (v 1)) ^ 2 ≤
      L ^ 2 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2); linarith
  have hcross := hdiag (fun r ↦ c₀ * r) (fun r ↦ c₁ * r) Lxy hLxy.le
    (abs_mul_sub_le hc₀) (abs_mul_sub_le hc₁)
  refine ⟨hgradX, hgradY, hasBlockLipschitzGrad_iff.2 ⟨hLx, hLy, hLxy,
    fun x y ↦ ⟨(hgx x y).differentiableAt, (hgy x y).differentiableAt⟩,
    fun x₁ x₂ y₁ y₂ ↦ ?_, fun x₁ x₂ y₁ y₂ ↦ ?_⟩⟩
  · have hsp : (WithLp.toLp 2 ![dp₀ (x₁ 0) + c₀ * y₁ 0, dp₁ (x₁ 1) + c₁ * y₁ 1] : E) -
        WithLp.toLp 2 ![dp₀ (x₂ 0) + c₀ * y₂ 0, dp₁ (x₂ 1) + c₁ * y₂ 1] =
        WithLp.toLp 2 ![dp₀ (x₁ 0) - dp₀ (x₂ 0), dp₁ (x₁ 1) - dp₁ (x₂ 1)] +
          WithLp.toLp 2 ![c₀ * y₁ 0 - c₀ * y₂ 0, c₁ * y₁ 1 - c₁ * y₂ 1] :=
      fin2_ext (by simp; ring) (by simp; ring)
    rw [hgradX, hgradX, hsp]
    exact (norm_add_le _ _).trans (add_le_add (hdiag dp₀ dp₁ Lx hLx.le hlip_p₀ hlip_p₁ x₁ x₂)
      (hcross y₁ y₂))
  · have hsp : (WithLp.toLp 2 ![c₀ * x₁ 0 - dq₀ (y₁ 0), c₁ * x₁ 1 - dq₁ (y₁ 1)] : E) -
        WithLp.toLp 2 ![c₀ * x₂ 0 - dq₀ (y₂ 0), c₁ * x₂ 1 - dq₁ (y₂ 1)] =
        WithLp.toLp 2 ![c₀ * x₁ 0 - c₀ * x₂ 0, c₁ * x₁ 1 - c₁ * x₂ 1] -
          WithLp.toLp 2 ![dq₀ (y₁ 0) - dq₀ (y₂ 0), dq₁ (y₁ 1) - dq₁ (y₂ 1)] :=
      fin2_ext (by simp; ring) (by simp; ring)
    rw [hgradY, hgradY, hsp]
    exact (norm_sub_le _ _).trans (add_le_add (hcross x₁ x₂)
      (hdiag dq₀ dq₁ Ly hLy.le hlip_q₀ hlip_q₁ y₁ y₂))
private lemma envelope_of_argmax_eq {E : Type*} (f : E → E → ℝ) (Φ : E → ℝ) (yStar : E → E)
    (hΦ_nn : ∀ x, 0 ≤ Φ x) (hle : ∀ x y, f x y ≤ Φ x) (heq : ∀ x, f x (yStar x) = Φ x) :
    HasNonemptyArgmax f ∧ (∀ x, primalMaxVal f x = Φ x) ∧
      BddBelow (Set.range (primalMaxVal f)) := by
  have harg : ∀ x, yStar x ∈ argmaxSet f x := fun x ↦
    mem_argmaxSet_iff.2 fun y ↦ (hle x y).trans_eq (heq x).symm
  have hprimal : ∀ x, primalMaxVal f x = Φ x := fun x ↦
    (primalMaxVal_eq_of_mem_argmaxSet (harg x)).trans (heq x)
  exact ⟨hasNonemptyArgmax_iff.2 fun x ↦ ⟨yStar x, harg x⟩, hprimal,
    ⟨0, by rintro _ ⟨x, rfl⟩; rw [hprimal x]; exact hΦ_nn x⟩⟩
private lemma not_convexOn_of_embed_coord0 {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ t : ℝ, g (WithLp.toLp 2 ![t, 0]) = TauCeti.plNonconvexWitness t) :
    ¬ ConvexOn ℝ Set.univ g := fun hconv ↦ by
  refine TauCeti.not_convexOn_plNonconvexWitness ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t₁, 0]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t₂, 0]
  have hineq := hconv.2 (mem_univ v₁) (mem_univ v₂) ha hb hab
  have hcomb : a • v₁ + b • v₂ = WithLp.toLp 2 ![a * t₁ + b * t₂, 0] :=
    fin2_ext rfl (by change a * 0 + b * 0 = 0; ring)
  rw [hcomb] at hineq; dsimp only [v₁, v₂] at hineq; rw [hg, hg, hg] at hineq
  simpa only [smul_eq_mul] using hineq

/-- Coupled quadratic saddle on `EuclideanSpace ℝ (Fin 2)` satisfying `HasBlockLipschitzGrad 1 1 1`,
`HasNonemptyArgmax`, `SatisfiesOneSidedPL 1`, and `BddBelow (Set.range (primalMaxVal f))`, while
`Function.uncurry f` is unbounded below (`\label{One_sided_PL:Lyapunov_V1}`). -/
theorem exists_oneSidedPL_bddBelow_primalMaxVal_not_bddBelow_uncurry_fin_two :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      HasBlockLipschitzGrad 1 1 1 f ∧ HasNonemptyArgmax f ∧ SatisfiesOneSidedPL 1 f ∧
        BddBelow (Set.range (primalMaxVal f)) ∧ ¬ BddBelow (Set.range (Function.uncurry f)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨_, hgradY, hsmooth⟩ := hasBlockLipschitzGrad_fin2_coupled (c₀ := 1) (c₁ := 1)
    one_pos one_pos one_pos hasDerivAt_half_sq hasDerivAt_half_sq hasDerivAt_half_sq
    hasDerivAt_half_sq (abs_id_sub_le le_rfl) (abs_id_sub_le le_rfl) (abs_id_sub_le le_rfl)
    (abs_id_sub_le le_rfl) (by norm_num) (by norm_num)
  let f : E → E → ℝ := fun x y ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2
  have hf_eq : (fun x y : E ↦ (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 +
      1 * x 0 * y 0 + 1 * x 1 * y 1 - (1 / 2 : ℝ) * y 0 ^ 2 - (1 / 2 : ℝ) * y 1 ^ 2) = f := by
    ext x y; dsimp only [f]; rw [fin2_norm_sq, fin2_norm_sq, fin2_inner]; ring
  rw [hf_eq] at hgradY hsmooth
  have hcomp : ∀ x y : E, f x y = ‖x‖ ^ 2 - (1 / 2 : ℝ) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) :=
    fun x y ↦ by dsimp only [f]; rw [fin2_norm_sq x, fin2_norm_sq y, fin2_inner]; ring
  obtain ⟨hmax, hprimal, hbdd_primal⟩ := envelope_of_argmax_eq f (fun x ↦ ‖x‖ ^ 2) id
    (fun x ↦ sq_nonneg ‖x‖)
    (fun x y ↦ by rw [hcomp x y]; linarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)])
    (fun x ↦ by rw [id_eq, hcomp x x]; ring)
  have hpl : SatisfiesOneSidedPL 1 f := satisfiesOneSidedPL_iff.2 ⟨one_pos, hmax.bddAbove,
    fun x y ↦ by
      rw [hprimal x, hcomp x y, hgradY x y, fin2_norm_sq, fin2_norm_sq]
      change 2 * 1 * (_ - _) ≤ (1 * x 0 - y 0) ^ 2 + (1 * x 1 - y 1) ^ 2; linarith⟩
  refine ⟨f, hsmooth, hmax, hpl, hbdd_primal, fun hbdd_unc ↦ ?_⟩
  let e₀ : E := WithLp.toLp 2 ![1, 0]
  have hzero := (gradY_eq_zero_of_oneSidedPL_of_bddBelow_uncurry hsmooth hpl hbdd_unc 0 e₀).2
  rw [hgradY 0 e₀] at hzero
  have h10 := congr_arg (fun v : E ↦ v 0) hzero
  change (1 : ℝ) * 0 - 1 = 0 at h10; norm_num at h10
/-- Two-dimensional counterexample on `EuclideanSpace ℝ (Fin 2)` refuting the printed bound of
`\label{one_sided_PL:thm}` (`arXiv:2112.09579v1`) when `μy ^ 2 ≤ 32 * Lxy ^ 2` is omitted, with
`0 < oneSidedPLV1 f x₀ y₀`. -/
theorem exists_oneSidedPL_printed_thm2_false_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ y₀ : EuclideanSpace ℝ (Fin 2)),
      HasBlockLipschitzGrad 1 2 (1 / 10) f ∧ HasNonemptyArgmax f ∧ SatisfiesOneSidedPL 2 f ∧
        BddBelow (Set.range (primalMaxVal f)) ∧ (∃ x y₁ y₂, gradX f x y₁ ≠ gradX f x y₂) ∧
        0 < oneSidedPLV1 f x₀ y₀ ∧
        4 * (1 / 10) * Real.sqrt (oneSidedPLV1 f x₀ y₀ + 4 * oneSidedPLV2 f x₀ y₀) /
            Real.sqrt 1 <
          sInf ((fun t ↦ jointGradNorm f
            (gdadX f (oneSidedPLAlpha (1 / 10)) (oneSidedPLBeta 2) x₀ y₀ t)
            (gdadY f (oneSidedPLAlpha (1 / 10)) (oneSidedPLBeta 2) x₀ y₀ t)) '' Set.Icc 0 1) := by
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨hgradX, hgradY, hsmooth⟩ := hasBlockLipschitzGrad_fin2_coupled (c₀ := 1 / 10) (c₁ := 0)
    (Lxy := 1 / 10) one_pos two_pos (by norm_num) hasDerivAt_half_sq hasDerivAt_half_sq
    hasDerivAt_sq_real hasDerivAt_sq_real (abs_id_sub_le le_rfl) (abs_id_sub_le le_rfl)
    (abs_mul_sub_le (by norm_num)) (abs_mul_sub_le (by norm_num)) (by norm_num) (by norm_num)
  let f : E → E → ℝ := fun x y ↦ (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 +
    (1 / 10 : ℝ) * x 0 * y 0 + 0 * x 1 * y 1 - y 0 ^ 2 - y 1 ^ 2
  have hcomp : ∀ x y : E, f x y = ((201 / 400 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2) -
      ((y 0 - (1 / 20 : ℝ) * x 0) ^ 2 + y 1 ^ 2) := fun x y ↦ by dsimp only [f]; ring
  obtain ⟨hmax, hprimal, hbdd_primal⟩ := envelope_of_argmax_eq f
    (fun x : E ↦ (201 / 400 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2)
    (fun x : E ↦ WithLp.toLp 2 ![(1 / 20 : ℝ) * x 0, 0]) (fun x ↦ by positivity)
    (fun x y ↦ by rw [hcomp x y]; linarith [sq_nonneg (y 0 - (1 / 20 : ℝ) * x 0), sq_nonneg (y 1)])
    (fun x ↦ by rw [hcomp]; simp)
  have hpl : SatisfiesOneSidedPL 2 f := satisfiesOneSidedPL_iff.2 ⟨two_pos, hmax.bddAbove,
    fun x y ↦ by
      rw [hprimal x, hcomp x y, hgradY x y, fin2_norm_sq]
      change 2 * 2 * (_ - _) ≤ ((1 / 10 : ℝ) * x 0 - 2 * y 0) ^ 2 + (0 * x 1 - 2 * y 1) ^ 2
      linarith⟩
  have hminimax : minimaxVal f = 0 := by
    rw [minimaxVal_def]; exact IsLeast.csInf_eq ⟨⟨0, by rw [hprimal 0]; simp⟩,
      by rintro _ ⟨x, rfl⟩; rw [hprimal x]; positivity⟩
  have hcoup : ∃ x y₁ y₂ : E, gradX f x y₁ ≠ gradX f x y₂ := by
    refine ⟨0, 0, WithLp.toLp 2 ![1, 0], fun heq ↦ ?_⟩
    rw [hgradX, hgradX] at heq; have h0 := congr_arg (fun v : E ↦ v 0) heq
    change (0 : ℝ) + (1 / 10) * 0 = 0 + (1 / 10) * 1 at h0; norm_num at h0
  let x₀ : E := WithLp.toLp 2 ![0, 2]; let y₀ : E := WithLp.toLp 2 ![0, 1]
  let α : ℝ := oneSidedPLAlpha (1 / 10); let β : ℝ := oneSidedPLBeta 2
  have hα : α = 25 / 2 := by dsimp only [α]; rw [oneSidedPLAlpha_def]; norm_num
  have hβ : β = 1 / 4 := by dsimp only [β]; rw [oneSidedPLBeta_def]; norm_num
  let xTraj : ℝ → E := fun t ↦ (2 * Real.exp (-(25 / 2 : ℝ) * t)) • y₀
  let yTraj : ℝ → E := fun t ↦ Real.exp (-(t / 2)) • y₀
  have hx_c : ∀ t : ℝ, xTraj t 0 = 0 ∧ xTraj t 1 = 2 * Real.exp (-(25 / 2 : ℝ) * t) := fun t ↦
    ⟨by change (2 * Real.exp _) * 0 = 0; ring, by change (2 * Real.exp _) * 1 = _; ring⟩
  have hy_c : ∀ t : ℝ, yTraj t 0 = 0 ∧ yTraj t 1 = Real.exp (-(t / 2)) := fun t ↦
    ⟨by change Real.exp _ * 0 = 0; ring, by change Real.exp _ * 1 = _; ring⟩
  have htraj : IsGDADTrajectory f α β xTraj yTraj := isGDADTrajectory_iff.2 fun t ↦ by
    refine ⟨?_, ?_⟩
    · have hgx_t : -α • gradX f (xTraj t) (yTraj t) =
          (-(25 / 2 : ℝ) * (2 * Real.exp (-(25 / 2 : ℝ) * t))) • y₀ := by
        rw [hgradX, hα]
        exact fin2_ext
          (by change -(25 / 2 : ℝ) * _ = _ * 0; simp [(hx_c t).1, (hy_c t).1])
          (by change -(25 / 2 : ℝ) * _ = _ * 1; simp [(hx_c t).2, (hy_c t).2])
      rw [hgx_t]
      have hlinx : HasDerivAt (fun s : ℝ ↦ -(25 / 2 : ℝ) * s) (-(25 / 2 : ℝ)) t := by
        simpa using (hasDerivAt_id' t).const_mul (-(25 / 2 : ℝ))
      exact ((hlinx.exp.const_mul 2).congr_deriv (by ring)).smul_const y₀
    · have hgy_t : β • gradY f (xTraj t) (yTraj t) =
          (-(1 / 2 : ℝ) * Real.exp (-(t / 2))) • y₀ := by
        rw [hgradY, hβ]
        exact fin2_ext
          (by change (1 / 4 : ℝ) * _ = _ * 0; simp [(hx_c t).1, (hy_c t).1])
          (by change (1 / 4 : ℝ) * _ = _ * 1; simp [(hx_c t).2, (hy_c t).2]; ring)
      rw [hgy_t]
      have hlin : HasDerivAt (fun s : ℝ ↦ -(s / 2)) (-(1 / 2 : ℝ)) t := by
        have h := (hasDerivAt_id' t).const_mul (-(1 / 2 : ℝ))
        rwa [show (fun s : ℝ ↦ -(1 / 2 : ℝ) * s) = fun s : ℝ ↦ -(s / 2) by ext s; ring, mul_one]
          at h
      exact (by simpa only [mul_comm] using hlin.exp :
        HasDerivAt (fun s : ℝ ↦ Real.exp (-(s / 2))) _ t).smul_const y₀
  have hnorm_traj : ∀ t : ℝ,
      2 * Real.exp (-(t / 2)) ≤ jointGradNorm f (gdadX f α β x₀ y₀ t) (gdadY f α β x₀ y₀ t) :=
    fun t ↦ by
    have heq := hsmooth.eq_gdad_of_isGDADTrajectory htraj t
    have hx0 : xTraj 0 = x₀ := fin2_ext
      (by change 2 * Real.exp (-(25 / 2 : ℝ) * 0) * 0 = 0; ring)
      (by change 2 * Real.exp (-(25 / 2 : ℝ) * 0) * 1 = 2; simp)
    have hy0 : yTraj 0 = y₀ := by simp [yTraj]
    rw [hx0, hy0] at heq
    rw [← heq.1, ← heq.2]
    have hgy_sq : (2 * Real.exp (-(t / 2))) ^ 2 ≤ ‖gradY f (xTraj t) (yTraj t)‖ ^ 2 := by
      rw [hgradY, fin2_norm_sq]
      change (2 * Real.exp (-(t / 2))) ^ 2 ≤
        ((1 / 10 : ℝ) * xTraj t 0 - 2 * yTraj t 0) ^ 2 + (0 * xTraj t 1 - 2 * yTraj t 1) ^ 2
      simp [(hx_c t).1, (hy_c t).1, (hy_c t).2]
    exact (le_of_sq_le_sq hgy_sq (norm_nonneg _)).trans
      (norm_gradY_le_jointGradNorm f (xTraj t) (yTraj t))
  have hsInf_gt_one : 1 < sInf ((fun t ↦ jointGradNorm f
      (gdadX f α β x₀ y₀ t) (gdadY f α β x₀ y₀ t)) '' Set.Icc 0 1) := by
    have hle_inf : 2 * Real.exp (-(1 / 2 : ℝ)) ≤ sInf ((fun t ↦ jointGradNorm f
        (gdadX f α β x₀ y₀ t) (gdadY f α β x₀ y₀ t)) '' Set.Icc 0 1) := by
      refine le_csInf ((nonempty_Icc.2 zero_le_one).image _) ?_
      rintro _ ⟨t, ht, rfl⟩; dsimp only
      have hexp := Real.exp_le_exp.2 (by linarith [ht.2] : -(1 / 2 : ℝ) ≤ -(t / 2))
      linarith [hnorm_traj t]
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  have hf0 : f x₀ y₀ = 1 := by
    change (1 / 2 : ℝ) * 0 ^ 2 + (1 / 2 : ℝ) * 2 ^ 2 + (1 / 10 : ℝ) * 0 * 0 + 0 * 2 * 1 -
      0 ^ 2 - 1 ^ 2 = 1
    norm_num
  have hv1_pos : 0 < oneSidedPLV1 f x₀ y₀ := by
    rw [oneSidedPLV1_apply, hf0, hminimax]; norm_num
  have hrhs_lt_one : 4 * (1 / 10) * Real.sqrt (oneSidedPLV1 f x₀ y₀ + 4 * oneSidedPLV2 f x₀ y₀) /
      Real.sqrt 1 < 1 := by
    have hV_init : oneSidedPLV1 f x₀ y₀ + 4 * oneSidedPLV2 f x₀ y₀ = 5 := by
      rw [oneSidedPLV1_apply, oneSidedPLV2_apply, hf0, hminimax, hprimal x₀]
      change (1 - 0) + 4 * (((201 / 400 : ℝ) * 0 ^ 2 + (1 / 2 : ℝ) * 2 ^ 2) - 1) = 5
      norm_num
    rw [hV_init, Real.sqrt_one, div_one]
    have hsqrt5 : Real.sqrt 5 < 5 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨f, x₀, y₀, hsmooth, hmax, hpl, hbdd_primal, hcoup, hv1_pos, hrhs_lt_one.trans hsInf_gt_one⟩
private lemma abs_dpl_sub_le (t₁ t₂ : ℝ) :
    |(2 * t₁ + 3 * Real.sin (2 * t₁)) - (2 * t₂ + 3 * Real.sin (2 * t₂))| ≤ 8 * |t₁ - t₂| := by
  have h1 : |2 * (t₁ - t₂)| = 2 * |t₁ - t₂| := by rw [abs_mul, abs_of_nonneg two_pos.le]
  have h2 : |3 * (Real.sin (2 * t₁) - Real.sin (2 * t₂))| ≤ 6 * |t₁ - t₂| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have hsin := Real.abs_sin_sub_sin_le (2 * t₁) (2 * t₂)
    rw [show 2 * t₁ - 2 * t₂ = 2 * (t₁ - t₂) by ring, h1] at hsin; linarith
  calc |(2 * t₁ + 3 * Real.sin (2 * t₁)) - (2 * t₂ + 3 * Real.sin (2 * t₂))|
      = |2 * (t₁ - t₂) + 3 * (Real.sin (2 * t₁) - Real.sin (2 * t₂))| := by ring_nf
    _ ≤ |2 * (t₁ - t₂)| + |3 * (Real.sin (2 * t₁) - Real.sin (2 * t₂))| := abs_add_le _ _
    _ ≤ 8 * |t₁ - t₂| := by linarith
/-- Coupled nonconvex–nonconcave witness on `EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses
of the repaired stationary-point convergence theorem (`Lx = 8`, `Ly = 8`, `Lxy = 2`,
`μy = 1 / 32`, `(1 / 32) ^ 2 ≤ 32 * 2 ^ 2`), while being genuinely nonconvex in `x`, genuinely
nonconcave in `y`, and genuinely coupled across `x` and `y`. -/
theorem exists_nonconvex_nonconcave_oneSidedPL_witness_fin_two :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      HasBlockLipschitzGrad 8 8 2 f ∧ HasNonemptyArgmax f ∧ SatisfiesOneSidedPL (1 / 32) f ∧
        BddBelow (Set.range (primalMaxVal f)) ∧ (1 / 32 : ℝ) ^ 2 ≤ 32 * (2 : ℝ) ^ 2 ∧
        ¬ ConvexOn ℝ Set.univ (fun x ↦ f x 0) ∧ ¬ ConcaveOn ℝ Set.univ (f 0) ∧
        (∃ x y₁ y₂, gradX f x y₁ ≠ gradX f x y₂) ∧
        ∀ (x₀ y₀ : EuclideanSpace ℝ (Fin 2)) {T : ℝ}, 0 < T →
          sInf ((fun t ↦ jointGradNorm f
              (gdadX f (oneSidedPLAlpha 2) (oneSidedPLBeta (1 / 32)) x₀ y₀ t)
              (gdadY f (oneSidedPLAlpha 2) (oneSidedPLBeta (1 / 32)) x₀ y₀ t)) '' Set.Icc 0 T) ≤
            4 * 2 * Real.sqrt (oneSidedPLV1 f x₀ y₀ + 4 * oneSidedPLV2 f x₀ y₀) /
              Real.sqrt T := by
  let E := EuclideanSpace ℝ (Fin 2)
  let dpl : ℝ → ℝ := fun t ↦ 2 * t + 3 * Real.sin (2 * t)
  obtain ⟨hgradX, hgradY, hsmooth⟩ := hasBlockLipschitzGrad_fin2_coupled (c₀ := 0) (c₁ := 2)
    (by norm_num) (by norm_num) two_pos TauCeti.hasDerivAt_plNonconvexWitness hasDerivAt_sq_real
    TauCeti.hasDerivAt_plNonconvexWitness hasDerivAt_sq_real abs_dpl_sub_le
    (abs_mul_sub_le (by norm_num)) abs_dpl_sub_le (abs_mul_sub_le (by norm_num))
    (by norm_num) (by norm_num)
  let f : E → E → ℝ := fun x y ↦ TauCeti.plNonconvexWitness (x 0) + x 1 ^ 2 +
    0 * x 0 * y 0 + 2 * x 1 * y 1 - TauCeti.plNonconvexWitness (y 0) - y 1 ^ 2
  have hcomp : ∀ x y : E, f x y = (TauCeti.plNonconvexWitness (x 0) + 2 * x 1 ^ 2) -
      (TauCeti.plNonconvexWitness (y 0) + (y 1 - x 1) ^ 2) := fun x y ↦ by dsimp only [f]; ring
  obtain ⟨hmax, hprimal, hbdd_primal⟩ := envelope_of_argmax_eq f
    (fun x : E ↦ TauCeti.plNonconvexWitness (x 0) + 2 * x 1 ^ 2)
    (fun x : E ↦ WithLp.toLp 2 ![0, x 1])
    (fun x ↦ by linarith [TauCeti.plNonconvexWitness_nonneg (x 0), sq_nonneg (x 1)])
    (fun x y ↦ by
      rw [hcomp x y]; linarith [TauCeti.plNonconvexWitness_nonneg (y 0), sq_nonneg (y 1 - x 1)])
    (fun x ↦ by rw [hcomp]; simp)
  have hpl : SatisfiesOneSidedPL (1 / 32) f := satisfiesOneSidedPL_iff.2 ⟨by norm_num,
    hmax.bddAbove, fun x y ↦ by
      rw [hprimal x, hcomp x y, hgradY x y, fin2_norm_sq]
      have hpl0 := TauCeti.isPolyakLojasiewicz_plNonconvexWitness.two_mul_sub_le_norm_sq (y 0)
      rw [sub_zero, Real.norm_eq_abs, sq_abs] at hpl0
      change 2 * (1 / 32 : ℝ) * (_ - _) ≤ (0 * x 0 - dpl (y 0)) ^ 2 + (2 * x 1 - 2 * y 1) ^ 2
      dsimp only [dpl] at hpl0 ⊢; nlinarith [sq_nonneg (y 1 - x 1)]⟩
  have hregime : (1 / 32 : ℝ) ^ 2 ≤ 32 * (2 : ℝ) ^ 2 := by norm_num
  have hnot_conv : ¬ ConvexOn ℝ Set.univ (fun x ↦ f x 0) :=
    not_convexOn_of_embed_coord0 fun t ↦ by simp [f]
  have hnot_conc : ¬ ConcaveOn ℝ Set.univ (f 0) := fun hconc ↦
    not_convexOn_of_embed_coord0 (fun t ↦ by simp [f]) hconc.neg
  have hcoup : ∃ x y₁ y₂ : E, gradX f x y₁ ≠ gradX f x y₂ := by
    refine ⟨0, 0, WithLp.toLp 2 ![0, 1], fun heq ↦ ?_⟩
    rw [hgradX, hgradX] at heq; have h1 := congr_arg (fun v : E ↦ v 1) heq
    change (2 : ℝ) * 0 + 2 * 0 = 2 * 0 + 2 * 1 at h1; norm_num at h1
  exact ⟨f, hsmooth, hmax, hpl, hbdd_primal, hregime, hnot_conv, hnot_conc, hcoup,
    fun x₀ y₀ {T} hT ↦ oneSidedPL_sInf_jointGradNorm_gdad_le hsmooth hpl hbdd_primal hregime hT
      x₀ y₀⟩
end Fin2Witnesses
end Papers.arxiv_2112_09579
end
