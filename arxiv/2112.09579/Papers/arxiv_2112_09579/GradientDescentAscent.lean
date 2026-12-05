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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Dynamics.Flow.OfLipschitz

import PaperLib.Optimization.Minimax.DanskinEnvelope

/-!
# Two-Time-Scale Gradient Descent-Ascent Dynamics and Coupled Lyapunov Dissipation

Problem formulation, standing smoothness and maximizer assumptions, continuous-time two-time-scale
gradient descent-ascent dynamics (GDAD), and coupled Lyapunov dissipation bounds on complete real
inner product spaces, adapting Sections 1 and 2 of Thinh T. Doan, *Convergence Rates of
Two-Time-Scale Gradient Descent-Ascent Dynamics for Solving Nonconvex Min-Max Problems*
(`arXiv:2112.09579v1`).

## Main declarations

* `Papers.arxiv_2112_09579.gradX`, `Papers.arxiv_2112_09579.gradY`,
  `Papers.arxiv_2112_09579.jointGrad`, `Papers.arxiv_2112_09579.jointGradNorm`
  (`jointGradNorm_sq`, `jointGradNorm_eq_sqrt`): partial and joint `L²` gradients.
* `Papers.arxiv_2112_09579.primalMaxVal`, `Papers.arxiv_2112_09579.minimaxVal`,
  `Papers.arxiv_2112_09579.dualMinVal`, `Papers.arxiv_2112_09579.maximinVal`,
  `Papers.arxiv_2112_09579.argmaxSet`, `Papers.arxiv_2112_09579.argminSet`,
  `Papers.arxiv_2112_09579.IsGlobalMinMax`, `Papers.arxiv_2112_09579.dualMinVal_le_minimaxVal`:
  minimax envelopes.
* `Papers.arxiv_2112_09579.HasBlockLipschitzGrad` (`hasFDerivAt_withLp`, `hasDerivAt_comp`,
  `swap_neg`), `Papers.arxiv_2112_09579.HasNonemptyArgmax`: block-Lipschitz smoothness and
  nonempty maximizer sets.
* `Papers.arxiv_2112_09579.gdadVectorField`, `Papers.arxiv_2112_09579.gdadState`,
  `Papers.arxiv_2112_09579.gdadX`, `Papers.arxiv_2112_09579.gdadY`,
  `Papers.arxiv_2112_09579.IsGDADTrajectory`: GDAD flow, uniqueness, and rest points.
* `Papers.arxiv_2112_09579.coupledLyapunov`,
  `Papers.arxiv_2112_09579.mul_integral_sq_le_of_eventually_sub_le`,
  `Papers.arxiv_2112_09579.mul_integral_sq_le_of_hasDerivWithinAt`,
  `Papers.arxiv_2112_09579.mul_integral_sq_le_of_hasDerivAt`,
  `Papers.arxiv_2112_09579.exists_isLeast_Icc_and_le_sqrt_of_mul_integral_sq_le`,
  `Papers.arxiv_2112_09579.sInf_image_Icc_le_sqrt_of_mul_integral_sq_le`,
  `Papers.arxiv_2112_09579.sqrt_add_le_sqrt_max_zero_add_sqrt`,
  `Papers.arxiv_2112_09579.hasBlockLipschitzGrad_half_norm_sq_sub`: coupled Lyapunov comparison
  and witness.

## Source correspondence

* `\label{prob:minmax}` (`intro.tex`): `primalMaxVal`, `minimaxVal`, `dualMinVal`, `maximinVal`,
  `gradX`, `gradY`, `jointGrad`, `jointGradNorm`.
* `\label{alg:GDAD}` (`GDA.tex`): `gdadVectorField`, `gdadState`, `gdadX`, `gdadY`,
  `IsGDADTrajectory`, `HasBlockLipschitzGrad.isGDADTrajectory_gdad`,
  `HasBlockLipschitzGrad.eq_gdad_of_isGDADTrajectory`.
* `\label{def:Lyapunov_V}` (`GDA.tex`): `coupledLyapunov`,
  `mul_integral_sq_le_of_eventually_sub_le`, `sInf_image_Icc_le_sqrt_of_mul_integral_sq_le`,
  `sqrt_add_le_sqrt_max_zero_add_sqrt`.
* `\label{assump:Lipschitz_cont}`, `\label{assump:Lipschitz_cont:ineq}` (`GDA.tex`):
  `HasBlockLipschitzGrad`.
* `\label{assump:max}` (`GDA.tex`): `argmaxSet`, `HasNonemptyArgmax`.
* `\label{assump:global_minmax}` (`two-sided-PL.tex`): `argminSet`, `IsGlobalMinMax`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2112_09579

open Optimization

/-! ### 1. Partial Gradients, Joint Euclidean Gradient, and Minimax Envelopes -/

section GradX
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- Partial gradient `∇_x f(x, y)` of `f : E₁ → E₂ → ℝ` with respect to `x` for fixed `y`. -/
def gradX (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : E₁ := gradient (fun x' ↦ f x' y) x
theorem gradX_def (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    gradX f x y = gradient (fun x' ↦ f x' y) x := rfl
/-- If `x' ↦ f x' y` has gradient `g` at `x`, then `gradX f x y = g`. -/
theorem gradX_eq_of_hasGradientAt {f : E₁ → E₂ → ℝ} {x g : E₁} {y : E₂}
    (h : HasGradientAt (fun x' ↦ f x' y) g x) : gradX f x y = g :=
  h.differentiableAt.hasGradientAt.unique h
end GradX

section GradY
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Partial gradient `∇_y f(x, y)` of `f : E₁ → E₂ → ℝ` with respect to `y` for fixed `x`. -/
def gradY (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : E₂ := gradient (f x) y
theorem gradY_def (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : gradY f x y = gradient (f x) y := rfl
/-- If `f x` has gradient `g` at `y`, then `gradY f x y = g`. -/
theorem gradY_eq_of_hasGradientAt {f : E₁ → E₂ → ℝ} {x : E₁} {y g : E₂}
    (h : HasGradientAt (f x) g y) : gradY f x y = g :=
  h.differentiableAt.hasGradientAt.unique h
end GradY

section SwapGrad
@[simp] theorem gradX_swap_neg {E₁ E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (f : E₁ → E₂ → ℝ) (y : E₂) (x : E₁) : gradX (fun y' x' ↦ -f x' y') y x = -gradY f x y := by
  change (InnerProductSpace.toDual ℝ E₂).symm (fderiv ℝ (-(f x)) y) =
    -(InnerProductSpace.toDual ℝ E₂).symm (fderiv ℝ (f x) y)
  rw [fderiv_neg, map_neg]

@[simp] theorem gradY_swap_neg {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (f : E₁ → E₂ → ℝ) (y : E₂) (x : E₁) : gradY (fun y' x' ↦ -f x' y') y x = -gradX f x y := by
  change (InnerProductSpace.toDual ℝ E₁).symm (fderiv ℝ (-(fun x' ↦ f x' y)) x) =
    -(InnerProductSpace.toDual ℝ E₁).symm (fderiv ℝ (fun x' ↦ f x' y) x)
  rw [fderiv_neg, map_neg]
end SwapGrad

section JointGrad
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Joint gradient `(∇_x f(x, y), ∇_y f(x, y))` in `WithLp 2 (E₁ × E₂)`. -/
def jointGrad (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (gradX f x y, gradY f x y)
theorem jointGrad_def (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    jointGrad f x y = WithLp.toLp 2 (gradX f x y, gradY f x y) := rfl
@[simp, grind =] theorem jointGrad_fst (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    (jointGrad f x y).fst = gradX f x y := rfl
@[simp, grind =] theorem jointGrad_snd (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    (jointGrad f x y).snd = gradY f x y := rfl

/-- Euclidean `L²` norm `‖(∇_x f(x, y), ∇_y f(x, y))‖` of the joint gradient at `(x, y)`. -/
def jointGradNorm (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : ℝ := ‖jointGrad f x y‖
theorem jointGradNorm_def (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    jointGradNorm f x y = ‖jointGrad f x y‖ := rfl

/-- Pythagorean identity `jointGradNorm f x y ^ 2 = ‖gradX f x y‖ ^ 2 + ‖gradY f x y‖ ^ 2`. -/
theorem jointGradNorm_sq (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    jointGradNorm f x y ^ 2 = ‖gradX f x y‖ ^ 2 + ‖gradY f x y‖ ^ 2 := by
  rw [jointGradNorm_def, WithLp.prod_norm_sq_eq_of_L2, jointGrad_fst, jointGrad_snd]

/-- Square-root formula `jointGradNorm f x y = √(‖gradX f x y‖ ^ 2 + ‖gradY f x y‖ ^ 2)`. -/
theorem jointGradNorm_eq_sqrt (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    jointGradNorm f x y = Real.sqrt (‖gradX f x y‖ ^ 2 + ‖gradY f x y‖ ^ 2) := by
  rw [jointGradNorm_def, WithLp.prod_norm_eq_of_L2, jointGrad_fst, jointGrad_snd]

@[simp] theorem jointGradNorm_nonneg (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    0 ≤ jointGradNorm f x y := norm_nonneg _

@[simp, grind =] theorem jointGradNorm_eq_zero_iff {f : E₁ → E₂ → ℝ} {x : E₁} {y : E₂} :
    jointGradNorm f x y = 0 ↔ gradX f x y = 0 ∧ gradY f x y = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by simp [jointGradNorm_eq_sqrt, hx, hy]⟩
  have hsq := jointGradNorm_sq f x y; rw [h, sq, zero_mul] at hsq
  have hx2 := sq_nonneg ‖gradX f x y‖; have hy2 := sq_nonneg ‖gradY f x y‖
  exact ⟨norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith)),
    norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))⟩

/-- First-block norm bound `‖gradX f x y‖ ≤ jointGradNorm f x y`. -/
theorem norm_gradX_le_jointGradNorm (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    ‖gradX f x y‖ ≤ jointGradNorm f x y := WithLp.norm_fst_le E₁ (jointGrad f x y)
/-- Second-block norm bound `‖gradY f x y‖ ≤ jointGradNorm f x y`. -/
theorem norm_gradY_le_jointGradNorm (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    ‖gradY f x y‖ ≤ jointGradNorm f x y := WithLp.norm_snd_le E₁ (jointGrad f x y)

@[simp] theorem jointGradNorm_swap_neg (f : E₁ → E₂ → ℝ) (y : E₂) (x : E₁) :
    jointGradNorm (fun y' x' ↦ -f x' y') y x = jointGradNorm f x y := by
  rw [jointGradNorm_eq_sqrt, jointGradNorm_eq_sqrt, gradX_swap_neg, gradY_swap_neg,
    norm_neg, norm_neg, add_comm]
end JointGrad

section MinimaxEnvelopes
variable {E₁ E₂ : Type*}

/-- Primal maximization envelope `Φ(x) = sup_y f(x, y)`. -/
def primalMaxVal (f : E₁ → E₂ → ℝ) (x : E₁) : ℝ := sSup (Set.range (f x))
theorem primalMaxVal_def (f : E₁ → E₂ → ℝ) (x : E₁) :
    primalMaxVal f x = sSup (Set.range (f x)) := rfl
/-- Minimax value `inf_x sup_y f(x, y)`. -/
def minimaxVal (f : E₁ → E₂ → ℝ) : ℝ := sInf (Set.range (primalMaxVal f))
theorem minimaxVal_def (f : E₁ → E₂ → ℝ) : minimaxVal f = sInf (Set.range (primalMaxVal f)) := rfl
/-- Dual minimization envelope `Ψ(y) = inf_x f(x, y)`. -/
def dualMinVal (f : E₁ → E₂ → ℝ) (y : E₂) : ℝ := sInf (Set.range (fun x ↦ f x y))
theorem dualMinVal_def (f : E₁ → E₂ → ℝ) (y : E₂) :
    dualMinVal f y = sInf (Set.range (fun x ↦ f x y)) := rfl
/-- Maximin value `sup_y inf_x f(x, y)`. -/
def maximinVal (f : E₁ → E₂ → ℝ) : ℝ := sSup (Set.range (dualMinVal f))
theorem maximinVal_def (f : E₁ → E₂ → ℝ) : maximinVal f = sSup (Set.range (dualMinVal f)) := rfl
/-- Fiberwise maximizer set `argmax_y f(x, y)` for fixed `x`. -/
def argmaxSet (f : E₁ → E₂ → ℝ) (x : E₁) : Set E₂ := {y : E₂ | IsMaxOn (f x) Set.univ y}
theorem argmaxSet_def (f : E₁ → E₂ → ℝ) (x : E₁) :
    argmaxSet f x = {y : E₂ | IsMaxOn (f x) Set.univ y} := rfl
/-- Fiberwise minimizer set `argmin_x f(x, y)` for fixed `y`. -/
def argminSet (f : E₁ → E₂ → ℝ) (y : E₂) : Set E₁ :=
  {x : E₁ | IsMinOn (fun x' ↦ f x' y) Set.univ x}
theorem argminSet_def (f : E₁ → E₂ → ℝ) (y : E₂) :
    argminSet f y = {x : E₁ | IsMinOn (fun x' ↦ f x' y) Set.univ x} := rfl
/-- Global min-max saddle point `(xStar, yStar)`: `xStar ∈ argminSet f yStar` and
`yStar ∈ argmaxSet f xStar`. -/
def IsGlobalMinMax (f : E₁ → E₂ → ℝ) (xStar : E₁) (yStar : E₂) : Prop :=
  xStar ∈ argminSet f yStar ∧ yStar ∈ argmaxSet f xStar
theorem isGlobalMinMax_def (f : E₁ → E₂ → ℝ) (xStar : E₁) (yStar : E₂) :
    IsGlobalMinMax f xStar yStar = (xStar ∈ argminSet f yStar ∧ yStar ∈ argmaxSet f xStar) := rfl

@[simp, grind =] theorem mem_argmaxSet_iff {f : E₁ → E₂ → ℝ} {x : E₁} {y : E₂} :
    y ∈ argmaxSet f x ↔ ∀ y' : E₂, f x y' ≤ f x y := by simp [argmaxSet_def, IsMaxOn, IsMaxFilter]
@[simp, grind =] theorem mem_argminSet_iff {f : E₁ → E₂ → ℝ} {y : E₂} {x : E₁} :
    x ∈ argminSet f y ↔ ∀ x' : E₁, f x y ≤ f x' y := by simp [argminSet_def, IsMinOn, IsMinFilter]
@[simp, grind =] theorem isGlobalMinMax_iff {f : E₁ → E₂ → ℝ} {xStar : E₁} {yStar : E₂} :
    IsGlobalMinMax f xStar yStar ↔
      (∀ x : E₁, f xStar yStar ≤ f x yStar) ∧ ∀ y : E₂, f xStar y ≤ f xStar yStar := by
  rw [isGlobalMinMax_def, mem_argminSet_iff, mem_argmaxSet_iff]

/-- At any global maximizer `y ∈ argmaxSet f x`, `primalMaxVal f x = f x y`. -/
theorem primalMaxVal_eq_of_mem_argmaxSet {f : E₁ → E₂ → ℝ} {x : E₁} {y : E₂}
    (hy : y ∈ argmaxSet f x) : primalMaxVal f x = f x y :=
  IsGreatest.csSup_eq ⟨⟨y, rfl⟩, fun _ ⟨y', hy'⟩ ↦ hy' ▸ mem_argmaxSet_iff.1 hy y'⟩
/-- When `Set.range (f x)` is bounded above, `f x y ≤ primalMaxVal f x` for every `y`. -/
theorem le_primalMaxVal_of_bddAbove {f : E₁ → E₂ → ℝ} {x : E₁}
    (hbdd : BddAbove (Set.range (f x))) (y : E₂) : f x y ≤ primalMaxVal f x :=
  le_csSup hbdd ⟨y, rfl⟩
/-- At any global minimizer `x ∈ argminSet f y`, `dualMinVal f y = f x y`. -/
theorem dualMinVal_eq_of_mem_argminSet {f : E₁ → E₂ → ℝ} {x : E₁} {y : E₂}
    (hx : x ∈ argminSet f y) : dualMinVal f y = f x y :=
  IsLeast.csInf_eq ⟨⟨x, rfl⟩, fun _ ⟨x', hx'⟩ ↦ hx' ▸ mem_argminSet_iff.1 hx x'⟩
/-- When `Set.range (fun x ↦ f x y)` is bounded below, `dualMinVal f y ≤ f x y` for every `x`. -/
theorem dualMinVal_le_of_bddBelow {f : E₁ → E₂ → ℝ} {y : E₂}
    (hbdd : BddBelow (Set.range (fun x ↦ f x y))) (x : E₁) : dualMinVal f y ≤ f x y :=
  csInf_le hbdd ⟨x, rfl⟩

/-- Under `IsGlobalMinMax` and fiberwise upper boundedness, `primalMaxVal f` is bounded below. -/
theorem IsGlobalMinMax.bddBelow_primalMaxVal {f : E₁ → E₂ → ℝ} {xStar : E₁} {yStar : E₂}
    (h : IsGlobalMinMax f xStar yStar) (hbdd : ∀ x, BddAbove (Set.range (f x))) :
    BddBelow (Set.range (primalMaxVal f)) :=
  ⟨f xStar yStar, fun _ ⟨x, hx⟩ ↦
    hx ▸ ((isGlobalMinMax_iff.1 h).1 x).trans (le_primalMaxVal_of_bddAbove (hbdd x) yStar)⟩

/-- At a global min-max saddle point `(xStar, yStar)`, `minimaxVal f = f xStar yStar`. -/
theorem IsGlobalMinMax.minimaxVal_eq {f : E₁ → E₂ → ℝ} {xStar : E₁} {yStar : E₂}
    (h : IsGlobalMinMax f xStar yStar) (hbdd : ∀ x, BddAbove (Set.range (f x))) :
    minimaxVal f = f xStar yStar :=
  IsLeast.csInf_eq ⟨⟨xStar, primalMaxVal_eq_of_mem_argmaxSet h.2⟩, fun _ ⟨x, hx⟩ ↦
    hx ▸ ((isGlobalMinMax_iff.1 h).1 x).trans (le_primalMaxVal_of_bddAbove (hbdd x) yStar)⟩
/-- At a global min-max saddle point `(xStar, yStar)`, `minimaxVal f = primalMaxVal f xStar`. -/
theorem IsGlobalMinMax.minimaxVal_eq_primalMaxVal {f : E₁ → E₂ → ℝ} {xStar : E₁} {yStar : E₂}
    (h : IsGlobalMinMax f xStar yStar) (hbdd : ∀ x, BddAbove (Set.range (f x))) :
    minimaxVal f = primalMaxVal f xStar :=
  (h.minimaxVal_eq hbdd).trans (primalMaxVal_eq_of_mem_argmaxSet h.2).symm
/-- Under `IsGlobalMinMax` and fiberwise lower boundedness, `dualMinVal f` is bounded above. -/
theorem IsGlobalMinMax.bddAbove_dualMinVal {f : E₁ → E₂ → ℝ} {xStar : E₁} {yStar : E₂}
    (h : IsGlobalMinMax f xStar yStar) (hbdd : ∀ y, BddBelow (Set.range (fun x ↦ f x y))) :
    BddAbove (Set.range (dualMinVal f)) :=
  ⟨f xStar yStar, fun _ ⟨y, hy⟩ ↦
    hy ▸ (dualMinVal_le_of_bddBelow (hbdd y) xStar).trans ((isGlobalMinMax_iff.1 h).2 y)⟩
/-- At a global min-max saddle point `(xStar, yStar)`, `maximinVal f = f xStar yStar`. -/
theorem IsGlobalMinMax.maximinVal_eq {f : E₁ → E₂ → ℝ} {xStar : E₁} {yStar : E₂}
    (h : IsGlobalMinMax f xStar yStar) (hbdd : ∀ y, BddBelow (Set.range (fun x ↦ f x y))) :
    maximinVal f = f xStar yStar :=
  IsGreatest.csSup_eq ⟨⟨yStar, dualMinVal_eq_of_mem_argminSet h.1⟩, fun _ ⟨y, hy⟩ ↦
    hy ▸ (dualMinVal_le_of_bddBelow (hbdd y) xStar).trans ((isGlobalMinMax_iff.1 h).2 y)⟩
/-- At a global min-max saddle point `(xStar, yStar)`, `maximinVal f = dualMinVal f yStar`. -/
theorem IsGlobalMinMax.maximinVal_eq_dualMinVal {f : E₁ → E₂ → ℝ} {xStar : E₁} {yStar : E₂}
    (h : IsGlobalMinMax f xStar yStar) (hbdd : ∀ y, BddBelow (Set.range (fun x ↦ f x y))) :
    maximinVal f = dualMinVal f yStar :=
  (h.maximinVal_eq hbdd).trans (dualMinVal_eq_of_mem_argminSet h.1).symm

/-- Weak minimax comparison from pointwise lower bounds `dualMinVal f y ≤ f x y`. -/
theorem dualMinVal_le_minimaxVal_of_forall_le {f : E₁ → E₂ → ℝ} {y : E₂}
    (hbdd : ∀ x, BddAbove (Set.range (f x))) (hlow : ∀ x, dualMinVal f y ≤ f x y) :
    dualMinVal f y ≤ minimaxVal f := by
  by_cases hE₁ : Nonempty E₁
  · exact le_csInf (Set.range_nonempty (primalMaxVal f)) fun _ ⟨x, hx⟩ ↦
      hx ▸ (hlow x).trans (le_primalMaxVal_of_bddAbove (hbdd x) y)
  · have hEmpty : IsEmpty E₁ := not_nonempty_iff.1 hE₁
    rw [dualMinVal_def, minimaxVal_def, Set.range_eq_empty, Set.range_eq_empty]

/-- Weak minimax comparison `inf_x f(x, y) ≤ inf_x sup_{y'} f(x, y')`. -/
theorem dualMinVal_le_minimaxVal {f : E₁ → E₂ → ℝ} {y : E₂}
    (hbdd_up : ∀ x, BddAbove (Set.range (f x)))
    (hbdd_low : BddBelow (Set.range (fun x ↦ f x y))) :
    dualMinVal f y ≤ minimaxVal f :=
  dualMinVal_le_minimaxVal_of_forall_le hbdd_up (dualMinVal_le_of_bddBelow hbdd_low)
end MinimaxEnvelopes

/-! ### 2. Standing Assumptions and Joint Calculus -/

section NonemptyArgmax
variable {E₁ E₂ : Type*}

/-- Standing fiberwise maximizer existence assumption (`\label{assump:max}`): for every `x : E₁`,
`argmaxSet f x` is nonempty. -/
def HasNonemptyArgmax (f : E₁ → E₂ → ℝ) : Prop := ∀ x : E₁, (argmaxSet f x).Nonempty
theorem hasNonemptyArgmax_def (f : E₁ → E₂ → ℝ) :
    HasNonemptyArgmax f = ∀ x : E₁, (argmaxSet f x).Nonempty := rfl
@[simp, grind =] theorem hasNonemptyArgmax_iff {f : E₁ → E₂ → ℝ} :
    HasNonemptyArgmax f ↔ ∀ x : E₁, (argmaxSet f x).Nonempty := Iff.rfl
/-- Under `HasNonemptyArgmax f`, every maximization fiber `Set.range (f x)` is bounded above. -/
theorem HasNonemptyArgmax.bddAbove {f : E₁ → E₂ → ℝ} (h : HasNonemptyArgmax f) (x : E₁) :
    BddAbove (Set.range (f x)) :=
  let ⟨yStar, hyStar⟩ := h x
  ⟨f x yStar, fun _ ⟨y, hy⟩ ↦ hy ▸ mem_argmaxSet_iff.1 hyStar y⟩
end NonemptyArgmax

section BlockLipschitzGrad
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Standing blockwise Lipschitz-gradient assumption (`\label{assump:Lipschitz_cont}`): positive
constants `Lx, Ly, Lxy > 0`, global partial differentiability in each block, and block-Lipschitz
estimates on `gradX f` and `gradY f`. -/
def HasBlockLipschitzGrad (Lx Ly Lxy : ℝ) (f : E₁ → E₂ → ℝ) : Prop :=
  0 < Lx ∧ 0 < Ly ∧ 0 < Lxy ∧
    (∀ x y, DifferentiableAt ℝ (fun x' ↦ f x' y) x ∧ DifferentiableAt ℝ (f x) y) ∧
    (∀ x₁ x₂ y₁ y₂, ‖gradX f x₁ y₁ - gradX f x₂ y₂‖ ≤ Lx * ‖x₁ - x₂‖ + Lxy * ‖y₁ - y₂‖) ∧
    ∀ x₁ x₂ y₁ y₂, ‖gradY f x₁ y₁ - gradY f x₂ y₂‖ ≤ Lxy * ‖x₁ - x₂‖ + Ly * ‖y₁ - y₂‖
theorem hasBlockLipschitzGrad_def (Lx Ly Lxy : ℝ) (f : E₁ → E₂ → ℝ) :
    HasBlockLipschitzGrad Lx Ly Lxy f =
      (0 < Lx ∧ 0 < Ly ∧ 0 < Lxy ∧
        (∀ x y, DifferentiableAt ℝ (fun x' ↦ f x' y) x ∧ DifferentiableAt ℝ (f x) y) ∧
        (∀ x₁ x₂ y₁ y₂, ‖gradX f x₁ y₁ - gradX f x₂ y₂‖ ≤ Lx * ‖x₁ - x₂‖ + Lxy * ‖y₁ - y₂‖) ∧
        ∀ x₁ x₂ y₁ y₂, ‖gradY f x₁ y₁ - gradY f x₂ y₂‖ ≤ Lxy * ‖x₁ - x₂‖ + Ly * ‖y₁ - y₂‖) := rfl
@[simp, grind =] theorem hasBlockLipschitzGrad_iff {Lx Ly Lxy : ℝ} {f : E₁ → E₂ → ℝ} :
    HasBlockLipschitzGrad Lx Ly Lxy f ↔
      0 < Lx ∧ 0 < Ly ∧ 0 < Lxy ∧
        (∀ x y, DifferentiableAt ℝ (fun x' ↦ f x' y) x ∧ DifferentiableAt ℝ (f x) y) ∧
        (∀ x₁ x₂ y₁ y₂, ‖gradX f x₁ y₁ - gradX f x₂ y₂‖ ≤ Lx * ‖x₁ - x₂‖ + Lxy * ‖y₁ - y₂‖) ∧
        ∀ x₁ x₂ y₁ y₂, ‖gradY f x₁ y₁ - gradY f x₂ y₂‖ ≤ Lxy * ‖x₁ - x₂‖ + Ly * ‖y₁ - y₂‖ :=
  Iff.rfl

namespace HasBlockLipschitzGrad
variable {Lx Ly Lxy : ℝ} {f : E₁ → E₂ → ℝ}

/-- Positivity `0 < Lx` of the primal diagonal gradient Lipschitz constant. -/
theorem lx_pos (h : HasBlockLipschitzGrad Lx Ly Lxy f) : 0 < Lx := h.1
/-- Positivity `0 < Ly` of the dual diagonal gradient Lipschitz constant. -/
theorem ly_pos (h : HasBlockLipschitzGrad Lx Ly Lxy f) : 0 < Ly := h.2.1
/-- Positivity `0 < Lxy` of the cross-block gradient Lipschitz constant. -/
theorem lxy_pos (h : HasBlockLipschitzGrad Lx Ly Lxy f) : 0 < Lxy := h.2.2.1
/-- Partial differentiability of `x' ↦ f x' y` at `x`. -/
theorem differentiableAt_x (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x : E₁) (y : E₂) :
    DifferentiableAt ℝ (fun x' ↦ f x' y) x := (h.2.2.2.1 x y).1
/-- Partial differentiability of `f x` at `y`. -/
theorem differentiableAt_y (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x : E₁) (y : E₂) :
    DifferentiableAt ℝ (f x) y := (h.2.2.2.1 x y).2
/-- Block-Lipschitz bound on the primal partial gradient `gradX f`. -/
theorem lipschitz_gradX (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x₁ x₂ : E₁) (y₁ y₂ : E₂) :
    ‖gradX f x₁ y₁ - gradX f x₂ y₂‖ ≤ Lx * ‖x₁ - x₂‖ + Lxy * ‖y₁ - y₂‖ := h.2.2.2.2.1 x₁ x₂ y₁ y₂
/-- Block-Lipschitz bound on the dual partial gradient `gradY f`. -/
theorem lipschitz_gradY (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x₁ x₂ : E₁) (y₁ y₂ : E₂) :
    ‖gradY f x₁ y₁ - gradY f x₂ y₂‖ ≤ Lxy * ‖x₁ - x₂‖ + Ly * ‖y₁ - y₂‖ := h.2.2.2.2.2 x₁ x₂ y₁ y₂
/-- Partial gradient predicate `HasGradientAt` in `x` with gradient `gradX f x y`. -/
theorem hasGradientAt_x (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x : E₁) (y : E₂) :
    HasGradientAt (fun x' ↦ f x' y) (gradX f x y) x := (h.differentiableAt_x x y).hasGradientAt
/-- Partial gradient predicate `HasGradientAt` in `y` with gradient `gradY f x y`. -/
theorem hasGradientAt_y (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x : E₁) (y : E₂) :
    HasGradientAt (f x) (gradY f x y) y := (h.differentiableAt_y x y).hasGradientAt
/-- Riesz partial Fréchet derivative `HasFDerivAt` in `x` represented by `gradX f x y`. -/
theorem hasFDerivAt_x (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x : E₁) (y : E₂) :
    HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gradX f x y)) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.1 (h.hasGradientAt_x x y)
/-- Riesz partial Fréchet derivative `HasFDerivAt` in `y` represented by `gradY f x y`. -/
theorem hasFDerivAt_y (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x : E₁) (y : E₂) :
    HasFDerivAt (f x) (innerSL ℝ (gradY f x y)) y :=
  hasGradientAt_iff_hasFDerivAt_innerSL.1 (h.hasGradientAt_y x y)
/-- Diagonal Lipschitz bound `‖gradX f x₁ y - gradX f x₂ y‖ ≤ Lx * ‖x₁ - x₂‖` for fixed `y`. -/
theorem norm_gradX_sub_le_left (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x₁ x₂ : E₁) (y : E₂) :
    ‖gradX f x₁ y - gradX f x₂ y‖ ≤ Lx * ‖x₁ - x₂‖ := by simpa using h.lipschitz_gradX x₁ x₂ y y
/-- Cross-Lipschitz bound `‖gradX f x y₁ - gradX f x y₂‖ ≤ Lxy * ‖y₁ - y₂‖` for fixed `x`. -/
theorem norm_gradX_sub_le_right (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x : E₁) (y₁ y₂ : E₂) :
    ‖gradX f x y₁ - gradX f x y₂‖ ≤ Lxy * ‖y₁ - y₂‖ := by simpa using h.lipschitz_gradX x x y₁ y₂
/-- Cross-Lipschitz bound `‖gradY f x₁ y - gradY f x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖` for fixed `y`. -/
theorem norm_gradY_sub_le_left (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x₁ x₂ : E₁) (y : E₂) :
    ‖gradY f x₁ y - gradY f x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖ := by simpa using h.lipschitz_gradY x₁ x₂ y y
/-- Diagonal Lipschitz bound `‖gradY f x y₁ - gradY f x y₂‖ ≤ Ly * ‖y₁ - y₂‖` for fixed `x`. -/
theorem norm_gradY_sub_le_right (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x : E₁) (y₁ y₂ : E₂) :
    ‖gradY f x y₁ - gradY f x y₂‖ ≤ Ly * ‖y₁ - y₂‖ := by simpa using h.lipschitz_gradY x x y₁ y₂
/-- For every fixed `y`, `x ↦ f x y` is `Lx`-smooth with gradient `x ↦ gradX f x y`. -/
theorem hasLipschitzGrad_x (h : HasBlockLipschitzGrad Lx Ly Lxy f) (y : E₂) :
    TauCeti.HasLipschitzGrad Lx (fun x ↦ f x y) (fun x ↦ gradX f x y) :=
  ⟨h.lx_pos.le, fun x ↦ h.hasFDerivAt_x x y, fun x₁ x₂ ↦ h.norm_gradX_sub_le_left x₁ x₂ y⟩
/-- For every fixed `x`, `f x` is `Ly`-smooth with gradient `gradY f x`. -/
theorem hasLipschitzGrad_y (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x : E₁) :
    TauCeti.HasLipschitzGrad Ly (f x) (gradY f x) :=
  ⟨h.ly_pos.le, fun y ↦ h.hasFDerivAt_y x y, fun y₁ y₂ ↦ h.norm_gradY_sub_le_right x y₁ y₂⟩

/-- **Joint `WithLp 2` Fréchet differentiability** of `z ↦ f z.1 z.2` under blockwise Lipschitz
partial gradients, with derivative `innerSL ℝ (jointGrad f x y)` at `toLp 2 (x, y)`. -/
theorem hasFDerivAt_withLp (h : HasBlockLipschitzGrad Lx Ly Lxy f) (x : E₁) (y : E₂) :
    HasFDerivAt (fun z : WithLp 2 (E₁ × E₂) ↦ f (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (innerSL ℝ (jointGrad f x y)) (WithLp.toLp 2 (x, y)) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  set z₀ : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (x, y)
  set C : ℝ := Lx / 2 + Lxy + Ly / 2
  have hLx := h.lx_pos; have hLy := h.ly_pos; have hLxy := h.lxy_pos
  have hCpos : 0 < C := by dsimp [C]; positivity
  filter_upwards [Metric.ball_mem_nhds z₀ (div_pos hε hCpos)] with z hz
  set x' : E₁ := (WithLp.ofLp z).1; set y' : E₂ := (WithLp.ofLp z).2
  have hzdist : ‖z - z₀‖ < ε / C := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hdx : ‖x' - x‖ ≤ ‖z - z₀‖ := WithLp.norm_fst_le E₁ (z - z₀)
  have hdy : ‖y' - y‖ ≤ ‖z - z₀‖ := WithLp.norm_snd_le E₁ (z - z₀)
  let r₁ : ℝ := f x' y' - f x y' - ⟪gradX f x y', x' - x⟫_ℝ
  let r₂ : ℝ := ⟪gradX f x y' - gradX f x y, x' - x⟫_ℝ
  let r₃ : ℝ := f x y' - f x y - ⟪gradY f x y, y' - y⟫_ℝ
  have hqx : |r₁| ≤ Lx / 2 * ‖x' - x‖ ^ 2 := (h.hasLipschitzGrad_x y').abs_sub_sub_inner_le x x'
  have hqy : |r₃| ≤ Ly / 2 * ‖y' - y‖ ^ 2 := (h.hasLipschitzGrad_y x).abs_sub_sub_inner_le y y'
  have hcross : |r₂| ≤ Lxy * ‖y' - y‖ * ‖x' - x‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (h.norm_gradX_sub_le_right x y' y) (norm_nonneg _))
  have hsplit : f x' y' - f x y - (innerSL ℝ (jointGrad f x y)) (z - z₀) = r₁ + r₂ + r₃ := by
    simp only [innerSL_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
      jointGrad_fst, jointGrad_snd, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
      WithLp.toLp_snd, z₀, x', y', r₁, r₂, r₃, inner_sub_left]; ring
  have habs : |f x' y' - f x y - (innerSL ℝ (jointGrad f x y)) (z - z₀)| ≤ C * ‖z - z₀‖ ^ 2 := by
    rw [hsplit]
    have hdx2 : ‖x' - x‖ ^ 2 ≤ ‖z - z₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdx 2
    have hdy2 : ‖y' - y‖ ^ 2 ≤ ‖z - z₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdy 2
    have hdxy : ‖y' - y‖ * ‖x' - x‖ ≤ ‖z - z₀‖ ^ 2 := by
      simpa only [sq] using mul_le_mul hdy hdx (norm_nonneg _) (norm_nonneg _)
    dsimp [C]; nlinarith [abs_add_le (r₁ + r₂) r₃, abs_add_le r₁ r₂]
  rw [Real.norm_eq_abs]
  exact habs.trans <| by
    calc C * ‖z - z₀‖ ^ 2 = (C * ‖z - z₀‖) * ‖z - z₀‖ := by ring
      _ ≤ ε * ‖z - z₀‖ :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀' hCpos).1 hzdist.le) (norm_nonneg _)

/-- Joint continuity of `Function.uncurry f` on `E₁ × E₂`. -/
theorem continuous_uncurry (h : HasBlockLipschitzGrad Lx Ly Lxy f) :
    Continuous (Function.uncurry f) :=
  (continuous_iff_continuousAt.2 fun z : WithLp 2 (E₁ × E₂) ↦
    (h.hasFDerivAt_withLp (WithLp.ofLp z).1 (WithLp.ofLp z).2).continuousAt).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.continuous

/-- Joint continuity of `Function.uncurry (gradX f)` on `E₁ × E₂`. -/
theorem continuous_gradX (h : HasBlockLipschitzGrad Lx Ly Lxy f) :
    Continuous (Function.uncurry (gradX f)) := by
  have hLx := h.lx_pos; have hLxy := h.lxy_pos
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Lx + Lxy)) fun p q ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact (h.lipschitz_gradX p.1 q.1 p.2 q.2).trans (by
    nlinarith [le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖, le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖])

/-- Joint continuity of `Function.uncurry (gradY f)` on `E₁ × E₂`. -/
theorem continuous_gradY (h : HasBlockLipschitzGrad Lx Ly Lxy f) :
    Continuous (Function.uncurry (gradY f)) := by
  have hLy := h.ly_pos; have hLxy := h.lxy_pos
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Lxy + Ly)) fun p q ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact (h.lipschitz_gradY p.1 q.1 p.2 q.2).trans (by
    nlinarith [le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖, le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖])

/-- Joint continuity of `Function.uncurry (jointGradNorm f)` on `E₁ × E₂`. -/
theorem continuous_jointGradNorm (h : HasBlockLipschitzGrad Lx Ly Lxy f) :
    Continuous (Function.uncurry (jointGradNorm f)) := by
  rw [show Function.uncurry (jointGradNorm f) = fun p : E₁ × E₂ ↦ Real.sqrt
      (‖Function.uncurry (gradX f) p‖ ^ 2 + ‖Function.uncurry (gradY f) p‖ ^ 2) from
    funext fun p ↦ jointGradNorm_eq_sqrt f p.1 p.2]
  exact ((h.continuous_gradX.norm.pow 2).add (h.continuous_gradY.norm.pow 2)).sqrt

/-- Chain rule along differentiable paths `x : ℝ → E₁` and `y : ℝ → E₂`. -/
theorem hasDerivAt_comp (h : HasBlockLipschitzGrad Lx Ly Lxy f)
    {x : ℝ → E₁} {y : ℝ → E₂} {x' : E₁} {y' : E₂} {t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ f (x s) (y s))
      (⟪gradX f (x t) (y t), x'⟫_ℝ + ⟪gradY f (x t) (y t), y'⟫_ℝ) t := by
  have hpath : HasDerivAt (fun s ↦ WithLp.toLp 2 (x s, y s)) (WithLp.toLp 2 (x', y')) t :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hy)
  simpa [Function.comp_def] using (h.hasFDerivAt_withLp (x t) (y t)).comp_hasDerivAt t hpath

/-- Symmetry of `HasBlockLipschitzGrad` under swapping the two players and negating `f`. -/
theorem swap_neg (h : HasBlockLipschitzGrad Lx Ly Lxy f) :
    HasBlockLipschitzGrad Ly Lx Lxy (fun y x ↦ -f x y) := by
  refine ⟨h.ly_pos, h.lx_pos, h.lxy_pos, fun y x ↦ ⟨(h.differentiableAt_y x y).neg,
    (h.differentiableAt_x x y).neg⟩, fun y₁ y₂ x₁ x₂ ↦ ?_, fun y₁ y₂ x₁ x₂ ↦ ?_⟩
  · rw [gradX_swap_neg, gradX_swap_neg, neg_sub_neg, norm_sub_rev]
    linarith [h.lipschitz_gradY x₁ x₂ y₁ y₂]
  · rw [gradY_swap_neg, gradY_swap_neg, neg_sub_neg, norm_sub_rev]
    linarith [h.lipschitz_gradX x₁ x₂ y₁ y₂]

/-- First-order Fermat stationarity at a fiberwise maximizer `yStar ∈ argmaxSet f x`. -/
theorem gradY_eq_zero_of_mem_argmaxSet (h : HasBlockLipschitzGrad Lx Ly Lxy f)
    {x : E₁} {yStar : E₂} (hy : yStar ∈ argmaxSet f x) : gradY f x yStar = 0 :=
  neg_eq_zero.1 ((h.hasLipschitzGrad_y x).neg.grad_eq_zero_of_isMin hy.neg)
/-- First-order Fermat stationarity at a fiberwise minimizer `xStar ∈ argminSet f y`. -/
theorem gradX_eq_zero_of_mem_argminSet (h : HasBlockLipschitzGrad Lx Ly Lxy f)
    {xStar : E₁} {y : E₂} (hx : xStar ∈ argminSet f y) : gradX f xStar y = 0 :=
  (h.hasLipschitzGrad_x y).grad_eq_zero_of_isMin hx
end HasBlockLipschitzGrad
end BlockLipschitzGrad

/-! ### 3. Two-Time-Scale GDAD Flow and Coupled Lyapunov Dissipation -/

section GDADFlow
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Continuous-time two-time-scale gradient descent-ascent vector field
`z ↦ (-α ∇_x f(z_1, z_2), β ∇_y f(z_1, z_2))` on `WithLp 2 (E₁ × E₂)` (`\label{alg:GDAD}`). -/
def gdadVectorField (f : E₁ → E₂ → ℝ) (α β : ℝ) (z : WithLp 2 (E₁ × E₂)) :
    WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (-α • gradX f (WithLp.ofLp z).1 (WithLp.ofLp z).2,
    β • gradY f (WithLp.ofLp z).1 (WithLp.ofLp z).2)
theorem gdadVectorField_def (f : E₁ → E₂ → ℝ) (α β : ℝ) (z : WithLp 2 (E₁ × E₂)) :
    gdadVectorField f α β z = WithLp.toLp 2 (-α • gradX f (WithLp.ofLp z).1 (WithLp.ofLp z).2,
      β • gradY f (WithLp.ofLp z).1 (WithLp.ofLp z).2) := rfl
@[simp, grind =] theorem gdadVectorField_fst (f : E₁ → E₂ → ℝ) (α β : ℝ) (z : WithLp 2 (E₁ × E₂)) :
    (gdadVectorField f α β z).fst = -α • gradX f z.fst z.snd := rfl
@[simp, grind =] theorem gdadVectorField_snd (f : E₁ → E₂ → ℝ) (α β : ℝ) (z : WithLp 2 (E₁ × E₂)) :
    (gdadVectorField f α β z).snd = β • gradY f z.fst z.snd := rfl

/-- For `α ≠ 0` and `β ≠ 0`, `gdadVectorField f α β z = 0 ↔ jointGradNorm f z.fst z.snd = 0`. -/
theorem gdadVectorField_eq_zero_iff {f : E₁ → E₂ → ℝ} {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (z : WithLp 2 (E₁ × E₂)) : gdadVectorField f α β z = 0 ↔ jointGradNorm f z.fst z.snd = 0 := by
  rw [jointGradNorm_eq_zero_iff]
  refine ⟨fun hz ↦ ?_, fun ⟨hx, hy⟩ ↦
    (WithLp.equiv 2 (E₁ × E₂)).injective (Prod.ext (by simp [hx]) (by simp [hy]))⟩
  have h1 : -(α • gradX f z.fst z.snd) = 0 := by simpa [neg_smul] using congr_arg WithLp.fst hz
  have h2 : β • gradY f z.fst z.snd = 0 := by simpa using congr_arg WithLp.snd hz
  exact ⟨(smul_eq_zero.1 (neg_eq_zero.1 h1)).resolve_left hα, (smul_eq_zero.1 h2).resolve_left hβ⟩

/-- Global Lipschitz continuity of `gdadVectorField f α β` on `WithLp 2 (E₁ × E₂)`. -/
theorem HasBlockLipschitzGrad.exists_lipschitzWith_gdadVectorField {Lx Ly Lxy : ℝ}
    {f : E₁ → E₂ → ℝ} (h : HasBlockLipschitzGrad Lx Ly Lxy f) (α β : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (gdadVectorField f α β) := by
  set C : ℝ := |α| * (Lx + Lxy) + |β| * (Lxy + Ly)
  have hLx := h.lx_pos; have hLy := h.ly_pos; have hLxy := h.lxy_pos
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨Real.toNNReal C, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [Real.coe_toNNReal C hC, dist_eq_norm, dist_eq_norm]
  have hdx : ‖z₁.fst - z₂.fst‖ ≤ ‖z₁ - z₂‖ := WithLp.norm_fst_le E₁ (z₁ - z₂)
  have hdy : ‖z₁.snd - z₂.snd‖ ≤ ‖z₁ - z₂‖ := WithLp.norm_snd_le E₁ (z₁ - z₂)
  have h1 : ‖(gdadVectorField f α β z₁ - gdadVectorField f α β z₂).fst‖ ≤
      |α| * (Lx + Lxy) * ‖z₁ - z₂‖ := by
    have heq : (gdadVectorField f α β z₁ - gdadVectorField f α β z₂).fst =
        (-α) • (gradX f z₁.fst z₁.snd - gradX f z₂.fst z₂.snd) := by simp [smul_sub]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((h.lipschitz_gradX z₁.fst z₂.fst z₁.snd z₂.snd).trans (by nlinarith)) (abs_nonneg α)
  have h2 : ‖(gdadVectorField f α β z₁ - gdadVectorField f α β z₂).snd‖ ≤
      |β| * (Lxy + Ly) * ‖z₁ - z₂‖ := by
    have heq : (gdadVectorField f α β z₁ - gdadVectorField f α β z₂).snd =
        β • (gradY f z₁.fst z₁.snd - gradY f z₂.fst z₂.snd) := by simp [smul_sub]
    rw [heq, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((h.lipschitz_gradY z₁.fst z₂.fst z₁.snd z₂.snd).trans (by nlinarith)) (abs_nonneg β)
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  rw [WithLp.prod_norm_sq_eq_of_L2]
  set u := ‖(gdadVectorField f α β z₁ - gdadVectorField f α β z₂).fst‖
  set v := ‖(gdadVectorField f α β z₁ - gdadVectorField f α β z₂).snd‖
  have hu : 0 ≤ u := norm_nonneg _; have hv : 0 ≤ v := norm_nonneg _
  have huv : u + v ≤ C * ‖z₁ - z₂‖ := by dsimp [C]; linarith
  calc u ^ 2 + v ^ 2 ≤ (u + v) ^ 2 := by nlinarith
    _ ≤ (C * ‖z₁ - z₂‖) ^ 2 := pow_le_pow_left₀ (by positivity) huv 2

/-- Global state trajectory `t ↦ (x(t), y(t))` in `WithLp 2 (E₁ × E₂)` of the two-time-scale GDAD
flow starting at `(x₀, y₀)` when `gdadVectorField f α β` is globally Lipschitz, and constant at
`(x₀, y₀)` otherwise. -/
def gdadState (f : E₁ → E₂ → ℝ) (α β : ℝ) (x₀ : E₁) (y₀ : E₂) (t : ℝ) : WithLp 2 (E₁ × E₂) :=
  @dite (WithLp 2 (E₁ × E₂)) (∃ K : ℝ≥0, LipschitzWith K (gdadVectorField f α β))
    (Classical.propDecidable _)
    (fun h ↦ TauCeti.flowOfLipschitz (gdadVectorField f α β) h.choose_spec t
      (WithLp.toLp 2 (x₀, y₀)))
    (fun _ ↦ WithLp.toLp 2 (x₀, y₀))
theorem gdadState_def (f : E₁ → E₂ → ℝ) (α β : ℝ) (x₀ : E₁) (y₀ : E₂) (t : ℝ) :
    gdadState f α β x₀ y₀ t =
      @dite (WithLp 2 (E₁ × E₂)) (∃ K : ℝ≥0, LipschitzWith K (gdadVectorField f α β))
        (Classical.propDecidable _)
        (fun h ↦ TauCeti.flowOfLipschitz (gdadVectorField f α β) h.choose_spec t
          (WithLp.toLp 2 (x₀, y₀)))
        (fun _ ↦ WithLp.toLp 2 (x₀, y₀)) := rfl
/-- Primal trajectory component `x(t)` of the two-time-scale GDAD flow from `(x₀, y₀)`. -/
def gdadX (f : E₁ → E₂ → ℝ) (α β : ℝ) (x₀ : E₁) (y₀ : E₂) (t : ℝ) : E₁ :=
  (WithLp.ofLp (gdadState f α β x₀ y₀ t)).1
theorem gdadX_def (f : E₁ → E₂ → ℝ) (α β : ℝ) (x₀ : E₁) (y₀ : E₂) (t : ℝ) :
    gdadX f α β x₀ y₀ t = (WithLp.ofLp (gdadState f α β x₀ y₀ t)).1 := rfl
/-- Dual trajectory component `y(t)` of the two-time-scale GDAD flow from `(x₀, y₀)`. -/
def gdadY (f : E₁ → E₂ → ℝ) (α β : ℝ) (x₀ : E₁) (y₀ : E₂) (t : ℝ) : E₂ :=
  (WithLp.ofLp (gdadState f α β x₀ y₀ t)).2
theorem gdadY_def (f : E₁ → E₂ → ℝ) (α β : ℝ) (x₀ : E₁) (y₀ : E₂) (t : ℝ) :
    gdadY f α β x₀ y₀ t = (WithLp.ofLp (gdadState f α β x₀ y₀ t)).2 := rfl

/-- Independence of `gdadState` from the chosen Lipschitz constant `K`. -/
theorem gdadState_eq_flowOfLipschitz {f : E₁ → E₂ → ℝ} {α β : ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K (gdadVectorField f α β)) (x₀ : E₁) (y₀ : E₂) (t : ℝ) :
    gdadState f α β x₀ y₀ t =
      TauCeti.flowOfLipschitz (gdadVectorField f α β) hv t (WithLp.toLp 2 (x₀, y₀)) := by
  have hex : ∃ K' : ℝ≥0, LipschitzWith K' (gdadVectorField f α β) := ⟨K, hv⟩
  rw [gdadState_def, dite_eq_left hex, TauCeti.flowOfLipschitz_congr hex.choose_spec hv]

@[simp, grind =] theorem gdadState_zero (f : E₁ → E₂ → ℝ) (α β : ℝ) (x₀ : E₁) (y₀ : E₂) :
    gdadState f α β x₀ y₀ 0 = WithLp.toLp 2 (x₀, y₀) := by
  by_cases hex : ∃ K : ℝ≥0, LipschitzWith K (gdadVectorField f α β)
  · rw [gdadState_def, dite_eq_left hex]; simp
  · rw [gdadState_def, dite_eq_right hex]
@[simp, grind =] theorem gdadX_zero (f : E₁ → E₂ → ℝ) (α β : ℝ) (x₀ : E₁) (y₀ : E₂) :
    gdadX f α β x₀ y₀ 0 = x₀ := by simp [gdadX_def]
@[simp, grind =] theorem gdadY_zero (f : E₁ → E₂ → ℝ) (α β : ℝ) (x₀ : E₁) (y₀ : E₂) :
    gdadY f α β x₀ y₀ 0 = y₀ := by simp [gdadY_def]

/-- Predicate that `(x, y)` solves the continuous-time two-time-scale GDAD system
`x'(t) = -α ∇_x f(x(t), y(t))`, `y'(t) = β ∇_y f(x(t), y(t))` on all of `ℝ` (`\label{alg:GDAD}`). -/
def IsGDADTrajectory (f : E₁ → E₂ → ℝ) (α β : ℝ) (x : ℝ → E₁) (y : ℝ → E₂) : Prop :=
  ∀ t : ℝ, HasDerivAt x (-α • gradX f (x t) (y t)) t ∧ HasDerivAt y (β • gradY f (x t) (y t)) t
theorem isGDADTrajectory_def (f : E₁ → E₂ → ℝ) (α β : ℝ) (x : ℝ → E₁) (y : ℝ → E₂) :
    IsGDADTrajectory f α β x y = ∀ t : ℝ,
      HasDerivAt x (-α • gradX f (x t) (y t)) t ∧ HasDerivAt y (β • gradY f (x t) (y t)) t := rfl
@[simp, grind =] theorem isGDADTrajectory_iff {f : E₁ → E₂ → ℝ} {α β : ℝ} {x : ℝ → E₁}
    {y : ℝ → E₂} : IsGDADTrajectory f α β x y ↔ ∀ t : ℝ,
      HasDerivAt x (-α • gradX f (x t) (y t)) t ∧ HasDerivAt y (β • gradY f (x t) (y t)) t :=
  Iff.rfl

/-- Pointwise primal descent time derivative `x'(t) = -α • gradX f (x t) (y t)` along GDAD. -/
theorem IsGDADTrajectory.hasDerivAt_x {f : E₁ → E₂ → ℝ} {α β : ℝ} {x : ℝ → E₁} {y : ℝ → E₂}
    (h : IsGDADTrajectory f α β x y) (t : ℝ) : HasDerivAt x (-α • gradX f (x t) (y t)) t := (h t).1
/-- Pointwise dual ascent time derivative `y'(t) = β • gradY f (x t) (y t)` along GDAD. -/
theorem IsGDADTrajectory.hasDerivAt_y {f : E₁ → E₂ → ℝ} {α β : ℝ} {x : ℝ → E₁} {y : ℝ → E₂}
    (h : IsGDADTrajectory f α β x y) (t : ℝ) : HasDerivAt y (β • gradY f (x t) (y t)) t := (h t).2
/-- Global continuity of the primal trajectory `x` along any GDAD trajectory. -/
theorem IsGDADTrajectory.continuous_x {f : E₁ → E₂ → ℝ} {α β : ℝ} {x : ℝ → E₁} {y : ℝ → E₂}
    (h : IsGDADTrajectory f α β x y) : Continuous x :=
  continuous_iff_continuousAt.2 fun t ↦ (h.hasDerivAt_x t).continuousAt
/-- Global continuity of the dual trajectory `y` along any GDAD trajectory. -/
theorem IsGDADTrajectory.continuous_y {f : E₁ → E₂ → ℝ} {α β : ℝ} {x : ℝ → E₁} {y : ℝ → E₂}
    (h : IsGDADTrajectory f α β x y) : Continuous y :=
  continuous_iff_continuousAt.2 fun t ↦ (h.hasDerivAt_y t).continuousAt
/-- Player-swap duality for GDAD trajectories. -/
theorem IsGDADTrajectory.swap_neg {f : E₁ → E₂ → ℝ} {α β : ℝ} {x : ℝ → E₁} {y : ℝ → E₂}
    (h : IsGDADTrajectory f α β x y) :
    IsGDADTrajectory (fun y' x' ↦ -f x' y') β α y x := fun t ↦
  ⟨by simpa [gradX_swap_neg, smul_neg, neg_smul, neg_neg] using h.hasDerivAt_y t,
    by simpa [gradY_swap_neg, smul_neg, neg_smul] using h.hasDerivAt_x t⟩

/-- Under `HasBlockLipschitzGrad`, `(gdadX f α β x₀ y₀, gdadY f α β x₀ y₀)` is a global GDAD
trajectory starting from `(x₀, y₀)`. -/
theorem HasBlockLipschitzGrad.isGDADTrajectory_gdad {Lx Ly Lxy : ℝ} {f : E₁ → E₂ → ℝ}
    (h : HasBlockLipschitzGrad Lx Ly Lxy f) (α β : ℝ) (x₀ : E₁) (y₀ : E₂) :
    IsGDADTrajectory f α β (gdadX f α β x₀ y₀) (gdadY f α β x₀ y₀) := by
  obtain ⟨K, hv⟩ := h.exists_lipschitzWith_gdadVectorField α β
  have hstate : gdadState f α β x₀ y₀ =
      fun t ↦ TauCeti.flowOfLipschitz (gdadVectorField f α β) hv t (WithLp.toLp 2 (x₀, y₀)) :=
    funext (gdadState_eq_flowOfLipschitz hv x₀ y₀)
  intro t
  have hd : HasDerivAt (gdadState f α β x₀ y₀)
      (gdadVectorField f α β (gdadState f α β x₀ y₀ t)) t := by
    rw [hstate]; exact TauCeti.hasDerivAt_flowOfLipschitz hv (WithLp.toLp 2 (x₀, y₀)) t
  exact ⟨((WithLp.fstL 2 ℝ E₁ E₂).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv
      (by simp [gdadX_def, gdadY_def, neg_smul]),
    ((WithLp.sndL 2 ℝ E₁ E₂).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv
      (by simp [gdadX_def, gdadY_def])⟩

/-- Global uniqueness of GDAD state trajectories under `HasBlockLipschitzGrad`. -/
theorem HasBlockLipschitzGrad.eq_gdadState_of_isGDADTrajectory {Lx Ly Lxy : ℝ} {f : E₁ → E₂ → ℝ}
    (h : HasBlockLipschitzGrad Lx Ly Lxy f) {α β : ℝ} {x : ℝ → E₁} {y : ℝ → E₂}
    (htraj : IsGDADTrajectory f α β x y) (t : ℝ) :
    WithLp.toLp 2 (x t, y t) = gdadState f α β (x 0) (y 0) t := by
  obtain ⟨K, hv⟩ := h.exists_lipschitzWith_gdadVectorField α β
  let γ : ℝ → WithLp 2 (E₁ × E₂) := fun s ↦ WithLp.toLp 2 (x s, y s)
  have hγ : ∀ s : ℝ, HasDerivAt γ (gdadVectorField f α β (γ s)) s := fun s ↦
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.hasFDerivAt.comp_hasDerivAt s
      ((htraj.hasDerivAt_x s).prodMk (htraj.hasDerivAt_y s))
  rw [gdadState_eq_flowOfLipschitz hv (x 0) (y 0) t]; exact TauCeti.eq_flowOfLipschitz hv hγ t

/-- Global uniqueness of both components `(x t, y t)` of any GDAD trajectory. -/
theorem HasBlockLipschitzGrad.eq_gdad_of_isGDADTrajectory {Lx Ly Lxy : ℝ} {f : E₁ → E₂ → ℝ}
    (h : HasBlockLipschitzGrad Lx Ly Lxy f) {α β : ℝ} {x : ℝ → E₁} {y : ℝ → E₂}
    (htraj : IsGDADTrajectory f α β x y) (t : ℝ) :
    x t = gdadX f α β (x 0) (y 0) t ∧ y t = gdadY f α β (x 0) (y 0) t := by
  have heq := h.eq_gdadState_of_isGDADTrajectory htraj t
  exact ⟨by simpa [gdadX_def] using congr_arg WithLp.fst heq,
    by simpa [gdadY_def] using congr_arg WithLp.snd heq⟩

/-- Time derivative of `s ↦ f (x s) (y s)` along a GDAD trajectory. -/
theorem HasBlockLipschitzGrad.hasDerivAt_eval_along_gdad {Lx Ly Lxy : ℝ} {f : E₁ → E₂ → ℝ}
    (h : HasBlockLipschitzGrad Lx Ly Lxy f) {α β : ℝ} {x : ℝ → E₁} {y : ℝ → E₂}
    (htraj : IsGDADTrajectory f α β x y) (t : ℝ) :
    HasDerivAt (fun s ↦ f (x s) (y s))
      (-α * ‖gradX f (x t) (y t)‖ ^ 2 + β * ‖gradY f (x t) (y t)‖ ^ 2) t := by
  refine (h.hasDerivAt_comp (htraj.hasDerivAt_x t) (htraj.hasDerivAt_y t)).congr_deriv ?_
  simp only [neg_smul, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, neg_mul]

/-- Rest-point non-vanishing along GDAD: if `jointGradNorm f (x 0) (y 0) ≠ 0`, then
`jointGradNorm f (x t) (y t) ≠ 0` at every time `t : ℝ`. -/
theorem HasBlockLipschitzGrad.jointGradNorm_ne_zero_of_isGDADTrajectory {Lx Ly Lxy : ℝ}
    {f : E₁ → E₂ → ℝ} (h : HasBlockLipschitzGrad Lx Ly Lxy f) {α β : ℝ}
    {x : ℝ → E₁} {y : ℝ → E₂} (htraj : IsGDADTrajectory f α β x y)
    (h0 : jointGradNorm f (x 0) (y 0) ≠ 0) (t : ℝ) : jointGradNorm f (x t) (y t) ≠ 0 := by
  intro ht0
  obtain ⟨K, hv⟩ := h.exists_lipschitzWith_gdadVectorField α β
  obtain ⟨hx0, hy0⟩ := jointGradNorm_eq_zero_iff.1 ht0
  have heq : TauCeti.flowOfLipschitz (gdadVectorField f α β) hv t (WithLp.toLp 2 (x 0, y 0)) =
      WithLp.toLp 2 (x t, y t) := by
    rw [← gdadState_eq_flowOfLipschitz hv, ← h.eq_gdadState_of_isGDADTrajectory htraj t]
  have hv0 : gdadVectorField f α β
      (TauCeti.flowOfLipschitz (gdadVectorField f α β) hv t (WithLp.toLp 2 (x 0, y 0))) = 0 := by
    rw [heq]; exact (WithLp.equiv 2 (E₁ × E₂)).injective (Prod.ext (by simp [hx0]) (by simp [hy0]))
  have hconst := TauCeti.flowOfLipschitz_eq_self_of_vectorField_flow_eq_zero hv hv0 t
  rw [heq] at hconst
  have hxt : x t = x 0 := congr_arg WithLp.fst hconst
  have hyt : y t = y 0 := congr_arg WithLp.snd hconst
  exact h0 (by simpa [hxt, hyt] using ht0)

/-- Compact-horizon strict positivity of the minimum joint gradient norm along GDAD. -/
theorem HasBlockLipschitzGrad.sInf_jointGradNorm_pos_of_isGDADTrajectory {Lx Ly Lxy : ℝ}
    {f : E₁ → E₂ → ℝ} (h : HasBlockLipschitzGrad Lx Ly Lxy f) {α β T : ℝ}
    {x : ℝ → E₁} {y : ℝ → E₂} (htraj : IsGDADTrajectory f α β x y)
    (h0 : jointGradNorm f (x 0) (y 0) ≠ 0) (hT : 0 ≤ T) :
    0 < sInf ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T) := by
  let g : ℝ → ℝ := fun t ↦ jointGradNorm f (x t) (y t)
  have hg_cont : Continuous g :=
    h.continuous_jointGradNorm.comp₂ htraj.continuous_x htraj.continuous_y
  obtain ⟨_, hmLeast⟩ := (isCompact_Icc.image hg_cont).exists_isLeast ((nonempty_Icc.2 hT).image g)
  rcases hmLeast.1 with ⟨tStar, _, rfl⟩; rw [hmLeast.csInf_eq]
  exact lt_of_le_of_ne (jointGradNorm_nonneg f (x tStar) (y tStar))
    (h.jointGradNorm_ne_zero_of_isGDADTrajectory htraj h0 tStar).symm
end GDADFlow

section CoupledLyapunov

/-- Coupled singular-perturbation Lyapunov function
`V(x, y) = V₁(x, y) + (γ * α / β) * V₂(x, y)` (`\label{def:Lyapunov_V}`). -/
def coupledLyapunov {E₁ E₂ : Type*} (V₁ V₂ : E₁ → E₂ → ℝ) (γ α β : ℝ) (x : E₁) (y : E₂) : ℝ :=
  V₁ x y + (γ * α / β) * V₂ x y
theorem coupledLyapunov_def {E₁ E₂ : Type*} (V₁ V₂ : E₁ → E₂ → ℝ) (γ α β : ℝ) :
    coupledLyapunov V₁ V₂ γ α β = fun x y ↦ V₁ x y + (γ * α / β) * V₂ x y := rfl
@[simp, grind =] theorem coupledLyapunov_apply {E₁ E₂ : Type*} (V₁ V₂ : E₁ → E₂ → ℝ) (γ α β : ℝ)
    (x : E₁) (y : E₂) : coupledLyapunov V₁ V₂ γ α β x y = V₁ x y + (γ * α / β) * V₂ x y := rfl

/-- Right-slope / Dini antitone dissipation integral bound on `[0, T]` (`0 ≤ T`). -/
theorem mul_integral_sq_le_of_eventually_sub_le {V g : ℝ → ℝ} {c T : ℝ}
    (hT : 0 ≤ T) (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hV_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ V t)
    (hdiss : ∀ t ∈ Set.Ico 0 T, ∀ ε > 0,
      ∀ᶠ s in 𝓝[>] t, V s - V t ≤ (-c * g t ^ 2 + ε) * (s - t)) :
    c * ∫ s in (0 : ℝ)..T, g s ^ 2 ≤ V 0 := by
  let h : ℝ → ℝ := fun s ↦ g (Set.projIcc 0 T hT s : ℝ) ^ 2
  have hh_cont : Continuous h :=
    (hg_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun s ↦ (Set.projIcc 0 T hT s).2)).pow 2
  let B : ℝ → ℝ := fun u ↦ V 0 - c * ∫ s in (0 : ℝ)..u, h s
  have hB_deriv : ∀ u : ℝ, HasDerivAt B (-c * h u) u := fun u ↦ by
    have hint : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, h s) (h u) u :=
      intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 u)
        (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
    simpa only [zero_sub, neg_mul] using (hint.const_mul c).const_sub (V 0)
  have hB_cont : ContinuousOn B (Set.Icc 0 T) :=
    fun u _ ↦ (hB_deriv u).continuousAt.continuousWithinAt
  have hB_right : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt B (-c * h t) (Set.Ici t) t :=
    fun t _ ↦ (hB_deriv t).hasDerivWithinAt
  have hslope : ∀ t ∈ Set.Ico 0 T, ∀ r : ℝ, -c * h t < r → ∃ᶠ s in 𝓝[>] t, slope V t s < r := by
    intro t ht r hr
    have hht : h t = g t ^ 2 := by simp [h, Set.projIcc_of_mem hT (Set.Ico_subset_Icc_self ht)]
    rw [hht] at hr; set ε : ℝ := (r - (-c * g t ^ 2)) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    refine (?_ : ∀ᶠ s in 𝓝[>] t, slope V t s < r).frequently
    filter_upwards [hdiss t ht ε hε, self_mem_nhdsWithin] with s hs hts
    have hpos : 0 < s - t := sub_pos.2 hts
    rw [slope_def_field]
    calc (V s - V t) / (s - t) ≤ (-c * g t ^ 2 + ε) * (s - t) / (s - t) :=
          div_le_div_of_nonneg_right hs hpos.le
      _ = -c * g t ^ 2 + ε := mul_div_cancel_right₀ _ hpos.ne'
      _ < r := by dsimp [ε]; linarith
  have hVT : V T ≤ B T := image_le_of_liminf_slope_right_le_deriv_boundary hV_cont
    (by simp [B]) hB_cont hB_right hslope ⟨hT, le_rfl⟩
  have hint_eq : ∫ s in (0 : ℝ)..T, h s = ∫ s in (0 : ℝ)..T, g s ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hT] at hs; simp [h, Set.projIcc_of_mem hT hs]
  dsimp [B] at hVT; rw [hint_eq] at hVT; linarith [hV_nonneg T ⟨hT, le_rfl⟩]

/-- Right-derivative (`HasDerivWithinAt` on `Ici t`) dissipation integral bound on `[0, T]`. -/
theorem mul_integral_sq_le_of_hasDerivWithinAt {V V' g : ℝ → ℝ} {c T : ℝ}
    (hT : 0 ≤ T) (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hV_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ V t)
    (hVd : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt V (V' t) (Set.Ici t) t)
    (hle : ∀ t ∈ Set.Ico 0 T, V' t ≤ -c * g t ^ 2) : c * ∫ s in (0 : ℝ)..T, g s ^ 2 ≤ V 0 := by
  refine mul_integral_sq_le_of_eventually_sub_le hT hV_cont hg_cont hV_nonneg fun t ht ε hε ↦ ?_
  have hd := (Asymptotics.isLittleO_iff.1 (hasDerivWithinAt_iff_isLittleO.1 (hVd t ht))) hε
  filter_upwards [nhdsWithin_mono t Set.Ioi_subset_Ici_self hd, self_mem_nhdsWithin] with s hs hts
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_pos.2 hts).le, smul_eq_mul] at hs
  nlinarith [(abs_le.1 hs).2, hle t ht, sub_pos.2 hts]

/-- Two-sided derivative (`HasDerivAt`) dissipation integral bound on `[0, T]`. -/
theorem mul_integral_sq_le_of_hasDerivAt {V V' g : ℝ → ℝ} {c T : ℝ}
    (hT : 0 ≤ T) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hV_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ V t) (hVd : ∀ t ∈ Set.Icc 0 T, HasDerivAt V (V' t) t)
    (hle : ∀ t ∈ Set.Ico 0 T, V' t ≤ -c * g t ^ 2) : c * ∫ s in (0 : ℝ)..T, g s ^ 2 ≤ V 0 :=
  mul_integral_sq_le_of_hasDerivWithinAt hT
    (fun t ht ↦ (hVd t ht).continuousAt.continuousWithinAt) hg_cont hV_nonneg
    (fun t ht ↦ (hVd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) hle

/-- Minimum-norm attainment and `O(T^{-1/2})` upper bound over `[0, T]` (`0 < T`, `0 < c`). -/
theorem exists_isLeast_Icc_and_le_sqrt_of_mul_integral_sq_le {g : ℝ → ℝ} {c T B : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) (hint : c * ∫ s in (0 : ℝ)..T, g s ^ 2 ≤ B) :
    ∃ tStar ∈ Set.Icc 0 T,
      IsLeast (g '' Set.Icc 0 T) (g tStar) ∧ g tStar ≤ Real.sqrt (B / (c * T)) := by
  obtain ⟨_, hLeast⟩ :=
    (isCompact_Icc.image_of_continuousOn hg_cont).exists_isLeast ((nonempty_Icc.2 hT.le).image g)
  rcases hLeast.1 with ⟨tStar, htStar, rfl⟩
  have hgt_nn : 0 ≤ g tStar := hg_nonneg tStar htStar
  have hmono : ∫ _s in (0 : ℝ)..T, g tStar ^ 2 ≤ ∫ s in (0 : ℝ)..T, g s ^ 2 :=
    intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
      ((hg_cont.pow 2).intervalIntegrable_of_Icc hT.le) fun s hs ↦
      pow_le_pow_left₀ hgt_nn (hLeast.2 ⟨s, hs, rfl⟩) 2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have hdiv : g tStar ^ 2 ≤ B / (c * T) := (le_div_iff₀ (mul_pos hc hT)).2 <| by
    calc g tStar ^ 2 * (c * T) = c * (T * g tStar ^ 2) := by ring
      _ ≤ c * ∫ s in (0 : ℝ)..T, g s ^ 2 := mul_le_mul_of_nonneg_left hmono hc.le
      _ ≤ B := hint
  exact ⟨tStar, htStar, hLeast, by simpa only [Real.sqrt_sq hgt_nn] using Real.sqrt_le_sqrt hdiv⟩

/-- Infimum bound `sInf (g '' Set.Icc 0 T) ≤ √(B / (c * T))` (`0 < T`, `0 < c`). -/
theorem sInf_image_Icc_le_sqrt_of_mul_integral_sq_le {g : ℝ → ℝ} {c T B : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) (hint : c * ∫ s in (0 : ℝ)..T, g s ^ 2 ≤ B) :
    sInf (g '' Set.Icc 0 T) ≤ Real.sqrt (B / (c * T)) := by
  obtain ⟨_, _, hLeast, hle⟩ :=
    exists_isLeast_Icc_and_le_sqrt_of_mul_integral_sq_le hT hc hg_cont hg_nonneg hint
  rwa [hLeast.csInf_eq]

/-- Guarded square-root subadditivity: `0 ≤ a + b → 0 ≤ b → √(a + b) ≤ √(max a 0) + √b`. -/
theorem sqrt_add_le_sqrt_max_zero_add_sqrt {a b : ℝ} (hab : 0 ≤ a + b) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt (max a 0) + Real.sqrt b := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Real.sq_sqrt hab, add_sq, Real.sq_sqrt (le_max_right a 0), Real.sq_sqrt hb]
  linarith [le_max_left a 0, mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (max a 0)))
    (Real.sqrt_nonneg b)]
end CoupledLyapunov

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witness
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Separable quadratic saddle `(x, y) ↦ ‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2` satisfies
`HasBlockLipschitzGrad 1 1 1`, `HasNonemptyArgmax`, and `IsGlobalMinMax` at `(0, 0)`. -/
theorem hasBlockLipschitzGrad_half_norm_sq_sub :
    HasBlockLipschitzGrad 1 1 1 (fun (x : E₁) (y : E₂) ↦ ‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2) ∧
    HasNonemptyArgmax (fun (x : E₁) (y : E₂) ↦ ‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2) ∧
    IsGlobalMinMax (fun (x : E₁) (y : E₂) ↦ ‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2) (0 : E₁) (0 : E₂) := by
  let f : E₁ → E₂ → ℝ := fun x y ↦ ‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2
  have hgx : ∀ (x : E₁) (y : E₂), HasGradientAt (fun x' ↦ f x' y) x x := fun x y ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.2
      ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).sub_const (‖y‖ ^ 2 / 2))
  have hgy : ∀ (x : E₁) (y : E₂), HasGradientAt (f x) (-y) y := fun x y ↦ by
    refine hasGradientAt_iff_hasFDerivAt_innerSL.2 ?_
    simpa [f, sub_eq_add_neg, add_comm] using
      (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt y).const_sub (‖x‖ ^ 2 / 2)
  have hgradX : ∀ x y, gradX f x y = x := fun x y ↦ gradX_eq_of_hasGradientAt (hgx x y)
  have hgradY : ∀ x y, gradY f x y = -y := fun x y ↦ gradY_eq_of_hasGradientAt (hgy x y)
  refine ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one, fun x y ↦ ⟨(hgx x y).differentiableAt,
    (hgy x y).differentiableAt⟩, fun x₁ x₂ y₁ y₂ ↦ ?_, fun x₁ x₂ y₁ y₂ ↦ ?_⟩,
    fun x ↦ ⟨0, mem_argmaxSet_iff.2 fun y ↦ ?_⟩, isGlobalMinMax_iff.2 ⟨fun x ↦ ?_, fun y ↦ ?_⟩⟩
  · rw [hgradX, hgradX]; linarith [norm_nonneg (y₁ - y₂)]
  · rw [hgradY, hgradY, neg_sub_neg, norm_sub_rev]; linarith [norm_nonneg (x₁ - x₂)]
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero]; linarith [sq_nonneg ‖y‖]
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero]; linarith [sq_nonneg ‖x‖]
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero]; linarith [sq_nonneg ‖y‖]
end Witness

end Papers.arxiv_2112_09579
end
