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

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Nonconvex–Strongly Concave Min-Max Dynamics and Sublinear Stationarity Convergence

Continuous-time convergence rate analysis of two-time-scale gradient descent-ascent dynamics (GDAD)
for nonconvex–strongly concave min-max problems on complete real inner product spaces, adapting
Subsection 3.3, Subsection 4.3, and Row 3 of Table 1 of Thinh T. Doan, *Convergence Rates of
Two-Time-Scale Gradient Descent-Ascent Dynamics for Solving Nonconvex Min-Max Problems*
(`arXiv:2112.09579v1`).

## Main declarations

* `Papers.arxiv_2112_09579.SatisfiesStronglyConcaveY` (`satisfiesStronglyConcaveY_def`,
  `satisfiesStronglyConcaveY_iff`, `satisfiesStronglyConcaveY_iff_tangent_le`,
  `sub_sub_inner_gradY_le`, `existsUnique_argmax`, `hasNonemptyArgmax`, `bddAbove`,
  `two_mul_sub_le_norm_gradY_sq`),
  `Papers.arxiv_2112_09579.not_bddBelow_uncurry_of_stronglyConcaveY`: fiberwise `μy`-strong
  concavity in `y`, tangent characterization, unique maximizers, PŁ dominance, and joint
  unboundedness below on nontrivial dual spaces.
* `Papers.arxiv_2112_09579.stronglyConcaveV1`, `Papers.arxiv_2112_09579.stronglyConcaveV2`,
  `Papers.arxiv_2112_09579.stronglyConcaveLyapunov` (`stronglyConcaveV2_nonneg`,
  `stronglyConcaveLyapunov_nonneg`): minimax-referenced Lyapunov potentials and unconditional
  global nonnegativity under `1 ≤ μy * γ * α * β`.
* `Papers.arxiv_2112_09579.hasDerivAt_stronglyConcaveV1` (`deriv_stronglyConcaveV1_le`),
  `Papers.arxiv_2112_09579.eventually_stronglyConcaveV2_sub_le`,
  `Papers.arxiv_2112_09579.deriv_stronglyConcaveV2_le_of_hasDerivAt`,
  `Papers.arxiv_2112_09579.deriv_stronglyConcaveV2_le_of_differentiableAt`,
  `Papers.arxiv_2112_09579.differentiableAt_stronglyConcaveV2_of_contDiff`,
  `Papers.arxiv_2112_09579.deriv_stronglyConcaveV2_le_of_contDiff`: slow-potential and
  `C¹`/`C²` `V₂` trajectory dissipation bounds.
* `Papers.arxiv_2112_09579.stronglyConcaveGamma`,
  `Papers.arxiv_2112_09579.stronglyConcaveAlpha`, `Papers.arxiv_2112_09579.stronglyConcaveBeta`,
  `Papers.arxiv_2112_09579.stronglyConcave_sInf_jointGradNorm_le_unconditional`,
  `Papers.arxiv_2112_09579.stronglyConcave_exists_isLeast_jointGradNorm_le`,
  `Papers.arxiv_2112_09579.stronglyConcave_sInf_jointGradNorm_le`
  (`stronglyConcave_sInf_jointGradNorm_le_of_le`,
  `stronglyConcave_sInf_jointGradNorm_le_of_minimaxVal_le`,
  `stronglyConcave_sInf_jointGradNorm_gdad_le`, `stronglyConcave_sInf_jointGradNorm_gdad_le_eps`):
  step sizes, unconditional and sharp `O(T^{-1/2})` rates, and `O(Lxy ^ 2 * ε ^ (-2))` horizon.
* `Papers.arxiv_2112_09579.exists_stronglyConcave_printed_thm3_false_fin_two`,
  `Papers.arxiv_2112_09579.exists_nonconvex_stronglyConcave_witness_fin_two`: 2D counterexample
  when `μy ^ 2 > 8 * Lxy ^ 2` and coupled 2D nonconvex–strongly concave witness.

## Source correspondence

* `\label{subsec:StronglyConcave}`, `\label{assump:stronglyconcave}`,
  `\label{assump:stronglyconcave:ineq}` (`strongly_concave.tex`): `SatisfiesStronglyConcaveY`,
  `satisfiesStronglyConcaveY_iff_tangent_le`, `SatisfiesStronglyConcaveY.sub_sub_inner_gradY_le`,
  `SatisfiesStronglyConcaveY.existsUnique_argmax`, `SatisfiesStronglyConcaveY.hasNonemptyArgmax`,
  `SatisfiesStronglyConcaveY.bddAbove`, `SatisfiesStronglyConcaveY.two_mul_sub_le_norm_gradY_sq`,
  `not_bddBelow_uncurry_of_stronglyConcaveY`.
* `\label{stronglyconcave:Lyapunov:V1}`, `\label{stronglyconcave:Lyapunov:V2}`,
  `\label{stronglyconcave:lem:V12_dot}`, `\label{stronglyconcave:lem:V12_dot:ineq1}`,
  `\label{stronglyconcave:lem:V12_dot:ineq2}` (`strongly_concave.tex`), and
  `\label{analysis:proof:stronglyconcave:lem:V12_dot}` (`analysis.tex`): `stronglyConcaveV1`,
  `stronglyConcaveV2`, `stronglyConcaveLyapunov`, `stronglyConcaveLyapunov_nonneg`,
  `hasDerivAt_stronglyConcaveV1`, `deriv_stronglyConcaveV1_le`,
  `eventually_stronglyConcaveV2_sub_le`, `deriv_stronglyConcaveV2_le_of_hasDerivAt`,
  `deriv_stronglyConcaveV2_le_of_differentiableAt`,
  `differentiableAt_stronglyConcaveV2_of_contDiff`, `deriv_stronglyConcaveV2_le_of_contDiff`.
* `\label{stronglyconcave:thm}`, `\label{stronglyconcave:thm:stepsize}`,
  `\label{stronglyconcave:thm:rate}`, `\label{stronglyconcave:thm:Eq1}` (`strongly_concave.tex`),
  and `\label{table:comparison}` Row 3 (`results.tex`): `stronglyConcaveGamma`,
  `stronglyConcaveAlpha`, `stronglyConcaveBeta`,
  `stronglyConcave_sInf_jointGradNorm_le_unconditional`,
  `stronglyConcave_exists_isLeast_jointGradNorm_le`, `stronglyConcave_sInf_jointGradNorm_le`,
  `stronglyConcave_sInf_jointGradNorm_le_of_le`,
  `stronglyConcave_sInf_jointGradNorm_le_of_minimaxVal_le`,
  `stronglyConcave_sInf_jointGradNorm_gdad_le`, `stronglyConcave_sInf_jointGradNorm_gdad_le_eps`,
  `exists_stronglyConcave_printed_thm3_false_fin_two`,
  `exists_nonconvex_stronglyConcave_witness_fin_two`.

## Formalization notes

* In `\label{stronglyconcave:Lyapunov:V1}` (`strongly_concave.tex`), `V₁(x, y)` is written against
  `\min_{(x, y)} f(x, y)`, whereas strong concavity in `y` forces `Function.uncurry f` to be
  unbounded below on every nontrivial dual space (`not_bddBelow_uncurry_of_stronglyConcaveY`).
  Referencing `stronglyConcaveV1` against `minimaxVal f` under
  `BddBelow (Set.range (primalMaxVal f))` keeps `stronglyConcaveLyapunov` globally nonnegative
  whenever `1 ≤ μy * γ * α * β` (`stronglyConcaveLyapunov_nonneg`), and guarding `stronglyConcaveV1`
  with `max · 0` under the square root covers initial states with `f(x₀, y₀) < minimaxVal f` while
  reducing to the printed expression whenever `minimaxVal f ≤ f(x₀, y₀)`.
* In `\label{analysis:proof:stronglyconcave:lem:V12_dot}` (`analysis.tex`), differentiating
  `∇_y f(x(t), y(t))` invokes second-order partial Hessians not guaranteed by
  `\label{assump:Lipschitz_cont}`. `eventually_stronglyConcaveV2_sub_le` proves the sharp right-hand
  slope bound directly from first-order block-Lipschitzness and strong concavity, avoiding any `C²`
  regularity assumption in the convergence rates.
* In `\label{stronglyconcave:thm}` (`strongly_concave.tex`, `\label{stronglyconcave:thm:rate}`),
  bounding `-(4 * Lxy ^ 2 * α / μy ^ 2) * ‖gradY f‖ ^ 2 ≤ -(α / 2) * ‖gradY f‖ ^ 2` requires
  `μy ^ 2 ≤ 8 * Lxy ^ 2`. We prove an unconditional `O(T^{-1/2})` bound for all `0 < μy, Lxy`
  (`stronglyConcave_sInf_jointGradNorm_le_unconditional`), prove the sharp constant under
  `μy ^ 2 ≤ 8 * Lxy ^ 2` (`stronglyConcave_sInf_jointGradNorm_le`), and refute the printed
  inequality when `μy ^ 2 > 8 * Lxy ^ 2` even with `0 < stronglyConcaveV1 f x₀ y₀`
  (`exists_stronglyConcave_printed_thm3_false_fin_two`).
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2112_09579

open Optimization

/-! ### 1. Fiberwise Strong Concavity, Tangent Characterization, and Joint Unboundedness -/

section StronglyConcaveDefs
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Fiberwise `μy`-strong concavity in the maximization variable (`\label{assump:stronglyconcave}`):
`0 < μy` and `StrongConcaveOn Set.univ μy (f x)` for every `x : E₁`. -/
def SatisfiesStronglyConcaveY (μy : ℝ) (f : E₁ → E₂ → ℝ) : Prop :=
  0 < μy ∧ ∀ x : E₁, StrongConcaveOn Set.univ μy (f x)

theorem satisfiesStronglyConcaveY_def (μy : ℝ) (f : E₁ → E₂ → ℝ) :
    SatisfiesStronglyConcaveY μy f = (0 < μy ∧ ∀ x : E₁, StrongConcaveOn Set.univ μy (f x)) := rfl

@[simp, grind =] theorem satisfiesStronglyConcaveY_iff {μy : ℝ} {f : E₁ → E₂ → ℝ} :
    SatisfiesStronglyConcaveY μy f ↔ 0 < μy ∧ ∀ x : E₁, StrongConcaveOn Set.univ μy (f x) :=
  Iff.rfl

namespace SatisfiesStronglyConcaveY
variable {μy : ℝ} {f : E₁ → E₂ → ℝ}

/-- Positivity `0 < μy` of the strong concavity modulus. -/
theorem μy_pos (h : SatisfiesStronglyConcaveY μy f) : 0 < μy := h.1

/-- Fiberwise `μy`-strong concavity `StrongConcaveOn Set.univ μy (f x)`. -/
theorem strongConcaveOn (h : SatisfiesStronglyConcaveY μy f) (x : E₁) :
    StrongConcaveOn Set.univ μy (f x) := h.2 x

/-- Fiberwise concavity `ConcaveOn ℝ Set.univ (f x)`. -/
theorem concaveOn (h : SatisfiesStronglyConcaveY μy f) (x : E₁) :
    ConcaveOn ℝ Set.univ (f x) :=
  (h.strongConcaveOn x).concaveOn fun r ↦ mul_nonneg (half_pos h.μy_pos).le (sq_nonneg r)

end SatisfiesStronglyConcaveY
end StronglyConcaveDefs

section StronglyConcaveHilbert
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {Lx Ly Lxy μy : ℝ} {f : E₁ → E₂ → ℝ}

/-- First-order quadratic tangent upper-bound characterization of `SatisfiesStronglyConcaveY`
under `HasBlockLipschitzGrad` (`\label{assump:stronglyconcave:ineq}`). -/
theorem satisfiesStronglyConcaveY_iff_tangent_le (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) :
    SatisfiesStronglyConcaveY μy f ↔
      0 < μy ∧ ∀ (x : E₁) (y₁ y₂ : E₂),
        f x y₁ - f x y₂ - ⟪gradY f x y₂, y₁ - y₂⟫_ℝ ≤ -(μy / 2) * ‖y₁ - y₂‖ ^ 2 := by
  rw [satisfiesStronglyConcaveY_iff]
  refine and_congr_right' <| forall_congr' fun x ↦ ?_
  rw [strongConcaveOn_iff_strongConvexOn_neg]
  have hneg : ∀ y ∈ Set.univ, HasGradientAt (-f x) (-gradY f x y) y := fun y _ ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.2 (by
      simpa only [map_neg] using (hLip.hasFDerivAt_y x y).neg)
  rw [PaperLib.Optimization.FirstOrder.strongConvexOn_iff_tangent_le_of_hasGradientAt
    convex_univ hneg]
  constructor
  · intro h y₁ y₂
    have hle := h y₂ (mem_univ y₂) y₁ (mem_univ y₁)
    simp only [Pi.neg_apply, inner_neg_left] at hle
    linarith
  · intro h y₂ _ y₁ _
    have hle := h y₁ y₂
    simp only [Pi.neg_apply, inner_neg_left]
    linarith

/-- Pointwise quadratic tangent upper bound (`\label{assump:stronglyconcave:ineq}`) under
`HasBlockLipschitzGrad` and `SatisfiesStronglyConcaveY`. -/
theorem SatisfiesStronglyConcaveY.sub_sub_inner_gradY_le
    (hSC : SatisfiesStronglyConcaveY μy f) (hLip : HasBlockLipschitzGrad Lx Ly Lxy f)
    (x : E₁) (y₁ y₂ : E₂) :
    f x y₁ - f x y₂ - ⟪gradY f x y₂, y₁ - y₂⟫_ℝ ≤ -(μy / 2) * ‖y₁ - y₂‖ ^ 2 :=
  ((satisfiesStronglyConcaveY_iff_tangent_le hLip).1 hSC).2 x y₁ y₂

/-- Existence and uniqueness of the fiberwise maximizer `yStar ∈ argmaxSet f x` for every `x : E₁`
under `HasBlockLipschitzGrad` and `SatisfiesStronglyConcaveY`. -/
theorem SatisfiesStronglyConcaveY.existsUnique_argmax
    (hSC : SatisfiesStronglyConcaveY μy f) (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (x : E₁) :
    ∃! yStar : E₂, yStar ∈ argmaxSet f x := by
  obtain ⟨yStar, ⟨_, hmax⟩, huniq⟩ := existsUnique_isMaxOn_of_strongConcaveOn
    (univ_nonempty (α := E₂)) isClosed_univ (hLip.hasLipschitzGrad_y x).continuous.continuousOn
    (hSC.strongConcaveOn x) hSC.μy_pos
  refine ⟨yStar, by rwa [argmaxSet_def], fun y hy ↦ huniq y ⟨mem_univ y, ?_⟩⟩
  rwa [argmaxSet_def] at hy

/-- Under `HasBlockLipschitzGrad`, `SatisfiesStronglyConcaveY` implies `HasNonemptyArgmax f`. -/
theorem SatisfiesStronglyConcaveY.hasNonemptyArgmax
    (hSC : SatisfiesStronglyConcaveY μy f) (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) :
    HasNonemptyArgmax f :=
  hasNonemptyArgmax_iff.2 fun x ↦
    let ⟨yStar, hyStar, _⟩ := hSC.existsUnique_argmax hLip x
    ⟨yStar, hyStar⟩

/-- Under `HasBlockLipschitzGrad` and `SatisfiesStronglyConcaveY`, every fiber `Set.range (f x)`
is bounded above. -/
theorem SatisfiesStronglyConcaveY.bddAbove
    (hSC : SatisfiesStronglyConcaveY μy f) (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (x : E₁) :
    BddAbove (Set.range (f x)) :=
  (hSC.hasNonemptyArgmax hLip).bddAbove x

/-- Fiberwise Polyak–Łojasiewicz gradient dominance `2 * μy * (primalMaxVal f x - f x y) ≤
‖gradY f x y‖ ^ 2` implied by `μy`-strong concavity in `y`. -/
theorem SatisfiesStronglyConcaveY.two_mul_sub_le_norm_gradY_sq
    (hSC : SatisfiesStronglyConcaveY μy f) (hLip : HasBlockLipschitzGrad Lx Ly Lxy f)
    (x : E₁) (y : E₂) :
    2 * μy * (primalMaxVal f x - f x y) ≤ ‖gradY f x y‖ ^ 2 := by
  obtain ⟨yStar, hyStar, _⟩ := hSC.existsUnique_argmax hLip x
  rw [primalMaxVal_eq_of_mem_argmaxSet hyStar]
  have htan := hSC.sub_sub_inner_gradY_le hLip x yStar y
  have hcs := real_inner_le_norm (gradY f x y) (yStar - y)
  have hμ := hSC.μy_pos
  nlinarith [sq_nonneg (‖gradY f x y‖ - μy * ‖yStar - y‖)]

/-- On any nontrivial dual space `E₂`, a block-Lipschitz function satisfying
`SatisfiesStronglyConcaveY μy f` is never jointly bounded below on `E₁ × E₂`. -/
theorem not_bddBelow_uncurry_of_stronglyConcaveY [Nontrivial E₂]
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f) :
    ¬ BddBelow (Set.range (Function.uncurry f)) := by
  rintro ⟨B, hB⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E₂)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hμ := hSC.μy_pos
  set c : ℝ := (μy / 2) * ‖v‖ ^ 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set a : ℝ := ⟪gradY f 0 0, v⟫_ℝ
  set t : ℝ := max 1 ((|a| + max (f 0 0 - B) 0 + 1) / c)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hct : |a| + max (f 0 0 - B) 0 + 1 ≤ c * t := by
    have hdiv : (|a| + max (f 0 0 - B) 0 + 1) / c ≤ t := le_max_right _ _
    rwa [div_le_iff₀' hc_pos] at hdiv
  have htan := hSC.sub_sub_inner_gradY_le hLip 0 (t • v) 0
  rw [sub_zero, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0, mul_pow] at htan
  have hlow : B ≤ f 0 (t • v) := hB ⟨(0, t • v), rfl⟩
  have hquad : c * t ^ 2 - t * a ≤ f 0 0 - B := by dsimp [c, a]; linarith
  have ha_le : a ≤ |a| := le_abs_self a
  have hgap : f 0 0 - B + 1 ≤ c * t - |a| := by linarith [le_max_left (f 0 0 - B) 0]
  have hgap_pos : 0 ≤ c * t - |a| := by linarith [le_max_right (f 0 0 - B) 0]
  have hmul : c * t - |a| ≤ (c * t - |a|) * t := le_mul_of_one_le_right hgap_pos ht1
  nlinarith

end StronglyConcaveHilbert

/-! ### 2. Repaired Lyapunov Potentials and Global Nonnegativity -/

section LyapunovDefs

/-- Slow-variable minimax-referenced potential `V₁(x, y) = f x y - minimaxVal f`
(`\label{stronglyconcave:Lyapunov:V1}`). -/
def stronglyConcaveV1 {E₁ E₂ : Type*} (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : ℝ :=
  f x y - minimaxVal f

theorem stronglyConcaveV1_def {E₁ E₂ : Type*} (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    stronglyConcaveV1 f x y = f x y - minimaxVal f := rfl

section DualHilbert
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Fast-variable dual velocity kinetic potential `V₂(x, y) = (1 / 2) * ‖β • gradY f x y‖ ^ 2`
(`\label{stronglyconcave:Lyapunov:V2}`). -/
def stronglyConcaveV2 (f : E₁ → E₂ → ℝ) (β : ℝ) (x : E₁) (y : E₂) : ℝ :=
  (1 / 2) * ‖β • gradY f x y‖ ^ 2

theorem stronglyConcaveV2_def (f : E₁ → E₂ → ℝ) (β : ℝ) (x : E₁) (y : E₂) :
    stronglyConcaveV2 f β x y = (1 / 2) * ‖β • gradY f x y‖ ^ 2 := rfl

@[simp, grind =] theorem stronglyConcaveV2_zero_beta (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    stronglyConcaveV2 f 0 x y = 0 := by simp [stronglyConcaveV2_def]

/-- Factored scalar-square form `stronglyConcaveV2 f β x y = (β ^ 2 / 2) * ‖gradY f x y‖ ^ 2`. -/
theorem stronglyConcaveV2_eq_mul_norm_sq (f : E₁ → E₂ → ℝ) (β : ℝ) (x : E₁) (y : E₂) :
    stronglyConcaveV2 f β x y = (β ^ 2 / 2) * ‖gradY f x y‖ ^ 2 := by
  rw [stronglyConcaveV2_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Global nonnegativity `0 ≤ stronglyConcaveV2 f β x y`. -/
theorem stronglyConcaveV2_nonneg (f : E₁ → E₂ → ℝ) (β : ℝ) (x : E₁) (y : E₂) :
    0 ≤ stronglyConcaveV2 f β x y := by
  rw [stronglyConcaveV2_def]; positivity

/-- Coupled singular-perturbation Lyapunov function
`V(x, y) = V₁(x, y) + (γ * α / β) * V₂(x, y)` (`\label{def:Lyapunov_V}`). -/
def stronglyConcaveLyapunov (f : E₁ → E₂ → ℝ) (γ α β : ℝ) (x : E₁) (y : E₂) : ℝ :=
  coupledLyapunov (stronglyConcaveV1 f) (stronglyConcaveV2 f β) γ α β x y

theorem stronglyConcaveLyapunov_def (f : E₁ → E₂ → ℝ) (γ α β : ℝ) (x : E₁) (y : E₂) :
    stronglyConcaveLyapunov f γ α β x y =
      coupledLyapunov (stronglyConcaveV1 f) (stronglyConcaveV2 f β) γ α β x y := rfl

@[simp, grind =] theorem stronglyConcaveLyapunov_apply (f : E₁ → E₂ → ℝ) (γ α β : ℝ)
    (x : E₁) (y : E₂) :
    stronglyConcaveLyapunov f γ α β x y =
      stronglyConcaveV1 f x y + (γ * α / β) * stronglyConcaveV2 f β x y := by
  rw [stronglyConcaveLyapunov_def, coupledLyapunov_apply]

end DualHilbert

@[simp] theorem stronglyConcaveV2_swap_neg {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (f : E₁ → E₂ → ℝ) (α : ℝ) (y : E₂) (x : E₁) :
    stronglyConcaveV2 (fun y' x' ↦ -f x' y') α y x = (1 / 2) * ‖-α • gradX f x y‖ ^ 2 := by
  rw [stronglyConcaveV2_def, gradY_swap_neg, smul_neg, neg_smul]

section LyapunovNonneg
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {Lx Ly Lxy μy γ α β : ℝ} {f : E₁ → E₂ → ℝ}

/-- Unconditional global nonnegativity `0 ≤ stronglyConcaveLyapunov f γ α β x y` whenever
`Set.range (primalMaxVal f)` is bounded below, `0 < β`, and `1 ≤ μy * γ * α * β`, even at points
where `stronglyConcaveV1 f x y < 0`. -/
theorem stronglyConcaveLyapunov_nonneg
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (hbdd : BddBelow (Set.range (primalMaxVal f))) (hβ : 0 < β) (hcoef : 1 ≤ μy * γ * α * β)
    (x : E₁) (y : E₂) :
    0 ≤ stronglyConcaveLyapunov f γ α β x y := by
  have hμ := hSC.μy_pos
  have hmin_le : minimaxVal f ≤ primalMaxVal f x := by
    rw [minimaxVal_def]; exact csInf_le hbdd ⟨x, rfl⟩
  have hpl := hSC.two_mul_sub_le_norm_gradY_sq hLip x y
  have hv2 : (γ * α / β) * stronglyConcaveV2 f β x y =
      (γ * α * β / 2) * ‖gradY f x y‖ ^ 2 := by
    rw [stronglyConcaveV2_eq_mul_norm_sq]; field_simp [hβ.ne']
  rw [stronglyConcaveLyapunov_apply, hv2, stronglyConcaveV1_def]
  have hmul : 0 ≤ 2 * μy * (f x y - minimaxVal f + (γ * α * β / 2) * ‖gradY f x y‖ ^ 2) := by
    calc 0 = -‖gradY f x y‖ ^ 2 + 1 * ‖gradY f x y‖ ^ 2 := by ring
      _ ≤ 2 * μy * (f x y - primalMaxVal f x) +
            (μy * γ * α * β) * ‖gradY f x y‖ ^ 2 := by
          nlinarith [sq_nonneg ‖gradY f x y‖]
      _ ≤ 2 * μy * (f x y - minimaxVal f + (γ * α * β / 2) * ‖gradY f x y‖ ^ 2) := by nlinarith
  exact nonneg_of_mul_nonneg_right hmul (by positivity : 0 < 2 * μy)

end LyapunovNonneg
end LyapunovDefs

/-! ### 3. Trajectory Derivative and First-Order Right-Slope Dissipation Bounds -/

section TrajectoryDissipation
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {Lx Ly Lxy μy α β : ℝ} {f : E₁ → E₂ → ℝ} {x : ℝ → E₁} {y : ℝ → E₂}

/-- Exact time derivative of `s ↦ stronglyConcaveV1 f (x s) (y s)` along a GDAD trajectory with
`0 < α` and `0 < β` (`\label{stronglyconcave:lem:V12_dot:ineq1}`,
`\label{analysis:proof:stronglyconcave:lem:V12_dot}`). -/
theorem hasDerivAt_stronglyConcaveV1
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (htraj : IsGDADTrajectory f α β x y)
    (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    HasDerivAt (fun s ↦ stronglyConcaveV1 f (x s) (y s))
      (-(1 / α) * ‖-α • gradX f (x t) (y t)‖ ^ 2 +
        (1 / β) * ‖β • gradY f (x t) (y t)‖ ^ 2) t := by
  rw [show (fun s ↦ stronglyConcaveV1 f (x s) (y s)) = fun s ↦ f (x s) (y s) - minimaxVal f from
    funext fun s ↦ stronglyConcaveV1_def f (x s) (y s)]
  refine ((hLip.hasDerivAt_eval_along_gdad htraj t).sub_const (minimaxVal f)).congr_deriv ?_
  rw [neg_smul, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hα.le,
    Real.norm_of_nonneg hβ.le, mul_pow, mul_pow]
  field_simp [hα.ne', hβ.ne']

/-- Inequality form of `deriv` for `s ↦ stronglyConcaveV1 f (x s) (y s)` along a GDAD trajectory
(`\label{stronglyconcave:lem:V12_dot:ineq1}`). -/
theorem deriv_stronglyConcaveV1_le
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (htraj : IsGDADTrajectory f α β x y)
    (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    deriv (fun s ↦ stronglyConcaveV1 f (x s) (y s)) t ≤
      -(1 / α) * ‖-α • gradX f (x t) (y t)‖ ^ 2 +
        (1 / β) * ‖β • gradY f (x t) (y t)‖ ^ 2 :=
  (hasDerivAt_stronglyConcaveV1 hLip htraj hα hβ t).deriv.le

private lemma stronglyConcave_inner_gradY_sub_le
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (hβ : 0 ≤ β) (xt : E₁) {ys yt ydot : E₂} {dt δ : ℝ}
    (hdt : 0 < dt) (hδ : 0 ≤ δ) (hry_le : ‖ys - yt - dt • ydot‖ ≤ δ * dt)
    (hdy_norm : ‖ys - yt‖ ≤ (‖ydot‖ + 1) * dt) :
    β * ⟪ydot, gradY f xt ys - gradY f xt yt⟫_ℝ ≤
      (-μy * β * ‖ydot‖ ^ 2 + (2 * μy * β * ‖ydot‖ + β * Ly * (‖ydot‖ + 1)) * δ) * dt := by
  have hLy := hLip.ly_pos; have hμ := hSC.μy_pos
  set ry : E₂ := ys - yt - dt • ydot
  set Δgy : E₂ := gradY f xt ys - gradY f xt yt
  refine le_of_mul_le_mul_left ?_ hdt
  have hident : dt * (β * ⟪ydot, Δgy⟫_ℝ) = β * ⟪ys - yt, Δgy⟫_ℝ - β * ⟪ry, Δgy⟫_ℝ := by
    have hsub : dt • ydot = (ys - yt) - ry := by dsimp [ry]; abel
    have h1 : dt * ⟪ydot, Δgy⟫_ℝ = ⟪dt • ydot, Δgy⟫_ℝ := (real_inner_smul_left _ _ _).symm
    calc dt * (β * ⟪ydot, Δgy⟫_ℝ) = β * (dt * ⟪ydot, Δgy⟫_ℝ) := by ring
      _ = β * ⟪dt • ydot, Δgy⟫_ℝ := by rw [h1]
      _ = β * ⟪ys - yt, Δgy⟫_ℝ - β * ⟪ry, Δgy⟫_ℝ := by rw [hsub, inner_sub_left]; ring
  have ham := mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn (hSC.strongConcaveOn xt)
    (mem_univ yt) (mem_univ ys) (hLip.hasFDerivAt_y xt yt) (hLip.hasFDerivAt_y xt ys)
  have ham' : μy * ‖ys - yt‖ ^ 2 ≤ -⟪ys - yt, Δgy⟫_ℝ := by
    simpa only [real_inner_comm] using ham
  have hdy_sq : (‖ydot‖ ^ 2 - 2 * ‖ydot‖ * δ) * dt ^ 2 ≤ ‖ys - yt‖ ^ 2 := by
    have hexp := norm_add_sq_real (dt • ydot) ry
    rw [show dt • ydot + ry = ys - yt by dsimp [ry]; abel, norm_smul,
      Real.norm_of_nonneg hdt.le, mul_pow, real_inner_smul_left] at hexp
    have hcs : -(‖ydot‖ * ‖ry‖) ≤ ⟪ydot, ry⟫_ℝ :=
      neg_le_of_abs_le (abs_real_inner_le_norm ydot ry)
    have hry_mul : ‖ydot‖ * ‖ry‖ ≤ ‖ydot‖ * (δ * dt) :=
      mul_le_mul_of_nonneg_left hry_le (norm_nonneg ydot)
    have hr2 : 0 ≤ ‖ry‖ ^ 2 := sq_nonneg _
    have h2dt : 0 ≤ 2 * dt := by positivity
    calc (‖ydot‖ ^ 2 - 2 * ‖ydot‖ * δ) * dt ^ 2
        = dt ^ 2 * ‖ydot‖ ^ 2 - (2 * dt) * (‖ydot‖ * (δ * dt)) := by ring
      _ ≤ dt ^ 2 * ‖ydot‖ ^ 2 - (2 * dt) * (‖ydot‖ * ‖ry‖) := by
          linarith [mul_le_mul_of_nonneg_left hry_mul h2dt]
      _ ≤ dt ^ 2 * ‖ydot‖ ^ 2 + 2 * (dt * ⟪ydot, ry⟫_ℝ) + ‖ry‖ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hcs h2dt]
      _ = ‖ys - yt‖ ^ 2 := hexp.symm
  have hpart1 :
      β * ⟪ys - yt, Δgy⟫_ℝ ≤ (-μy * β * ‖ydot‖ ^ 2 + 2 * μy * β * ‖ydot‖ * δ) * dt ^ 2 := by
    have hinner_dy : ⟪ys - yt, Δgy⟫_ℝ ≤ -μy * ‖ys - yt‖ ^ 2 := by linarith [ham']
    have hle1 : β * ⟪ys - yt, Δgy⟫_ℝ ≤ -(μy * β) * ‖ys - yt‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hinner_dy hβ).trans_eq (by ring)
    have hle2 : (μy * β) * ((‖ydot‖ ^ 2 - 2 * ‖ydot‖ * δ) * dt ^ 2) ≤
        (μy * β) * ‖ys - yt‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hdy_sq (mul_nonneg hμ.le hβ)
    linarith
  have hpart2 : -β * ⟪ry, Δgy⟫_ℝ ≤ (β * Ly * (‖ydot‖ + 1) * δ) * dt ^ 2 := by
    have hcs : -⟪ry, Δgy⟫_ℝ ≤ ‖ry‖ * ‖Δgy‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm ry Δgy)
    have hlip : ‖Δgy‖ ≤ Ly * ((‖ydot‖ + 1) * dt) :=
      (hLip.norm_gradY_sub_le_right xt ys yt).trans
        (mul_le_mul_of_nonneg_left hdy_norm hLy.le)
    have hprod : ‖ry‖ * ‖Δgy‖ ≤ (δ * dt) * (Ly * ((‖ydot‖ + 1) * dt)) :=
      mul_le_mul hry_le hlip (norm_nonneg _) (by positivity)
    calc -β * ⟪ry, Δgy⟫_ℝ = β * (-⟪ry, Δgy⟫_ℝ) := by ring
      _ ≤ β * (‖ry‖ * ‖Δgy‖) := mul_le_mul_of_nonneg_left hcs hβ
      _ ≤ β * ((δ * dt) * (Ly * ((‖ydot‖ + 1) * dt))) := mul_le_mul_of_nonneg_left hprod hβ
      _ = (β * Ly * (‖ydot‖ + 1) * δ) * dt ^ 2 := by ring
  rw [hident]
  calc β * ⟪ys - yt, Δgy⟫_ℝ - β * ⟪ry, Δgy⟫_ℝ
      ≤ (-μy * β * ‖ydot‖ ^ 2 + (2 * μy * β * ‖ydot‖ + β * Ly * (‖ydot‖ + 1)) * δ) * dt ^ 2 := by
        linarith
    _ = dt * ((-μy * β * ‖ydot‖ ^ 2 +
          (2 * μy * β * ‖ydot‖ + β * Ly * (‖ydot‖ + 1)) * δ) * dt) := by ring

/-- **`C¹`-only right-slope dissipation bound for `stronglyConcaveV2`**
(`\label{stronglyconcave:lem:V12_dot:ineq2}`): without second derivatives of `f`, for `0 ≤ β`,
`t : ℝ`, and `0 < ε`, the increment `V₂(x(s), y(s)) - V₂(x(t), y(t))` over `s ∈ 𝓝[>] t` is bounded
by `(Lxy * β * ‖ydot‖ * ‖xdot‖ - μy * β * ‖ydot‖ ^ 2 + ε) * (s - t)`. -/
theorem eventually_stronglyConcaveV2_sub_le
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (htraj : IsGDADTrajectory f α β x y) (hβ : 0 ≤ β) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] t,
      stronglyConcaveV2 f β (x s) (y s) - stronglyConcaveV2 f β (x t) (y t) ≤
        (Lxy * β * ‖β • gradY f (x t) (y t)‖ * ‖-α • gradX f (x t) (y t)‖ -
          μy * β * ‖β • gradY f (x t) (y t)‖ ^ 2 + ε) * (s - t) := by
  set xdot : E₁ := -α • gradX f (x t) (y t)
  set ydot : E₂ := β • gradY f (x t) (y t)
  have hLy := hLip.ly_pos; have hLxy := hLip.lxy_pos; have hμ := hSC.μy_pos
  set K : ℝ := Lxy * β * ‖ydot‖ + 2 * μy * β * ‖ydot‖ + β * Ly * (‖ydot‖ + 1) + 1
  set M : ℝ := β * (Lxy * (‖xdot‖ + 1) + Ly * (‖ydot‖ + 1)) + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set δ : ℝ := min 1 (ε / (2 * K))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hKδ : (Lxy * β * ‖ydot‖ + 2 * μy * β * ‖ydot‖ + β * Ly * (‖ydot‖ + 1)) * δ ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * K) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hK_pos.le
    rw [show K * (ε / (2 * K)) = ε / 2 by field_simp [hK_pos.ne']] at hmul
    dsimp [K] at hmul; nlinarith [hδ_pos]
  have hdx_ev : ∀ᶠ s in 𝓝[>] t, ‖x s - x t - (s - t) • xdot‖ ≤ δ * ‖s - t‖ :=
    nhdsWithin_le_nhds
      ((Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 (htraj.hasDerivAt_x t))) hδ_pos)
  have hdy_ev : ∀ᶠ s in 𝓝[>] t, ‖y s - y t - (s - t) • ydot‖ ≤ δ * ‖s - t‖ :=
    nhdsWithin_le_nhds
      ((Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 (htraj.hasDerivAt_y t))) hδ_pos)
  have hwin : Ioo t (t + ε / M ^ 2) ∈ 𝓝[>] t :=
    Ioo_mem_nhdsGT (by linarith [div_pos hε (sq_pos_of_pos hM_pos)])
  filter_upwards [hdx_ev, hdy_ev, hwin] with s hrx hry hs
  set dt : ℝ := s - t
  have hdt : 0 < dt := sub_pos.2 hs.1
  have hdt_lt : dt < ε / M ^ 2 := by dsimp [dt]; linarith [hs.2]
  set rx : E₁ := x s - x t - dt • xdot
  set ry : E₂ := y s - y t - dt • ydot
  have hrx_le : ‖rx‖ ≤ δ * dt := by simpa [rx, dt, Real.norm_of_nonneg hdt.le] using hrx
  have hry_le : ‖ry‖ ≤ δ * dt := by simpa [ry, dt, Real.norm_of_nonneg hdt.le] using hry
  have hdx_norm : ‖x s - x t‖ ≤ (‖xdot‖ + δ) * dt := by
    rw [show x s - x t = dt • xdot + rx by dsimp [rx]; abel]
    calc ‖dt • xdot + rx‖ ≤ ‖dt • xdot‖ + ‖rx‖ := norm_add_le _ _
      _ = dt * ‖xdot‖ + ‖rx‖ := by rw [norm_smul, Real.norm_of_nonneg hdt.le]
      _ ≤ (‖xdot‖ + δ) * dt := by linarith
  have hdy_norm : ‖y s - y t‖ ≤ (‖ydot‖ + 1) * dt := by
    rw [show y s - y t = dt • ydot + ry by dsimp [ry]; abel]
    calc ‖dt • ydot + ry‖ ≤ ‖dt • ydot‖ + ‖ry‖ := norm_add_le _ _
      _ = dt * ‖ydot‖ + ‖ry‖ := by rw [norm_smul, Real.norm_of_nonneg hdt.le]
      _ ≤ (‖ydot‖ + 1) * dt := by nlinarith
  set gs : E₂ := β • gradY f (x s) (y s)
  have hv2_diff : stronglyConcaveV2 f β (x s) (y s) - stronglyConcaveV2 f β (x t) (y t) =
      ⟪ydot, gs - ydot⟫_ℝ + (1 / 2) * ‖gs - ydot‖ ^ 2 := by
    have hsq := norm_add_sq_real ydot (gs - ydot)
    rw [add_sub_cancel] at hsq
    rw [stronglyConcaveV2_def, stronglyConcaveV2_def]
    change (1 / 2) * ‖gs‖ ^ 2 - (1 / 2) * ‖ydot‖ ^ 2 = _
    linarith
  have hgs_norm : ‖gs - ydot‖ ≤ M * dt := by
    have heq : gs - ydot = β • (gradY f (x s) (y s) - gradY f (x t) (y t)) := by
      dsimp [gs, ydot]; rw [smul_sub]
    rw [heq, norm_smul, Real.norm_of_nonneg hβ]
    have hlip := hLip.lipschitz_gradY (x s) (x t) (y s) (y t)
    have hdx1 : ‖x s - x t‖ ≤ (‖xdot‖ + 1) * dt :=
      hdx_norm.trans (mul_le_mul_of_nonneg_right (by linarith) hdt.le)
    have hlip2 : ‖gradY f (x s) (y s) - gradY f (x t) (y t)‖ ≤
        (Lxy * (‖xdot‖ + 1) + Ly * (‖ydot‖ + 1)) * dt := by
      calc ‖gradY f (x s) (y s) - gradY f (x t) (y t)‖
          ≤ Lxy * ‖x s - x t‖ + Ly * ‖y s - y t‖ := hlip
        _ ≤ Lxy * ((‖xdot‖ + 1) * dt) + Ly * ((‖ydot‖ + 1) * dt) :=
            add_le_add (mul_le_mul_of_nonneg_left hdx1 hLxy.le)
              (mul_le_mul_of_nonneg_left hdy_norm hLy.le)
        _ = (Lxy * (‖xdot‖ + 1) + Ly * (‖ydot‖ + 1)) * dt := by ring
    have hmul := mul_le_mul_of_nonneg_left hlip2 hβ
    have hM_le : β * (Lxy * (‖xdot‖ + 1) + Ly * (‖ydot‖ + 1)) * dt ≤ M * dt := by
      apply mul_le_mul_of_nonneg_right _ hdt.le
      dsimp [M]; linarith
    exact hmul.trans_eq (by ring) |>.trans hM_le
  have hgs_quad : (1 / 2) * ‖gs - ydot‖ ^ 2 ≤ (ε / 2) * dt := by
    have hsq : ‖gs - ydot‖ ^ 2 ≤ (M * dt) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgs_norm 2
    have hMdt : M ^ 2 * dt ≤ ε := (lt_div_iff₀' (sq_pos_of_pos hM_pos)).1 hdt_lt |>.le
    calc (1 / 2) * ‖gs - ydot‖ ^ 2 ≤ (1 / 2) * (M * dt) ^ 2 := by linarith
      _ = (1 / 2) * (M ^ 2 * dt) * dt := by ring
      _ ≤ (1 / 2) * ε * dt := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMdt (by norm_num)) hdt.le
      _ = (ε / 2) * dt := by ring
  set Δgx : E₂ := gradY f (x s) (y s) - gradY f (x t) (y s)
  set Δgy : E₂ := gradY f (x t) (y s) - gradY f (x t) (y t)
  have hinner_split : ⟪ydot, gs - ydot⟫_ℝ = β * ⟪ydot, Δgx⟫_ℝ + β * ⟪ydot, Δgy⟫_ℝ := by
    have hsub : gs - ydot = β • Δgx + β • Δgy := by dsimp [gs, ydot, Δgx, Δgy]; module
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hT1 : β * ⟪ydot, Δgx⟫_ℝ ≤ (Lxy * β * ‖ydot‖ * ‖xdot‖ + Lxy * β * ‖ydot‖ * δ) * dt := by
    have h1 : ⟪ydot, Δgx⟫_ℝ ≤ ‖ydot‖ * (Lxy * ‖x s - x t‖) :=
      (real_inner_le_norm ydot Δgx).trans
        (mul_le_mul_of_nonneg_left (hLip.norm_gradY_sub_le_left (x s) (x t) (y s)) (norm_nonneg _))
    have h2 : ‖ydot‖ * (Lxy * ‖x s - x t‖) ≤ ‖ydot‖ * (Lxy * ((‖xdot‖ + δ) * dt)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdx_norm hLxy.le) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) hβ).trans_eq (by ring)
  have hT2 := stronglyConcave_inner_gradY_sub_le hLip hSC hβ (x t) hdt hδ_pos.le hry_le hdy_norm
  have hlin_sum : ⟪ydot, gs - ydot⟫_ℝ ≤
      (Lxy * β * ‖ydot‖ * ‖xdot‖ - μy * β * ‖ydot‖ ^ 2 +
        (Lxy * β * ‖ydot‖ + 2 * μy * β * ‖ydot‖ + β * Ly * (‖ydot‖ + 1)) * δ) * dt := by
    rw [hinner_split]; linarith
  have hKδ_dt :
      (Lxy * β * ‖ydot‖ + 2 * μy * β * ‖ydot‖ + β * Ly * (‖ydot‖ + 1)) * δ * dt ≤ (ε / 2) * dt :=
    mul_le_mul_of_nonneg_right hKδ hdt.le
  rw [hv2_diff]
  linarith

/-- Classical two-sided derivative corollary (`\label{stronglyconcave:lem:V12_dot:ineq2}`):
whenever `s ↦ stronglyConcaveV2 f β (x s) (y s)` has derivative `dV₂` at `t` (`0 ≤ β`), passing to
the right-hand slope limit in `eventually_stronglyConcaveV2_sub_le` yields
`dV₂ ≤ Lxy * β * ‖ydot‖ * ‖xdot‖ - μy * β * ‖ydot‖ ^ 2` without second Fréchet derivatives. -/
theorem deriv_stronglyConcaveV2_le_of_hasDerivAt {dV₂ : ℝ}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (htraj : IsGDADTrajectory f α β x y) (hβ : 0 ≤ β) {t : ℝ}
    (hd : HasDerivAt (fun s ↦ stronglyConcaveV2 f β (x s) (y s)) dV₂ t) :
    dV₂ ≤ Lxy * β * ‖β • gradY f (x t) (y t)‖ * ‖-α • gradX f (x t) (y t)‖ -
      μy * β * ‖β • gradY f (x t) (y t)‖ ^ 2 := by
  set B : ℝ := Lxy * β * ‖β • gradY f (x t) (y t)‖ * ‖-α • gradX f (x t) (y t)‖ -
    μy * β * ‖β • gradY f (x t) (y t)‖ ^ 2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlim : Tendsto (slope (fun s ↦ stronglyConcaveV2 f β (x s) (y s)) t) (𝓝[>] t) (𝓝 dV₂) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd.hasDerivWithinAt
  have hev : ∀ᶠ s in 𝓝[>] t, slope (fun s ↦ stronglyConcaveV2 f β (x s) (y s)) t s ≤ B + ε := by
    filter_upwards [eventually_stronglyConcaveV2_sub_le hLip hSC htraj hβ t hε,
      self_mem_nhdsWithin] with s hs hts
    have hpos : 0 < s - t := sub_pos.2 hts
    rw [slope_def_field]
    exact (div_le_div_of_nonneg_right hs hpos.le).trans_eq (mul_div_cancel_right₀ _ hpos.ne')
  exact le_of_tendsto hlim hev

/-- `deriv` form of `deriv_stronglyConcaveV2_le_of_hasDerivAt` whenever
`s ↦ stronglyConcaveV2 f β (x s) (y s)` is differentiable at `t`
(`\label{stronglyconcave:lem:V12_dot:ineq2}`). -/
theorem deriv_stronglyConcaveV2_le_of_differentiableAt
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (htraj : IsGDADTrajectory f α β x y) (hβ : 0 ≤ β) {t : ℝ}
    (hd : DifferentiableAt ℝ (fun s ↦ stronglyConcaveV2 f β (x s) (y s)) t) :
    deriv (fun s ↦ stronglyConcaveV2 f β (x s) (y s)) t ≤
      Lxy * β * ‖β • gradY f (x t) (y t)‖ * ‖-α • gradX f (x t) (y t)‖ -
        μy * β * ‖β • gradY f (x t) (y t)‖ ^ 2 :=
  deriv_stronglyConcaveV2_le_of_hasDerivAt hLip hSC htraj hβ hd.hasDerivAt

/-- `C²` differentiability of `s ↦ stronglyConcaveV2 f β (x s) (y s)` along GDAD. -/
theorem differentiableAt_stronglyConcaveV2_of_contDiff
    (hC2 : ContDiff ℝ 2 (Function.uncurry f)) (htraj : IsGDADTrajectory f α β x y) (t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ stronglyConcaveV2 f β (x s) (y s)) t := by
  have hgradY : Differentiable ℝ (fun p : E₁ × E₂ ↦ gradY f p.1 p.2) := by
    rw [show (fun p : E₁ × E₂ ↦ gradY f p.1 p.2) = fun p ↦ (InnerProductSpace.toDual ℝ E₂).symm
        ((fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) from by
      ext ⟨x', y'⟩; exact congr_arg _
        ((hC2.differentiable (by decide) (x', y')).hasFDerivAt.comp y'
          ((hasFDerivAt_const x' y').prodMk (hasFDerivAt_id y'))).fderiv]
    exact fun p ↦ ContinuousLinearMap.differentiableAt
      (InnerProductSpace.toDual ℝ E₂).symm.toLinearIsometry.toContinuousLinearMap |>.comp p
      (((hC2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p).clm_comp
        (differentiableAt_const _))
  have hg := (hgradY (x t, y t)).comp t
    ((htraj.hasDerivAt_x t).differentiableAt.prodMk (htraj.hasDerivAt_y t).differentiableAt)
  simp_rw [stronglyConcaveV2_eq_mul_norm_sq, ← real_inner_self_eq_norm_sq]
  exact (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E₂)).hasFDerivAt _).differentiableAt.comp t
    (hg.prodMk hg)).const_mul (β ^ 2 / 2)

/-- Classical `C²` derivative bound (`\label{stronglyconcave:lem:V12_dot:ineq2}`,
`\label{analysis:proof:stronglyconcave:lem:V12_dot}`) when `ContDiff ℝ 2 (Function.uncurry f)`. -/
theorem deriv_stronglyConcaveV2_le_of_contDiff
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (hC2 : ContDiff ℝ 2 (Function.uncurry f)) (htraj : IsGDADTrajectory f α β x y)
    (hβ : 0 ≤ β) (t : ℝ) :
    deriv (fun s ↦ stronglyConcaveV2 f β (x s) (y s)) t ≤
      Lxy * β * ‖β • gradY f (x t) (y t)‖ * ‖-α • gradX f (x t) (y t)‖ -
        μy * β * ‖β • gradY f (x t) (y t)‖ ^ 2 :=
  deriv_stronglyConcaveV2_le_of_differentiableAt hLip hSC htraj hβ
    (differentiableAt_stronglyConcaveV2_of_contDiff hC2 htraj t)

end TrajectoryDissipation

/-! ### 4. Two-Time-Scale Step Sizes and Sublinear Stationarity Convergence -/

section Parameters

/-- Coupling weight `γ = μy * Lxy ^ 2` (`\label{stronglyconcave:thm:stepsize}`). -/
def stronglyConcaveGamma (Lxy μy : ℝ) : ℝ := μy * Lxy ^ 2

theorem stronglyConcaveGamma_def (Lxy μy : ℝ) :
    stronglyConcaveGamma Lxy μy = μy * Lxy ^ 2 := rfl

@[simp, grind =] theorem stronglyConcaveGamma_zero_left (μy : ℝ) :
    stronglyConcaveGamma 0 μy = 0 := by simp [stronglyConcaveGamma_def]

@[simp, grind =] theorem stronglyConcaveGamma_zero_right (Lxy : ℝ) :
    stronglyConcaveGamma Lxy 0 = 0 := by simp [stronglyConcaveGamma_def]

/-- Slow primal step size `α = 1 / Lxy ^ 2` (`\label{stronglyconcave:thm:stepsize}`). -/
def stronglyConcaveAlpha (Lxy : ℝ) : ℝ := 1 / Lxy ^ 2

theorem stronglyConcaveAlpha_def (Lxy : ℝ) : stronglyConcaveAlpha Lxy = 1 / Lxy ^ 2 := rfl

@[simp, grind =] theorem stronglyConcaveAlpha_zero : stronglyConcaveAlpha 0 = 0 := by
  simp [stronglyConcaveAlpha_def]

/-- Fast dual step size `β = 4 / μy ^ 2` (`\label{stronglyconcave:thm:stepsize}`). -/
def stronglyConcaveBeta (μy : ℝ) : ℝ := 4 / μy ^ 2

theorem stronglyConcaveBeta_def (μy : ℝ) : stronglyConcaveBeta μy = 4 / μy ^ 2 := rfl

@[simp, grind =] theorem stronglyConcaveBeta_zero : stronglyConcaveBeta 0 = 0 := by
  simp [stronglyConcaveBeta_def]

/-- Positivity `0 < stronglyConcaveGamma Lxy μy` when `0 < Lxy` and `0 < μy`. -/
theorem stronglyConcaveGamma_pos {Lxy μy : ℝ} (hLxy : 0 < Lxy) (hμy : 0 < μy) :
    0 < stronglyConcaveGamma Lxy μy := by
  rw [stronglyConcaveGamma_def]; positivity

/-- Positivity `0 < stronglyConcaveAlpha Lxy` when `0 < Lxy`. -/
theorem stronglyConcaveAlpha_pos {Lxy : ℝ} (hLxy : 0 < Lxy) :
    0 < stronglyConcaveAlpha Lxy := by
  rw [stronglyConcaveAlpha_def]; positivity

/-- Positivity `0 < stronglyConcaveBeta μy` when `0 < μy`. -/
theorem stronglyConcaveBeta_pos {μy : ℝ} (hμy : 0 < μy) :
    0 < stronglyConcaveBeta μy := by
  rw [stronglyConcaveBeta_def]; positivity

end Parameters

section ConvergenceRates
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {Lx Ly Lxy μy : ℝ} {f : E₁ → E₂ → ℝ}

private lemma stronglyConcave_pointwise_dissipation
    {Lxy μy gx gy : ℝ} (hLxy : 0 < Lxy) (hμ : 0 < μy) :
    -(1 / stronglyConcaveAlpha Lxy) * (stronglyConcaveAlpha Lxy * gx) ^ 2 +
        (1 / stronglyConcaveBeta μy) * (stronglyConcaveBeta μy * gy) ^ 2 +
        Lxy * stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy *
          (stronglyConcaveBeta μy * gy) * (stronglyConcaveAlpha Lxy * gx) -
        μy * stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy *
          (stronglyConcaveBeta μy * gy) ^ 2 ≤
      -(stronglyConcaveAlpha Lxy / 2) * gx ^ 2 -
        (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2) * gy ^ 2 := by
  rw [stronglyConcaveGamma_def, stronglyConcaveAlpha_def, stronglyConcaveBeta_def]
  have h1 : -(1 / (1 / Lxy ^ 2)) * (1 / Lxy ^ 2 * gx) ^ 2 +
      (1 / (4 / μy ^ 2)) * (4 / μy ^ 2 * gy) ^ 2 +
      Lxy * (μy * Lxy ^ 2) * (1 / Lxy ^ 2) * (4 / μy ^ 2 * gy) * (1 / Lxy ^ 2 * gx) -
      μy * (μy * Lxy ^ 2) * (1 / Lxy ^ 2) * (4 / μy ^ 2 * gy) ^ 2 =
      -((1 / Lxy ^ 2) / 2) * gx ^ 2 - (4 * Lxy ^ 2 * (1 / Lxy ^ 2) / μy ^ 2) * gy ^ 2 -
        (1 / 2) * (Lxy * (1 / Lxy ^ 2 * gx) - μy * (4 / μy ^ 2 * gy)) ^ 2 := by
    field_simp [hLxy.ne', hμ.ne']; ring
  rw [h1]
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (sq_nonneg (Lxy * (1 / Lxy ^ 2 * gx) - μy * (4 / μy ^ 2 * gy)))]

private lemma continuous_stronglyConcaveLyapunov_along {γ α β : ℝ} {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (htraj : IsGDADTrajectory f α β x y) :
    Continuous fun s ↦ stronglyConcaveLyapunov f γ α β (x s) (y s) := by
  have hv1 : Continuous fun s ↦ stronglyConcaveV1 f (x s) (y s) := by
    rw [show (fun s ↦ stronglyConcaveV1 f (x s) (y s)) = fun s ↦ f (x s) (y s) - minimaxVal f from
      funext fun s ↦ stronglyConcaveV1_def f (x s) (y s)]
    exact (hLip.continuous_uncurry.comp₂ htraj.continuous_x htraj.continuous_y).sub
      continuous_const
  have hv2 : Continuous fun s ↦ stronglyConcaveV2 f β (x s) (y s) := by
    rw [show (fun s ↦ stronglyConcaveV2 f β (x s) (y s)) =
        fun s ↦ (β ^ 2 / 2) * ‖gradY f (x s) (y s)‖ ^ 2 from
      funext fun s ↦ stronglyConcaveV2_eq_mul_norm_sq f β (x s) (y s)]
    exact continuous_const.mul
      ((hLip.continuous_gradY.comp₂ htraj.continuous_x htraj.continuous_y).norm.pow 2)
  rw [show (fun s ↦ stronglyConcaveLyapunov f γ α β (x s) (y s)) =
      fun s ↦ stronglyConcaveV1 f (x s) (y s) + (γ * α / β) * stronglyConcaveV2 f β (x s) (y s) from
    funext fun s ↦ stronglyConcaveLyapunov_apply f γ α β (x s) (y s)]
  exact hv1.add (continuous_const.mul hv2)

private lemma stronglyConcave_mul_integral_jointGradNorm_sq_le {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (hbdd : BddBelow (Set.range (primalMaxVal f)))
    (htraj : IsGDADTrajectory f (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x y)
    {T : ℝ} (hT : 0 ≤ T) :
    min (stronglyConcaveAlpha Lxy / 2)
        (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2) *
      ∫ s in (0 : ℝ)..T, jointGradNorm f (x s) (y s) ^ 2 ≤
    stronglyConcaveLyapunov f (stronglyConcaveGamma Lxy μy)
      (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) (x 0) (y 0) := by
  have hLxy := hLip.lxy_pos; have hμ := hSC.μy_pos
  have hα_pos := stronglyConcaveAlpha_pos hLxy
  have hβ_pos := stronglyConcaveBeta_pos hμ
  have hprod : μy * stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy *
      stronglyConcaveBeta μy = 4 := by
    rw [stronglyConcaveGamma_def, stronglyConcaveAlpha_def, stronglyConcaveBeta_def]
    field_simp [hLxy.ne', hμ.ne']
  have hV_cont := continuous_stronglyConcaveLyapunov_along
    (γ := stronglyConcaveGamma Lxy μy) hLip htraj
  have hg_cont : Continuous fun s ↦ jointGradNorm f (x s) (y s) :=
    hLip.continuous_jointGradNorm.comp₂ htraj.continuous_x htraj.continuous_y
  have hV_nn : ∀ t ∈ Set.Icc 0 T,
      0 ≤ stronglyConcaveLyapunov f (stronglyConcaveGamma Lxy μy)
        (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) (x t) (y t) := fun t _ ↦
    stronglyConcaveLyapunov_nonneg hLip hSC hbdd hβ_pos (by linarith) (x t) (y t)
  refine mul_integral_sq_le_of_eventually_sub_le hT hV_cont.continuousOn hg_cont.continuousOn
    hV_nn fun t _ ε hε ↦ ?_
  have hκ_pos : 0 < stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy /
      stronglyConcaveBeta μy := by
    have hγ_pos := stronglyConcaveGamma_pos hLxy hμ; positivity
  have hd1 : ∀ᶠ s in 𝓝[>] t,
      ‖stronglyConcaveV1 f (x s) (y s) - stronglyConcaveV1 f (x t) (y t) -
          (s - t) • (-(1 / stronglyConcaveAlpha Lxy) *
              ‖-stronglyConcaveAlpha Lxy • gradX f (x t) (y t)‖ ^ 2 +
            (1 / stronglyConcaveBeta μy) *
              ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ ^ 2)‖ ≤
        (ε / 2) * ‖s - t‖ :=
    nhdsWithin_le_nhds ((Asymptotics.isLittleO_iff.1
      (hasDerivAt_iff_isLittleO.1 (hasDerivAt_stronglyConcaveV1 hLip htraj hα_pos hβ_pos t)))
      (half_pos hε))
  have hd2 := eventually_stronglyConcaveV2_sub_le hLip hSC htraj hβ_pos.le t
    (div_pos (half_pos hε) hκ_pos)
  have hnx : ‖-stronglyConcaveAlpha Lxy • gradX f (x t) (y t)‖ =
      stronglyConcaveAlpha Lxy * ‖gradX f (x t) (y t)‖ := by
    rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hα_pos.le]
  have hny : ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ =
      stronglyConcaveBeta μy * ‖gradY f (x t) (y t)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hβ_pos.le]
  have hdiss := stronglyConcave_pointwise_dissipation (gx := ‖gradX f (x t) (y t)‖)
    (gy := ‖gradY f (x t) (y t)‖) hLxy hμ
  rw [← hnx, ← hny] at hdiss
  have hc_le : -(stronglyConcaveAlpha Lxy / 2) * ‖gradX f (x t) (y t)‖ ^ 2 -
      (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2) * ‖gradY f (x t) (y t)‖ ^ 2 ≤
      -(min (stronglyConcaveAlpha Lxy / 2) (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2)) *
        jointGradNorm f (x t) (y t) ^ 2 := by
    rw [jointGradNorm_sq]
    have hc1 : min (stronglyConcaveAlpha Lxy / 2)
        (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2) ≤ stronglyConcaveAlpha Lxy / 2 :=
      min_le_left _ _
    have hc2 : min (stronglyConcaveAlpha Lxy / 2)
        (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2) ≤
        4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2 := min_le_right _ _
    have hx2 : 0 ≤ ‖gradX f (x t) (y t)‖ ^ 2 := sq_nonneg _
    have hy2 : 0 ≤ ‖gradY f (x t) (y t)‖ ^ 2 := sq_nonneg _
    calc -(stronglyConcaveAlpha Lxy / 2) * ‖gradX f (x t) (y t)‖ ^ 2 -
          (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2) * ‖gradY f (x t) (y t)‖ ^ 2
        ≤ -(min (stronglyConcaveAlpha Lxy / 2)
            (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2)) * ‖gradX f (x t) (y t)‖ ^ 2 -
          (min (stronglyConcaveAlpha Lxy / 2)
            (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2)) * ‖gradY f (x t) (y t)‖ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_right hc1 hx2, mul_le_mul_of_nonneg_right hc2 hy2]
      _ = -(min (stronglyConcaveAlpha Lxy / 2)
            (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2)) *
          (‖gradX f (x t) (y t)‖ ^ 2 + ‖gradY f (x t) (y t)‖ ^ 2) := by ring
  have hdiss_c := hdiss.trans hc_le
  filter_upwards [hd1, hd2, self_mem_nhdsWithin] with s hs1 hs2 hts
  have hdt : 0 < s - t := sub_pos.2 hts
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hdt.le, smul_eq_mul] at hs1
  have hv1_sub : stronglyConcaveV1 f (x s) (y s) - stronglyConcaveV1 f (x t) (y t) ≤
      (-(1 / stronglyConcaveAlpha Lxy) * ‖-stronglyConcaveAlpha Lxy • gradX f (x t) (y t)‖ ^ 2 +
        (1 / stronglyConcaveBeta μy) * ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ ^ 2 +
        ε / 2) * (s - t) := by
    linarith [(abs_le.1 hs1).2]
  have hv2_sub :
      (stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy / stronglyConcaveBeta μy) *
        (stronglyConcaveV2 f (stronglyConcaveBeta μy) (x s) (y s) -
          stronglyConcaveV2 f (stronglyConcaveBeta μy) (x t) (y t)) ≤
      (Lxy * stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy *
          ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ *
          ‖-stronglyConcaveAlpha Lxy • gradX f (x t) (y t)‖ -
        μy * stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy *
          ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ ^ 2 + ε / 2) * (s - t) := by
    have hmul := mul_le_mul_of_nonneg_left hs2 hκ_pos.le
    have hrhs :
        (stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy / stronglyConcaveBeta μy) *
          ((Lxy * stronglyConcaveBeta μy * ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ *
              ‖-stronglyConcaveAlpha Lxy • gradX f (x t) (y t)‖ -
            μy * stronglyConcaveBeta μy * ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ ^ 2 +
            (ε / 2) / (stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy /
              stronglyConcaveBeta μy)) * (s - t)) =
        (Lxy * stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy *
            ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ *
            ‖-stronglyConcaveAlpha Lxy • gradX f (x t) (y t)‖ -
          μy * stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy *
            ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ ^ 2 + ε / 2) * (s - t) := by
      have hγ_pos := stronglyConcaveGamma_pos hLxy hμ
      field_simp [hβ_pos.ne', hκ_pos.ne', hγ_pos.ne', hα_pos.ne']
    rwa [hrhs] at hmul
  have hV_diff : stronglyConcaveLyapunov f (stronglyConcaveGamma Lxy μy)
        (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) (x s) (y s) -
      stronglyConcaveLyapunov f (stronglyConcaveGamma Lxy μy)
        (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) (x t) (y t) =
      (stronglyConcaveV1 f (x s) (y s) - stronglyConcaveV1 f (x t) (y t)) +
        (stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy / stronglyConcaveBeta μy) *
          (stronglyConcaveV2 f (stronglyConcaveBeta μy) (x s) (y s) -
            stronglyConcaveV2 f (stronglyConcaveBeta μy) (x t) (y t)) := by
    rw [stronglyConcaveLyapunov_apply, stronglyConcaveLyapunov_apply]; ring
  have hsum : stronglyConcaveLyapunov f (stronglyConcaveGamma Lxy μy)
        (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) (x s) (y s) -
      stronglyConcaveLyapunov f (stronglyConcaveGamma Lxy μy)
        (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) (x t) (y t) ≤
      ((-(1 / stronglyConcaveAlpha Lxy) * ‖-stronglyConcaveAlpha Lxy • gradX f (x t) (y t)‖ ^ 2 +
          (1 / stronglyConcaveBeta μy) * ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ ^ 2 +
          Lxy * stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy *
            ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ *
            ‖-stronglyConcaveAlpha Lxy • gradX f (x t) (y t)‖ -
          μy * stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy *
            ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ ^ 2) + ε) * (s - t) := by
    rw [hV_diff]; linarith
  have hdiss_eps : -(1 / stronglyConcaveAlpha Lxy) *
        ‖-stronglyConcaveAlpha Lxy • gradX f (x t) (y t)‖ ^ 2 +
        (1 / stronglyConcaveBeta μy) * ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ ^ 2 +
        Lxy * stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy *
          ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ *
          ‖-stronglyConcaveAlpha Lxy • gradX f (x t) (y t)‖ -
        μy * stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy *
          ‖stronglyConcaveBeta μy • gradY f (x t) (y t)‖ ^ 2 + ε ≤
      -min (stronglyConcaveAlpha Lxy / 2) (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2) *
        jointGradNorm f (x t) (y t) ^ 2 + ε := by linarith
  exact hsum.trans (mul_le_mul_of_nonneg_right hdiss_eps hdt.le)

/-- **Unconditional sublinear `O(T^{-1/2})` stationarity bound** along any GDAD trajectory, valid
for all `0 < μy`, `0 < Lxy`, and `0 < T` without `ContDiff ℝ 2` or `μy ^ 2 ≤ 8 * Lxy ^ 2`
(`\label{stronglyconcave:thm}`). -/
theorem stronglyConcave_sInf_jointGradNorm_le_unconditional {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (hbdd : BddBelow (Set.range (primalMaxVal f)))
    (htraj : IsGDADTrajectory f (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x y)
    {T : ℝ} (hT : 0 < T) :
    sInf ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T) ≤
      Real.sqrt (stronglyConcaveLyapunov f (stronglyConcaveGamma Lxy μy)
        (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) (x 0) (y 0) /
        (min (stronglyConcaveAlpha Lxy / 2)
          (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2) * T)) := by
  have hLxy := hLip.lxy_pos; have hμ := hSC.μy_pos
  have hα_pos := stronglyConcaveAlpha_pos hLxy
  have hc_pos : 0 < min (stronglyConcaveAlpha Lxy / 2)
      (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2) := lt_min (by positivity) (by positivity)
  have hg_cont : Continuous fun t ↦ jointGradNorm f (x t) (y t) :=
    hLip.continuous_jointGradNorm.comp₂ htraj.continuous_x htraj.continuous_y
  exact sInf_image_Icc_le_sqrt_of_mul_integral_sq_le hT hc_pos hg_cont.continuousOn
    (fun t _ ↦ jointGradNorm_nonneg f (x t) (y t))
    (stronglyConcave_mul_integral_jointGradNorm_sq_le hLip hSC hbdd htraj hT.le)

private lemma sqrt_stronglyConcaveLyapunov_div_le
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (hbdd : BddBelow (Set.range (primalMaxVal f))) (x₀ : E₁) (y₀ : E₂) {T : ℝ} (hT : 0 < T) :
    Real.sqrt (stronglyConcaveLyapunov f (stronglyConcaveGamma Lxy μy)
        (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x₀ y₀ /
        ((stronglyConcaveAlpha Lxy / 2) * T)) ≤
      Lxy * Real.sqrt (2 * max (stronglyConcaveV1 f x₀ y₀) 0) / Real.sqrt T +
        2 * Lxy * ‖gradY f x₀ y₀‖ / Real.sqrt (μy * T) := by
  have hLxy := hLip.lxy_pos; have hμ := hSC.μy_pos
  have hα_pos := stronglyConcaveAlpha_pos hLxy
  have hβ_pos := stronglyConcaveBeta_pos hμ
  have hprod : μy * stronglyConcaveGamma Lxy μy * stronglyConcaveAlpha Lxy *
      stronglyConcaveBeta μy = 4 := by
    rw [stronglyConcaveGamma_def, stronglyConcaveAlpha_def, stronglyConcaveBeta_def]
    field_simp [hLxy.ne', hμ.ne']
  have hV₀_nn : 0 ≤ stronglyConcaveLyapunov f (stronglyConcaveGamma Lxy μy)
      (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x₀ y₀ :=
    stronglyConcaveLyapunov_nonneg hLip hSC hbdd hβ_pos (by linarith) x₀ y₀
  let a : ℝ := (2 * Lxy ^ 2 / T) * stronglyConcaveV1 f x₀ y₀
  let b : ℝ := (4 * Lxy ^ 2 * ‖gradY f x₀ y₀‖ ^ 2) / (μy * T)
  have hdiv_eq : stronglyConcaveLyapunov f (stronglyConcaveGamma Lxy μy)
      (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x₀ y₀ /
      ((stronglyConcaveAlpha Lxy / 2) * T) = a + b := by
    rw [stronglyConcaveLyapunov_apply, stronglyConcaveV2_eq_mul_norm_sq,
      stronglyConcaveGamma_def, stronglyConcaveAlpha_def, stronglyConcaveBeta_def]
    dsimp only [a, b]
    field_simp [hLxy.ne', hμ.ne', hT.ne']
  have hab : 0 ≤ a + b := by rw [← hdiv_eq]; exact div_nonneg hV₀_nn (by positivity)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  rw [hdiv_eq]
  refine (sqrt_add_le_sqrt_max_zero_add_sqrt hab hb).trans_eq ?_
  have hmax_a : max a 0 = (Lxy ^ 2 * (2 * max (stronglyConcaveV1 f x₀ y₀) 0)) / T := by
    dsimp only [a]
    have hcoeff : 0 ≤ 2 * Lxy ^ 2 / T := by positivity
    calc max (2 * Lxy ^ 2 / T * stronglyConcaveV1 f x₀ y₀) 0
        = max (2 * Lxy ^ 2 / T * stronglyConcaveV1 f x₀ y₀) ((2 * Lxy ^ 2 / T) * 0) := by
          rw [mul_zero]
      _ = (2 * Lxy ^ 2 / T) * max (stronglyConcaveV1 f x₀ y₀) 0 :=
          (mul_max_of_nonneg (stronglyConcaveV1 f x₀ y₀) 0 hcoeff).symm
      _ = (Lxy ^ 2 * (2 * max (stronglyConcaveV1 f x₀ y₀) 0)) / T := by ring
  have hsqrt_a : Real.sqrt (max a 0) =
      Lxy * Real.sqrt (2 * max (stronglyConcaveV1 f x₀ y₀) 0) / Real.sqrt T := by
    rw [hmax_a, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg Lxy),
      Real.sqrt_sq hLxy.le]
  have hsqrt_b : Real.sqrt b = 2 * Lxy * ‖gradY f x₀ y₀‖ / Real.sqrt (μy * T) := by
    have hb_eq : b = (2 * Lxy * ‖gradY f x₀ y₀‖) ^ 2 / (μy * T) := by dsimp only [b]; ring
    rw [hb_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hsqrt_a, hsqrt_b]

/-- **Attained minimum-norm `O(T^{-1/2})` stationarity bound** under `μy ^ 2 ≤ 8 * Lxy ^ 2` and
`0 < T`, without `ContDiff ℝ 2` (`\label{stronglyconcave:thm}`,
`\label{stronglyconcave:thm:rate}`). -/
theorem stronglyConcave_exists_isLeast_jointGradNorm_le {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (hbdd : BddBelow (Set.range (primalMaxVal f)))
    (htraj : IsGDADTrajectory f (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x y)
    (hμL : μy ^ 2 ≤ 8 * Lxy ^ 2) {T : ℝ} (hT : 0 < T) :
    ∃ tStar ∈ Set.Icc 0 T,
      IsLeast ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T)
        (jointGradNorm f (x tStar) (y tStar)) ∧
      jointGradNorm f (x tStar) (y tStar) ≤
        Lxy * Real.sqrt (2 * max (stronglyConcaveV1 f (x 0) (y 0)) 0) / Real.sqrt T +
          2 * Lxy * ‖gradY f (x 0) (y 0)‖ / Real.sqrt (μy * T) := by
  have hLxy := hLip.lxy_pos; have hμ := hSC.μy_pos
  have hα_pos := stronglyConcaveAlpha_pos hLxy
  have hmin_eq : min (stronglyConcaveAlpha Lxy / 2)
      (4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2) = stronglyConcaveAlpha Lxy / 2 := by
    refine min_eq_left ?_
    have hdiv : (1 / 2 : ℝ) ≤ 4 * Lxy ^ 2 / μy ^ 2 := by
      rw [div_le_div_iff₀ zero_lt_two (sq_pos_of_pos hμ)]; linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv hα_pos.le
    have h1 : (1 / 2 : ℝ) * stronglyConcaveAlpha Lxy = stronglyConcaveAlpha Lxy / 2 := by ring
    have h2 : (4 * Lxy ^ 2 / μy ^ 2) * stronglyConcaveAlpha Lxy =
        4 * Lxy ^ 2 * stronglyConcaveAlpha Lxy / μy ^ 2 := by ring
    exact h1 ▸ h2 ▸ hmul
  have hint := stronglyConcave_mul_integral_jointGradNorm_sq_le hLip hSC hbdd htraj hT.le
  rw [hmin_eq] at hint
  have hg_cont : Continuous fun t ↦ jointGradNorm f (x t) (y t) :=
    hLip.continuous_jointGradNorm.comp₂ htraj.continuous_x htraj.continuous_y
  obtain ⟨tStar, htStar, hLeast, hle⟩ := exists_isLeast_Icc_and_le_sqrt_of_mul_integral_sq_le hT
    (half_pos hα_pos) hg_cont.continuousOn (fun t _ ↦ jointGradNorm_nonneg f (x t) (y t)) hint
  exact ⟨tStar, htStar, hLeast,
    hle.trans (sqrt_stronglyConcaveLyapunov_div_le hLip hSC hbdd (x 0) (y 0) hT)⟩

/-- **Repaired sharp `O(T^{-1/2})` stationarity bound** along any GDAD trajectory under
`μy ^ 2 ≤ 8 * Lxy ^ 2` and `0 < T`, without `ContDiff ℝ 2` (`\label{stronglyconcave:thm}`,
`\label{stronglyconcave:thm:rate}`). -/
theorem stronglyConcave_sInf_jointGradNorm_le {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (hbdd : BddBelow (Set.range (primalMaxVal f)))
    (htraj : IsGDADTrajectory f (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x y)
    (hμL : μy ^ 2 ≤ 8 * Lxy ^ 2) {T : ℝ} (hT : 0 < T) :
    sInf ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T) ≤
      Lxy * Real.sqrt (2 * max (stronglyConcaveV1 f (x 0) (y 0)) 0) / Real.sqrt T +
        2 * Lxy * ‖gradY f (x 0) (y 0)‖ / Real.sqrt (μy * T) := by
  obtain ⟨_, _, hLeast, hle⟩ :=
    stronglyConcave_exists_isLeast_jointGradNorm_le hLip hSC hbdd htraj hμL hT
  rwa [hLeast.csInf_eq]

/-- Convenience corollary of `stronglyConcave_sInf_jointGradNorm_le` under the standard condition
`μy ≤ Lxy`. -/
theorem stronglyConcave_sInf_jointGradNorm_le_of_le {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (hbdd : BddBelow (Set.range (primalMaxVal f)))
    (htraj : IsGDADTrajectory f (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x y)
    (hμL : μy ≤ Lxy) {T : ℝ} (hT : 0 < T) :
    sInf ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T) ≤
      Lxy * Real.sqrt (2 * max (stronglyConcaveV1 f (x 0) (y 0)) 0) / Real.sqrt T +
        2 * Lxy * ‖gradY f (x 0) (y 0)‖ / Real.sqrt (μy * T) :=
  stronglyConcave_sInf_jointGradNorm_le hLip hSC hbdd htraj
    (by nlinarith [hSC.μy_pos, sq_nonneg Lxy]) hT

/-- When `minimaxVal f ≤ f (x 0) (y 0)` (so `0 ≤ stronglyConcaveV1 f (x 0) (y 0)`), the exact
un-guarded expression of `\label{stronglyconcave:thm:rate}` holds under `μy ^ 2 ≤ 8 * Lxy ^ 2`
and `0 < T`. -/
theorem stronglyConcave_sInf_jointGradNorm_le_of_minimaxVal_le {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (hbdd : BddBelow (Set.range (primalMaxVal f)))
    (htraj : IsGDADTrajectory f (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x y)
    (hμL : μy ^ 2 ≤ 8 * Lxy ^ 2) (hinit : minimaxVal f ≤ f (x 0) (y 0)) {T : ℝ} (hT : 0 < T) :
    sInf ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T) ≤
      Lxy * Real.sqrt (2 * stronglyConcaveV1 f (x 0) (y 0)) / Real.sqrt T +
        2 * Lxy * ‖gradY f (x 0) (y 0)‖ / Real.sqrt (μy * T) := by
  have hv1 : 0 ≤ stronglyConcaveV1 f (x 0) (y 0) := by
    rw [stronglyConcaveV1_def]; linarith
  simpa only [max_eq_left hv1] using
    stronglyConcave_sInf_jointGradNorm_le hLip hSC hbdd htraj hμL hT

/-- Canonical GDAD flow `(gdadX, gdadY)` specialization of `stronglyConcave_sInf_jointGradNorm_le`
starting at `(x₀, y₀)` (`\label{stronglyconcave:thm}`, `\label{stronglyconcave:thm:rate}`). -/
theorem stronglyConcave_sInf_jointGradNorm_gdad_le
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (hbdd : BddBelow (Set.range (primalMaxVal f))) (hμL : μy ^ 2 ≤ 8 * Lxy ^ 2)
    (x₀ : E₁) (y₀ : E₂) {T : ℝ} (hT : 0 < T) :
    sInf ((fun t ↦ jointGradNorm f
        (gdadX f (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x₀ y₀ t)
        (gdadY f (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x₀ y₀ t)) '' Set.Icc 0 T) ≤
      Lxy * Real.sqrt (2 * max (stronglyConcaveV1 f x₀ y₀) 0) / Real.sqrt T +
        2 * Lxy * ‖gradY f x₀ y₀‖ / Real.sqrt (μy * T) := by
  simpa only [gdadX_zero, gdadY_zero] using stronglyConcave_sInf_jointGradNorm_le hLip hSC hbdd
    (hLip.isGDADTrajectory_gdad (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x₀ y₀) hμL hT

/-- Explicit `O(Lxy ^ 2 * ε ^ (-2))` convergence horizon bound (`\label{table:comparison}`, Row 3):
for `0 < ε` and `0 < T`, whenever
`Lxy ^ 2 * (√(2 * max (stronglyConcaveV1 f x₀ y₀) 0) + 2 * ‖gradY f x₀ y₀‖ / √μy) ^ 2 / ε ^ 2 ≤ T`,
the canonical GDAD flow reaches an `ε`-stationary point on `[0, T]`. -/
theorem stronglyConcave_sInf_jointGradNorm_gdad_le_eps {ε T : ℝ}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConcaveY μy f)
    (hbdd : BddBelow (Set.range (primalMaxVal f))) (hμL : μy ^ 2 ≤ 8 * Lxy ^ 2)
    (x₀ : E₁) (y₀ : E₂) (hε : 0 < ε) (hT0 : 0 < T)
    (hT : Lxy ^ 2 *
        (Real.sqrt (2 * max (stronglyConcaveV1 f x₀ y₀) 0) +
          2 * ‖gradY f x₀ y₀‖ / Real.sqrt μy) ^ 2 / ε ^ 2 ≤ T) :
    sInf ((fun t ↦ jointGradNorm f
        (gdadX f (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x₀ y₀ t)
        (gdadY f (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μy) x₀ y₀ t)) '' Set.Icc 0 T) ≤
      ε := by
  have hLxy := hLip.lxy_pos; have hμ := hSC.μy_pos
  set C₀ : ℝ := Real.sqrt (2 * max (stronglyConcaveV1 f x₀ y₀) 0) +
    2 * ‖gradY f x₀ y₀‖ / Real.sqrt μy
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hrate := stronglyConcave_sInf_jointGradNorm_gdad_le hLip hSC hbdd hμL x₀ y₀ hT0
  have hrhs_eq : Lxy * Real.sqrt (2 * max (stronglyConcaveV1 f x₀ y₀) 0) / Real.sqrt T +
      2 * Lxy * ‖gradY f x₀ y₀‖ / Real.sqrt (μy * T) = Lxy * C₀ / Real.sqrt T := by
    rw [Real.sqrt_mul hμ.le]
    dsimp [C₀]
    field_simp [(Real.sqrt_pos.2 hμ).ne', (Real.sqrt_pos.2 hT0).ne']
  rw [hrhs_eq] at hrate
  have hsq : (Lxy * C₀ / ε) ^ 2 ≤ T := by
    simpa [div_pow, mul_pow] using hT
  have hsqrt : Lxy * C₀ / ε ≤ Real.sqrt T := by
    simpa [Real.sqrt_sq (div_nonneg (mul_nonneg hLxy.le hC₀_nn) hε.le)] using
      Real.sqrt_le_sqrt hsq
  have hle : Lxy * C₀ / Real.sqrt T ≤ ε := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hT0)]
    have hmul := mul_le_mul_of_nonneg_right hsqrt hε.le
    rw [div_mul_cancel₀ _ hε.ne'] at hmul
    linarith
  exact hrate.trans hle

end ConvergenceRates

/-! ### 5. Counterexample Without `μy ^ 2 ≤ 8 * Lxy ^ 2` and Coupled 2D Nonconvex Witness -/

section Witnesses

private lemma fin2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; exact (Fin.forall_fin_two (p := fun j ↦ u j = v j)).2 ⟨h0, h1⟩ i

private lemma fin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma fin2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma hasFDerivAt_fin2_coord0 (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0)
      (innerSL ℝ (WithLp.toLp 2 ![1, 0])) v := by
  rw [← show (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪WithLp.toLp 2 ![1, 0], u⟫_ℝ) = fun u ↦ u 0 by
    ext u; rw [fin2_inner]; change 1 * u 0 + 0 * u 1 = u 0; ring]
  exact (innerSL ℝ (WithLp.toLp 2 ![1, 0])).hasFDerivAt

private lemma hasFDerivAt_fin2_coord1 (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1)
      (innerSL ℝ (WithLp.toLp 2 ![0, 1])) v := by
  rw [← show (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪WithLp.toLp 2 ![0, 1], u⟫_ℝ) = fun u ↦ u 1 by
    ext u; rw [fin2_inner]; change 0 * u 0 + 1 * u 1 = u 1; ring]
  exact (innerSL ℝ (WithLp.toLp 2 ![0, 1])).hasFDerivAt

private lemma hasDerivAt_sq_real (s : ℝ) : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
  have h := HasDerivAt.mul (hasDerivAt_id' s) (hasDerivAt_id' s)
  have hfn : ((fun r : ℝ ↦ r) * (fun r : ℝ ↦ r)) = fun r : ℝ ↦ r ^ 2 := by ext r; simp [sq]
  rwa [hfn, show 1 * s + s * 1 = 2 * s by ring] at h

private lemma norm_toLp_coord0_le {c : ℝ} (hc : 0 ≤ c) (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖(WithLp.toLp 2 ![c * (u₁ 0 - u₂ 0), 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ c * ‖u₁ - u₂‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow, fin2_norm_sq, fin2_norm_sq]
  change (c * (u₁ 0 - u₂ 0)) ^ 2 + (0 : ℝ) ^ 2 ≤ c ^ 2 * ((u₁ - u₂) 0 ^ 2 + (u₁ - u₂) 1 ^ 2)
  have heq : (u₁ - u₂) 0 = u₁ 0 - u₂ 0 := rfl
  rw [heq]; nlinarith [sq_nonneg c, sq_nonneg ((u₁ - u₂) 1)]

private lemma norm_toLp_coord1_le {c : ℝ} (hc : 0 ≤ c) (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖(WithLp.toLp 2 ![0, c * (u₁ 1 - u₂ 1)] : EuclideanSpace ℝ (Fin 2))‖ ≤ c * ‖u₁ - u₂‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow, fin2_norm_sq, fin2_norm_sq]
  change (0 : ℝ) ^ 2 + (c * (u₁ 1 - u₂ 1)) ^ 2 ≤ c ^ 2 * ((u₁ - u₂) 0 ^ 2 + (u₁ - u₂) 1 ^ 2)
  have heq : (u₁ - u₂) 1 = u₁ 1 - u₂ 1 := rfl
  rw [heq]; nlinarith [sq_nonneg c, sq_nonneg ((u₁ - u₂) 0)]

private lemma thm3_counterexample_saddle_props :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → E → ℝ := fun x y ↦
      (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 100 : ℝ) * x 0 * y 0 - y 0 ^ 2 +
        (1 / 2 : ℝ) * x 1 ^ 2 - y 1 ^ 2
    (∀ x y : E, gradX f x y = WithLp.toLp 2 ![x 0 + (1 / 100 : ℝ) * y 0, x 1]) ∧
    (∀ x y : E, gradY f x y = WithLp.toLp 2 ![(1 / 100 : ℝ) * x 0 - 2 * y 0, -2 * y 1]) ∧
    HasBlockLipschitzGrad 1 2 (1 / 100) f ∧
    SatisfiesStronglyConcaveY 2 f ∧
    BddBelow (Set.range (primalMaxVal f)) ∧
    minimaxVal f = 0 ∧
    (∃ x y₁ y₂ : E, gradX f x y₁ ≠ gradX f x y₂) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → E → ℝ := fun x y ↦
    (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 100 : ℝ) * x 0 * y 0 - y 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 - y 1 ^ 2
  let gx : E → E → E := fun x y ↦ WithLp.toLp 2 ![x 0 + (1 / 100 : ℝ) * y 0, x 1]
  let gy : E → E → E := fun x y ↦ WithLp.toLp 2 ![(1 / 100 : ℝ) * x 0 - 2 * y 0, -2 * y 1]
  have hfdx : ∀ x y : E, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x := fun x y ↦ by
    have h0 := ((hasDerivAt_sq_real (x 0)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt x
      (hasFDerivAt_fin2_coord0 x)
    have h0' := (hasFDerivAt_fin2_coord0 x).const_mul ((1 / 100 : ℝ) * y 0)
    have h1 := ((hasDerivAt_sq_real (x 1)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt x
      (hasFDerivAt_fin2_coord1 x)
    have hfn : (fun x' ↦ f x' y) = fun x' ↦
        ((1 / 2 : ℝ) * x' 0 ^ 2 + ((1 / 100 : ℝ) * y 0) * x' 0 + (1 / 2 : ℝ) * x' 1 ^ 2) -
          (y 0 ^ 2 + y 1 ^ 2) := by ext x'; dsimp [f]; ring
    rw [hfn]
    refine (((h0.add h0').add h1).sub_const _).congr_fderiv ?_
    ext u; simp only [add_apply, smul_apply, innerSL_apply_apply]
    rw [fin2_inner, fin2_inner, fin2_inner]
    change (1 / 2 * (2 * x 0)) * (1 * u 0 + 0 * u 1) +
        (1 / 100 * y 0) * (1 * u 0 + 0 * u 1) +
        (1 / 2 * (2 * x 1)) * (0 * u 0 + 1 * u 1) =
      (x 0 + 1 / 100 * y 0) * u 0 + x 1 * u 1
    ring
  have hfdy : ∀ x y : E, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y := fun x y ↦ by
    have h0 := (hasFDerivAt_fin2_coord0 y).const_mul ((1 / 100 : ℝ) * x 0)
    have h0' := (hasDerivAt_sq_real (y 0)).comp_hasFDerivAt y (hasFDerivAt_fin2_coord0 y)
    have h1 := (hasDerivAt_sq_real (y 1)).comp_hasFDerivAt y (hasFDerivAt_fin2_coord1 y)
    have hfn : f x = fun y' ↦
        ((1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2) +
          (((1 / 100 : ℝ) * x 0) * y' 0 - y' 0 ^ 2 - y' 1 ^ 2) := by ext y'; dsimp [f]; ring
    rw [hfn]
    refine (((h0.sub h0').sub h1).const_add _).congr_fderiv ?_
    ext u; simp only [sub_apply, smul_apply, innerSL_apply_apply]
    rw [fin2_inner, fin2_inner, fin2_inner]
    change (1 / 100 * x 0) * (1 * u 0 + 0 * u 1) - 2 * y 0 * (1 * u 0 + 0 * u 1) -
        2 * y 1 * (0 * u 0 + 1 * u 1) =
      (1 / 100 * x 0 - 2 * y 0) * u 0 + -2 * y 1 * u 1
    ring
  have hgx_eq : ∀ x y : E, gradX f x y = gx x y := fun x y ↦
    gradX_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfdx x y))
  have hgy_eq : ∀ x y : E, gradY f x y = gy x y := fun x y ↦
    gradY_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfdy x y))
  have hLip : HasBlockLipschitzGrad 1 2 (1 / 100) f := hasBlockLipschitzGrad_iff.2
    ⟨one_pos, two_pos, by norm_num, fun x y ↦
      ⟨(hfdx x y).differentiableAt, (hfdy x y).differentiableAt⟩,
      fun x₁ x₂ y₁ y₂ ↦ by
        rw [hgx_eq, hgx_eq, show gx x₁ y₁ - gx x₂ y₂ =
          (x₁ - x₂) + WithLp.toLp 2 ![(1 / 100 : ℝ) * (y₁ 0 - y₂ 0), 0] from
          fin2_ext (by change (x₁ 0 + 1 / 100 * y₁ 0) - (x₂ 0 + 1 / 100 * y₂ 0) =
            (x₁ 0 - x₂ 0) + 1 / 100 * (y₁ 0 - y₂ 0); ring)
            (by change x₁ 1 - x₂ 1 = (x₁ 1 - x₂ 1) + 0; ring)]
        exact (norm_add_le _ _).trans (by
          linarith [norm_toLp_coord0_le (by norm_num : (0 : ℝ) ≤ 1 / 100) y₁ y₂]),
      fun x₁ x₂ y₁ y₂ ↦ by
        rw [hgy_eq, hgy_eq, show gy x₁ y₁ - gy x₂ y₂ =
          WithLp.toLp 2 ![(1 / 100 : ℝ) * (x₁ 0 - x₂ 0), 0] + (-2 : ℝ) • (y₁ - y₂) from
          fin2_ext (by change (1 / 100 * x₁ 0 - 2 * y₁ 0) - (1 / 100 * x₂ 0 - 2 * y₂ 0) =
            1 / 100 * (x₁ 0 - x₂ 0) + -2 * (y₁ 0 - y₂ 0); ring)
            (by change -2 * y₁ 1 - -2 * y₂ 1 = 0 + -2 * (y₁ 1 - y₂ 1); ring)]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]; norm_num
        linarith [norm_toLp_coord0_le (by norm_num : (0 : ℝ) ≤ 1 / 100) x₁ x₂]⟩
  have hSC : SatisfiesStronglyConcaveY 2 f :=
    (satisfiesStronglyConcaveY_iff_tangent_le hLip).2 ⟨two_pos, fun x y₁ y₂ ↦ by
      rw [hgy_eq, fin2_inner, fin2_norm_sq]
      change f x y₁ - f x y₂ - (((1 / 100 : ℝ) * x 0 - 2 * y₂ 0) * (y₁ 0 - y₂ 0) +
        -2 * y₂ 1 * (y₁ 1 - y₂ 1)) ≤ -(2 / 2 : ℝ) * ((y₁ 0 - y₂ 0) ^ 2 + (y₁ 1 - y₂ 1) ^ 2)
      dsimp [f]; linarith⟩
  have hmax_y : ∀ x : E, (WithLp.toLp 2 ![(1 / 200 : ℝ) * x 0, 0] : E) ∈ argmaxSet f x := fun x ↦
    mem_argmaxSet_iff.2 fun y ↦ by
      change f x y ≤ (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 100 : ℝ) * x 0 * ((1 / 200 : ℝ) * x 0) -
        ((1 / 200 : ℝ) * x 0) ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 - 0 ^ 2
      dsimp [f]; nlinarith [sq_nonneg (y 0 - (1 / 200 : ℝ) * x 0), sq_nonneg (y 1)]
  have hprimal : ∀ x : E,
      primalMaxVal f x = (20001 / 40000 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 := fun x ↦ by
    rw [primalMaxVal_eq_of_mem_argmaxSet (hmax_y x)]
    change (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 100 : ℝ) * x 0 * ((1 / 200 : ℝ) * x 0) -
      ((1 / 200 : ℝ) * x 0) ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 - 0 ^ 2 = _
    ring
  have hbdd : BddBelow (Set.range (primalMaxVal f)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; rw [hprimal x]; positivity⟩
  have hminimax : minimaxVal f = 0 := by
    rw [minimaxVal_def]; refine IsLeast.csInf_eq ⟨⟨0, ?_⟩, ?_⟩
    · rw [hprimal 0]; change (20001 / 40000 : ℝ) * 0 ^ 2 + (1 / 2 : ℝ) * 0 ^ 2 = 0; ring
    · rintro _ ⟨x, rfl⟩; rw [hprimal x]; positivity
  have hcoupled : ∃ x y₁ y₂ : E, gradX f x y₁ ≠ gradX f x y₂ := by
    refine ⟨0, 0, WithLp.toLp 2 ![1, 0], fun h ↦ ?_⟩
    have h0 := congr_arg (fun u : E ↦ u 0) h; rw [hgx_eq, hgx_eq] at h0
    change (0 : ℝ) + (1 / 100 : ℝ) * 0 = 0 + (1 / 100 : ℝ) * 1 at h0; norm_num at h0
  exact ⟨hgx_eq, hgy_eq, hLip, hSC, hbdd, hminimax, hcoupled⟩

/-- **Counterexample to the un-conditioned printed bound `\label{stronglyconcave:thm:rate}` when
`μy ^ 2 > 8 * Lxy ^ 2`**: on `EuclideanSpace ℝ (Fin 2)` with `Lx = 1`, `Ly = 2`, `Lxy = 1 / 100`,
and `μy = 2`, there exist a coupled smooth strongly concave saddle `f` with `minimaxVal f = 0` and
initial state `(x₀, y₀)` with `0 < stronglyConcaveV1 f x₀ y₀` for which the GDAD trajectory violates
the printed bound at `T = 1`. -/
theorem exists_stronglyConcave_printed_thm3_false_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ y₀ : EuclideanSpace ℝ (Fin 2)),
      HasBlockLipschitzGrad 1 2 (1 / 100) f ∧
      SatisfiesStronglyConcaveY 2 f ∧
      BddBelow (Set.range (primalMaxVal f)) ∧
      (∃ x y₁ y₂, gradX f x y₁ ≠ gradX f x y₂) ∧
      0 < stronglyConcaveV1 f x₀ y₀ ∧
      ¬ (sInf ((fun t ↦ jointGradNorm f
            (gdadX f (stronglyConcaveAlpha (1 / 100)) (stronglyConcaveBeta 2) x₀ y₀ t)
            (gdadY f (stronglyConcaveAlpha (1 / 100)) (stronglyConcaveBeta 2) x₀ y₀ t)) ''
          Set.Icc 0 1) ≤
        (1 / 100 : ℝ) * Real.sqrt (2 * stronglyConcaveV1 f x₀ y₀) / Real.sqrt 1 +
          2 * (1 / 100 : ℝ) * ‖gradY f x₀ y₀‖ / Real.sqrt (2 * 1)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → E → ℝ := fun x y ↦
    (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 100 : ℝ) * x 0 * y 0 - y 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 - y 1 ^ 2
  let x₀ : E := WithLp.toLp 2 ![0, 2]
  let y₀ : E := WithLp.toLp 2 ![0, 1]
  obtain ⟨hgx_eq, hgy_eq, hLip, hSC, hbdd, hminimax, hcoupled⟩ := thm3_counterexample_saddle_props
  refine ⟨f, x₀, y₀, ?_⟩
  have hv1_eq : stronglyConcaveV1 f x₀ y₀ = 1 := by
    rw [stronglyConcaveV1_def, hminimax]
    change ((1 / 2 : ℝ) * 0 ^ 2 + (1 / 100 : ℝ) * 0 * 0 - 0 ^ 2 + (1 / 2 : ℝ) * 2 ^ 2 - 1 ^ 2) -
      0 = 1
    norm_num
  refine ⟨hLip, hSC, hbdd, hcoupled, by linarith, ?_⟩
  set α := stronglyConcaveAlpha (1 / 100)
  set β := stronglyConcaveBeta 2
  have hα_val : α = 10000 := by dsimp [α]; rw [stronglyConcaveAlpha_def]; norm_num
  have hβ_val : β = 1 := by dsimp [β]; rw [stronglyConcaveBeta_def]; norm_num
  let xCurve : ℝ → E := fun t ↦ (2 * Real.exp (-10000 * t)) • WithLp.toLp 2 ![0, 1]
  let yCurve : ℝ → E := fun t ↦ Real.exp (-2 * t) • WithLp.toLp 2 ![0, 1]
  have hx0_eq : xCurve 0 = x₀ :=
    fin2_ext (by change (2 * Real.exp (-10000 * 0)) * 0 = 0; simp)
      (by change (2 * Real.exp (-10000 * 0)) * 1 = 2; simp)
  have hy0_eq : yCurve 0 = y₀ :=
    fin2_ext (by change Real.exp (-2 * 0) * 0 = 0; simp)
      (by change Real.exp (-2 * 0) * 1 = 1; simp)
  have htraj : IsGDADTrajectory f α β xCurve yCurve := fun t ↦ by
    have hexp_x : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (-10000 * s))
        (-20000 * Real.exp (-10000 * t)) t := by
      have hd := (((hasDerivAt_id' t).const_mul (-10000 : ℝ)).exp).const_mul (2 : ℝ)
      exact hd.congr_deriv (by ring)
    have hexp_y : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      have hd := ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
      exact hd.congr_deriv (by ring)
    refine ⟨(hexp_x.smul_const (WithLp.toLp 2 ![0, 1])).congr_deriv ?_,
      (hexp_y.smul_const (WithLp.toLp 2 ![0, 1])).congr_deriv ?_⟩
    · rw [hgx_eq, hα_val]
      exact fin2_ext
        (by change (-20000 * Real.exp (-10000 * t)) * 0 =
          -10000 * ((2 * Real.exp (-10000 * t)) * 0 + 1 / 100 * (Real.exp (-2 * t) * 0)); ring)
        (by change (-20000 * Real.exp (-10000 * t)) * 1 =
          -10000 * ((2 * Real.exp (-10000 * t)) * 1); ring)
    · rw [hgy_eq, hβ_val]
      exact fin2_ext
        (by change (-2 * Real.exp (-2 * t)) * 0 =
          1 * (1 / 100 * ((2 * Real.exp (-10000 * t)) * 0) - 2 * (Real.exp (-2 * t) * 0)); ring)
        (by change (-2 * Real.exp (-2 * t)) * 1 = 1 * (-2 * (Real.exp (-2 * t) * 1)); ring)
  have hlow_sInf : (1 / 4 : ℝ) ≤ sInf ((fun t ↦ jointGradNorm f
      (gdadX f α β x₀ y₀ t) (gdadY f α β x₀ y₀ t)) '' Set.Icc 0 1) := by
    refine le_csInf ((nonempty_Icc.2 zero_le_one).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hxt, hyt⟩ := hLip.eq_gdad_of_isGDADTrajectory htraj t
    rw [hx0_eq, hy0_eq] at hxt hyt
    change 1 / 4 ≤ jointGradNorm f (gdadX f α β x₀ y₀ t) (gdadY f α β x₀ y₀ t)
    rw [← hxt, ← hyt]
    have hgy_norm : 2 * Real.exp (-2 * t) ≤ ‖gradY f (xCurve t) (yCurve t)‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hgy_eq, fin2_norm_sq]
      change (2 * Real.exp (-2 * t)) ^ 2 ≤
        (1 / 100 * ((2 * Real.exp (-10000 * t)) * 0) - 2 * (Real.exp (-2 * t) * 0)) ^ 2 +
          (-2 * (Real.exp (-2 * t) * 1)) ^ 2
      linarith
    have hexp_ge : (1 / 8 : ℝ) < Real.exp (-2) := by
      have he1 : Real.exp 1 < 14 / 5 := Real.exp_one_lt_d9.trans (by norm_num)
      have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have he2 : Real.exp 2 < 8 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
      simpa using he2
    have hexp_mono : Real.exp (-2) ≤ Real.exp (-2 * t) :=
      Real.exp_le_exp.2 (by linarith [ht.2])
    have hjoint := norm_gradY_le_jointGradNorm f (xCurve t) (yCurve t)
    linarith
  have hgy0_norm : ‖gradY f x₀ y₀‖ = 2 := by
    have hsq : ‖gradY f x₀ y₀‖ ^ 2 = 2 ^ 2 := by
      rw [hgy_eq, fin2_norm_sq]
      change ((1 / 100 : ℝ) * 0 - 2 * 0) ^ 2 + (-2 * 1 : ℝ) ^ 2 = 2 ^ 2
      norm_num
    nlinarith [norm_nonneg (gradY f x₀ y₀)]
  have hrhs_lt : (1 / 100 : ℝ) * Real.sqrt (2 * stronglyConcaveV1 f x₀ y₀) / Real.sqrt 1 +
      2 * (1 / 100 : ℝ) * ‖gradY f x₀ y₀‖ / Real.sqrt (2 * 1) < 1 / 4 := by
    rw [hv1_eq, hgy0_norm, mul_one, Real.sqrt_one, div_one]
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hdiv_sqrt2 : (4 : ℝ) / Real.sqrt 2 = 2 * Real.sqrt 2 := by
      rw [div_eq_iff (Real.sqrt_pos.2 two_pos).ne', mul_assoc, Real.mul_self_sqrt zero_le_two]
      norm_num
    have heq : (1 / 100 : ℝ) * Real.sqrt 2 + 2 * (1 / 100 : ℝ) * 2 / Real.sqrt 2 =
        (3 / 100 : ℝ) * Real.sqrt 2 := by
      rw [show 2 * (1 / 100 : ℝ) * 2 / Real.sqrt 2 = (1 / 100 : ℝ) * (4 / Real.sqrt 2) by ring,
        hdiv_sqrt2]
      ring
    linarith
  exact not_le.2 (hrhs_lt.trans_le hlow_sInf)

/-- **Coupled 2D nonconvex–strongly concave witness** satisfying `¬ ConvexOn ℝ Set.univ (f · 0)`,
genuine gradient coupling `∃ x y₁ y₂, gradX f x y₁ ≠ gradX f x y₂`,
`HasBlockLipschitzGrad 8 2 2`, `SatisfiesStronglyConcaveY 2` (with `2 ^ 2 ≤ 8 * 2 ^ 2`), and
`BddBelow (Set.range (primalMaxVal f))`. -/
theorem exists_nonconvex_stronglyConcave_witness_fin_two :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      ¬ ConvexOn ℝ Set.univ (fun x ↦ f x 0) ∧
      (∃ x y₁ y₂, gradX f x y₁ ≠ gradX f x y₂) ∧
      HasBlockLipschitzGrad 8 2 2 f ∧
      SatisfiesStronglyConcaveY 2 f ∧
      BddBelow (Set.range (primalMaxVal f)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → E → ℝ := fun x y ↦
    TauCeti.plNonconvexWitness (x 0) + x 1 ^ 2 + 2 * x 1 * y 1 - y 0 ^ 2 - y 1 ^ 2
  let dpl : ℝ → ℝ := fun t ↦ 2 * t + 3 * Real.sin (2 * t)
  let gx : E → E → E := fun x y ↦ WithLp.toLp 2 ![dpl (x 0), 2 * x 1 + 2 * y 1]
  let gy : E → E → E := fun x y ↦ WithLp.toLp 2 ![-2 * y 0, 2 * x 1 - 2 * y 1]
  refine ⟨f, ?_⟩
  have hnonconv : ¬ ConvexOn ℝ Set.univ (fun x ↦ f x 0) := fun hconv ↦ by
    refine TauCeti.not_convexOn_plNonconvexWitness ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    let u₁ : E := WithLp.toLp 2 ![t₁, 0]
    let u₂ : E := WithLp.toLp 2 ![t₂, 0]
    have hineq := hconv.2 (mem_univ u₁) (mem_univ u₂) ha hb hab
    have heval : ∀ u : E, u 1 = 0 → f u 0 = TauCeti.plNonconvexWitness (u 0) := fun u hu1 ↦ by
      dsimp [f]; rw [hu1]; change _ + 0 ^ 2 + 2 * 0 * 0 - 0 ^ 2 - 0 ^ 2 = _; ring
    change f (a • u₁ + b • u₂) 0 ≤ a * f u₁ 0 + b * f u₂ 0 at hineq
    rw [heval (a • u₁ + b • u₂) (by change a * 0 + b * 0 = 0; ring),
      heval u₁ rfl, heval u₂ rfl] at hineq
    have hu0 : (a • u₁ + b • u₂) 0 = a * t₁ + b * t₂ := by
      change a * t₁ + b * t₂ = a * t₁ + b * t₂; rfl
    have hu10 : u₁ 0 = t₁ := rfl
    have hu20 : u₂ 0 = t₂ := rfl
    rw [hu0, hu10, hu20] at hineq
    simpa only [smul_eq_mul] using hineq
  have hfdx : ∀ x y : E, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x := fun x y ↦ by
    have h0 := (TauCeti.hasDerivAt_plNonconvexWitness (x 0)).comp_hasFDerivAt x
      (hasFDerivAt_fin2_coord0 x)
    have h1 := (hasDerivAt_sq_real (x 1)).comp_hasFDerivAt x (hasFDerivAt_fin2_coord1 x)
    have h1' := (hasFDerivAt_fin2_coord1 x).const_mul (2 * y 1)
    have hfn : (fun x' ↦ f x' y) = fun x' ↦
        (TauCeti.plNonconvexWitness (x' 0) + x' 1 ^ 2 + (2 * y 1) * x' 1) -
          (y 0 ^ 2 + y 1 ^ 2) := by ext x'; dsimp [f]; ring
    rw [hfn]
    refine (((h0.add h1).add h1').sub_const _).congr_fderiv ?_
    ext u
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [fin2_inner, fin2_inner, fin2_inner]
    change dpl (x 0) * (1 * u 0 + 0 * u 1) + 2 * x 1 * (0 * u 0 + 1 * u 1) +
        2 * y 1 * (0 * u 0 + 1 * u 1) = dpl (x 0) * u 0 + (2 * x 1 + 2 * y 1) * u 1
    ring
  have hfdy : ∀ x y : E, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y := fun x y ↦ by
    have h0 := (hasDerivAt_sq_real (y 0)).comp_hasFDerivAt y (hasFDerivAt_fin2_coord0 y)
    have h1 := (hasFDerivAt_fin2_coord1 y).const_mul (2 * x 1)
    have h1' := (hasDerivAt_sq_real (y 1)).comp_hasFDerivAt y (hasFDerivAt_fin2_coord1 y)
    have hfn : f x = fun y' ↦
        (TauCeti.plNonconvexWitness (x 0) + x 1 ^ 2) +
          ((2 * x 1) * y' 1 - y' 0 ^ 2 - y' 1 ^ 2) := by ext y'; dsimp [f]; ring
    rw [hfn]
    refine (((h1.sub h0).sub h1').const_add _).congr_fderiv ?_
    ext u
    simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [fin2_inner, fin2_inner, fin2_inner]
    change 2 * x 1 * (0 * u 0 + 1 * u 1) - 2 * y 0 * (1 * u 0 + 0 * u 1) -
        2 * y 1 * (0 * u 0 + 1 * u 1) = -2 * y 0 * u 0 + (2 * x 1 - 2 * y 1) * u 1
    ring
  have hgx_eq : ∀ x y : E, gradX f x y = gx x y := fun x y ↦
    gradX_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfdx x y))
  have hgy_eq : ∀ x y : E, gradY f x y = gy x y := fun x y ↦
    gradY_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfdy x y))
  have hdpl_lip : ∀ t₁ t₂ : ℝ, |dpl t₁ - dpl t₂| ≤ 8 * |t₁ - t₂| := fun t₁ t₂ ↦ by
    have hsin := Real.abs_sin_sub_sin_le (2 * t₁) (2 * t₂)
    rw [show 2 * t₁ - 2 * t₂ = 2 * (t₁ - t₂) by ring, abs_mul,
      abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] at hsin
    calc |dpl t₁ - dpl t₂|
        = |2 * (t₁ - t₂) + 3 * (Real.sin (2 * t₁) - Real.sin (2 * t₂))| := by dsimp [dpl]; ring_nf
      _ ≤ |2 * (t₁ - t₂)| + |3 * (Real.sin (2 * t₁) - Real.sin (2 * t₂))| := abs_add_le _ _
      _ = 2 * |t₁ - t₂| + 3 * |Real.sin (2 * t₁) - Real.sin (2 * t₂)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      _ ≤ 8 * |t₁ - t₂| := by linarith
  have hLip : HasBlockLipschitzGrad 8 2 2 f := hasBlockLipschitzGrad_iff.2
    ⟨by norm_num, two_pos, two_pos, fun x y ↦
      ⟨(hfdx x y).differentiableAt, (hfdy x y).differentiableAt⟩,
      fun x₁ x₂ y₁ y₂ ↦ by
        let dxVec : E := WithLp.toLp 2 ![dpl (x₁ 0) - dpl (x₂ 0), 2 * (x₁ 1 - x₂ 1)]
        rw [hgx_eq, hgx_eq, show gx x₁ y₁ - gx x₂ y₂ =
          dxVec + WithLp.toLp 2 ![0, 2 * (y₁ 1 - y₂ 1)] from
          fin2_ext (by change dpl (x₁ 0) - dpl (x₂ 0) = (dpl (x₁ 0) - dpl (x₂ 0)) + 0; ring)
            (by change (2 * x₁ 1 + 2 * y₁ 1) - (2 * x₂ 1 + 2 * y₂ 1) =
              2 * (x₁ 1 - x₂ 1) + 2 * (y₁ 1 - y₂ 1); ring)]
        have hdx_le : ‖dxVec‖ ≤ 8 * ‖x₁ - x₂‖ := by
          refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg _))
          rw [mul_pow, fin2_norm_sq, fin2_norm_sq]
          have h0 := pow_le_pow_left₀ (abs_nonneg _) (hdpl_lip (x₁ 0) (x₂ 0)) 2
          rw [sq_abs, mul_pow, sq_abs, show x₁ 0 - x₂ 0 = (x₁ - x₂) 0 from rfl] at h0
          change (dpl (x₁ 0) - dpl (x₂ 0)) ^ 2 + (2 * (x₁ 1 - x₂ 1)) ^ 2 ≤
            8 ^ 2 * ((x₁ - x₂) 0 ^ 2 + (x₁ - x₂) 1 ^ 2)
          have h1 : (x₁ - x₂) 1 = x₁ 1 - x₂ 1 := rfl
          rw [h1]; nlinarith [sq_nonneg (x₁ 1 - x₂ 1)]
        exact (norm_add_le _ _).trans
          (add_le_add hdx_le (norm_toLp_coord1_le zero_le_two y₁ y₂)),
      fun x₁ x₂ y₁ y₂ ↦ by
        rw [hgy_eq, hgy_eq, show gy x₁ y₁ - gy x₂ y₂ =
          WithLp.toLp 2 ![0, 2 * (x₁ 1 - x₂ 1)] + (-2 : ℝ) • (y₁ - y₂) from
          fin2_ext (by change -2 * y₁ 0 - -2 * y₂ 0 = 0 + -2 * (y₁ 0 - y₂ 0); ring)
            (by change (2 * x₁ 1 - 2 * y₁ 1) - (2 * x₂ 1 - 2 * y₂ 1) =
              2 * (x₁ 1 - x₂ 1) + -2 * (y₁ 1 - y₂ 1); ring)]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]; norm_num
        linarith [norm_toLp_coord1_le zero_le_two x₁ x₂]⟩
  have hSC : SatisfiesStronglyConcaveY 2 f :=
    (satisfiesStronglyConcaveY_iff_tangent_le hLip).2 ⟨two_pos, fun x y₁ y₂ ↦ by
      rw [hgy_eq, fin2_inner, fin2_norm_sq]
      change f x y₁ - f x y₂ - (-2 * y₂ 0 * (y₁ 0 - y₂ 0) + (2 * x 1 - 2 * y₂ 1) * (y₁ 1 - y₂ 1)) ≤
        -(2 / 2 : ℝ) * ((y₁ 0 - y₂ 0) ^ 2 + (y₁ 1 - y₂ 1) ^ 2)
      dsimp [f]; linarith⟩
  have hcoupled : ∃ x y₁ y₂ : E, gradX f x y₁ ≠ gradX f x y₂ := by
    refine ⟨0, 0, WithLp.toLp 2 ![0, 1], fun h ↦ ?_⟩
    have h1 := congr_arg (fun u : E ↦ u 1) h
    rw [hgx_eq, hgx_eq] at h1
    change 2 * (0 : ℝ) + 2 * 0 = 2 * 0 + 2 * 1 at h1
    norm_num at h1
  have hbdd : BddBelow (Set.range (primalMaxVal f)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hle := le_primalMaxVal_of_bddAbove (hSC.bddAbove hLip x) (WithLp.toLp 2 ![0, x 1])
    have hfx : 0 ≤ f x (WithLp.toLp 2 ![0, x 1]) := by
      change 0 ≤ TauCeti.plNonconvexWitness (x 0) + x 1 ^ 2 + 2 * x 1 * x 1 - 0 ^ 2 - x 1 ^ 2
      linarith [TauCeti.plNonconvexWitness_nonneg (x 0), sq_nonneg (x 1)]
    exact hfx.trans hle
  exact ⟨hnonconv, hcoupled, hLip, hSC, hbdd⟩

end Witnesses

end Papers.arxiv_2112_09579
end
