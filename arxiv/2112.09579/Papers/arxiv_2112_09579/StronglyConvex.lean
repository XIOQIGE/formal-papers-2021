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

public import Papers.arxiv_2112_09579.StronglyConcave

import PaperLib.Optimization.Minimax.DanskinEnvelope

/-!
# Strongly Convex–Nonconcave Min-Max Dynamics and Sublinear Stationarity Convergence

Continuous-time convergence rate analysis of two-time-scale gradient descent-ascent dynamics (GDAD)
for strongly convex–nonconcave min-max problems on complete real inner product spaces, adapting
Subsection 3.4, Subsection 4.4, and Row 4 of Table 1 of Thinh T. Doan, *Convergence Rates of
Two-Time-Scale Gradient Descent-Ascent Dynamics for Solving Nonconvex Min-Max Problems*
(`arXiv:2112.09579v1`).

## Main declarations

* `Papers.arxiv_2112_09579.SatisfiesStronglyConvexX` (`satisfiesStronglyConvexX_def`,
  `satisfiesStronglyConvexX_iff`, `satisfiesStronglyConcaveY_swap_neg`, `primalMaxVal_swap_neg`,
  `minimaxVal_swap_neg`, `bddBelow_primalMaxVal_swap_neg_iff`,
  `satisfiesStronglyConvexX_iff_tangent_ge`, `SatisfiesStronglyConvexX.sub_sub_inner_gradX_ge`,
  `SatisfiesStronglyConvexX.existsUnique_argmin`, `SatisfiesStronglyConvexX.nonempty_argminSet`,
  `SatisfiesStronglyConvexX.bddBelow`, `SatisfiesStronglyConvexX.two_mul_sub_le_norm_gradX_sq`),
  `Papers.arxiv_2112_09579.not_bddAbove_uncurry_of_stronglyConvexX`: fiberwise `μx`-strong
  convexity in `x`, player-swap duality `(fun y x ↦ -f x y)` with `SatisfiesStronglyConcaveY`,
  first-order tangent characterization, unique fiberwise minimizers, gradient dominance, and
  unboundedness above of `Function.uncurry f` on nontrivial primal spaces.
* `Papers.arxiv_2112_09579.stronglyConvexV1`, `Papers.arxiv_2112_09579.stronglyConvexV2`,
  `Papers.arxiv_2112_09579.stronglyConvexLyapunov` (`stronglyConvexV1_nonneg`,
  `stronglyConvexLyapunov_nonneg`): maximin-referenced Lyapunov potentials and unconditional
  global nonnegativity under `1 ≤ μx * γ * α * β`.
* `Papers.arxiv_2112_09579.eventually_stronglyConvexV1_sub_le`,
  `Papers.arxiv_2112_09579.deriv_stronglyConvexV1_le_of_hasDerivAt`,
  `Papers.arxiv_2112_09579.deriv_stronglyConvexV1_le_of_differentiableAt`,
  `Papers.arxiv_2112_09579.differentiableAt_stronglyConvexV1_of_contDiff`,
  `Papers.arxiv_2112_09579.deriv_stronglyConvexV1_le_of_contDiff`,
  `Papers.arxiv_2112_09579.hasDerivAt_stronglyConvexV2`,
  `Papers.arxiv_2112_09579.deriv_stronglyConvexV2_le`: `C¹`-only right-slope dissipation bound
  for `V₁`, classical and `C²` derivative corollaries, and slow-potential time derivative for
  `V₂`.
* `Papers.arxiv_2112_09579.stronglyConvexGamma`, `Papers.arxiv_2112_09579.stronglyConvexAlpha`,
  `Papers.arxiv_2112_09579.stronglyConvexBeta`,
  `Papers.arxiv_2112_09579.stronglyConvex_sInf_jointGradNorm_le_unconditional`,
  `Papers.arxiv_2112_09579.stronglyConvex_exists_isLeast_jointGradNorm_le`,
  `Papers.arxiv_2112_09579.stronglyConvex_sInf_jointGradNorm_le`,
  `Papers.arxiv_2112_09579.stronglyConvex_sInf_jointGradNorm_le_of_le`,
  `Papers.arxiv_2112_09579.stronglyConvex_sInf_jointGradNorm_le_of_le_maximinVal`,
  `Papers.arxiv_2112_09579.stronglyConvex_sInf_jointGradNorm_gdad_le`,
  `Papers.arxiv_2112_09579.stronglyConvex_sInf_jointGradNorm_gdad_le_eps`: step sizes,
  unconditional and sharp `O(T^{-1/2})` stationarity rates, and `O(Lxy ^ 2 * ε ^ (-2))` horizon.
* `Papers.arxiv_2112_09579.exists_stronglyConvex_printed_thm4_v1_false_fin_two`,
  `Papers.arxiv_2112_09579.exists_stronglyConvex_printed_thm4_regime_false_fin_two`,
  `Papers.arxiv_2112_09579.exists_stronglyConvex_nonconcave_witness_fin_two`: 2D
  counterexamples to the `V₁`-swapped numerator and to omitting `μx ^ 2 ≤ 8 * Lxy ^ 2`, plus a
  coupled 2D witness.

## Source correspondence

* `\label{subsec:stronglyconvex}`, `\label{assump:stronglyconvex}`,
  `\label{assump:stronglyconvex:ineq}` (`strongly_convex.tex`): `SatisfiesStronglyConvexX`,
  `satisfiesStronglyConcaveY_swap_neg`, `satisfiesStronglyConvexX_iff_tangent_ge`,
  `SatisfiesStronglyConvexX.sub_sub_inner_gradX_ge`,
  `SatisfiesStronglyConvexX.existsUnique_argmin`, `SatisfiesStronglyConvexX.nonempty_argminSet`,
  `SatisfiesStronglyConvexX.bddBelow`, `SatisfiesStronglyConvexX.two_mul_sub_le_norm_gradX_sq`,
  `not_bddAbove_uncurry_of_stronglyConvexX`.
* `\label{stronglyconvex:Lyapunov:V1}`, `\label{stronglyconvex:Lyapunov:V2}`,
  `\label{def:Lyapunov_V_sc}`, `\label{stronglyconvex:lem:V12_dot}`,
  `\label{stronglyconvex:lem:V12_dot:ineq1}`, `\label{stronglyconvex:lem:V12_dot:ineq2}`
  (`strongly_convex.tex`), and `\label{analysis:proof:stronglyconvex:lem:V12_dot}` (`analysis.tex`):
  `stronglyConvexV1`, `stronglyConvexV2`, `stronglyConvexLyapunov`,
  `stronglyConvexLyapunov_nonneg`, `eventually_stronglyConvexV1_sub_le`,
  `deriv_stronglyConvexV1_le_of_hasDerivAt`, `deriv_stronglyConvexV1_le_of_differentiableAt`,
  `differentiableAt_stronglyConvexV1_of_contDiff`, `deriv_stronglyConvexV1_le_of_contDiff`,
  `hasDerivAt_stronglyConvexV2`, `deriv_stronglyConvexV2_le`.
* `\label{stronglyconvex:thm}`, `\label{stronglyconvex:thm:stepsize}`,
  `\label{stronglyconvex:thm:rate}`, `\label{stronglyconvex:thm:Eq1}` (`strongly_convex.tex`), and
  `\label{table:comparison}` Row 4 (`results.tex`): `stronglyConvexGamma`, `stronglyConvexAlpha`,
  `stronglyConvexBeta`, `stronglyConvex_sInf_jointGradNorm_le_unconditional`,
  `stronglyConvex_exists_isLeast_jointGradNorm_le`, `stronglyConvex_sInf_jointGradNorm_le`,
  `stronglyConvex_sInf_jointGradNorm_le_of_le`,
  `stronglyConvex_sInf_jointGradNorm_le_of_le_maximinVal`,
  `stronglyConvex_sInf_jointGradNorm_gdad_le`, `stronglyConvex_sInf_jointGradNorm_gdad_le_eps`,
  `exists_stronglyConvex_printed_thm4_v1_false_fin_two`,
  `exists_stronglyConvex_printed_thm4_regime_false_fin_two`,
  `exists_stronglyConvex_nonconcave_witness_fin_two`.

## Formalization notes

* In `\label{stronglyconvex:Lyapunov:V2}` (`strongly_convex.tex`), `V₂(x, y)` is written against
  `\max_{(x, y)} f(x, y)`, whereas strong convexity in `x` forces `Function.uncurry f` to be
  unbounded above on every nontrivial primal space (`not_bddAbove_uncurry_of_stronglyConvexX`).
  Referencing `stronglyConvexV2` against `maximinVal f` under `BddAbove (Set.range (dualMinVal f))`
  keeps `stronglyConvexLyapunov` globally nonnegative whenever `1 ≤ μx * γ * α * β`
  (`stronglyConvexLyapunov_nonneg`), and guarding `stronglyConvexV2` with `max · 0` under the
  square root covers initial states with `maximinVal f < f(x₀, y₀)` while reducing to the
  un-guarded expression whenever `f(x₀, y₀) ≤ maximinVal f`.
* In `\label{analysis:proof:stronglyconvex:lem:V12_dot}` (`analysis.tex`), differentiating
  `∇_x f(x(t), y(t))` invokes second-order partial Hessians not guaranteed by
  `\label{assump:Lipschitz_cont}`. `eventually_stronglyConvexV1_sub_le` proves the sharp right-hand
  slope bound directly from first-order block-Lipschitzness and strong convexity, avoiding any `C²`
  regularity assumption in the convergence rates.
* In `\label{stronglyconvex:thm:rate}` (`strongly_convex.tex`), expanding
  `V(x(0), y(0)) = V₂(x(0), y(0)) + (γ * β / α) * V₁(x(0), y(0))` swaps the indices of `V₁` and
  `V₂` and writes `V₁(x(0), y(0))` instead of `V₂(x(0), y(0))` in the first numerator term, causing
  the entire right-hand side to vanish whenever `∇_x f(x₀, y₀) = 0` even at non-stationary points
  with `∇_y f(x₀, y₀) ≠ 0` (`exists_stronglyConvex_printed_thm4_v1_false_fin_two`). Restoring
  `stronglyConvexV2` in the first numerator term recovers the intended bound.
* In `\label{stronglyconvex:thm}` (`strongly_convex.tex`, `\label{stronglyconvex:thm:Eq1}`),
  bounding `-(4 * Lxy ^ 2 * β / μx ^ 2) * ‖gradX f‖ ^ 2 ≤ -(β / 2) * ‖gradX f‖ ^ 2` requires
  `μx ^ 2 ≤ 8 * Lxy ^ 2`. We prove an unconditional `O(T^{-1/2})` bound for all `0 < μx, Lxy`
  (`stronglyConvex_sInf_jointGradNorm_le_unconditional`), prove the sharp constant under
  `μx ^ 2 ≤ 8 * Lxy ^ 2` (`stronglyConvex_sInf_jointGradNorm_le`), and refute even the
  `stronglyConvexV2`-restored inequality when `μx ^ 2 > 8 * Lxy ^ 2`
  (`exists_stronglyConvex_printed_thm4_regime_false_fin_two`).
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2112_09579

open Optimization

/-! ### 1. Fiberwise Strong Convexity, Player-Swap Duality, and Joint Unboundedness -/

section StronglyConvexDefs
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

/-- Fiberwise `μx`-strong convexity in the minimization variable (`\label{assump:stronglyconvex}`):
`0 < μx` and `StrongConvexOn Set.univ μx (fun x ↦ f x y)` for every `y : E₂`. -/
def SatisfiesStronglyConvexX (μx : ℝ) (f : E₁ → E₂ → ℝ) : Prop :=
  0 < μx ∧ ∀ y : E₂, StrongConvexOn Set.univ μx (fun x ↦ f x y)

theorem satisfiesStronglyConvexX_def (μx : ℝ) (f : E₁ → E₂ → ℝ) :
    SatisfiesStronglyConvexX μx f =
      (0 < μx ∧ ∀ y : E₂, StrongConvexOn Set.univ μx (fun x ↦ f x y)) := rfl

@[simp, grind =] theorem satisfiesStronglyConvexX_iff {μx : ℝ} {f : E₁ → E₂ → ℝ} :
    SatisfiesStronglyConvexX μx f ↔
      0 < μx ∧ ∀ y : E₂, StrongConvexOn Set.univ μx (fun x ↦ f x y) := Iff.rfl

namespace SatisfiesStronglyConvexX
variable {μx : ℝ} {f : E₁ → E₂ → ℝ}

/-- Positivity `0 < μx` of the strong convexity modulus. -/
theorem μx_pos (h : SatisfiesStronglyConvexX μx f) : 0 < μx := h.1

/-- Fiberwise `μx`-strong convexity `StrongConvexOn Set.univ μx (fun x ↦ f x y)`. -/
theorem strongConvexOn (h : SatisfiesStronglyConvexX μx f) (y : E₂) :
    StrongConvexOn Set.univ μx (fun x ↦ f x y) := h.2 y

/-- Fiberwise convexity `ConvexOn ℝ Set.univ (fun x ↦ f x y)`. -/
theorem convexOn (h : SatisfiesStronglyConvexX μx f) (y : E₂) :
    ConvexOn ℝ Set.univ (fun x ↦ f x y) :=
  (h.strongConvexOn y).convexOn fun r ↦ mul_nonneg (half_pos h.μx_pos).le (sq_nonneg r)

end SatisfiesStronglyConvexX

/-- Player-swap duality between `SatisfiesStronglyConcaveY` on `(y, x) ↦ -f x y` and
`SatisfiesStronglyConvexX` on `f`. -/
theorem satisfiesStronglyConcaveY_swap_neg {μx : ℝ} {f : E₁ → E₂ → ℝ} :
    SatisfiesStronglyConcaveY μx (fun y x ↦ -f x y) ↔ SatisfiesStronglyConvexX μx f := by
  rw [satisfiesStronglyConcaveY_iff, satisfiesStronglyConvexX_iff]
  refine and_congr_right' <| forall_congr' fun y ↦ ?_
  rw [strongConcaveOn_iff_strongConvexOn_neg]
  have hneg : -(fun x ↦ -f x y) = fun x ↦ f x y := by ext x; simp
  rw [hneg]

end StronglyConvexDefs

section EnvelopeSwap
variable {E₁ E₂ : Type*}

private lemma bddBelow_neg_image_iff_bddAbove (s : Set ℝ) :
    BddBelow (Neg.neg '' s) ↔ BddAbove s :=
  ⟨fun ⟨B, hB⟩ ↦ ⟨-B, fun x hx ↦ by linarith [hB ⟨x, hx, rfl⟩]⟩,
    fun ⟨B, hB⟩ ↦ ⟨-B, fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ neg_le_neg (hB hx)⟩⟩

private lemma real_sSup_neg_image (s : Set ℝ) : sSup (Neg.neg '' s) = -sInf s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · by_cases hb : BddBelow s
    · obtain ⟨hlb, hglb⟩ := isGLB_csInf hs hb
      refine IsLUB.csSup_eq ⟨fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ neg_le_neg (hlb hx), fun u hu ↦ ?_⟩
        (hs.image Neg.neg)
      have hl : -u ∈ lowerBounds s := fun y hy ↦ by linarith [hu ⟨y, hy, rfl⟩]
      linarith [hglb hl]
    · rw [Real.sInf_of_not_bddBelow hb, neg_zero]
      refine Real.sSup_of_not_bddAbove fun ⟨B, hB⟩ ↦ hb ⟨-B, fun x hx ↦ ?_⟩
      linarith [hB ⟨x, hx, rfl⟩]

private lemma real_sInf_neg_image (s : Set ℝ) : sInf (Neg.neg '' s) = -sSup s := by
  have h := real_sSup_neg_image (Neg.neg '' s)
  have hinv : Neg.neg '' (Neg.neg '' s) = s := by
    ext x
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ ↦ hzx ▸ (neg_neg z).symm ▸ hz,
      fun hx ↦ ⟨-x, ⟨x, hx, rfl⟩, neg_neg x⟩⟩
  rw [hinv] at h
  linarith

/-- Under player-swap negation, the primal maximization envelope equals the negated dual
minimization envelope. -/
@[simp] theorem primalMaxVal_swap_neg (f : E₁ → E₂ → ℝ) (y : E₂) :
    primalMaxVal (fun y' x' ↦ -f x' y') y = -dualMinVal f y := by
  rw [primalMaxVal_def, dualMinVal_def, ← real_sSup_neg_image]
  congr 1; ext r
  simp only [Set.mem_range, Set.mem_image]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨f x y, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩

/-- Under player-swap negation, the minimax value equals the negated maximin value. -/
@[simp] theorem minimaxVal_swap_neg (f : E₁ → E₂ → ℝ) :
    minimaxVal (fun y' x' ↦ -f x' y') = -maximinVal f := by
  rw [minimaxVal_def, maximinVal_def, ← real_sInf_neg_image]
  congr 1; ext r
  simp only [primalMaxVal_swap_neg, Set.mem_range, Set.mem_image]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨dualMinVal f y, ⟨y, rfl⟩, hy⟩, fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ⟨y, hy⟩⟩

/-- Lower boundedness of `primalMaxVal` on `(y, x) ↦ -f x y` is equivalent to upper boundedness of
`dualMinVal f`. -/
theorem bddBelow_primalMaxVal_swap_neg_iff {f : E₁ → E₂ → ℝ} :
    BddBelow (Set.range (primalMaxVal (fun y x ↦ -f x y))) ↔
      BddAbove (Set.range (dualMinVal f)) := by
  have hrng : Set.range (primalMaxVal (fun y x ↦ -f x y)) =
      Neg.neg '' Set.range (dualMinVal f) := by
    ext r
    simp only [primalMaxVal_swap_neg, Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨dualMinVal f y, ⟨y, rfl⟩, hy⟩, fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ⟨y, hy⟩⟩
  rw [hrng, bddBelow_neg_image_iff_bddAbove]

end EnvelopeSwap

section StronglyConvexHilbert
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {Lx Ly Lxy μx : ℝ} {f : E₁ → E₂ → ℝ}

/-- First-order quadratic tangent lower-bound characterization of `SatisfiesStronglyConvexX` under
`HasBlockLipschitzGrad` (`\label{assump:stronglyconvex:ineq}`). -/
theorem satisfiesStronglyConvexX_iff_tangent_ge (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) :
    SatisfiesStronglyConvexX μx f ↔
      0 < μx ∧ ∀ (x₁ x₂ : E₁) (y : E₂),
        (μx / 2) * ‖x₁ - x₂‖ ^ 2 ≤ f x₁ y - f x₂ y - ⟪gradX f x₂ y, x₁ - x₂⟫_ℝ := by
  rw [← satisfiesStronglyConcaveY_swap_neg, satisfiesStronglyConcaveY_iff_tangent_le hLip.swap_neg]
  refine and_congr_right' ?_
  constructor
  · intro h x₁ x₂ y
    have hle := h y x₁ x₂
    rw [gradY_swap_neg, inner_neg_left] at hle
    linarith
  · intro h y x₁ x₂
    have hge := h x₁ x₂ y
    rw [gradY_swap_neg, inner_neg_left]
    linarith

/-- Pointwise quadratic tangent lower bound (`\label{assump:stronglyconvex:ineq}`) under
`HasBlockLipschitzGrad` and `SatisfiesStronglyConvexX`. -/
theorem SatisfiesStronglyConvexX.sub_sub_inner_gradX_ge
    (hSC : SatisfiesStronglyConvexX μx f) (hLip : HasBlockLipschitzGrad Lx Ly Lxy f)
    (x₁ x₂ : E₁) (y : E₂) :
    (μx / 2) * ‖x₁ - x₂‖ ^ 2 ≤ f x₁ y - f x₂ y - ⟪gradX f x₂ y, x₁ - x₂⟫_ℝ :=
  ((satisfiesStronglyConvexX_iff_tangent_ge hLip).1 hSC).2 x₁ x₂ y

/-- Existence and uniqueness of the fiberwise minimizer `xStar ∈ argminSet f y` for every `y : E₂`
under `HasBlockLipschitzGrad` and `SatisfiesStronglyConvexX`. -/
theorem SatisfiesStronglyConvexX.existsUnique_argmin
    (hSC : SatisfiesStronglyConvexX μx f) (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (y : E₂) :
    ∃! xStar : E₁, xStar ∈ argminSet f y := by
  obtain ⟨xStar, hxStar, huniq⟩ :=
    (satisfiesStronglyConcaveY_swap_neg.2 hSC).existsUnique_argmax hLip.swap_neg y
  refine ⟨xStar, mem_argminSet_iff.2 fun x ↦ ?_,
    fun x hx ↦ huniq x (mem_argmaxSet_iff.2 fun x' ↦ ?_)⟩
  · linarith [mem_argmaxSet_iff.1 hxStar x]
  · linarith [mem_argminSet_iff.1 hx x']

/-- Under `HasBlockLipschitzGrad` and `SatisfiesStronglyConvexX`, every fiberwise minimizer set
`argminSet f y` is nonempty. -/
theorem SatisfiesStronglyConvexX.nonempty_argminSet
    (hSC : SatisfiesStronglyConvexX μx f) (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (y : E₂) :
    (argminSet f y).Nonempty :=
  let ⟨xStar, hxStar, _⟩ := hSC.existsUnique_argmin hLip y
  ⟨xStar, hxStar⟩

/-- Under `HasBlockLipschitzGrad` and `SatisfiesStronglyConvexX`, every minimization fiber
`Set.range (fun x ↦ f x y)` is bounded below. -/
theorem SatisfiesStronglyConvexX.bddBelow
    (hSC : SatisfiesStronglyConvexX μx f) (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (y : E₂) :
    BddBelow (Set.range (fun x ↦ f x y)) :=
  let ⟨xStar, hxStar⟩ := hSC.nonempty_argminSet hLip y
  ⟨f xStar y, fun _ ⟨x, hx⟩ ↦ hx ▸ mem_argminSet_iff.1 hxStar x⟩

/-- Fiberwise Polyak–Łojasiewicz gradient dominance
`2 * μx * (f x y - dualMinVal f y) ≤ ‖gradX f x y‖ ^ 2` implied by `μx`-strong convexity in `x`. -/
theorem SatisfiesStronglyConvexX.two_mul_sub_le_norm_gradX_sq
    (hSC : SatisfiesStronglyConvexX μx f) (hLip : HasBlockLipschitzGrad Lx Ly Lxy f)
    (x : E₁) (y : E₂) :
    2 * μx * (f x y - dualMinVal f y) ≤ ‖gradX f x y‖ ^ 2 := by
  have h := (satisfiesStronglyConcaveY_swap_neg.2 hSC).two_mul_sub_le_norm_gradY_sq
    hLip.swap_neg y x
  rw [primalMaxVal_swap_neg, gradY_swap_neg, norm_neg] at h
  linarith

/-- On any nontrivial primal space `E₁`, a block-Lipschitz function satisfying
`SatisfiesStronglyConvexX μx f` is never jointly bounded above on `E₁ × E₂`. -/
theorem not_bddAbove_uncurry_of_stronglyConvexX [Nontrivial E₁]
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConvexX μx f) :
    ¬ BddAbove (Set.range (Function.uncurry f)) := by
  rintro ⟨B, hB⟩
  refine not_bddBelow_uncurry_of_stronglyConcaveY hLip.swap_neg
    (satisfiesStronglyConcaveY_swap_neg.2 hSC) ⟨-B, ?_⟩
  rintro _ ⟨⟨y, x⟩, rfl⟩
  exact neg_le_neg (hB ⟨(x, y), rfl⟩)

end StronglyConvexHilbert

/-! ### 2. Repaired Lyapunov Potentials and Global Nonnegativity -/

section LyapunovDefs

/-- Slow-variable maximin-referenced potential `V₂(x, y) = maximinVal f - f x y`
(`\label{stronglyconvex:Lyapunov:V2}`). -/
def stronglyConvexV2 {E₁ E₂ : Type*} (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : ℝ :=
  maximinVal f - f x y

theorem stronglyConvexV2_def {E₁ E₂ : Type*} (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    stronglyConvexV2 f x y = maximinVal f - f x y := rfl

section PrimalHilbert
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- Fast-variable primal velocity kinetic potential `V₁(x, y) = (1 / 2) * ‖α • gradX f x y‖ ^ 2`
(`\label{stronglyconvex:Lyapunov:V1}`). -/
def stronglyConvexV1 (f : E₁ → E₂ → ℝ) (α : ℝ) (x : E₁) (y : E₂) : ℝ :=
  (1 / 2) * ‖α • gradX f x y‖ ^ 2
theorem stronglyConvexV1_def (f : E₁ → E₂ → ℝ) (α : ℝ) (x : E₁) (y : E₂) :
    stronglyConvexV1 f α x y = (1 / 2) * ‖α • gradX f x y‖ ^ 2 := rfl
@[simp, grind =] theorem stronglyConvexV1_zero_alpha (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    stronglyConvexV1 f 0 x y = 0 := by simp [stronglyConvexV1_def]

/-- Primal velocity form `stronglyConvexV1 f α x y = (1 / 2) * ‖-α • gradX f x y‖ ^ 2`
(`\label{stronglyconvex:Lyapunov:V1}`). -/
theorem stronglyConvexV1_eq_half_norm_xdot_sq (f : E₁ → E₂ → ℝ) (α : ℝ) (x : E₁) (y : E₂) :
    stronglyConvexV1 f α x y = (1 / 2) * ‖-α • gradX f x y‖ ^ 2 := by
  rw [stronglyConvexV1_def, neg_smul, norm_neg]

/-- Factored scalar-square form `stronglyConvexV1 f α x y = (α ^ 2 / 2) * ‖gradX f x y‖ ^ 2`. -/
theorem stronglyConvexV1_eq_mul_norm_sq (f : E₁ → E₂ → ℝ) (α : ℝ) (x : E₁) (y : E₂) :
    stronglyConvexV1 f α x y = (α ^ 2 / 2) * ‖gradX f x y‖ ^ 2 := by
  rw [stronglyConvexV1_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Global nonnegativity `0 ≤ stronglyConvexV1 f α x y`. -/
theorem stronglyConvexV1_nonneg (f : E₁ → E₂ → ℝ) (α : ℝ) (x : E₁) (y : E₂) :
    0 ≤ stronglyConvexV1 f α x y := by
  rw [stronglyConvexV1_def]; positivity

/-- Coupled singular-perturbation Lyapunov function
`V(x, y) = V₂(x, y) + (γ * β / α) * V₁(x, y)` (`\label{def:Lyapunov_V_sc}`). -/
def stronglyConvexLyapunov (f : E₁ → E₂ → ℝ) (γ α β : ℝ) (x : E₁) (y : E₂) : ℝ :=
  coupledLyapunov (stronglyConvexV2 f) (stronglyConvexV1 f α) γ β α x y

theorem stronglyConvexLyapunov_def (f : E₁ → E₂ → ℝ) (γ α β : ℝ) (x : E₁) (y : E₂) :
    stronglyConvexLyapunov f γ α β x y =
      coupledLyapunov (stronglyConvexV2 f) (stronglyConvexV1 f α) γ β α x y := rfl

@[simp, grind =] theorem stronglyConvexLyapunov_apply (f : E₁ → E₂ → ℝ) (γ α β : ℝ)
    (x : E₁) (y : E₂) :
    stronglyConvexLyapunov f γ α β x y =
      stronglyConvexV2 f x y + (γ * β / α) * stronglyConvexV1 f α x y := by
  rw [stronglyConvexLyapunov_def, coupledLyapunov_apply]

end PrimalHilbert

private lemma stronglyConcaveV1_swap_neg {E₁ E₂ : Type*}
    (f : E₁ → E₂ → ℝ) (y : E₂) (x : E₁) :
    stronglyConcaveV1 (fun y' x' ↦ -f x' y') y x = stronglyConvexV2 f x y := by
  rw [stronglyConcaveV1_def, minimaxVal_swap_neg, stronglyConvexV2_def]
  ring

private lemma stronglyConcaveV2_eq_stronglyConvexV1 {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (f : E₁ → E₂ → ℝ) (α : ℝ) (y : E₂) (x : E₁) :
    stronglyConcaveV2 (fun y' x' ↦ -f x' y') α y x = stronglyConvexV1 f α x y := by
  rw [stronglyConcaveV2_swap_neg, ← stronglyConvexV1_eq_half_norm_xdot_sq]

private lemma stronglyConcaveLyapunov_swap_neg {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (f : E₁ → E₂ → ℝ) (γ α β : ℝ) (y : E₂) (x : E₁) :
    stronglyConcaveLyapunov (fun y' x' ↦ -f x' y') γ β α y x =
      stronglyConvexLyapunov f γ α β x y := by
  rw [stronglyConcaveLyapunov_apply, stronglyConcaveV1_swap_neg,
    stronglyConcaveV2_eq_stronglyConvexV1, stronglyConvexLyapunov_apply]

section LyapunovNonneg
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {Lx Ly Lxy μx γ α β : ℝ} {f : E₁ → E₂ → ℝ}

/-- Unconditional global nonnegativity `0 ≤ stronglyConvexLyapunov f γ α β x y` whenever
`Set.range (dualMinVal f)` is bounded above, `0 < α`, and `1 ≤ μx * γ * α * β`, even at points
where `stronglyConvexV2 f x y < 0`. -/
theorem stronglyConvexLyapunov_nonneg
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConvexX μx f)
    (hbdd : BddAbove (Set.range (dualMinVal f))) (hα : 0 < α) (hcoef : 1 ≤ μx * γ * α * β)
    (x : E₁) (y : E₂) :
    0 ≤ stronglyConvexLyapunov f γ α β x y := by
  rw [← stronglyConcaveLyapunov_swap_neg]
  exact stronglyConcaveLyapunov_nonneg hLip.swap_neg (satisfiesStronglyConcaveY_swap_neg.2 hSC)
    (bddBelow_primalMaxVal_swap_neg_iff.2 hbdd) hα (by linarith) y x

end LyapunovNonneg
end LyapunovDefs

/-! ### 3. Trajectory Derivative and First-Order Right-Slope Dissipation Bounds -/

section TrajectoryDissipation
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {Lx Ly Lxy μx α β : ℝ} {f : E₁ → E₂ → ℝ} {x : ℝ → E₁} {y : ℝ → E₂}

/-- **`C¹`-only right-slope dissipation bound for `stronglyConvexV1`**
(`\label{stronglyconvex:lem:V12_dot:ineq1}`): without second derivatives of `f`, for `0 ≤ α`,
`t : ℝ`, and `0 < ε`, the increment `V₁(x(s), y(s)) - V₁(x(t), y(t))` over `s ∈ 𝓝[>] t` is bounded
by `(-μx * α * ‖xdot‖ ^ 2 + Lxy * α * ‖ydot‖ * ‖xdot‖ + ε) * (s - t)`. -/
theorem eventually_stronglyConvexV1_sub_le
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConvexX μx f)
    (htraj : IsGDADTrajectory f α β x y) (hα : 0 ≤ α) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] t,
      stronglyConvexV1 f α (x s) (y s) - stronglyConvexV1 f α (x t) (y t) ≤
        (-μx * α * ‖-α • gradX f (x t) (y t)‖ ^ 2 +
          Lxy * α * ‖β • gradY f (x t) (y t)‖ * ‖-α • gradX f (x t) (y t)‖ + ε) * (s - t) := by
  filter_upwards [eventually_stronglyConcaveV2_sub_le hLip.swap_neg
    (satisfiesStronglyConcaveY_swap_neg.2 hSC) htraj.swap_neg hα t hε] with s hs
  rw [stronglyConcaveV2_eq_stronglyConvexV1, stronglyConcaveV2_eq_stronglyConvexV1,
    gradY_swap_neg, gradX_swap_neg, smul_neg, ← neg_smul, smul_neg,
    show -(-β • gradY f (x t) (y t)) = β • gradY f (x t) (y t) by rw [neg_smul, neg_neg]] at hs
  exact hs.trans_eq (by ring)

/-- Classical two-sided derivative corollary (`\label{stronglyconvex:lem:V12_dot:ineq1}`):
whenever `s ↦ stronglyConvexV1 f α (x s) (y s)` has derivative `dV₁` at `t` (`0 ≤ α`), passing to
the right-hand slope limit in `eventually_stronglyConvexV1_sub_le` yields
`dV₁ ≤ -μx * α * ‖xdot‖ ^ 2 + Lxy * α * ‖ydot‖ * ‖xdot‖` without second Fréchet derivatives. -/
theorem deriv_stronglyConvexV1_le_of_hasDerivAt {dV₁ : ℝ}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConvexX μx f)
    (htraj : IsGDADTrajectory f α β x y) (hα : 0 ≤ α) {t : ℝ}
    (hd : HasDerivAt (fun s ↦ stronglyConvexV1 f α (x s) (y s)) dV₁ t) :
    dV₁ ≤ -μx * α * ‖-α • gradX f (x t) (y t)‖ ^ 2 +
      Lxy * α * ‖β • gradY f (x t) (y t)‖ * ‖-α • gradX f (x t) (y t)‖ := by
  have hd' : HasDerivAt
      (fun s ↦ stronglyConcaveV2 (fun y' x' ↦ -f x' y') α (y s) (x s)) dV₁ t := by
    rw [show (fun s ↦ stronglyConcaveV2 (fun y' x' ↦ -f x' y') α (y s) (x s)) =
        fun s ↦ stronglyConvexV1 f α (x s) (y s) from
      funext fun s ↦ stronglyConcaveV2_eq_stronglyConvexV1 f α (y s) (x s)]
    exact hd
  have hle := deriv_stronglyConcaveV2_le_of_hasDerivAt hLip.swap_neg
    (satisfiesStronglyConcaveY_swap_neg.2 hSC) htraj.swap_neg hα hd'
  rw [gradY_swap_neg, gradX_swap_neg, smul_neg, ← neg_smul, smul_neg,
    show -(-β • gradY f (x t) (y t)) = β • gradY f (x t) (y t) by rw [neg_smul, neg_neg]] at hle
  linarith

/-- `deriv` form of `deriv_stronglyConvexV1_le_of_hasDerivAt` whenever
`s ↦ stronglyConvexV1 f α (x s) (y s)` is differentiable at `t`
(`\label{stronglyconvex:lem:V12_dot:ineq1}`). -/
theorem deriv_stronglyConvexV1_le_of_differentiableAt
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConvexX μx f)
    (htraj : IsGDADTrajectory f α β x y) (hα : 0 ≤ α) {t : ℝ}
    (hd : DifferentiableAt ℝ (fun s ↦ stronglyConvexV1 f α (x s) (y s)) t) :
    deriv (fun s ↦ stronglyConvexV1 f α (x s) (y s)) t ≤
      -μx * α * ‖-α • gradX f (x t) (y t)‖ ^ 2 +
        Lxy * α * ‖β • gradY f (x t) (y t)‖ * ‖-α • gradX f (x t) (y t)‖ :=
  deriv_stronglyConvexV1_le_of_hasDerivAt hLip hSC htraj hα hd.hasDerivAt

/-- Under `ContDiff ℝ 2 (Function.uncurry f)`, `s ↦ stronglyConvexV1 f α (x s) (y s)` is
differentiable at every `t` along a GDAD trajectory. -/
theorem differentiableAt_stronglyConvexV1_of_contDiff
    (hC2 : ContDiff ℝ 2 (Function.uncurry f))
    (htraj : IsGDADTrajectory f α β x y) (t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ stronglyConvexV1 f α (x s) (y s)) t := by
  have hgC2 : ContDiff ℝ 2 (Function.uncurry (fun y' x' ↦ -f x' y')) := by
    have hcomp : Function.uncurry (fun y' x' ↦ -f x' y') =
        (fun r : ℝ ↦ -r) ∘ (Function.uncurry f) ∘ (ContinuousLinearEquiv.prodComm ℝ E₂ E₁) := by
      ext ⟨y', x'⟩
      rfl
    rw [hcomp]
    exact contDiff_neg.comp (hC2.comp (ContinuousLinearEquiv.prodComm ℝ E₂ E₁).contDiff)
  have hd := differentiableAt_stronglyConcaveV2_of_contDiff hgC2 htraj.swap_neg t
  rwa [show (fun s ↦ stronglyConcaveV2 (fun y' x' ↦ -f x' y') α (y s) (x s)) =
      fun s ↦ stronglyConvexV1 f α (x s) (y s) from
    funext fun s ↦ stronglyConcaveV2_eq_stronglyConvexV1 f α (y s) (x s)] at hd

/-- Classical `C²` derivative bound (`\label{stronglyconvex:lem:V12_dot:ineq1}`,
`\label{analysis:proof:stronglyconvex:lem:V12_dot}`) when `ContDiff ℝ 2 (Function.uncurry f)`. -/
theorem deriv_stronglyConvexV1_le_of_contDiff
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConvexX μx f)
    (hC2 : ContDiff ℝ 2 (Function.uncurry f))
    (htraj : IsGDADTrajectory f α β x y) (hα : 0 ≤ α) (t : ℝ) :
    deriv (fun s ↦ stronglyConvexV1 f α (x s) (y s)) t ≤
      -μx * α * ‖-α • gradX f (x t) (y t)‖ ^ 2 +
        Lxy * α * ‖β • gradY f (x t) (y t)‖ * ‖-α • gradX f (x t) (y t)‖ :=
  deriv_stronglyConvexV1_le_of_differentiableAt hLip hSC htraj hα
    (differentiableAt_stronglyConvexV1_of_contDiff hC2 htraj t)

/-- Exact time derivative of `s ↦ stronglyConvexV2 f (x s) (y s)` along a GDAD trajectory with
`0 < α` and `0 < β` (`\label{stronglyconvex:lem:V12_dot:ineq2}`,
`\label{analysis:proof:stronglyconvex:lem:V12_dot}`). -/
theorem hasDerivAt_stronglyConvexV2
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (htraj : IsGDADTrajectory f α β x y)
    (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    HasDerivAt (fun s ↦ stronglyConvexV2 f (x s) (y s))
      ((1 / α) * ‖-α • gradX f (x t) (y t)‖ ^ 2 -
        (1 / β) * ‖β • gradY f (x t) (y t)‖ ^ 2) t := by
  rw [show (fun s ↦ stronglyConvexV2 f (x s) (y s)) = fun s ↦ maximinVal f - f (x s) (y s) from
    funext fun s ↦ stronglyConvexV2_def f (x s) (y s)]
  refine ((hLip.hasDerivAt_eval_along_gdad htraj t).const_sub (maximinVal f)).congr_deriv ?_
  rw [neg_smul, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hα.le,
    Real.norm_of_nonneg hβ.le, mul_pow, mul_pow]
  field_simp [hα.ne', hβ.ne']
  ring

/-- Inequality form of `deriv` for `s ↦ stronglyConvexV2 f (x s) (y s)` along a GDAD trajectory
(`\label{stronglyconvex:lem:V12_dot:ineq2}`). -/
theorem deriv_stronglyConvexV2_le
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (htraj : IsGDADTrajectory f α β x y)
    (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    deriv (fun s ↦ stronglyConvexV2 f (x s) (y s)) t ≤
      (1 / α) * ‖-α • gradX f (x t) (y t)‖ ^ 2 -
        (1 / β) * ‖β • gradY f (x t) (y t)‖ ^ 2 :=
  (hasDerivAt_stronglyConvexV2 hLip htraj hα hβ t).deriv.le

end TrajectoryDissipation

/-! ### 4. Two-Time-Scale Step Sizes and Sublinear Stationarity Convergence -/

section Parameters

/-- Coupling weight `γ = μx * Lxy ^ 2` (`\label{stronglyconvex:thm:stepsize}`). -/
def stronglyConvexGamma (Lxy μx : ℝ) : ℝ := μx * Lxy ^ 2
theorem stronglyConvexGamma_def (Lxy μx : ℝ) :
    stronglyConvexGamma Lxy μx = μx * Lxy ^ 2 := rfl
@[simp, grind =] theorem stronglyConvexGamma_zero_left (μx : ℝ) :
    stronglyConvexGamma 0 μx = 0 := by simp [stronglyConvexGamma_def]
@[simp, grind =] theorem stronglyConvexGamma_zero_right (Lxy : ℝ) :
    stronglyConvexGamma Lxy 0 = 0 := by simp [stronglyConvexGamma_def]

/-- Fast primal step size `α = 4 / μx ^ 2` (`\label{stronglyconvex:thm:stepsize}`). -/
def stronglyConvexAlpha (μx : ℝ) : ℝ := 4 / μx ^ 2
theorem stronglyConvexAlpha_def (μx : ℝ) : stronglyConvexAlpha μx = 4 / μx ^ 2 := rfl
@[simp, grind =] theorem stronglyConvexAlpha_zero : stronglyConvexAlpha 0 = 0 := by
  simp [stronglyConvexAlpha_def]

/-- Slow dual step size `β = 1 / Lxy ^ 2` (`\label{stronglyconvex:thm:stepsize}`). -/
def stronglyConvexBeta (Lxy : ℝ) : ℝ := 1 / Lxy ^ 2
theorem stronglyConvexBeta_def (Lxy : ℝ) : stronglyConvexBeta Lxy = 1 / Lxy ^ 2 := rfl
@[simp, grind =] theorem stronglyConvexBeta_zero : stronglyConvexBeta 0 = 0 := by
  simp [stronglyConvexBeta_def]

/-- Positivity `0 < stronglyConvexGamma Lxy μx` for `0 < Lxy` and `0 < μx`. -/
theorem stronglyConvexGamma_pos {Lxy μx : ℝ} (hLxy : 0 < Lxy) (hμx : 0 < μx) :
    0 < stronglyConvexGamma Lxy μx := by rw [stronglyConvexGamma_def]; positivity

/-- Positivity `0 < stronglyConvexAlpha μx` for `0 < μx`. -/
theorem stronglyConvexAlpha_pos {μx : ℝ} (hμx : 0 < μx) :
    0 < stronglyConvexAlpha μx := by rw [stronglyConvexAlpha_def]; positivity

/-- Positivity `0 < stronglyConvexBeta Lxy` for `0 < Lxy`. -/
theorem stronglyConvexBeta_pos {Lxy : ℝ} (hLxy : 0 < Lxy) :
    0 < stronglyConvexBeta Lxy := by rw [stronglyConvexBeta_def]; positivity

private lemma stronglyConvexGamma_eq_stronglyConcaveGamma (Lxy μx : ℝ) :
    stronglyConvexGamma Lxy μx = stronglyConcaveGamma Lxy μx := by
  rw [stronglyConvexGamma_def, stronglyConcaveGamma_def]
private lemma stronglyConvexAlpha_eq_stronglyConcaveBeta (μx : ℝ) :
    stronglyConvexAlpha μx = stronglyConcaveBeta μx := by
  rw [stronglyConvexAlpha_def, stronglyConcaveBeta_def]
private lemma stronglyConvexBeta_eq_stronglyConcaveAlpha (Lxy : ℝ) :
    stronglyConvexBeta Lxy = stronglyConcaveAlpha Lxy := by
  rw [stronglyConvexBeta_def, stronglyConcaveAlpha_def]

end Parameters

section ConvergenceRates
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {Lx Ly Lxy μx : ℝ} {f : E₁ → E₂ → ℝ}

private lemma isGDADTrajectory_swap_neg_stronglyConvex {x : ℝ → E₁} {y : ℝ → E₂}
    (htraj : IsGDADTrajectory f (stronglyConvexAlpha μx) (stronglyConvexBeta Lxy) x y) :
    IsGDADTrajectory (fun y' x' ↦ -f x' y')
      (stronglyConcaveAlpha Lxy) (stronglyConcaveBeta μx) y x := by
  rw [← stronglyConvexBeta_eq_stronglyConcaveAlpha, ← stronglyConvexAlpha_eq_stronglyConcaveBeta]
  exact htraj.swap_neg

/-- **Unconditional sublinear `O(T^{-1/2})` stationarity bound** along any GDAD trajectory, valid
for all `0 < μx`, `0 < Lxy`, and `0 < T` without `ContDiff ℝ 2` or `μx ^ 2 ≤ 8 * Lxy ^ 2`
(`\label{stronglyconvex:thm}`). -/
theorem stronglyConvex_sInf_jointGradNorm_le_unconditional {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConvexX μx f)
    (hbdd : BddAbove (Set.range (dualMinVal f)))
    (htraj : IsGDADTrajectory f (stronglyConvexAlpha μx) (stronglyConvexBeta Lxy) x y)
    {T : ℝ} (hT : 0 < T) :
    sInf ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T) ≤
      Real.sqrt (stronglyConvexLyapunov f (stronglyConvexGamma Lxy μx)
        (stronglyConvexAlpha μx) (stronglyConvexBeta Lxy) (x 0) (y 0) /
        (min (stronglyConvexBeta Lxy / 2)
          (4 * Lxy ^ 2 * stronglyConvexBeta Lxy / μx ^ 2) * T)) := by
  have hbound := stronglyConcave_sInf_jointGradNorm_le_unconditional hLip.swap_neg
    (satisfiesStronglyConcaveY_swap_neg.2 hSC) (bddBelow_primalMaxVal_swap_neg_iff.2 hbdd)
    (isGDADTrajectory_swap_neg_stronglyConvex htraj) hT
  have hfn : (fun t ↦ jointGradNorm (fun y' x' ↦ -f x' y') (y t) (x t)) =
      fun t ↦ jointGradNorm f (x t) (y t) := funext fun t ↦ jointGradNorm_swap_neg f (y t) (x t)
  rw [hfn, ← stronglyConvexGamma_eq_stronglyConcaveGamma,
    ← stronglyConvexBeta_eq_stronglyConcaveAlpha, ← stronglyConvexAlpha_eq_stronglyConcaveBeta,
    stronglyConcaveLyapunov_swap_neg] at hbound
  exact hbound

/-- **Attained minimum-norm `O(T^{-1/2})` stationarity bound** under `μx ^ 2 ≤ 8 * Lxy ^ 2` and
`0 < T`, without `ContDiff ℝ 2` (`\label{stronglyconvex:thm}`,
`\label{stronglyconvex:thm:rate}`). -/
theorem stronglyConvex_exists_isLeast_jointGradNorm_le {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConvexX μx f)
    (hbdd : BddAbove (Set.range (dualMinVal f)))
    (htraj : IsGDADTrajectory f (stronglyConvexAlpha μx) (stronglyConvexBeta Lxy) x y)
    (hμL : μx ^ 2 ≤ 8 * Lxy ^ 2) {T : ℝ} (hT : 0 < T) :
    ∃ tStar ∈ Set.Icc 0 T,
      IsLeast ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T)
        (jointGradNorm f (x tStar) (y tStar)) ∧
      jointGradNorm f (x tStar) (y tStar) ≤
        Lxy * Real.sqrt (2 * max (stronglyConvexV2 f (x 0) (y 0)) 0) / Real.sqrt T +
          2 * Lxy * ‖gradX f (x 0) (y 0)‖ / Real.sqrt (μx * T) := by
  obtain ⟨tStar, htStar, hLeast, hle⟩ := stronglyConcave_exists_isLeast_jointGradNorm_le
    hLip.swap_neg (satisfiesStronglyConcaveY_swap_neg.2 hSC)
    (bddBelow_primalMaxVal_swap_neg_iff.2 hbdd)
    (isGDADTrajectory_swap_neg_stronglyConvex htraj) hμL hT
  have hfn : (fun t ↦ jointGradNorm (fun y' x' ↦ -f x' y') (y t) (x t)) =
      fun t ↦ jointGradNorm f (x t) (y t) := funext fun t ↦ jointGradNorm_swap_neg f (y t) (x t)
  rw [hfn, jointGradNorm_swap_neg] at hLeast
  rw [jointGradNorm_swap_neg, stronglyConcaveV1_swap_neg, gradY_swap_neg, norm_neg] at hle
  exact ⟨tStar, htStar, hLeast, hle⟩

/-- **Repaired sharp `O(T^{-1/2})` stationarity bound** along any GDAD trajectory under
`μx ^ 2 ≤ 8 * Lxy ^ 2` and `0 < T`, without `ContDiff ℝ 2` (`\label{stronglyconvex:thm}`,
`\label{stronglyconvex:thm:rate}`). -/
theorem stronglyConvex_sInf_jointGradNorm_le {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConvexX μx f)
    (hbdd : BddAbove (Set.range (dualMinVal f)))
    (htraj : IsGDADTrajectory f (stronglyConvexAlpha μx) (stronglyConvexBeta Lxy) x y)
    (hμL : μx ^ 2 ≤ 8 * Lxy ^ 2) {T : ℝ} (hT : 0 < T) :
    sInf ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T) ≤
      Lxy * Real.sqrt (2 * max (stronglyConvexV2 f (x 0) (y 0)) 0) / Real.sqrt T +
        2 * Lxy * ‖gradX f (x 0) (y 0)‖ / Real.sqrt (μx * T) := by
  obtain ⟨_, _, hLeast, hle⟩ :=
    stronglyConvex_exists_isLeast_jointGradNorm_le hLip hSC hbdd htraj hμL hT
  rwa [hLeast.csInf_eq]

/-- Convenience corollary of `stronglyConvex_sInf_jointGradNorm_le` under the standard condition
`μx ≤ Lxy`. -/
theorem stronglyConvex_sInf_jointGradNorm_le_of_le {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConvexX μx f)
    (hbdd : BddAbove (Set.range (dualMinVal f)))
    (htraj : IsGDADTrajectory f (stronglyConvexAlpha μx) (stronglyConvexBeta Lxy) x y)
    (hμL : μx ≤ Lxy) {T : ℝ} (hT : 0 < T) :
    sInf ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T) ≤
      Lxy * Real.sqrt (2 * max (stronglyConvexV2 f (x 0) (y 0)) 0) / Real.sqrt T +
        2 * Lxy * ‖gradX f (x 0) (y 0)‖ / Real.sqrt (μx * T) :=
  stronglyConvex_sInf_jointGradNorm_le hLip hSC hbdd htraj
    (by nlinarith [hSC.μx_pos, sq_nonneg Lxy]) hT

/-- When `f (x 0) (y 0) ≤ maximinVal f` (so `0 ≤ stronglyConvexV2 f (x 0) (y 0)`), the un-guarded
`stronglyConvexV2` expression holds under `μx ^ 2 ≤ 8 * Lxy ^ 2` and `0 < T`
(`\label{stronglyconvex:thm:rate}`). -/
theorem stronglyConvex_sInf_jointGradNorm_le_of_le_maximinVal {x : ℝ → E₁} {y : ℝ → E₂}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConvexX μx f)
    (hbdd : BddAbove (Set.range (dualMinVal f)))
    (htraj : IsGDADTrajectory f (stronglyConvexAlpha μx) (stronglyConvexBeta Lxy) x y)
    (hμL : μx ^ 2 ≤ 8 * Lxy ^ 2) (hinit : f (x 0) (y 0) ≤ maximinVal f) {T : ℝ} (hT : 0 < T) :
    sInf ((fun t ↦ jointGradNorm f (x t) (y t)) '' Set.Icc 0 T) ≤
      Lxy * Real.sqrt (2 * stronglyConvexV2 f (x 0) (y 0)) / Real.sqrt T +
        2 * Lxy * ‖gradX f (x 0) (y 0)‖ / Real.sqrt (μx * T) := by
  have hv2 : 0 ≤ stronglyConvexV2 f (x 0) (y 0) := by
    rw [stronglyConvexV2_def]; linarith
  simpa only [max_eq_left hv2] using
    stronglyConvex_sInf_jointGradNorm_le hLip hSC hbdd htraj hμL hT

/-- Canonical GDAD flow `(gdadX, gdadY)` specialization of `stronglyConvex_sInf_jointGradNorm_le`
starting at `(x₀, y₀)` (`\label{stronglyconvex:thm}`, `\label{stronglyconvex:thm:rate}`). -/
theorem stronglyConvex_sInf_jointGradNorm_gdad_le
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConvexX μx f)
    (hbdd : BddAbove (Set.range (dualMinVal f))) (hμL : μx ^ 2 ≤ 8 * Lxy ^ 2)
    (x₀ : E₁) (y₀ : E₂) {T : ℝ} (hT : 0 < T) :
    sInf ((fun t ↦ jointGradNorm f
        (gdadX f (stronglyConvexAlpha μx) (stronglyConvexBeta Lxy) x₀ y₀ t)
        (gdadY f (stronglyConvexAlpha μx) (stronglyConvexBeta Lxy) x₀ y₀ t)) '' Set.Icc 0 T) ≤
      Lxy * Real.sqrt (2 * max (stronglyConvexV2 f x₀ y₀) 0) / Real.sqrt T +
        2 * Lxy * ‖gradX f x₀ y₀‖ / Real.sqrt (μx * T) := by
  simpa only [gdadX_zero, gdadY_zero] using stronglyConvex_sInf_jointGradNorm_le hLip hSC hbdd
    (hLip.isGDADTrajectory_gdad (stronglyConvexAlpha μx) (stronglyConvexBeta Lxy) x₀ y₀) hμL hT

/-- Explicit `O(Lxy ^ 2 * ε ^ (-2))` convergence horizon bound (`\label{table:comparison}`, Row 4):
for `0 < ε` and `0 < T`, whenever
`Lxy ^ 2 * (√(2 * max (stronglyConvexV2 f x₀ y₀) 0) + 2 * ‖gradX f x₀ y₀‖ / √μx) ^ 2 / ε ^ 2 ≤ T`,
the canonical GDAD flow reaches an `ε`-stationary point on `[0, T]`. -/
theorem stronglyConvex_sInf_jointGradNorm_gdad_le_eps {ε T : ℝ}
    (hLip : HasBlockLipschitzGrad Lx Ly Lxy f) (hSC : SatisfiesStronglyConvexX μx f)
    (hbdd : BddAbove (Set.range (dualMinVal f))) (hμL : μx ^ 2 ≤ 8 * Lxy ^ 2)
    (x₀ : E₁) (y₀ : E₂) (hε : 0 < ε) (hT0 : 0 < T)
    (hT : Lxy ^ 2 *
        (Real.sqrt (2 * max (stronglyConvexV2 f x₀ y₀) 0) +
          2 * ‖gradX f x₀ y₀‖ / Real.sqrt μx) ^ 2 / ε ^ 2 ≤ T) :
    sInf ((fun t ↦ jointGradNorm f
        (gdadX f (stronglyConvexAlpha μx) (stronglyConvexBeta Lxy) x₀ y₀ t)
        (gdadY f (stronglyConvexAlpha μx) (stronglyConvexBeta Lxy) x₀ y₀ t)) '' Set.Icc 0 T) ≤
      ε := by
  have hLxy := hLip.lxy_pos; have hμ := hSC.μx_pos
  set C₀ : ℝ := Real.sqrt (2 * max (stronglyConvexV2 f x₀ y₀) 0) +
    2 * ‖gradX f x₀ y₀‖ / Real.sqrt μx
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hrate := stronglyConvex_sInf_jointGradNorm_gdad_le hLip hSC hbdd hμL x₀ y₀ hT0
  have hrhs_eq : Lxy * Real.sqrt (2 * max (stronglyConvexV2 f x₀ y₀) 0) / Real.sqrt T +
      2 * Lxy * ‖gradX f x₀ y₀‖ / Real.sqrt (μx * T) = Lxy * C₀ / Real.sqrt T := by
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

/-! ### 5. Counterexamples and Coupled 2D Strongly Convex–Nonconcave Witness -/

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

private lemma norm_toLp_coord1_le {c : ℝ} (hc : 0 ≤ c) (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖(WithLp.toLp 2 ![0, c * (u₁ 1 - u₂ 1)] : EuclideanSpace ℝ (Fin 2))‖ ≤ c * ‖u₁ - u₂‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow, fin2_norm_sq, fin2_norm_sq]
  change (0 : ℝ) ^ 2 + (c * (u₁ 1 - u₂ 1)) ^ 2 ≤ c ^ 2 * ((u₁ - u₂) 0 ^ 2 + (u₁ - u₂) 1 ^ 2)
  have heq : (u₁ - u₂) 1 = u₁ 1 - u₂ 1 := rfl
  rw [heq]; nlinarith [sq_nonneg c, sq_nonneg ((u₁ - u₂) 0)]

private lemma abs_dpl_sub_le (t₁ t₂ : ℝ) :
    |(2 * t₁ + 3 * Real.sin (2 * t₁)) - (2 * t₂ + 3 * Real.sin (2 * t₂))| ≤ 8 * |t₁ - t₂| := by
  have hsin := Real.abs_sin_sub_sin_le (2 * t₁) (2 * t₂)
  rw [show 2 * t₁ - 2 * t₂ = 2 * (t₁ - t₂) by ring, abs_mul,
    abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] at hsin
  calc |(2 * t₁ + 3 * Real.sin (2 * t₁)) - (2 * t₂ + 3 * Real.sin (2 * t₂))|
      = |2 * (t₁ - t₂) + 3 * (Real.sin (2 * t₁) - Real.sin (2 * t₂))| := by ring_nf
    _ ≤ |2 * (t₁ - t₂)| + |3 * (Real.sin (2 * t₁) - Real.sin (2 * t₂))| := abs_add_le _ _
    _ = 2 * |t₁ - t₂| + 3 * |Real.sin (2 * t₁) - Real.sin (2 * t₂)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    _ ≤ 8 * |t₁ - t₂| := by linarith

/-- **Counterexample to `\label{stronglyconvex:thm:rate}` as printed with `stronglyConvexV1` in
place of `stronglyConvexV2`**: on `EuclideanSpace ℝ (Fin 2)` with `Lx = 2`, `Ly = 8`, `Lxy = 2`,
and `μx = 2` (so `μx ≤ min Lx (min Ly Lxy)` and `μx ^ 2 ≤ 8 * Lxy ^ 2`), there exist a genuinely
coupled strongly convex–nonconcave function `f` and an initial state `(x₀, y₀)` with
`0 < stronglyConvexV2 f x₀ y₀` for which `gradX f x₀ y₀ = 0` and `gradY f x₀ y₀ ≠ 0`, making the
printed `V₁`-numerator bound vanish while the GDAD minimum joint gradient norm on `[0, 1]` is
strictly positive. -/
theorem exists_stronglyConvex_printed_thm4_v1_false_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ y₀ : EuclideanSpace ℝ (Fin 2)),
      HasBlockLipschitzGrad 2 8 2 f ∧
      SatisfiesStronglyConvexX 2 f ∧
      ¬ ConcaveOn ℝ Set.univ (f 0) ∧
      (∃ y x₁ x₂, gradY f x₁ y ≠ gradY f x₂ y) ∧
      BddAbove (Set.range (dualMinVal f)) ∧
      0 < stronglyConvexV2 f x₀ y₀ ∧
      ¬ (sInf ((fun t ↦ jointGradNorm f
            (gdadX f (stronglyConvexAlpha 2) (stronglyConvexBeta 2) x₀ y₀ t)
            (gdadY f (stronglyConvexAlpha 2) (stronglyConvexBeta 2) x₀ y₀ t)) ''
          Set.Icc 0 1) ≤
        (2 : ℝ) * Real.sqrt (2 * stronglyConvexV1 f (stronglyConvexAlpha 2) x₀ y₀) /
            Real.sqrt 1 +
          2 * (2 : ℝ) * ‖gradX f x₀ y₀‖ / Real.sqrt (2 * 1)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → E → ℝ := fun x y ↦
    x 0 ^ 2 + x 1 ^ 2 - 2 * x 1 * y 1 - y 1 ^ 2 - TauCeti.plNonconvexWitness (y 0)
  let x₀ : E := WithLp.toLp 2 ![0, 1]
  let y₀ : E := WithLp.toLp 2 ![0, 1]
  let dpl : ℝ → ℝ := fun t ↦ 2 * t + 3 * Real.sin (2 * t)
  let gx : E → E → E := fun x y ↦ WithLp.toLp 2 ![2 * x 0, 2 * x 1 - 2 * y 1]
  let gy : E → E → E := fun x y ↦ WithLp.toLp 2 ![-dpl (y 0), -2 * x 1 - 2 * y 1]
  refine ⟨f, x₀, y₀, ?_⟩
  have hnonconc : ¬ ConcaveOn ℝ Set.univ (f 0) := fun hconc ↦ by
    refine TauCeti.not_convexOn_plNonconvexWitness ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    let u₁ : E := WithLp.toLp 2 ![t₁, 0]
    let u₂ : E := WithLp.toLp 2 ![t₂, 0]
    have hineq := hconc.2 (mem_univ u₁) (mem_univ u₂) ha hb hab
    have heval : ∀ u : E, u 1 = 0 → f 0 u = -TauCeti.plNonconvexWitness (u 0) := fun u hu1 ↦ by
      dsimp [f]; rw [hu1]
      change (0 : ℝ) ^ 2 + 0 ^ 2 - 2 * 0 * 0 - 0 ^ 2 - _ = _; ring
    change a * f 0 u₁ + b * f 0 u₂ ≤ f 0 (a • u₁ + b • u₂) at hineq
    rw [heval (a • u₁ + b • u₂) (by change a * 0 + b * 0 = 0; ring), heval u₁ rfl,
      heval u₂ rfl] at hineq
    have hu0 : (a • u₁ + b • u₂) 0 = a * t₁ + b * t₂ := rfl
    rw [hu0, show u₁ 0 = t₁ from rfl, show u₂ 0 = t₂ from rfl] at hineq
    change TauCeti.plNonconvexWitness (a * t₁ + b * t₂) ≤
      a * TauCeti.plNonconvexWitness t₁ + b * TauCeti.plNonconvexWitness t₂
    linarith
  have hfdx : ∀ x y : E, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x := fun x y ↦ by
    have h0 := (hasDerivAt_sq_real (x 0)).comp_hasFDerivAt x (hasFDerivAt_fin2_coord0 x)
    have h1 := (hasDerivAt_sq_real (x 1)).comp_hasFDerivAt x (hasFDerivAt_fin2_coord1 x)
    have h1' := (hasFDerivAt_fin2_coord1 x).const_mul (2 * y 1)
    rw [show (fun x' ↦ f x' y) = fun x' ↦ (x' 0 ^ 2 + x' 1 ^ 2 - (2 * y 1) * x' 1) -
      (y 1 ^ 2 + TauCeti.plNonconvexWitness (y 0)) by ext x'; dsimp [f]; ring]
    refine (((h0.add h1).sub h1').sub_const _).congr_fderiv ?_
    ext u; simp only [add_apply, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [fin2_inner, fin2_inner, fin2_inner]
    change 2 * x 0 * (1 * u 0 + 0 * u 1) + 2 * x 1 * (0 * u 0 + 1 * u 1) -
      2 * y 1 * (0 * u 0 + 1 * u 1) = 2 * x 0 * u 0 + (2 * x 1 - 2 * y 1) * u 1; ring
  have hfdy : ∀ x y : E, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y := fun x y ↦ by
    have h0 := (TauCeti.hasDerivAt_plNonconvexWitness (y 0)).comp_hasFDerivAt y
      (hasFDerivAt_fin2_coord0 y)
    have h1 := (hasFDerivAt_fin2_coord1 y).const_mul (2 * x 1)
    have h1' := (hasDerivAt_sq_real (y 1)).comp_hasFDerivAt y (hasFDerivAt_fin2_coord1 y)
    rw [show f x = fun y' ↦ (x 0 ^ 2 + x 1 ^ 2) -
      (TauCeti.plNonconvexWitness (y' 0) + (2 * x 1) * y' 1 + y' 1 ^ 2) by ext y'; dsimp [f]; ring]
    refine (((h0.add h1).add h1').const_sub _).congr_fderiv ?_
    ext u; simp only [neg_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [fin2_inner, fin2_inner, fin2_inner]
    change -(dpl (y 0) * (1 * u 0 + 0 * u 1) + 2 * x 1 * (0 * u 0 + 1 * u 1) +
      2 * y 1 * (0 * u 0 + 1 * u 1)) = -dpl (y 0) * u 0 + (-2 * x 1 - 2 * y 1) * u 1; ring
  have hgx_eq : ∀ x y : E, gradX f x y = gx x y := fun x y ↦
    gradX_eq_of_hasGradientAt (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfdx x y))
  have hgy_eq : ∀ x y : E, gradY f x y = gy x y := fun x y ↦
    gradY_eq_of_hasGradientAt (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfdy x y))
  have hdpl_lip : ∀ t₁ t₂ : ℝ, |dpl t₁ - dpl t₂| ≤ 8 * |t₁ - t₂| := abs_dpl_sub_le
  have hLip : HasBlockLipschitzGrad 2 8 2 f := hasBlockLipschitzGrad_iff.2
    ⟨two_pos, by norm_num, two_pos, fun x y ↦
      ⟨(hfdx x y).differentiableAt, (hfdy x y).differentiableAt⟩,
      fun x₁ x₂ y₁ y₂ ↦ by
        rw [hgx_eq, hgx_eq, show gx x₁ y₁ - gx x₂ y₂ =
          (2 : ℝ) • (x₁ - x₂) - WithLp.toLp 2 ![0, 2 * (y₁ 1 - y₂ 1)] from
          fin2_ext (by change 2 * x₁ 0 - 2 * x₂ 0 = 2 * (x₁ 0 - x₂ 0) - 0; ring)
            (by change (2 * x₁ 1 - 2 * y₁ 1) - (2 * x₂ 1 - 2 * y₂ 1) =
              2 * (x₁ 1 - x₂ 1) - 2 * (y₁ 1 - y₂ 1); ring)]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]; norm_num
        linarith [norm_toLp_coord1_le zero_le_two y₁ y₂],
      fun x₁ x₂ y₁ y₂ ↦ by
        let dyVec : E := WithLp.toLp 2 ![-(dpl (y₁ 0) - dpl (y₂ 0)), -2 * (y₁ 1 - y₂ 1)]
        rw [hgy_eq, hgy_eq, show gy x₁ y₁ - gy x₂ y₂ =
          -WithLp.toLp 2 ![0, 2 * (x₁ 1 - x₂ 1)] + dyVec from
          fin2_ext (by change -dpl (y₁ 0) - -dpl (y₂ 0) = -0 + -(dpl (y₁ 0) - dpl (y₂ 0)); ring)
            (by change (-2 * x₁ 1 - 2 * y₁ 1) - (-2 * x₂ 1 - 2 * y₂ 1) =
              -(2 * (x₁ 1 - x₂ 1)) + -2 * (y₁ 1 - y₂ 1); ring)]
        have hdy_le : ‖dyVec‖ ≤ 8 * ‖y₁ - y₂‖ := by
          refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg _))
          rw [mul_pow, fin2_norm_sq, fin2_norm_sq]
          have h0 := pow_le_pow_left₀ (abs_nonneg _) (hdpl_lip (y₁ 0) (y₂ 0)) 2
          rw [sq_abs, mul_pow, sq_abs, show y₁ 0 - y₂ 0 = (y₁ - y₂) 0 from rfl] at h0
          change (-(dpl (y₁ 0) - dpl (y₂ 0))) ^ 2 + (-2 * (y₁ 1 - y₂ 1)) ^ 2 ≤
            8 ^ 2 * ((y₁ - y₂) 0 ^ 2 + (y₁ - y₂) 1 ^ 2)
          rw [show (y₁ - y₂) 1 = y₁ 1 - y₂ 1 from rfl]; nlinarith [sq_nonneg (y₁ 1 - y₂ 1)]
        refine (norm_add_le _ _).trans ?_; rw [norm_neg]
        exact add_le_add (norm_toLp_coord1_le zero_le_two x₁ x₂) hdy_le⟩
  have hSC : SatisfiesStronglyConvexX 2 f :=
    (satisfiesStronglyConvexX_iff_tangent_ge hLip).2 ⟨two_pos, fun x₁ x₂ y ↦ by
      rw [hgx_eq, fin2_inner, fin2_norm_sq]
      change (2 / 2 : ℝ) * ((x₁ 0 - x₂ 0) ^ 2 + (x₁ 1 - x₂ 1) ^ 2) ≤
        f x₁ y - f x₂ y - (2 * x₂ 0 * (x₁ 0 - x₂ 0) + (2 * x₂ 1 - 2 * y 1) * (x₁ 1 - x₂ 1))
      dsimp [f]; linarith⟩
  have hcoupled : ∃ y x₁ x₂ : E, gradY f x₁ y ≠ gradY f x₂ y := by
    refine ⟨0, 0, WithLp.toLp 2 ![0, 1], fun h ↦ ?_⟩
    have h1 := congr_arg (fun u : E ↦ u 1) h; rw [hgy_eq, hgy_eq] at h1
    change -2 * (0 : ℝ) - 2 * 0 = -2 * 1 - 2 * 0 at h1; norm_num at h1
  have hmin_x : ∀ y : E, (WithLp.toLp 2 ![0, y 1] : E) ∈ argminSet f y := fun y ↦
    mem_argminSet_iff.2 fun x ↦ by
      change 0 ^ 2 + y 1 ^ 2 - 2 * y 1 * y 1 - y 1 ^ 2 - TauCeti.plNonconvexWitness (y 0) ≤ f x y
      dsimp [f]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - y 1)]
  have hdual : ∀ y : E, dualMinVal f y = -2 * y 1 ^ 2 - TauCeti.plNonconvexWitness (y 0) :=
    fun y ↦ by
      rw [dualMinVal_eq_of_mem_argminSet (hmin_x y)]
      change (0 : ℝ) ^ 2 + y 1 ^ 2 - 2 * y 1 * y 1 - y 1 ^ 2 -
        TauCeti.plNonconvexWitness (y 0) = _; ring
  have hbdd : BddAbove (Set.range (dualMinVal f)) :=
    ⟨0, fun _ ⟨y, hy⟩ ↦ hy ▸ (hdual y ▸
      by linarith [sq_nonneg (y 1), TauCeti.plNonconvexWitness_nonneg (y 0)])⟩
  have hdual0 : -TauCeti.plNonconvexWitness 0 ≤ maximinVal f := by
    have hle : dualMinVal f 0 ≤ maximinVal f := by rw [maximinVal_def]; exact le_csSup hbdd ⟨0, rfl⟩
    rw [hdual 0, show (0 : E) 0 = 0 from rfl, show (0 : E) 1 = 0 from rfl] at hle; linarith
  have hv2_pos : 0 < stronglyConvexV2 f x₀ y₀ := by
    rw [stronglyConvexV2_def, show f x₀ y₀ = -2 - TauCeti.plNonconvexWitness 0 by
      change (0 : ℝ) ^ 2 + 1 ^ 2 - 2 * 1 * 1 - 1 ^ 2 - TauCeti.plNonconvexWitness 0 = _; ring]
    linarith
  have hgx0 : gradX f x₀ y₀ = 0 := by
    rw [hgx_eq]
    exact fin2_ext (by change 2 * (0 : ℝ) = 0; ring) (by change 2 * (1 : ℝ) - 2 * 1 = 0; ring)
  have hgy0_ne : gradY f x₀ y₀ ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun u : E ↦ u 1) h0; rw [hgy_eq] at h1
    change -2 * (1 : ℝ) - 2 * 1 = 0 at h1; norm_num at h1
  have hj0_ne : jointGradNorm f x₀ y₀ ≠ 0 := fun hj ↦ hgy0_ne (jointGradNorm_eq_zero_iff.1 hj).2
  have hpos := hLip.sInf_jointGradNorm_pos_of_isGDADTrajectory
    (hLip.isGDADTrajectory_gdad (stronglyConvexAlpha 2) (stronglyConvexBeta 2) x₀ y₀)
    (by simpa only [gdadX_zero, gdadY_zero] using hj0_ne) (zero_le_one : (0 : ℝ) ≤ 1)
  have hrhs_zero : (2 : ℝ) * Real.sqrt (2 * stronglyConvexV1 f (stronglyConvexAlpha 2) x₀ y₀) /
      Real.sqrt 1 + 2 * (2 : ℝ) * ‖gradX f x₀ y₀‖ / Real.sqrt (2 * 1) = 0 := by
    rw [stronglyConvexV1_def, hgx0, smul_zero, norm_zero]; simp
  exact ⟨hLip, hSC, hnonconc, hcoupled, hbdd, hv2_pos, by rw [hrhs_zero]; exact not_le.2 hpos⟩

/-- **Counterexample to the `stronglyConvexV2`-restored bound `\label{stronglyconvex:thm:rate}`
when `μx ^ 2 > 8 * Lxy ^ 2`**: on `EuclideanSpace ℝ (Fin 2)` with `Lx = 2`, `Ly = 1`,
`Lxy = 1 / 100`, and `μx = 2`, there exist a coupled smooth strongly convex saddle `f` and an
initial state `(x₀, y₀)` with `0 < stronglyConvexV2 f x₀ y₀` for which the GDAD trajectory violates
even the `stronglyConvexV2`-restored inequality at `T = 1`. -/
theorem exists_stronglyConvex_printed_thm4_regime_false_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ y₀ : EuclideanSpace ℝ (Fin 2)),
      HasBlockLipschitzGrad 2 1 (1 / 100) f ∧
      SatisfiesStronglyConvexX 2 f ∧
      BddAbove (Set.range (dualMinVal f)) ∧
      (∃ y x₁ x₂, gradY f x₁ y ≠ gradY f x₂ y) ∧
      0 < stronglyConvexV2 f x₀ y₀ ∧
      ¬ (sInf ((fun t ↦ jointGradNorm f
            (gdadX f (stronglyConvexAlpha 2) (stronglyConvexBeta (1 / 100)) x₀ y₀ t)
            (gdadY f (stronglyConvexAlpha 2) (stronglyConvexBeta (1 / 100)) x₀ y₀ t)) ''
          Set.Icc 0 1) ≤
        (1 / 100 : ℝ) * Real.sqrt (2 * stronglyConvexV2 f x₀ y₀) / Real.sqrt 1 +
          2 * (1 / 100 : ℝ) * ‖gradX f x₀ y₀‖ / Real.sqrt (2 * 1)) := by
  obtain ⟨g, y₀, x₀, hLip_g, hSC_g, hbdd_g, hcoupled_g, hv1_pos, hfalse_g⟩ :=
    exists_stronglyConcave_printed_thm3_false_fin_two
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun x y ↦ -g y x
  have hg_eq : (fun y x ↦ -f x y) = g := by ext y x; simp [f]
  have hLip : HasBlockLipschitzGrad 2 1 (1 / 100) f := by
    simpa only [f] using hLip_g.swap_neg
  have hSC : SatisfiesStronglyConvexX 2 f := by
    rw [← satisfiesStronglyConcaveY_swap_neg, hg_eq]
    exact hSC_g
  have hbdd : BddAbove (Set.range (dualMinVal f)) := by
    rw [← bddBelow_primalMaxVal_swap_neg_iff, hg_eq]
    exact hbdd_g
  have hcoupled : ∃ y x₁ x₂, gradY f x₁ y ≠ gradY f x₂ y := by
    rcases hcoupled_g with ⟨y, x₁, x₂, hne⟩
    refine ⟨y, x₁, x₂, fun heq ↦ hne ?_⟩
    rw [← hg_eq, gradX_swap_neg, gradX_swap_neg, heq]
  have hv2_eq : stronglyConvexV2 f x₀ y₀ = stronglyConcaveV1 g y₀ x₀ := by
    rw [← stronglyConcaveV1_swap_neg, hg_eq]
  have hgx_norm : ‖gradX f x₀ y₀‖ = ‖gradY g y₀ x₀‖ := by
    rw [← hg_eq, gradY_swap_neg, norm_neg]
  have htraj_f := hLip.isGDADTrajectory_gdad
    (stronglyConvexAlpha 2) (stronglyConvexBeta (1 / 100)) x₀ y₀
  have htraj_g : IsGDADTrajectory g (stronglyConcaveAlpha (1 / 100)) (stronglyConcaveBeta 2)
      (gdadY f (stronglyConvexAlpha 2) (stronglyConvexBeta (1 / 100)) x₀ y₀)
      (gdadX f (stronglyConvexAlpha 2) (stronglyConvexBeta (1 / 100)) x₀ y₀) := by
    simpa only [hg_eq] using isGDADTrajectory_swap_neg_stronglyConvex htraj_f
  have hg_curve : (fun t ↦ jointGradNorm f
        (gdadX f (stronglyConvexAlpha 2) (stronglyConvexBeta (1 / 100)) x₀ y₀ t)
        (gdadY f (stronglyConvexAlpha 2) (stronglyConvexBeta (1 / 100)) x₀ y₀ t)) =
      fun t ↦ jointGradNorm g
        (gdadX g (stronglyConcaveAlpha (1 / 100)) (stronglyConcaveBeta 2) y₀ x₀ t)
        (gdadY g (stronglyConcaveAlpha (1 / 100)) (stronglyConcaveBeta 2) y₀ x₀ t) := by
    ext t
    obtain ⟨hyt, hxt⟩ := hLip_g.eq_gdad_of_isGDADTrajectory htraj_g t
    rw [gdadY_zero, gdadX_zero] at hyt hxt
    rw [← jointGradNorm_swap_neg, hg_eq, hyt, hxt]
  refine ⟨f, x₀, y₀, hLip, hSC, hbdd, hcoupled, by linarith, ?_⟩
  rwa [hg_curve, hv2_eq, hgx_norm]

/-- **Coupled 2D strongly convex–nonconcave witness** satisfying `¬ ConcaveOn ℝ Set.univ (f 0)`,
genuine gradient coupling `∃ y x₁ x₂, gradY f x₁ y ≠ gradY f x₂ y`,
`HasBlockLipschitzGrad 2 8 2 f`, `SatisfiesStronglyConvexX 2 f` (with `2 ^ 2 ≤ 8 * 2 ^ 2`), and
`BddAbove (Set.range (dualMinVal f))`. -/
theorem exists_stronglyConvex_nonconcave_witness_fin_two :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      ¬ ConcaveOn ℝ Set.univ (f 0) ∧
      (∃ y x₁ x₂, gradY f x₁ y ≠ gradY f x₂ y) ∧
      HasBlockLipschitzGrad 2 8 2 f ∧
      SatisfiesStronglyConvexX 2 f ∧
      BddAbove (Set.range (dualMinVal f)) := by
  obtain ⟨f, _, _, hLip, hSC, hnonconc, hcoupled, hbdd, _, _⟩ :=
    exists_stronglyConvex_printed_thm4_v1_false_fin_two
  exact ⟨f, hnonconc, hcoupled, hLip, hSC, hbdd⟩

end Witnesses

end Papers.arxiv_2112_09579
end
