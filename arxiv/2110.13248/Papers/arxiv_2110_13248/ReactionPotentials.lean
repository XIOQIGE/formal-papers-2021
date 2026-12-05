module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Anatoly Alikhanov, Yalchin
   Efendiev, Wing Tat Leung, "Partially Explicit Time Discretization for Nonlinear Time
   Fractional Diffusion Equations", arXiv:2110.13248, https://arxiv.org/abs/2110.13248, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106440. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple

import Mathlib.Analysis.Calculus.Taylor

/-!
# Nemytskii Reaction Potentials and Fréchet Hessian Calculus

This module develops scalar $C^2$ reaction densities with uniform second-derivative bounds
`IsBoundedHessianDensity`, $L^2(\mu)$ Nemytskii reaction functionals `nemytskiiPotential`,
reaction operators `nemytskiiReaction`, and continuous bilinear second variations
`nemytskiiHessian` (`arXiv:2110.13248v1`).

## Main declarations

- `IsBoundedHessianDensity`: $C^2$ scalar reaction densities with uniform bounds
  `-b_low ≤ Ψ''(s)` and `|Ψ''(s)| ≤ B`.
- `nemytskiiPotential`, `nemytskiiReaction`, `nemytskiiHessian`: $L^2(\mu)$ Nemytskii reaction
  functional, gradient, and continuous bilinear second variation.
- `hasFDerivAt_nemytskiiPotential`, `norm_nemytskiiReaction_sub_le`,
  `nemytskiiHessian_ge`, `abs_nemytskiiHessian_le`: Fréchet differentiability, Lipschitz
  continuity, and second-variation semi-convexity and boundedness on $L^2(\mu)$.

## Source correspondence

- Section 2 (`paper1.tex`, lines 223–243): reaction potential
  assumptions `δ²G(u)(v, v) ≥ b(u) ‖v‖²` (`-b_low ≤ b(u)`) and
  `|δ²G(u)(w, v)| ≤ B ‖v‖ ‖w‖`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

/-! ### 1. Admissible $C^2$ Scalar Reaction Densities -/

/-- A scalar $C^2$ reaction potential density `Ψ : ℝ → ℝ` with uniform lower and upper Hessian
bounds `-b_low ≤ Ψ''(s)` and `|Ψ''(s)| ≤ B`. -/
class IsBoundedHessianDensity (Ψ : ℝ → ℝ) (b_low B : ℝ) : Prop where
  /-- The potential density `Ψ` is twice continuously differentiable on `ℝ`. -/
  contDiff : ContDiff ℝ 2 Ψ
  /-- Positivity of the negative-curvature lower bound parameter `b_low`. -/
  b_low_pos : 0 < b_low
  /-- Positivity of the global Hessian upper bound parameter `B`. -/
  B_pos : 0 < B
  /-- Uniform lower bound `-b_low ≤ Ψ''(s)` for all `s : ℝ`. -/
  iteratedDeriv_two_lower : ∀ s : ℝ, -b_low ≤ iteratedDeriv 2 Ψ s
  /-- Uniform absolute bound `|Ψ''(s)| ≤ B` for all `s : ℝ`. -/
  iteratedDeriv_two_upper : ∀ s : ℝ, |iteratedDeriv 2 Ψ s| ≤ B

section ScalarEstimates

variable {Ψ : ℝ → ℝ} {b_low B : ℝ}

lemma IsBoundedHessianDensity.differentiable [IsBoundedHessianDensity Ψ b_low B] :
    Differentiable ℝ Ψ :=
  (IsBoundedHessianDensity.contDiff (Ψ := Ψ) (b_low := b_low) (B := B)).differentiable
    (by norm_num)

lemma IsBoundedHessianDensity.differentiable_deriv [IsBoundedHessianDensity Ψ b_low B] :
    Differentiable ℝ (deriv Ψ) :=
  (IsBoundedHessianDensity.contDiff (Ψ := Ψ) (b_low := b_low) (B := B)).differentiable_deriv_two

lemma IsBoundedHessianDensity.continuous_iteratedDeriv_two [IsBoundedHessianDensity Ψ b_low B] :
    Continuous (iteratedDeriv 2 Ψ) :=
  (IsBoundedHessianDensity.contDiff (Ψ := Ψ) (b_low := b_low) (B := B)).continuous_iteratedDeriv
    2 (le_refl 2)

/-- Global `B`-Lipschitz bound on `deriv Ψ` for any bounded-Hessian density. -/
theorem IsBoundedHessianDensity.abs_deriv_sub_deriv_le (b_low : ℝ)
    [IsBoundedHessianDensity Ψ b_low B] (s t : ℝ) :
    |deriv Ψ s - deriv Ψ t| ≤ B * |s - t| := by
  have hbound : ∀ x : ℝ, ‖deriv (deriv Ψ) x‖ ≤ B := fun x ↦ by
    rw [Real.norm_eq_abs, show deriv (deriv Ψ) x = iteratedDeriv 2 Ψ x by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
    exact IsBoundedHessianDensity.iteratedDeriv_two_upper (Ψ := Ψ) (b_low := b_low) x
  have hdiff : ∀ x ∈ (univ : Set ℝ), DifferentiableAt ℝ (deriv Ψ) x := fun x _ ↦
    IsBoundedHessianDensity.differentiable_deriv (Ψ := Ψ) (b_low := b_low) (B := B) x
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff
      (fun x _ ↦ hbound x) (mem_univ t) (mem_univ s)

/-- Global linear growth bound `|Ψ'(s)| ≤ |Ψ'(0)| + B * |s|`. -/
theorem IsBoundedHessianDensity.abs_deriv_le (b_low : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    (s : ℝ) : |deriv Ψ s| ≤ |deriv Ψ 0| + B * |s| := by
  have h := IsBoundedHessianDensity.abs_deriv_sub_deriv_le (Ψ := Ψ) b_low (B := B) s 0
  rw [sub_zero] at h
  linarith [abs_sub_abs_le_abs_sub (deriv Ψ s) (deriv Ψ 0)]

/-- First-order Taylor remainder bound `|Ψ (s + h) - Ψ s - Ψ'(s) * h| ≤ (B / 2) * h ^ 2`. -/
theorem IsBoundedHessianDensity.abs_sub_linear_le (b_low : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    (s h : ℝ) : |Ψ (s + h) - Ψ s - deriv Ψ s * h| ≤ (B / 2) * h ^ 2 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hx : s ≠ s + h := fun heq ↦ hh (by linarith)
  have hc : ContDiff ℝ 2 Ψ :=
    IsBoundedHessianDensity.contDiff (Ψ := Ψ) (b_low := b_low) (B := B)
  have hcont : ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞ω) Ψ (uIcc s (s + h)) :=
    (hc.of_le (by norm_num)).contDiffOn
  obtain ⟨ξ, _, hξ⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx hcont
  have htaylor : taylorWithinEval Ψ 1 (uIcc s (s + h)) s (s + h) = Ψ s + deriv Ψ s * h := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    have h1 : iteratedDerivWithin 1 Ψ (uIcc s (s + h)) s = deriv Ψ s := by
      rw [iteratedDerivWithin_one]
      have hud : UniqueDiffWithinAt ℝ (uIcc s (s + h)) s :=
        (uniqueDiffOn_uIcc hx) s (left_mem_uIcc)
      exact (IsBoundedHessianDensity.differentiable (Ψ := Ψ) (b_low := b_low)
        (B := B) s).hasDerivAt.hasDerivWithinAt.derivWithin hud
    rw [h1]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, smul_eq_mul, zero_add, pow_one,
      add_sub_cancel_left]
    ring
  rw [htaylor] at hξ
  have heq : Ψ (s + h) - Ψ s - deriv Ψ s * h =
      iteratedDeriv 2 Ψ ξ * h ^ 2 / 2 := by
    have hfac : (((1 + 1 : ℕ).factorial) : ℝ) = 2 := by norm_num [Nat.factorial]
    have hexp : s + h - s = h := by ring
    have hξ' : Ψ (s + h) - (Ψ s + deriv Ψ s * h) =
        iteratedDeriv 2 Ψ ξ * h ^ 2 / 2 := by
      simpa [hfac, hexp] using hξ
    linarith
  rw [heq, abs_div, abs_mul, abs_pow, show |(2 : ℝ)| = 2 by norm_num]
  have hup := IsBoundedHessianDensity.iteratedDeriv_two_upper (Ψ := Ψ) (b_low := b_low) (B := B) ξ
  have hsq : |h| ^ 2 = h ^ 2 := sq_abs h
  rw [hsq]
  nlinarith [sq_nonneg h]

/-- Global quadratic growth bound `|Ψ s| ≤ |Ψ 0| + |Ψ'(0)| * |s| + (B / 2) * s ^ 2`. -/
theorem IsBoundedHessianDensity.abs_le_quadratic (b_low : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    (s : ℝ) : |Ψ s| ≤ |Ψ 0| + |deriv Ψ 0| * |s| + (B / 2) * s ^ 2 := by
  have hrem := IsBoundedHessianDensity.abs_sub_linear_le (Ψ := Ψ) b_low (B := B) 0 s
  rw [zero_add] at hrem
  have h1 : |Ψ s| ≤ |Ψ s - Ψ 0 - deriv Ψ 0 * s| + |Ψ 0 + deriv Ψ 0 * s| := by
    calc |Ψ s| = |(Ψ s - Ψ 0 - deriv Ψ 0 * s) + (Ψ 0 + deriv Ψ 0 * s)| := by ring_nf
      _ ≤ |Ψ s - Ψ 0 - deriv Ψ 0 * s| + |Ψ 0 + deriv Ψ 0 * s| := abs_add_le _ _
  have h2 : |Ψ 0 + deriv Ψ 0 * s| ≤ |Ψ 0| + |deriv Ψ 0| * |s| := by
    calc |Ψ 0 + deriv Ψ 0 * s| ≤ |Ψ 0| + |deriv Ψ 0 * s| := abs_add_le _ _
      _ = |Ψ 0| + |deriv Ψ 0| * |s| := by rw [abs_mul]
  linarith

end ScalarEstimates

/-! ### 2. Nemytskii Reaction Functional & Fréchet Calculus on $L^2(\mu)$ -/

section NemytskiiFunctional

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The $L^2(\mu)$ Nemytskii reaction potential functional
`G(u) = ∫ x, (Ψ (u x) - g₀ x * u x) ∂μ`. -/
def nemytskiiPotential (Ψ : ℝ → ℝ) (g₀ u : Lp ℝ 2 μ) : ℝ :=
  ∫ x, (Ψ (u x) - g₀ x * u x) ∂μ

lemma nemytskiiPotential_def (Ψ : ℝ → ℝ) (g₀ u : Lp ℝ 2 μ) :
    nemytskiiPotential μ Ψ g₀ u = ∫ x, (Ψ (u x) - g₀ x * u x) ∂μ := by
  rw [nemytskiiPotential]

/-- The $L^2(\mu)$ Nemytskii reaction operator `g(u) = Ψ'(u) - g₀`, returning `-g₀` outside the
sub-quadratic regime where `Ψ' ∘ u ∈ L^2(\mu)`. -/
def nemytskiiReaction (Ψ : ℝ → ℝ) (g₀ u : Lp ℝ 2 μ) : Lp ℝ 2 μ := by
  classical
  exact if h : MemLp (fun x ↦ deriv Ψ (u x)) 2 μ then
    h.toLp (fun x ↦ deriv Ψ (u x)) - g₀
  else
    -g₀

lemma nemytskiiReaction_def (Ψ : ℝ → ℝ) (g₀ u : Lp ℝ 2 μ) :
    nemytskiiReaction μ Ψ g₀ u = by
      classical
      exact if h : MemLp (fun x ↦ deriv Ψ (u x)) 2 μ then
        h.toLp (fun x ↦ deriv Ψ (u x)) - g₀
      else
        -g₀ := by
  rw [nemytskiiReaction]

section IntegrabilityAndDerivative

variable [IsFiniteMeasure μ] {Ψ : ℝ → ℝ}

/-- For a bounded-Hessian density `Ψ`, `x ↦ Ψ (u x)` is integrable for every `u ∈ L^2(\mu)`. -/
lemma integrable_comp_of_isBoundedHessianDensity (b_low B : ℝ)
    [IsBoundedHessianDensity Ψ b_low B] (u : Lp ℝ 2 μ) :
    Integrable (fun x ↦ Ψ (u x)) μ := by
  have hu_mem : MemLp (u : X → ℝ) 2 μ := Lp.memLp u
  have hu_int : Integrable (fun x ↦ |u x|) μ :=
    ((hu_mem.mono_exponent one_le_two).integrable (le_refl 1)).abs
  have hu_sq : Integrable (fun x ↦ (u x) ^ 2) μ := hu_mem.integrable_sq
  have hdom : Integrable (fun x ↦ |Ψ 0| + |deriv Ψ 0| * |u x| + (B / 2) * (u x) ^ 2) μ :=
    ((integrable_const |Ψ 0|).add (hu_int.const_mul |deriv Ψ 0|)).add
      (hu_sq.const_mul (B / 2))
  have hmeas : AEStronglyMeasurable (fun x ↦ Ψ (u x)) μ :=
    (IsBoundedHessianDensity.differentiable (Ψ := Ψ) (b_low := b_low)
      (B := B)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact IsBoundedHessianDensity.abs_le_quadratic (Ψ := Ψ) b_low (B := B) (u x)

/-- For a bounded-Hessian density `Ψ`, the Nemytskii integrand `Ψ (u x) - g₀ x * u x` is
integrable for all `g₀, u ∈ L^2(\mu)`. -/
theorem integrable_nemytskiiPotential (b_low B : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    (g₀ u : Lp ℝ 2 μ) :
    Integrable (fun x ↦ Ψ (u x) - g₀ x * u x) μ :=
  (integrable_comp_of_isBoundedHessianDensity μ b_low B u).sub
    ((Lp.memLp g₀).integrable_mul (Lp.memLp u))

/-- For a bounded-Hessian density `Ψ`, `x ↦ Ψ' (u x)` belongs to `L^2(\mu)`. -/
theorem memLp_deriv_comp (b_low B : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    (u : Lp ℝ 2 μ) :
    MemLp (fun x ↦ deriv Ψ (u x)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ deriv Ψ (u x)) μ :=
    (IsBoundedHessianDensity.differentiable_deriv (Ψ := Ψ) (b_low := b_low)
      (B := B)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have hdom : MemLp (fun x ↦ |deriv Ψ 0| + B * |u x|) 2 μ :=
    (memLp_const |deriv Ψ 0|).add (((Lp.memLp u).norm).const_mul B)
  refine hdom.of_le hmeas (.of_forall fun x ↦ ?_)
  have hB : 0 ≤ B := (IsBoundedHessianDensity.B_pos (Ψ := Ψ) (b_low := b_low)).le
  calc ‖deriv Ψ (u x)‖ = |deriv Ψ (u x)| := Real.norm_eq_abs _
    _ ≤ |deriv Ψ 0| + B * |u x| :=
      IsBoundedHessianDensity.abs_deriv_le (Ψ := Ψ) b_low (B := B) (u x)
    _ ≤ ‖|deriv Ψ 0| + B * ‖u x‖‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _

/-- Explicit almost-everywhere evaluation of `nemytskiiReaction μ Ψ g₀ u`. -/
theorem nemytskiiReaction_coeFn (b_low B : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    (g₀ u : Lp ℝ 2 μ) :
    (nemytskiiReaction μ Ψ g₀ u : X → ℝ) =ᵐ[μ] fun x ↦ deriv Ψ (u x) - g₀ x := by
  classical
  have hm := memLp_deriv_comp μ (Ψ := Ψ) b_low B u
  rw [nemytskiiReaction_def]
  split_ifs
  filter_upwards [Lp.coeFn_sub (hm.toLp (fun x ↦ deriv Ψ (u x))) g₀,
    hm.coeFn_toLp] with x hsub hto
  rw [hsub, Pi.sub_apply, hto]

/-- Pairing `nemytskiiReaction μ Ψ g₀ u` against `v ∈ L^2(\mu)` equals the integral of
`(Ψ'(u) - g₀) * v`. -/
theorem inner_nemytskiiReaction (b_low B : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    (g₀ u v : Lp ℝ 2 μ) :
    ⟪nemytskiiReaction μ Ψ g₀ u, v⟫_ℝ = ∫ x, (deriv Ψ (u x) - g₀ x) * v x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [nemytskiiReaction_coeFn μ (Ψ := Ψ) b_low B g₀ u] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- First-order Fréchet differentiability of `nemytskiiPotential μ Ψ g₀` on `L^2(\mu)`:
its derivative at `u` is `(ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)).gelfandDual
(nemytskiiReaction μ Ψ g₀ u)`. -/
theorem hasFDerivAt_nemytskiiPotential (b_low B : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    (g₀ u : Lp ℝ 2 μ) :
    HasFDerivAt (nemytskiiPotential μ Ψ g₀)
      ((ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)).gelfandDual
        (nemytskiiReaction μ Ψ g₀ u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hB : 0 < B := IsBoundedHessianDensity.B_pos (Ψ := Ψ) (b_low := b_low)
  filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ 2 μ)
      (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hε) hB)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have h_sub : nemytskiiPotential μ Ψ g₀ (u + h) - nemytskiiPotential μ Ψ g₀ u -
      ((ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)).gelfandDual
        (nemytskiiReaction μ Ψ g₀ u)) h =
      ∫ x, (Ψ ((u + h : Lp ℝ 2 μ) x) - Ψ (u x) - deriv Ψ (u x) * h x) ∂μ := by
    rw [nemytskiiPotential_def, nemytskiiPotential_def,
      ← integral_sub (integrable_nemytskiiPotential μ b_low B g₀ (u + h))
        (integrable_nemytskiiPotential μ b_low B g₀ u)]
    rw [ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply,
      inner_nemytskiiReaction μ (Ψ := Ψ) b_low B g₀ u h]
    have hint1 : Integrable (fun x ↦ (Ψ ((u + h : Lp ℝ 2 μ) x) - g₀ x * (u + h : Lp ℝ 2 μ) x) -
        (Ψ (u x) - g₀ x * u x)) μ :=
      (integrable_nemytskiiPotential μ b_low B g₀ (u + h)).sub
        (integrable_nemytskiiPotential μ b_low B g₀ u)
    have hint2 : Integrable (fun x ↦ (deriv Ψ (u x) - g₀ x) * h x) μ :=
      ((memLp_deriv_comp μ b_low B u).sub (Lp.memLp g₀)).integrable_mul (Lp.memLp h)
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u h] with x hadd
    rw [hadd, Pi.add_apply]
    ring
  rw [h_sub]
  have hint_rem : Integrable (fun x ↦ (B / 2) * (h x) ^ 2) μ :=
    (Lp.memLp h).integrable_sq.const_mul (B / 2)
  have hnorm_le : ‖∫ x, (Ψ ((u + h : Lp ℝ 2 μ) x) - Ψ (u x) - deriv Ψ (u x) * h x) ∂μ‖ ≤
      ∫ x, (B / 2) * (h x) ^ 2 ∂μ := by
    refine norm_integral_le_of_norm_le hint_rem ?_
    filter_upwards [Lp.coeFn_add u h] with x hadd
    rw [Real.norm_eq_abs, hadd, Pi.add_apply]
    exact IsBoundedHessianDensity.abs_sub_linear_le (Ψ := Ψ) b_low (B := B) (u x) (h x)
  have hint_sq : ∫ x, (h x) ^ 2 ∂μ = ‖h‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq h, L2.inner_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, sq]
  have hB2 : B * ‖h‖ ≤ 2 * ε := by
    have hlt := (lt_div_iff₀ hB).mp hh
    linarith
  calc ‖∫ x, (Ψ ((u + h : Lp ℝ 2 μ) x) - Ψ (u x) - deriv Ψ (u x) * h x) ∂μ‖
      ≤ ∫ x, (B / 2) * (h x) ^ 2 ∂μ := hnorm_le
    _ = (B / 2) * ∫ x, (h x) ^ 2 ∂μ := integral_const_mul _ _
    _ = (B / 2) * ‖h‖ ^ 2 := by rw [hint_sq]
    _ = (B * ‖h‖ / 2) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := by
      gcongr
      linarith

/-- Lipschitz continuity of the Nemytskii reaction map `u ↦ nemytskiiReaction μ Ψ g₀ u` in
`L^2(\mu)`: `‖nemytskiiReaction μ Ψ g₀ u - nemytskiiReaction μ Ψ g₀ v‖ ≤ B * ‖u - v‖`. -/
theorem norm_nemytskiiReaction_sub_le (b_low B : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    (g₀ u v : Lp ℝ 2 μ) :
    ‖nemytskiiReaction μ Ψ g₀ u - nemytskiiReaction μ Ψ g₀ v‖ ≤ B * ‖u - v‖ := by
  have hB : 0 < B := IsBoundedHessianDensity.B_pos (Ψ := Ψ) (b_low := b_low)
  have hdiff_ae : ((nemytskiiReaction μ Ψ g₀ u - nemytskiiReaction μ Ψ g₀ v : Lp ℝ 2 μ) :
      X → ℝ) =ᵐ[μ] fun x ↦ deriv Ψ (u x) - deriv Ψ (v x) := by
    filter_upwards [Lp.coeFn_sub (nemytskiiReaction μ Ψ g₀ u) (nemytskiiReaction μ Ψ g₀ v),
      nemytskiiReaction_coeFn μ (Ψ := Ψ) b_low B g₀ u,
      nemytskiiReaction_coeFn μ (Ψ := Ψ) b_low B g₀ v] with x hsub hu hv
    rw [hsub, Pi.sub_apply, hu, hv]
    ring
  have hsq : ‖nemytskiiReaction μ Ψ g₀ u - nemytskiiReaction μ Ψ g₀ v‖ ^ 2 ≤
      (B * ‖u - v‖) ^ 2 := by
    have hlhs : ‖nemytskiiReaction μ Ψ g₀ u - nemytskiiReaction μ Ψ g₀ v‖ ^ 2 =
        ∫ x, (deriv Ψ (u x) - deriv Ψ (v x)) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdiff_ae] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, sq]
    have hrhs : (B * ‖u - v‖) ^ 2 = ∫ x, B ^ 2 * (u x - v x) ^ 2 ∂μ := by
      rw [mul_pow, ← real_inner_self_eq_norm_sq (u - v), L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u v] with x hsub
      rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply]
      ring
    rw [hlhs, hrhs]
    have hint_l : Integrable (fun x ↦ (deriv Ψ (u x) - deriv Ψ (v x)) ^ 2) μ := by
      have hm : MemLp (fun x ↦ deriv Ψ (u x) - deriv Ψ (v x)) 2 μ :=
        (memLp_deriv_comp μ b_low B u).sub (memLp_deriv_comp μ b_low B v)
      exact hm.integrable_sq
    have hint_r : Integrable (fun x ↦ B ^ 2 * (u x - v x) ^ 2) μ :=
      (((Lp.memLp u).sub (Lp.memLp v)).integrable_sq).const_mul (B ^ 2)
    refine integral_mono hint_l hint_r fun x ↦ ?_
    have hpt := IsBoundedHessianDensity.abs_deriv_sub_deriv_le (Ψ := Ψ) b_low (B := B) (u x) (v x)
    have hsq_pt : (deriv Ψ (u x) - deriv Ψ (v x)) ^ 2 ≤ (B * |u x - v x|) ^ 2 := by
      rw [← sq_abs (deriv Ψ (u x) - deriv Ψ (v x))]
      gcongr
    calc (deriv Ψ (u x) - deriv Ψ (v x)) ^ 2
        ≤ (B * |u x - v x|) ^ 2 := hsq_pt
      _ = B ^ 2 * (u x - v x) ^ 2 := by rw [mul_pow, sq_abs]
  have h1 : 0 ≤ ‖nemytskiiReaction μ Ψ g₀ u - nemytskiiReaction μ Ψ g₀ v‖ := norm_nonneg _
  have h2 : 0 ≤ B * ‖u - v‖ := mul_nonneg hB.le (norm_nonneg _)
  nlinarith

end IntegrabilityAndDerivative

section HessianForm

/-- Majorant integrability `Integrable (fun x ↦ M * (|w x| * |z x|)) μ` on `L^2(\mu)`. -/
theorem integrable_mul_abs_mul (M : ℝ) (w z : Lp ℝ 2 μ) :
    Integrable (fun x ↦ M * (|w x| * |z x|)) μ := by
  have hint : Integrable (fun x ↦ M * |(w : X → ℝ) x * (z : X → ℝ) x|) μ :=
    (((Lp.memLp w).integrable_mul (Lp.memLp z)).abs).const_mul M
  simpa only [abs_mul] using hint

/-- Integrability of `φ * w * z` for essentially bounded measurable `φ` and `w, z ∈ L^2(\mu)`. -/
theorem integrable_weighted_mul {φ : X → ℝ} {M : ℝ}
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_bd : ∀ x, |φ x| ≤ M) (w z : Lp ℝ 2 μ) :
    Integrable (fun x ↦ φ x * w x * z x) μ := by
  refine (integrable_mul_abs_mul μ M w z).mono'
    ((hφ_meas.mul (Lp.aestronglyMeasurable w)).mul (Lp.aestronglyMeasurable z))
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hφ_bd x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Cauchy–Schwarz bound `∫ x, |w x| * |v x| ∂μ ≤ ‖w‖ * ‖v‖` on `L^2(\mu)`. -/
theorem integral_abs_mul_abs_le (w v : Lp ℝ 2 μ) :
    ∫ x, |w x| * |v x| ∂μ ≤ ‖w‖ * ‖v‖ := by
  have hw_abs : MemLp (fun x ↦ |w x|) 2 μ := (Lp.memLp w).norm
  have hv_abs : MemLp (fun x ↦ |v x|) 2 μ := (Lp.memLp v).norm
  let aw : Lp ℝ 2 μ := hw_abs.toLp (fun x ↦ |w x|)
  let av : Lp ℝ 2 μ := hv_abs.toLp (fun x ↦ |v x|)
  have haw_norm : ‖aw‖ = ‖w‖ := by
    rw [Lp.norm_toLp (fun x ↦ |w x|) hw_abs, Lp.norm_def]
    congr 1
    simpa only [Real.norm_eq_abs] using eLpNorm_norm (w : X → ℝ) (Lp.aestronglyMeasurable w)
  have hav_norm : ‖av‖ = ‖v‖ := by
    rw [Lp.norm_toLp (fun x ↦ |v x|) hv_abs, Lp.norm_def]
    congr 1
    simpa only [Real.norm_eq_abs] using eLpNorm_norm (v : X → ℝ) (Lp.aestronglyMeasurable v)
  calc ∫ x, |w x| * |v x| ∂μ = ⟪aw, av⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hw_abs.coeFn_toLp, hv_abs.coeFn_toLp] with x hwx hvx
        rw [RCLike.inner_apply, conj_trivial, hwx, hvx, mul_comm]
    _ ≤ ‖aw‖ * ‖av‖ := real_inner_le_norm _ _
    _ = ‖w‖ * ‖v‖ := by rw [haw_norm, hav_norm]

/-- Continuous bilinear second variation (Hessian) of `nemytskiiPotential μ Ψ g₀` at `u ∈ L^2(\mu)`,
sending `(w, v)` to `∫ x, Ψ''(u x) * w x * v x ∂μ` (totalized to `0` when `Ψ'' ∘ u` is not
essentially bounded, and agreeing with the exact integral whenever `Ψ''` is bounded). -/
def nemytskiiHessian (Ψ : ℝ → ℝ) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ := by
  classical
  exact if hB : ∃ M : ℝ, 0 ≤ M ∧ (∀ s : ℝ, |iteratedDeriv 2 Ψ s| ≤ M) ∧
      AEStronglyMeasurable (fun x ↦ iteratedDeriv 2 Ψ (u x)) μ then
    let M := Classical.choose hB
    have hM := Classical.choose_spec hB
    have hint : ∀ w z : Lp ℝ 2 μ, Integrable (fun x ↦ iteratedDeriv 2 Ψ (u x) * w x * z x) μ :=
      fun w z ↦ integrable_weighted_mul μ hM.2.2 (fun x ↦ hM.2.1 (u x)) w z
    let bil : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦
          { toFun := fun v ↦ ∫ x, iteratedDeriv 2 Ψ (u x) * w x * v x ∂μ
            map_add' := fun v₁ v₂ ↦ by
              rw [← integral_add (hint w v₁) (hint w v₂)]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_add v₁ v₂] with x hx; rw [hx, Pi.add_apply]; ring
            map_smul' := fun c v ↦ by
              simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_smul c v] with x hx
              rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
        map_add' := fun w₁ w₂ ↦ by
          ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [← integral_add (hint w₁ v) (hint w₂ v)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add w₁ w₂] with x hx; rw [hx, Pi.add_apply]; ring
        map_smul' := fun c w ↦ by
          ext v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
            ← integral_const_mul, RingHom.id_apply]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c w] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
    bil.mkContinuous₂ M fun w v ↦ by
      simp only [bil, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hdom := integrable_mul_abs_mul μ M w v
      have hle1 : |∫ x, iteratedDeriv 2 Ψ (u x) * w x * v x ∂μ| ≤
          ∫ x, M * (|w x| * |v x|) ∂μ := by
        calc |∫ x, iteratedDeriv 2 Ψ (u x) * w x * v x ∂μ|
            ≤ ∫ x, |iteratedDeriv 2 Ψ (u x) * w x * v x| ∂μ := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun x ↦ iteratedDeriv 2 Ψ (u x) * w x * v x)
          _ ≤ ∫ x, M * (|w x| * |v x|) ∂μ := by
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hdom
                (.of_forall fun x ↦ ?_)
              dsimp only; rw [mul_assoc, abs_mul, abs_mul]
              exact mul_le_mul_of_nonneg_right (hM.2.1 (u x))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      calc |∫ x, iteratedDeriv 2 Ψ (u x) * w x * v x ∂μ|
          ≤ ∫ x, M * (|w x| * |v x|) ∂μ := hle1
        _ = M * ∫ x, |w x| * |v x| ∂μ := integral_const_mul _ _
        _ ≤ M * (‖w‖ * ‖v‖) := mul_le_mul_of_nonneg_left (integral_abs_mul_abs_le μ w v) hM.1
        _ = M * ‖w‖ * ‖v‖ := by ring
  else
    0

/-- Evaluation formula for `nemytskiiHessian μ Ψ u w v` when `Ψ` has bounded second derivative. -/
theorem nemytskiiHessian_apply {Ψ : ℝ → ℝ} (b_low B : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    (u w v : Lp ℝ 2 μ) :
    nemytskiiHessian μ Ψ u w v = ∫ x, iteratedDeriv 2 Ψ (u x) * w x * v x ∂μ := by
  classical
  have hB : ∃ M : ℝ, 0 ≤ M ∧ (∀ s : ℝ, |iteratedDeriv 2 Ψ s| ≤ M) ∧
      AEStronglyMeasurable (fun x ↦ iteratedDeriv 2 Ψ (u x)) μ :=
    ⟨B, (IsBoundedHessianDensity.B_pos (Ψ := Ψ) (b_low := b_low)).le,
      fun s ↦ IsBoundedHessianDensity.iteratedDeriv_two_upper (Ψ := Ψ) (b_low := b_low) s,
      (IsBoundedHessianDensity.continuous_iteratedDeriv_two (Ψ := Ψ) (b_low := b_low)
        (B := B)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)⟩
  rw [nemytskiiHessian]
  simp only [hB, ↓reduceDIte]
  rfl

/-- Symmetry of the Nemytskii Hessian bilinear form. -/
theorem nemytskiiHessian_symm {Ψ : ℝ → ℝ} (b_low B : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    (u w v : Lp ℝ 2 μ) :
    nemytskiiHessian μ Ψ u w v = nemytskiiHessian μ Ψ u v w := by
  simp only [nemytskiiHessian_apply μ b_low B]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  ring

end HessianForm

section BoundedHessianBounds

/-- Lower semi-convexity bound `-b_low * ‖v‖ ^ 2 ≤ nemytskiiHessian μ Ψ u v v`
(`paper1.tex` line 233). -/
theorem nemytskiiHessian_ge {Ψ : ℝ → ℝ} (b_low B : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    (u v : Lp ℝ 2 μ) :
    -b_low * ‖v‖ ^ 2 ≤ nemytskiiHessian μ Ψ u v v := by
  rw [nemytskiiHessian_apply μ b_low B]
  have hint_r : Integrable (fun x ↦ iteratedDeriv 2 Ψ (u x) * v x * v x) μ :=
    integrable_weighted_mul μ
      ((IsBoundedHessianDensity.continuous_iteratedDeriv_two (Ψ := Ψ) (b_low := b_low)
        (B := B)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      (fun x ↦ IsBoundedHessianDensity.iteratedDeriv_two_upper (Ψ := Ψ) (b_low := b_low)
        (B := B) (u x))
      v v
  have hint_l : Integrable (fun x ↦ -b_low * (v x) ^ 2) μ :=
    (Lp.memLp v).integrable_sq.const_mul (-b_low)
  have hsq : -b_low * ‖v‖ ^ 2 = ∫ x, -b_low * (v x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq v, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq]
  rw [hsq]
  refine integral_mono hint_l hint_r fun x ↦ ?_
  have hlow := IsBoundedHessianDensity.iteratedDeriv_two_lower (Ψ := Ψ) (b_low := b_low)
    (B := B) (u x)
  calc -b_low * (v x) ^ 2 ≤ iteratedDeriv 2 Ψ (u x) * (v x) ^ 2 :=
      mul_le_mul_of_nonneg_right hlow (sq_nonneg _)
    _ = iteratedDeriv 2 Ψ (u x) * v x * v x := by ring

/-- Upper boundedness of the Nemytskii Hessian `|nemytskiiHessian μ Ψ u w v| ≤ B * ‖v‖ * ‖w‖`
(`paper1.tex` line 240). -/
theorem abs_nemytskiiHessian_le {Ψ : ℝ → ℝ} (b_low B : ℝ) [IsBoundedHessianDensity Ψ b_low B]
    (u w v : Lp ℝ 2 μ) :
    |nemytskiiHessian μ Ψ u w v| ≤ B * ‖v‖ * ‖w‖ := by
  rw [nemytskiiHessian_apply μ b_low B]
  have hB : 0 ≤ B := (IsBoundedHessianDensity.B_pos (Ψ := Ψ) (b_low := b_low)).le
  have hdom : Integrable (fun x ↦ B * (|w x| * |v x|)) μ :=
    integrable_mul_abs_mul μ B w v
  have hle1 : |∫ x, iteratedDeriv 2 Ψ (u x) * w x * v x ∂μ| ≤
      ∫ x, B * (|w x| * |v x|) ∂μ := by
    calc |∫ x, iteratedDeriv 2 Ψ (u x) * w x * v x ∂μ|
        ≤ ∫ x, |iteratedDeriv 2 Ψ (u x) * w x * v x| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x ↦ iteratedDeriv 2 Ψ (u x) * w x * v x)
      _ ≤ ∫ x, B * (|w x| * |v x|) ∂μ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hdom
            (.of_forall fun x ↦ ?_)
          dsimp only
          rw [mul_assoc, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (IsBoundedHessianDensity.iteratedDeriv_two_upper (Ψ := Ψ) (b_low := b_low) (u x))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  calc |∫ x, iteratedDeriv 2 Ψ (u x) * w x * v x ∂μ|
      ≤ ∫ x, B * (|w x| * |v x|) ∂μ := hle1
    _ = B * ∫ x, |w x| * |v x| ∂μ := integral_const_mul _ _
    _ ≤ B * (‖w‖ * ‖v‖) := mul_le_mul_of_nonneg_left (integral_abs_mul_abs_le μ w v) hB
    _ = B * ‖v‖ * ‖w‖ := by ring

end BoundedHessianBounds

end NemytskiiFunctional

end Papers.arxiv_2110_13248
