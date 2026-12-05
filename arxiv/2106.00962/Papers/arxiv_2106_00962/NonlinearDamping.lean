module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, "Convergent dynamics of
   optimal nonlinear damping control", arXiv:2106.00962 (v1), https://arxiv.org/abs/2106.00962.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00962.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Optimal Nonlinear Damping Control (`arXiv:2106.00962v1`, Section 2.2)

Formalization of Section 2.2 (`\label{sec:2:sub:2}`, Equations (4)–(6), first and second
Remark 3, Figures 1–2; `Automatica2021_mr_v1.tex`, lines 237–318) of Michael Ruderman,
*"Convergent dynamics of optimal nonlinear damping control"* (`arXiv:2106.00962v1`), inside
`namespace Papers.arxiv_2106_00962` under standard Lean axioms. Covers ODE (4)–(5) algebra
with `Real.sign`, attractor locus (6), Gaussian trajectories and asymptotic slope `x₂/x₁ → -∞`,
first integrals, 4-quadrant general initial-condition trajectories
(`exists_nonautForwardSolution_optimalNonlinearDampingField`), Remark 3 logarithmic decay and
saturation (`hasDerivAt_saturatedNonlinearDampingTraj_of_init_lt`), and Figure 2 gain scaling.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2106_00962

/-! ### 1. Unregularized optimal nonlinear damping vector field (Equations (4)–(5)) -/

private theorem mul_sign_eq_abs (u : ℝ) : u * Real.sign u = |u| := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.sign_of_neg hu, abs_of_neg hu]; ring
  · simp
  · rw [Real.sign_of_pos hu, abs_of_pos hu, mul_one]

private theorem sign_mul_of_pos {c : ℝ} (hc : 0 < c) (u : ℝ) : Real.sign (c * u) = Real.sign u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hu), Real.sign_of_neg hu]
  · simp
  · rw [Real.sign_of_pos (mul_pos hc hu), Real.sign_of_pos hu]

/-- Algebraic equivalence of `optimalNonlinearDampingAccel` with `-k * x₁ - (|x₂| * x₂) / |x₁|`. -/
theorem optimalNonlinearDampingAccel_eq_sub_div (k x₁ x₂ : ℝ) :
    optimalNonlinearDampingAccel k x₁ x₂ = -k * x₁ - (|x₂| * x₂) / |x₁| := by
  rw [optimalNonlinearDampingAccel_def, div_eq_mul_inv, ← mul_sign_eq_abs x₂]; ring
/-- The optimal nonlinear damping acceleration vanishes at `(0, 0)`. -/
theorem optimalNonlinearDampingAccel_zero_zero (k : ℝ) :
    optimalNonlinearDampingAccel k 0 0 = 0 := by simp
/-- The origin `(0, 0)` is an equilibrium of `optimalNonlinearDampingField`. -/
@[simp, grind =] theorem optimalNonlinearDampingField_zero (k : ℝ) :
    optimalNonlinearDampingField k (0, 0) = (0, 0) := by simp [optimalNonlinearDampingField_def]

/-- In quadrants II/IV (`x₁ * x₂ ≤ 0`, `x₁ ≠ 0`), acceleration equals `-k * x₁ + x₂ ^ 2 / x₁`. -/
theorem optimalNonlinearDampingAccel_eq_of_mul_nonpos {k x₁ x₂ : ℝ} (hx₁ : x₁ ≠ 0)
    (hq : x₁ * x₂ ≤ 0) : optimalNonlinearDampingAccel k x₁ x₂ = -k * x₁ + x₂ ^ 2 / x₁ := by
  rw [optimalNonlinearDampingAccel_eq_sub_div]
  rcases lt_or_gt_of_ne hx₁ with hneg | hpos
  · rw [abs_of_neg hneg, abs_of_nonneg (by nlinarith : 0 ≤ x₂)]; ring
  · rw [abs_of_pos hpos, abs_of_nonpos (by nlinarith : x₂ ≤ 0)]; ring

/-- In quadrants I/III (`0 ≤ x₁ * x₂`, `x₁ ≠ 0`), acceleration equals `-k * x₁ - x₂ ^ 2 / x₁`. -/
theorem optimalNonlinearDampingAccel_eq_of_mul_nonneg {k x₁ x₂ : ℝ} (hx₁ : x₁ ≠ 0)
    (hq : 0 ≤ x₁ * x₂) : optimalNonlinearDampingAccel k x₁ x₂ = -k * x₁ - x₂ ^ 2 / x₁ := by
  rw [optimalNonlinearDampingAccel_eq_sub_div]
  rcases lt_or_gt_of_ne hx₁ with hneg | hpos
  · rw [abs_of_neg hneg, abs_of_nonpos (by nlinarith : x₂ ≤ 0)]; ring
  · rw [abs_of_pos hpos, abs_of_nonneg (by nlinarith : 0 ≤ x₂)]; ring

/-! ### 2. Attractor and horizontal-tangent locus (Equation (6)) -/

/-- The attractor locus residual vanishes if and only if `x₂ = -√k * x₁`. -/
theorem nonlinearDampingAttractorLocus_eq_zero_iff (k x₁ x₂ : ℝ) :
    nonlinearDampingAttractorLocus k x₁ x₂ = 0 ↔ x₂ = -Real.sqrt k * x₁ := by
  rw [nonlinearDampingAttractorLocus_def]; constructor <;> intro h <;> linarith

/-- On `{x₁ ≠ 0}` with `0 ≤ k`, vertical acceleration vanishes along `x₂ + √k * x₁ = 0`. -/
theorem optimalNonlinearDampingAccel_eq_zero_of_attractorLocus {k x₁ x₂ : ℝ} (hk : 0 ≤ k)
    (hx₁ : x₁ ≠ 0) (h : nonlinearDampingAttractorLocus k x₁ x₂ = 0) :
    optimalNonlinearDampingAccel k x₁ x₂ = 0 := by
  have hx₂ := (nonlinearDampingAttractorLocus_eq_zero_iff k x₁ x₂).mp h
  have hq : x₁ * x₂ ≤ 0 := by rw [hx₂]; nlinarith [mul_nonneg (Real.sqrt_nonneg k) (sq_nonneg x₁)]
  rw [optimalNonlinearDampingAccel_eq_of_mul_nonpos hx₁ hq, hx₂]
  field_simp [hx₁]; rw [Real.sq_sqrt hk]; ring

/-- In quadrants II/IV (`x₁ * x₂ ≤ 0`, `x₁ ≠ 0`, `0 < k`), acceleration vanishes iff
`x₂ + √k * x₁ = 0`. -/
theorem optimalNonlinearDampingAccel_eq_zero_iff_attractorLocus {k x₁ x₂ : ℝ} (hk : 0 < k)
    (hx₁ : x₁ ≠ 0) (hq : x₁ * x₂ ≤ 0) :
    optimalNonlinearDampingAccel k x₁ x₂ = 0 ↔ nonlinearDampingAttractorLocus k x₁ x₂ = 0 := by
  refine ⟨fun h ↦ ?_, optimalNonlinearDampingAccel_eq_zero_of_attractorLocus (le_of_lt hk) hx₁⟩
  rw [optimalNonlinearDampingAccel_eq_of_mul_nonpos hx₁ hq] at h
  have hsq : x₂ ^ 2 = (-Real.sqrt k * x₁) ^ 2 := by
    rw [← div_mul_cancel₀ (x₂ ^ 2) hx₁, show x₂ ^ 2 / x₁ = k * x₁ by linarith,
      mul_pow, neg_sq, Real.sq_sqrt (le_of_lt hk)]; ring
  rw [nonlinearDampingAttractorLocus_eq_zero_iff]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hpos
  · nlinarith [Real.sqrt_pos.mpr hk, sq_pos_of_ne_zero hx₁]

/-! ### 3. Gaussian trajectories from rest `(x₁₀, 0)`, asymptotic slope, and first integrals -/

/-- Closed-form Gaussian position trajectory `x₁(t) = x₁₀ * exp (-(k / 2) * (t - t₀) ^ 2)`. -/
noncomputable def nonlinearDampingGaussianPos (k t₀ x₁₀ t : ℝ) : ℝ :=
  x₁₀ * Real.exp (-(k / 2) * (t - t₀) ^ 2)
/-- Closed-form Gaussian velocity trajectory `x₂(t) = -k * (t - t₀) * x₁(t)`. -/
noncomputable def nonlinearDampingGaussianVel (k t₀ x₁₀ t : ℝ) : ℝ :=
  -k * (t - t₀) * nonlinearDampingGaussianPos k t₀ x₁₀ t
/-- Closed-form planar Gaussian state trajectory `(x₁(t), x₂(t))` from `(x₁₀, 0)`. -/
noncomputable def nonlinearDampingGaussianTraj (k t₀ x₁₀ t : ℝ) : ℝ × ℝ :=
  (nonlinearDampingGaussianPos k t₀ x₁₀ t, nonlinearDampingGaussianVel k t₀ x₁₀ t)
/-- First component of `nonlinearDampingGaussianTraj`. -/
@[simp, grind =] theorem nonlinearDampingGaussianTraj_fst (k t₀ x₁₀ t : ℝ) :
    (nonlinearDampingGaussianTraj k t₀ x₁₀ t).1 = nonlinearDampingGaussianPos k t₀ x₁₀ t := rfl
/-- Second component of `nonlinearDampingGaussianTraj`. -/
@[simp, grind =] theorem nonlinearDampingGaussianTraj_snd (k t₀ x₁₀ t : ℝ) :
    (nonlinearDampingGaussianTraj k t₀ x₁₀ t).2 = nonlinearDampingGaussianVel k t₀ x₁₀ t := rfl
/-- Initial position `nonlinearDampingGaussianPos k t₀ x₁₀ t₀ = x₁₀`. -/
@[simp, grind =] theorem nonlinearDampingGaussianPos_self (k t₀ x₁₀ : ℝ) :
    nonlinearDampingGaussianPos k t₀ x₁₀ t₀ = x₁₀ := by simp [nonlinearDampingGaussianPos]
/-- Initial velocity `nonlinearDampingGaussianVel k t₀ x₁₀ t₀ = 0`. -/
@[simp, grind =] theorem nonlinearDampingGaussianVel_self (k t₀ x₁₀ : ℝ) :
    nonlinearDampingGaussianVel k t₀ x₁₀ t₀ = 0 := by simp [nonlinearDampingGaussianVel]
/-- Initial state `nonlinearDampingGaussianTraj k t₀ x₁₀ t₀ = (x₁₀, 0)`. -/
@[simp, grind =] theorem nonlinearDampingGaussianTraj_self (k t₀ x₁₀ : ℝ) :
    nonlinearDampingGaussianTraj k t₀ x₁₀ t₀ = (x₁₀, 0) := by ext <;> simp
/-- Positivity of `nonlinearDampingGaussianPos` for `0 < x₁₀`. -/
theorem nonlinearDampingGaussianPos_pos {k t₀ x₁₀ : ℝ} (hx₁₀ : 0 < x₁₀) (t : ℝ) :
    0 < nonlinearDampingGaussianPos k t₀ x₁₀ t := mul_pos hx₁₀ (Real.exp_pos _)
/-- Negativity of `nonlinearDampingGaussianPos` for `x₁₀ < 0`. -/
theorem nonlinearDampingGaussianPos_neg {k t₀ x₁₀ : ℝ} (hx₁₀ : x₁₀ < 0) (t : ℝ) :
    nonlinearDampingGaussianPos k t₀ x₁₀ t < 0 := mul_neg_of_neg_of_pos hx₁₀ (Real.exp_pos _)
/-- Strict non-crossing of `x₁ = 0` for `nonlinearDampingGaussianPos`. -/
theorem nonlinearDampingGaussianPos_ne_zero {k t₀ x₁₀ : ℝ} (hx₁₀ : x₁₀ ≠ 0) (t : ℝ) :
    nonlinearDampingGaussianPos k t₀ x₁₀ t ≠ 0 := mul_ne_zero hx₁₀ (Real.exp_ne_zero _)
/-- Sign invariance of `nonlinearDampingGaussianPos`. -/
theorem sign_nonlinearDampingGaussianPos (k t₀ x₁₀ t : ℝ) :
    Real.sign (nonlinearDampingGaussianPos k t₀ x₁₀ t) = Real.sign x₁₀ := by
  rw [nonlinearDampingGaussianPos, mul_comm]; exact sign_mul_of_pos (Real.exp_pos _) x₁₀

/-- Time derivative of `nonlinearDampingGaussianPos`. -/
theorem hasDerivAt_nonlinearDampingGaussianPos (k t₀ x₁₀ t : ℝ) :
    HasDerivAt (nonlinearDampingGaussianPos k t₀ x₁₀)
      (nonlinearDampingGaussianVel k t₀ x₁₀ t) t := by
  refine (((((hasDerivAt_id t).sub_const t₀).pow 2).const_mul (-(k / 2))).exp.const_mul
    x₁₀).congr_deriv ?_
  rw [nonlinearDampingGaussianVel, nonlinearDampingGaussianPos]; simp; ring

/-- Time derivative of `nonlinearDampingGaussianVel` on `[t₀, ∞)`. -/
theorem hasDerivAt_nonlinearDampingGaussianVel {k t₀ x₁₀ t : ℝ}
    (hk : 0 < k) (hx₁₀ : x₁₀ ≠ 0) (ht : t₀ ≤ t) :
    HasDerivAt (nonlinearDampingGaussianVel k t₀ x₁₀)
      (optimalNonlinearDampingAccel k
        (nonlinearDampingGaussianPos k t₀ x₁₀ t) (nonlinearDampingGaussianVel k t₀ x₁₀ t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -k * (s - t₀)) (-k * 1) t :=
    ((hasDerivAt_id t).sub_const t₀).const_mul (-k)
  refine (hlin.mul (hasDerivAt_nonlinearDampingGaussianPos k t₀ x₁₀ t)).congr_deriv ?_
  set x₁ := nonlinearDampingGaussianPos k t₀ x₁₀ t
  have hx₁_ne : x₁ ≠ 0 := nonlinearDampingGaussianPos_ne_zero hx₁₀ t
  have hq : x₁ * nonlinearDampingGaussianVel k t₀ x₁₀ t ≤ 0 := by
    rw [nonlinearDampingGaussianVel]; nlinarith [sq_nonneg x₁, show -k * (t - t₀) ≤ 0 by nlinarith]
  rw [optimalNonlinearDampingAccel_eq_of_mul_nonpos hx₁_ne hq, nonlinearDampingGaussianVel]
  field_simp [hx₁_ne]; ring

/-- On `[t₀, ∞)` (`0 < k`, `x₁₀ ≠ 0`), `nonlinearDampingGaussianTraj` solves
`optimalNonlinearDampingField k`. -/
theorem hasDerivAt_nonlinearDampingGaussianTraj {k t₀ x₁₀ t : ℝ}
    (hk : 0 < k) (hx₁₀ : x₁₀ ≠ 0) (ht : t₀ ≤ t) :
    HasDerivAt (nonlinearDampingGaussianTraj k t₀ x₁₀)
      (optimalNonlinearDampingField k (nonlinearDampingGaussianTraj k t₀ x₁₀ t)) t :=
  (hasDerivAt_nonlinearDampingGaussianPos k t₀ x₁₀ t).prodMk
    (hasDerivAt_nonlinearDampingGaussianVel hk hx₁₀ ht)

/-- The Gaussian trajectory from `(x₁₀, 0)` crosses `x₂ + √k * x₁ = 0` at `t₀ + 1 / √k`. -/
theorem nonlinearDampingAttractorLocus_gaussian_at_inv_sqrt {k : ℝ} (hk : 0 < k) (t₀ x₁₀ : ℝ) :
    nonlinearDampingAttractorLocus k
      (nonlinearDampingGaussianPos k t₀ x₁₀ (t₀ + 1 / Real.sqrt k))
      (nonlinearDampingGaussianVel k t₀ x₁₀ (t₀ + 1 / Real.sqrt k)) = 0 := by
  rw [nonlinearDampingAttractorLocus_def, nonlinearDampingGaussianVel, add_sub_cancel_left]
  field_simp [Real.sqrt_ne_zero'.mpr hk]; rw [Real.sq_sqrt (le_of_lt hk)]; ring

/-- Convergence of `nonlinearDampingGaussianPos` to `0` as `t → +∞`. -/
theorem tendsto_nonlinearDampingGaussianPos_atTop {k : ℝ} (hk : 0 < k) (t₀ x₁₀ : ℝ) :
    Tendsto (nonlinearDampingGaussianPos k t₀ x₁₀) atTop (𝓝 0) := by
  have hsq : Tendsto (fun t : ℝ ↦ (t - t₀) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(k / 2) * (t - t₀) ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) hsq)
  have hmul : Tendsto (nonlinearDampingGaussianPos k t₀ x₁₀) atTop (𝓝 (x₁₀ * 0)) :=
    hexp.const_mul x₁₀
  rwa [mul_zero] at hmul

/-- Convergence of `nonlinearDampingGaussianVel` to `0` as `t → +∞`. -/
theorem tendsto_nonlinearDampingGaussianVel_atTop {k : ℝ} (hk : 0 < k) (t₀ x₁₀ : ℝ) :
    Tendsto (nonlinearDampingGaussianVel k t₀ x₁₀) atTop (𝓝 0) := by
  have hcore : Tendsto (fun t : ℝ ↦ (t - t₀) * Real.exp (-(k / 2) * (t - t₀) ^ 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ ↦ (t - t₀)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hinv.const_mul (2 / k))
      (by filter_upwards [eventually_ge_atTop t₀] with t ht
          exact mul_nonneg (sub_nonneg.mpr ht) (Real.exp_nonneg _)) ?_
    filter_upwards [eventually_gt_atTop t₀] with t ht
    have hu : 0 < t - t₀ := sub_pos.mpr ht
    have hexp_ge : (k / 2) * (t - t₀) ^ 2 ≤ Real.exp ((k / 2) * (t - t₀) ^ 2) := by
      linarith [Real.add_one_le_exp ((k / 2) * (t - t₀) ^ 2)]
    rw [neg_mul, Real.exp_neg]
    calc (t - t₀) * (Real.exp ((k / 2) * (t - t₀) ^ 2))⁻¹
        ≤ (t - t₀) * ((k / 2) * (t - t₀) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hexp_ge) (le_of_lt hu)
      _ = (2 / k) * (t - t₀)⁻¹ := by field_simp [ne_of_gt hk, ne_of_gt hu]
  have hmul := hcore.const_mul (-k * x₁₀); rw [mul_zero] at hmul
  exact hmul.congr fun t ↦ by simp only [nonlinearDampingGaussianVel,
    nonlinearDampingGaussianPos]; ring

/-- Convergence of `nonlinearDampingGaussianTraj` to `(0, 0)` as `t → +∞`. -/
theorem tendsto_nonlinearDampingGaussianTraj_atTop {k : ℝ} (hk : 0 < k) (t₀ x₁₀ : ℝ) :
    Tendsto (nonlinearDampingGaussianTraj k t₀ x₁₀) atTop (𝓝 (0, 0)) := by
  rw [nhds_prod_eq]
  exact (tendsto_nonlinearDampingGaussianPos_atTop hk t₀ x₁₀).prodMk
    (tendsto_nonlinearDampingGaussianVel_atTop hk t₀ x₁₀)

/-- Along any Gaussian trajectory (`0 < k`, `x₁₀ ≠ 0`), `x₂(t) / x₁(t) = -k * (t - t₀) → -∞`
as `t → +∞`, showing trajectories cross `x₂ + √k * x₁ = 0` horizontally at `t₀ + 1 / √k`. -/
theorem tendsto_vel_div_pos_atBot_of_gaussian {k : ℝ} (hk : 0 < k) (t₀ : ℝ)
    {x₁₀ : ℝ} (hx₁₀ : x₁₀ ≠ 0) :
    Tendsto (fun t ↦ nonlinearDampingGaussianVel k t₀ x₁₀ t /
      nonlinearDampingGaussianPos k t₀ x₁₀ t) atTop atBot := by
  have hlin : Tendsto (fun t : ℝ ↦ -k * (t - t₀)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hk)
      (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
  exact hlin.congr fun t ↦ by
    rw [nonlinearDampingGaussianVel,
      mul_div_cancel_right₀ _ (nonlinearDampingGaussianPos_ne_zero hx₁₀ t)]

/-- Logarithmic-velocity first integral `(x₂ / x₁) ^ 2 + 2 * k * log |x₁|` in quadrants II/IV. -/
noncomputable def nonlinearDampingLogInvariant (k x₁ x₂ : ℝ) : ℝ :=
  (x₂ / x₁) ^ 2 + 2 * k * Real.log |x₁|

/-- Conservation of `nonlinearDampingLogInvariant` along solutions in quadrants II and IV. -/
theorem hasDerivAt_nonlinearDampingLogInvariant {k : ℝ} {x₁ x₂ : ℝ → ℝ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (x₂ t) t)
    (hx₂ : HasDerivAt x₂ (optimalNonlinearDampingAccel k (x₁ t) (x₂ t)) t)
    (hx₁_ne : x₁ t ≠ 0) (hq : x₁ t * x₂ t ≤ 0) :
    HasDerivAt (fun s ↦ nonlinearDampingLogInvariant k (x₁ s) (x₂ s)) 0 t := by
  have hlog : HasDerivAt (fun s ↦ Real.log |x₁ s|) (x₂ t / x₁ t) t := by
    simpa only [Real.log_abs] using hx₁.log hx₁_ne
  refine (((hx₂.div hx₁ hx₁_ne).pow 2).add (hlog.const_mul (2 * k))).congr_deriv ?_
  rw [optimalNonlinearDampingAccel_eq_of_mul_nonpos hx₁_ne hq]
  simp only [Pi.div_apply]; push_cast; field_simp [hx₁_ne]; ring

/-- Quartic turning-phase first integral `x₁ ^ 2 * x₂ ^ 2 + (1 / 2) * k * x₁ ^ 4` in I/III. -/
noncomputable def nonlinearDampingTurnInvariant (k x₁ x₂ : ℝ) : ℝ :=
  x₁ ^ 2 * x₂ ^ 2 + (1 / 2 : ℝ) * k * x₁ ^ 4

/-- Conservation of `nonlinearDampingTurnInvariant` along solutions in quadrants I and III. -/
theorem hasDerivAt_nonlinearDampingTurnInvariant {k : ℝ} {x₁ x₂ : ℝ → ℝ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (x₂ t) t)
    (hx₂ : HasDerivAt x₂ (optimalNonlinearDampingAccel k (x₁ t) (x₂ t)) t)
    (hx₁_ne : x₁ t ≠ 0) (hq : 0 ≤ x₁ t * x₂ t) :
    HasDerivAt (fun s ↦ nonlinearDampingTurnInvariant k (x₁ s) (x₂ s)) 0 t := by
  refine (((hx₁.pow 2).mul (hx₂.pow 2)).add
    ((hx₁.pow 4).const_mul ((1 / 2 : ℝ) * k))).congr_deriv ?_
  rw [optimalNonlinearDampingAccel_eq_of_mul_nonneg hx₁_ne hq]
  simp only [Pi.pow_apply]; push_cast; field_simp [hx₁_ne]; ring

/-- Conservation of `nonlinearDampingTurnInvariant` at `x₂ = 0` forces `|x₁₀| ≤ |x₁|`. -/
theorem abs_ge_of_nonlinearDampingTurnInvariant_eq {k x₁₀ x₂₀ x₁ : ℝ} (hk : 0 < k)
    (hinv : nonlinearDampingTurnInvariant k x₁ 0 = nonlinearDampingTurnInvariant k x₁₀ x₂₀) :
    |x₁₀| ≤ |x₁| := by
  simp only [nonlinearDampingTurnInvariant, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add] at hinv
  have habs := sq_le_sq.mp (show (x₁₀ ^ 2) ^ 2 ≤ (x₁ ^ 2) ^ 2 by
    nlinarith [show 0 ≤ x₁₀ ^ 2 * x₂₀ ^ 2 by positivity])
  rw [abs_of_nonneg (sq_nonneg x₁₀), abs_of_nonneg (sq_nonneg x₁)] at habs
  exact sq_le_sq.mp habs

/-! ### 4. General 4-quadrant trajectories for all `(x₁₀ ≠ 0, x₂₀ ∈ ℝ)` -/

/-- Shifted Gaussian trajectory in quadrants II/IV starting from `(x₁₀, x₂₀)` at `t₀`. -/
noncomputable def nonlinearDampingShiftedGaussianTraj (k t₀ x₁₀ x₂₀ t : ℝ) : ℝ × ℝ :=
  let x₁ := x₁₀ * Real.exp ((x₂₀ / x₁₀) * (t - t₀) - (k / 2) * (t - t₀) ^ 2)
  (x₁, (x₂₀ / x₁₀ - k * (t - t₀)) * x₁)

/-- Initial value of `nonlinearDampingShiftedGaussianTraj` for `x₁₀ ≠ 0`. -/
theorem nonlinearDampingShiftedGaussianTraj_self (k t₀ : ℝ) {x₁₀ : ℝ}
    (hx₁₀ : x₁₀ ≠ 0) (x₂₀ : ℝ) :
    nonlinearDampingShiftedGaussianTraj k t₀ x₁₀ x₂₀ t₀ = (x₁₀, x₂₀) := by
  ext <;> simp [nonlinearDampingShiftedGaussianTraj, div_mul_cancel₀ _ hx₁₀]

/-- Sign invariance of `(nonlinearDampingShiftedGaussianTraj k t₀ x₁₀ x₂₀ t).1`. -/
theorem sign_nonlinearDampingShiftedGaussianTraj_fst (k t₀ x₁₀ x₂₀ t : ℝ) :
    Real.sign (nonlinearDampingShiftedGaussianTraj k t₀ x₁₀ x₂₀ t).1 = Real.sign x₁₀ := by
  simp only [nonlinearDampingShiftedGaussianTraj, mul_comm x₁₀]
  exact sign_mul_of_pos (Real.exp_pos _) x₁₀

/-- Strict non-crossing of `x₁ = 0` for `nonlinearDampingShiftedGaussianTraj`. -/
theorem nonlinearDampingShiftedGaussianTraj_fst_ne_zero {k t₀ x₁₀ x₂₀ : ℝ}
    (hx₁₀ : x₁₀ ≠ 0) (t : ℝ) : (nonlinearDampingShiftedGaussianTraj k t₀ x₁₀ x₂₀ t).1 ≠ 0 :=
  mul_ne_zero hx₁₀ (Real.exp_ne_zero _)

private theorem shiftedGaussianTraj_eq_gaussianTraj {k : ℝ} (hk : k ≠ 0) (t₀ x₁₀ x₂₀ t : ℝ) :
    nonlinearDampingShiftedGaussianTraj k t₀ x₁₀ x₂₀ t =
      nonlinearDampingGaussianTraj k (t₀ + (x₂₀ / x₁₀) / k)
        (x₁₀ * Real.exp ((x₂₀ / x₁₀) ^ 2 / (2 * k))) t := by
  have hpos : x₁₀ * Real.exp ((x₂₀ / x₁₀) * (t - t₀) - (k / 2) * (t - t₀) ^ 2) =
      nonlinearDampingGaussianPos k (t₀ + (x₂₀ / x₁₀) / k)
        (x₁₀ * Real.exp ((x₂₀ / x₁₀) ^ 2 / (2 * k))) t := by
    rw [nonlinearDampingGaussianPos, mul_assoc, ← Real.exp_add]; congr 2; field_simp [hk]; ring
  refine Prod.ext hpos ?_
  simp only [nonlinearDampingShiftedGaussianTraj, nonlinearDampingGaussianTraj_snd,
    nonlinearDampingGaussianVel, hpos]; congr 1; field_simp [hk]; ring

/-- On `[t₀, ∞)` (`0 < k`, `x₁₀ ≠ 0`, `x₁₀ * x₂₀ ≤ 0`), `nonlinearDampingShiftedGaussianTraj`
solves `optimalNonlinearDampingField k`. -/
theorem hasDerivAt_nonlinearDampingShiftedGaussianTraj {k t₀ x₁₀ x₂₀ t : ℝ}
    (hk : 0 < k) (hx₁₀ : x₁₀ ≠ 0) (hq : x₁₀ * x₂₀ ≤ 0) (ht : t₀ ≤ t) :
    HasDerivAt (nonlinearDampingShiftedGaussianTraj k t₀ x₁₀ x₂₀)
      (optimalNonlinearDampingField k (nonlinearDampingShiftedGaussianTraj k t₀ x₁₀ x₂₀ t)) t := by
  have hu₀ : x₂₀ / x₁₀ ≤ 0 := by
    rw [show x₂₀ / x₁₀ = (x₁₀ * x₂₀) / x₁₀ ^ 2 by field_simp [hx₁₀]]
    exact div_nonpos_of_nonpos_of_nonneg hq (sq_nonneg x₁₀)
  have hbase := hasDerivAt_nonlinearDampingGaussianTraj hk
    (mul_ne_zero hx₁₀ (Real.exp_ne_zero ((x₂₀ / x₁₀) ^ 2 / (2 * k))))
    (show t₀ + (x₂₀ / x₁₀) / k ≤ t by linarith [div_nonpos_of_nonpos_of_nonneg hu₀ (le_of_lt hk)])
  rwa [← funext (shiftedGaussianTraj_eq_gaussianTraj (ne_of_gt hk) t₀ x₁₀ x₂₀)] at hbase

/-- Convergence of `nonlinearDampingShiftedGaussianTraj` to `(0, 0)` as `t → +∞`. -/
theorem tendsto_nonlinearDampingShiftedGaussianTraj_atTop {k : ℝ} (hk : 0 < k) (t₀ x₁₀ x₂₀ : ℝ) :
    Tendsto (nonlinearDampingShiftedGaussianTraj k t₀ x₁₀ x₂₀) atTop (𝓝 (0, 0)) := by
  rw [funext (shiftedGaussianTraj_eq_gaussianTraj (ne_of_gt hk) t₀ x₁₀ x₂₀)]
  exact tendsto_nonlinearDampingGaussianTraj_atTop hk _ _

/-- Turning phase angle `θ₀ = arctan (√(2 / k) * (x₂₀ / x₁₀))` for quadrants I and III. -/
noncomputable def nonlinearDampingTurnAngle (k x₁₀ x₂₀ : ℝ) : ℝ :=
  Real.arctan (Real.sqrt (2 / k) * (x₂₀ / x₁₀))

/-- Turning time `T_turn = t₀ + θ₀ / √(2 * k)` where a Q-I/III trajectory hits `x₂ = 0`. -/
noncomputable def nonlinearDampingTurnTime (k t₀ x₁₀ x₂₀ : ℝ) : ℝ :=
  t₀ + nonlinearDampingTurnAngle k x₁₀ x₂₀ / Real.sqrt (2 * k)

/-- Turning-phase branch `(x₁(t), x₂(t))` on `[t₀, T_turn]` in quadrants I and III. -/
noncomputable def nonlinearDampingTurnTraj (k t₀ x₁₀ x₂₀ t : ℝ) : ℝ × ℝ :=
  let θ := nonlinearDampingTurnAngle k x₁₀ x₂₀ - Real.sqrt (2 * k) * (t - t₀)
  let x₁ := x₁₀ * Real.sqrt (Real.cos θ / Real.cos (nonlinearDampingTurnAngle k x₁₀ x₂₀))
  (x₁, x₁ * Real.sqrt (k / 2) * Real.tan θ)

/-- General 4-quadrant closed-form trajectory of `optimalNonlinearDampingField k` for all
`(x₁₀ ≠ 0, x₂₀ ∈ ℝ)`: shifted Gaussian (II/IV) and `arctan`/`cos`/`tan` turning-to-Gaussian
branch (I/III). -/
noncomputable def nonlinearDampingGeneralTraj (k t₀ x₁₀ x₂₀ t : ℝ) : ℝ × ℝ :=
  if x₁₀ * x₂₀ ≤ 0 then nonlinearDampingShiftedGaussianTraj k t₀ x₁₀ x₂₀ t
  else if t ≤ nonlinearDampingTurnTime k t₀ x₁₀ x₂₀ then nonlinearDampingTurnTraj k t₀ x₁₀ x₂₀ t
  else nonlinearDampingGaussianTraj k (nonlinearDampingTurnTime k t₀ x₁₀ x₂₀)
    (x₁₀ / Real.sqrt (Real.cos (nonlinearDampingTurnAngle k x₁₀ x₂₀))) t

private theorem generalTraj_of_le_turnTime {k t₀ x₁₀ x₂₀ t : ℝ} (hq : 0 < x₁₀ * x₂₀)
    (ht : t ≤ nonlinearDampingTurnTime k t₀ x₁₀ x₂₀) :
    nonlinearDampingGeneralTraj k t₀ x₁₀ x₂₀ t = nonlinearDampingTurnTraj k t₀ x₁₀ x₂₀ t := by
  unfold nonlinearDampingGeneralTraj
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq),
    ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private theorem generalTraj_of_turnTime_lt {k t₀ x₁₀ x₂₀ t : ℝ} (hq : 0 < x₁₀ * x₂₀)
    (ht : nonlinearDampingTurnTime k t₀ x₁₀ x₂₀ < t) :
    nonlinearDampingGeneralTraj k t₀ x₁₀ x₂₀ t =
      nonlinearDampingGaussianTraj k (nonlinearDampingTurnTime k t₀ x₁₀ x₂₀)
        (x₁₀ / Real.sqrt (Real.cos (nonlinearDampingTurnAngle k x₁₀ x₂₀))) t := by
  unfold nonlinearDampingGeneralTraj
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

private theorem turnAngle_mem_Ioo {k x₁₀ x₂₀ : ℝ} (hk : 0 < k) (hq : 0 < x₁₀ * x₂₀) :
    0 < nonlinearDampingTurnAngle k x₁₀ x₂₀ ∧
      nonlinearDampingTurnAngle k x₁₀ x₂₀ < Real.pi / 2 := by
  have hx₁₀ : x₁₀ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hq; exact lt_irrefl 0 hq
  have hu₀ : 0 < x₂₀ / x₁₀ := by
    rw [show x₂₀ / x₁₀ = (x₁₀ * x₂₀) / x₁₀ ^ 2 by field_simp [hx₁₀]]
    exact div_pos hq (sq_pos_of_ne_zero hx₁₀)
  exact ⟨Real.arctan_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hu₀),
    Real.arctan_lt_pi_div_two _⟩

private theorem turnPhase_mem_Ico {k t₀ x₁₀ x₂₀ t : ℝ} (hk : 0 < k) (hq : 0 < x₁₀ * x₂₀)
    (ht₀ : t₀ ≤ t) (htT : t ≤ nonlinearDampingTurnTime k t₀ x₁₀ x₂₀) :
    0 ≤ nonlinearDampingTurnAngle k x₁₀ x₂₀ - Real.sqrt (2 * k) * (t - t₀) ∧
      nonlinearDampingTurnAngle k x₁₀ x₂₀ - Real.sqrt (2 * k) * (t - t₀) < Real.pi / 2 := by
  obtain ⟨_, hθ_lt⟩ := turnAngle_mem_Ioo hk hq
  have hω_pos : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (by positivity)
  have hsub : t - t₀ ≤ nonlinearDampingTurnAngle k x₁₀ x₂₀ / Real.sqrt (2 * k) := by
    unfold nonlinearDampingTurnTime at htT; linarith
  have hmul_le : Real.sqrt (2 * k) * (t - t₀) ≤ nonlinearDampingTurnAngle k x₁₀ x₂₀ := by
    linarith [(le_div_iff₀ hω_pos).mp hsub]
  exact ⟨by linarith, by linarith [mul_nonneg (le_of_lt hω_pos) (sub_nonneg.mpr ht₀)]⟩

private theorem hasDerivAt_turnBranch {k t₀ x₁₀ x₂₀ t : ℝ} (hk : 0 < k) (hx₁₀ : x₁₀ ≠ 0)
    (hq : 0 < x₁₀ * x₂₀) (ht₀ : t₀ ≤ t) (htT : t ≤ nonlinearDampingTurnTime k t₀ x₁₀ x₂₀) :
    HasDerivAt (nonlinearDampingTurnTraj k t₀ x₁₀ x₂₀)
      (optimalNonlinearDampingField k (nonlinearDampingTurnTraj k t₀ x₁₀ x₂₀ t)) t := by
  set θ₀ := nonlinearDampingTurnAngle k x₁₀ x₂₀
  set ω := Real.sqrt (2 * k)
  set θ : ℝ → ℝ := fun s ↦ θ₀ - ω * (s - t₀)
  obtain ⟨hθ_nonneg, hθ_lt⟩ := turnPhase_mem_Ico hk hq ht₀ htT
  have hcos₀_pos : 0 < Real.cos θ₀ := Real.cos_arctan_pos _
  have hcos_pos : 0 < Real.cos (θ t) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hg_pos : 0 < Real.cos (θ t) / Real.cos θ₀ := div_pos hcos_pos hcos₀_pos
  have hω_eq : ω = 2 * Real.sqrt (k / 2) := by
    have hsq : ω ^ 2 = (2 * Real.sqrt (k / 2)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt (by linarith)]; ring
    nlinarith [Real.sqrt_nonneg (2 * k), Real.sqrt_nonneg (k / 2)]
  have hθ_deriv : HasDerivAt θ (-ω) t :=
    ((hasDerivAt_const t θ₀).sub (((hasDerivAt_id t).sub_const t₀).const_mul ω)).congr_deriv
      (by ring)
  have hpos_deriv : HasDerivAt (fun s ↦ (nonlinearDampingTurnTraj k t₀ x₁₀ x₂₀ s).1)
      (nonlinearDampingTurnTraj k t₀ x₁₀ x₂₀ t).2 t := by
    have hcos_deriv := ((Real.hasDerivAt_cos (θ t)).comp t hθ_deriv).congr_deriv (by ring :
      -Real.sin (θ t) * -ω = ω * Real.sin (θ t))
    refine (((Real.hasDerivAt_sqrt (ne_of_gt hg_pos)).comp t
      (hcos_deriv.div_const (Real.cos θ₀))).const_mul x₁₀).congr_deriv ?_
    change x₁₀ * (1 / (2 * Real.sqrt (Real.cos (θ t) / Real.cos θ₀)) *
        (ω * Real.sin (θ t) / Real.cos θ₀)) =
      x₁₀ * Real.sqrt (Real.cos (θ t) / Real.cos θ₀) * Real.sqrt (k / 2) * Real.tan (θ t)
    rw [Real.tan_eq_sin_div_cos, hω_eq]
    have hr_sq : Real.sqrt (Real.cos (θ t) / Real.cos θ₀) ^ 2 * Real.cos θ₀ = Real.cos (θ t) := by
      rw [Real.sq_sqrt (le_of_lt hg_pos), div_mul_cancel₀ _ (ne_of_gt hcos₀_pos)]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hg_pos), ne_of_gt hcos_pos, ne_of_gt hcos₀_pos]
    linear_combination -Real.sin (θ t) * hr_sq
  have hvel_deriv : HasDerivAt (fun s ↦ (nonlinearDampingTurnTraj k t₀ x₁₀ x₂₀ s).2)
      (optimalNonlinearDampingAccel k (nonlinearDampingTurnTraj k t₀ x₁₀ x₂₀ t).1
        (nonlinearDampingTurnTraj k t₀ x₁₀ x₂₀ t).2) t := by
    have htan_deriv : HasDerivAt (fun s ↦ Real.tan (θ s)) (-ω / Real.cos (θ t) ^ 2) t :=
      ((Real.hasDerivAt_tan (ne_of_gt hcos_pos)).comp t hθ_deriv).congr_deriv (by ring)
    refine ((hpos_deriv.mul_const (Real.sqrt (k / 2))).mul htan_deriv).congr_deriv ?_
    set x₁ := (nonlinearDampingTurnTraj k t₀ x₁₀ x₂₀ t).1
    have hx₁_ne : x₁ ≠ 0 := mul_ne_zero hx₁₀ (ne_of_gt (Real.sqrt_pos.mpr hg_pos))
    have hq_t : 0 ≤ x₁ * (nonlinearDampingTurnTraj k t₀ x₁₀ x₂₀ t).2 := by
      change 0 ≤ x₁ * (x₁ * Real.sqrt (k / 2) * Real.tan (θ t))
      rw [show x₁ * (x₁ * Real.sqrt (k / 2) * Real.tan (θ t)) =
        x₁ ^ 2 * (Real.sqrt (k / 2) * Real.tan (θ t)) by ring, Real.tan_eq_sin_div_cos]
      exact mul_nonneg (sq_nonneg x₁) (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg (by linarith [Real.pi_pos]))
        (le_of_lt hcos_pos)))
    rw [optimalNonlinearDampingAccel_eq_of_mul_nonneg hx₁_ne hq_t]
    change (x₁ * Real.sqrt (k / 2) * Real.tan (θ t)) * Real.sqrt (k / 2) * Real.tan (θ t) +
        x₁ * Real.sqrt (k / 2) * (-ω / Real.cos (θ t) ^ 2) =
      -k * x₁ - (x₁ * Real.sqrt (k / 2) * Real.tan (θ t)) ^ 2 / x₁
    rw [Real.tan_eq_sin_div_cos, hω_eq]
    field_simp [hx₁_ne, ne_of_gt hcos_pos]
    rw [Real.sq_sqrt (by linarith)]; linear_combination k * Real.sin_sq_add_cos_sq (θ t)
  exact hpos_deriv.prodMk hvel_deriv

/-- Global 4-quadrant forward solution theorem (`arXiv:2106.00962v1`, Section 2.2, lines 266–271):
for all `k > 0`, `t₀`, `x₁₀ ≠ 0`, `x₂₀ ∈ ℝ`, there exists `x : ℝ → ℝ × ℝ` with `x t₀ = (x₁₀, x₂₀)`,
two-sided `HasDerivAt` for all `t ≥ t₀`, `(x t).1 ≠ 0` preserving `Real.sign x₁₀`, and
`Tendsto x atTop (𝓝 (0, 0))`. -/
theorem exists_nonautForwardSolution_optimalNonlinearDampingField
    {k : ℝ} (hk : 0 < k) (t₀ : ℝ) {x₁₀ : ℝ} (hx₁₀ : x₁₀ ≠ 0) (x₂₀ : ℝ) :
    ∃ x : ℝ → ℝ × ℝ, x t₀ = (x₁₀, x₂₀) ∧
      (∀ t ≥ t₀, HasDerivAt x (optimalNonlinearDampingField k (x t)) t) ∧
      (∀ t ≥ t₀, (x t).1 ≠ 0) ∧ (∀ t ≥ t₀, Real.sign (x t).1 = Real.sign x₁₀) ∧
      Tendsto x atTop (𝓝 (0, 0)) := by
  by_cases hq : x₁₀ * x₂₀ ≤ 0
  · exact ⟨nonlinearDampingShiftedGaussianTraj k t₀ x₁₀ x₂₀,
      nonlinearDampingShiftedGaussianTraj_self k t₀ hx₁₀ x₂₀,
      fun _ ht ↦ hasDerivAt_nonlinearDampingShiftedGaussianTraj hk hx₁₀ hq ht,
      fun t _ ↦ nonlinearDampingShiftedGaussianTraj_fst_ne_zero hx₁₀ t,
      fun t _ ↦ sign_nonlinearDampingShiftedGaussianTraj_fst k t₀ x₁₀ x₂₀ t,
      tendsto_nonlinearDampingShiftedGaussianTraj_atTop hk t₀ x₁₀ x₂₀⟩
  · push Not at hq
    set T := nonlinearDampingTurnTime k t₀ x₁₀ x₂₀
    set θ₀ := nonlinearDampingTurnAngle k x₁₀ x₂₀
    set x₁p := x₁₀ / Real.sqrt (Real.cos θ₀)
    set fTurn := nonlinearDampingTurnTraj k t₀ x₁₀ x₂₀
    set fGauss := nonlinearDampingGaussianTraj k T x₁p
    have hcos₀_pos : 0 < Real.cos θ₀ := Real.cos_arctan_pos _
    have hx₁p_ne : x₁p ≠ 0 := div_ne_zero hx₁₀ (ne_of_gt (Real.sqrt_pos.mpr hcos₀_pos))
    have hphase_T : θ₀ - Real.sqrt (2 * k) * (T - t₀) = 0 := by
      change θ₀ - Real.sqrt (2 * k) * (t₀ + θ₀ / Real.sqrt (2 * k) - t₀) = 0
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * k))]; ring
    have hmatch : fTurn T = fGauss T := Prod.ext (by
        change x₁₀ * Real.sqrt (Real.cos (θ₀ - Real.sqrt (2 * k) * (T - t₀)) / Real.cos θ₀) =
          (nonlinearDampingGaussianTraj k T x₁p T).1
        rw [hphase_T, Real.cos_zero, Real.sqrt_div zero_le_one, Real.sqrt_one,
          nonlinearDampingGaussianTraj_self]; ring) (by
        change (fTurn T).1 * Real.sqrt (k / 2) * Real.tan (θ₀ - Real.sqrt (2 * k) * (T - t₀)) =
          (fGauss T).2
        rw [hphase_T, Real.tan_zero, mul_zero]; simp [fGauss])
    have hsign : ∀ t ≥ t₀,
        Real.sign (nonlinearDampingGeneralTraj k t₀ x₁₀ x₂₀ t).1 = Real.sign x₁₀ := by
      intro t ht
      by_cases htT : t ≤ T
      · rw [generalTraj_of_le_turnTime hq htT]
        have hcos_pos := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos, (turnPhase_mem_Ico hk hq ht htT).1],
            (turnPhase_mem_Ico hk hq ht htT).2⟩
        change Real.sign (x₁₀ * Real.sqrt _) = Real.sign x₁₀
        rw [mul_comm]; exact sign_mul_of_pos (Real.sqrt_pos.mpr (div_pos hcos_pos hcos₀_pos)) x₁₀
      · rw [generalTraj_of_turnTime_lt hq (not_le.mp htT), nonlinearDampingGaussianTraj_fst,
          sign_nonlinearDampingGaussianPos, div_eq_inv_mul]
        exact sign_mul_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hcos₀_pos)) x₁₀
    refine ⟨nonlinearDampingGeneralTraj k t₀ x₁₀ x₂₀, ?_, ?_, fun t ht h0 ↦ ?_, hsign, ?_⟩
    · have ht₀T : t₀ ≤ T := by
        change t₀ ≤ t₀ + θ₀ / Real.sqrt (2 * k)
        linarith [div_pos (turnAngle_mem_Ioo hk hq).1
          (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * k))]
      have hdiv1 : Real.cos (nonlinearDampingTurnAngle k x₁₀ x₂₀) /
          Real.cos (nonlinearDampingTurnAngle k x₁₀ x₂₀) = 1 := div_self (ne_of_gt hcos₀_pos)
      rw [generalTraj_of_le_turnTime hq ht₀T]
      refine Prod.ext (by simp [nonlinearDampingTurnTraj, hdiv1]) ?_
      simp only [nonlinearDampingTurnTraj, sub_self, mul_zero, sub_zero, hdiv1, Real.sqrt_one,
        mul_one]
      rw [nonlinearDampingTurnAngle, Real.tan_arctan]
      have hsm : Real.sqrt (k / 2) * Real.sqrt (2 / k) = 1 := by
        rw [← Real.sqrt_mul (by linarith), show (k / 2) * (2 / k) = 1 by field_simp [ne_of_gt hk],
          Real.sqrt_one]
      calc x₁₀ * Real.sqrt (k / 2) * (Real.sqrt (2 / k) * (x₂₀ / x₁₀))
          = (Real.sqrt (k / 2) * Real.sqrt (2 / k)) * (x₁₀ * (x₂₀ / x₁₀)) := by ring
        _ = x₂₀ := by rw [hsm, one_mul, mul_div_cancel₀ _ hx₁₀]
    · intro t ht
      rcases lt_trichotomy t T with hlt | rfl | hgt
      · have hev : nonlinearDampingGeneralTraj k t₀ x₁₀ x₂₀ =ᶠ[𝓝 t] fTurn := by
          filter_upwards [Iio_mem_nhds hlt] with s hs
          exact generalTraj_of_le_turnTime hq (le_of_lt hs)
        rw [hev.self_of_nhds]
        exact (hasDerivAt_turnBranch hk hx₁₀ hq ht (le_of_lt hlt)).congr_of_eventuallyEq hev
      · have hleft : HasDerivWithinAt (nonlinearDampingGeneralTraj k t₀ x₁₀ x₂₀)
            (optimalNonlinearDampingField k (fTurn T)) (Iic T) T :=
          ((hasDerivAt_turnBranch hk hx₁₀ hq ht le_rfl).hasDerivWithinAt (s := Iic T)).congr
            (fun _ hs ↦ generalTraj_of_le_turnTime hq (mem_Iic.mp hs))
            (generalTraj_of_le_turnTime hq le_rfl)
        have hright : HasDerivWithinAt (nonlinearDampingGeneralTraj k t₀ x₁₀ x₂₀)
            (optimalNonlinearDampingField k (fTurn T)) (Ici T) T := by
          have h : HasDerivWithinAt fGauss (optimalNonlinearDampingField k (fGauss T)) (Ici T) T :=
            (hasDerivAt_nonlinearDampingGaussianTraj hk hx₁p_ne (le_refl T)).hasDerivWithinAt
              (s := Ici T)
          rw [← hmatch] at h
          refine h.congr (fun s hs ↦ ?_) ((generalTraj_of_le_turnTime hq le_rfl).trans hmatch)
          rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hlt'
          · exact (generalTraj_of_le_turnTime hq le_rfl).trans hmatch
          · exact generalTraj_of_turnTime_lt hq hlt'
        have hunion := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        rwa [generalTraj_of_le_turnTime hq le_rfl]
      · have hev : nonlinearDampingGeneralTraj k t₀ x₁₀ x₂₀ =ᶠ[𝓝 t] fGauss := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs; exact generalTraj_of_turnTime_lt hq hs
        rw [hev.self_of_nhds]
        exact (hasDerivAt_nonlinearDampingGaussianTraj hk hx₁p_ne
          (le_of_lt hgt)).congr_of_eventuallyEq hev
    · have hs := hsign t ht; rw [h0, Real.sign_zero] at hs
      rcases lt_or_gt_of_ne hx₁₀ with hneg | hpos
      · rw [Real.sign_of_neg hneg] at hs; norm_num at hs
      · rw [Real.sign_of_pos hpos] at hs; norm_num at hs
    · refine (tendsto_nonlinearDampingGaussianTraj_atTop hk T x₁p).congr' ?_
      filter_upwards [eventually_gt_atTop T] with s hs
      exact (generalTraj_of_turnTime_lt hq hs).symm

/-! ### 5. First Remark 3: quadratic vs. linear decay on the logarithmic scale -/
/-- Exact quadratic decay of `nonlinearDampingGaussianPos` on the logarithmic scale. -/
theorem log_abs_nonlinearDampingGaussianPos {k t₀ x₁₀ : ℝ} (hx₁₀ : x₁₀ ≠ 0) (t : ℝ) :
    Real.log |nonlinearDampingGaussianPos k t₀ x₁₀ t| =
      Real.log |x₁₀| - (k / 2) * (t - t₀) ^ 2 := by
  rw [nonlinearDampingGaussianPos, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.log_mul (abs_ne_zero.mpr hx₁₀) (Real.exp_ne_zero _), Real.log_exp]; ring
/-- Standard critical proportional-derivative exponential mode `x₁₀ * exp (-√k * (t - t₀))`. -/
noncomputable def pdExponentialMode (k t₀ x₁₀ t : ℝ) : ℝ :=
  x₁₀ * Real.exp (-Real.sqrt k * (t - t₀))
/-- Initial value `pdExponentialMode k t₀ x₁₀ t₀ = x₁₀`. -/
@[simp, grind =] theorem pdExponentialMode_self (k t₀ x₁₀ : ℝ) :
    pdExponentialMode k t₀ x₁₀ t₀ = x₁₀ := by simp [pdExponentialMode]
/-- Exact linear decay of `pdExponentialMode` on the logarithmic scale. -/
theorem log_abs_pdExponentialMode {k t₀ x₁₀ : ℝ} (hx₁₀ : x₁₀ ≠ 0) (t : ℝ) :
    Real.log |pdExponentialMode k t₀ x₁₀ t| = Real.log |x₁₀| - Real.sqrt k * (t - t₀) := by
  rw [pdExponentialMode, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.log_mul (abs_ne_zero.mpr hx₁₀) (Real.exp_ne_zero _), Real.log_exp]; ring
/-- For `t > t₀ + 2 / √k`, `|nonlinearDampingGaussianPos| < |pdExponentialMode|`. -/
theorem abs_nonlinearDampingGaussianPos_lt_abs_pdExponentialMode
    {k t₀ x₁₀ t : ℝ} (hk : 0 < k) (hx₁₀ : x₁₀ ≠ 0) (ht : t₀ + 2 / Real.sqrt k < t) :
    |nonlinearDampingGaussianPos k t₀ x₁₀ t| < |pdExponentialMode k t₀ x₁₀ t| := by
  rw [nonlinearDampingGaussianPos, pdExponentialMode, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (abs_pos.mpr hx₁₀)
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hdt : 2 / Real.sqrt k < t - t₀ := by linarith
  have hprod : 2 < Real.sqrt k * (t - t₀) := by linarith [(div_lt_iff₀ hsqrt_pos).mp hdt]
  nlinarith [Real.sq_sqrt (le_of_lt hk),
    mul_pos hsqrt_pos (lt_trans (div_pos zero_lt_two hsqrt_pos) hdt)]

/-! ### 6. Gain scaling invariance and Figure 2 benchmark gains -/
/-- Decomposition of `optimalNonlinearDampingAccel` into `-k * x₁` and `nonlinearDampingTerm`. -/
theorem optimalNonlinearDampingAccel_eq_add_nonlinearDampingTerm (k x₁ x₂ : ℝ) :
    optimalNonlinearDampingAccel k x₁ x₂ = -k * x₁ + nonlinearDampingTerm x₁ x₂ := by
  rw [optimalNonlinearDampingAccel_def, nonlinearDampingTerm_def]; ring
/-- Independence of the nonlinear damping contribution from the proportional gain `k`. -/
theorem optimalNonlinearDampingAccel_sub_linear_eq_nonlinearDampingTerm (k₁ k₂ x₁ x₂ : ℝ) :
    optimalNonlinearDampingAccel k₁ x₁ x₂ - (-k₁ * x₁) =
      optimalNonlinearDampingAccel k₂ x₁ x₂ - (-k₂ * x₁) := by
  rw [optimalNonlinearDampingAccel_eq_add_nonlinearDampingTerm k₁,
    optimalNonlinearDampingAccel_eq_add_nonlinearDampingTerm k₂]; ring

/-- Homogeneity of `optimalNonlinearDampingAccel` under velocity scaling by `√k`. -/
theorem optimalNonlinearDampingAccel_gainScaling {k : ℝ} (hk : 0 < k) (x₁ y₂ : ℝ) :
    optimalNonlinearDampingAccel k x₁ (Real.sqrt k * y₂) =
      k * optimalNonlinearDampingAccel 1 x₁ y₂ := by
  rw [optimalNonlinearDampingAccel_def, optimalNonlinearDampingAccel_def,
    sign_mul_of_pos (Real.sqrt_pos.mpr hk), mul_pow, Real.sq_sqrt (le_of_lt hk)]; ring

/-- Time-velocity scaling invariance mapping unit-gain (`k = 1`) solutions to gain-`k` ones. -/
theorem hasDerivAt_nonlinearDamping_gainScaling {k : ℝ} (hk : 0 < k) {y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (hy₁ : HasDerivAt y₁ (y₂ (Real.sqrt k * t)) (Real.sqrt k * t))
    (hy₂ : HasDerivAt y₂
      (optimalNonlinearDampingAccel 1 (y₁ (Real.sqrt k * t)) (y₂ (Real.sqrt k * t)))
      (Real.sqrt k * t)) :
    HasDerivAt (fun s ↦ (y₁ (Real.sqrt k * s), Real.sqrt k * y₂ (Real.sqrt k * s)))
      (optimalNonlinearDampingField k
        (y₁ (Real.sqrt k * t), Real.sqrt k * y₂ (Real.sqrt k * t))) t := by
  have hscale : HasDerivAt (fun s : ℝ ↦ Real.sqrt k * s) (Real.sqrt k) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt k)
  refine ((hy₁.comp t hscale).congr_deriv (by ring)).prodMk
    (((hy₂.comp t hscale).const_mul (Real.sqrt k)).congr_deriv ?_)
  rw [optimalNonlinearDampingAccel_gainScaling hk]
  linear_combination optimalNonlinearDampingAccel 1
    (y₁ (Real.sqrt k * t)) (y₂ (Real.sqrt k * t)) * Real.mul_self_sqrt (le_of_lt hk)

/-- Gain scaling for `nonlinearDampingGaussianPos`. -/
theorem nonlinearDampingGaussianPos_gainScaling {k : ℝ} (hk : 0 ≤ k) (t₀ x₁₀ t : ℝ) :
    nonlinearDampingGaussianPos k t₀ x₁₀ t =
      nonlinearDampingGaussianPos 1 0 x₁₀ (Real.sqrt k * (t - t₀)) := by
  simp only [nonlinearDampingGaussianPos, sub_zero]; congr 2; rw [mul_pow, Real.sq_sqrt hk]; ring

/-- Gain scaling for `nonlinearDampingGaussianVel`. -/
theorem nonlinearDampingGaussianVel_gainScaling {k : ℝ} (hk : 0 ≤ k) (t₀ x₁₀ t : ℝ) :
    nonlinearDampingGaussianVel k t₀ x₁₀ t =
      Real.sqrt k * nonlinearDampingGaussianVel 1 0 x₁₀ (Real.sqrt k * (t - t₀)) := by
  rw [nonlinearDampingGaussianVel, nonlinearDampingGaussianVel,
    nonlinearDampingGaussianPos_gainScaling hk, sub_zero]
  linear_combination (t - t₀) *
    nonlinearDampingGaussianPos 1 0 x₁₀ (Real.sqrt k * (t - t₀)) * Real.mul_self_sqrt hk

/-- The three benchmark proportional gains `[10, 100, 1000]` in Figure 2. -/
def fig2Gains : List ℝ := [10, 100, 1000]

/-- Every benchmark gain in `fig2Gains` is strictly positive. -/
theorem pos_of_mem_fig2Gains {k : ℝ} (hk : k ∈ fig2Gains) : 0 < k := by
  simp only [fig2Gains, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> norm_num

/-- Time-velocity gain scaling holds for every benchmark gain `k ∈ fig2Gains`. -/
theorem hasDerivAt_nonlinearDamping_gainScaling_of_mem_fig2Gains {k : ℝ} (hk : k ∈ fig2Gains)
    {y₁ y₂ : ℝ → ℝ} {t : ℝ} (hy₁ : HasDerivAt y₁ (y₂ (Real.sqrt k * t)) (Real.sqrt k * t))
    (hy₂ : HasDerivAt y₂
      (optimalNonlinearDampingAccel 1 (y₁ (Real.sqrt k * t)) (y₂ (Real.sqrt k * t)))
      (Real.sqrt k * t)) :
    HasDerivAt (fun s ↦ (y₁ (Real.sqrt k * s), Real.sqrt k * y₂ (Real.sqrt k * s)))
      (optimalNonlinearDampingField k
        (y₁ (Real.sqrt k * t), Real.sqrt k * y₂ (Real.sqrt k * t))) t :=
  hasDerivAt_nonlinearDamping_gainScaling (pos_of_mem_fig2Gains hk) hy₁ hy₂

/-! ### 7. Second Remark 3: controller saturation `|\dot{x}_2| < S` -/
/-- For `0 ≤ S`, `|clampControl S u| ≤ S`. -/
theorem abs_clampControl_le {S : ℝ} (hS : 0 ≤ S) (u : ℝ) : |clampControl S u| ≤ S := by
  rw [clampControl_def, abs_le]
  exact ⟨le_max_left (-S) (min S u), max_le (by linarith) (min_le_left S u)⟩
/-- When `|u| ≤ S`, `clampControl S u = u`. -/
theorem clampControl_eq_self_of_abs_le {S u : ℝ} (hu : |u| ≤ S) : clampControl S u = u := by
  rw [abs_le] at hu; rw [clampControl_def, min_eq_right hu.2, max_eq_right hu.1]
/-- For `0 ≤ S`, `|(saturatedNonlinearDampingField k S x).2| ≤ S`. -/
theorem abs_saturatedNonlinearDampingField_snd_le {k S : ℝ} (hS : 0 ≤ S) (x : ℝ × ℝ) :
    |(saturatedNonlinearDampingField k S x).2| ≤ S := abs_clampControl_le hS _
/-- Coincidence of saturated and unsaturated fields where `|accel| ≤ S`. -/
theorem saturatedNonlinearDampingField_eq_optimalNonlinearDampingField_of_abs_le
    {k S : ℝ} {x : ℝ × ℝ} (h : |optimalNonlinearDampingAccel k x.1 x.2| ≤ S) :
    saturatedNonlinearDampingField k S x = optimalNonlinearDampingField k x :=
  Prod.ext rfl (clampControl_eq_self_of_abs_le h)
/-- Any unsaturated solution with `|accel| ≤ S` at `t` solves the saturated ODE at `t`. -/
theorem hasDerivAt_saturatedNonlinearDampingField_of_abs_le {k S : ℝ} {x : ℝ → ℝ × ℝ} {t : ℝ}
    (hx : HasDerivAt x (optimalNonlinearDampingField k (x t)) t)
    (hS : |optimalNonlinearDampingAccel k (x t).1 (x t).2| ≤ S) :
    HasDerivAt x (saturatedNonlinearDampingField k S (x t)) t := by
  rwa [saturatedNonlinearDampingField_eq_optimalNonlinearDampingField_of_abs_le hS]

private theorem abs_two_mul_sub_one_le_exp {s : ℝ} (hs : 0 ≤ s) : |2 * s - 1| ≤ Real.exp s := by
  rw [abs_le]
  refine ⟨by linarith [Real.add_one_le_exp s], ?_⟩
  have hsq : (1 + s / 2) ^ 2 ≤ Real.exp (s / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (s / 2)]) 2
  nlinarith [hsq, show Real.exp (s / 2) ^ 2 = Real.exp s by rw [sq, ← Real.exp_add]; ring_nf,
    sq_nonneg (s / 2 - 1)]

/-- Uniform Gaussian acceleration bound (`0 < k`, `t₀ ≤ t`): `|accel(t)| ≤ k * |x₁₀|`. -/
theorem abs_optimalNonlinearDampingAccel_gaussian_le {k t₀ x₁₀ t : ℝ} (hk : 0 < k) (ht : t₀ ≤ t) :
    |optimalNonlinearDampingAccel k (nonlinearDampingGaussianPos k t₀ x₁₀ t)
      (nonlinearDampingGaussianVel k t₀ x₁₀ t)| ≤ k * |x₁₀| := by
  rcases eq_or_ne x₁₀ 0 with rfl | hx₁₀
  · simp [nonlinearDampingGaussianPos, nonlinearDampingGaussianVel]
  · set x₁ := nonlinearDampingGaussianPos k t₀ x₁₀ t
    have hx₁_ne : x₁ ≠ 0 := nonlinearDampingGaussianPos_ne_zero hx₁₀ t
    have hq : x₁ * nonlinearDampingGaussianVel k t₀ x₁₀ t ≤ 0 := by
      rw [nonlinearDampingGaussianVel]
      nlinarith [sq_nonneg x₁, show -k * (t - t₀) ≤ 0 by nlinarith]
    rw [optimalNonlinearDampingAccel_eq_of_mul_nonpos hx₁_ne hq, nonlinearDampingGaussianVel]
    set s := (k / 2) * (t - t₀) ^ 2
    have hform : -k * x₁ + (-k * (t - t₀) * x₁) ^ 2 / x₁ =
        k * x₁₀ * ((2 * s - 1) * Real.exp (-s)) := by
      rw [show (-k * (t - t₀) * x₁) ^ 2 / x₁ = k ^ 2 * (t - t₀) ^ 2 * x₁ by field_simp [hx₁_ne]]
      simp only [x₁, nonlinearDampingGaussianPos, s]; ring_nf
    rw [hform, abs_mul, abs_mul, abs_mul, abs_of_pos hk, abs_of_pos (Real.exp_pos (-s))]
    have hbound : |2 * s - 1| * Real.exp (-s) ≤ 1 := by
      rw [Real.exp_neg]
      nlinarith [mul_le_mul_of_nonneg_right (abs_two_mul_sub_one_le_exp (show 0 ≤ s by positivity))
        (show 0 ≤ (Real.exp s)⁻¹ by positivity), mul_inv_cancel₀ (Real.exp_ne_zero s)]
    nlinarith [mul_le_mul_of_nonneg_left hbound (show 0 ≤ k * |x₁₀| by positivity)]

/-- Second Remark 3 saturation margin: `k * |x₁₀| < S → ∀ t ≥ t₀, |accel(t)| < S`. -/
theorem abs_optimalNonlinearDampingAccel_gaussian_lt {k t₀ x₁₀ S : ℝ}
    (hk : 0 < k) (hS : k * |x₁₀| < S) :
    ∀ t ≥ t₀, |optimalNonlinearDampingAccel k (nonlinearDampingGaussianPos k t₀ x₁₀ t)
      (nonlinearDampingGaussianVel k t₀ x₁₀ t)| < S := fun _ ht ↦
  lt_of_le_of_lt (abs_optimalNonlinearDampingAccel_gaussian_le hk ht) hS

/-- Second Remark 3 saturated-trajectory theorem: when `k * |x₁₀| < S`, the exact Gaussian
trajectory solves `saturatedNonlinearDampingField k S` for every `t ≥ t₀`. -/
theorem hasDerivAt_saturatedNonlinearDampingTraj_of_init_lt {k t₀ x₁₀ S t : ℝ}
    (hk : 0 < k) (hx₁₀ : x₁₀ ≠ 0) (hS : k * |x₁₀| < S) (ht : t₀ ≤ t) :
    HasDerivAt (nonlinearDampingGaussianTraj k t₀ x₁₀)
      (saturatedNonlinearDampingField k S (nonlinearDampingGaussianTraj k t₀ x₁₀ t)) t :=
  hasDerivAt_saturatedNonlinearDampingField_of_abs_le
    (hasDerivAt_nonlinearDampingGaussianTraj hk hx₁₀ ht)
    (le_of_lt (abs_optimalNonlinearDampingAccel_gaussian_lt hk hS t ht))

end Papers.arxiv_2106_00962
