module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric W. Hester, Geoffrey M. Vasil, Martin
   Wechselberger, "On the stability of isothermal shocks in black hole accretion disks",
   arXiv:2112.01665 (v1), https://arxiv.org/abs/2112.01665, DOI:
   https://doi.org/10.1093/mnras/stac731. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01665.Equations
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zeroth-Order Inner Shock Structure and First-Order Outer Flow (`arXiv:2112.01665v1`)

This module formalizes the leading-order inner viscous shock layer and the first-order outer
asymptotic problem from Hester, Vasil, and Wechselberger (`arXiv:2112.01665v1`) under standard
Lean axioms:

1. **Zeroth-order inner radial velocity shock profile** (`black-hole-paper.tex` Section 3.1.2,
   Eqs. (307)–(310); Appendix A.1, Eqs. (799)–(825)): exact `tanh` shock profile
   `u₀(x) = -cosh a - sinh a tanh((sinh a / 2)(x - x₀))`, hyperbolic ratio and reciprocal
   identities, derivatives, Riccati integrated ODE, full second-order inner ODE, strict
   monotonicity, bounds `-exp a < u₀(x) < -exp (-a) < 0`, and asymptotic limits as `x → ±∞`.
2. **Zeroth-order inner angular momentum conservation** (Appendix A.1, Eqs. (811)–(819)):
   general solution `ℓ₀(x) = c₁ + c₂ exp(∫₀ˣ u₀(y) dy)` of `(u₀ + u₀'/u₀) ℓ₀' - ℓ₀'' = 0` and
   exponential blowup as `x → -∞`, forcing `c₂ = 0` and `ℓ₀(x) = ℓ` across the shock.
3. **First-order outer problem and finite-viscosity breakdown** (Section 3.1.2, Eqs. (417)–(418);
   Section 4, Eqs. (744)–(745); Appendix A.2, Eqs. (829)–(850)): integration of
   `ℓ₁'(r) = 2 ℓ ρ₀'(r)` to `ℓ₁(r) = 2 ℓ (ρ₀(r) - ρ_∞)` with `ρ_∞ = exp(e_*)`, sonic-point
   regularity formula for `u₁(r_*)`, and the breakdown criterion `|u₁⁻ / u₀⁻| < ε⁻¹`.

## Main declarations

* `Papers.arxiv_2112_01665.shockProfileU0`, `shockProfileU0Deriv`, `shockProfileU0SecondDeriv`:
  zeroth-order inner radial velocity shock profile and its first two derivatives.
* `Papers.arxiv_2112_01665.shockProfileU0_riccati`, `shockProfileU0_zeroth_inner_ode`:
  verification of Eqs. (803) and (799).
* `Papers.arxiv_2112_01665.innerAngMomODE_general_sol`, `angMom_constant_across_shock`:
  general solution of Eq. (811) and constancy of `ℓ₀` across the shock (Eq. (818)).
* `Papers.arxiv_2112_01665.first_order_outer_angMom_integrated`,
  `first_order_outer_angMom_farField`, `sonicPoint_first_order_velocity`,
  `steady_velocity_breakdown_iff`: first-order outer angular momentum, sonic-point velocity
  regularity (Eq. (849)), and finite-viscosity breakdown equivalence (Eqs. (744)–(745)).

## Source correspondence

- Compiled source: `black-hole-paper.tex` (v1),
  `\label{sec:steady-shocks}` (L302–L313, L415–L419), Section 4 (L739–L745),
  `\label{sec:steady-asymptotics}` (L792–L850).
-/

public section

namespace Papers.arxiv_2112_01665

open Real Filter MeasureTheory

/-! ### Private Hyperbolic Helpers -/

private lemma neg_one_lt_tanh (x : ℝ) : -1 < Real.tanh x := by
  have h : 0 < 1 + Real.tanh x := by
    rw [Real.one_add_tanh]
    exact div_pos (Real.exp_pos x) (Real.cosh_pos x)
  linarith

private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  have h : 0 < 1 - Real.tanh x := by
    rw [Real.one_sub_tanh]
    exact div_pos (Real.exp_pos (-x)) (Real.cosh_pos x)
  linarith

private lemma tendsto_linear_atTop {c x₀ : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ c * (x - x₀)) atTop atTop :=
  (tendsto_atTop_add_const_right atTop (-x₀) tendsto_id).const_mul_atTop hc

private lemma tendsto_linear_atBot {c x₀ : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ c * (x - x₀)) atBot atBot := by
  have h1 : Tendsto (fun x : ℝ ↦ -(c * (x - x₀))) atBot atTop := by
    have h2 : Tendsto (fun x : ℝ ↦ c * (-x + x₀)) atBot atTop :=
      (tendsto_atTop_add_const_right atBot x₀ tendsto_neg_atBot_atTop).const_mul_atTop hc
    refine h2.congr fun x ↦ ?_
    ring
  exact (tendsto_neg_atTop_atBot.comp h1).congr fun x ↦ neg_neg _

/-! ### Zeroth-Order Inner Shock Velocity Profile (Eqs. (307)–(310), (799)–(825)) -/

/-- Zeroth-order inner radial velocity shock profile (Eqs. (307), (822)):
`u₀(x) = -cosh a - sinh a * tanh((sinh a / 2) * (x - x₀))`. -/
noncomputable def shockProfileU0 (a x₀ x : ℝ) : ℝ :=
  -Real.cosh a - Real.sinh a * Real.tanh ((Real.sinh a / 2) * (x - x₀))

theorem shockProfileU0_def (a x₀ x : ℝ) :
    shockProfileU0 a x₀ x =
      -Real.cosh a - Real.sinh a * Real.tanh ((Real.sinh a / 2) * (x - x₀)) := by rfl

@[simp]
theorem shockProfileU0_apply (a x₀ x : ℝ) :
    shockProfileU0 a x₀ x =
      -Real.cosh a - Real.sinh a * Real.tanh ((Real.sinh a / 2) * (x - x₀)) := by rfl

/-- Centered zeroth-order inner shock profile with `x₀ = 0` (Eq. (822)). -/
theorem shockProfileU0_centered (a x : ℝ) :
    shockProfileU0 a 0 x = -Real.cosh a - Real.sinh a * Real.tanh ((Real.sinh a / 2) * x) := by
  rw [shockProfileU0_def, sub_zero]

/-- Asymptotic jump states `u₀⁺ = -exp a` and `u₀⁻ = -exp (-a)` satisfy
`-(u₀⁺ + u₀⁻) = 2 cosh a` and `u₀⁺ * u₀⁻ = 1` (Eqs. (805), (825)). -/
theorem jump_states_sum_and_prod (a : ℝ) :
    let uPlus := -Real.exp a;
    let uMinus := -Real.exp (-a);
    -(uPlus + uMinus) = 2 * Real.cosh a ∧ uPlus * uMinus = 1 := by
  dsimp only
  rw [Real.cosh_eq, neg_mul, mul_neg, neg_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor
  · ring
  · ring

/-- Equivalence between the hyperbolic shock profile (Eq. (307)) and the jump-state formula
(Eq. (807)) with `u₀⁺ = -exp a` and `u₀⁻ = -exp (-a)`. -/
theorem shockProfileU0_eq_jump_form (a x₀ x : ℝ) :
    let uPlus := -Real.exp a;
    let uMinus := -Real.exp (-a);
    shockProfileU0 a x₀ x =
      (uPlus + uMinus + (uPlus - uMinus) *
        Real.tanh (-(uPlus - uMinus) / 4 * (x - x₀))) / 2 := by
  dsimp only
  have harg : -(-Real.exp a - -Real.exp (-a)) / 4 * (x - x₀) = (Real.sinh a / 2) * (x - x₀) := by
    rw [Real.sinh_eq]
    ring
  rw [shockProfileU0_def, harg, Real.cosh_eq, Real.sinh_eq]
  ring

/-- Hyperbolic ratio identity
`u₀(x) = -cosh((sinh a / 2)(x - x₀) + a) / cosh((sinh a / 2)(x - x₀))`. -/
theorem shockProfileU0_eq_neg_cosh_div_cosh (a x₀ x : ℝ) :
    shockProfileU0 a x₀ x =
      -Real.cosh ((Real.sinh a / 2) * (x - x₀) + a) /
        Real.cosh ((Real.sinh a / 2) * (x - x₀)) := by
  rw [shockProfileU0_def]
  generalize (Real.sinh a / 2) * (x - x₀) = z
  have hcz : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_add]
  field_simp [hcz]
  ring

/-- Reciprocal identity `(u₀(x))⁻¹ = -cosh a + sinh a * tanh((sinh a / 2)(x - x₀) + a)`. -/
theorem inv_shockProfileU0 (a x₀ x : ℝ) :
    (shockProfileU0 a x₀ x)⁻¹ =
      -Real.cosh a + Real.sinh a * Real.tanh ((Real.sinh a / 2) * (x - x₀) + a) := by
  rw [shockProfileU0_eq_neg_cosh_div_cosh]
  generalize (Real.sinh a / 2) * (x - x₀) = z
  have hcza : Real.cosh (z + a) ≠ 0 := (Real.cosh_pos (z + a)).ne'
  rw [inv_div, Real.tanh_eq_sinh_div_cosh]
  have hsub : Real.cosh z =
      Real.cosh (z + a) * Real.cosh a - Real.sinh (z + a) * Real.sinh a := by
    have h := Real.cosh_sub (z + a) a
    rw [add_sub_cancel_right] at h
    exact h
  rw [hsub]
  field_simp [hcza]
  ring

/-- First spatial derivative
`u₀'(x) = -(sinh² a / 2) / cosh²((sinh a / 2)(x - x₀))` (Eq. (868)). -/
noncomputable def shockProfileU0Deriv (a x₀ x : ℝ) : ℝ :=
  -(Real.sinh a ^ 2 / 2) / Real.cosh ((Real.sinh a / 2) * (x - x₀)) ^ 2

theorem shockProfileU0Deriv_def (a x₀ x : ℝ) :
    shockProfileU0Deriv a x₀ x =
      -(Real.sinh a ^ 2 / 2) / Real.cosh ((Real.sinh a / 2) * (x - x₀)) ^ 2 := by rfl

/-- Second spatial derivative `u₀''(x)`. -/
noncomputable def shockProfileU0SecondDeriv (a x₀ x : ℝ) : ℝ :=
  (Real.sinh a ^ 3 / 2) * Real.tanh ((Real.sinh a / 2) * (x - x₀)) /
    Real.cosh ((Real.sinh a / 2) * (x - x₀)) ^ 2

theorem shockProfileU0SecondDeriv_def (a x₀ x : ℝ) :
    shockProfileU0SecondDeriv a x₀ x =
      (Real.sinh a ^ 3 / 2) * Real.tanh ((Real.sinh a / 2) * (x - x₀)) /
        Real.cosh ((Real.sinh a / 2) * (x - x₀)) ^ 2 := by rfl

/-- Pointwise differentiability of `shockProfileU0 a x₀`. -/
theorem hasDerivAt_shockProfileU0 (a x₀ x : ℝ) :
    HasDerivAt (shockProfileU0 a x₀)
      (-(Real.sinh a ^ 2 / 2) / Real.cosh ((Real.sinh a / 2) * (x - x₀)) ^ 2) x := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ (Real.sinh a / 2) * (ξ - x₀)) (Real.sinh a / 2) x := by
    have h0 := ((hasDerivAt_id x).sub_const x₀).const_mul (Real.sinh a / 2)
    exact (h0.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have htanh := (Real.hasDerivAt_tanh ((Real.sinh a / 2) * (x - x₀))).comp x hlin
  have hmul := htanh.const_mul (Real.sinh a)
  have htot := (hasDerivAt_const x (-Real.cosh a)).sub hmul
  refine (htot.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
  · ring
  · exact (shockProfileU0_def a x₀ ξ).symm

/-- Pointwise differentiability of `shockProfileU0Deriv a x₀`. -/
theorem hasDerivAt_shockProfileU0Deriv (a x₀ x : ℝ) :
    HasDerivAt (shockProfileU0Deriv a x₀) (shockProfileU0SecondDeriv a x₀ x) x := by
  set c := Real.sinh a / 2
  have hlin : HasDerivAt (fun ξ : ℝ ↦ c * (ξ - x₀)) c x := by
    have h0 := ((hasDerivAt_id x).sub_const x₀).const_mul c
    exact (h0.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hinv := (Real.hasDerivAt_inv_cosh (c * (x - x₀))).comp x hlin
  have hsq : HasDerivAt (fun ξ : ℝ ↦ (Real.cosh (c * (ξ - x₀)))⁻¹ ^ 2)
      (2 * (Real.cosh (c * (x - x₀)))⁻¹ *
        (-Real.tanh (c * (x - x₀)) * (Real.cosh (c * (x - x₀)))⁻¹ * c)) x := by
    have h0 := hinv.pow 2
    exact h0.congr_deriv (by simp [pow_one])
  have hmul := hsq.const_mul (-(Real.sinh a ^ 2 / 2))
  refine (hmul.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
  · dsimp only [c]
    rw [shockProfileU0SecondDeriv_def]
    ring
  · rw [shockProfileU0Deriv_def]
    ring

theorem continuous_shockProfileU0 (a x₀ : ℝ) : Continuous (shockProfileU0 a x₀) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_shockProfileU0 a x₀ x).continuousAt

/-- Algebraic relation `u₀''(x) = (u₀(x) + cosh a) * u₀'(x)`. -/
theorem shockProfileU0_second_deriv_eq (a x₀ x : ℝ) :
    shockProfileU0SecondDeriv a x₀ x =
      (shockProfileU0 a x₀ x + Real.cosh a) * shockProfileU0Deriv a x₀ x := by
  rw [shockProfileU0SecondDeriv_def, shockProfileU0_def, shockProfileU0Deriv_def]
  ring

/-- Integrated Riccati ODE satisfied by `u₀` (Eq. (803)):
`u₀(x)^2 + 2 cosh a * u₀(x) + 1 - 2 u₀'(x) = 0`. -/
theorem shockProfileU0_riccati (a x₀ x : ℝ) :
    shockProfileU0 a x₀ x ^ 2 + 2 * Real.cosh a * shockProfileU0 a x₀ x + 1 -
      2 * shockProfileU0Deriv a x₀ x = 0 := by
  set z := (Real.sinh a / 2) * (x - x₀)
  rw [shockProfileU0_def, shockProfileU0Deriv_def]
  have h1 : 1 - Real.tanh z ^ 2 = 1 / Real.cosh z ^ 2 := Real.one_sub_tanh_sq z
  have h2 : Real.cosh a ^ 2 - Real.sinh a ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq a
  calc
    (-Real.cosh a - Real.sinh a * Real.tanh z) ^ 2 +
        2 * Real.cosh a * (-Real.cosh a - Real.sinh a * Real.tanh z) + 1 -
        2 * (-(Real.sinh a ^ 2 / 2) / Real.cosh z ^ 2)
      = Real.sinh a ^ 2 * (1 / Real.cosh z ^ 2 - (1 - Real.tanh z ^ 2)) -
          (Real.cosh a ^ 2 - Real.sinh a ^ 2 - 1) := by ring
    _ = 0 := by rw [h1, h2]; ring

/-- Strict negativity `u₀(x) < 0` for all real parameters `(a, x₀, x)`. -/
theorem shockProfileU0_neg (a x₀ x : ℝ) : shockProfileU0 a x₀ x < 0 := by
  rw [shockProfileU0_eq_neg_cosh_div_cosh]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.cosh_pos _)) (Real.cosh_pos _)

/-- Zeroth-order inner radial momentum ODE (Eq. (799)):
`(u₀ - 1 / u₀) u₀' - 2 (u₀'' - (u₀')^2 / u₀) = 0`. -/
theorem shockProfileU0_zeroth_inner_ode (a x₀ x : ℝ) :
    let u0 := shockProfileU0 a x₀ x
    let du0 := shockProfileU0Deriv a x₀ x
    let ddu0 := shockProfileU0SecondDeriv a x₀ x
    (u0 - 1 / u0) * du0 - 2 * (ddu0 - du0 ^ 2 / u0) = 0 := by
  intro u0 du0 ddu0
  have hu0 : u0 ≠ 0 := (shockProfileU0_neg a x₀ x).ne
  have hric : 2 * du0 = u0 ^ 2 + 2 * Real.cosh a * u0 + 1 := by
    have h := shockProfileU0_riccati a x₀ x
    linarith
  have hddu0 : ddu0 = (u0 + Real.cosh a) * du0 := shockProfileU0_second_deriv_eq a x₀ x
  field_simp [hu0]
  rw [hddu0]
  have hsq : 2 * du0 ^ 2 = du0 * (u0 ^ 2 + 2 * Real.cosh a * u0 + 1) := by
    calc
      2 * du0 ^ 2 = du0 * (2 * du0) := by ring
      _ = du0 * (u0 ^ 2 + 2 * Real.cosh a * u0 + 1) := by rw [hric]
  linarith

/-- Upper bound `u₀(x) < -exp (-a)` for `a > 0`. -/
theorem shockProfileU0_lt_neg_exp_neg {a : ℝ} (ha : 0 < a) (x₀ x : ℝ) :
    shockProfileU0 a x₀ x < -Real.exp (-a) := by
  have hsinh : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have htanh : -1 < Real.tanh ((Real.sinh a / 2) * (x - x₀)) := neg_one_lt_tanh _
  rw [shockProfileU0_def]
  have hexp : -Real.cosh a + Real.sinh a = -Real.exp (-a) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  nlinarith

/-- Lower bound `-exp a < u₀(x)` for `a > 0`. -/
theorem neg_exp_lt_shockProfileU0 {a : ℝ} (ha : 0 < a) (x₀ x : ℝ) :
    -Real.exp a < shockProfileU0 a x₀ x := by
  have hsinh : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have htanh : Real.tanh ((Real.sinh a / 2) * (x - x₀)) < 1 := tanh_lt_one _
  rw [shockProfileU0_def]
  have hexp : -Real.cosh a - Real.sinh a = -Real.exp a := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  nlinarith

/-- Strict negativity of the shock derivative `u₀'(x) < 0` for `a > 0`. -/
theorem shockProfileU0Deriv_neg {a : ℝ} (ha : 0 < a) (x₀ x : ℝ) :
    shockProfileU0Deriv a x₀ x < 0 := by
  have hsinh : Real.sinh a ≠ 0 := (Real.sinh_pos_iff.mpr ha).ne'
  rw [shockProfileU0Deriv_def]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (half_pos (sq_pos_of_ne_zero hsinh)))
    (sq_pos_of_pos (Real.cosh_pos _))

/-- Strict anti-monotonicity of `x ↦ u₀(x)` for `a > 0`. -/
theorem shockProfileU0_strictAnti {a : ℝ} (ha : 0 < a) (x₀ : ℝ) :
    StrictAnti (shockProfileU0 a x₀) := by
  intro x y hxy
  have hsinh : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have harg : (Real.sinh a / 2) * (x - x₀) < (Real.sinh a / 2) * (y - x₀) := by
    nlinarith
  have htanh : Real.tanh ((Real.sinh a / 2) * (x - x₀)) <
      Real.tanh ((Real.sinh a / 2) * (y - x₀)) :=
    Real.tanh_strictMono harg
  rw [shockProfileU0_def, shockProfileU0_def]
  nlinarith

/-- Downstream inner limit `lim_{x → +∞} u₀(x) = -exp a` for `a > 0`. -/
theorem tendsto_shockProfileU0_atTop {a : ℝ} (ha : 0 < a) (x₀ : ℝ) :
    Tendsto (shockProfileU0 a x₀) atTop (nhds (-Real.exp a)) := by
  have hc : 0 < Real.sinh a / 2 := half_pos (Real.sinh_pos_iff.mpr ha)
  have ht : Tendsto (fun x : ℝ ↦ Real.tanh ((Real.sinh a / 2) * (x - x₀))) atTop (nhds 1) :=
    Real.tendsto_tanh_atTop.comp (tendsto_linear_atTop hc)
  have hlim : Tendsto (fun x : ℝ ↦ -Real.cosh a - Real.sinh a *
      Real.tanh ((Real.sinh a / 2) * (x - x₀))) atTop (nhds (-Real.cosh a - Real.sinh a * 1)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)
  have hexp : -Real.cosh a - Real.sinh a * 1 = -Real.exp a := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [← hexp]
  exact hlim.congr fun x ↦ (shockProfileU0_def a x₀ x).symm

/-- Upstream inner limit `lim_{x → -∞} u₀(x) = -exp (-a)` for `a > 0`. -/
theorem tendsto_shockProfileU0_atBot {a : ℝ} (ha : 0 < a) (x₀ : ℝ) :
    Tendsto (shockProfileU0 a x₀) atBot (nhds (-Real.exp (-a))) := by
  have hc : 0 < Real.sinh a / 2 := half_pos (Real.sinh_pos_iff.mpr ha)
  have ht : Tendsto (fun x : ℝ ↦ Real.tanh ((Real.sinh a / 2) * (x - x₀))) atBot (nhds (-1)) :=
    Real.tendsto_tanh_atBot.comp (tendsto_linear_atBot hc)
  have hlim : Tendsto (fun x : ℝ ↦ -Real.cosh a - Real.sinh a *
      Real.tanh ((Real.sinh a / 2) * (x - x₀))) atBot
      (nhds (-Real.cosh a - Real.sinh a * (-1))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)
  have hexp : -Real.cosh a - Real.sinh a * (-1) = -Real.exp (-a) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [← hexp]
  exact hlim.congr fun x ↦ (shockProfileU0_def a x₀ x).symm

/-! ### Zeroth-Order Inner Angular Momentum Conservation (Eqs. (811)–(819)) -/

/-- General solution `ℓ₀(x) = c₁ + c₂ exp(∫₀ˣ u₀(y) dy)` of the zeroth-order inner angular
momentum ODE `(u₀ + u₀'/u₀) ℓ₀' - ℓ₀'' = 0` (Eqs. (811)–(815)). -/
theorem innerAngMomODE_general_sol (a x₀ c₁ c₂ x : ℝ) :
    let E := fun ξ : ℝ ↦ Real.exp (∫ y in (0 : ℝ)..ξ, shockProfileU0 a x₀ y)
    let ℓ₀ := fun ξ : ℝ ↦ c₁ + c₂ * E ξ
    let dℓ₀ := fun ξ : ℝ ↦ c₂ * shockProfileU0 a x₀ ξ * E ξ
    let ddℓ₀ := c₂ * (shockProfileU0Deriv a x₀ x + shockProfileU0 a x₀ x ^ 2) * E x
    HasDerivAt ℓ₀ (dℓ₀ x) x ∧
      HasDerivAt dℓ₀ ddℓ₀ x ∧
      (shockProfileU0 a x₀ x + shockProfileU0Deriv a x₀ x / shockProfileU0 a x₀ x) * dℓ₀ x -
        ddℓ₀ = 0 := by
  intro E ℓ₀ dℓ₀ ddℓ₀
  have hcont : Continuous (shockProfileU0 a x₀) := continuous_shockProfileU0 a x₀
  have hInt : ∀ ξ : ℝ, HasDerivAt (fun t : ℝ ↦ ∫ y in (0 : ℝ)..t, shockProfileU0 a x₀ y)
      (shockProfileU0 a x₀ ξ) ξ := fun ξ ↦
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 ξ)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hE : ∀ ξ : ℝ, HasDerivAt E (shockProfileU0 a x₀ ξ * E ξ) ξ := by
    intro ξ
    have h0 := Real.hasDerivAt_exp (∫ y in (0 : ℝ)..ξ, shockProfileU0 a x₀ y)
    exact (h0.comp ξ (hInt ξ)).congr_deriv (mul_comm _ _)
  have hd1 : HasDerivAt ℓ₀ (dℓ₀ x) x := by
    have h0 := (hasDerivAt_const x c₁).add ((hE x).const_mul c₂)
    exact h0.congr_deriv (by dsimp only [dℓ₀]; ring)
  have hd2 : HasDerivAt dℓ₀ ddℓ₀ x := by
    have hprod := (hasDerivAt_shockProfileU0 a x₀ x).mul (hE x)
    have h0 := hprod.const_mul c₂
    refine (h0.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
    · dsimp only [ddℓ₀]
      rw [shockProfileU0Deriv_def]
      ring
    · dsimp only [dℓ₀, Pi.mul_apply]
      ring
  have hu0 : shockProfileU0 a x₀ x ≠ 0 := (shockProfileU0_neg a x₀ x).ne
  refine ⟨hd1, hd2, ?_⟩
  dsimp only [dℓ₀, ddℓ₀]
  field_simp [hu0]
  ring

/-- Exponential divergence `exp(∫₀ˣ u₀(y) dy) → +∞` as `x → -∞` for `a > 0` (Eq. (817)). -/
theorem tendsto_exp_integral_shockProfileU0_atBot {a : ℝ} (ha : 0 < a) (x₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (∫ y in (0 : ℝ)..x, shockProfileU0 a x₀ y)) atBot atTop := by
  have hbound : ∀ᶠ x : ℝ in atBot,
      (-x) * Real.exp (-a) ≤ ∫ y in (0 : ℝ)..x, shockProfileU0 a x₀ y := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have hcont : Continuous (shockProfileU0 a x₀) := continuous_shockProfileU0 a x₀
    have hmono : ∫ y in x..(0 : ℝ), shockProfileU0 a x₀ y ≤
        ∫ _ in x..(0 : ℝ), (-Real.exp (-a)) :=
      intervalIntegral.integral_mono_on hx (hcont.intervalIntegrable x 0)
        intervalIntegrable_const fun y _ ↦ (shockProfileU0_lt_neg_exp_neg ha x₀ y).le
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hmono
    rw [intervalIntegral.integral_symm x 0]
    linarith
  have hlin : Tendsto (fun x : ℝ ↦ (-x) * Real.exp (-a)) atBot atTop :=
    tendsto_neg_atBot_atTop.atTop_mul_const (Real.exp_pos (-a))
  exact Real.tendsto_exp_atTop.comp (tendsto_atTop_mono' atBot hbound hlin)

/-- Conservation of leading-order specific angular momentum across a steady shock (Eq. (818)):
if `ℓ₀(x) = c₁ + c₂ exp(∫₀ˣ u₀(y) dy)` approaches a finite limit `ℓ` as `x → -∞` (`a > 0`),
then `c₂ = 0` and `ℓ₀(x) = ℓ` for all `x ∈ ℝ`. -/
theorem angMom_constant_across_shock {a c₁ c₂ ℓ : ℝ} (ha : 0 < a) (x₀ : ℝ)
    (hlim : Tendsto (fun x : ℝ ↦
      c₁ + c₂ * Real.exp (∫ y in (0 : ℝ)..x, shockProfileU0 a x₀ y)) atBot (nhds ℓ)) :
    c₂ = 0 ∧ ∀ x : ℝ, c₁ + c₂ * Real.exp (∫ y in (0 : ℝ)..x, shockProfileU0 a x₀ y) = ℓ := by
  have hexp := tendsto_exp_integral_shockProfileU0_atBot ha x₀
  have hc₂ : c₂ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have h1 : Tendsto (fun x : ℝ ↦
          c₁ + c₂ * Real.exp (∫ y in (0 : ℝ)..x, shockProfileU0 a x₀ y)) atBot atBot :=
        tendsto_const_nhds.add_atBot (hexp.const_mul_atTop_of_neg hneg)
      exact not_tendsto_atBot_of_tendsto_nhds hlim h1
    · have h1 : Tendsto (fun x : ℝ ↦
          c₁ + c₂ * Real.exp (∫ y in (0 : ℝ)..x, shockProfileU0 a x₀ y)) atBot atTop :=
        tendsto_const_nhds.add_atTop (hexp.const_mul_atTop hpos)
      exact not_tendsto_atTop_of_tendsto_nhds hlim h1
  have hc₁ : c₁ = ℓ := by
    have hconst : Tendsto (fun _ : ℝ ↦ c₁) atBot (nhds ℓ) := by
      simpa [hc₂] using hlim
    exact tendsto_const_nhds_iff.mp hconst
  refine ⟨hc₂, fun x ↦ ?_⟩
  simp [hc₂, hc₁]

/-! ### First-Order Outer Problem and Finite-Viscosity Breakdown
(Eqs. (418), (744)–(745), (830)–(850)) -/

/-- Radial derivative of the zeroth-order steady density `ρ₀(r) = -1 / (r u₀(r))` (Eq. (839)):
`ρ₀'(r) = (1 / (r u₀(r))) * (1/r + u₀'(r)/u₀(r))`. -/
theorem hasDerivAt_densitySteady {u₀ : ℝ → ℝ} {u₀' r : ℝ} (hr : 0 < r) (hu : u₀ r ≠ 0)
    (hdu : HasDerivAt u₀ u₀' r) :
    HasDerivAt (fun s ↦ densitySteady s (u₀ s))
      ((1 / (r * u₀ r)) * (1 / r + u₀' / u₀ r)) r := by
  have hr0 : r ≠ 0 := hr.ne'
  have hprod : HasDerivAt (fun s ↦ s * u₀ s) (1 * u₀ r + r * u₀') r :=
    (hasDerivAt_id r).mul hdu
  have hinv := (hprod.inv (mul_ne_zero hr0 hu)).const_mul (-1 : ℝ)
  refine (hinv.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · field_simp [hr0, hu]
  · dsimp only
    rw [densitySteady_def, Pi.inv_apply, div_eq_mul_inv, mul_inv_rev]

/-- First-order outer angular momentum derivative equation (Eq. (839)):
`ℓ₁'(r) = (2 ℓ / (r u₀(r))) (1/r + u₀'(r)/u₀(r)) = 2 ℓ ρ₀'(r)`. -/
theorem first_order_outer_angMom_deriv {u₀ : ℝ → ℝ} {u₀' ℓ ℓ₁' r : ℝ} (hr : 0 < r)
    (hu : u₀ r ≠ 0) (hdu : HasDerivAt u₀ u₀' r)
    (hAng1 : u₀ r * ℓ₁' + (2 * ℓ / r) * (-(1 / r) - u₀' / u₀ r) = 0) :
    ℓ₁' = (2 * ℓ / (r * u₀ r)) * (1 / r + u₀' / u₀ r) ∧
      HasDerivAt (fun s ↦ 2 * ℓ * densitySteady s (u₀ s)) ℓ₁' r := by
  have hr0 : r ≠ 0 := hr.ne'
  have hℓ₁' : ℓ₁' = (2 * ℓ / (r * u₀ r)) * (1 / r + u₀' / u₀ r) := by
    field_simp [hr0, hu] at hAng1 ⊢
    linarith
  refine ⟨hℓ₁', ?_⟩
  have hρ := (hasDerivAt_densitySteady hr hu hdu).const_mul (2 * ℓ)
  refine hρ.congr_deriv ?_
  rw [hℓ₁']
  ring

/-- Integration of the first-order outer angular momentum ODE on `(r_h, ∞)` (Eq. (843)):
`ℓ₁(r) = 2 ℓ ρ₀(r) + c₁` for all `r > r_h`. -/
theorem first_order_outer_angMom_integrated {rH ℓ r₀ : ℝ} (hrH : 0 ≤ rH) (hr₀ : rH < r₀)
    {u₀ u₀' ℓ₁ : ℝ → ℝ}
    (hdu : ∀ r ∈ Set.Ioi rH, HasDerivAt u₀ (u₀' r) r ∧ u₀ r ≠ 0)
    (hdℓ₁ : ∀ r ∈ Set.Ioi rH,
      HasDerivAt ℓ₁ ((2 * ℓ / (r * u₀ r)) * (1 / r + u₀' r / u₀ r)) r) :
    let c₁ := ℓ₁ r₀ - 2 * ℓ * densitySteady r₀ (u₀ r₀);
    ∀ r ∈ Set.Ioi rH, ℓ₁ r = 2 * ℓ * densitySteady r (u₀ r) + c₁ := by
  intro c₁ r hr
  have hsub : Set.uIcc r₀ r ⊆ Set.Ioi rH := by
    intro s hs
    rcases Set.mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact lt_of_lt_of_le hr₀ h1
    · exact lt_of_lt_of_le hr h1
  have hd_diff : ∀ s ∈ Set.uIcc r₀ r,
      HasDerivAt (fun t ↦ ℓ₁ t - 2 * ℓ * densitySteady t (u₀ t)) 0 s := by
    intro s hs
    have hsIoi : s ∈ Set.Ioi rH := hsub hs
    have hs_pos : 0 < s := lt_of_le_of_lt hrH hsIoi
    obtain ⟨hdus, hus⟩ := hdu s hsIoi
    have hρ := (hasDerivAt_densitySteady hs_pos hus hdus).const_mul (2 * ℓ)
    refine ((hdℓ₁ s hsIoi).sub hρ).congr_deriv ?_
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_diff intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  dsimp only [c₁]
  linarith

/-- Far-field density limit `lim_{r → ∞} ρ₀(r) = exp(e_*)` along a subsonic outer branch with
constant specific energy `e_*` and `u₀(r) → 0` as `r → ∞` (Eq. (846)). -/
theorem tendsto_densitySteady_atTop_exp_energy {rH ℓ eStar : ℝ} {u₀ : ℝ → ℝ}
    (hu_neg : ∀ᶠ r : ℝ in atTop, u₀ r < 0)
    (hE : ∀ᶠ r : ℝ in atTop, specificEnergy rH ℓ r (u₀ r) = eStar)
    (hu_zero : Tendsto u₀ atTop (nhds 0)) :
    Tendsto (fun r : ℝ ↦ densitySteady r (u₀ r)) atTop (nhds (Real.exp eStar)) := by
  have hlog_lim : Tendsto (fun r : ℝ ↦ logDensitySteady r (u₀ r)) atTop (nhds eStar) := by
    have h1 : Tendsto (fun r : ℝ ↦ (u₀ r ^ 2 + ℓ ^ 2 / r ^ 2) / 2 - 2 / (r - rH))
        atTop (nhds 0) := by
      have hu2 : Tendsto (fun r : ℝ ↦ u₀ r ^ 2) atTop (nhds 0) := by
        simpa using hu_zero.pow 2
      have hℓ2 : Tendsto (fun r : ℝ ↦ ℓ ^ 2 / r ^ 2) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
      have hpot : Tendsto (fun r : ℝ ↦ 2 / (r - rH)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (-rH) tendsto_id)
      simpa using ((hu2.add hℓ2).div_const 2).sub hpot
    have h2 : Tendsto (fun r : ℝ ↦ eStar - ((u₀ r ^ 2 + ℓ ^ 2 / r ^ 2) / 2 - 2 / (r - rH)))
        atTop (nhds eStar) := by
      have hsub := (tendsto_const_nhds (x := eStar)).sub h1
      rwa [sub_zero] at hsub
    refine h2.congr' ?_
    filter_upwards [hu_neg, hE] with r hurneg hrE
    rw [logDensitySteady_def, ← hrE, specificEnergy_def, abs_of_neg hurneg]
    have hmul : -r * u₀ r = r * -u₀ r := by ring
    rw [hmul]
    ring
  refine ((Real.continuous_exp.tendsto eStar).comp hlog_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hu_neg] with r hr hurneg
  exact exp_logDensitySteady hr hurneg

/-- Determination of the outer integration constant `c₁⁺ = -2 ℓ ρ_∞` from `ℓ₁⁺(∞) = 0`,
yielding `ℓ₁⁺(r) = 2 ℓ (ρ₀⁺(r) - ρ_∞)` (Eq. (418)). -/
theorem first_order_outer_angMom_farField {ℓ c₁ ρInf : ℝ} {u₀ ℓ₁ : ℝ → ℝ}
    (hℓ₁ : ∀ᶠ r : ℝ in atTop, ℓ₁ r = 2 * ℓ * densitySteady r (u₀ r) + c₁)
    (hρ : Tendsto (fun r : ℝ ↦ densitySteady r (u₀ r)) atTop (nhds ρInf))
    (hℓ₁_lim : Tendsto ℓ₁ atTop (nhds 0)) :
    c₁ = -(2 * ℓ * ρInf) ∧
      ∀ r : ℝ, ℓ₁ r = 2 * ℓ * densitySteady r (u₀ r) + c₁ →
        ℓ₁ r = 2 * ℓ * (densitySteady r (u₀ r) - ρInf) := by
  have hlim2 : Tendsto (fun r : ℝ ↦ 2 * ℓ * densitySteady r (u₀ r) + c₁)
      atTop (nhds (2 * ℓ * ρInf + c₁)) :=
    (tendsto_const_nhds.mul hρ).add tendsto_const_nhds
  have hlim_eq : 0 = 2 * ℓ * ρInf + c₁ :=
    tendsto_nhds_unique hℓ₁_lim (hlim2.congr' (hℓ₁.mono fun _ h ↦ h.symm))
  have hc₁ : c₁ = -(2 * ℓ * ρInf) := by linarith
  refine ⟨hc₁, fun r hr ↦ ?_⟩
  rw [hr, hc₁]
  ring

/-- Sonic point regularity formula for the first-order outer velocity `u₁(r_*)` (Eq. (849)):
at a sonic point `r_* ≠ 0` with `u₀(r_*) = -1` and `u₀'(r_*) ≠ 0`, the `(u₀ - 1/u₀) u₁'` term in
Eq. (830) vanishes, uniquely determining `u₁(r_*)`. -/
theorem sonicPoint_first_order_velocity {ℓ rStar u₀' u₀'' u₁' : ℝ} {u₀ u₁ ℓ₁ : ℝ → ℝ}
    (hr : rStar ≠ 0) (hu₀ : u₀ rStar = -1) (hdu₀ : u₀' ≠ 0)
    (hMom1 : (1 + 1 / u₀ rStar ^ 2) * u₀' * u₁ rStar + (u₀ rStar - 1 / u₀ rStar) * u₁' -
      2 * ℓ / rStar ^ 3 * ℓ₁ rStar =
      2 * u₀'' - 2 * u₀' ^ 2 / u₀ rStar - 2 * u₀ rStar / rStar ^ 2) :
    u₁ rStar = (u₀'' + u₀' ^ 2 + 1 / rStar ^ 2 + (ℓ / rStar ^ 3) * ℓ₁ rStar) / u₀' := by
  rw [hu₀] at hMom1
  field_simp [hr, hdu₀] at hMom1 ⊢
  linarith

/-- Finite-viscosity steady shock breakdown equivalence (Eqs. (744)–(745)):
for `ε > 0`, `u₀⁻ < 0`, and `u₁⁻ ≥ 0`, the first-order corrected downstream velocity
`u⁻ = u₀⁻ + ε u₁⁻` remains negative (no breakdown) if and only if `|u₁⁻ / u₀⁻| < ε⁻¹`, and
breaks down (`0 ≤ u₀⁻ + ε u₁⁻`) if and only if `ε⁻¹ ≤ |u₁⁻ / u₀⁻|`. -/
theorem steady_velocity_breakdown_iff {eps u₀ u₁ : ℝ} (heps : 0 < eps) (hu₀ : u₀ < 0)
    (hu₁ : 0 ≤ u₁) :
    (u₀ + eps * u₁ < 0 ↔ |u₁ / u₀| < eps⁻¹) ∧
      (0 ≤ u₀ + eps * u₁ ↔ eps⁻¹ ≤ |u₁ / u₀|) := by
  have habs : |u₁ / u₀| = u₁ / (-u₀) := by
    rw [abs_of_nonpos (div_nonpos_of_nonneg_of_nonpos hu₁ hu₀.le), div_neg]
  have hneg_u₀ : 0 < -u₀ := neg_pos.mpr hu₀
  rw [habs, div_lt_iff₀ hneg_u₀, le_div_iff₀ hneg_u₀, inv_mul_eq_div, div_le_iff₀ heps,
    lt_div_iff₀ heps]
  constructor <;> constructor <;> intro h <;> linarith

end Papers.arxiv_2112_01665
