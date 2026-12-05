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
public import Papers.arxiv_2112_01665.SonicRegimes
public import Papers.arxiv_2112_01665.SteadyInner
public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-Order Inner Shock Layer, Wronskian, and Angular Momentum (`arXiv:2112.01665v1`)

This module formalizes Section 3.1.3–3.1.4 and Appendix A.3 of Hester, Vasil, and Wechselberger
(`arXiv:2112.01665v1`) under standard Lean axioms:

1. **First-order inner radial velocity operator and Sturm–Liouville form**
   (`black-hole-paper.tex` Appendix A.3, Eqs. (855), (936)): the linear differential operator
   `L[v] = v'' - (1/2)(u₀ - u₀⁻¹ + 4 u₀'/u₀) v' + cosh a (u₀'/u₀) v` and its self-adjoint
   reweighting `L†[v] = (v'/(u₀' u₀))' + (cosh a / u₀^2) v = L[v] / (u₀' u₀)`.
2. **Kernel basis `u_{1,1}`, `u_{1,2}` and exact Wronskian** (Eqs. (867)–(895)): verification
   that `u_{1,1}(x) = u₀'(x)` and `u_{1,2}(x) = u₀(x) + x u₀'(x) + (cosh a)⁻¹` span the kernel of
   `L` with Wronskian `W(x) = sinh a * tanh a * u₀'(x) * u₀(x) > 0` for `a > 0`.
3. **Variation of parameters and inhomogeneous particular solution** (Eqs. (900)–(925)):
   exact differentiation of `c₁(x)` (involving `Re Li₂(-exp(-2 a - x sinh a))`) and `c₂(x)` to
   `c₁'(x) = -u_{1,2}(x) / W(x)` and `c₂'(x) = u_{1,1}(x) / W(x)`, yielding `L[u_{1,i}] = 1`
   and the general solution `u₁ = g(r_s) u_{1,i} + b₁ u_{1,1} + b₂ u_{1,2}` (Eqs. (424), (925)).
4. **Asymptotic matching linear system and first-order inner angular momentum** (Section 3.1.4,
   Eq. (436); Appendix A.3, Eqs. (950)–(992)): unique solution of the `2 × 2` matching system
   for `(x₀, b₂)`, exact verification that `ℓ₁(x)` solves the corrected `r_s`-scaled inner
   angular momentum ODE, and evaluation of the shock jump `ℓ₁(+∞) - ℓ₁(-∞) = 2 ℓ (ρ₀⁺ - ρ₀⁻)`.

## Main declarations

* `Papers.arxiv_2112_01665.innerOp`, `Papers.arxiv_2112_01665.innerAdjointOp`,
  `Papers.arxiv_2112_01665.innerAdjointOp_eq_div`: first-order inner operator and Sturm–Liouville
  reweighting identity (Eqs. (855), (936)).
* `Papers.arxiv_2112_01665.innerKerOne`, `Papers.arxiv_2112_01665.innerKerTwo`,
  `Papers.arxiv_2112_01665.innerOp_innerKerOne`, `Papers.arxiv_2112_01665.innerOp_innerKerTwo`,
  `Papers.arxiv_2112_01665.innerKerWronskian_eq`: kernel basis and Wronskian (Eqs. (867)–(895)).
* `Papers.arxiv_2112_01665.varParamC1`, `Papers.arxiv_2112_01665.varParamC2`,
  `Papers.arxiv_2112_01665.innerPartSol`, `Papers.arxiv_2112_01665.innerOp_innerPartSol`,
  `Papers.arxiv_2112_01665.innerOp_general_sol`: variation of parameters and general solution
  (Eqs. (900)–(925)).
* `Papers.arxiv_2112_01665.inner_matching_linear_system`: matching system for `(x₀, b₂)`
  (Eqs. (964)–(977)).
* `Papers.arxiv_2112_01665.innerAngMomFirstOrder`,
  `Papers.arxiv_2112_01665.innerAngMomFirstOrder_ode`,
  `Papers.arxiv_2112_01665.innerAngMomFirstOrder_jump_eq_density_jump`: corrected first-order
  inner angular momentum profile, ODE verification, and shock jump (Eqs. (436), (983)–(992)).

## Source correspondence

- Compiled source: `black-hole-paper.tex` (v1),
  Section 3.1.3–3.1.4 (L415–L439) and `\label{sec:steady-asymptotics}` Appendix A.3 (L852–L993).

## Formalization Notes

- In L436, L983, and L989, the first-order inner angular momentum ODE and closed-form profile
  write `2 ℓ / r_h` and `ℓ / r_h` instead of `2 ℓ / r_s` and `ℓ / r_s`; inner rescaling
  `r = r_s + ε x` of Eq. (839) at the shock radius `r_s` produces `1 / r_s`, which is required
  for the shock jump `ℓ₁(+∞) - ℓ₁(-∞) = 2 ℓ (ρ₀⁺(r_s) - ρ₀⁻(r_s))` in Eq. (992).
- In L944, the outer-limit expansion writes `+ b₁ u_{1,2}(x₀)` instead of `+ b₂ u_{1,2}(x₀)`
  (cf. L925 and L956).
- In L960, the right-hand matching expansion writes `u_{1,i}(X, 0) - x₀ u_{1,i}'(-X)` instead of
  `u_{1,i}(X, 0) - x₀ u_{1,i}'(X)` (cf. L966).
-/

public section

namespace Papers.arxiv_2112_01665

open Real Filter Complex

/-! ### Private Helpers -/

private lemma cosh_ne_zero (x : ℝ) : Real.cosh x ≠ 0 :=
  (Real.cosh_pos x).ne'

private lemma shockProfileU0_ne_zero (a x₀ x : ℝ) : shockProfileU0 a x₀ x ≠ 0 :=
  (shockProfileU0_neg a x₀ x).ne

private lemma shockProfileU0Deriv_ne_zero {a : ℝ} (ha : a ≠ 0) (x₀ x : ℝ) :
    shockProfileU0Deriv a x₀ x ≠ 0 := by
  have hs : Real.sinh a ≠ 0 := Real.sinh_ne_zero.mpr ha
  rw [shockProfileU0Deriv_def]
  exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hs) two_ne_zero))
    (pow_ne_zero 2 (cosh_ne_zero _))

private lemma hasDerivAt_shockProfileU0SecondDeriv (a x₀ x : ℝ) :
    HasDerivAt (shockProfileU0SecondDeriv a x₀)
      (shockProfileU0Deriv a x₀ x ^ 2 +
        (shockProfileU0 a x₀ x + Real.cosh a) * shockProfileU0SecondDeriv a x₀ x) x := by
  have hd : HasDerivAt (fun ξ : ℝ ↦ (shockProfileU0 a x₀ ξ + Real.cosh a) *
      shockProfileU0Deriv a x₀ ξ)
      (shockProfileU0Deriv a x₀ x * shockProfileU0Deriv a x₀ x +
        (shockProfileU0 a x₀ x + Real.cosh a) * shockProfileU0SecondDeriv a x₀ x) x := by
    have h1 := ((hasDerivAt_shockProfileU0 a x₀ x).congr_deriv
      (shockProfileU0Deriv_def a x₀ x).symm).add_const (Real.cosh a)
    exact h1.mul (hasDerivAt_shockProfileU0Deriv a x₀ x)
  have hfn : (fun ξ : ℝ ↦ (shockProfileU0 a x₀ ξ + Real.cosh a) *
      shockProfileU0Deriv a x₀ ξ) = shockProfileU0SecondDeriv a x₀ :=
    funext fun ξ ↦ (shockProfileU0_second_deriv_eq a x₀ ξ).symm
  rw [hfn] at hd
  exact hd.congr_deriv (by ring)

private lemma tendsto_linear_zero_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ c * x) atTop atTop :=
  tendsto_id.const_mul_atTop hc

private lemma tendsto_linear_zero_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ c * x) atBot atBot := by
  have h1 : Tendsto (fun x : ℝ ↦ -(c * x)) atBot atTop := by
    have h2 : Tendsto (fun x : ℝ ↦ c * (-x)) atBot atTop :=
      tendsto_neg_atBot_atTop.const_mul_atTop hc
    exact h2.congr fun x ↦ by ring
  exact (tendsto_neg_atTop_atBot.comp h1).congr fun x ↦ neg_neg _

private lemma tendsto_inv_cosh_sq_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ 1 / Real.cosh (c * x) ^ 2) atTop (nhds 0) := by
  have hcosh : Tendsto (fun x : ℝ ↦ Real.cosh (c * x)) atTop atTop :=
    Real.tendsto_cosh_atTop.comp (tendsto_linear_zero_atTop hc)
  have hsq : Tendsto (fun x : ℝ ↦ Real.cosh (c * x) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hcosh
  exact tendsto_const_nhds.div_atTop hsq

private lemma tendsto_inv_cosh_sq_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ 1 / Real.cosh (c * x) ^ 2) atBot (nhds 0) := by
  have hcosh : Tendsto (fun x : ℝ ↦ Real.cosh (c * x)) atBot atTop :=
    Real.tendsto_cosh_atBot.comp (tendsto_linear_zero_atBot hc)
  have hsq : Tendsto (fun x : ℝ ↦ Real.cosh (c * x) ^ 2) atBot atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hcosh
  exact tendsto_const_nhds.div_atTop hsq

/-! ### First-Order Inner Operator and Sturm–Liouville Reweighting (Eqs. (855), (936)) -/

/-- First-order inner linear differential operator `L[v]` evaluated at `(v, v', v'')` and
stretched coordinate `x` (Eq. (855)):
`L[v](x) = v'' - (1/2) (u₀(x) - u₀(x)⁻¹ + 4 u₀'(x)/u₀(x)) v' + cosh a * (u₀'(x)/u₀(x)) v`. -/
noncomputable def innerOp (a v v' v'' x : ℝ) : ℝ :=
  let u0 := shockProfileU0 a 0 x
  let du0 := shockProfileU0Deriv a 0 x
  v'' - (1 / 2 : ℝ) * (u0 - u0⁻¹ + 4 * du0 / u0) * v' + Real.cosh a * (du0 / u0) * v

theorem innerOp_def (a v v' v'' x : ℝ) :
    innerOp a v v' v'' x =
      v'' - (1 / 2 : ℝ) * (shockProfileU0 a 0 x - (shockProfileU0 a 0 x)⁻¹ +
        4 * shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) * v' +
      Real.cosh a * (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) * v := by rfl

@[simp]
theorem innerOp_apply (a v v' v'' x : ℝ) :
    innerOp a v v' v'' x =
      v'' - (1 / 2 : ℝ) * (shockProfileU0 a 0 x - (shockProfileU0 a 0 x)⁻¹ +
        4 * shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) * v' +
      Real.cosh a * (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) * v := by rfl

/-- Self-adjoint Sturm–Liouville operator `L†[v] = (v' / (u₀' u₀))' + (cosh a / u₀^2) v`
evaluated at `w' = (v' / (u₀' u₀))'` and `v` (Eq. (936)). -/
noncomputable def innerAdjointOp (a w' v x : ℝ) : ℝ :=
  w' + (Real.cosh a / shockProfileU0 a 0 x ^ 2) * v

theorem innerAdjointOp_def (a w' v x : ℝ) :
    innerAdjointOp a w' v x = w' + (Real.cosh a / shockProfileU0 a 0 x ^ 2) * v := by rfl

@[simp]
theorem innerAdjointOp_apply (a w' v x : ℝ) :
    innerAdjointOp a w' v x = w' + (Real.cosh a / shockProfileU0 a 0 x ^ 2) * v := by rfl

/-- Pointwise differentiation of the Sturm–Liouville quasi-derivative `v'(x) / (u₀'(x) u₀(x))`
and equivalence `L†[v](x) = L[v](x) / (u₀'(x) u₀(x))` for `a ≠ 0` (Eq. (936)). -/
theorem innerAdjointOp_eq_div {a x : ℝ} (ha : a ≠ 0) {v v' v'' : ℝ → ℝ}
    (hv' : HasDerivAt v' (v'' x) x) :
    let w' := (v'' x - (1 / 2 : ℝ) * (shockProfileU0 a 0 x - (shockProfileU0 a 0 x)⁻¹ +
      4 * shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) * v' x) /
      (shockProfileU0Deriv a 0 x * shockProfileU0 a 0 x)
    HasDerivAt (fun ξ ↦ v' ξ / (shockProfileU0Deriv a 0 ξ * shockProfileU0 a 0 ξ)) w' x ∧
      innerAdjointOp a w' (v x) x =
        innerOp a (v x) (v' x) (v'' x) x / (shockProfileU0Deriv a 0 x * shockProfileU0 a 0 x) := by
  intro w'
  set u0 := shockProfileU0 a 0 x
  set du0 := shockProfileU0Deriv a 0 x
  set ddu0 := shockProfileU0SecondDeriv a 0 x
  have hu0 : u0 ≠ 0 := shockProfileU0_ne_zero a 0 x
  have hdu0 : du0 ≠ 0 := shockProfileU0Deriv_ne_zero ha 0 x
  have hprod_ne : du0 * u0 ≠ 0 := mul_ne_zero hdu0 hu0
  have hdu0_deriv : HasDerivAt (shockProfileU0 a 0) du0 x :=
    (hasDerivAt_shockProfileU0 a 0 x).congr_deriv (shockProfileU0Deriv_def a 0 x).symm
  have hden : HasDerivAt (fun ξ ↦ shockProfileU0Deriv a 0 ξ * shockProfileU0 a 0 ξ)
      (ddu0 * u0 + du0 * du0) x :=
    (hasDerivAt_shockProfileU0Deriv a 0 x).mul hdu0_deriv
  have hdiv := hv'.div hden hprod_ne
  have hode0 : (u0 - 1 / u0) * du0 - 2 * (ddu0 - du0 ^ 2 / u0) = 0 :=
    shockProfileU0_zeroth_inner_ode a 0 x
  have hode0_mul : (u0 ^ 2 - 1) * du0 - 2 * (ddu0 * u0 - du0 ^ 2) = 0 := by
    have h : u0 * ((u0 - 1 / u0) * du0 - 2 * (ddu0 - du0 ^ 2 / u0)) = 0 := by
      rw [hode0, mul_zero]
    calc (u0 ^ 2 - 1) * du0 - 2 * (ddu0 * u0 - du0 ^ 2)
      _ = u0 * ((u0 - 1 / u0) * du0 - 2 * (ddu0 - du0 ^ 2 / u0)) := by field_simp [hu0]
      _ = 0 := h
  have hw'_eq : (v'' x * (du0 * u0) - v' x * (ddu0 * u0 + du0 * du0)) / (du0 * u0) ^ 2 = w' := by
    dsimp only [w']
    change (v'' x * (du0 * u0) - v' x * (ddu0 * u0 + du0 * du0)) / (du0 * u0) ^ 2 =
      (v'' x - (1 / 2 : ℝ) * (u0 - u0⁻¹ + 4 * du0 / u0) * v' x) / (du0 * u0)
    rw [div_eq_div_iff (pow_ne_zero 2 hprod_ne) hprod_ne]
    have halg : (v'' x - (1 / 2 : ℝ) * (u0 - u0⁻¹ + 4 * du0 / u0) * v' x) * (du0 * u0) =
        v'' x * (du0 * u0) - (1 / 2 : ℝ) * ((u0 ^ 2 - 1 + 4 * du0) * du0) * v' x := by
      field_simp [hu0]
    calc (v'' x * (du0 * u0) - v' x * (ddu0 * u0 + du0 * du0)) * (du0 * u0)
      _ = (v'' x * (du0 * u0) - (1 / 2 : ℝ) * ((u0 ^ 2 - 1 + 4 * du0) * du0) * v' x) *
            (du0 * u0) := by
          linear_combination (1 / 2 : ℝ) * v' x * (du0 * u0) * hode0_mul
      _ = ((v'' x - (1 / 2 : ℝ) * (u0 - u0⁻¹ + 4 * du0 / u0) * v' x) * (du0 * u0)) *
            (du0 * u0) := by rw [← halg]
      _ = (v'' x - (1 / 2 : ℝ) * (u0 - u0⁻¹ + 4 * du0 / u0) * v' x) * (du0 * u0) ^ 2 := by ring
  refine ⟨hdiv.congr_deriv hw'_eq, ?_⟩
  rw [innerAdjointOp_def, innerOp_def]
  dsimp only [w']
  change (v'' x - (1 / 2 : ℝ) * (u0 - u0⁻¹ + 4 * du0 / u0) * v' x) / (du0 * u0) +
      (Real.cosh a / u0 ^ 2) * v x =
    (v'' x - (1 / 2 : ℝ) * (u0 - u0⁻¹ + 4 * du0 / u0) * v' x +
      Real.cosh a * (du0 / u0) * v x) / (du0 * u0)
  field_simp [hu0, hdu0]

/-! ### Kernel Basis `u_{1,1}`, `u_{1,2}` and Exact Wronskian (Eqs. (867)–(895)) -/

/-- First kernel basis element `u_{1,1}(x) = u₀'(x)` of `L` (Eqs. (868), (889)). -/
noncomputable def innerKerOne (a x : ℝ) : ℝ :=
  shockProfileU0Deriv a 0 x

theorem innerKerOne_def (a x : ℝ) :
    innerKerOne a x = shockProfileU0Deriv a 0 x := by rfl

@[simp]
theorem innerKerOne_apply (a x : ℝ) :
    innerKerOne a x = shockProfileU0Deriv a 0 x := by rfl

/-- Second kernel basis element `u_{1,2}(x) = u₀(x) + x u₀'(x) + (cosh a)⁻¹` of `L`
(Eqs. (883), (890)). -/
noncomputable def innerKerTwo (a x : ℝ) : ℝ :=
  shockProfileU0 a 0 x + x * shockProfileU0Deriv a 0 x + (Real.cosh a)⁻¹

theorem innerKerTwo_def (a x : ℝ) :
    innerKerTwo a x =
      shockProfileU0 a 0 x + x * shockProfileU0Deriv a 0 x + (Real.cosh a)⁻¹ := by rfl

@[simp]
theorem innerKerTwo_apply (a x : ℝ) :
    innerKerTwo a x =
      shockProfileU0 a 0 x + x * shockProfileU0Deriv a 0 x + (Real.cosh a)⁻¹ := by rfl

/-- Explicit hyperbolic expansion of `u_{1,2}(x)` (Eqs. (884)–(885)). -/
theorem innerKerTwo_eq (a x : ℝ) :
    innerKerTwo a x =
      -Real.sinh a * Real.tanh ((Real.sinh a / 2) * x) -
        (1 / 2 : ℝ) * x * Real.sinh a ^ 2 / Real.cosh ((Real.sinh a / 2) * x) ^ 2 -
        Real.cosh a + (Real.cosh a)⁻¹ := by
  rw [innerKerTwo_def, shockProfileU0_centered, shockProfileU0Deriv_def, sub_zero]
  ring

/-- Derivatives of `innerKerOne` and verification that `L[u_{1,1}] = 0` (Eq. (867)). -/
theorem innerOp_innerKerOne (a x : ℝ) :
    let u11' := shockProfileU0SecondDeriv a 0 x
    let u11'' := shockProfileU0Deriv a 0 x ^ 2 +
      (shockProfileU0 a 0 x + Real.cosh a) * shockProfileU0SecondDeriv a 0 x
    HasDerivAt (innerKerOne a) u11' x ∧
      HasDerivAt (fun ξ ↦ shockProfileU0SecondDeriv a 0 ξ) u11'' x ∧
      innerOp a (innerKerOne a x) u11' u11'' x = 0 := by
  refine ⟨hasDerivAt_shockProfileU0Deriv a 0 x, hasDerivAt_shockProfileU0SecondDeriv a 0 x, ?_⟩
  rw [innerOp_def, innerKerOne_def]
  set u0 := shockProfileU0 a 0 x
  set du0 := shockProfileU0Deriv a 0 x
  set ddu0 := shockProfileU0SecondDeriv a 0 x
  have hu0 : u0 ≠ 0 := shockProfileU0_ne_zero a 0 x
  have hric : 2 * du0 = u0 ^ 2 + 2 * Real.cosh a * u0 + 1 := by
    have h := shockProfileU0_riccati a 0 x
    linarith
  have hddu0 : ddu0 = (u0 + Real.cosh a) * du0 := shockProfileU0_second_deriv_eq a 0 x
  field_simp [hu0]
  rw [hddu0]
  have h1 : 2 * du0 ^ 2 = du0 * (u0 ^ 2 + 2 * Real.cosh a * u0 + 1) := by
    calc 2 * du0 ^ 2 = du0 * (2 * du0) := by ring
      _ = du0 * (u0 ^ 2 + 2 * Real.cosh a * u0 + 1) := by rw [hric]
  linear_combination -(u0 + Real.cosh a) * h1

/-- Derivatives of `innerKerTwo` and verification that `L[u_{1,2}] = 0` (Eq. (890)). -/
theorem innerOp_innerKerTwo (a x : ℝ) :
    let u12' := 2 * shockProfileU0Deriv a 0 x + x * shockProfileU0SecondDeriv a 0 x
    let u12'' := 3 * shockProfileU0SecondDeriv a 0 x +
      x * (shockProfileU0Deriv a 0 x ^ 2 +
        (shockProfileU0 a 0 x + Real.cosh a) * shockProfileU0SecondDeriv a 0 x)
    HasDerivAt (innerKerTwo a) u12' x ∧
      HasDerivAt (fun ξ ↦ 2 * shockProfileU0Deriv a 0 ξ +
        ξ * shockProfileU0SecondDeriv a 0 ξ) u12'' x ∧
      innerOp a (innerKerTwo a x) u12' u12'' x = 0 := by
  set u0 := shockProfileU0 a 0 x
  set du0 := shockProfileU0Deriv a 0 x
  set ddu0 := shockProfileU0SecondDeriv a 0 x
  have hd_u0 : HasDerivAt (shockProfileU0 a 0) du0 x :=
    (hasDerivAt_shockProfileU0 a 0 x).congr_deriv (shockProfileU0Deriv_def a 0 x).symm
  have hd1 : HasDerivAt (innerKerTwo a) (2 * du0 + x * ddu0) x := by
    have h0 := (hd_u0.add ((hasDerivAt_id x).mul (hasDerivAt_shockProfileU0Deriv a 0 x))).add_const
      (Real.cosh a)⁻¹
    refine (h0.congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ ↦ ?_)
    exact (innerKerTwo_def a ξ).symm
  have hd2 : HasDerivAt (fun ξ ↦ 2 * shockProfileU0Deriv a 0 ξ +
      ξ * shockProfileU0SecondDeriv a 0 ξ)
      (3 * ddu0 + x * (du0 ^ 2 + (u0 + Real.cosh a) * ddu0)) x := by
    have h0 := ((hasDerivAt_shockProfileU0Deriv a 0 x).const_mul 2).add
      ((hasDerivAt_id x).mul (hasDerivAt_shockProfileU0SecondDeriv a 0 x))
    exact h0.congr_deriv (by simp only [id_eq]; ring)
  refine ⟨hd1, hd2, ?_⟩
  have hk1 := (innerOp_innerKerOne a x).2.2
  rw [innerOp_def, innerKerOne_def] at hk1
  rw [innerOp_def, innerKerTwo_def]
  have hsub : (3 * shockProfileU0SecondDeriv a 0 x +
        x * (shockProfileU0Deriv a 0 x ^ 2 +
          (shockProfileU0 a 0 x + Real.cosh a) * shockProfileU0SecondDeriv a 0 x) -
      (1 / 2 : ℝ) * (shockProfileU0 a 0 x - (shockProfileU0 a 0 x)⁻¹ +
        4 * shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) *
        (2 * shockProfileU0Deriv a 0 x + x * shockProfileU0SecondDeriv a 0 x) +
      Real.cosh a * (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) *
        (shockProfileU0 a 0 x + x * shockProfileU0Deriv a 0 x + (Real.cosh a)⁻¹)) -
      x * (shockProfileU0Deriv a 0 x ^ 2 +
          (shockProfileU0 a 0 x + Real.cosh a) * shockProfileU0SecondDeriv a 0 x -
        (1 / 2 : ℝ) * (shockProfileU0 a 0 x - (shockProfileU0 a 0 x)⁻¹ +
          4 * shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) * shockProfileU0SecondDeriv a 0 x +
        Real.cosh a * (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) *
          shockProfileU0Deriv a 0 x) = 0 := by
    have hcancel : (3 * ddu0 + x * (du0 ^ 2 + (u0 + Real.cosh a) * ddu0) -
          (1 / 2 : ℝ) * (u0 - u0⁻¹ + 4 * du0 / u0) * (2 * du0 + x * ddu0) +
          Real.cosh a * (du0 / u0) * (u0 + x * du0 + (Real.cosh a)⁻¹)) -
        x * (du0 ^ 2 + (u0 + Real.cosh a) * ddu0 -
          (1 / 2 : ℝ) * (u0 - u0⁻¹ + 4 * du0 / u0) * ddu0 +
          Real.cosh a * (du0 / u0) * du0) =
        3 * ddu0 - (1 / 2 : ℝ) * (u0 - u0⁻¹ + 4 * du0 / u0) * (2 * du0) +
          Real.cosh a * (du0 / u0) * (u0 + (Real.cosh a)⁻¹) := by ring
    rw [hcancel]
    have hu0 : u0 ≠ 0 := shockProfileU0_ne_zero a 0 x
    have hca : Real.cosh a ≠ 0 := cosh_ne_zero a
    have hric : 2 * du0 = u0 ^ 2 + 2 * Real.cosh a * u0 + 1 := by
      have h := shockProfileU0_riccati a 0 x
      linarith
    have hddu0 : ddu0 = (u0 + Real.cosh a) * du0 := shockProfileU0_second_deriv_eq a 0 x
    field_simp [hu0, hca]
    rw [hddu0]
    linear_combination -2 * du0 * hric
  linear_combination hsub + x * hk1

/-- Exact scalar Wronskian `W = u_{1,1} u_{1,2}' - u_{1,1}' u_{1,2}` of the kernel basis
(Eq. (894)): `W(x) = sinh a * tanh a * u₀'(x) * u₀(x)`. -/
theorem innerKerWronskian_eq (a x : ℝ) :
    TauCeti.scalarWronskian (innerKerOne a) (deriv (innerKerOne a))
      (innerKerTwo a) (deriv (innerKerTwo a)) x =
      Real.sinh a * Real.tanh a * shockProfileU0Deriv a 0 x * shockProfileU0 a 0 x := by
  rw [TauCeti.scalarWronskian_apply,
    (innerOp_innerKerOne a x).1.deriv, (innerOp_innerKerTwo a x).1.deriv,
    innerKerOne_def, innerKerTwo_def]
  set u0 := shockProfileU0 a 0 x
  set du0 := shockProfileU0Deriv a 0 x
  set ddu0 := shockProfileU0SecondDeriv a 0 x
  have hca : Real.cosh a ≠ 0 := cosh_ne_zero a
  have hric : 2 * du0 = u0 ^ 2 + 2 * Real.cosh a * u0 + 1 := by
    have h := shockProfileU0_riccati a 0 x
    linarith
  have hddu0 : ddu0 = (u0 + Real.cosh a) * du0 := shockProfileU0_second_deriv_eq a 0 x
  have hhyp : Real.cosh a ^ 2 - Real.sinh a ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq a
  rw [Real.tanh_eq_sinh_div_cosh, hddu0]
  field_simp [hca]
  have h1 : 2 * du0 ^ 2 = du0 * (u0 ^ 2 + 2 * Real.cosh a * u0 + 1) := by
    calc 2 * du0 ^ 2 = du0 * (2 * du0) := by ring
      _ = du0 * (u0 ^ 2 + 2 * Real.cosh a * u0 + 1) := by rw [hric]
  linear_combination Real.cosh a * h1 + du0 * u0 * hhyp

/-- Positivity and nonvanishing of the kernel Wronskian `W(x) > 0` for `a > 0`. -/
theorem innerKerWronskian_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 < Real.sinh a * Real.tanh a * shockProfileU0Deriv a 0 x * shockProfileU0 a 0 x := by
  have hs : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have ht : 0 < Real.tanh a := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hs (Real.cosh_pos a)
  have hdu0 : shockProfileU0Deriv a 0 x < 0 := shockProfileU0Deriv_neg ha 0 x
  have hu0 : shockProfileU0 a 0 x < 0 := shockProfileU0_neg a 0 x
  have hprod : 0 < shockProfileU0Deriv a 0 x * shockProfileU0 a 0 x :=
    mul_pos_of_neg_of_neg hdu0 hu0
  have hst : 0 < Real.sinh a * Real.tanh a := mul_pos hs ht
  nlinarith

/-! ### Variation of Parameters and Inhomogeneous Particular Solution (Eqs. (900)–(925)) -/

/-- Second variation-of-parameters coefficient `c₂(x)` (Eq. (920)):
`c₂(x) = (1 / (sinh a * tanh a)) (2 log cosh((sinh a / 2) x + a) - x cosh a)`. -/
noncomputable def varParamC2 (a x : ℝ) : ℝ :=
  (1 / (Real.sinh a * Real.tanh a)) *
    (2 * Real.log (Real.cosh ((Real.sinh a / 2) * x + a)) - x * Real.cosh a)

theorem varParamC2_def (a x : ℝ) :
    varParamC2 a x = (1 / (Real.sinh a * Real.tanh a)) *
      (2 * Real.log (Real.cosh ((Real.sinh a / 2) * x + a)) - x * Real.cosh a) := by rfl

@[simp]
theorem varParamC2_apply (a x : ℝ) :
    varParamC2 a x = (1 / (Real.sinh a * Real.tanh a)) *
      (2 * Real.log (Real.cosh ((Real.sinh a / 2) * x + a)) - x * Real.cosh a) := by rfl

/-- Differentiation of `c₂(x)` (Eq. (910)): `c₂'(x) = u_{1,1}(x) / W(x)` for `a ≠ 0`. -/
theorem hasDerivAt_varParamC2 {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (varParamC2 a)
      (innerKerOne a x /
        (Real.sinh a * Real.tanh a * shockProfileU0Deriv a 0 x * shockProfileU0 a 0 x)) x := by
  have hs : Real.sinh a ≠ 0 := Real.sinh_ne_zero.mpr ha
  have ht : Real.tanh a ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero hs (cosh_ne_zero a)
  have hu0 : shockProfileU0 a 0 x ≠ 0 := shockProfileU0_ne_zero a 0 x
  have hdu0 : shockProfileU0Deriv a 0 x ≠ 0 := shockProfileU0Deriv_ne_zero ha 0 x
  have harg : HasDerivAt (fun ξ : ℝ ↦ (Real.sinh a / 2) * ξ + a) (Real.sinh a / 2) x := by
    have h0 := ((hasDerivAt_id x).const_mul (Real.sinh a / 2)).add_const a
    exact h0.congr_deriv (by simp)
  have hlog0 : HasDerivAt (fun ξ : ℝ ↦ Real.log (Real.cosh ((Real.sinh a / 2) * ξ + a)))
      (Real.tanh ((Real.sinh a / 2) * x + a) * (Real.sinh a / 2)) x :=
    ((Real.hasDerivAt_log_cosh ((Real.sinh a / 2) * x + a)).comp x harg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hlog := hlog0.const_mul 2
  have hlin : HasDerivAt (fun ξ : ℝ ↦ ξ * Real.cosh a) (Real.cosh a) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.cosh a)
  have htot := (hlog.sub hlin).const_mul (1 / (Real.sinh a * Real.tanh a))
  refine (htot.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
  · have hinv : (shockProfileU0 a 0 x)⁻¹ =
        -Real.cosh a + Real.sinh a * Real.tanh ((Real.sinh a / 2) * x + a) := by
      simpa using inv_shockProfileU0 a 0 x
    have hnum : 2 * (Real.tanh ((Real.sinh a / 2) * x + a) * (Real.sinh a / 2)) - Real.cosh a =
        (shockProfileU0 a 0 x)⁻¹ := by
      rw [hinv]; ring
    rw [hnum, innerKerOne_def]
    field_simp [hs, ht, hu0, hdu0]
  · exact (varParamC2_def a ξ).symm

/-- First variation-of-parameters coefficient `c₁(x)` involving the real part of the complex
dilogarithm `Li₂(-exp(-2 a - x sinh a))` (Eqs. (914)–(919)). -/
noncomputable def varParamC1 (a x : ℝ) : ℝ :=
  (1 / (Real.sinh a * Real.tanh a)) *
    (2 * x + (1 / 2 : ℝ) * Real.exp (-a) * x ^ 2 -
      2 * x * Real.log (Real.exp (-x * Real.sinh a - 2 * a) + 1) -
      4 * (Real.cosh a)⁻¹ * Real.log (Real.cosh ((Real.sinh a / 2) * x + a)) +
      (Real.sinh a)⁻¹ ^ 2 * (Real.cosh a)⁻¹ * Real.cosh (x * Real.sinh a) +
      2 * (Real.sinh a)⁻¹ *
        (TauCeti.Polylog.polylog 2 (-Real.exp (-2 * a - x * Real.sinh a) : ℂ)).re)

theorem varParamC1_def (a x : ℝ) :
    varParamC1 a x = (1 / (Real.sinh a * Real.tanh a)) *
      (2 * x + (1 / 2 : ℝ) * Real.exp (-a) * x ^ 2 -
        2 * x * Real.log (Real.exp (-x * Real.sinh a - 2 * a) + 1) -
        4 * (Real.cosh a)⁻¹ * Real.log (Real.cosh ((Real.sinh a / 2) * x + a)) +
        (Real.sinh a)⁻¹ ^ 2 * (Real.cosh a)⁻¹ * Real.cosh (x * Real.sinh a) +
        2 * (Real.sinh a)⁻¹ *
          (TauCeti.Polylog.polylog 2 (-Real.exp (-2 * a - x * Real.sinh a) : ℂ)).re) := by rfl

@[simp]
theorem varParamC1_apply (a x : ℝ) :
    varParamC1 a x = (1 / (Real.sinh a * Real.tanh a)) *
      (2 * x + (1 / 2 : ℝ) * Real.exp (-a) * x ^ 2 -
        2 * x * Real.log (Real.exp (-x * Real.sinh a - 2 * a) + 1) -
        4 * (Real.cosh a)⁻¹ * Real.log (Real.cosh ((Real.sinh a / 2) * x + a)) +
        (Real.sinh a)⁻¹ ^ 2 * (Real.cosh a)⁻¹ * Real.cosh (x * Real.sinh a) +
        2 * (Real.sinh a)⁻¹ *
          (TauCeti.Polylog.polylog 2 (-Real.exp (-2 * a - x * Real.sinh a) : ℂ)).re) := by rfl

private lemma varParamC1_deriv_algebra (a x : ℝ) :
    let s := Real.sinh a
    let c := Real.cosh a
    let E := Real.exp (-x * s - 2 * a)
    2 + Real.exp (-a) * x + 2 * x * s * E / (E + 1) -
      2 * s * c⁻¹ * Real.tanh ((s / 2) * x + a) + s⁻¹ * c⁻¹ * Real.sinh (x * s) =
    2 + x * Real.cosh ((s / 2) * x) / Real.cosh ((s / 2) * x + a) -
      2 * s * c⁻¹ * Real.tanh ((s / 2) * x + a) + s⁻¹ * c⁻¹ * Real.sinh (x * s) := by
  intro s c E
  set z := (s / 2) * x
  congr 1; congr 1
  have hcza : Real.cosh (z + a) ≠ 0 := cosh_ne_zero (z + a)
  have hE1 : E + 1 ≠ 0 := by positivity
  have hE_rel : E * Real.exp (z + a) = Real.exp (-(z + a)) := by
    dsimp only [E, z]
    rw [← Real.exp_add]
    congr 1; ring
  have hcosh_za : 2 * Real.cosh (z + a) = Real.exp (z + a) + Real.exp (-(z + a)) := by
    rw [Real.cosh_eq]; ring
  have hrat : E / (E + 1) = Real.exp (-(z + a)) / (2 * Real.cosh (z + a)) := by
    field_simp [hE1, hcza]
    linear_combination hE_rel + E * hcosh_za
  have hrat' : 2 * x * s * E / (E + 1) =
      2 * x * s * (Real.exp (-(z + a)) / (2 * Real.cosh (z + a))) := by
    rw [mul_div_assoc, hrat]
  rw [hrat', Real.cosh_eq (z + a), Real.cosh_eq z, Real.exp_add z a]
  have hexp_neg_za : Real.exp (-(z + a)) = Real.exp (-z) * Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_neg_za]
  have hden : Real.exp z * Real.exp a + Real.exp (-z) * Real.exp (-a) ≠ 0 := by positivity
  have hs_def : s = (Real.exp a - Real.exp (-a)) / 2 := Real.sinh_eq a
  have hexp_prod : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hs_def]
  field_simp [hden]
  linear_combination x * (Real.exp z + Real.exp (-z)) * hexp_prod

private lemma varParamC1_rhs_algebra {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    let s := Real.sinh a
    let c := Real.cosh a
    2 + x * Real.cosh ((s / 2) * x) / Real.cosh ((s / 2) * x + a) -
      2 * s * c⁻¹ * Real.tanh ((s / 2) * x + a) + s⁻¹ * c⁻¹ * Real.sinh (x * s) =
    -innerKerTwo a x / (shockProfileU0Deriv a 0 x * shockProfileU0 a 0 x) := by
  intro s c
  set z := (s / 2) * x
  have hs : s ≠ 0 := Real.sinh_ne_zero.mpr ha
  have hc : c ≠ 0 := cosh_ne_zero a
  have hcz : Real.cosh z ≠ 0 := cosh_ne_zero z
  have hcza : Real.cosh (z + a) ≠ 0 := cosh_ne_zero (z + a)
  rw [innerKerTwo_def, shockProfileU0_eq_neg_cosh_div_cosh, shockProfileU0Deriv_def, sub_zero]
  change 2 + x * Real.cosh z / Real.cosh (z + a) - 2 * s * c⁻¹ * Real.tanh (z + a) +
      s⁻¹ * c⁻¹ * Real.sinh (x * s) =
    -(-Real.cosh (z + a) / Real.cosh z + x * (-(s ^ 2 / 2) / Real.cosh z ^ 2) + c⁻¹) /
      ((-(s ^ 2 / 2) / Real.cosh z ^ 2) * (-Real.cosh (z + a) / Real.cosh z))
  have h2z : x * s = 2 * z := by dsimp only [z]; ring
  rw [h2z, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul, Real.cosh_add, Real.sinh_add]
  have hcza' : Real.cosh z * Real.cosh a + Real.sinh z * Real.sinh a ≠ 0 := by
    rwa [← Real.cosh_add]
  have hhyp_a : Real.cosh a ^ 2 - Real.sinh a ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq a
  have hhyp_z : Real.cosh z ^ 2 - Real.sinh z ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z
  dsimp only [s, c] at hs hc hhyp_a ⊢
  field_simp [hs, hc, hcz, hcza']
  linear_combination
    (2 * Real.sinh a ^ 2 * Real.cosh z - 2 * Real.cosh z ^ 3) * hhyp_a -
    2 * Real.sinh a ^ 2 * Real.cosh z * hhyp_z

/-- Differentiation of `c₁(x)` (Eq. (909)): `c₁'(x) = -u_{1,2}(x) / W(x)` for `a ≠ 0`,
exhibiting exact cancellation between `-2 log(exp(-x sinh a - 2 a) + 1)` and the derivative of
`2 (sinh a)⁻¹ Re Li₂(-exp(-2 a - x sinh a))`. -/
theorem hasDerivAt_varParamC1 {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (varParamC1 a)
      (-innerKerTwo a x /
        (Real.sinh a * Real.tanh a * shockProfileU0Deriv a 0 x * shockProfileU0 a 0 x)) x := by
  set s := Real.sinh a
  set c := Real.cosh a
  have hs : s ≠ 0 := Real.sinh_ne_zero.mpr ha
  have hc : c ≠ 0 := cosh_ne_zero a
  have ht : Real.tanh a ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_ne_zero hs hc
  have hu0 : shockProfileU0 a 0 x ≠ 0 := shockProfileU0_ne_zero a 0 x
  have hdu0 : shockProfileU0Deriv a 0 x ≠ 0 := shockProfileU0Deriv_ne_zero ha 0 x
  set E := Real.exp (-x * s - 2 * a)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE1_pos : 0 < E + 1 := by linarith
  have hE_deriv : HasDerivAt (fun ξ : ℝ ↦ Real.exp (-ξ * s - 2 * a)) (-s * E) x := by
    have hlin : HasDerivAt (fun ξ : ℝ ↦ -ξ * s - 2 * a) (-s) x := by
      have h0 := ((hasDerivAt_id x).neg.mul_const s).sub_const (2 * a)
      exact h0.congr_deriv (by simp)
    have hexp0 : HasDerivAt (fun ξ : ℝ ↦ Real.exp (-ξ * s - 2 * a))
        (Real.exp (-x * s - 2 * a) * (-s)) x :=
      ((Real.hasDerivAt_exp (-x * s - 2 * a)).comp x hlin).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact hexp0.congr_deriv (by dsimp only [E]; ring)
  have h1 : HasDerivAt (fun ξ : ℝ ↦ 2 * ξ + (1 / 2 : ℝ) * Real.exp (-a) * ξ ^ 2)
      (2 + Real.exp (-a) * x) x := by
    have ha1 := (hasDerivAt_id x).const_mul (2 : ℝ)
    have ha2 := ((hasDerivAt_pow 2 x).const_mul ((1 / 2 : ℝ) * Real.exp (-a)))
    exact (ha1.add ha2).congr_deriv (by simp; ring)
  have h2 : HasDerivAt (fun ξ : ℝ ↦ 2 * ξ * Real.log (Real.exp (-ξ * s - 2 * a) + 1))
      (2 * Real.log (E + 1) + 2 * x * (-s * E / (E + 1))) x := by
    have hlog := (hE_deriv.add_const (1 : ℝ)).log hE1_pos.ne'
    exact (((hasDerivAt_id x).const_mul (2 : ℝ)).mul hlog).congr_deriv (by simp [E])
  have h3 : HasDerivAt (fun ξ : ℝ ↦ 4 * c⁻¹ * Real.log (Real.cosh ((s / 2) * ξ + a)))
      (2 * s * c⁻¹ * Real.tanh ((s / 2) * x + a)) x := by
    have harg : HasDerivAt (fun ξ : ℝ ↦ (s / 2) * ξ + a) (s / 2) x :=
      (((hasDerivAt_id x).const_mul (s / 2)).add_const a).congr_deriv (by simp)
    have hlog0 : HasDerivAt (fun ξ : ℝ ↦ Real.log (Real.cosh ((s / 2) * ξ + a)))
        (Real.tanh ((s / 2) * x + a) * (s / 2)) x :=
      ((Real.hasDerivAt_log_cosh ((s / 2) * x + a)).comp x harg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact (hlog0.const_mul (4 * c⁻¹)).congr_deriv (by ring)
  have h4 : HasDerivAt (fun ξ : ℝ ↦ s⁻¹ ^ 2 * c⁻¹ * Real.cosh (ξ * s))
      (s⁻¹ * c⁻¹ * Real.sinh (x * s)) x := by
    have harg : HasDerivAt (fun ξ : ℝ ↦ ξ * s) s x := by simpa using (hasDerivAt_id x).mul_const s
    have hch0 : HasDerivAt (fun ξ : ℝ ↦ Real.cosh (ξ * s)) (Real.sinh (x * s) * s) x :=
      ((Real.hasDerivAt_cosh (x * s)).comp x harg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    refine (hch0.const_mul (s⁻¹ ^ 2 * c⁻¹)).congr_deriv ?_
    field_simp [hs, hc]
  have h5 : HasDerivAt (fun ξ : ℝ ↦ 2 * s⁻¹ *
      (TauCeti.Polylog.polylog 2 (-Real.exp (-2 * a - ξ * s) : ℂ)).re)
      (2 * Real.log (E + 1)) x := by
    have hz_deriv : HasDerivAt (fun ξ : ℝ ↦ (-Real.exp (-2 * a - ξ * s) : ℂ))
        ((s * E : ℝ) : ℂ) x := by
      have hc1 : HasDerivAt (fun ξ : ℝ ↦ ((Real.exp (-ξ * s - 2 * a) : ℝ) : ℂ))
          (Complex.ofRealCLM (-s * E)) x :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hE_deriv).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      refine (hc1.neg.congr_deriv (by simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      congr 3
      ring
    set z0 : ℂ := (-Real.exp (-2 * a - x * s) : ℂ)
    have hz0_ne : z0 ≠ 0 := by
      dsimp only [z0]
      exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    have h1z0 : 1 - z0 ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      dsimp only [z0]
      simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re]
      linarith [Real.exp_pos (-2 * a - x * s)]
    have hpoly : HasDerivAt (fun ξ : ℝ ↦
        TauCeti.Polylog.polylog 2 (-Real.exp (-2 * a - ξ * s) : ℂ))
        ((-Complex.log (1 - z0) / z0) * ((s * E : ℝ) : ℂ)) x :=
      (TauCeti.Polylog.hasDerivAt_polylog_two h1z0 hz0_ne).comp x hz_deriv
    have hre0 : HasDerivAt (fun ξ : ℝ ↦
        (TauCeti.Polylog.polylog 2 (-Real.exp (-2 * a - ξ * s) : ℂ)).re)
        (Complex.reCLM ((-Complex.log (1 - z0) / z0) * ((s * E : ℝ) : ℂ))) x :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hpoly).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hre := hre0.const_mul (2 * s⁻¹)
    refine hre.congr_deriv ?_
    have hz0_val : z0 = ((-E : ℝ) : ℂ) := by
      dsimp only [z0, E]; rw [Complex.ofReal_neg]; congr 3; ring
    have h1z0_val : 1 - z0 = ((E + 1 : ℝ) : ℂ) := by
      rw [hz0_val]; push_cast; ring
    have hlog_val : Complex.log (1 - z0) = ((Real.log (E + 1) : ℝ) : ℂ) := by
      rw [h1z0_val, ← Complex.ofReal_log hE1_pos.le]
    have hEC : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE_pos.ne'
    have hsimp : (-Complex.log (1 - z0) / z0) * ((s * E : ℝ) : ℂ) =
        ((s * Real.log (E + 1) : ℝ) : ℂ) := by
      rw [hlog_val, hz0_val]
      push_cast
      field_simp [hEC]
    simp only [Complex.reCLM_apply, hsimp, Complex.ofReal_re]
    field_simp [hs]
  have htot := ((((h1.sub h2).sub h3).add h4).add h5).const_mul (1 / (s * Real.tanh a))
  refine (htot.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
  · have hcancel : (1 / (s * Real.tanh a)) *
        (2 + Real.exp (-a) * x -
          (2 * Real.log (E + 1) + 2 * x * (-s * E / (E + 1))) -
          2 * s * c⁻¹ * Real.tanh ((s / 2) * x + a) +
          s⁻¹ * c⁻¹ * Real.sinh (x * s) + 2 * Real.log (E + 1)) =
        (1 / (s * Real.tanh a)) *
          (2 + Real.exp (-a) * x + 2 * x * s * E / (E + 1) -
            2 * s * c⁻¹ * Real.tanh ((s / 2) * x + a) +
            s⁻¹ * c⁻¹ * Real.sinh (x * s)) := by ring
    rw [hcancel, varParamC1_deriv_algebra a x, varParamC1_rhs_algebra ha x]
    dsimp only [s]
    field_simp [hs, ht, hu0, hdu0]
  · exact (varParamC1_def a ξ).symm

/-- Inhomogeneous particular solution `u_{1,i}(x) = c₁(x) u_{1,1}(x) + c₂(x) u_{1,2}(x)`
solving `L[u_{1,i}] = 1` (Eqs. (900)–(925)). -/
noncomputable def innerPartSol (a x : ℝ) : ℝ :=
  varParamC1 a x * innerKerOne a x + varParamC2 a x * innerKerTwo a x

theorem innerPartSol_def (a x : ℝ) :
    innerPartSol a x = varParamC1 a x * innerKerOne a x + varParamC2 a x * innerKerTwo a x := by
  rfl

@[simp]
theorem innerPartSol_apply (a x : ℝ) :
    innerPartSol a x = varParamC1 a x * innerKerOne a x + varParamC2 a x * innerKerTwo a x := by
  rfl

/-- First two derivatives of `innerPartSol a` and verification that `L[u_{1,i}](x) = 1`
for `a ≠ 0` (Eq. (898)). -/
theorem innerOp_innerPartSol {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    let u11' := shockProfileU0SecondDeriv a 0 x
    let u12' := 2 * shockProfileU0Deriv a 0 x + x * shockProfileU0SecondDeriv a 0 x
    let u1i' := varParamC1 a x * u11' + varParamC2 a x * u12'
    let u1i'' := 1 + varParamC1 a x * (shockProfileU0Deriv a 0 x ^ 2 +
        (shockProfileU0 a 0 x + Real.cosh a) * shockProfileU0SecondDeriv a 0 x) +
      varParamC2 a x * (3 * shockProfileU0SecondDeriv a 0 x +
        x * (shockProfileU0Deriv a 0 x ^ 2 +
          (shockProfileU0 a 0 x + Real.cosh a) * shockProfileU0SecondDeriv a 0 x))
    HasDerivAt (innerPartSol a) u1i' x ∧
      HasDerivAt (fun ξ ↦ varParamC1 a ξ * shockProfileU0SecondDeriv a 0 ξ +
        varParamC2 a ξ * (2 * shockProfileU0Deriv a 0 ξ +
          ξ * shockProfileU0SecondDeriv a 0 ξ)) u1i'' x ∧
      innerOp a (innerPartSol a x) u1i' u1i'' x = 1 := by
  intro u11' u12' u1i' u1i''
  have hs : Real.sinh a ≠ 0 := Real.sinh_ne_zero.mpr ha
  have ht : Real.tanh a ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_ne_zero hs (cosh_ne_zero a)
  have hu0 : shockProfileU0 a 0 x ≠ 0 := shockProfileU0_ne_zero a 0 x
  have hdu0 : shockProfileU0Deriv a 0 x ≠ 0 := shockProfileU0Deriv_ne_zero ha 0 x
  have hc1 := hasDerivAt_varParamC1 ha x
  have hc2 := hasDerivAt_varParamC2 ha x
  obtain ⟨hk1_d1, hk1_d2, hk1_op⟩ := innerOp_innerKerOne a x
  obtain ⟨hk2_d1, hk2_d2, hk2_op⟩ := innerOp_innerKerTwo a x
  have hd1 : HasDerivAt (innerPartSol a) u1i' x := by
    have h0 := (hc1.mul hk1_d1).add (hc2.mul hk2_d1)
    refine (h0.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
    · dsimp only [u1i', u11', u12']
      field_simp [hs, ht, hu0, hdu0]
      ring
    · exact (innerPartSol_def a ξ).symm
  have hd2 : HasDerivAt (fun ξ ↦ varParamC1 a ξ * shockProfileU0SecondDeriv a 0 ξ +
      varParamC2 a ξ * (2 * shockProfileU0Deriv a 0 ξ +
        ξ * shockProfileU0SecondDeriv a 0 ξ)) u1i'' x := by
    have h0 := (hc1.mul hk1_d2).add (hc2.mul hk2_d2)
    refine h0.congr_deriv ?_
    dsimp only [u1i'']
    rw [innerKerOne_def, innerKerTwo_def]
    set u0 := shockProfileU0 a 0 x
    set du0 := shockProfileU0Deriv a 0 x
    set ddu0 := shockProfileU0SecondDeriv a 0 x
    have hric : 2 * du0 = u0 ^ 2 + 2 * Real.cosh a * u0 + 1 := by
      have h := shockProfileU0_riccati a 0 x
      linarith
    have hddu0 : ddu0 = (u0 + Real.cosh a) * du0 := shockProfileU0_second_deriv_eq a 0 x
    have hhyp : Real.cosh a ^ 2 - Real.sinh a ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq a
    have hca : Real.cosh a ≠ 0 := cosh_ne_zero a
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hs, hca, hu0, hdu0]
    rw [hddu0]
    have h1 : 2 * du0 ^ 2 = du0 * (u0 ^ 2 + 2 * Real.cosh a * u0 + 1) := by
      calc 2 * du0 ^ 2 = du0 * (2 * du0) := by ring
        _ = du0 * (u0 ^ 2 + 2 * Real.cosh a * u0 + 1) := by rw [hric]
    linear_combination Real.cosh a * h1 + du0 * u0 * hhyp
  refine ⟨hd1, hd2, ?_⟩
  rw [innerOp_def] at hk1_op hk2_op ⊢
  rw [innerPartSol_def]
  dsimp only [u1i', u1i'', u11', u12'] at hk1_op hk2_op ⊢
  linear_combination varParamC1 a x * hk1_op + varParamC2 a x * hk2_op

/-- General solution `u₁ = g * u_{1,i} + b₁ * u_{1,1} + b₂ * u_{1,2}` of the inhomogeneous
first-order inner equation `L[u₁] = g` (Eqs. (424), (925)). -/
theorem innerOp_general_sol {a : ℝ} (ha : a ≠ 0) (g b₁ b₂ x : ℝ) :
    let u11' := shockProfileU0SecondDeriv a 0 x
    let u11'' := shockProfileU0Deriv a 0 x ^ 2 +
      (shockProfileU0 a 0 x + Real.cosh a) * shockProfileU0SecondDeriv a 0 x
    let u12' := 2 * shockProfileU0Deriv a 0 x + x * shockProfileU0SecondDeriv a 0 x
    let u12'' := 3 * shockProfileU0SecondDeriv a 0 x +
      x * (shockProfileU0Deriv a 0 x ^ 2 +
        (shockProfileU0 a 0 x + Real.cosh a) * shockProfileU0SecondDeriv a 0 x)
    let u1i' := varParamC1 a x * u11' + varParamC2 a x * u12'
    let u1i'' := 1 + varParamC1 a x * u11'' + varParamC2 a x * u12''
    let u1 := g * innerPartSol a x + b₁ * innerKerOne a x + b₂ * innerKerTwo a x
    let u1' := g * u1i' + b₁ * u11' + b₂ * u12'
    let u1'' := g * u1i'' + b₁ * u11'' + b₂ * u12''
    innerOp a u1 u1' u1'' x = g := by
  intro u11' u11'' u12' u12'' u1i' u1i'' u1 u1' u1''
  have h1 := (innerOp_innerKerOne a x).2.2
  have h2 := (innerOp_innerKerTwo a x).2.2
  have hi := (innerOp_innerPartSol ha x).2.2
  rw [innerOp_def] at h1 h2 hi ⊢
  dsimp only [u1, u1', u1'', u1i', u1i'', u11', u11'', u12', u12''] at h1 h2 hi ⊢
  linear_combination g * hi + b₁ * h1 + b₂ * h2

/-! ### Asymptotic Matching Linear System for `(x₀, b₂)` (Eqs. (950)–(977)) -/

/-- Exact Cramer solution of the `2 × 2` asymptotic matching linear system (Eqs. (964)–(977))
determining the first-order shock offset `x₀` and second kernel coefficient `b₂` when
`g ≠ 0` and `Δ = u_{1,2}(-X) u_{1,i}'(X) - u_{1,2}(X) u_{1,i}'(-X) ≠ 0`. -/
theorem inner_matching_linear_system {a X g du1iNegX du1iX u1Minus u1Plus du0Minus du0Plus : ℝ}
    (hg : g ≠ 0)
    (hdet : innerKerTwo a (-X) * du1iX - innerKerTwo a X * du1iNegX ≠ 0) :
    let rhs1 := u1Minus - X * du0Minus - g * innerPartSol a (-X)
    let rhs2 := u1Plus + X * du0Plus - g * innerPartSol a X
    ∃! p : ℝ × ℝ,
      -g * du1iNegX * p.1 + innerKerTwo a (-X) * p.2 = rhs1 ∧
        -g * du1iX * p.1 + innerKerTwo a X * p.2 = rhs2 := by
  intro rhs1 rhs2
  set Δ := innerKerTwo a (-X) * du1iX - innerKerTwo a X * du1iNegX
  refine ⟨((rhs1 * innerKerTwo a X - rhs2 * innerKerTwo a (-X)) / (g * Δ),
      (-du1iNegX * rhs2 + du1iX * rhs1) / Δ), ⟨?_, ?_⟩, ?_⟩
  · field_simp [hg, hdet]; ring
  · field_simp [hg, hdet]; ring
  · rintro ⟨x₀, b₂⟩ ⟨h1, h2⟩
    dsimp only [rhs1, rhs2, Δ] at h1 h2 ⊢
    ext <;> dsimp only
    · rw [eq_div_iff (mul_ne_zero hg hdet)]
      linear_combination innerKerTwo a X * h1 - innerKerTwo a (-X) * h2
    · rw [eq_div_iff hdet]
      linear_combination du1iX * h1 - du1iNegX * h2

/-! ### First-Order Inner Angular Momentum Profile and Jump (Eqs. (436), (983)–(992)) -/

/-- Corrected first-order inner specific angular momentum profile `ℓ₁(x)` (Eqs. (436), (989),
with `r_s` replacing the source's `r_h` typo):
`ℓ₁(x) = (ℓ / r_s) ((cosh a)⁻¹ + cosh(a - x sinh a)) / cosh²((sinh a / 2) x) + d₁`. -/
noncomputable def innerAngMomFirstOrder (ℓ rS a d₁ x : ℝ) : ℝ :=
  (ℓ / rS) * ((Real.cosh a)⁻¹ + Real.cosh (a - x * Real.sinh a)) /
    Real.cosh ((Real.sinh a / 2) * x) ^ 2 + d₁

theorem innerAngMomFirstOrder_def (ℓ rS a d₁ x : ℝ) :
    innerAngMomFirstOrder ℓ rS a d₁ x =
      (ℓ / rS) * ((Real.cosh a)⁻¹ + Real.cosh (a - x * Real.sinh a)) /
        Real.cosh ((Real.sinh a / 2) * x) ^ 2 + d₁ := by rfl

@[simp]
theorem innerAngMomFirstOrder_apply (ℓ rS a d₁ x : ℝ) :
    innerAngMomFirstOrder ℓ rS a d₁ x =
      (ℓ / rS) * ((Real.cosh a)⁻¹ + Real.cosh (a - x * Real.sinh a)) /
        Real.cosh ((Real.sinh a / 2) * x) ^ 2 + d₁ := by rfl

/-- Decomposition of `innerAngMomFirstOrder` into a `tanh` jump profile plus a `sech²`
derivative term `u₀'(x)`. -/
theorem innerAngMomFirstOrder_eq_tanh_add_deriv (ℓ rS a d₁ x : ℝ) :
    innerAngMomFirstOrder ℓ rS a d₁ x =
      (ℓ / rS) * (2 * Real.cosh a - 2 * Real.sinh a * Real.tanh ((Real.sinh a / 2) * x) +
        2 * (Real.cosh a)⁻¹ * shockProfileU0Deriv a 0 x) + d₁ := by
  rw [innerAngMomFirstOrder_def, shockProfileU0Deriv_def, sub_zero]
  set z := (Real.sinh a / 2) * x
  have hca : Real.cosh a ≠ 0 := cosh_ne_zero a
  have hcz : Real.cosh z ≠ 0 := cosh_ne_zero z
  have h2z : a - x * Real.sinh a = a - 2 * z := by dsimp only [z]; ring
  rw [h2z, Real.cosh_sub, Real.cosh_two_mul, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
  have hhyp_a : Real.cosh a ^ 2 - Real.sinh a ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq a
  have hhyp_z : Real.cosh z ^ 2 - Real.sinh z ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z
  field_simp [hca, hcz]
  linear_combination -ℓ * Real.cosh a ^ 2 * rS⁻¹ * hhyp_z - ℓ * rS⁻¹ * hhyp_a

/-- Exact verification that `ℓ₁(x) = innerAngMomFirstOrder ℓ rS a d₁ x` solves the corrected
first-order inner angular momentum ODE (Eq. (983) with `r_s`):
`ℓ₁''(x) - (u₀(x) + u₀'(x)/u₀(x)) ℓ₁'(x) = -(2 ℓ / r_s) (u₀'(x) / u₀(x))`. -/
theorem innerAngMomFirstOrder_ode (ℓ rS a d₁ x : ℝ) :
    let dℓ₁ := (ℓ / rS) * (4 + 2 * (Real.cosh a)⁻¹ * shockProfileU0 a 0 x) *
      shockProfileU0Deriv a 0 x
    let ddℓ₁ := (ℓ / rS) * (2 * (Real.cosh a)⁻¹ * shockProfileU0Deriv a 0 x ^ 2 +
      (4 + 2 * (Real.cosh a)⁻¹ * shockProfileU0 a 0 x) * shockProfileU0SecondDeriv a 0 x)
    HasDerivAt (innerAngMomFirstOrder ℓ rS a d₁) dℓ₁ x ∧
      HasDerivAt (fun ξ ↦ (ℓ / rS) * (4 + 2 * (Real.cosh a)⁻¹ * shockProfileU0 a 0 ξ) *
        shockProfileU0Deriv a 0 ξ) ddℓ₁ x ∧
      ddℓ₁ - (shockProfileU0 a 0 x + shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) * dℓ₁ =
        -(2 * ℓ / rS) * (shockProfileU0Deriv a 0 x / shockProfileU0 a 0 x) := by
  intro dℓ₁ ddℓ₁
  have hca : Real.cosh a ≠ 0 := cosh_ne_zero a
  have harg : HasDerivAt (fun ξ : ℝ ↦ (Real.sinh a / 2) * ξ) (Real.sinh a / 2) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.sinh a / 2)
  have htanh0 : HasDerivAt (fun ξ : ℝ ↦ Real.tanh ((Real.sinh a / 2) * ξ))
      ((1 / Real.cosh ((Real.sinh a / 2) * x) ^ 2) * (Real.sinh a / 2)) x :=
    ((Real.hasDerivAt_tanh ((Real.sinh a / 2) * x)).comp x harg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have htanh := htanh0.const_mul (2 * Real.sinh a)
  have hdu0 := (hasDerivAt_shockProfileU0Deriv a 0 x).const_mul (2 * (Real.cosh a)⁻¹)
  have hd_inner : HasDerivAt (fun ξ : ℝ ↦ 2 * Real.cosh a -
      2 * Real.sinh a * Real.tanh ((Real.sinh a / 2) * ξ) +
      2 * (Real.cosh a)⁻¹ * shockProfileU0Deriv a 0 ξ)
      ((4 + 2 * (Real.cosh a)⁻¹ * shockProfileU0 a 0 x) * shockProfileU0Deriv a 0 x) x := by
    have h0 := ((hasDerivAt_const x (2 * Real.cosh a)).sub htanh).add hdu0
    refine h0.congr_deriv ?_
    rw [shockProfileU0_second_deriv_eq, shockProfileU0Deriv_def, sub_zero]
    field_simp [hca]
    ring
  have hd1 : HasDerivAt (innerAngMomFirstOrder ℓ rS a d₁) dℓ₁ x := by
    have h0 := (hd_inner.const_mul (ℓ / rS)).add_const d₁
    refine (h0.congr_deriv (by dsimp only [dℓ₁]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ ↦ ?_)
    exact innerAngMomFirstOrder_eq_tanh_add_deriv ℓ rS a d₁ ξ
  have hd_u0 : HasDerivAt (shockProfileU0 a 0) (shockProfileU0Deriv a 0 x) x :=
    (hasDerivAt_shockProfileU0 a 0 x).congr_deriv (shockProfileU0Deriv_def a 0 x).symm
  have hd2 : HasDerivAt (fun ξ ↦ (ℓ / rS) * (4 + 2 * (Real.cosh a)⁻¹ * shockProfileU0 a 0 ξ) *
      shockProfileU0Deriv a 0 ξ) ddℓ₁ x := by
    have hfac : HasDerivAt (fun ξ : ℝ ↦ (ℓ / rS) * (4 + 2 * (Real.cosh a)⁻¹ * shockProfileU0 a 0 ξ))
        ((ℓ / rS) * (2 * (Real.cosh a)⁻¹ * shockProfileU0Deriv a 0 x)) x :=
      ((hd_u0.const_mul (2 * (Real.cosh a)⁻¹)).const_add 4).const_mul (ℓ / rS)
    refine (hfac.mul (hasDerivAt_shockProfileU0Deriv a 0 x)).congr_deriv ?_
    dsimp only [ddℓ₁]
    ring
  refine ⟨hd1, hd2, ?_⟩
  dsimp only [dℓ₁, ddℓ₁]
  set u0 := shockProfileU0 a 0 x
  set du0 := shockProfileU0Deriv a 0 x
  set ddu0 := shockProfileU0SecondDeriv a 0 x
  have hu0 : u0 ≠ 0 := shockProfileU0_ne_zero a 0 x
  have hric : 2 * du0 = u0 ^ 2 + 2 * Real.cosh a * u0 + 1 := by
    have h := shockProfileU0_riccati a 0 x
    linarith
  have hddu0 : ddu0 = (u0 + Real.cosh a) * du0 := shockProfileU0_second_deriv_eq a 0 x
  field_simp [hu0, hca]
  rw [hddu0]
  linear_combination -2 * (ℓ / rS) * Real.cosh a * du0 * hric

/-- Downstream inner limit `lim_{x → +∞} ℓ₁(x) = (2 ℓ / r_s) exp (-a) + d₁` for `a > 0`. -/
theorem tendsto_innerAngMomFirstOrder_atTop (ℓ rS : ℝ) {a : ℝ} (ha : 0 < a) (d₁ : ℝ) :
    Tendsto (innerAngMomFirstOrder ℓ rS a d₁) atTop (nhds ((2 * ℓ / rS) * Real.exp (-a) + d₁)) := by
  have hc : 0 < Real.sinh a / 2 := half_pos (Real.sinh_pos_iff.mpr ha)
  have ht : Tendsto (fun x : ℝ ↦ Real.tanh ((Real.sinh a / 2) * x)) atTop (nhds 1) :=
    Real.tendsto_tanh_atTop.comp (tendsto_linear_zero_atTop hc)
  have hsech : Tendsto (fun x : ℝ ↦ shockProfileU0Deriv a 0 x) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ shockProfileU0Deriv a 0 x) atTop
        (nhds (-(Real.sinh a ^ 2 / 2) * 0)) := by
      refine ((tendsto_inv_cosh_sq_atTop hc).const_mul (-(Real.sinh a ^ 2 / 2))).congr fun x ↦ ?_
      rw [shockProfileU0Deriv_def, sub_zero]
      ring
    simpa only [mul_zero] using h0
  have hlim : Tendsto (fun x : ℝ ↦
      (ℓ / rS) * (2 * Real.cosh a - 2 * Real.sinh a * Real.tanh ((Real.sinh a / 2) * x) +
        2 * (Real.cosh a)⁻¹ * shockProfileU0Deriv a 0 x) + d₁) atTop
      (nhds ((ℓ / rS) * (2 * Real.cosh a - 2 * Real.sinh a * 1 +
        2 * (Real.cosh a)⁻¹ * 0) + d₁)) :=
    (((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)).add
      (tendsto_const_nhds.mul hsech)).const_mul (ℓ / rS)).add tendsto_const_nhds
  have heq : (ℓ / rS) * (2 * Real.cosh a - 2 * Real.sinh a * 1 +
      2 * (Real.cosh a)⁻¹ * 0) + d₁ = (2 * ℓ / rS) * Real.exp (-a) + d₁ := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [← heq]
  exact hlim.congr fun x ↦ (innerAngMomFirstOrder_eq_tanh_add_deriv ℓ rS a d₁ x).symm

/-- Upstream inner limit `lim_{x → -∞} ℓ₁(x) = (2 ℓ / r_s) exp a + d₁` for `a > 0`. -/
theorem tendsto_innerAngMomFirstOrder_atBot (ℓ rS : ℝ) {a : ℝ} (ha : 0 < a) (d₁ : ℝ) :
    Tendsto (innerAngMomFirstOrder ℓ rS a d₁) atBot (nhds ((2 * ℓ / rS) * Real.exp a + d₁)) := by
  have hc : 0 < Real.sinh a / 2 := half_pos (Real.sinh_pos_iff.mpr ha)
  have ht : Tendsto (fun x : ℝ ↦ Real.tanh ((Real.sinh a / 2) * x)) atBot (nhds (-1)) :=
    Real.tendsto_tanh_atBot.comp (tendsto_linear_zero_atBot hc)
  have hsech : Tendsto (fun x : ℝ ↦ shockProfileU0Deriv a 0 x) atBot (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ shockProfileU0Deriv a 0 x) atBot
        (nhds (-(Real.sinh a ^ 2 / 2) * 0)) := by
      refine ((tendsto_inv_cosh_sq_atBot hc).const_mul (-(Real.sinh a ^ 2 / 2))).congr fun x ↦ ?_
      rw [shockProfileU0Deriv_def, sub_zero]
      ring
    simpa only [mul_zero] using h0
  have hlim : Tendsto (fun x : ℝ ↦
      (ℓ / rS) * (2 * Real.cosh a - 2 * Real.sinh a * Real.tanh ((Real.sinh a / 2) * x) +
        2 * (Real.cosh a)⁻¹ * shockProfileU0Deriv a 0 x) + d₁) atBot
      (nhds ((ℓ / rS) * (2 * Real.cosh a - 2 * Real.sinh a * (-1) +
        2 * (Real.cosh a)⁻¹ * 0) + d₁)) :=
    (((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)).add
      (tendsto_const_nhds.mul hsech)).const_mul (ℓ / rS)).add tendsto_const_nhds
  have heq : (ℓ / rS) * (2 * Real.cosh a - 2 * Real.sinh a * (-1) +
      2 * (Real.cosh a)⁻¹ * 0) + d₁ = (2 * ℓ / rS) * Real.exp a + d₁ := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [← heq]
  exact hlim.congr fun x ↦ (innerAngMomFirstOrder_eq_tanh_add_deriv ℓ rS a d₁ x).symm

/-- Asymptotic jump consistency (Eq. (992)): the inner angular momentum jump across the shock
equals `2 ℓ (ρ₀⁺(r_s) - ρ₀⁻(r_s))` with `u₀⁺ = -exp a` and `u₀⁻ = -exp (-a)`. -/
theorem innerAngMomFirstOrder_jump_eq_density_jump {rS : ℝ} (hrS : rS ≠ 0) (ℓ a d₁ : ℝ) :
    ((2 * ℓ / rS) * Real.exp (-a) + d₁) - ((2 * ℓ / rS) * Real.exp a + d₁) =
      2 * ℓ * (densitySteady rS (-Real.exp a) - densitySteady rS (-Real.exp (-a))) := by
  rw [densitySteady_def, densitySteady_def]
  have ha : Real.exp a ≠ 0 := Real.exp_ne_zero a
  have hna : Real.exp (-a) ≠ 0 := Real.exp_ne_zero (-a)
  have hexp : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hrS, ha, hna]
  linear_combination 2 * ℓ * (Real.exp (-a) - Real.exp a) * hexp

end Papers.arxiv_2112_01665
