module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janel Chua, Vaibhav Agrawal, Timothy
   Breitzman, George Gazonas, Kaushik Dayal, "Phase-Field Modeling and Peridynamics for Defect
   Dynamics, and an Augmented Phase-Field Model with Viscous Stresses", arXiv:2111.11648,
   https://arxiv.org/abs/2111.11648, DOI: https://doi.org/10.1016/j.jmps.2021.104716. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Regularized Heaviside, Constitutive Response, and Sonic Regimes

Foundational constitutive definitions and calculus properties for one-dimensional phase-transforming
elastic bars with a non-monotone trilinear stress-strain law (`arXiv:2111.11648`,
`manuscript.tex`), covering:

1. **Regularized Heaviside function (`regHeaviside`)**: smooth hyperbolic-tangent step transition
   $H_l(x) = \frac{1}{2}(1 + \tanh(x/l))$, strict monotonicity for $l > 0$, derivative identities,
   sharp-interface limits as $x \to \pm\infty$ and $l \to 0^+$, and exponential tail bounds.
2. **Piecewise-linear stress-strain response and strain energy density**: spinodal slope and
   intercept parameters `euParam`, `cuParam`, phase energy offset `deltaPsi`, trilinear stress
   `stressResponse`, $C^1$ strain energy `strainEnergy`, fundamental theorem of calculus
   $W(\varepsilon) = \int_0^\varepsilon \hat{\sigma}(t)\,dt$, and spinodal strict antitonicity.
3. **Sonic speeds, Mach number, and speed regimes**: linearized wave speeds `sonicSpeed`,
   Mach number `machNumber`, subsonic and supersonic interface speed predicates `IsSubsonicSpeed`
   and `IsSupersonicSpeed`, and benchmark evaluations for $(E_1, E_2, \varepsilon_{1m},
   \varepsilon_{2m}, \rho) = (5, 1, 1, 2, 1)$.

## Main declarations

* `Papers.arxiv_2111_11648.regHeaviside`, `Papers.arxiv_2111_11648.regHeaviside_def`,
  `Papers.arxiv_2111_11648.regHeaviside_strictMono`,
  `Papers.arxiv_2111_11648.contDiff_regHeaviside`,
  `Papers.arxiv_2111_11648.hasDerivAt_regHeaviside`,
  `Papers.arxiv_2111_11648.deriv_regHeaviside_eq_mul`,
  `Papers.arxiv_2111_11648.tendsto_regHeaviside_atTop`,
  `Papers.arxiv_2111_11648.tendsto_regHeaviside_atBot`,
  `Papers.arxiv_2111_11648.tendsto_regHeaviside_nhdsWithin_zero_of_pos`,
  `Papers.arxiv_2111_11648.tendsto_regHeaviside_nhdsWithin_zero_of_neg`,
  `Papers.arxiv_2111_11648.one_sub_regHeaviside_le`, `Papers.arxiv_2111_11648.regHeaviside_le`.
* `Papers.arxiv_2111_11648.cuParam`, `Papers.arxiv_2111_11648.euParam`,
  `Papers.arxiv_2111_11648.deltaPsi`,
  `Papers.arxiv_2111_11648.deltaPsi_eq`, `Papers.arxiv_2111_11648.stressResponse`,
  `Papers.arxiv_2111_11648.strainEnergy`, `Papers.arxiv_2111_11648.continuous_stressResponse`,
  `Papers.arxiv_2111_11648.continuous_strainEnergy`,
  `Papers.arxiv_2111_11648.hasDerivAt_strainEnergy`,
  `Papers.arxiv_2111_11648.strainEnergy_eq_integral_stressResponse`,
  `Papers.arxiv_2111_11648.strictAntiOn_stressResponse_Icc`.
* `Papers.arxiv_2111_11648.sonicSpeed`, `Papers.arxiv_2111_11648.machNumber`,
  `Papers.arxiv_2111_11648.IsSubsonicSpeed`, `Papers.arxiv_2111_11648.IsSupersonicSpeed`,
  `Papers.arxiv_2111_11648.isSubsonicSpeed_iff_machNumber`,
  `Papers.arxiv_2111_11648.isSupersonicSpeed_iff_sq`,
  `Papers.arxiv_2111_11648.sq_lt_sonicSpeed_sq_iff`.

## Source correspondence

In `manuscript.tex`:
- Section ``: `regHeaviside`.
- Section `` (``):
  `cuParam`, `euParam`, `deltaPsi`, `stressResponse`, `strainEnergy`, `sonicSpeed`,
  `IsSubsonicSpeed`, `IsSupersonicSpeed`, and benchmark parameter values.
- Section ``: `machNumber`, `isSubsonicSpeed_iff_machNumber`,
  `isSupersonicSpeed_iff_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2111_11648

/-! ### Regularized Heaviside function -/

/-- Regularized Heaviside step function `H_l(x) = (1 + tanh (x / l)) / 2`, transitioning
smoothly from `0` to `1` over the scale `l`. -/
@[expose] def regHeaviside (l x : ℝ) : ℝ := (1 + Real.tanh (x / l)) / 2

/-- Definitional formula for `Papers.arxiv_2111_11648.regHeaviside`. -/
theorem regHeaviside_def (l x : ℝ) : regHeaviside l x = (1 + Real.tanh (x / l)) / 2 := rfl

/-- At `x = 0`, the regularized Heaviside function evaluates to `1 / 2`. -/
theorem regHeaviside_zero (l : ℝ) : regHeaviside l 0 = 1 / 2 := by
  simp [regHeaviside_def]

/-- Reflection identity `H_l(-x) = 1 - H_l(x)`. -/
theorem regHeaviside_neg (l x : ℝ) : regHeaviside l (-x) = 1 - regHeaviside l x := by
  rw [regHeaviside_def, regHeaviside_def, neg_div, Real.tanh_neg]
  ring

/-- The regularized Heaviside function is everywhere strictly positive. -/
theorem regHeaviside_pos (l x : ℝ) : 0 < regHeaviside l x := by
  rw [regHeaviside_def]
  linarith [Real.neg_one_lt_tanh (x / l)]

/-- The regularized Heaviside function is everywhere strictly less than `1`. -/
theorem regHeaviside_lt_one (l x : ℝ) : regHeaviside l x < 1 := by
  rw [regHeaviside_def]
  linarith [Real.tanh_lt_one (x / l)]

/-- Every value of `regHeaviside l x` lies in the open unit interval `(0, 1)`. -/
theorem regHeaviside_mem_Ioo (l x : ℝ) : regHeaviside l x ∈ Ioo 0 1 :=
  ⟨regHeaviside_pos l x, regHeaviside_lt_one l x⟩

/-- For `0 < l`, `regHeaviside l` is strictly increasing on `ℝ`. -/
theorem regHeaviside_strictMono {l : ℝ} (hl : 0 < l) : StrictMono (regHeaviside l) := by
  intro a b hab
  rw [regHeaviside_def, regHeaviside_def]
  have ht : Real.tanh (a / l) < Real.tanh (b / l) :=
    Real.tanh_strictMono (div_lt_div_of_pos_right hab hl)
  linarith

/-- For `0 < l`, `regHeaviside l x < 2⁻¹` iff `x < 0`. -/
@[simp]
theorem regHeaviside_lt_half_iff {l x : ℝ} (hl : 0 < l) : regHeaviside l x < 2⁻¹ ↔ x < 0 := by
  simpa only [regHeaviside_zero, one_div] using
    (regHeaviside_strictMono hl).lt_iff_lt (a := x) (b := 0)

/-- For `0 < l`, `2⁻¹ < regHeaviside l x` iff `0 < x`. -/
@[simp]
theorem regHeaviside_gt_half_iff {l x : ℝ} (hl : 0 < l) : 2⁻¹ < regHeaviside l x ↔ 0 < x := by
  simpa only [regHeaviside_zero, one_div] using
    (regHeaviside_strictMono hl).lt_iff_lt (a := 0) (b := x)

/-- For `0 < l`, `regHeaviside l x = 2⁻¹` iff `x = 0`. -/
@[simp]
theorem regHeaviside_eq_half_iff {l x : ℝ} (hl : 0 < l) : regHeaviside l x = 2⁻¹ ↔ x = 0 := by
  simpa only [regHeaviside_zero, one_div] using
    (regHeaviside_strictMono hl).injective.eq_iff (a := x) (b := 0)

/-- The regularized Heaviside function `regHeaviside l` is `C^n` smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_regHeaviside (l : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (regHeaviside l) := by
  rw [show regHeaviside l = fun x ↦ (1 + Real.tanh (x / l)) / 2 from funext (regHeaviside_def l)]
  exact (contDiff_const.add (Real.contDiff_tanh.comp (contDiff_id.div_const l))).div_const 2

/-- Derivative of `regHeaviside l` at `x`: `1 / (2 * l * cosh (x / l) ^ 2)`. -/
theorem hasDerivAt_regHeaviside (l x : ℝ) :
    HasDerivAt (regHeaviside l) (1 / (2 * l * Real.cosh (x / l) ^ 2)) x := by
  rw [show regHeaviside l = fun y ↦ (1 + Real.tanh (y / l)) / 2 from funext (regHeaviside_def l)]
  have hinner : HasDerivAt (fun y ↦ y / l) (1 / l) x := by
    simpa using (hasDerivAt_id x).div_const l
  have htanh : HasDerivAt (fun y ↦ Real.tanh (y / l))
      ((1 / Real.cosh (x / l) ^ 2) * (1 / l)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tanh (x / l)).comp x hinner
  convert (htanh.const_add 1).div_const 2 using 1
  ring

/-- `deriv (regHeaviside l) x = 1 / (2 * l * cosh (x / l) ^ 2)`. -/
theorem deriv_regHeaviside (l x : ℝ) :
    deriv (regHeaviside l) x = 1 / (2 * l * Real.cosh (x / l) ^ 2) :=
  (hasDerivAt_regHeaviside l x).deriv

/-- For `0 < l`, the derivative of `regHeaviside l` is strictly positive everywhere. -/
theorem deriv_regHeaviside_pos {l : ℝ} (hl : 0 < l) (x : ℝ) : 0 < deriv (regHeaviside l) x := by
  rw [deriv_regHeaviside]
  exact div_pos one_pos (mul_pos (mul_pos two_pos hl) (sq_pos_of_pos (Real.cosh_pos _)))

/-- Logistic differential equation satisfied by `regHeaviside l`:
`deriv (regHeaviside l) x = (2 / l) * regHeaviside l x * (1 - regHeaviside l x)`. -/
theorem deriv_regHeaviside_eq_mul (l x : ℝ) :
    deriv (regHeaviside l) x = (2 / l) * regHeaviside l x * (1 - regHeaviside l x) := by
  rw [deriv_regHeaviside, regHeaviside_def]
  have hsq : 1 - Real.tanh (x / l) ^ 2 = 1 / Real.cosh (x / l) ^ 2 :=
    Real.one_sub_tanh_sq (x / l)
  calc
    1 / (2 * l * Real.cosh (x / l) ^ 2)
        = (1 / (2 * l)) * (1 / Real.cosh (x / l) ^ 2) := by ring
    _ = (1 / (2 * l)) * (1 - Real.tanh (x / l) ^ 2) := by rw [← hsq]
    _ = (2 / l) * ((1 + Real.tanh (x / l)) / 2) * (1 - (1 + Real.tanh (x / l)) / 2) := by ring

/-- For `0 < l`, `regHeaviside l x → 1` as `x → +∞`. -/
theorem tendsto_regHeaviside_atTop {l : ℝ} (hl : 0 < l) :
    Tendsto (regHeaviside l) atTop (𝓝 1) := by
  have heq : regHeaviside l = fun x ↦ (1 + Real.tanh (x / l)) / 2 := funext (regHeaviside_def l)
  rw [heq]
  have hdiv : Tendsto (fun x : ℝ ↦ x / l) atTop atTop :=
    tendsto_id.atTop_div_const hl
  have hlim : Tendsto (fun x : ℝ ↦ (1 + Real.tanh (x / l)) / 2) atTop
      (𝓝 ((1 + 1) / 2)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_tanh_atTop.comp hdiv)).div_const 2
  simpa using hlim

/-- For `0 < l`, `regHeaviside l x → 0` as `x → -∞`. -/
theorem tendsto_regHeaviside_atBot {l : ℝ} (hl : 0 < l) :
    Tendsto (regHeaviside l) atBot (𝓝 0) := by
  have heq : regHeaviside l = fun x ↦ (1 + Real.tanh (x / l)) / 2 := funext (regHeaviside_def l)
  rw [heq]
  have hdiv : Tendsto (fun x : ℝ ↦ x / l) atBot atBot :=
    tendsto_id.atBot_div_const hl
  have hlim : Tendsto (fun x : ℝ ↦ (1 + Real.tanh (x / l)) / 2) atBot
      (𝓝 ((1 + (-1)) / 2)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_tanh_atBot.comp hdiv)).div_const 2
  simpa using hlim

/-- Sharp-interface limit for `x > 0`: `regHeaviside l x → 1` as `l → 0⁺`. -/
theorem tendsto_regHeaviside_nhdsWithin_zero_of_pos {x : ℝ} (hx : 0 < x) :
    Tendsto (fun l ↦ regHeaviside l x) (𝓝[>] 0) (𝓝 1) := by
  have heq : (fun l ↦ regHeaviside l x) = fun l ↦ (1 + Real.tanh (x / l)) / 2 :=
    funext fun l ↦ regHeaviside_def l x
  rw [heq]
  have hdiv : Tendsto (fun l : ℝ ↦ x / l) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hx
  have hlim : Tendsto (fun l : ℝ ↦ (1 + Real.tanh (x / l)) / 2) (𝓝[>] 0)
      (𝓝 ((1 + 1) / 2)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_tanh_atTop.comp hdiv)).div_const 2
  simpa using hlim

/-- Sharp-interface limit for `x < 0`: `regHeaviside l x → 0` as `l → 0⁺`. -/
theorem tendsto_regHeaviside_nhdsWithin_zero_of_neg {x : ℝ} (hx : x < 0) :
    Tendsto (fun l ↦ regHeaviside l x) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun l ↦ regHeaviside l x) = fun l ↦ 1 - regHeaviside l (-x) :=
    funext fun l ↦ by rw [← regHeaviside_neg, neg_neg]
  rw [heq]
  have hpos : 0 < -x := neg_pos.mpr hx
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_regHeaviside_nhdsWithin_zero_of_pos hpos)
  simpa using hlim

/-- Exponential upper tail bound: `1 - regHeaviside l x ≤ Real.exp (-(2 * x / l))`. -/
theorem one_sub_regHeaviside_le (l x : ℝ) :
    1 - regHeaviside l x ≤ Real.exp (-(2 * x / l)) := by
  rw [regHeaviside_def]
  have h := Real.one_sub_tanh_le (x / l)
  have hdiv : 2 * (x / l) = 2 * x / l := by ring
  rw [hdiv] at h
  linarith

/-- Exponential lower tail bound: `regHeaviside l x ≤ Real.exp (2 * x / l)`. -/
theorem regHeaviside_le (l x : ℝ) :
    regHeaviside l x ≤ Real.exp (2 * x / l) := by
  rw [regHeaviside_def]
  have h := Real.one_add_tanh_le (x / l)
  have hdiv : 2 * (x / l) = 2 * x / l := by ring
  rw [hdiv] at h
  linarith

/-! ### Piecewise-linear constitutive parameters and response -/

/-- Spinodal stress intercept parameter `C_u = ε₁m * ε₂m * (E₂ - E₁) / (ε₁m - ε₂m)`. -/
@[expose] def cuParam (E₁ E₂ ε₁m ε₂m : ℝ) : ℝ := ε₁m * ε₂m * (E₂ - E₁) / (ε₁m - ε₂m)

/-- Definitional formula for `Papers.arxiv_2111_11648.cuParam`. -/
theorem cuParam_def (E₁ E₂ ε₁m ε₂m : ℝ) :
    cuParam E₁ E₂ ε₁m ε₂m = ε₁m * ε₂m * (E₂ - E₁) / (ε₁m - ε₂m) := rfl

/-- Spinodal negative slope parameter `E_u = -(E₁ * ε₁m - E₂ * ε₂m) / (ε₁m - ε₂m)`. -/
@[expose] def euParam (E₁ E₂ ε₁m ε₂m : ℝ) : ℝ := -(E₁ * ε₁m - E₂ * ε₂m) / (ε₁m - ε₂m)

/-- Definitional formula for `Papers.arxiv_2111_11648.euParam`. -/
theorem euParam_def (E₁ E₂ ε₁m ε₂m : ℝ) :
    euParam E₁ E₂ ε₁m ε₂m = -(E₁ * ε₁m - E₂ * ε₂m) / (ε₁m - ε₂m) := rfl

/-- Phase-2 strain energy offset `ΔΨ` ensuring continuity of the strain energy density across
the phase-2 spinodal boundary `ε₂m`. -/
@[expose] def deltaPsi (E₁ E₂ ε₁m ε₂m : ℝ) : ℝ :=
  (1 / 2 : ℝ) * E₁ * ε₁m ^ 2 - (1 / 2 : ℝ) * E₂ * ε₂m ^ 2 -
    (1 / 2 : ℝ) * euParam E₁ E₂ ε₁m ε₂m * (ε₂m ^ 2 - ε₁m ^ 2) +
    cuParam E₁ E₂ ε₁m ε₂m * (ε₂m - ε₁m)

/-- Definitional formula for `Papers.arxiv_2111_11648.deltaPsi`. -/
theorem deltaPsi_def (E₁ E₂ ε₁m ε₂m : ℝ) :
    deltaPsi E₁ E₂ ε₁m ε₂m =
      (1 / 2 : ℝ) * E₁ * ε₁m ^ 2 - (1 / 2 : ℝ) * E₂ * ε₂m ^ 2 -
        (1 / 2 : ℝ) * euParam E₁ E₂ ε₁m ε₂m * (ε₂m ^ 2 - ε₁m ^ 2) +
        cuParam E₁ E₂ ε₁m ε₂m * (ε₂m - ε₁m) := rfl

/-- Simplified closed form for the energy offset `ΔΨ` when `ε₁m ≠ ε₂m`:
`deltaPsi E₁ E₂ ε₁m ε₂m = (E₁ - E₂) * ε₁m * ε₂m / 2`. -/
theorem deltaPsi_eq {E₁ E₂ ε₁m ε₂m : ℝ} (hε : ε₁m ≠ ε₂m) :
    deltaPsi E₁ E₂ ε₁m ε₂m = (E₁ - E₂) * ε₁m * ε₂m / 2 := by
  have hsub : ε₁m - ε₂m ≠ 0 := sub_ne_zero.mpr hε
  rw [deltaPsi_def, euParam_def, cuParam_def]
  field_simp [hsub]
  ring

private lemma spinodal_at_left {E₁ E₂ ε₁m ε₂m : ℝ} (hε : ε₁m ≠ ε₂m) :
    -euParam E₁ E₂ ε₁m ε₂m * ε₁m + cuParam E₁ E₂ ε₁m ε₂m = E₁ * ε₁m := by
  have hsub : ε₁m - ε₂m ≠ 0 := sub_ne_zero.mpr hε
  rw [euParam_def, cuParam_def]
  field_simp [hsub]
  ring

private lemma spinodal_at_right {E₁ E₂ ε₁m ε₂m : ℝ} (hε : ε₁m ≠ ε₂m) :
    -euParam E₁ E₂ ε₁m ε₂m * ε₂m + cuParam E₁ E₂ ε₁m ε₂m = E₂ * ε₂m := by
  have hsub : ε₁m - ε₂m ≠ 0 := sub_ne_zero.mpr hε
  rw [euParam_def, cuParam_def]
  field_simp [hsub]
  ring

/-- Trilinear piecewise-linear stress-strain response `σ̂(ε)` with low-strain phase `1`,
spinodal branch, and high-strain phase `2`. -/
@[expose] def stressResponse (E₁ E₂ ε₁m ε₂m ε : ℝ) : ℝ :=
  if ε ≤ ε₁m then E₁ * ε
  else if ε ≤ ε₂m then -euParam E₁ E₂ ε₁m ε₂m * ε + cuParam E₁ E₂ ε₁m ε₂m
  else E₂ * ε

/-- Definitional formula for `Papers.arxiv_2111_11648.stressResponse`. -/
theorem stressResponse_def (E₁ E₂ ε₁m ε₂m ε : ℝ) :
    stressResponse E₁ E₂ ε₁m ε₂m ε =
      if ε ≤ ε₁m then E₁ * ε
      else if ε ≤ ε₂m then -euParam E₁ E₂ ε₁m ε₂m * ε + cuParam E₁ E₂ ε₁m ε₂m
      else E₂ * ε := rfl

/-- Piecewise-quadratic strain energy density `W(ε)` integrating `stressResponse`. -/
@[expose] def strainEnergy (E₁ E₂ ε₁m ε₂m ε : ℝ) : ℝ :=
  if ε ≤ ε₁m then (1 / 2 : ℝ) * E₁ * ε ^ 2
  else if ε ≤ ε₂m then
    -(1 / 2 : ℝ) * euParam E₁ E₂ ε₁m ε₂m * (ε ^ 2 - ε₁m ^ 2) +
      cuParam E₁ E₂ ε₁m ε₂m * (ε - ε₁m) + (1 / 2 : ℝ) * E₁ * ε₁m ^ 2
  else (1 / 2 : ℝ) * E₂ * ε ^ 2 + deltaPsi E₁ E₂ ε₁m ε₂m

/-- Definitional formula for `Papers.arxiv_2111_11648.strainEnergy`. -/
theorem strainEnergy_def (E₁ E₂ ε₁m ε₂m ε : ℝ) :
    strainEnergy E₁ E₂ ε₁m ε₂m ε =
      if ε ≤ ε₁m then (1 / 2 : ℝ) * E₁ * ε ^ 2
      else if ε ≤ ε₂m then
        -(1 / 2 : ℝ) * euParam E₁ E₂ ε₁m ε₂m * (ε ^ 2 - ε₁m ^ 2) +
          cuParam E₁ E₂ ε₁m ε₂m * (ε - ε₁m) + (1 / 2 : ℝ) * E₁ * ε₁m ^ 2
      else (1 / 2 : ℝ) * E₂ * ε ^ 2 + deltaPsi E₁ E₂ ε₁m ε₂m := rfl

/-- Stress response on the phase-1 branch `ε ≤ ε₁m`. -/
theorem stressResponse_of_le {E₁ E₂ ε₁m ε₂m ε : ℝ} (h : ε ≤ ε₁m) :
    stressResponse E₁ E₂ ε₁m ε₂m ε = E₁ * ε := by
  simp only [stressResponse_def, h, ↓reduceIte]

/-- Stress response on the spinodal branch `ε₁m < ε ≤ ε₂m`. -/
theorem stressResponse_of_mem_Ioc {E₁ E₂ ε₁m ε₂m ε : ℝ} (h₁ : ε₁m < ε) (h₂ : ε ≤ ε₂m) :
    stressResponse E₁ E₂ ε₁m ε₂m ε =
      -euParam E₁ E₂ ε₁m ε₂m * ε + cuParam E₁ E₂ ε₁m ε₂m := by
  have h1' : ¬ ε ≤ ε₁m := not_le.mpr h₁
  simp only [stressResponse_def, h1', h₂, ↓reduceIte]

/-- Stress response on the phase-2 branch `ε₂m < ε` when `ε₁m < ε₂m`. -/
theorem stressResponse_of_gt {E₁ E₂ ε₁m ε₂m ε : ℝ} (hε : ε₁m < ε₂m) (h : ε₂m < ε) :
    stressResponse E₁ E₂ ε₁m ε₂m ε = E₂ * ε := by
  have h1' : ¬ ε ≤ ε₁m := not_le.mpr (hε.trans h)
  have h2' : ¬ ε ≤ ε₂m := not_le.mpr h
  simp only [stressResponse_def, h1', h2', ↓reduceIte]

/-- Stress response at the phase-1 boundary `ε = ε₁m`. -/
theorem stressResponse_at_left (E₁ E₂ ε₁m ε₂m : ℝ) :
    stressResponse E₁ E₂ ε₁m ε₂m ε₁m = E₁ * ε₁m :=
  stressResponse_of_le le_rfl

/-- Stress response at the phase-2 boundary `ε = ε₂m` when `ε₁m < ε₂m`. -/
theorem stressResponse_at_right {E₁ E₂ ε₁m ε₂m : ℝ} (hε : ε₁m < ε₂m) :
    stressResponse E₁ E₂ ε₁m ε₂m ε₂m = E₂ * ε₂m := by
  rw [stressResponse_of_mem_Ioc hε le_rfl, spinodal_at_right hε.ne]

/-- Strain energy on the phase-1 branch `ε ≤ ε₁m`. -/
theorem strainEnergy_of_le {E₁ E₂ ε₁m ε₂m ε : ℝ} (h : ε ≤ ε₁m) :
    strainEnergy E₁ E₂ ε₁m ε₂m ε = (1 / 2 : ℝ) * E₁ * ε ^ 2 := by
  simp only [strainEnergy_def, h, ↓reduceIte]

/-- Strain energy on the spinodal branch `ε₁m < ε ≤ ε₂m`. -/
theorem strainEnergy_of_mem_Ioc {E₁ E₂ ε₁m ε₂m ε : ℝ} (h₁ : ε₁m < ε) (h₂ : ε ≤ ε₂m) :
    strainEnergy E₁ E₂ ε₁m ε₂m ε =
      -(1 / 2 : ℝ) * euParam E₁ E₂ ε₁m ε₂m * (ε ^ 2 - ε₁m ^ 2) +
        cuParam E₁ E₂ ε₁m ε₂m * (ε - ε₁m) + (1 / 2 : ℝ) * E₁ * ε₁m ^ 2 := by
  have h1' : ¬ ε ≤ ε₁m := not_le.mpr h₁
  simp only [strainEnergy_def, h1', h₂, ↓reduceIte]

/-- Strain energy on the phase-2 branch `ε₂m < ε` when `ε₁m < ε₂m`. -/
theorem strainEnergy_of_gt {E₁ E₂ ε₁m ε₂m ε : ℝ} (hε : ε₁m < ε₂m) (h : ε₂m < ε) :
    strainEnergy E₁ E₂ ε₁m ε₂m ε = (1 / 2 : ℝ) * E₂ * ε ^ 2 + deltaPsi E₁ E₂ ε₁m ε₂m := by
  have h1' : ¬ ε ≤ ε₁m := not_le.mpr (hε.trans h)
  have h2' : ¬ ε ≤ ε₂m := not_le.mpr h
  simp only [strainEnergy_def, h1', h2', ↓reduceIte]

/-- At zero strain, the strain energy vanishes whenever `0 ≤ ε₁m`. -/
theorem strainEnergy_zero {E₁ E₂ ε₁m ε₂m : ℝ} (h0 : 0 ≤ ε₁m) :
    strainEnergy E₁ E₂ ε₁m ε₂m 0 = 0 := by
  rw [strainEnergy_of_le h0]
  ring

/-- Strain energy at the phase-1 boundary `ε = ε₁m`. -/
theorem strainEnergy_at_left (E₁ E₂ ε₁m ε₂m : ℝ) :
    strainEnergy E₁ E₂ ε₁m ε₂m ε₁m = (1 / 2 : ℝ) * E₁ * ε₁m ^ 2 :=
  strainEnergy_of_le le_rfl

/-- Strain energy at the phase-2 boundary `ε = ε₂m` when `ε₁m < ε₂m`. -/
theorem strainEnergy_at_right {E₁ E₂ ε₁m ε₂m : ℝ} (hε : ε₁m < ε₂m) :
    strainEnergy E₁ E₂ ε₁m ε₂m ε₂m = (1 / 2 : ℝ) * E₂ * ε₂m ^ 2 + deltaPsi E₁ E₂ ε₁m ε₂m := by
  rw [strainEnergy_of_mem_Ioc hε le_rfl, deltaPsi_def]
  ring

/-- The piecewise-linear stress response is continuous on `ℝ` whenever `ε₁m < ε₂m`. -/
theorem continuous_stressResponse {E₁ E₂ ε₁m ε₂m : ℝ} (hε : ε₁m < ε₂m) :
    Continuous (stressResponse E₁ E₂ ε₁m ε₂m) := by
  let g : ℝ → ℝ := fun ε ↦
    if ε ≤ ε₂m then -euParam E₁ E₂ ε₁m ε₂m * ε + cuParam E₁ E₂ ε₁m ε₂m else E₂ * ε
  have hg : Continuous g := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro ε heq
    rw [heq]
    exact spinodal_at_right hε.ne
  have hmain : stressResponse E₁ E₂ ε₁m ε₂m = fun ε ↦ if ε ≤ ε₁m then E₁ * ε else g ε :=
    funext fun ε ↦ stressResponse_def E₁ E₂ ε₁m ε₂m ε
  rw [hmain]
  refine Continuous.if_le (by fun_prop) hg continuous_id continuous_const ?_
  intro ε heq
  rw [heq]
  simp only [g, hε.le, ↓reduceIte]
  exact (spinodal_at_left hε.ne).symm

/-- For `ε₁m < ε₂m`, the strain energy `strainEnergy` has derivative `stressResponse` everywhere
on `ℝ`. -/
theorem hasDerivAt_strainEnergy {E₁ E₂ ε₁m ε₂m : ℝ} (hε : ε₁m < ε₂m) (ε : ℝ) :
    HasDerivAt (strainEnergy E₁ E₂ ε₁m ε₂m) (stressResponse E₁ E₂ ε₁m ε₂m ε) ε := by
  let W₁ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * E₁ * x ^ 2
  let Wm : ℝ → ℝ := fun x ↦
    -(1 / 2 : ℝ) * euParam E₁ E₂ ε₁m ε₂m * (x ^ 2 - ε₁m ^ 2) +
      cuParam E₁ E₂ ε₁m ε₂m * (x - ε₁m) + (1 / 2 : ℝ) * E₁ * ε₁m ^ 2
  let W₂ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * E₂ * x ^ 2 + deltaPsi E₁ E₂ ε₁m ε₂m
  have hW₁ : ∀ x, HasDerivAt W₁ (E₁ * x) x := fun x ↦ by
    convert ((hasDerivAt_pow 2 x).const_mul ((1 / 2 : ℝ) * E₁)) using 1
    simp only [Nat.cast_ofNat]
    ring
  have hWm : ∀ x, HasDerivAt Wm (-euParam E₁ E₂ ε₁m ε₂m * x + cuParam E₁ E₂ ε₁m ε₂m) x :=
    fun x ↦ by
      have h1 : HasDerivAt (fun y ↦ -(1 / 2 : ℝ) * euParam E₁ E₂ ε₁m ε₂m * (y ^ 2 - ε₁m ^ 2))
          (-(1 / 2 : ℝ) * euParam E₁ E₂ ε₁m ε₂m * (2 * x)) x := by
        convert (((hasDerivAt_pow 2 x).sub_const (ε₁m ^ 2)).const_mul
          (-(1 / 2 : ℝ) * euParam E₁ E₂ ε₁m ε₂m)) using 1
        simp only [Nat.cast_ofNat]
        ring
      have h2 : HasDerivAt (fun y ↦ cuParam E₁ E₂ ε₁m ε₂m * (y - ε₁m))
          (cuParam E₁ E₂ ε₁m ε₂m * (1 - 0)) x :=
        ((hasDerivAt_id x).sub (hasDerivAt_const x ε₁m)).const_mul (cuParam E₁ E₂ ε₁m ε₂m)
      convert (h1.add h2).add_const ((1 / 2 : ℝ) * E₁ * ε₁m ^ 2) using 1
      ring
  have hW₂ : ∀ x, HasDerivAt W₂ (E₂ * x) x := fun x ↦ by
    convert (((hasDerivAt_pow 2 x).const_mul ((1 / 2 : ℝ) * E₂)).add_const
      (deltaPsi E₁ E₂ ε₁m ε₂m)) using 1
    simp only [Nat.cast_ofNat]
    ring
  rcases lt_trichotomy ε ε₁m with hlt1 | heq1 | hgt1
  · have hev : strainEnergy E₁ E₂ ε₁m ε₂m =ᶠ[𝓝 ε] W₁ :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt1) fun x hx ↦ strainEnergy_of_le (le_of_lt hx)
    rw [stressResponse_of_le (le_of_lt hlt1)]
    exact (hW₁ ε).congr_of_eventuallyEq hev
  · subst ε
    have hleft : HasDerivWithinAt (strainEnergy E₁ E₂ ε₁m ε₂m) (E₁ * ε₁m) (Iic ε₁m) ε₁m := by
      refine (hW₁ ε₁m).hasDerivWithinAt.congr (fun x hx ↦ strainEnergy_of_le hx) ?_
      exact strainEnergy_at_left E₁ E₂ ε₁m ε₂m
    have hevR : strainEnergy E₁ E₂ ε₁m ε₂m =ᶠ[𝓝[≥] ε₁m] Wm := by
      filter_upwards [Ico_mem_nhdsGE hε] with x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · rw [strainEnergy_at_left]
        dsimp only [Wm]
        ring
      · exact strainEnergy_of_mem_Ioc hgt (le_of_lt hx.2)
    have hright : HasDerivWithinAt (strainEnergy E₁ E₂ ε₁m ε₂m) (E₁ * ε₁m) (Ici ε₁m) ε₁m := by
      have hWm0 := (hWm ε₁m).hasDerivWithinAt (s := Ici ε₁m)
      rw [spinodal_at_left hε.ne] at hWm0
      exact hWm0.congr_of_eventuallyEq hevR
        ((strainEnergy_at_left E₁ E₂ ε₁m ε₂m).trans (by dsimp only [Wm]; ring))
    rw [stressResponse_at_left, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := ε₁m)]
    exact hleft.union hright
  · rcases lt_trichotomy ε ε₂m with hlt2 | heq2 | hgt2
    · have hev : strainEnergy E₁ E₂ ε₁m ε₂m =ᶠ[𝓝 ε] Wm :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt1 hlt2) fun x hx ↦
          strainEnergy_of_mem_Ioc hx.1 (le_of_lt hx.2)
      rw [stressResponse_of_mem_Ioc hgt1 (le_of_lt hlt2)]
      exact (hWm ε).congr_of_eventuallyEq hev
    · subst ε
      have hevL : strainEnergy E₁ E₂ ε₁m ε₂m =ᶠ[𝓝[≤] ε₂m] Wm := by
        filter_upwards [Ioc_mem_nhdsLE hε] with x hx
        exact strainEnergy_of_mem_Ioc hx.1 hx.2
      have hleft : HasDerivWithinAt (strainEnergy E₁ E₂ ε₁m ε₂m) (E₂ * ε₂m) (Iic ε₂m) ε₂m := by
        have hWm2 := (hWm ε₂m).hasDerivWithinAt (s := Iic ε₂m)
        rw [spinodal_at_right hε.ne] at hWm2
        exact hWm2.congr_of_eventuallyEq hevL (by
          rw [strainEnergy_at_right hε, deltaPsi_def]; dsimp only [Wm]; ring)
      have hright : HasDerivWithinAt (strainEnergy E₁ E₂ ε₁m ε₂m) (E₂ * ε₂m) (Ici ε₂m) ε₂m := by
        refine (hW₂ ε₂m).hasDerivWithinAt.congr (fun x hx ↦ ?_) (strainEnergy_at_right hε)
        rcases eq_or_lt_of_le hx with rfl | hgt
        · exact strainEnergy_at_right hε
        · exact strainEnergy_of_gt hε hgt
      rw [stressResponse_at_right hε, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := ε₂m)]
      exact hleft.union hright
    · have hev : strainEnergy E₁ E₂ ε₁m ε₂m =ᶠ[𝓝 ε] W₂ :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt2) fun x hx ↦ strainEnergy_of_gt hε hx
      rw [stressResponse_of_gt hε hgt2]
      exact (hW₂ ε).congr_of_eventuallyEq hev

/-- For `ε₁m < ε₂m`, the strain energy `strainEnergy` is continuous on `ℝ`. -/
theorem continuous_strainEnergy {E₁ E₂ ε₁m ε₂m : ℝ} (hε : ε₁m < ε₂m) :
    Continuous (strainEnergy E₁ E₂ ε₁m ε₂m) :=
  continuous_iff_continuousAt.mpr fun ε ↦ (hasDerivAt_strainEnergy hε ε).continuousAt

/-- For `ε₁m < ε₂m`, `deriv (strainEnergy E₁ E₂ ε₁m ε₂m) ε = stressResponse E₁ E₂ ε₁m ε₂m ε`. -/
theorem deriv_strainEnergy {E₁ E₂ ε₁m ε₂m : ℝ} (hε : ε₁m < ε₂m) (ε : ℝ) :
    deriv (strainEnergy E₁ E₂ ε₁m ε₂m) ε = stressResponse E₁ E₂ ε₁m ε₂m ε :=
  (hasDerivAt_strainEnergy hε ε).deriv

/-- Derivative of `stressResponse` in the phase-1 interior `ε < ε₁m`. -/
theorem hasDerivAt_stressResponse_of_lt {E₁ E₂ ε₁m ε₂m ε : ℝ} (h : ε < ε₁m) :
    HasDerivAt (stressResponse E₁ E₂ ε₁m ε₂m) E₁ ε := by
  have hev : stressResponse E₁ E₂ ε₁m ε₂m =ᶠ[𝓝 ε] fun x ↦ E₁ * x :=
    Filter.eventuallyEq_of_mem (Iio_mem_nhds h) fun x hx ↦ stressResponse_of_le (le_of_lt hx)
  simpa using ((hasDerivAt_id ε).const_mul E₁).congr_of_eventuallyEq hev

/-- Derivative of `stressResponse` in the spinodal interior `ε₁m < ε < ε₂m`. -/
theorem hasDerivAt_stressResponse_of_mem_Ioo {E₁ E₂ ε₁m ε₂m ε : ℝ}
    (h₁ : ε₁m < ε) (h₂ : ε < ε₂m) :
    HasDerivAt (stressResponse E₁ E₂ ε₁m ε₂m) (-euParam E₁ E₂ ε₁m ε₂m) ε := by
  have hev : stressResponse E₁ E₂ ε₁m ε₂m =ᶠ[𝓝 ε]
      fun x ↦ -euParam E₁ E₂ ε₁m ε₂m * x + cuParam E₁ E₂ ε₁m ε₂m :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds h₁ h₂) fun x hx ↦
      stressResponse_of_mem_Ioc hx.1 (le_of_lt hx.2)
  simpa using (((hasDerivAt_id ε).const_mul (-euParam E₁ E₂ ε₁m ε₂m)).add_const
    (cuParam E₁ E₂ ε₁m ε₂m)).congr_of_eventuallyEq hev

/-- Derivative of `stressResponse` in the phase-2 interior `ε₂m < ε` when `ε₁m < ε₂m`. -/
theorem hasDerivAt_stressResponse_of_gt {E₁ E₂ ε₁m ε₂m ε : ℝ} (hε : ε₁m < ε₂m) (h : ε₂m < ε) :
    HasDerivAt (stressResponse E₁ E₂ ε₁m ε₂m) E₂ ε := by
  have hev : stressResponse E₁ E₂ ε₁m ε₂m =ᶠ[𝓝 ε] fun x ↦ E₂ * x :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds h) fun x hx ↦ stressResponse_of_gt hε hx
  simpa using ((hasDerivAt_id ε).const_mul E₂).congr_of_eventuallyEq hev

/-- Second derivative of `strainEnergy` in the phase-1 interior `ε < ε₁m`. -/
theorem deriv_deriv_strainEnergy_of_lt {E₁ E₂ ε₁m ε₂m ε : ℝ} (hε : ε₁m < ε₂m) (h : ε < ε₁m) :
    deriv (deriv (strainEnergy E₁ E₂ ε₁m ε₂m)) ε = E₁ := by
  rw [show deriv (strainEnergy E₁ E₂ ε₁m ε₂m) = stressResponse E₁ E₂ ε₁m ε₂m from
    funext (deriv_strainEnergy hε)]
  exact (hasDerivAt_stressResponse_of_lt h).deriv

/-- Second derivative of `strainEnergy` in the spinodal interior `ε₁m < ε < ε₂m`. -/
theorem deriv_deriv_strainEnergy_of_mem_Ioo {E₁ E₂ ε₁m ε₂m ε : ℝ}
    (hε : ε₁m < ε₂m) (h₁ : ε₁m < ε) (h₂ : ε < ε₂m) :
    deriv (deriv (strainEnergy E₁ E₂ ε₁m ε₂m)) ε = -euParam E₁ E₂ ε₁m ε₂m := by
  rw [show deriv (strainEnergy E₁ E₂ ε₁m ε₂m) = stressResponse E₁ E₂ ε₁m ε₂m from
    funext (deriv_strainEnergy hε)]
  exact (hasDerivAt_stressResponse_of_mem_Ioo h₁ h₂).deriv

/-- Second derivative of `strainEnergy` in the phase-2 interior `ε₂m < ε`. -/
theorem deriv_deriv_strainEnergy_of_gt {E₁ E₂ ε₁m ε₂m ε : ℝ} (hε : ε₁m < ε₂m) (h : ε₂m < ε) :
    deriv (deriv (strainEnergy E₁ E₂ ε₁m ε₂m)) ε = E₂ := by
  rw [show deriv (strainEnergy E₁ E₂ ε₁m ε₂m) = stressResponse E₁ E₂ ε₁m ε₂m from
    funext (deriv_strainEnergy hε)]
  exact (hasDerivAt_stressResponse_of_gt hε h).deriv

/-- Fundamental theorem of calculus for the constitutive response:
`strainEnergy E₁ E₂ ε₁m ε₂m ε = ∫ t in (0 : ℝ)..ε, stressResponse E₁ E₂ ε₁m ε₂m t`
whenever `ε₁m < ε₂m` and `0 ≤ ε₁m`. -/
theorem strainEnergy_eq_integral_stressResponse {E₁ E₂ ε₁m ε₂m : ℝ}
    (hε : ε₁m < ε₂m) (h0 : 0 ≤ ε₁m) (ε : ℝ) :
    strainEnergy E₁ E₂ ε₁m ε₂m ε =
      ∫ t in (0 : ℝ)..ε, stressResponse E₁ E₂ ε₁m ε₂m t := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := strainEnergy E₁ E₂ ε₁m ε₂m) (f' := stressResponse E₁ E₂ ε₁m ε₂m)
    (fun x _ ↦ hasDerivAt_strainEnergy hε x)
    ((continuous_stressResponse hε).intervalIntegrable 0 ε)
  rw [hint, strainEnergy_zero h0, sub_zero]

/-- Positivity of the spinodal softening modulus `euParam` when `ε₁m < ε₂m` and
`E₂ * ε₂m < E₁ * ε₁m`. -/
theorem euParam_pos {E₁ E₂ ε₁m ε₂m : ℝ} (hε : ε₁m < ε₂m) (hσ : E₂ * ε₂m < E₁ * ε₁m) :
    0 < euParam E₁ E₂ ε₁m ε₂m := by
  rw [euParam_def]
  have heq : -(E₁ * ε₁m - E₂ * ε₂m) / (ε₁m - ε₂m) =
      (E₁ * ε₁m - E₂ * ε₂m) / (ε₂m - ε₁m) := by
    have h1 : ε₁m - ε₂m ≠ 0 := sub_ne_zero.mpr hε.ne
    have h2 : ε₂m - ε₁m ≠ 0 := sub_ne_zero.mpr hε.ne'
    field_simp [h1, h2]
    ring
  rw [heq]
  exact div_pos (sub_pos.mpr hσ) (sub_pos.mpr hε)

/-- Non-monotonicity of the constitutive curve on the spinodal interval `[ε₁m, ε₂m]`:
`stressResponse` is strictly antitone on `Icc ε₁m ε₂m` when `ε₁m < ε₂m` and
`E₂ * ε₂m < E₁ * ε₁m`. -/
theorem strictAntiOn_stressResponse_Icc {E₁ E₂ ε₁m ε₂m : ℝ}
    (hε : ε₁m < ε₂m) (hσ : E₂ * ε₂m < E₁ * ε₁m) :
    StrictAntiOn (stressResponse E₁ E₂ ε₁m ε₂m) (Icc ε₁m ε₂m) := by
  have hbranch : ∀ ε ∈ Icc ε₁m ε₂m,
      stressResponse E₁ E₂ ε₁m ε₂m ε =
        -euParam E₁ E₂ ε₁m ε₂m * ε + cuParam E₁ E₂ ε₁m ε₂m := by
    intro ε hmem
    rcases eq_or_lt_of_le hmem.1 with rfl | hgt
    · rw [stressResponse_at_left]
      exact (spinodal_at_left hε.ne).symm
    · exact stressResponse_of_mem_Ioc hgt hmem.2
  have heu : 0 < euParam E₁ E₂ ε₁m ε₂m := euParam_pos hε hσ
  intro a ha b hb hab
  rw [hbranch a ha, hbranch b hb]
  linarith [mul_lt_mul_of_pos_left hab heu]

/-! ### Sonic speeds, Mach number, and interface speed regimes -/

/-- Linearized sonic speed `c = √(E / ρ)` for elastic modulus `E` and mass density `ρ`. -/
@[expose] def sonicSpeed (E ρ : ℝ) : ℝ := Real.sqrt (E / ρ)

/-- Definitional formula for `Papers.arxiv_2111_11648.sonicSpeed`. -/
theorem sonicSpeed_def (E ρ : ℝ) : sonicSpeed E ρ = Real.sqrt (E / ρ) := rfl

/-- Square of the sonic speed `sonicSpeed E ρ ^ 2 = E / ρ` when `0 ≤ E` and `0 < ρ`. -/
theorem sonicSpeed_sq {E ρ : ℝ} (hE : 0 ≤ E) (hρ : 0 < ρ) : sonicSpeed E ρ ^ 2 = E / ρ := by
  rw [sonicSpeed_def, Real.sq_sqrt (div_nonneg hE hρ.le)]

/-- Positivity of the sonic speed `0 < sonicSpeed E ρ` when `0 < E` and `0 < ρ`. -/
theorem sonicSpeed_pos {E ρ : ℝ} (hE : 0 < E) (hρ : 0 < ρ) : 0 < sonicSpeed E ρ := by
  rw [sonicSpeed_def]
  exact Real.sqrt_pos.mpr (div_pos hE hρ)

/-- Strict monotonicity of sonic speed in the elastic modulus: `c₂ < c₁` when `0 ≤ E₂`,
`E₂ < E₁`, and `0 < ρ`. -/
theorem sonicSpeed_lt_sonicSpeed {E₁ E₂ ρ : ℝ}
    (hE₂ : 0 ≤ E₂) (hE : E₂ < E₁) (hρ : 0 < ρ) :
    sonicSpeed E₂ ρ < sonicSpeed E₁ ρ := by
  rw [sonicSpeed_def, sonicSpeed_def]
  exact Real.sqrt_lt_sqrt (div_nonneg hE₂ hρ.le) (div_lt_div_of_pos_right hE hρ)

/-- Phase-2 Mach number `M₂ = sdot / c₂` of an interface moving at speed `sdot`. -/
@[expose] def machNumber (E₂ ρ sdot : ℝ) : ℝ := sdot / sonicSpeed E₂ ρ

/-- Definitional formula for `Papers.arxiv_2111_11648.machNumber`. -/
theorem machNumber_def (E₂ ρ sdot : ℝ) :
    machNumber E₂ ρ sdot = sdot / sonicSpeed E₂ ρ := rfl

/-- Subsonic interface velocity regime `-c₂ < sdot < c₂` with respect to phase 2. -/
@[expose] def IsSubsonicSpeed (E₂ ρ sdot : ℝ) : Prop :=
  -sonicSpeed E₂ ρ < sdot ∧ sdot < sonicSpeed E₂ ρ

/-- Definitional formula for `Papers.arxiv_2111_11648.IsSubsonicSpeed`. -/
theorem isSubsonicSpeed_def (E₂ ρ sdot : ℝ) :
    IsSubsonicSpeed E₂ ρ sdot = (-sonicSpeed E₂ ρ < sdot ∧ sdot < sonicSpeed E₂ ρ) := rfl

/-- Supersonic interface velocity regime `c₂ < sdot < c₁` (supersonic with respect to phase 2
and strictly below the phase-1 sonic barrier). -/
@[expose] def IsSupersonicSpeed (E₁ E₂ ρ sdot : ℝ) : Prop :=
  sonicSpeed E₂ ρ < sdot ∧ sdot < sonicSpeed E₁ ρ

/-- Definitional formula for `Papers.arxiv_2111_11648.IsSupersonicSpeed`. -/
theorem isSupersonicSpeed_def (E₁ E₂ ρ sdot : ℝ) :
    IsSupersonicSpeed E₁ E₂ ρ sdot = (sonicSpeed E₂ ρ < sdot ∧ sdot < sonicSpeed E₁ ρ) := rfl

/-- Characterization of subsonic interface speed in terms of the phase-2 Mach number. -/
theorem isSubsonicSpeed_iff_machNumber {E₂ ρ sdot : ℝ} (hE₂ : 0 < E₂) (hρ : 0 < ρ) :
    IsSubsonicSpeed E₂ ρ sdot ↔
      -1 < machNumber E₂ ρ sdot ∧ machNumber E₂ ρ sdot < 1 := by
  have hc : 0 < sonicSpeed E₂ ρ := sonicSpeed_pos hE₂ hρ
  rw [isSubsonicSpeed_def, machNumber_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (div_lt_one hc).mpr h2⟩
    rw [lt_div_iff₀ hc]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (div_lt_one hc).mp h2⟩
    rw [lt_div_iff₀ hc] at h1
    linarith

/-- Characterization of forward supersonic speed in terms of `sdot ^ 2` when `0 ≤ E₁`,
`0 ≤ E₂`, `0 < ρ`, and `0 ≤ sdot`. -/
theorem isSupersonicSpeed_iff_sq {E₁ E₂ ρ sdot : ℝ}
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hρ : 0 < ρ) (hs : 0 ≤ sdot) :
    IsSupersonicSpeed E₁ E₂ ρ sdot ↔ E₂ / ρ < sdot ^ 2 ∧ sdot ^ 2 < E₁ / ρ := by
  have hc₁ : 0 ≤ sonicSpeed E₁ ρ := Real.sqrt_nonneg _
  have hc₂ : 0 ≤ sonicSpeed E₂ ρ := Real.sqrt_nonneg _
  rw [isSupersonicSpeed_def, ← sonicSpeed_sq hE₂ hρ, ← sonicSpeed_sq hE₁ hρ]
  have h1 : sonicSpeed E₂ ρ < sdot ↔ sonicSpeed E₂ ρ ^ 2 < sdot ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg hc₂, abs_of_nonneg hs]
  have h2 : sdot < sonicSpeed E₁ ρ ↔ sdot ^ 2 < sonicSpeed E₁ ρ ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg hs, abs_of_nonneg hc₁]
  rw [h1, h2]

/-- Squared speed bound relative to sonic speed:
`sdot ^ 2 < sonicSpeed E ρ ^ 2 ↔ -sonicSpeed E ρ < sdot ∧ sdot < sonicSpeed E ρ`. -/
theorem sq_lt_sonicSpeed_sq_iff (E ρ sdot : ℝ) :
    sdot ^ 2 < sonicSpeed E ρ ^ 2 ↔ -sonicSpeed E ρ < sdot ∧ sdot < sonicSpeed E ρ := by
  have hc : 0 ≤ sonicSpeed E ρ := Real.sqrt_nonneg _
  rw [sq_lt_sq, abs_of_nonneg hc, abs_lt]

/-- Characterization of subsonic interface speed in terms of `sdot ^ 2` when `0 ≤ E₂` and
`0 < ρ`. -/
theorem isSubsonicSpeed_iff_sq {E₂ ρ sdot : ℝ} (hE₂ : 0 ≤ E₂) (hρ : 0 < ρ) :
    IsSubsonicSpeed E₂ ρ sdot ↔ sdot ^ 2 < E₂ / ρ := by
  rw [isSubsonicSpeed_def, ← sq_lt_sonicSpeed_sq_iff, sonicSpeed_sq hE₂ hρ]

/-! ### Benchmark parameter verification -/

/-- Benchmark spinodal intercept `cuParam 5 1 1 2 = 8`. -/
theorem cuParam_benchmark : cuParam 5 1 1 2 = 8 := by
  rw [cuParam_def]
  norm_num

/-- Benchmark spinodal modulus `euParam 5 1 1 2 = 3`. -/
theorem euParam_benchmark : euParam 5 1 1 2 = 3 := by
  rw [euParam_def]
  norm_num

/-- Benchmark energy offset `deltaPsi 5 1 1 2 = 4`. -/
theorem deltaPsi_benchmark : deltaPsi 5 1 1 2 = 4 := by
  rw [deltaPsi_eq (by norm_num)]
  norm_num

/-- Benchmark phase-1 sonic speed `sonicSpeed 5 1 = √5`. -/
theorem sonicSpeed_phase1_benchmark : sonicSpeed 5 1 = Real.sqrt 5 := by
  rw [sonicSpeed_def, div_one]

/-- Benchmark phase-2 sonic speed `sonicSpeed 1 1 = 1`. -/
theorem sonicSpeed_phase2_benchmark : sonicSpeed 1 1 = 1 := by
  rw [sonicSpeed_def, div_one, Real.sqrt_one]

/-- Benchmark sonic speed ordering `sonicSpeed 1 1 < sonicSpeed 5 1`. -/
theorem sonicSpeed_benchmark_lt : sonicSpeed 1 1 < sonicSpeed 5 1 :=
  sonicSpeed_lt_sonicSpeed (by norm_num) (by norm_num) one_pos

/-- Benchmark spinodal non-monotonicity on `[1, 2]` for `(E₁, E₂, ε₁m, ε₂m) = (5, 1, 1, 2)`. -/
theorem strictAntiOn_stressResponse_benchmark :
    StrictAntiOn (stressResponse 5 1 1 2) (Icc 1 2) :=
  strictAntiOn_stressResponse_Icc (by norm_num) (by norm_num)

end Papers.arxiv_2111_11648
