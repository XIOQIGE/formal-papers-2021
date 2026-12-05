module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William G. Faris, "The SIR model of an
   epidemic", arXiv:2104.12029, https://arxiv.org/abs/2104.12029. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2104_12029.FinalSize
public import Papers.arxiv_2104_12029.PeakInfection
public import Papers.arxiv_2104_12029.SIModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The Kermack–McKendrick Modified SIR Epidemic Model

This module formalizes the modified SIR epidemic model of William G. Faris,
*The SIR model of an epidemic* (`arXiv:2104.12029v1`), which replaces the standard bilinear
susceptible-infected interaction `r₀ * S * I` with `r₀ * √(2 * S - 1) * I` so that the system
integrates in closed form in terms of hyperbolic tangent and squared hyperbolic secant functions.

## Main declarations

* `modEffectiveRepro`, `modEffectiveRepro_def`, `modEffectiveRepro_eq_one_add`,
  `modEffectiveRepro_eq_mul_sqrt`, `modEffectiveRepro_le`, `sqrt_two_mul_five_eighths_sub_one`:
  the modified effective reproduction number `r₀ * √(2 * S - 1)`, its algebraic rewritings, its
  upper bound `r₀ * S` for `S ≥ 1 / 2`, and the benchmark value at `S = 5 / 8`.
* `IsModifiedSIRSolutionOn`, `isModifiedSIRSolutionOn_iff`: solution predicate for the
  differential equations `dS/dτ = -r₀ √(2 S - 1) I`, `dI/dτ = (r₀ √(2 S - 1) - 1) I`,
  `dR/dτ = I` with conservation `S + I + R = 1` and domain condition `1 / 2 ≤ S`.
* `modEffectiveRepro_sub_one_eq_zero_iff`, `one_half_lt_peak_susceptible`,
  `modSIR_conservation`, `modSIR_quadratic_eq`, `modSIR_logistic_rescaling`: peak susceptible
  threshold `(1 / 2) * (1 + 1 / r₀ ^ 2)`, conservation law along intervals where `1 / 2 < S` on
  the interior, quadratic relation `S = 1 - r₀ * R + (1 / 2) * r₀ ^ 2 * R ^ 2`, and reduction
  to the logistic differential equation.
* `modSIRSusceptibleOfRemoved`, `modSIRSusceptibleOfRemoved_def`, `modSIRInfectedOfRemoved`,
  `modSIRInfectedOfRemoved_def`, `hasDerivAt_modSIRSusceptibleOfRemoved`,
  `hasDerivAt_modSIRInfectedOfRemoved`: phase-plane parameterization of `S` and `I` as quadratic
  functions of `R` and their derivatives `dS/dR` and `dI/dR` on `r₀ * R ≤ 1`.
* `modSIRRemoved`, `modSIRRemoved_def`, `modSIRInfected`, `modSIRInfected_def`,
  `modSIRInfected_eq_sech_sq`, `modSIRSusceptible`, `modSIRSusceptible_def`,
  `modSIRLimitRemoved`, `modSIRLimitRemoved_def`: explicit Kermack–McKendrick `tanh` and `sech²`
  trajectory and limiting removed proportion.
* `modSIRSusceptible_add_infected_add_removed`, `one_half_le_modSIRSusceptible`,
  `one_half_lt_modSIRSusceptible_of_lt`, `modSIRInfected_add_removed_le_one_half`,
  `modSIRRemoved_pos`, `modSIRRemoved_lt_limit`, `modSIRLimitRemoved_le_one_half`:
  conservation, invariant bounds, and `≤ 1 / 2` epidemic caps.
* `hasDerivAt_modSIRRemoved`, `hasDerivAt_modSIRSusceptible_poly`,
  `hasDerivAt_modSIRInfected_poly`, `modSIRInfected_eq_logistic`,
  `isModifiedSIRSolutionOn_preTurn`, `Iic_subset_modSIRPreTurn`,
  `isModifiedSIRSolutionOn_univ`, `eq_modSIRRemoved_of_quadratic_ode`: global polynomial
  differential equations on `ℝ` for all `r₀ > 1`, square-root ODE validity on
  `{τ | r₀ * R τ ≤ 1}` (which contains `(-∞, τStar]`), global square-root ODE validity on `ℝ`
  when `1 < r₀ ≤ 2`, and global uniqueness of the `tanh` solution to the quadratic ODE.
* `modSIRInfected_symm`, `modSIRInfected_reflect`, `strictMonoOn_modSIRInfected_Iic`,
  `strictAntiOn_modSIRInfected_Ici`, `isMaxOn_modSIRInfected_τStar`, `modSIRInfected_at_τStar`,
  `modSIRInfected_lt_one_half`, `mul_modSIRRemoved_at_τStar`, `modSIRSusceptible_at_τStar`:
  symmetry about `τStar`, strict unimodality, global peak values, and strict `< 1 / 2` bound.
* `tendsto_modSIRRemoved_atBot`, `tendsto_modSIRInfected_atBot`,
  `tendsto_modSIRSusceptible_atBot`, `tendsto_modSIRRemoved_atTop`,
  `tendsto_modSIRInfected_atTop`, `tendsto_modSIRSusceptible_atTop`,
  `tendsto_modSIRLimitRemoved_atTop`: asymptotic limits as `τ → -∞`, `τ → +∞`, and `r₀ → +∞`.
* `modSIRLimitRemoved_lt_limitFinalRemoved`, `modSIRLimitRemoved_lt_finalRemoved`,
  `modSIRInfected_at_τStar_lt_peakInfected`: strict comparison showing that the modified SIR
  model predicts strictly smaller final and peak epidemic sizes than the standard SIR model.

## Source correspondence

Formalizes the modified SIR model, effective reproduction number identities, quadratic conservation
law, phase-plane `dS/dR` and `dI/dR` relations, logistic reduction, explicit `tanh` and `sech²`
trajectory and uniqueness, peak values, asymptotic limits, and comparison with the standard SIR
model from the final model section of `sirmodel.tex`
(`arXiv:2104.12029v1`).

## Formalization Notes

When `r₀ > 2`, the limiting removed proportion satisfies
`r₀ * modSIRLimitRemoved r₀ = 2 * (1 - 1 / r₀) > 1`, so past the turning point `r₀ * R τ = 1`
(which occurs after the infection peak `τStar`), the explicit `tanh`/`sech²` trajectory crosses
`S = 1 / 2` tangentially and enters the sign-flipped square-root branch
`dS/dτ = +r₀ * √(2 * S - 1) * I` rather than `dS/dτ = -r₀ * √(2 * S - 1) * I`, and violates
`r₀ * R = 1 - √(2 * S - 1)` (satisfying `r₀ * R = 1 + √(2 * S - 1)` instead). Accordingly,
`isModifiedSIRSolutionOn_preTurn` restricts the square-root ODE system to
`{τ | r₀ * modSIRRemoved r₀ τStar τ ≤ 1}`, while `isModifiedSIRSolutionOn_univ` holds globally on
`ℝ` for `1 < r₀ ≤ 2`. See also `Papers/arxiv_2104_12029/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2104_12029/ErrataAndWitnesses.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_12029

/-! ### Modified effective reproduction number -/

/-- The modified effective reproduction number `r₀ * √(2 * S - 1)` of the Kermack–McKendrick
modified SIR epidemic model. -/
@[expose]
def modEffectiveRepro (r₀ S : ℝ) : ℝ :=
  r₀ * Real.sqrt (2 * S - 1)

/-- Unfolding lemma for `modEffectiveRepro`. -/
@[simp]
theorem modEffectiveRepro_def (r₀ S : ℝ) :
    modEffectiveRepro r₀ S = r₀ * Real.sqrt (2 * S - 1) :=
  rfl

/-- Rewrites the modified effective reproduction number in terms of `S - 1`. -/
theorem modEffectiveRepro_eq_one_add (r₀ S : ℝ) :
    modEffectiveRepro r₀ S = r₀ * Real.sqrt (1 + 2 * (S - 1)) := by
  rw [modEffectiveRepro_def]
  congr 2
  ring

/-- Rewrites `modEffectiveRepro r₀ S` as `r₀ * S * √(1 - ((S - 1) / S) ^ 2)` for `S > 0`. -/
theorem modEffectiveRepro_eq_mul_sqrt (r₀ : ℝ) {S : ℝ} (hS : 0 < S) :
    modEffectiveRepro r₀ S = r₀ * S * Real.sqrt (1 - ((S - 1) / S) ^ 2) := by
  have hne : S ≠ 0 := hS.ne'
  have hrad : 1 - ((S - 1) / S) ^ 2 = (2 * S - 1) * (S⁻¹) ^ 2 := by
    field_simp
    ring
  rw [modEffectiveRepro_def, hrad, Real.sqrt_mul' _ (sq_nonneg S⁻¹),
    Real.sqrt_sq (inv_nonneg.mpr hS.le)]
  calc
    r₀ * Real.sqrt (2 * S - 1) = r₀ * (S * S⁻¹) * Real.sqrt (2 * S - 1) := by
      rw [mul_inv_cancel₀ hne, mul_one]
    _ = r₀ * S * (Real.sqrt (2 * S - 1) * S⁻¹) := by ring

/-- For `r₀ ≥ 0` and `S ≥ 1 / 2`, the modified effective reproduction number is at most `r₀ * S`. -/
theorem modEffectiveRepro_le {r₀ S : ℝ} (hr₀ : 0 ≤ r₀) (hS : 1 / 2 ≤ S) :
    modEffectiveRepro r₀ S ≤ r₀ * S := by
  rw [modEffectiveRepro_def]
  refine mul_le_mul_of_nonneg_left ?_ hr₀
  have hS_nonneg : 0 ≤ S := by linarith
  have hsq : 2 * S - 1 ≤ S ^ 2 := by nlinarith [sq_nonneg (S - 1)]
  calc
    Real.sqrt (2 * S - 1) ≤ Real.sqrt (S ^ 2) := Real.sqrt_le_sqrt hsq
    _ = S := Real.sqrt_sq hS_nonneg

/-- Benchmark evaluation of `√(2 * S - 1)` at `S = 5 / 8`. -/
theorem sqrt_two_mul_five_eighths_sub_one :
    Real.sqrt (2 * (5 / 8) - 1) = 1 / 2 := by
  rw [show (2 : ℝ) * (5 / 8) - 1 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Modified SIR differential equation system and conservation law -/

/-- Solution predicate for the modified SIR differential equation system with basic reproduction
number `r₀` on a set `U ⊆ ℝ`, requiring population conservation `S + I + R = 1`, the domain bound
`1 / 2 ≤ S`, and the three pointwise derivatives on `U`. -/
@[expose]
def IsModifiedSIRSolutionOn (r₀ : ℝ) (S I R : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ τ ∈ U,
    S τ + I τ + R τ = 1 ∧
    1 / 2 ≤ S τ ∧
    HasDerivAt S (-r₀ * Real.sqrt (2 * S τ - 1) * I τ) τ ∧
    HasDerivAt I ((r₀ * Real.sqrt (2 * S τ - 1) - 1) * I τ) τ ∧
    HasDerivAt R (I τ) τ

/-- Unfolding equivalence for `IsModifiedSIRSolutionOn`. -/
theorem isModifiedSIRSolutionOn_iff (r₀ : ℝ) (S I R : ℝ → ℝ) (U : Set ℝ) :
    IsModifiedSIRSolutionOn r₀ S I R U ↔
      ∀ τ ∈ U,
        S τ + I τ + R τ = 1 ∧
        1 / 2 ≤ S τ ∧
        HasDerivAt S (-r₀ * Real.sqrt (2 * S τ - 1) * I τ) τ ∧
        HasDerivAt I ((r₀ * Real.sqrt (2 * S τ - 1) - 1) * I τ) τ ∧
        HasDerivAt R (I τ) τ :=
  Iff.rfl

/-- For `r₀ > 0` and `S ≥ 1 / 2`, the net infection growth factor `r₀ * √(2 * S - 1) - 1`
vanishes if and only if `S = (1 / 2) * (1 + 1 / r₀ ^ 2)`. -/
theorem modEffectiveRepro_sub_one_eq_zero_iff {r₀ S : ℝ} (hr₀ : 0 < r₀) (hS : 1 / 2 ≤ S) :
    r₀ * Real.sqrt (2 * S - 1) - 1 = 0 ↔ S = (1 / 2) * (1 + 1 / r₀ ^ 2) := by
  have hrad : 0 ≤ 2 * S - 1 := by linarith
  have hinv : 0 ≤ 1 / r₀ := div_nonneg zero_le_one hr₀.le
  constructor
  · intro h
    have hsqrt : Real.sqrt (2 * S - 1) = 1 / r₀ := by
      rw [eq_div_iff hr₀.ne', mul_comm]
      linarith
    have hsq : 2 * S - 1 = 1 / r₀ ^ 2 := by
      calc
        2 * S - 1 = Real.sqrt (2 * S - 1) ^ 2 := (Real.sq_sqrt hrad).symm
        _ = (1 / r₀) ^ 2 := by rw [hsqrt]
        _ = 1 / r₀ ^ 2 := by ring
    linarith
  · intro h
    have hsq : 2 * S - 1 = (1 / r₀) ^ 2 := by
      rw [h]
      ring
    rw [hsq, Real.sqrt_sq hinv]
    field_simp [hr₀.ne']
    ring

/-- For `r₀ > 0`, the peak susceptible value `(1 / 2) * (1 + 1 / r₀ ^ 2)` is strictly greater than
`1 / 2`. -/
theorem one_half_lt_peak_susceptible {r₀ : ℝ} (hr₀ : 0 < r₀) :
    1 / 2 < (1 / 2) * (1 + 1 / r₀ ^ 2) := by
  have hpos : 0 < 1 / r₀ ^ 2 := by positivity
  linarith

/-- Conservation law along any closed interval `Icc a b ⊆ U` on whose interior `1 / 2 < S`:
`r₀ * (R τ - R₀) = √(2 * S₀ - 1) - √(2 * S τ - 1)`. -/
theorem modSIR_conservation {r₀ a b S₀ R₀ : ℝ} {S I R : ℝ → ℝ} {U : Set ℝ}
    (hsol : IsModifiedSIRSolutionOn r₀ S I R U) (hsub : Set.Icc a b ⊆ U)
    (ha : a ∈ Set.Icc a b) (hS₀ : S a = S₀) (hR₀ : R a = R₀)
    (hS_gt : ∀ t ∈ Set.Ioo a b, 1 / 2 < S t) {τ : ℝ} (hτ : τ ∈ Set.Icc a b) :
    r₀ * (R τ - R₀) = Real.sqrt (2 * S₀ - 1) - Real.sqrt (2 * S τ - 1) := by
  rcases eq_or_lt_of_le hτ.1 with rfl | haτ
  · rw [hS₀, hR₀, sub_self, mul_zero, sub_self]
  · let F : ℝ → ℝ := fun t ↦ r₀ * (R t - R₀) + Real.sqrt (2 * S t - 1)
    have hIcc : Set.Icc a τ ⊆ Set.Icc a b := Set.Icc_subset_Icc ha.1 hτ.2
    have hS_cont : ContinuousOn S (Set.Icc a τ) := fun t ht ↦
      (hsol t (hsub (hIcc ht))).2.2.1.continuousAt.continuousWithinAt
    have hR_cont : ContinuousOn R (Set.Icc a τ) := fun t ht ↦
      (hsol t (hsub (hIcc ht))).2.2.2.2.continuousAt.continuousWithinAt
    have hF_cont : ContinuousOn F (Set.Icc a τ) := by
      refine (continuousOn_const.mul (hR_cont.sub continuousOn_const)).add ?_
      exact Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_const.mul hS_cont).sub continuousOn_const)
    have hF_deriv : ∀ t ∈ Set.Ioo a τ, HasDerivAt F 0 t := by
      intro t ht
      have htab : t ∈ Set.Ioo a b := ⟨ht.1, ht.2.trans_le hτ.2⟩
      have htU : t ∈ U := hsub (Set.Ioo_subset_Icc_self htab)
      have hSt : 1 / 2 < S t := hS_gt t htab
      have hrad_pos : 0 < 2 * S t - 1 := by linarith
      have hsqrt_ne : Real.sqrt (2 * S t - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hrad_pos
      have hdS := (hsol t htU).2.2.1
      have hdR := (hsol t htU).2.2.2.2
      have hd_sqrt : HasDerivAt (fun x ↦ Real.sqrt (2 * S x - 1)) (-r₀ * I t) t := by
        have hcomp := ((hdS.const_mul 2).sub_const 1).sqrt hrad_pos.ne'
        convert hcomp using 1
        field_simp
      have hdF : HasDerivAt F 0 t := by
        convert ((hdR.sub_const R₀).const_mul r₀).add hd_sqrt using 1
        ring
      exact hdF
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) haτ hF_cont hF_deriv
    have hFaτ : F τ = F a := by
      have hne : τ - a ≠ 0 := sub_ne_zero.mpr haτ.ne'
      have hsub_zero : F τ - F a = 0 := by
        calc
          F τ - F a = ((F τ - F a) / (τ - a)) * (τ - a) := (div_mul_cancel₀ _ hne).symm
          _ = 0 * (τ - a) := by rw [← hc]
          _ = 0 := zero_mul _
      linarith
    have hFa : F a = Real.sqrt (2 * S₀ - 1) := by
      simp [F, hS₀, hR₀]
    have hFτ : F τ = r₀ * (R τ - R₀) + Real.sqrt (2 * S τ - 1) := rfl
    linarith

/-- Quadratic relation between `S` and `R` and polynomial expression for `1 - S - R` whenever
`r₀ * R = 1 - √(2 * S - 1)` and `1 / 2 ≤ S`. -/
theorem modSIR_quadratic_eq {r₀ R S : ℝ}
    (hrel : r₀ * R = 1 - Real.sqrt (2 * S - 1)) (hS : 1 / 2 ≤ S) :
    S = 1 - r₀ * R + (1 / 2) * r₀ ^ 2 * R ^ 2 ∧
      1 - S - R = (r₀ - 1) * R - (1 / 2) * r₀ ^ 2 * R ^ 2 := by
  have hsqrt : Real.sqrt (2 * S - 1) = 1 - r₀ * R := by linarith
  have hsq : 2 * S - 1 = (1 - r₀ * R) ^ 2 := by
    rw [← hsqrt, Real.sq_sqrt (by linarith)]
  have hS_eq : S = 1 - r₀ * R + (1 / 2) * r₀ ^ 2 * R ^ 2 := by linarith
  refine ⟨hS_eq, ?_⟩
  rw [hS_eq]
  ring

/-- Rescaling `R = (2 / r₀) * (1 - 1 / r₀) * Rbar` transforms the quadratic differential equation
`dR/dτ = (r₀ - 1) * R - (1 / 2) * r₀ ^ 2 * R ^ 2` into the logistic equation
`dRbar/dτ = (r₀ - 1) * Rbar * (1 - Rbar)` for `r₀ > 1`. -/
theorem modSIR_logistic_rescaling {r₀ τ : ℝ} (hr₀ : 1 < r₀) {R Rbar : ℝ → ℝ}
    (hR : ∀ t, R t = (2 / r₀) * (1 - 1 / r₀) * Rbar t)
    (hderiv : HasDerivAt R ((r₀ - 1) * R τ - (1 / 2) * r₀ ^ 2 * R τ ^ 2) τ) :
    HasDerivAt Rbar ((r₀ - 1) * Rbar τ * (1 - Rbar τ)) τ := by
  let c : ℝ := (2 / r₀) * (1 - 1 / r₀)
  have hr₀_ne : r₀ ≠ 0 := by linarith
  have hsub_pos : 0 < 1 - 1 / r₀ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hr₀)
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hRbar_eq : Rbar = fun t ↦ c⁻¹ * R t := by
    ext t
    rw [hR t]
    exact (inv_mul_cancel_left₀ hc_pos.ne' (Rbar t)).symm
  have hd : HasDerivAt (fun t ↦ c⁻¹ * R t)
      (c⁻¹ * ((r₀ - 1) * R τ - (1 / 2) * r₀ ^ 2 * R τ ^ 2)) τ :=
    hderiv.const_mul c⁻¹
  have hval : c⁻¹ * ((r₀ - 1) * R τ - (1 / 2) * r₀ ^ 2 * R τ ^ 2) =
      (r₀ - 1) * Rbar τ * (1 - Rbar τ) := by
    rw [hR τ]
    dsimp [c]
    field_simp
  rw [hval, ← hRbar_eq] at hd
  exact hd

/-! ### Phase-plane parameterization in terms of `R` -/

/-- Susceptible proportion `S` expressed quadratically as a function of the removed proportion `R`:
`modSIRSusceptibleOfRemoved r₀ R = 1 - r₀ * R + (1 / 2) * r₀ ^ 2 * R ^ 2`. -/
@[expose]
def modSIRSusceptibleOfRemoved (r₀ R : ℝ) : ℝ :=
  1 - r₀ * R + (1 / 2) * r₀ ^ 2 * R ^ 2

/-- Unfolding lemma for `modSIRSusceptibleOfRemoved`. -/
@[simp]
theorem modSIRSusceptibleOfRemoved_def (r₀ R : ℝ) :
    modSIRSusceptibleOfRemoved r₀ R = 1 - r₀ * R + (1 / 2) * r₀ ^ 2 * R ^ 2 :=
  rfl

/-- Infected proportion `I` expressed quadratically as a function of the removed proportion `R`:
`modSIRInfectedOfRemoved r₀ R = (r₀ - 1) * R - (1 / 2) * r₀ ^ 2 * R ^ 2`. -/
@[expose]
def modSIRInfectedOfRemoved (r₀ R : ℝ) : ℝ :=
  (r₀ - 1) * R - (1 / 2) * r₀ ^ 2 * R ^ 2

/-- Unfolding lemma for `modSIRInfectedOfRemoved`. -/
@[simp]
theorem modSIRInfectedOfRemoved_def (r₀ R : ℝ) :
    modSIRInfectedOfRemoved r₀ R = (r₀ - 1) * R - (1 / 2) * r₀ ^ 2 * R ^ 2 :=
  rfl

/-- Derivative `dS/dR = -r₀ * √(2 * S - 1)` of `modSIRSusceptibleOfRemoved r₀` with respect to `R`
in the pre-turning region `r₀ * R ≤ 1`. -/
theorem hasDerivAt_modSIRSusceptibleOfRemoved {r₀ R : ℝ} (h : r₀ * R ≤ 1) :
    HasDerivAt (modSIRSusceptibleOfRemoved r₀)
      (-r₀ * Real.sqrt (2 * modSIRSusceptibleOfRemoved r₀ R - 1)) R := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - r₀ * x) (-r₀) R := by
    simpa using ((hasDerivAt_id R).const_mul r₀).const_sub 1
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * r₀ ^ 2 * x ^ 2)
      ((1 / 2) * r₀ ^ 2 * ((2 : ℕ) * R ^ (2 - 1) * 1)) R :=
    ((hasDerivAt_id R).pow 2).const_mul ((1 / 2) * r₀ ^ 2)
  have hsqrt : Real.sqrt (2 * modSIRSusceptibleOfRemoved r₀ R - 1) = 1 - r₀ * R := by
    rw [modSIRSusceptibleOfRemoved_def]
    have hsq : 2 * (1 - r₀ * R + (1 / 2) * r₀ ^ 2 * R ^ 2) - 1 = (1 - r₀ * R) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith : 0 ≤ 1 - r₀ * R)]
  rw [hsqrt]
  have hfn : modSIRSusceptibleOfRemoved r₀ =
      fun x : ℝ ↦ (1 - r₀ * x) + (1 / 2) * r₀ ^ 2 * x ^ 2 :=
    rfl
  rw [hfn]
  refine (h1.add h2).congr_deriv ?_
  simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

/-- Derivative `dI/dR = r₀ * √(2 * S - 1) - 1` of `modSIRInfectedOfRemoved r₀` with respect to `R`
in the pre-turning region `r₀ * R ≤ 1`. -/
theorem hasDerivAt_modSIRInfectedOfRemoved {r₀ R : ℝ} (h : r₀ * R ≤ 1) :
    HasDerivAt (modSIRInfectedOfRemoved r₀)
      (r₀ * Real.sqrt (2 * modSIRSusceptibleOfRemoved r₀ R - 1) - 1) R := by
  have hfn : modSIRInfectedOfRemoved r₀ =
      fun x : ℝ ↦ 1 - modSIRSusceptibleOfRemoved r₀ x - x := by
    ext x
    simp only [modSIRInfectedOfRemoved_def, modSIRSusceptibleOfRemoved_def]
    ring
  rw [hfn]
  have hd := ((hasDerivAt_const R 1).sub (hasDerivAt_modSIRSusceptibleOfRemoved h)).sub
    (hasDerivAt_id R)
  refine hd.congr_deriv ?_
  ring

/-! ### Explicit Kermack–McKendrick `tanh` and `sech²` trajectory -/

/-- Explicit removed proportion `R(τ)` in the Kermack–McKendrick modified SIR solution,
parameterized by `r₀`, peak time `τStar`, and time `τ`. -/
@[expose]
def modSIRRemoved (r₀ τStar τ : ℝ) : ℝ :=
  (1 / r₀) * (1 - 1 / r₀) * (1 + Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar)))

/-- Unfolding lemma for `modSIRRemoved`. -/
theorem modSIRRemoved_def (r₀ τStar τ : ℝ) :
    modSIRRemoved r₀ τStar τ =
      (1 / r₀) * (1 - 1 / r₀) * (1 + Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar))) :=
  rfl

/-- Explicit infected proportion `I(τ)` in the Kermack–McKendrick modified SIR solution,
given by a squared hyperbolic secant profile centered at `τStar`. -/
@[expose]
def modSIRInfected (r₀ τStar τ : ℝ) : ℝ :=
  (1 / 2) * (1 - 1 / r₀) ^ 2 * (Real.cosh ((1 / 2) * (r₀ - 1) * (τ - τStar)))⁻¹ ^ 2

/-- Unfolding lemma for `modSIRInfected`. -/
theorem modSIRInfected_def (r₀ τStar τ : ℝ) :
    modSIRInfected r₀ τStar τ =
      (1 / 2) * (1 - 1 / r₀) ^ 2 * (Real.cosh ((1 / 2) * (r₀ - 1) * (τ - τStar)))⁻¹ ^ 2 :=
  rfl

/-- Canonical `Real.sech` form of the explicit infected proportion `modSIRInfected r₀ τStar τ`. -/
theorem modSIRInfected_eq_sech_sq (r₀ τStar τ : ℝ) :
    modSIRInfected r₀ τStar τ =
      (1 / 2) * (1 - 1 / r₀) ^ 2 * Real.sech ((1 / 2) * (r₀ - 1) * (τ - τStar)) ^ 2 := by
  rw [modSIRInfected_def, Real.sech_def]

/-- Explicit susceptible proportion `S(τ)` in the Kermack–McKendrick modified SIR solution,
defined quadratically from `modSIRRemoved r₀ τStar τ`. -/
@[expose]
def modSIRSusceptible (r₀ τStar τ : ℝ) : ℝ :=
  1 - r₀ * modSIRRemoved r₀ τStar τ + (1 / 2) * r₀ ^ 2 * (modSIRRemoved r₀ τStar τ) ^ 2

/-- Unfolding lemma for `modSIRSusceptible`. -/
theorem modSIRSusceptible_def (r₀ τStar τ : ℝ) :
    modSIRSusceptible r₀ τStar τ =
      1 - r₀ * modSIRRemoved r₀ τStar τ + (1 / 2) * r₀ ^ 2 * (modSIRRemoved r₀ τStar τ) ^ 2 :=
  rfl

/-- Asymptotic limit `(2 / r₀) * (1 - 1 / r₀)` of the removed proportion as `τ → +∞`. -/
@[expose]
def modSIRLimitRemoved (r₀ : ℝ) : ℝ :=
  (2 / r₀) * (1 - 1 / r₀)

/-- Unfolding lemma for `modSIRLimitRemoved`. -/
theorem modSIRLimitRemoved_def (r₀ : ℝ) :
    modSIRLimitRemoved r₀ = (2 / r₀) * (1 - 1 / r₀) :=
  rfl

/-- Population conservation `S(τ) + I(τ) + R(τ) = 1` for the explicit Kermack–McKendrick
trajectory whenever `r₀ ≠ 0`. -/
theorem modSIRSusceptible_add_infected_add_removed {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (τStar τ : ℝ) :
    modSIRSusceptible r₀ τStar τ + modSIRInfected r₀ τStar τ + modSIRRemoved r₀ τStar τ = 1 := by
  let u : ℝ := (1 / 2) * (r₀ - 1) * (τ - τStar)
  have htanh : 1 - Real.tanh u ^ 2 = (Real.cosh u)⁻¹ ^ 2 := by
    rw [Real.one_sub_tanh_sq u, one_div, inv_pow]
  rw [modSIRSusceptible_def, modSIRInfected_def, modSIRRemoved_def]
  change 1 - r₀ * ((1 / r₀) * (1 - 1 / r₀) * (1 + Real.tanh u)) +
      (1 / 2) * r₀ ^ 2 * ((1 / r₀) * (1 - 1 / r₀) * (1 + Real.tanh u)) ^ 2 +
      (1 / 2) * (1 - 1 / r₀) ^ 2 * (Real.cosh u)⁻¹ ^ 2 +
      (1 / r₀) * (1 - 1 / r₀) * (1 + Real.tanh u) = 1
  rw [← htanh]
  field_simp
  ring

/-- The explicit susceptible proportion satisfies `1 / 2 ≤ S(τ)` for all `τ : ℝ`. -/
theorem one_half_le_modSIRSusceptible (r₀ τStar τ : ℝ) :
    1 / 2 ≤ modSIRSusceptible r₀ τStar τ := by
  rw [modSIRSusceptible_def]
  have hsq : 0 ≤ (1 - r₀ * modSIRRemoved r₀ τStar τ) ^ 2 := sq_nonneg _
  linarith

/-- Whenever `r₀ * modSIRRemoved r₀ τStar τ < 1`, the susceptible proportion satisfies the strict
bound `1 / 2 < modSIRSusceptible r₀ τStar τ`. -/
theorem one_half_lt_modSIRSusceptible_of_lt {r₀ τStar τ : ℝ}
    (h : r₀ * modSIRRemoved r₀ τStar τ < 1) :
    1 / 2 < modSIRSusceptible r₀ τStar τ := by
  rw [modSIRSusceptible_def]
  have hsq : 0 < (1 - r₀ * modSIRRemoved r₀ τStar τ) ^ 2 := sq_pos_of_pos (by linarith)
  linarith

/-- Total proportion ever or currently infected `I(τ) + R(τ)` never exceeds `1 / 2` when
`r₀ ≠ 0`. -/
theorem modSIRInfected_add_removed_le_one_half {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (τStar τ : ℝ) :
    modSIRInfected r₀ τStar τ + modSIRRemoved r₀ τStar τ ≤ 1 / 2 := by
  have hsum := modSIRSusceptible_add_infected_add_removed hr₀ τStar τ
  have hS := one_half_le_modSIRSusceptible r₀ τStar τ
  linarith

/-- For `r₀ > 1`, the explicit removed proportion `modSIRRemoved r₀ τStar τ` is strictly
positive for all `τ : ℝ`. -/
theorem modSIRRemoved_pos {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar τ : ℝ) :
    0 < modSIRRemoved r₀ τStar τ := by
  rw [modSIRRemoved_def]
  have hc : 0 < (1 / r₀) * (1 - 1 / r₀) := by
    have h1 : 1 / r₀ < 1 := (div_lt_one (by linarith)).mpr hr₀
    positivity
  have ht : 0 < 1 + Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar)) := by
    linarith [Real.neg_one_lt_tanh ((1 / 2) * (r₀ - 1) * (τ - τStar))]
  exact mul_pos hc ht

/-- For `r₀ > 1`, the explicit removed proportion is strictly below `modSIRLimitRemoved r₀` for
all `τ : ℝ`. -/
theorem modSIRRemoved_lt_limit {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar τ : ℝ) :
    modSIRRemoved r₀ τStar τ < modSIRLimitRemoved r₀ := by
  rw [modSIRRemoved_def, modSIRLimitRemoved_def]
  have hc : 0 < (1 / r₀) * (1 - 1 / r₀) := by
    have h1 : 1 / r₀ < 1 := (div_lt_one (by linarith)).mpr hr₀
    positivity
  have ht : 1 + Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar)) < 2 := by
    linarith [Real.tanh_lt_one ((1 / 2) * (r₀ - 1) * (τ - τStar))]
  calc
    (1 / r₀) * (1 - 1 / r₀) * (1 + Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar)))
      < (1 / r₀) * (1 - 1 / r₀) * 2 := mul_lt_mul_of_pos_left ht hc
    _ = (2 / r₀) * (1 - 1 / r₀) := by ring

/-- For `r₀ > 0`, the limiting removed proportion `modSIRLimitRemoved r₀` never exceeds `1 / 2`. -/
theorem modSIRLimitRemoved_le_one_half {r₀ : ℝ} (hr₀ : 0 < r₀) :
    modSIRLimitRemoved r₀ ≤ 1 / 2 := by
  rw [modSIRLimitRemoved_def]
  have hdiff : 1 / 2 - (2 / r₀) * (1 - 1 / r₀) = (r₀ - 2) ^ 2 / (2 * r₀ ^ 2) := by
    field_simp [hr₀.ne']
    ring
  have hnonneg : 0 ≤ 1 / 2 - (2 / r₀) * (1 - 1 / r₀) := by
    rw [hdiff]
    positivity
  linarith

/-! ### Derivatives and ODE verification for the explicit trajectory -/

/-- For all `r₀ > 1`, the explicit removed proportion `modSIRRemoved r₀ τStar` has derivative
`modSIRInfected r₀ τStar τ` at every `τ : ℝ`. -/
theorem hasDerivAt_modSIRRemoved {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar τ : ℝ) :
    HasDerivAt (modSIRRemoved r₀ τStar) (modSIRInfected r₀ τStar τ) τ := by
  have hr₀_ne : r₀ ≠ 0 := by linarith
  have hu : HasDerivAt (fun t ↦ (1 / 2) * (r₀ - 1) * (t - τStar)) ((1 / 2) * (r₀ - 1)) τ := by
    simpa using ((hasDerivAt_id τ).sub_const τStar).const_mul ((1 / 2) * (r₀ - 1))
  have htanh : HasDerivAt (fun t ↦ 1 + Real.tanh ((1 / 2) * (r₀ - 1) * (t - τStar)))
      ((1 / Real.cosh ((1 / 2) * (r₀ - 1) * (τ - τStar)) ^ 2) * ((1 / 2) * (r₀ - 1))) τ := by
    simpa using ((Real.hasDerivAt_tanh _).comp τ hu).const_add 1
  have hR : HasDerivAt (modSIRRemoved r₀ τStar)
      ((1 / r₀) * (1 - 1 / r₀) *
        ((1 / Real.cosh ((1 / 2) * (r₀ - 1) * (τ - τStar)) ^ 2) * ((1 / 2) * (r₀ - 1)))) τ := by
    have hfn : modSIRRemoved r₀ τStar =
        fun t ↦ (1 / r₀) * (1 - 1 / r₀) *
          (1 + Real.tanh ((1 / 2) * (r₀ - 1) * (t - τStar))) :=
      rfl
    rw [hfn]
    simpa using htanh.const_mul ((1 / r₀) * (1 - 1 / r₀))
  have hval : (1 / r₀) * (1 - 1 / r₀) *
      ((1 / Real.cosh ((1 / 2) * (r₀ - 1) * (τ - τStar)) ^ 2) * ((1 / 2) * (r₀ - 1))) =
      modSIRInfected r₀ τStar τ := by
    rw [modSIRInfected_def]
    field_simp
  rwa [hval] at hR

/-- Global polynomial ODE for `modSIRSusceptible r₀ τStar` on `ℝ` for all `r₀ > 1`. -/
theorem hasDerivAt_modSIRSusceptible_poly {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar τ : ℝ) :
    HasDerivAt (modSIRSusceptible r₀ τStar)
      (-r₀ * (1 - r₀ * modSIRRemoved r₀ τStar τ) * modSIRInfected r₀ τStar τ) τ := by
  have hR := hasDerivAt_modSIRRemoved hr₀ τStar τ
  have h1 : HasDerivAt (fun t ↦ 1 - r₀ * modSIRRemoved r₀ τStar t)
      (-r₀ * modSIRInfected r₀ τStar τ) τ := by
    simpa using (hR.const_mul r₀).const_sub 1
  have h2 : HasDerivAt (fun t ↦ (1 / 2) * r₀ ^ 2 * (modSIRRemoved r₀ τStar t) ^ 2)
      ((1 / 2) * r₀ ^ 2 * (2 * modSIRRemoved r₀ τStar τ * modSIRInfected r₀ τStar τ)) τ := by
    simpa using (hR.pow 2).const_mul ((1 / 2) * r₀ ^ 2)
  have hfn : modSIRSusceptible r₀ τStar =
      fun t ↦ (1 - r₀ * modSIRRemoved r₀ τStar t) +
        (1 / 2) * r₀ ^ 2 * (modSIRRemoved r₀ τStar t) ^ 2 :=
    rfl
  rw [hfn]
  convert h1.add h2 using 1
  ring

/-- Global polynomial ODE for `modSIRInfected r₀ τStar` on `ℝ` for all `r₀ > 1`. -/
theorem hasDerivAt_modSIRInfected_poly {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar τ : ℝ) :
    HasDerivAt (modSIRInfected r₀ τStar)
      ((r₀ * (1 - r₀ * modSIRRemoved r₀ τStar τ) - 1) * modSIRInfected r₀ τStar τ) τ := by
  have hr₀_ne : r₀ ≠ 0 := by linarith
  have hI_eq : modSIRInfected r₀ τStar =
      fun t ↦ 1 - modSIRSusceptible r₀ τStar t - modSIRRemoved r₀ τStar t := by
    ext t
    linarith [modSIRSusceptible_add_infected_add_removed hr₀_ne τStar t]
  have hS := hasDerivAt_modSIRSusceptible_poly hr₀ τStar τ
  have hR := hasDerivAt_modSIRRemoved hr₀ τStar τ
  have hd := (hS.const_sub 1).sub hR
  have hval : -(-r₀ * (1 - r₀ * modSIRRemoved r₀ τStar τ) * modSIRInfected r₀ τStar τ) -
      modSIRInfected r₀ τStar τ =
      (r₀ * (1 - r₀ * modSIRRemoved r₀ τStar τ) - 1) * modSIRInfected r₀ τStar τ := by
    ring
  rw [hval] at hd
  have hfn : (fun x ↦ 1 - modSIRSusceptible r₀ τStar x) - modSIRRemoved r₀ τStar =
      modSIRInfected r₀ τStar :=
    hI_eq.symm
  rwa [hfn] at hd

/-- Expresses `modSIRInfected r₀ τStar τ` as the logistic quadratic polynomial in
`modSIRRemoved r₀ τStar τ` when `r₀ ≠ 0`. -/
theorem modSIRInfected_eq_logistic {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (τStar τ : ℝ) :
    modSIRInfected r₀ τStar τ =
      (r₀ - 1) * modSIRRemoved r₀ τStar τ - (1 / 2) * r₀ ^ 2 * (modSIRRemoved r₀ τStar τ) ^ 2 := by
  have hsum := modSIRSusceptible_add_infected_add_removed hr₀ τStar τ
  rw [modSIRSusceptible_def] at hsum
  linarith

/-- For all `r₀ > 1`, the explicit Kermack–McKendrick trajectory is a solution of the modified
SIR square-root system on the pre-turning region `{τ | r₀ * modSIRRemoved r₀ τStar τ ≤ 1}`. -/
theorem isModifiedSIRSolutionOn_preTurn {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar : ℝ) :
    IsModifiedSIRSolutionOn r₀ (modSIRSusceptible r₀ τStar) (modSIRInfected r₀ τStar)
      (modSIRRemoved r₀ τStar) {τ | r₀ * modSIRRemoved r₀ τStar τ ≤ 1} := by
  intro τ hτ
  rw [Set.mem_ofPred] at hτ
  have hr₀_ne : r₀ ≠ 0 := by linarith
  have hsqrt : Real.sqrt (2 * modSIRSusceptible r₀ τStar τ - 1) =
      1 - r₀ * modSIRRemoved r₀ τStar τ := by
    rw [modSIRSusceptible_def]
    have hsq : 2 * (1 - r₀ * modSIRRemoved r₀ τStar τ +
        (1 / 2) * r₀ ^ 2 * (modSIRRemoved r₀ τStar τ) ^ 2) - 1 =
        (1 - r₀ * modSIRRemoved r₀ τStar τ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith : 0 ≤ 1 - r₀ * modSIRRemoved r₀ τStar τ)]
  refine ⟨modSIRSusceptible_add_infected_add_removed hr₀_ne τStar τ,
    one_half_le_modSIRSusceptible r₀ τStar τ, ?_, ?_, hasDerivAt_modSIRRemoved hr₀ τStar τ⟩
  · rw [hsqrt]
    exact hasDerivAt_modSIRSusceptible_poly hr₀ τStar τ
  · rw [hsqrt]
    exact hasDerivAt_modSIRInfected_poly hr₀ τStar τ

/-- For `r₀ > 1`, the half-line `(-∞, τStar]` is contained in `{τ | r₀ * R(τ) ≤ 1}`. -/
theorem Iic_subset_modSIRPreTurn {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar : ℝ) :
    Set.Iic τStar ⊆ {τ | r₀ * modSIRRemoved r₀ τStar τ ≤ 1} := by
  intro τ hτ
  rw [Set.mem_Iic] at hτ
  rw [Set.mem_ofPred, modSIRRemoved_def]
  have hr₀_ne : r₀ ≠ 0 := by linarith
  have harg : (1 / 2) * (r₀ - 1) * (τ - τStar) ≤ 0 := by nlinarith
  have htanh : Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar)) ≤ 0 := by
    simpa only [Real.tanh_zero] using Real.tanh_strictMono.monotone harg
  have hfac : 0 ≤ 1 - 1 / r₀ := by
    have h1 : 1 / r₀ ≤ 1 := (div_le_one (by linarith)).mpr hr₀.le
    linarith
  calc
    r₀ * ((1 / r₀) * (1 - 1 / r₀) * (1 + Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar))))
      = (1 - 1 / r₀) * (1 + Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar))) := by
        field_simp
    _ ≤ (1 - 1 / r₀) * 1 := mul_le_mul_of_nonneg_left (by linarith) hfac
    _ ≤ 1 := by
        have hpos : 0 ≤ 1 / r₀ := by positivity
        linarith

/-- When `1 < r₀` and `r₀ ≤ 2`, the explicit Kermack–McKendrick trajectory is a global solution
of the modified SIR square-root system on all of `ℝ` (`Set.univ`). -/
theorem isModifiedSIRSolutionOn_univ {r₀ : ℝ} (hr₀ : 1 < r₀) (hr₀_le : r₀ ≤ 2) (τStar : ℝ) :
    IsModifiedSIRSolutionOn r₀ (modSIRSusceptible r₀ τStar) (modSIRInfected r₀ τStar)
      (modSIRRemoved r₀ τStar) Set.univ := by
  have hsub : Set.univ ⊆ {τ | r₀ * modSIRRemoved r₀ τStar τ ≤ 1} := by
    intro τ _
    rw [Set.mem_ofPred, modSIRRemoved_def]
    have hr₀_ne : r₀ ≠ 0 := by linarith
    have hfac : 0 ≤ 1 - 1 / r₀ := by
      have h1 : 1 / r₀ ≤ 1 := (div_le_one (by linarith)).mpr hr₀.le
      linarith
    have htanh : 1 + Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar)) ≤ 2 := by
      linarith [Real.tanh_lt_one ((1 / 2) * (r₀ - 1) * (τ - τStar))]
    have htwo : 2 * (1 - 1 / r₀) ≤ 1 := by
      have hdiv : 1 ≤ 2 / r₀ := (one_le_div (by linarith)).mpr hr₀_le
      linarith [show 2 * (1 - 1 / r₀) = 2 - 2 / r₀ by ring]
    calc
      r₀ * ((1 / r₀) * (1 - 1 / r₀) * (1 + Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar))))
        = (1 - 1 / r₀) * (1 + Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar))) := by
          field_simp
      _ ≤ (1 - 1 / r₀) * 2 := mul_le_mul_of_nonneg_left htanh hfac
      _ ≤ 1 := by linarith
  intro τ hτ
  exact isModifiedSIRSolutionOn_preTurn hr₀ τStar τ (hsub hτ)

/-- Global uniqueness of the Kermack–McKendrick `tanh` solution for `r₀ > 1`: any global
solution `R : ℝ → ℝ` on `ℝ` to `dR/dτ = (r₀ - 1) * R - (1 / 2) * r₀ ^ 2 * R ^ 2` passing
through the midpoint value `R τStar = (1 / r₀) * (1 - 1 / r₀)` coincides identically with
`modSIRRemoved r₀ τStar`. -/
theorem eq_modSIRRemoved_of_quadratic_ode {r₀ τStar : ℝ} (hr₀ : 1 < r₀) {R : ℝ → ℝ}
    (hderiv : ∀ τ, HasDerivAt R ((r₀ - 1) * R τ - (1 / 2) * r₀ ^ 2 * R τ ^ 2) τ)
    (hmid : R τStar = (1 / r₀) * (1 - 1 / r₀)) :
    R = modSIRRemoved r₀ τStar := by
  let c : ℝ := (2 / r₀) * (1 - 1 / r₀)
  have hr₀_ne : r₀ ≠ 0 := by linarith
  have hsub_pos : 0 < 1 - 1 / r₀ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hr₀)
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  let Rbar : ℝ → ℝ := fun τ ↦ c⁻¹ * R τ
  let Sbar : ℝ → ℝ := fun τ ↦ 1 - Rbar τ
  have hR_rescaled : ∀ t, R t = c * Rbar t := fun t ↦
    (mul_inv_cancel_left₀ hc_pos.ne' (R t)).symm
  have hSI : IsSISolution (r₀ - 1) Sbar Rbar := by
    intro τ
    have hdRbar : HasDerivAt Rbar ((r₀ - 1) * Rbar τ * (1 - Rbar τ)) τ :=
      modSIR_logistic_rescaling hr₀ hR_rescaled (hderiv τ)
    have hdRbar' : HasDerivAt Rbar ((r₀ - 1) * Sbar τ * Rbar τ) τ := by
      refine hdRbar.congr_deriv ?_
      simp only [Sbar]
      ring
    have hdSbar : HasDerivAt Sbar (-(r₀ - 1) * Sbar τ * Rbar τ) τ := by
      refine ((hasDerivAt_const τ (1 : ℝ)).sub hdRbar').congr_deriv ?_
      ring
    refine ⟨?_, hdSbar, hdRbar'⟩
    simp only [Sbar]
    ring
  have hRbar_mid : Rbar τStar = 1 / 2 := by
    simp only [Rbar, hmid, c]
    field_simp
  have hRbar_eq : Rbar = siInfected (r₀ - 1) τStar :=
    (eq_siInfected_of_isSISolution hSI hRbar_mid).1
  ext τ
  calc
    R τ = c * Rbar τ := hR_rescaled τ
    _ = c * siInfected (r₀ - 1) τStar τ := by rw [hRbar_eq]
    _ = modSIRRemoved r₀ τStar τ := by
      simp only [c, siInfected_def, modSIRRemoved_def]
      ring

/-! ### Symmetry, peak values, and unimodality of `modSIRInfected` -/

/-- Symmetry of the infected proportion `modSIRInfected r₀ τStar` about `τStar`:
`I(τStar - δ) = I(τStar + δ)`. -/
theorem modSIRInfected_symm (r₀ τStar δ : ℝ) :
    modSIRInfected r₀ τStar (τStar - δ) = modSIRInfected r₀ τStar (τStar + δ) := by
  rw [modSIRInfected_def, modSIRInfected_def]
  have harg : (1 / 2) * (r₀ - 1) * (τStar - δ - τStar) =
      -((1 / 2) * (r₀ - 1) * (τStar + δ - τStar)) := by ring
  rw [harg, Real.cosh_neg]

/-- Reflection form of symmetry of `modSIRInfected r₀ τStar` about `τStar`:
`I(2 * τStar - τ) = I(τ)`. -/
theorem modSIRInfected_reflect (r₀ τStar τ : ℝ) :
    modSIRInfected r₀ τStar (2 * τStar - τ) = modSIRInfected r₀ τStar τ := by
  rw [show 2 * τStar - τ = τStar - (τ - τStar) by ring, modSIRInfected_symm]
  congr 1
  ring

private lemma modSIRInfected_lt_of_abs_lt {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar τ₁ τ₂ : ℝ)
    (habs : |(1 / 2) * (r₀ - 1) * (τ₂ - τStar)| < |(1 / 2) * (r₀ - 1) * (τ₁ - τStar)|) :
    modSIRInfected r₀ τStar τ₁ < modSIRInfected r₀ τStar τ₂ := by
  rw [modSIRInfected_def, modSIRInfected_def]
  have hcosh : Real.cosh ((1 / 2) * (r₀ - 1) * (τ₂ - τStar)) <
      Real.cosh ((1 / 2) * (r₀ - 1) * (τ₁ - τStar)) :=
    Real.cosh_lt_cosh.mpr habs
  have hsq : Real.cosh ((1 / 2) * (r₀ - 1) * (τ₂ - τStar)) ^ 2 <
      Real.cosh ((1 / 2) * (r₀ - 1) * (τ₁ - τStar)) ^ 2 :=
    sq_lt_sq' (by linarith [Real.cosh_pos ((1 / 2) * (r₀ - 1) * (τ₂ - τStar))]) hcosh
  have hinv : (Real.cosh ((1 / 2) * (r₀ - 1) * (τ₁ - τStar)))⁻¹ ^ 2 <
      (Real.cosh ((1 / 2) * (r₀ - 1) * (τ₂ - τStar)))⁻¹ ^ 2 := by
    rw [inv_pow, inv_pow]
    exact inv_strictAnti₀ (sq_pos_of_pos (Real.cosh_pos _)) hsq
  have hc : 0 < (1 / 2) * (1 - 1 / r₀) ^ 2 := by
    have hne : 1 - 1 / r₀ ≠ 0 := by
      have h1 : 1 / r₀ < 1 := (div_lt_one (by linarith)).mpr hr₀
      linarith
    positivity
  exact mul_lt_mul_of_pos_left hinv hc

/-- For `r₀ > 1`, `modSIRInfected r₀ τStar` is strictly increasing on `(-∞, τStar]`. -/
theorem strictMonoOn_modSIRInfected_Iic {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar : ℝ) :
    StrictMonoOn (modSIRInfected r₀ τStar) (Set.Iic τStar) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  rw [Set.mem_Iic] at hτ₁ hτ₂
  have hrate : 0 < (1 / 2) * (r₀ - 1) := by linarith
  have hu12 : (1 / 2) * (r₀ - 1) * (τ₁ - τStar) < (1 / 2) * (r₀ - 1) * (τ₂ - τStar) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right hlt τStar) hrate
  have hu2 : (1 / 2) * (r₀ - 1) * (τ₂ - τStar) ≤ 0 := by nlinarith
  have habs : |(1 / 2) * (r₀ - 1) * (τ₂ - τStar)| < |(1 / 2) * (r₀ - 1) * (τ₁ - τStar)| := by
    rw [abs_of_nonpos hu2, abs_of_neg (hu12.trans_le hu2)]
    linarith
  exact modSIRInfected_lt_of_abs_lt hr₀ τStar τ₁ τ₂ habs

/-- For `r₀ > 1`, `modSIRInfected r₀ τStar` is strictly decreasing on `[τStar, +∞)`. -/
theorem strictAntiOn_modSIRInfected_Ici {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar : ℝ) :
    StrictAntiOn (modSIRInfected r₀ τStar) (Set.Ici τStar) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  rw [Set.mem_Ici] at hτ₁ hτ₂
  have hrate : 0 < (1 / 2) * (r₀ - 1) := by linarith
  have hu12 : (1 / 2) * (r₀ - 1) * (τ₁ - τStar) < (1 / 2) * (r₀ - 1) * (τ₂ - τStar) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right hlt τStar) hrate
  have hu1 : 0 ≤ (1 / 2) * (r₀ - 1) * (τ₁ - τStar) := by nlinarith
  have habs : |(1 / 2) * (r₀ - 1) * (τ₁ - τStar)| < |(1 / 2) * (r₀ - 1) * (τ₂ - τStar)| := by
    rw [abs_of_nonneg hu1, abs_of_pos (hu1.trans_lt hu12)]
    exact hu12
  exact modSIRInfected_lt_of_abs_lt hr₀ τStar τ₂ τ₁ habs

/-- For `r₀ > 1`, `modSIRInfected r₀ τStar` attains its global maximum on `ℝ` at `τStar`. -/
theorem isMaxOn_modSIRInfected_τStar {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar : ℝ) :
    IsMaxOn (modSIRInfected r₀ τStar) Set.univ τStar := by
  rw [isMaxOn_univ_iff]
  intro τ
  rcases le_total τ τStar with hle | hge
  · exact (strictMonoOn_modSIRInfected_Iic hr₀ τStar).monotoneOn hle le_rfl hle
  · exact (strictAntiOn_modSIRInfected_Ici hr₀ τStar).antitoneOn le_rfl hge hge

/-- Value of `modSIRInfected r₀ τStar` at the peak time `τStar`. -/
theorem modSIRInfected_at_τStar (r₀ τStar : ℝ) :
    modSIRInfected r₀ τStar τStar = (1 / 2) * (1 - 1 / r₀) ^ 2 := by
  simp [modSIRInfected_def]

/-- For `r₀ > 1`, the infected proportion `modSIRInfected r₀ τStar τ` is strictly less than
`1 / 2` for all `τ : ℝ`. -/
theorem modSIRInfected_lt_one_half {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar τ : ℝ) :
    modSIRInfected r₀ τStar τ < 1 / 2 := by
  have hmax : modSIRInfected r₀ τStar τ ≤ modSIRInfected r₀ τStar τStar :=
    isMaxOn_modSIRInfected_τStar hr₀ τStar (Set.mem_univ τ)
  rw [modSIRInfected_at_τStar] at hmax
  have hpos : 0 < 1 - 1 / r₀ := by
    have h1 : 1 / r₀ < 1 := (div_lt_one (by linarith)).mpr hr₀
    linarith
  have hlt1 : 1 - 1 / r₀ < 1 := by
    have h0 : 0 < 1 / r₀ := by positivity
    linarith
  have hsq : (1 - 1 / r₀) ^ 2 < 1 := by nlinarith
  linarith

/-- Expansion parameter `r₀ * R(τStar)` at the peak time `τStar` when `r₀ ≠ 0`. -/
theorem mul_modSIRRemoved_at_τStar {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (τStar : ℝ) :
    r₀ * modSIRRemoved r₀ τStar τStar = 1 - 1 / r₀ := by
  rw [modSIRRemoved_def]
  simp only [sub_self, mul_zero, Real.tanh_zero, add_zero, mul_one]
  field_simp

/-- Value of `modSIRSusceptible r₀ τStar` at the peak time `τStar` when `r₀ ≠ 0`. -/
theorem modSIRSusceptible_at_τStar {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (τStar : ℝ) :
    modSIRSusceptible r₀ τStar τStar = (1 / 2) * (1 + 1 / r₀ ^ 2) := by
  rw [modSIRSusceptible_def, mul_modSIRRemoved_at_τStar hr₀ τStar]
  have hsq : r₀ ^ 2 * (modSIRRemoved r₀ τStar τStar) ^ 2 = (1 - 1 / r₀) ^ 2 := by
    calc
      r₀ ^ 2 * (modSIRRemoved r₀ τStar τStar) ^ 2
        = (r₀ * modSIRRemoved r₀ τStar τStar) ^ 2 := by ring
      _ = (1 - 1 / r₀) ^ 2 := by rw [mul_modSIRRemoved_at_τStar hr₀ τStar]
  rw [mul_assoc (1 / 2), hsq]
  field_simp
  ring

/-! ### Asymptotics as `τ → ±∞` -/

private lemma tendsto_modSIRArg_atBot {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar : ℝ) :
    Filter.Tendsto (fun τ ↦ (1 / 2) * (r₀ - 1) * (τ - τStar)) Filter.atBot Filter.atBot := by
  have hrate : 0 < (1 / 2) * (r₀ - 1) := by linarith
  have hsub : Filter.Tendsto (fun τ ↦ τ - τStar) Filter.atBot Filter.atBot := by
    simpa [sub_eq_add_neg] using
      Filter.tendsto_atBot_add_const_right Filter.atBot (-τStar) Filter.tendsto_id
  exact (Filter.tendsto_const_mul_atBot_iff_pos hsub).mpr hrate

private lemma tendsto_modSIRArg_atTop {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar : ℝ) :
    Filter.Tendsto (fun τ ↦ (1 / 2) * (r₀ - 1) * (τ - τStar)) Filter.atTop Filter.atTop := by
  have hrate : 0 < (1 / 2) * (r₀ - 1) := by linarith
  have hsub : Filter.Tendsto (fun τ ↦ τ - τStar) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using
      Filter.tendsto_atTop_add_const_right Filter.atTop (-τStar) Filter.tendsto_id
  exact (Filter.tendsto_const_mul_atTop_iff_pos hsub).mpr hrate

/-- For `r₀ > 1`, `modSIRRemoved r₀ τStar τ → 0` as `τ → -∞`. -/
theorem tendsto_modSIRRemoved_atBot {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar : ℝ) :
    Filter.Tendsto (modSIRRemoved r₀ τStar) Filter.atBot (nhds 0) := by
  have hfn : modSIRRemoved r₀ τStar =
      fun τ ↦ (1 / r₀) * (1 - 1 / r₀) * (1 + Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar))) :=
    funext fun τ ↦ modSIRRemoved_def r₀ τStar τ
  rw [hfn]
  have htanh : Filter.Tendsto (fun τ ↦ Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar)))
      Filter.atBot (nhds (-1)) :=
    Real.tendsto_tanh_atBot.comp (tendsto_modSIRArg_atBot hr₀ τStar)
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add htanh).const_mul
    ((1 / r₀) * (1 - 1 / r₀))
  convert hlim using 2
  ring

/-- For `r₀ > 1`, `modSIRInfected r₀ τStar τ → 0` as `τ → -∞`. -/
theorem tendsto_modSIRInfected_atBot {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar : ℝ) :
    Filter.Tendsto (modSIRInfected r₀ τStar) Filter.atBot (nhds 0) := by
  have hfn : modSIRInfected r₀ τStar =
      fun τ ↦ (1 / 2) * (1 - 1 / r₀) ^ 2 *
        (Real.cosh ((1 / 2) * (r₀ - 1) * (τ - τStar)))⁻¹ ^ 2 :=
    funext fun τ ↦ modSIRInfected_def r₀ τStar τ
  rw [hfn]
  have hcosh : Filter.Tendsto (fun τ ↦ Real.cosh ((1 / 2) * (r₀ - 1) * (τ - τStar)))
      Filter.atBot Filter.atTop :=
    Real.tendsto_cosh_atBot.comp (tendsto_modSIRArg_atBot hr₀ τStar)
  have hinv : Filter.Tendsto
      (fun τ ↦ (Real.cosh ((1 / 2) * (r₀ - 1) * (τ - τStar)))⁻¹ ^ 2)
      Filter.atBot (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hcosh).pow 2
  simpa using hinv.const_mul ((1 / 2) * (1 - 1 / r₀) ^ 2)

/-- For `r₀ > 1`, `modSIRSusceptible r₀ τStar τ → 1` as `τ → -∞`. -/
theorem tendsto_modSIRSusceptible_atBot {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar : ℝ) :
    Filter.Tendsto (modSIRSusceptible r₀ τStar) Filter.atBot (nhds 1) := by
  have hr₀_ne : r₀ ≠ 0 := by linarith
  have hS_eq : modSIRSusceptible r₀ τStar =
      fun τ ↦ 1 - modSIRInfected r₀ τStar τ - modSIRRemoved r₀ τStar τ := by
    ext τ
    linarith [modSIRSusceptible_add_infected_add_removed hr₀_ne τStar τ]
  rw [hS_eq]
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_modSIRInfected_atBot hr₀ τStar)).sub (tendsto_modSIRRemoved_atBot hr₀ τStar)
  convert hlim using 2
  ring

/-- For `r₀ > 1`, `modSIRRemoved r₀ τStar τ → modSIRLimitRemoved r₀` as `τ → +∞`. -/
theorem tendsto_modSIRRemoved_atTop {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar : ℝ) :
    Filter.Tendsto (modSIRRemoved r₀ τStar) Filter.atTop (nhds (modSIRLimitRemoved r₀)) := by
  have hfn : modSIRRemoved r₀ τStar =
      fun τ ↦ (1 / r₀) * (1 - 1 / r₀) * (1 + Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar))) :=
    funext fun τ ↦ modSIRRemoved_def r₀ τStar τ
  rw [hfn]
  have htanh : Filter.Tendsto (fun τ ↦ Real.tanh ((1 / 2) * (r₀ - 1) * (τ - τStar)))
      Filter.atTop (nhds 1) :=
    Real.tendsto_tanh_atTop.comp (tendsto_modSIRArg_atTop hr₀ τStar)
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add htanh).const_mul
    ((1 / r₀) * (1 - 1 / r₀))
  convert hlim using 2
  rw [modSIRLimitRemoved_def]
  ring

/-- For `r₀ > 1`, `modSIRInfected r₀ τStar τ → 0` as `τ → +∞`. -/
theorem tendsto_modSIRInfected_atTop {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar : ℝ) :
    Filter.Tendsto (modSIRInfected r₀ τStar) Filter.atTop (nhds 0) := by
  have hfn : modSIRInfected r₀ τStar =
      fun τ ↦ (1 / 2) * (1 - 1 / r₀) ^ 2 *
        (Real.cosh ((1 / 2) * (r₀ - 1) * (τ - τStar)))⁻¹ ^ 2 :=
    funext fun τ ↦ modSIRInfected_def r₀ τStar τ
  rw [hfn]
  have hcosh : Filter.Tendsto (fun τ ↦ Real.cosh ((1 / 2) * (r₀ - 1) * (τ - τStar)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_cosh_atTop.comp (tendsto_modSIRArg_atTop hr₀ τStar)
  have hinv : Filter.Tendsto
      (fun τ ↦ (Real.cosh ((1 / 2) * (r₀ - 1) * (τ - τStar)))⁻¹ ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hcosh).pow 2
  simpa using hinv.const_mul ((1 / 2) * (1 - 1 / r₀) ^ 2)

/-- For `r₀ > 1`, `modSIRSusceptible r₀ τStar τ → 1 - modSIRLimitRemoved r₀` as `τ → +∞`. -/
theorem tendsto_modSIRSusceptible_atTop {r₀ : ℝ} (hr₀ : 1 < r₀) (τStar : ℝ) :
    Filter.Tendsto (modSIRSusceptible r₀ τStar) Filter.atTop
      (nhds (1 - modSIRLimitRemoved r₀)) := by
  have hr₀_ne : r₀ ≠ 0 := by linarith
  have hS_eq : modSIRSusceptible r₀ τStar =
      fun τ ↦ 1 - modSIRInfected r₀ τStar τ - modSIRRemoved r₀ τStar τ := by
    ext τ
    linarith [modSIRSusceptible_add_infected_add_removed hr₀_ne τStar τ]
  rw [hS_eq]
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_modSIRInfected_atTop hr₀ τStar)).sub (tendsto_modSIRRemoved_atTop hr₀ τStar)
  convert hlim using 2
  ring

/-- The limiting modified SIR removed proportion `modSIRLimitRemoved r₀` decays to `0` as
`r₀ → +∞`. -/
theorem tendsto_modSIRLimitRemoved_atTop :
    Filter.Tendsto modSIRLimitRemoved Filter.atTop (nhds 0) := by
  have hfn : modSIRLimitRemoved = fun r₀ : ℝ ↦ (2 / r₀) * (1 - 1 / r₀) :=
    funext modSIRLimitRemoved_def
  rw [hfn]
  have h2 : Filter.Tendsto (fun r₀ : ℝ ↦ 2 / r₀) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h1 : Filter.Tendsto (fun r₀ : ℝ ↦ 1 / r₀) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hlim := h2.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
  convert hlim using 2
  ring

/-! ### Comparison between the modified SIR and standard SIR epidemic sizes -/

private lemma exp_neg_lt_quad {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) < 1 - x + x ^ 2 / 2 := by
  let h : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hd : ∀ t : ℝ, HasDerivAt h (t - 1 + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (((2 : ℕ) * t ^ (2 - 1) * 1) / 2) t :=
      ((hasDerivAt_id t).pow 2).div_const 2
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      ((hasDerivAt_id t).neg).exp
    refine ((h1.add h2).sub h3).congr_deriv ?_
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t ↦ t - 1 + Real.exp (-t))
      (convex_Ici 0) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t ht ↦ ?_)
    rw [interior_Ici] at ht
    have hexp : -t + 1 < Real.exp (-t) := Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')
    linarith
  have h0 : h 0 = 0 := by simp [h]
  have hlt : h 0 < h x := hmono le_rfl hx.le hx
  dsimp [h] at hlt
  simp only [neg_zero, Real.exp_zero] at hlt
  linarith

/-- For every `r₀ > 1`, the limiting removed proportion of the modified SIR model is strictly
smaller than the `S₀ = 1` limiting final size `limitFinalRemoved r₀` of the standard SIR model. -/
theorem modSIRLimitRemoved_lt_limitFinalRemoved {r₀ : ℝ} (hr₀ : 1 < r₀) :
    modSIRLimitRemoved r₀ < limitFinalRemoved r₀ := by
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  set Rm : ℝ := modSIRLimitRemoved r₀
  have hsub_pos : 0 < 1 - 1 / r₀ := sub_pos.mpr ((div_lt_one hr₀_pos).mpr hr₀)
  have hRm_pos : 0 < Rm := by
    dsimp [Rm, modSIRLimitRemoved]
    positivity
  have hRm_lt_one : Rm < 1 := by
    have hle : Rm ≤ 1 / 2 := modSIRLimitRemoved_le_one_half hr₀_pos
    linarith
  set x : ℝ := r₀ * Rm
  have hx_pos : 0 < x := mul_pos hr₀_pos hRm_pos
  have hexp_x : Real.exp (-x) < 1 - x + x ^ 2 / 2 := exp_neg_lt_quad hx_pos
  have hquad : 1 - x + x ^ 2 / 2 = 1 - Rm := by
    dsimp [x, Rm, modSIRLimitRemoved]
    field_simp
    ring
  have hexp_lt : Real.exp (-r₀ * Rm) < 1 - Rm := by
    have hneg : -r₀ * Rm = -x := by
      dsimp [x]
      ring
    rw [hneg]
    linarith
  let g : ℝ → ℝ := fun R ↦ Real.exp (-r₀ * R) + R - 1
  have hg_cont : Continuous g := by fun_prop
  have hg_Rm : g Rm < 0 := by
    dsimp [g]
    linarith
  have hg_one : 0 < g 1 := by
    simp only [g, mul_one, add_sub_cancel_right]
    exact Real.exp_pos (-r₀)
  obtain ⟨R', hR'_mem, hR'_eq⟩ := intermediate_value_Icc hRm_lt_one.le hg_cont.continuousOn
    ⟨hg_Rm.le, hg_one.le⟩
  have hRm_lt_R' : Rm < R' := by
    refine lt_of_le_of_ne hR'_mem.1 ?_
    rintro rfl
    linarith
  have hR'_lt_one : R' < 1 := by
    refine lt_of_le_of_ne hR'_mem.2 ?_
    rintro rfl
    linarith
  have hR'_Ioo : R' ∈ Set.Ioo 0 1 := ⟨hRm_pos.trans hRm_lt_R', hR'_lt_one⟩
  have hR'_fin : R' = limitFinalRemoved r₀ := by
    refine eq_limitFinalRemoved_of_mem_Ioo hr₀ hR'_Ioo ?_
    dsimp [g] at hR'_eq
    linarith
  rwa [← hR'_fin]

/-- For every `r₀ > 1` and `S₀ ∈ (0, 1)`, the limiting removed proportion of the modified SIR
model is strictly smaller than the final removed proportion `finalRemoved r₀ S₀` of the standard
SIR model. -/
theorem modSIRLimitRemoved_lt_finalRemoved {r₀ S₀ : ℝ} (hr₀ : 1 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    modSIRLimitRemoved r₀ < finalRemoved r₀ S₀ := by
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  set Rm : ℝ := modSIRLimitRemoved r₀
  have hsub_pos : 0 < 1 - 1 / r₀ := sub_pos.mpr ((div_lt_one hr₀_pos).mpr hr₀)
  have hRm_pos : 0 < Rm := by
    dsimp [Rm, modSIRLimitRemoved]
    positivity
  have hRm_lt_one : Rm < 1 := by
    have hle : Rm ≤ 1 / 2 := modSIRLimitRemoved_le_one_half hr₀_pos
    linarith
  set x : ℝ := r₀ * Rm
  have hx_pos : 0 < x := mul_pos hr₀_pos hRm_pos
  have hexp_x : Real.exp (-x) < 1 - x + x ^ 2 / 2 := exp_neg_lt_quad hx_pos
  have hquad : 1 - x + x ^ 2 / 2 = 1 - Rm := by
    dsimp [x, Rm, modSIRLimitRemoved]
    field_simp
    ring
  have hexp_lt : Real.exp (-r₀ * Rm) < 1 - Rm := by
    have hneg : -r₀ * Rm = -x := by
      dsimp [x]
      ring
    rw [hneg]
    linarith
  have hS_exp_lt : S₀ * Real.exp (-r₀ * Rm) < 1 - Rm := by
    have hmul : S₀ * Real.exp (-r₀ * Rm) < 1 * Real.exp (-r₀ * Rm) :=
      mul_lt_mul_of_pos_right hS₀.2 (Real.exp_pos _)
    linarith
  let g : ℝ → ℝ := fun R ↦ S₀ * Real.exp (-r₀ * R) + R - 1
  have hg_cont : Continuous g := by fun_prop
  have hg_Rm : g Rm < 0 := by
    dsimp [g]
    linarith
  have hg_one : 0 < g 1 := by
    simp only [g, mul_one, add_sub_cancel_right]
    exact mul_pos hS₀.1 (Real.exp_pos (-r₀))
  obtain ⟨R', hR'_mem, hR'_eq⟩ := intermediate_value_Icc hRm_lt_one.le hg_cont.continuousOn
    ⟨hg_Rm.le, hg_one.le⟩
  have hRm_lt_R' : Rm < R' := by
    refine lt_of_le_of_ne hR'_mem.1 ?_
    rintro rfl
    linarith
  have hR'_lt_one : R' < 1 := by
    refine lt_of_le_of_ne hR'_mem.2 ?_
    rintro rfl
    linarith
  have hR'_Ioo : R' ∈ Set.Ioo 0 1 := ⟨hRm_pos.trans hRm_lt_R', hR'_lt_one⟩
  have hR'_fin : R' = finalRemoved r₀ S₀ := by
    refine eq_finalRemoved_of_mem_Ioo hr₀_pos hS₀ hR'_Ioo ?_
    dsimp [g] at hR'_eq
    linarith
  rwa [← hR'_fin]

/-- For every `r₀ > 1`, `S₀ ∈ (0, 1]`, and `τStar : ℝ`, the peak infected proportion
`modSIRInfected r₀ τStar τStar` of the modified SIR model is strictly smaller than the peak
infected proportion `peakInfected r₀ S₀` of the standard SIR model. -/
theorem modSIRInfected_at_τStar_lt_peakInfected {r₀ S₀ : ℝ} (hr₀ : 1 < r₀)
    (hS₀ : S₀ ∈ Set.Ioc 0 1) (τStar : ℝ) :
    modSIRInfected r₀ τStar τStar < peakInfected r₀ S₀ := by
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  set t : ℝ := 1 / r₀
  have ht_pos : 0 < t := one_div_pos.mpr hr₀_pos
  have ht_lt_one : t < 1 := (div_lt_one hr₀_pos).mpr hr₀
  let f : ℝ → ℝ := fun u ↦ (1 - u ^ 2) / 2 + u * Real.log u
  have hf_cont : ContinuousOn f (Set.Ioc 0 1) :=
    ((continuous_const.sub (continuous_pow 2)).div_const 2).continuousOn.add
      (continuousOn_id.mul (Real.continuousOn_log.mono fun _ hu ↦ hu.1.ne'))
  have hd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (1 - u + Real.log u) u := by
    intro u hu
    have h1 := (((hasDerivAt_id u).pow 2).const_sub 1).div_const 2
    have h2 := (hasDerivAt_id u).mul (Real.hasDerivAt_log hu.1.ne')
    refine (h1.add h2).congr_deriv ?_
    have hu_ne : u ≠ 0 := hu.1.ne'
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one, id_eq]
    field_simp
    ring
  have hf_anti : StrictAntiOn f (Set.Ioc 0 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun u ↦ 1 - u + Real.log u)
      (convex_Ioc 0 1) hf_cont
      (fun u hu ↦ by
        rw [interior_Ioc] at hu
        exact (hd u hu).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [interior_Ioc] at hu
        have hlog : Real.log u < u - 1 := Real.log_lt_sub_one_of_pos hu.1 hu.2.ne
        linarith)
  have hf_one : f 1 = 0 := by simp [f]
  have hft_pos : 0 < f t := by
    rw [← hf_one]
    exact hf_anti ⟨ht_pos, ht_lt_one.le⟩ ⟨zero_lt_one, le_rfl⟩ ht_lt_one
  have hpeak_one_le : peakInfected r₀ 1 ≤ peakInfected r₀ S₀ := by
    rw [peakInfected_def, peakInfected_def]
    have hlog_le : Real.log (1 / (r₀ * 1)) ≤ Real.log (1 / (r₀ * S₀)) := by
      refine Real.log_le_log (one_div_pos.mpr (mul_pos hr₀_pos zero_lt_one)) ?_
      exact one_div_le_one_div_of_le (mul_pos hr₀_pos hS₀.1)
        (mul_le_mul_of_nonneg_left hS₀.2 hr₀_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hlog_le (one_div_pos.mpr hr₀_pos).le
    linarith
  have hdiff : peakInfected r₀ 1 - modSIRInfected r₀ τStar τStar = f t := by
    rw [peakInfected_def, modSIRInfected_at_τStar]
    have harg : 1 / (r₀ * 1) = t := by
      dsimp [t]
      ring
    rw [harg]
    dsimp [f, t]
    ring
  linarith

end Papers.arxiv_2104_12029

end

end
