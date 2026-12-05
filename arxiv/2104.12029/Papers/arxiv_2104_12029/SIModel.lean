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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Logistic.Basic

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Logistic.Moments

/-!
# The SI (Logistic) Epidemic Model

This module formalizes the SI epidemic model (the zero-removal limit `a = 0` of the SIR model,
also known as the logistic growth model) from William G. Faris, "The SIR model of an epidemic"
(`arXiv:2104.12029v1`), under standard Lean axioms.

## Main declarations

* `IsSISolution`: predicate characterizing global solutions `(S, I)` on `ℝ` to the conserved
  SI differential equations `S + I = 1`, `dS/dt = -b S I`, `dI/dt = b S I`.
* `siInfected`, `siSusceptible`, `siRate`: the explicit closed-form logistic cumulative function
  `1 / 2 + (1 / 2) * tanh (b * (t - tStar) / 2)`, its susceptible complement `1 - siInfected`,
  and the logistic density `(b / 4) * sech^2 (b * (t - tStar) / 2)`.
* `isSISolution_si` and `hasDerivAt_siInfected`: verification that `(siSusceptible, siInfected)`
  solves the SI system everywhere on `ℝ` with derivative `siRate`.
* `IsSISolution.hasDerivAt_log_div` and `eq_tStar_add_log_div`: log-odds derivative
  `(1 / b) * d/dt log (I / S) = 1` and the inverse time-vs-proportion relation.
* `siRate_pos`, `siRate_symm`, `siRate_at_tStar`, `strictMonoOn_siRate_Iic`,
  `strictAntiOn_siRate_Ici`, `isMaxOn_siRate_tStar`: positivity, even symmetry about `tStar`,
  unimodality, and global peak `b / 4` of the infection rate `siRate`.
* `strictMono_siInfected`, `strictAnti_siSusceptible`, `tendsto_siInfected_atTop`,
  `tendsto_siInfected_atBot`, `tendsto_siSusceptible_atTop`, `tendsto_siSusceptible_atBot`:
  strict monotonicity and limiting behavior as `t → ±∞`.
* `integral_siRate_Icc` and `tendsto_integral_siRate`: interval integrals of `siRate` and total
  integral `∫ t in (-T)..T, siRate b tStar t → 1` as `T → +∞`.
* `siRate_eq_sech_sq`, `siInfected_eq_cdf_logisticMeasure`, `siRate_eq_logisticPDFReal`,
  `integral_siRate`, `mean_siLogistic`, `variance_siLogistic`, and `stdDev_siLogistic`:
  identification of `siInfected` and `siRate` with the cumulative distribution function and
  probability density function of the canonical logistic distribution with location `tStar` and
  scale `1 / b` (mean `tStar` and standard deviation `(π / √3) * (1 / b)`), together with the
  full-line probability integral `∫ t : ℝ, siRate b tStar t = 1`.
* `eq_of_isSISolution_of_eq`, `eq_siInfected_of_isSISolution`, `eq_siInfected_of_mem_Ioo`, and
  `existsUnique_siSolution_of_mem_Ioo`: global uniqueness on `ℝ` via Cauchy-Lipschitz uniqueness
  and unique solvability for any initial infected proportion `I₀ ∈ (0, 1)`.
-/

public section

namespace Papers.arxiv_2104_12029

/-! ### Differential equations of the SI model -/

/-- Predicate stating that `(S, I)` is a global solution on `ℝ` to the SI (logistic) epidemic
system with transmission rate `b`: for every `t : ℝ`, `S t + I t = 1`,
`HasDerivAt S (-b * S t * I t) t`, and `HasDerivAt I (b * S t * I t) t`. -/
@[expose]
def IsSISolution (b : ℝ) (S I : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, S t + I t = 1 ∧ HasDerivAt S (-b * S t * I t) t ∧ HasDerivAt I (b * S t * I t) t

/-- Unfolding characterization of `IsSISolution`. -/
@[simp]
theorem isSISolution_iff (b : ℝ) (S I : ℝ → ℝ) :
    IsSISolution b S I ↔
      ∀ t : ℝ, S t + I t = 1 ∧ HasDerivAt S (-b * S t * I t) t ∧ HasDerivAt I (b * S t * I t) t :=
  Iff.rfl

/-- Conservation of total population `S t + I t = 1` along any SI solution. -/
theorem IsSISolution.add_eq_one {b : ℝ} {S I : ℝ → ℝ} (h : IsSISolution b S I) (t : ℝ) :
    S t + I t = 1 :=
  (h t).1

/-- Susceptible proportion expressed as `1 - I t` along any SI solution. -/
theorem IsSISolution.susceptible_eq_one_sub {b : ℝ} {S I : ℝ → ℝ}
    (h : IsSISolution b S I) (t : ℝ) : S t = 1 - I t :=
  eq_sub_of_add_eq (h t).1

/-- Infected proportion expressed as `1 - S t` along any SI solution. -/
theorem IsSISolution.infected_eq_one_sub {b : ℝ} {S I : ℝ → ℝ}
    (h : IsSISolution b S I) (t : ℝ) : I t = 1 - S t :=
  eq_sub_of_add_eq' (h t).1

/-- Derivative of the susceptible proportion along an SI solution. -/
theorem IsSISolution.hasDerivAt_susceptible {b : ℝ} {S I : ℝ → ℝ}
    (h : IsSISolution b S I) (t : ℝ) : HasDerivAt S (-b * S t * I t) t :=
  (h t).2.1

/-- Derivative of the infected proportion along an SI solution. -/
theorem IsSISolution.hasDerivAt_infected {b : ℝ} {S I : ℝ → ℝ}
    (h : IsSISolution b S I) (t : ℝ) : HasDerivAt I (b * S t * I t) t :=
  (h t).2.2

/-- Continuity of the susceptible proportion along any SI solution. -/
theorem IsSISolution.continuous_susceptible {b : ℝ} {S I : ℝ → ℝ}
    (h : IsSISolution b S I) : Continuous S :=
  continuous_iff_continuousAt.mpr fun t ↦ (h.hasDerivAt_susceptible t).continuousAt

/-- Continuity of the infected proportion along any SI solution. -/
theorem IsSISolution.continuous_infected {b : ℝ} {S I : ℝ → ℝ}
    (h : IsSISolution b S I) : Continuous I :=
  continuous_iff_continuousAt.mpr fun t ↦ (h.hasDerivAt_infected t).continuousAt

/-! ### Explicit closed-form logistic solution -/

/-- Infected proportion `I(t) = 1 / 2 + (1 / 2) * tanh (b * (t - tStar) / 2)` in the closed-form
SI solution with transmission rate `b` and midpoint time `tStar`. -/
@[expose]
noncomputable def siInfected (b tStar t : ℝ) : ℝ :=
  1 / 2 + (1 / 2) * Real.tanh (b * (t - tStar) / 2)

/-- Susceptible proportion `S(t) = 1 / 2 - (1 / 2) * tanh (b * (t - tStar) / 2)` in the
closed-form SI solution with transmission rate `b` and midpoint time `tStar`. -/
@[expose]
noncomputable def siSusceptible (b tStar t : ℝ) : ℝ :=
  1 / 2 - (1 / 2) * Real.tanh (b * (t - tStar) / 2)

/-- Unfolding formula for `siInfected`. -/
theorem siInfected_def (b tStar t : ℝ) :
    siInfected b tStar t = 1 / 2 + (1 / 2) * Real.tanh (b * (t - tStar) / 2) :=
  rfl

/-- Unfolding formula for `siSusceptible`. -/
theorem siSusceptible_def (b tStar t : ℝ) :
    siSusceptible b tStar t = 1 / 2 - (1 / 2) * Real.tanh (b * (t - tStar) / 2) :=
  rfl

/-- Sum of susceptible and infected proportions in the closed-form SI solution equals `1`. -/
@[simp]
theorem siSusceptible_add_siInfected (b tStar t : ℝ) :
    siSusceptible b tStar t + siInfected b tStar t = 1 := by
  rw [siSusceptible_def, siInfected_def]
  ring

/-- Sum of infected and susceptible proportions in the closed-form SI solution equals `1`. -/
@[simp]
theorem siInfected_add_siSusceptible (b tStar t : ℝ) :
    siInfected b tStar t + siSusceptible b tStar t = 1 := by
  rw [siInfected_def, siSusceptible_def]
  ring

/-- Expresses `siSusceptible b tStar t` as `1 - siInfected b tStar t`. -/
theorem siSusceptible_eq_one_sub (b tStar t : ℝ) :
    siSusceptible b tStar t = 1 - siInfected b tStar t := by
  rw [siSusceptible_def, siInfected_def]
  ring

/-- Expresses `siInfected b tStar t` as `1 - siSusceptible b tStar t`. -/
theorem siInfected_eq_one_sub (b tStar t : ℝ) :
    siInfected b tStar t = 1 - siSusceptible b tStar t := by
  rw [siInfected_def, siSusceptible_def]
  ring

/-- At the midpoint time `tStar`, the infected proportion `siInfected` equals `1 / 2`. -/
@[simp]
theorem siInfected_at_tStar (b tStar : ℝ) : siInfected b tStar tStar = 1 / 2 := by
  simp [siInfected_def]

/-- At the midpoint time `tStar`, the susceptible proportion `siSusceptible` equals `1 / 2`. -/
@[simp]
theorem siSusceptible_at_tStar (b tStar : ℝ) : siSusceptible b tStar tStar = 1 / 2 := by
  simp [siSusceptible_def]

/-- The infected proportion `siInfected b tStar t` takes values strictly in `(0, 1)`. -/
theorem siInfected_mem_Ioo (b tStar t : ℝ) : siInfected b tStar t ∈ Set.Ioo 0 1 := by
  rw [siInfected_def, Set.mem_Ioo]
  have hlo : -1 < Real.tanh (b * (t - tStar) / 2) := Real.neg_one_lt_tanh _
  have hhi : Real.tanh (b * (t - tStar) / 2) < 1 := Real.tanh_lt_one _
  constructor <;> linarith

/-- The susceptible proportion `siSusceptible b tStar t` takes values strictly in `(0, 1)`. -/
theorem siSusceptible_mem_Ioo (b tStar t : ℝ) : siSusceptible b tStar t ∈ Set.Ioo 0 1 := by
  rw [siSusceptible_eq_one_sub, Set.mem_Ioo]
  have h := siInfected_mem_Ioo b tStar t
  rw [Set.mem_Ioo] at h
  constructor <;> linarith

/-- Strict positivity of `siInfected b tStar t`. -/
theorem siInfected_pos (b tStar t : ℝ) : 0 < siInfected b tStar t :=
  (siInfected_mem_Ioo b tStar t).1

/-- Strict upper bound `siInfected b tStar t < 1`. -/
theorem siInfected_lt_one (b tStar t : ℝ) : siInfected b tStar t < 1 :=
  (siInfected_mem_Ioo b tStar t).2

/-- Strict positivity of `siSusceptible b tStar t`. -/
theorem siSusceptible_pos (b tStar t : ℝ) : 0 < siSusceptible b tStar t :=
  (siSusceptible_mem_Ioo b tStar t).1

/-- Strict upper bound `siSusceptible b tStar t < 1`. -/
theorem siSusceptible_lt_one (b tStar t : ℝ) : siSusceptible b tStar t < 1 :=
  (siSusceptible_mem_Ioo b tStar t).2

/-! ### Logistic density, derivatives, and verification of the SI equations -/

/-- Instantaneous rate of new infections `(b / 4) * sech^2 (b * (t - tStar) / 2)`, i.e., the
time derivative `dI/dt` of `siInfected b tStar`. -/
@[expose]
noncomputable def siRate (b tStar t : ℝ) : ℝ :=
  (b / 4) * (Real.cosh (b * (t - tStar) / 2))⁻¹ ^ 2

/-- Unfolding formula for `siRate`. -/
theorem siRate_def (b tStar t : ℝ) :
    siRate b tStar t = (b / 4) * (Real.cosh (b * (t - tStar) / 2))⁻¹ ^ 2 :=
  rfl

/-- Continuity of the logistic infection rate `siRate b tStar`. -/
@[continuity, fun_prop]
theorem continuous_siRate (b tStar : ℝ) : Continuous (siRate b tStar) := by
  have hfun : siRate b tStar =
      fun t ↦ (b / 4) * (Real.cosh (b * (t - tStar) / 2))⁻¹ ^ 2 := by
    ext t
    exact siRate_def b tStar t
  rw [hfun]
  refine continuous_const.mul ((Continuous.inv₀ ?_ ?_).pow 2)
  · fun_prop
  · intro t
    exact (Real.cosh_pos _).ne'

/-- Algebraic identity `b * siSusceptible b tStar t * siInfected b tStar t = siRate b tStar t`. -/
theorem mul_siSusceptible_mul_siInfected (b tStar t : ℝ) :
    b * siSusceptible b tStar t * siInfected b tStar t = siRate b tStar t := by
  rw [siSusceptible_def, siInfected_def, siRate_def]
  have hsq := Real.one_sub_tanh_sq (b * (t - tStar) / 2)
  rw [one_div, ← inv_pow] at hsq
  calc
    b * (1 / 2 - 1 / 2 * Real.tanh (b * (t - tStar) / 2)) *
        (1 / 2 + 1 / 2 * Real.tanh (b * (t - tStar) / 2))
      = (b / 4) * (1 - Real.tanh (b * (t - tStar) / 2) ^ 2) := by ring
    _ = (b / 4) * (Real.cosh (b * (t - tStar) / 2))⁻¹ ^ 2 := by rw [hsq]

/-- Derivative of `siInfected b tStar` at `t` equals `siRate b tStar t`. -/
theorem hasDerivAt_siInfected (b tStar t : ℝ) :
    HasDerivAt (siInfected b tStar) (siRate b tStar t) t := by
  have harg : HasDerivAt (fun x : ℝ ↦ b * (x - tStar) / 2) (b / 2) t := by
    simpa using (((hasDerivAt_id t).sub_const tStar).const_mul b).div_const 2
  have htanh := (Real.hasDerivAt_tanh (b * (t - tStar) / 2)).comp t harg
  have hfull := (htanh.const_mul (1 / 2 : ℝ)).const_add (1 / 2 : ℝ)
  have hfun : (fun x : ℝ ↦ 1 / 2 + (1 / 2 : ℝ) * (Real.tanh ∘ fun y ↦ b * (y - tStar) / 2) x) =
      siInfected b tStar := by
    ext x
    simp only [Function.comp_apply, siInfected_def]
  rw [hfun] at hfull
  convert hfull using 1
  rw [siRate_def]
  ring

/-- Derivative of `siSusceptible b tStar` at `t` equals `-siRate b tStar t`. -/
theorem hasDerivAt_siSusceptible (b tStar t : ℝ) :
    HasDerivAt (siSusceptible b tStar) (-siRate b tStar t) t := by
  have hsub := (hasDerivAt_siInfected b tStar t).const_sub (1 : ℝ)
  have hfun : (fun x : ℝ ↦ 1 - siInfected b tStar x) = siSusceptible b tStar := by
    ext x
    exact (siSusceptible_eq_one_sub b tStar x).symm
  rw [hfun] at hsub
  exact hsub

/-- The explicit closed-form pair `(siSusceptible b tStar, siInfected b tStar)` satisfies
`IsSISolution b` for every `b` and `tStar`. -/
theorem isSISolution_si (b tStar : ℝ) :
    IsSISolution b (siSusceptible b tStar) (siInfected b tStar) := by
  intro t
  refine ⟨siSusceptible_add_siInfected b tStar t, ?_, ?_⟩
  · convert hasDerivAt_siSusceptible b tStar t using 1
    rw [← mul_siSusceptible_mul_siInfected]
    ring
  · rw [mul_siSusceptible_mul_siInfected]
    exact hasDerivAt_siInfected b tStar t

/-! ### Log-odds derivative and inverse time relation -/

/-- Along any SI solution with `b ≠ 0`, `0 < S t`, and `0 < I t`, the rescaled log-odds
`(1 / b) * log (I t / S t)` has derivative `1` at `t`. -/
theorem IsSISolution.hasDerivAt_log_div {b : ℝ} {S I : ℝ → ℝ}
    (hSI : IsSISolution b S I) (hb : b ≠ 0) {t : ℝ} (hS : 0 < S t) (hI : 0 < I t) :
    HasDerivAt (fun x ↦ (1 / b) * Real.log (I x / S x)) 1 t := by
  have hdiv : HasDerivAt (fun x ↦ I x / S x) (b * (I t / S t)) t := by
    have hq := (hSI.hasDerivAt_infected t).div (hSI.hasDerivAt_susceptible t) hS.ne'
    convert hq using 1
    have hsum : S t + I t = 1 := hSI.add_eq_one t
    have hSne : S t ≠ 0 := hS.ne'
    calc
      b * (I t / S t)
        = (b * S t * I t * 1) / S t ^ 2 := by field_simp
      _ = (b * S t * I t * (S t + I t)) / S t ^ 2 := by rw [hsum]
      _ = (b * S t * I t * S t - I t * (-b * S t * I t)) / S t ^ 2 := by ring
  have hpos : 0 < I t / S t := div_pos hI hS
  have hlog := (Real.hasDerivAt_log hpos.ne').comp t hdiv
  have hmul := hlog.const_mul (1 / b)
  have hfun : (fun y : ℝ ↦ (1 / b) * (Real.log ∘ fun x ↦ I x / S x) y) =
      fun x ↦ (1 / b) * Real.log (I x / S x) :=
    rfl
  rw [hfun] at hmul
  convert hmul using 1
  have hSne : S t ≠ 0 := hS.ne'
  have hIne : I t ≠ 0 := hI.ne'
  field_simp

/-- Ratio of infected to susceptible proportions in the explicit SI solution equals
`exp (b * (t - tStar))`. -/
theorem siInfected_div_siSusceptible (b tStar t : ℝ) :
    siInfected b tStar t / siSusceptible b tStar t = Real.exp (b * (t - tStar)) := by
  rw [siInfected_def, siSusceptible_def]
  set u : ℝ := b * (t - tStar) / 2
  have hnum : 1 / 2 + 1 / 2 * Real.tanh u = (1 + Real.tanh u) / 2 := by ring
  have hden : 1 / 2 - 1 / 2 * Real.tanh u = (1 - Real.tanh u) / 2 := by ring
  have hadd : 1 + Real.tanh u = Real.exp u / Real.cosh u := Real.one_add_tanh u
  have hsub : 1 - Real.tanh u = Real.exp (-u) / Real.cosh u := Real.one_sub_tanh u
  have hcosh : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hexp : Real.exp (-u) ≠ 0 := (Real.exp_pos (-u)).ne'
  calc
    (1 / 2 + 1 / 2 * Real.tanh u) / (1 / 2 - 1 / 2 * Real.tanh u)
      = ((1 + Real.tanh u) / 2) / ((1 - Real.tanh u) / 2) := by rw [hnum, hden]
    _ = (1 + Real.tanh u) / (1 - Real.tanh u) := div_div_div_cancel_right₀ two_ne_zero _ _
    _ = (Real.exp u / Real.cosh u) / (Real.exp (-u) / Real.cosh u) := by rw [hadd, hsub]
    _ = Real.exp u / Real.exp (-u) := by field_simp
    _ = Real.exp (u - -u) := (Real.exp_sub u (-u)).symm
    _ = Real.exp (b * (t - tStar)) := by
      congr 1
      simp only [u]
      ring

/-- Inversion of the closed-form SI solution for `b ≠ 0`: time `t` expressed in terms of the
log-odds `log (I / S)` and `log (I / (1 - I))`. -/
theorem eq_tStar_add_log_div {b : ℝ} (hb : b ≠ 0) (tStar t : ℝ) :
    t = tStar + (1 / b) * Real.log (siInfected b tStar t / siSusceptible b tStar t) ∧
      t = tStar + (1 / b) * Real.log (siInfected b tStar t / (1 - siInfected b tStar t)) := by
  have h1 : t = tStar + (1 / b) * Real.log (siInfected b tStar t / siSusceptible b tStar t) := by
    rw [siInfected_div_siSusceptible, Real.log_exp]
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [← siSusceptible_eq_one_sub]
  exact h1

/-! ### Positivity, symmetry, unimodality, monotonicity, asymptotics, and total integral -/

/-- Strict positivity of the logistic infection rate `siRate b tStar t` for `b > 0`. -/
theorem siRate_pos {b : ℝ} (hb : 0 < b) (tStar t : ℝ) : 0 < siRate b tStar t := by
  rw [siRate_def]
  have hcosh : 0 < Real.cosh (b * (t - tStar) / 2) := Real.cosh_pos _
  positivity

/-- Even symmetry of the logistic infection rate `siRate b tStar` around `tStar`. -/
theorem siRate_symm (b tStar u : ℝ) :
    siRate b tStar (tStar + u) = siRate b tStar (tStar - u) := by
  simp only [siRate_def, add_sub_cancel_left, sub_sub_cancel_left]
  rw [show b * -u / 2 = -(b * u / 2) by ring, Real.cosh_neg]

/-- Value of the logistic infection rate `siRate b tStar` at the midpoint `tStar`. -/
@[simp]
theorem siRate_at_tStar (b tStar : ℝ) : siRate b tStar tStar = b / 4 := by
  simp [siRate_def]

private lemma siRate_lt_of_abs_lt {b : ℝ} (hb : 0 < b) (tStar t₁ t₂ : ℝ)
    (habs : |b * (t₂ - tStar) / 2| < |b * (t₁ - tStar) / 2|) :
    siRate b tStar t₁ < siRate b tStar t₂ := by
  rw [siRate_def, siRate_def]
  have hcosh : Real.cosh (b * (t₂ - tStar) / 2) < Real.cosh (b * (t₁ - tStar) / 2) :=
    Real.cosh_lt_cosh.mpr habs
  have hinv : (Real.cosh (b * (t₁ - tStar) / 2))⁻¹ < (Real.cosh (b * (t₂ - tStar) / 2))⁻¹ :=
    inv_strictAnti₀ (Real.cosh_pos _) hcosh
  have hsq : (Real.cosh (b * (t₁ - tStar) / 2))⁻¹ ^ 2 <
      (Real.cosh (b * (t₂ - tStar) / 2))⁻¹ ^ 2 :=
    (sq_lt_sq₀ (inv_pos.mpr (Real.cosh_pos _)).le (inv_pos.mpr (Real.cosh_pos _)).le).mpr hinv
  exact mul_lt_mul_of_pos_left hsq (by positivity)

/-- For `b > 0`, the logistic infection rate `siRate b tStar` is strictly increasing on
`(-∞, tStar]`. -/
theorem strictMonoOn_siRate_Iic {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    StrictMonoOn (siRate b tStar) (Set.Iic tStar) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [Set.mem_Iic] at ht₁ ht₂
  refine siRate_lt_of_abs_lt hb tStar t₁ t₂ ?_
  have h1 : b * (t₁ - tStar) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr ht₁))
      (by norm_num)
  have h2 : b * (t₂ - tStar) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr ht₂))
      (by norm_num)
  rw [abs_of_nonpos h1, abs_of_nonpos h2]
  linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hlt tStar) hb]

/-- For `b > 0`, the logistic infection rate `siRate b tStar` is strictly decreasing on
`[tStar, +∞)`. -/
theorem strictAntiOn_siRate_Ici {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    StrictAntiOn (siRate b tStar) (Set.Ici tStar) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [Set.mem_Ici] at ht₁ ht₂
  refine siRate_lt_of_abs_lt hb tStar t₂ t₁ ?_
  have h1 : 0 ≤ b * (t₁ - tStar) / 2 :=
    div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr ht₁)) (by norm_num)
  have h2 : 0 ≤ b * (t₂ - tStar) / 2 :=
    div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr ht₂)) (by norm_num)
  rw [abs_of_nonneg h1, abs_of_nonneg h2]
  linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hlt tStar) hb]

/-- For `b > 0`, the logistic infection rate `siRate b tStar` attains its global maximum at
`tStar` with value `b / 4`. -/
theorem isMaxOn_siRate_tStar {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    IsMaxOn (siRate b tStar) Set.univ tStar := by
  rw [isMaxOn_iff]
  intro t _
  rw [siRate_at_tStar, siRate_def]
  have hcosh : 1 ≤ Real.cosh (b * (t - tStar) / 2) := Real.one_le_cosh _
  have hinv : (Real.cosh (b * (t - tStar) / 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcosh
  have hpos : 0 ≤ (Real.cosh (b * (t - tStar) / 2))⁻¹ :=
    (inv_pos.mpr (Real.cosh_pos _)).le
  have hsq : (Real.cosh (b * (t - tStar) / 2))⁻¹ ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- For `b > 0`, the infected proportion `siInfected b tStar` is strictly increasing on `ℝ`. -/
theorem strictMono_siInfected {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    StrictMono (siInfected b tStar) := by
  intro t₁ t₂ hlt
  rw [siInfected_def, siInfected_def]
  have harg : b * (t₁ - tStar) / 2 < b * (t₂ - tStar) / 2 := by
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hlt tStar) hb]
  have htanh : Real.tanh (b * (t₁ - tStar) / 2) < Real.tanh (b * (t₂ - tStar) / 2) :=
    Real.tanh_strictMono harg
  linarith

/-- For `b > 0`, the susceptible proportion `siSusceptible b tStar` is strictly decreasing on `ℝ`.
-/
theorem strictAnti_siSusceptible {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    StrictAnti (siSusceptible b tStar) := by
  intro t₁ t₂ hlt
  rw [siSusceptible_eq_one_sub, siSusceptible_eq_one_sub]
  linarith [strictMono_siInfected hb tStar hlt]

/-- For `b > 0`, `siInfected b tStar t` converges to `1` as `t → +∞`. -/
theorem tendsto_siInfected_atTop {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    Filter.Tendsto (siInfected b tStar) Filter.atTop (nhds 1) := by
  have harg : Filter.Tendsto (fun t : ℝ ↦ b * (t - tStar) / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨tStar + 2 * M / b, fun t ht ↦ ?_⟩
    have hmul : 2 * M ≤ b * (t - tStar) := by
      have h1 : 2 * M / b ≤ t - tStar := by linarith
      calc
        2 * M = b * (2 * M / b) := by field_simp
        _ ≤ b * (t - tStar) := mul_le_mul_of_nonneg_left h1 hb.le
    linarith
  have htanh : Filter.Tendsto (fun t : ℝ ↦ Real.tanh (b * (t - tStar) / 2))
      Filter.atTop (nhds 1) :=
    Real.tendsto_tanh_atTop.comp harg
  have hlim : Filter.Tendsto (fun t : ℝ ↦ 1 / 2 + (1 / 2 : ℝ) * Real.tanh (b * (t - tStar) / 2))
      Filter.atTop (nhds (1 / 2 + (1 / 2 : ℝ) * 1)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul htanh)
  have hfun : (fun t : ℝ ↦ 1 / 2 + (1 / 2 : ℝ) * Real.tanh (b * (t - tStar) / 2)) =
      siInfected b tStar := by
    ext t
    exact (siInfected_def b tStar t).symm
  rw [hfun] at hlim
  convert hlim using 2
  norm_num

/-- For `b > 0`, `siInfected b tStar t` converges to `0` as `t → -∞`. -/
theorem tendsto_siInfected_atBot {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    Filter.Tendsto (siInfected b tStar) Filter.atBot (nhds 0) := by
  have harg : Filter.Tendsto (fun t : ℝ ↦ b * (t - tStar) / 2) Filter.atBot Filter.atBot := by
    rw [Filter.tendsto_atBot_atBot]
    intro M
    refine ⟨tStar + 2 * M / b, fun t ht ↦ ?_⟩
    have hmul : b * (t - tStar) ≤ 2 * M := by
      have h1 : t - tStar ≤ 2 * M / b := by linarith
      calc
        b * (t - tStar) ≤ b * (2 * M / b) := mul_le_mul_of_nonneg_left h1 hb.le
        _ = 2 * M := by field_simp
    linarith
  have htanh : Filter.Tendsto (fun t : ℝ ↦ Real.tanh (b * (t - tStar) / 2))
      Filter.atBot (nhds (-1)) :=
    Real.tendsto_tanh_atBot.comp harg
  have hlim : Filter.Tendsto (fun t : ℝ ↦ 1 / 2 + (1 / 2 : ℝ) * Real.tanh (b * (t - tStar) / 2))
      Filter.atBot (nhds (1 / 2 + (1 / 2 : ℝ) * (-1))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul htanh)
  have hfun : (fun t : ℝ ↦ 1 / 2 + (1 / 2 : ℝ) * Real.tanh (b * (t - tStar) / 2)) =
      siInfected b tStar := by
    ext t
    exact (siInfected_def b tStar t).symm
  rw [hfun] at hlim
  convert hlim using 2
  norm_num

/-- For `b > 0`, `siSusceptible b tStar t` converges to `0` as `t → +∞`. -/
theorem tendsto_siSusceptible_atTop {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    Filter.Tendsto (siSusceptible b tStar) Filter.atTop (nhds 0) := by
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_siInfected_atTop hb tStar)
  have hfun : (fun t : ℝ ↦ 1 - siInfected b tStar t) = siSusceptible b tStar := by
    ext t
    exact (siSusceptible_eq_one_sub b tStar t).symm
  rw [hfun] at hlim
  simpa using hlim

/-- For `b > 0`, `siSusceptible b tStar t` converges to `1` as `t → -∞`. -/
theorem tendsto_siSusceptible_atBot {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    Filter.Tendsto (siSusceptible b tStar) Filter.atBot (nhds 1) := by
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_siInfected_atBot hb tStar)
  have hfun : (fun t : ℝ ↦ 1 - siInfected b tStar t) = siSusceptible b tStar := by
    ext t
    exact (siSusceptible_eq_one_sub b tStar t).symm
  rw [hfun] at hlim
  simpa using hlim

/-- Integral of `siRate b tStar` over `a..c` equals `siInfected b tStar c - siInfected b tStar a`.
-/
theorem integral_siRate_Icc (b tStar a c : ℝ) :
    ∫ t in a..c, siRate b tStar t = siInfected b tStar c - siInfected b tStar a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_siInfected b tStar t) ?_
  exact (continuous_siRate b tStar).intervalIntegrable a c

/-- For `b > 0`, the symmetric integral `∫ t in (-T)..T, siRate b tStar t` converges to `1` as
`T → +∞`, showing that `siRate b tStar` is a probability density on `ℝ`. -/
theorem tendsto_integral_siRate {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    Filter.Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, siRate b tStar t) Filter.atTop (nhds 1) := by
  have heq : (fun T : ℝ ↦ ∫ t in (-T)..T, siRate b tStar t) =
      fun T : ℝ ↦ siInfected b tStar T - siInfected b tStar (-T) := by
    ext T
    exact integral_siRate_Icc b tStar (-T) T
  rw [heq]
  have hbot : Filter.Tendsto (fun T : ℝ ↦ siInfected b tStar (-T)) Filter.atTop (nhds 0) :=
    (tendsto_siInfected_atBot hb tStar).comp Filter.tendsto_neg_atTop_atBot
  simpa using (tendsto_siInfected_atTop hb tStar).sub hbot

/-! ### Connection to the canonical logistic probability distribution -/

/-- Expresses the logistic infection rate `siRate b tStar t` using `Real.sech`. -/
theorem siRate_eq_sech_sq (b tStar t : ℝ) :
    siRate b tStar t = (b / 4) * Real.sech (b * (t - tStar) / 2) ^ 2 := by
  rw [siRate_def, Real.sech_def]

/-- For `b > 0`, the infected proportion `siInfected b tStar t` equals the cumulative distribution
function of the logistic distribution with location `tStar` and scale `1 / b`. -/
theorem siInfected_eq_cdf_logisticMeasure {b : ℝ} (hb : 0 < b) (tStar t : ℝ) :
    siInfected b tStar t =
      ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure tStar (1 / b)) t := by
  rw [TauCeti.Probability.cdf_logisticMeasure_eq (one_div_pos.mpr hb) tStar t,
    Real.sigmoid_def, siInfected_def]
  set u : ℝ := b * (t - tStar) / 2
  have hb_ne : b ≠ 0 := hb.ne'
  have harg : -((t - tStar) / (1 / b)) = -2 * u := by
    simp only [u]
    field_simp
  have hcosh : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hexp_neg : Real.exp (-u) ≠ 0 := (Real.exp_pos (-u)).ne'
  have hsum_ne : Real.exp u + Real.exp (-u) ≠ 0 :=
    (add_pos (Real.exp_pos u) (Real.exp_pos (-u))).ne'
  have hexp_mul : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_fac : 1 + Real.exp (-2 * u) = Real.exp (-u) * (Real.exp u + Real.exp (-u)) := by
    rw [mul_add, hexp_mul, ← Real.exp_add]
    congr 2
    ring
  calc
    1 / 2 + 1 / 2 * Real.tanh u
      = (1 + Real.tanh u) / 2 := by ring
    _ = (Real.exp u / Real.cosh u) / 2 := by rw [Real.one_add_tanh u]
    _ = (Real.exp u / ((Real.exp u + Real.exp (-u)) / 2)) / 2 := by rw [Real.cosh_eq u]
    _ = Real.exp u / (Real.exp u + Real.exp (-u)) := by
        field_simp
    _ = (Real.exp (-u) * (Real.exp u + Real.exp (-u)))⁻¹ := by
        rw [inv_eq_one_div]
        field_simp
        rw [mul_comm, hexp_mul]
    _ = (1 + Real.exp (-2 * u))⁻¹ := by rw [hexp_fac]
    _ = (1 + Real.exp (-((t - tStar) / (1 / b))))⁻¹ := by rw [harg]

/-- For `b > 0`, the infection rate `siRate b tStar t` equals the probability density function
`TauCeti.Probability.logisticPDFReal tStar (1 / b) t` of the logistic distribution with location
`tStar` and scale `1 / b`. -/
theorem siRate_eq_logisticPDFReal {b : ℝ} (hb : 0 < b) (tStar t : ℝ) :
    siRate b tStar t = TauCeti.Probability.logisticPDFReal tStar (1 / b) t := by
  rw [TauCeti.Probability.logisticPDFReal_of_pos (one_div_pos.mpr hb) tStar t, siRate_def]
  set u : ℝ := b * (t - tStar) / 2
  have hb_ne : b ≠ 0 := hb.ne'
  have harg : -((t - tStar) / (1 / b)) = -2 * u := by
    simp only [u]
    field_simp
  have hexp_fac : 1 + Real.exp (-2 * u) = Real.exp (-u) * (Real.exp u + Real.exp (-u)) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    congr 2
    ring
  have hexp_sq : Real.exp (-u) ^ 2 = Real.exp (-2 * u) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hexp2_ne : Real.exp (-2 * u) ≠ 0 := (Real.exp_pos (-2 * u)).ne'
  have hsum_ne : Real.exp u + Real.exp (-u) ≠ 0 :=
    (add_pos (Real.exp_pos u) (Real.exp_pos (-u))).ne'
  rw [harg, Real.cosh_eq u, hexp_fac, mul_pow, hexp_sq]
  field_simp
  norm_num

/-- For `b > 0`, the total integral of `siRate b tStar` over `ℝ` equals `1`. -/
theorem integral_siRate {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    ∫ t : ℝ, siRate b tStar t = 1 := by
  have hint : MeasureTheory.Integrable (siRate b tStar) := by
    have heq : siRate b tStar = TauCeti.Probability.logisticPDFReal tStar (1 / b) :=
      funext (siRate_eq_logisticPDFReal hb tStar)
    rw [heq]
    exact TauCeti.Probability.integrable_logisticPDFReal tStar (1 / b)
  have hbot : Filter.Tendsto (siInfected b tStar) Filter.atBot (nhds 0) :=
    tendsto_siInfected_atBot hb tStar
  have htop : Filter.Tendsto (siInfected b tStar) Filter.atTop (nhds 1) :=
    tendsto_siInfected_atTop hb tStar
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto
    (hasDerivAt_siInfected b tStar) hint hbot htop, sub_zero]

/-- For `b > 0`, the mean of the logistic distribution associated with `siInfected b tStar` is
`tStar`. -/
theorem mean_siLogistic {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    ∫ t : ℝ, t ∂(TauCeti.Probability.logisticMeasure tStar (1 / b)) = tStar :=
  TauCeti.Probability.integral_id_logisticMeasure (one_div_pos.mpr hb) tStar

/-- For `b > 0`, the variance of the logistic distribution associated with `siInfected b tStar` is
`(π / √3 * (1 / b)) ^ 2`. -/
theorem variance_siLogistic {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    ProbabilityTheory.variance id (TauCeti.Probability.logisticMeasure tStar (1 / b)) =
      (Real.pi / Real.sqrt 3 * (1 / b)) ^ 2 := by
  rw [TauCeti.Probability.variance_id_logisticMeasure (one_div_pos.mpr hb) tStar]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    Real.pi ^ 2 * (1 / b) ^ 2 / 3
      = Real.pi ^ 2 * (1 / b) ^ 2 / Real.sqrt 3 ^ 2 := by rw [hsq]
    _ = (Real.pi / Real.sqrt 3 * (1 / b)) ^ 2 := by ring

/-- For `b > 0`, the standard deviation of the logistic distribution associated with
`siInfected b tStar` is `(π / √3) * (1 / b)`. -/
theorem stdDev_siLogistic {b : ℝ} (hb : 0 < b) (tStar : ℝ) :
    Real.sqrt
        (ProbabilityTheory.variance id (TauCeti.Probability.logisticMeasure tStar (1 / b))) =
      Real.pi / Real.sqrt 3 * (1 / b) := by
  rw [variance_siLogistic hb tStar]
  exact Real.sqrt_sq (by positivity)

/-! ### Global uniqueness on `ℝ` and initial-value well-posedness -/

/-- Global uniqueness of SI solutions on `ℝ`: any two solutions agreeing at a single time `t₀`
coincide identically on `ℝ`. -/
theorem eq_of_isSISolution_of_eq {b : ℝ} {S₁ I₁ S₂ I₂ : ℝ → ℝ}
    (h₁ : IsSISolution b S₁ I₁) (h₂ : IsSISolution b S₂ I₂)
    {t₀ : ℝ} (ht₀ : I₁ t₀ = I₂ t₀) :
    I₁ = I₂ ∧ S₁ = S₂ := by
  have hI : I₁ = I₂ := by
    ext t
    set A : ℝ := min t t₀ - 1
    set B : ℝ := max t t₀ + 1
    have htA : A < t := by linarith [min_le_left t t₀]
    have htB : t < B := by linarith [le_max_left t t₀]
    have ht₀A : A < t₀ := by linarith [min_le_right t t₀]
    have ht₀B : t₀ < B := by linarith [le_max_right t t₀]
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (h₁.continuous_infected.continuousOn (s := Set.Icc A B))
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (h₂.continuous_infected.continuousOn (s := Set.Icc A B))
    set M : ℝ := max (max C₁ C₂) 0
    have hM0 : 0 ≤ M := le_max_right (max C₁ C₂) 0
    have hC₁M : C₁ ≤ M := (le_max_left C₁ C₂).trans (le_max_left (max C₁ C₂) 0)
    have hC₂M : C₂ ≤ M := (le_max_right C₁ C₂).trans (le_max_left (max C₁ C₂) 0)
    set K : NNReal := ⟨|b| * (1 + 2 * M), by positivity⟩
    set v : ℝ → ℝ → ℝ := fun _ y ↦ b * (1 - y) * y
    set s : ℝ → Set ℝ := fun _ ↦ Metric.closedBall (0 : ℝ) M
    have hv : ∀ x ∈ Set.Ioo A B, LipschitzOnWith K (v x) (s x) := by
      intro x _
      refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hy₁ hy₂
      have habs : |1 - y₁ - y₂| ≤ 1 + 2 * M := by
        calc
          |1 - y₁ - y₂| = |1 + (-y₁ + -y₂)| := by ring_nf
          _ ≤ |1| + |-y₁ + -y₂| := abs_add_le _ _
          _ ≤ (1 : ℝ) + (|-y₁| + |-y₂|) := by
              linarith [abs_one (α := ℝ), abs_add_le (-y₁) (-y₂)]
          _ = 1 + (|y₁| + |y₂|) := by rw [abs_neg, abs_neg]
          _ ≤ 1 + (M + M) := by gcongr
          _ = 1 + 2 * M := by ring
      calc
        dist (v x y₁) (v x y₂)
          = |b * (1 - y₁) * y₁ - b * (1 - y₂) * y₂| := Real.dist_eq _ _
        _ = |b * (1 - y₁ - y₂) * (y₁ - y₂)| := by ring_nf
        _ = |b| * |1 - y₁ - y₂| * |y₁ - y₂| := by rw [abs_mul, abs_mul]
        _ ≤ |b| * (1 + 2 * M) * |y₁ - y₂| := by
            have hmul : |b| * |1 - y₁ - y₂| ≤ |b| * (1 + 2 * M) :=
              mul_le_mul_of_nonneg_left habs (abs_nonneg b)
            exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
        _ = (K : ℝ) * dist y₁ y₂ := by
            rw [Real.dist_eq]
            rfl
    have hf : ∀ x ∈ Set.Ioo A B, HasDerivAt I₁ (v x (I₁ x)) x ∧ I₁ x ∈ s x := by
      intro x hx
      refine ⟨?_, ?_⟩
      · convert h₁.hasDerivAt_infected x using 1
        dsimp only [v]
        rw [h₁.susceptible_eq_one_sub x]
      · dsimp only [s]
        rw [mem_closedBall_zero_iff]
        exact (hC₁ x (Set.Ioo_subset_Icc_self hx)).trans hC₁M
    have hg : ∀ x ∈ Set.Ioo A B, HasDerivAt I₂ (v x (I₂ x)) x ∧ I₂ x ∈ s x := by
      intro x hx
      refine ⟨?_, ?_⟩
      · convert h₂.hasDerivAt_infected x using 1
        dsimp only [v]
        rw [h₂.susceptible_eq_one_sub x]
      · dsimp only [s]
        rw [mem_closedBall_zero_iff]
        exact (hC₂ x (Set.Ioo_subset_Icc_self hx)).trans hC₂M
    exact ODE_solution_unique_of_mem_Ioo hv ⟨ht₀A, ht₀B⟩ hf hg ht₀ ⟨htA, htB⟩
  refine ⟨hI, ?_⟩
  ext x
  rw [h₁.susceptible_eq_one_sub x, h₂.susceptible_eq_one_sub x, hI]

/-- Any SI solution with `I tStar = 1 / 2` coincides identically on `ℝ` with the closed-form
solution `(siSusceptible b tStar, siInfected b tStar)`. -/
theorem eq_siInfected_of_isSISolution {b : ℝ} {S I : ℝ → ℝ}
    (hSI : IsSISolution b S I) {tStar : ℝ} (htStar : I tStar = 1 / 2) :
    I = siInfected b tStar ∧ S = siSusceptible b tStar :=
  eq_of_isSISolution_of_eq hSI (isSISolution_si b tStar)
    (htStar.trans (siInfected_at_tStar b tStar).symm)

/-- Evaluation at `t = 0` of `siInfected b tStar` when
`tStar = -(1 / b) * Real.log (I₀ / (1 - I₀))` for `b ≠ 0` and `I₀ ∈ Set.Ioo 0 1`. -/
theorem siInfected_at_zero_of_log {b : ℝ} (hb : b ≠ 0) {I₀ : ℝ} (hI₀ : I₀ ∈ Set.Ioo 0 1) :
    siInfected b (-(1 / b) * Real.log (I₀ / (1 - I₀))) 0 = I₀ := by
  rw [siInfected_def]
  have harg : b * (0 - -(1 / b) * Real.log (I₀ / (1 - I₀))) / 2 =
      (1 / 2) * Real.log (I₀ / (1 - I₀)) := by
    field_simp
    ring
  rw [harg]
  set x : ℝ := 2 * I₀ - 1
  have hx : x ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo] at hI₀ ⊢
    constructor <;> linarith
  have hdiv : (1 + x) / (1 - x) = I₀ / (1 - I₀) := by
    calc
      (1 + x) / (1 - x) = (2 * I₀) / (2 * (1 - I₀)) := by
        simp only [x]
        ring
      _ = I₀ / (1 - I₀) := mul_div_mul_left I₀ (1 - I₀) two_ne_zero
  have hartanh : Real.artanh x = (1 / 2) * Real.log (I₀ / (1 - I₀)) := by
    rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hx), hdiv]
  rw [← hartanh, Real.tanh_artanh hx]
  simp only [x]
  ring

/-- Any SI solution with `b ≠ 0` and initial value `I 0 = I₀ ∈ Set.Ioo 0 1` coincides
identically on `ℝ` with `(siSusceptible b tStar, siInfected b tStar)` for
`tStar = -(1 / b) * Real.log (I₀ / (1 - I₀))`. -/
theorem eq_siInfected_of_mem_Ioo {b : ℝ} (hb : b ≠ 0) {S I : ℝ → ℝ}
    (hSI : IsSISolution b S I) {I₀ : ℝ} (hI₀ : I₀ ∈ Set.Ioo 0 1) (h0 : I 0 = I₀) :
    I = siInfected b (-(1 / b) * Real.log (I₀ / (1 - I₀))) ∧
      S = siSusceptible b (-(1 / b) * Real.log (I₀ / (1 - I₀))) :=
  eq_of_isSISolution_of_eq hSI (isSISolution_si b _)
    (h0.trans (siInfected_at_zero_of_log hb hI₀).symm)

/-- Global existence and uniqueness of SI solutions on `ℝ` for any `b ≠ 0` and initial infected
proportion `I₀ ∈ Set.Ioo 0 1`: there exists a unique pair `(S, I)` satisfying
`IsSISolution b S I` and `I 0 = I₀`. -/
theorem existsUnique_siSolution_of_mem_Ioo {b : ℝ} (hb : b ≠ 0)
    {I₀ : ℝ} (hI₀ : I₀ ∈ Set.Ioo 0 1) :
    ∃! p : (ℝ → ℝ) × (ℝ → ℝ), IsSISolution b p.1 p.2 ∧ p.2 0 = I₀ := by
  set tStar : ℝ := -(1 / b) * Real.log (I₀ / (1 - I₀))
  refine ⟨(siSusceptible b tStar, siInfected b tStar),
    ⟨isSISolution_si b tStar, siInfected_at_zero_of_log hb hI₀⟩, ?_⟩
  rintro ⟨S, I⟩ ⟨hSI, hI0⟩
  have huniq := eq_siInfected_of_mem_Ioo hb hSI hI₀ hI0
  exact Prod.ext huniq.2 huniq.1

end Papers.arxiv_2104_12029
