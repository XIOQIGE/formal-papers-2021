module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McMillan, Yin Lu Young, Mary
   Robinson, "Stability of a Parametrically Driven, Coupled Oscillator System: An Auxillary
   Function Method Approach", arXiv:2110.12021, https://arxiv.org/abs/2110.12021, DOI:
   https://doi.org/10.1063/5.0076248. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.AuxiliaryFunction.Basic
public import PaperLib.Dynamics.Flow.AuxiliaryFunction.SOSProgram
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Parametrically Driven Coupled Oscillator Model, Polynomial Lift, and SOS Program

Formalization of Section 3 (`Model Setup`, Eqs. (11)–(14), lines 169–210) of Andrew McMillan,
Yin Lu Young, and Mary Robinson, *"Stability of a Parametrically Driven, Coupled Oscillator
System: An Auxillary Function Method Approach"* (`arXiv:2110.12021v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2110_12021.IsCoupledOscillatorSol`,
  `Papers.arxiv_2110_12021.isCoupledOscillatorSol_iff_iteratedDeriv`: first-order and
  second-order ODE formulations and linearity (`zero`, `add`, `smul`, `neg`, `sub`).
* `Papers.arxiv_2110_12021.coupledOscEnergy`,
  `Papers.arxiv_2110_12021.hasDerivAt_coupledOscEnergy`,
  `Papers.arxiv_2110_12021.coupledOscEnergy_eq_initial_of_undamped_unforced`,
  `Papers.arxiv_2110_12021.coupledOscEnergy_antitone_of_unforced_damped`: energy balance,
  conservation (`g = h = 0`), and `r`-independent dissipation (`h = 0`, `ω₀ * g ≥ 0`).
* `Papers.arxiv_2110_12021.isCoupledOscillatorSol_rotate_iff`,
  `Papers.arxiv_2110_12021.IsDampedMathieuSol`,
  `Papers.arxiv_2110_12021.isCoupledOscillatorSol_zero_coupling_iff`,
  `Papers.arxiv_2110_12021.isCoupledOscillatorSol_swap_neg_coupling`,
  `Papers.arxiv_2110_12021.omegaR`: `SO(2)` equivariance (`φ = 0`), `r = 0` Mathieu decoupling,
  `r ↦ -r` symmetries, and resonance frequencies `2 * omegaR`, `2 * omegaR ± ω₀ * r`.
* `Papers.arxiv_2110_12021.coupledOscPolyField`,
  `Papers.arxiv_2110_12021.coupledOscPolyFieldPhase`,
  `Papers.arxiv_2110_12021.circleConstraintPoly6`,
  `Papers.arxiv_2110_12021.coupledOscPolyField4D`,
  `Papers.arxiv_2110_12021.isCoupledOscillatorSol_iff_exists_polyLift`,
  `Papers.arxiv_2110_12021.hasDerivAt_coupledOscPolyFieldPhase_circle_iff`: 6D polynomial lift,
  general circle-phase equivalence, and 4D autonomous reduction at `γ = φ = 0`.
* `Papers.arxiv_2110_12021.meanSqAmpPoly`,
  `Papers.arxiv_2110_12021.limsup_timeAvg_le_of_isEqualitySOSCert`,
  `Papers.arxiv_2110_12021.limsup_timeAvg_le_of_isSOSSProcedureCert`,
  `Papers.arxiv_2110_12021.eval_eq_zero_on_circle_of_isSumSq_mul_circleConstraintPoly6`,
  `Papers.arxiv_2110_12021.isSumSq_C_mul_circleConstraintPoly6_iff`,
  `Papers.arxiv_2110_12021.isEqualitySOSCert_parametric_stable_witness`: SOS soundness, positive
  witnesses (`h = 0` and `h = 1 / 4`), and Eq. (14) erratum counterexamples.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2110.12021v1`), Section 3
(lines 169–210):
* Eq. (11) (lines 171–177): `IsCoupledOscillatorSol`,
  `isCoupledOscillatorSol_iff_iteratedDeriv`, linearity lemmas.
* Line 178 & Section 5.3 (line 350): `coupledOscEnergy`, `isCoupledOscillatorSol_rotate_iff`,
  `IsDampedMathieuSol`, `isCoupledOscillatorSol_zero_coupling_iff`,
  `isCoupledOscillatorSol_neg_coupling_snd_neg`, `isCoupledOscillatorSol_swap_neg_coupling`,
  `omegaR`, `resonance_freq_distinct`, `resonance_freq_pos_of_abs_lt_two`.
* Eq. (12) (lines 180–192): `coupledOscPolyField`, `coupledOscPolyFieldPhase`,
  `circleConstraintPoly6`, `coupledOscPolyField4D`, `isCoupledOscillatorSol_iff_exists_polyLift`,
  `hasDerivAt_coupledOscPolyFieldPhase_circle_iff`,
  `isCoupledOscillatorSol_zero_freq_zero_phase_iff_4D`.
* Eqs. (13)–(14) (lines 193–206): `meanSqAmpPoly`, SOS soundness theorems, positive
  witnesses, and Eq. (14) counterexamples.

## Formalization Notes

In `template.tex` (`arXiv:2110.12021v1`), Eq. (14) (line 203)
prints the extra constraint `S(x₁, x₂, y₁, y₂, x₃, x₄)(1 - x₃² - x₄²) ∈ S[x₁, x₂, y₁, y₂, x₃, x₄]`
in addition to the equality $\mathcal{S}$-procedure certificate on `1 - x₃² - x₄² = 0`. Because
`1 - x₃² - x₄²` changes sign across `x₃² + x₄² = 1`, requiring
`IsSumSq (S * circleConstraintPoly6)` forces `S` to vanish identically on `x₃² + x₄² = 1`
(`eval_eq_zero_on_circle_of_isSumSq_mul_circleConstraintPoly6`), fails for every nonzero constant
`S = C c` (`isSumSq_C_mul_circleConstraintPoly6_iff`, with explicit counterexamples at `c = -1 / 2`
and `c = 1 / 2`), and fails for explicit negative-definite quadratic multipliers `S` certifying
`U = 0` under `Dynamics.AuxiliaryFunction.IsEqualitySOSCert` at `h = 1 / 4`
(`isEqualitySOSCert_parametric_stable_witness`,
`not_isSumSq_witnessParamQuadS_mul_circleConstraintPoly6`).
-/

public section

open Filter MvPolynomial PaperLib
open scoped Topology

namespace Papers.arxiv_2110_12021

/-! ### 1. First-Order and Second-Order Coupled Oscillator Equations -/

/-- A pair `(x₁, x₂)` solves the parametrically driven coupled oscillator system with parameters
`(ω₀, g, h, γ, r, φ)` if there exist velocities `(y₁, y₂)` solving the first-order ODE on `ℝ`. -/
@[expose, nolint defsWithUnderscore]
def IsCoupledOscillatorSol (ω₀ g h γ r φ : ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  ∃ y₁ y₂ : ℝ → ℝ, ∀ t : ℝ,
    HasDerivAt x₁ (y₁ t) t ∧ HasDerivAt x₂ (y₂ t) t ∧
    HasDerivAt y₁ (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + φ / 2)) * x₁ t -
      ω₀ * g * y₁ t + ω₀ * r * y₂ t) t ∧
    HasDerivAt y₂ (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t - φ / 2)) * x₂ t -
      ω₀ * g * y₂ t - ω₀ * r * y₁ t) t

/-- Definitional formula for `IsCoupledOscillatorSol`. -/
theorem isCoupledOscillatorSol_def (ω₀ g h γ r φ : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ =
      (∃ y₁ y₂ : ℝ → ℝ, ∀ t : ℝ,
        HasDerivAt x₁ (y₁ t) t ∧ HasDerivAt x₂ (y₂ t) t ∧
        HasDerivAt y₁ (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + φ / 2)) * x₁ t -
          ω₀ * g * y₁ t + ω₀ * r * y₂ t) t ∧
        HasDerivAt y₂ (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t - φ / 2)) * x₂ t -
          ω₀ * g * y₂ t - ω₀ * r * y₁ t) t) := rfl

/-- Characterization of `IsCoupledOscillatorSol`. -/
@[simp, grind =] theorem isCoupledOscillatorSol_iff {ω₀ g h γ r φ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ ↔
      ∃ y₁ y₂ : ℝ → ℝ, ∀ t : ℝ,
        HasDerivAt x₁ (y₁ t) t ∧ HasDerivAt x₂ (y₂ t) t ∧
        HasDerivAt y₁ (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + φ / 2)) * x₁ t -
          ω₀ * g * y₁ t + ω₀ * r * y₂ t) t ∧
        HasDerivAt y₂ (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t - φ / 2)) * x₂ t -
          ω₀ * g * y₂ t - ω₀ * r * y₁ t) t := Iff.rfl

/-- Equivalence between `IsCoupledOscillatorSol` and the second-order `iteratedDeriv 2` system on
twice-differentiable trajectories `(x₁, x₂)`. -/
theorem isCoupledOscillatorSol_iff_iteratedDeriv {ω₀ g h γ r φ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ ↔
      Differentiable ℝ x₁ ∧ Differentiable ℝ x₂ ∧
      Differentiable ℝ (deriv x₁) ∧ Differentiable ℝ (deriv x₂) ∧
      ∀ t : ℝ,
        iteratedDeriv 2 x₁ t + ω₀ ^ 2 * (1 + h * Real.sin (γ * t + φ / 2)) * x₁ t +
          ω₀ * g * deriv x₁ t - ω₀ * r * deriv x₂ t = 0 ∧
        iteratedDeriv 2 x₂ t + ω₀ ^ 2 * (1 + h * Real.sin (γ * t - φ / 2)) * x₂ t +
          ω₀ * g * deriv x₂ t + ω₀ * r * deriv x₁ t = 0 := by
  refine ⟨fun ⟨y₁, y₂, hy⟩ ↦ ?_, fun ⟨hx₁, hx₂, hdx₁, hdx₂, heq⟩ ↦ ?_⟩
  · have hy₁ : y₁ = deriv x₁ := funext fun t ↦ (hy t).1.deriv.symm
    have hy₂ : y₂ = deriv x₂ := funext fun t ↦ (hy t).2.1.deriv.symm
    refine ⟨fun t ↦ (hy t).1.differentiableAt, fun t ↦ (hy t).2.1.differentiableAt,
      fun t ↦ hy₁ ▸ (hy t).2.2.1.differentiableAt,
      fun t ↦ hy₂ ▸ (hy t).2.2.2.differentiableAt, fun t ↦ ?_⟩
    have h2₁ : iteratedDeriv 2 x₁ t = deriv y₁ t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, ← hy₁]
    have h2₂ : iteratedDeriv 2 x₂ t = deriv y₂ t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, ← hy₂]
    rw [h2₁, h2₂, (hy t).2.2.1.deriv, (hy t).2.2.2.deriv, (hy t).1.deriv, (hy t).2.1.deriv]
    exact ⟨by ring, by ring⟩
  · refine ⟨deriv x₁, deriv x₂, fun t ↦ ⟨(hx₁ t).hasDerivAt, (hx₂ t).hasDerivAt, ?_, ?_⟩⟩
    · have h := (heq t).1; rw [iteratedDeriv_succ, iteratedDeriv_one] at h
      exact (hdx₁ t).hasDerivAt.congr_deriv (by linarith)
    · have h := (heq t).2; rw [iteratedDeriv_succ, iteratedDeriv_one] at h
      exact (hdx₂ t).hasDerivAt.congr_deriv (by linarith)

/-- The zero trajectory `(0, 0)` solves `IsCoupledOscillatorSol`. -/
theorem isCoupledOscillatorSol_zero (ω₀ g h γ r φ : ℝ) :
    IsCoupledOscillatorSol ω₀ g h γ r φ 0 0 := by
  refine ⟨0, 0, fun t ↦ ?_⟩
  simp only [Pi.zero_apply, mul_zero, sub_zero, add_zero]
  exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0, hasDerivAt_const t 0, hasDerivAt_const t 0⟩

/-- Sums of coupled oscillator solutions remain solutions. -/
theorem IsCoupledOscillatorSol.add {ω₀ g h γ r φ : ℝ} {x₁ x₂ u₁ u₂ : ℝ → ℝ}
    (hx : IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂)
    (hu : IsCoupledOscillatorSol ω₀ g h γ r φ u₁ u₂) :
    IsCoupledOscillatorSol ω₀ g h γ r φ (x₁ + u₁) (x₂ + u₂) := by
  obtain ⟨y₁, y₂, hy⟩ := hx; obtain ⟨v₁, v₂, hv⟩ := hu
  refine ⟨y₁ + v₁, y₂ + v₂, fun t ↦ ⟨(hy t).1.add (hv t).1, (hy t).2.1.add (hv t).2.1, ?_, ?_⟩⟩
  · exact ((hy t).2.2.1.add (hv t).2.2.1).congr_deriv (by simp only [Pi.add_apply]; ring)
  · exact ((hy t).2.2.2.add (hv t).2.2.2).congr_deriv (by simp only [Pi.add_apply]; ring)

/-- Scalar multiples of coupled oscillator solutions remain solutions. -/
theorem IsCoupledOscillatorSol.smul {ω₀ g h γ r φ : ℝ} (c : ℝ) {x₁ x₂ : ℝ → ℝ}
    (hx : IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂) :
    IsCoupledOscillatorSol ω₀ g h γ r φ (c • x₁) (c • x₂) := by
  obtain ⟨y₁, y₂, hy⟩ := hx
  refine ⟨c • y₁, c • y₂, fun t ↦ ⟨(hy t).1.const_smul c, (hy t).2.1.const_smul c, ?_, ?_⟩⟩
  · exact ((hy t).2.2.1.const_smul c).congr_deriv (by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  · exact ((hy t).2.2.2.const_smul c).congr_deriv (by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Negations of coupled oscillator solutions remain solutions. -/
theorem IsCoupledOscillatorSol.neg {ω₀ g h γ r φ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hx : IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂) :
    IsCoupledOscillatorSol ω₀ g h γ r φ (-x₁) (-x₂) := by
  simpa only [neg_one_smul] using hx.smul (-1)

/-- Differences of coupled oscillator solutions remain solutions. -/
theorem IsCoupledOscillatorSol.sub {ω₀ g h γ r φ : ℝ} {x₁ x₂ u₁ u₂ : ℝ → ℝ}
    (hx : IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂)
    (hu : IsCoupledOscillatorSol ω₀ g h γ r φ u₁ u₂) :
    IsCoupledOscillatorSol ω₀ g h γ r φ (x₁ - u₁) (x₂ - u₂) := by
  simpa only [sub_eq_add_neg] using hx.add hu.neg

/-! ### 2. Energy Balance, Symmetries, Mathieu Decoupling, and Resonance Frequencies -/

/-- Total mechanical energy `(y₁(t)² + y₂(t)² + ω₀² (x₁(t)² + x₂(t)²)) / 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coupledOscEnergy (ω₀ : ℝ) (x₁ x₂ y₁ y₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (y₁ t ^ 2 + y₂ t ^ 2 + ω₀ ^ 2 * (x₁ t ^ 2 + x₂ t ^ 2)) / 2

/-- Definitional formula for `coupledOscEnergy`. -/
theorem coupledOscEnergy_def (ω₀ : ℝ) (x₁ x₂ y₁ y₂ : ℝ → ℝ) :
    coupledOscEnergy ω₀ x₁ x₂ y₁ y₂ =
      fun t ↦ (y₁ t ^ 2 + y₂ t ^ 2 + ω₀ ^ 2 * (x₁ t ^ 2 + x₂ t ^ 2)) / 2 := rfl

/-- Pointwise evaluation formula for `coupledOscEnergy`. -/
@[simp, grind =] theorem coupledOscEnergy_apply (ω₀ : ℝ) (x₁ x₂ y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    coupledOscEnergy ω₀ x₁ x₂ y₁ y₂ t =
      (y₁ t ^ 2 + y₂ t ^ 2 + ω₀ ^ 2 * (x₁ t ^ 2 + x₂ t ^ 2)) / 2 := rfl

/-- Total mechanical energy is nonnegative. -/
theorem coupledOscEnergy_nonneg (ω₀ : ℝ) (x₁ x₂ y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    0 ≤ coupledOscEnergy ω₀ x₁ x₂ y₁ y₂ t := by rw [coupledOscEnergy_apply]; positivity

/-- Exact time derivative of `coupledOscEnergy`: the coupling parameter `r` cancels identically. -/
theorem hasDerivAt_coupledOscEnergy {ω₀ g h γ r φ : ℝ} {x₁ x₂ y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (y₁ t) t) (hx₂ : HasDerivAt x₂ (y₂ t) t)
    (hy₁ : HasDerivAt y₁ (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + φ / 2)) * x₁ t -
      ω₀ * g * y₁ t + ω₀ * r * y₂ t) t)
    (hy₂ : HasDerivAt y₂ (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t - φ / 2)) * x₂ t -
      ω₀ * g * y₂ t - ω₀ * r * y₁ t) t) :
    HasDerivAt (coupledOscEnergy ω₀ x₁ x₂ y₁ y₂)
      (-ω₀ * g * (y₁ t ^ 2 + y₂ t ^ 2) - ω₀ ^ 2 * h *
        (Real.sin (γ * t + φ / 2) * x₁ t * y₁ t +
          Real.sin (γ * t - φ / 2) * x₂ t * y₂ t)) t := by
  have hd := (((hy₁.pow 2).add (hy₂.pow 2)).add
    (((hx₁.pow 2).add (hx₂.pow 2)).const_mul (ω₀ ^ 2))).div_const 2
  refine hd.congr_deriv ?_
  simp only [Nat.cast_ofNat]
  ring

/-- **Energy conservation** when `g = 0` and `h = 0`, for arbitrary `r`, `γ`, `φ`. -/
theorem coupledOscEnergy_eq_initial_of_undamped_unforced {ω₀ γ r φ : ℝ} {x₁ x₂ y₁ y₂ : ℝ → ℝ}
    (hsol : ∀ t : ℝ,
      HasDerivAt x₁ (y₁ t) t ∧ HasDerivAt x₂ (y₂ t) t ∧
      HasDerivAt y₁ (-ω₀ ^ 2 * (1 + 0 * Real.sin (γ * t + φ / 2)) * x₁ t -
        ω₀ * 0 * y₁ t + ω₀ * r * y₂ t) t ∧
      HasDerivAt y₂ (-ω₀ ^ 2 * (1 + 0 * Real.sin (γ * t - φ / 2)) * x₂ t -
        ω₀ * 0 * y₂ t - ω₀ * r * y₁ t) t) (t : ℝ) :
    coupledOscEnergy ω₀ x₁ x₂ y₁ y₂ t = coupledOscEnergy ω₀ x₁ x₂ y₁ y₂ 0 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (coupledOscEnergy ω₀ x₁ x₂ y₁ y₂) 0 s := fun s ↦ by
    simpa only [mul_zero, zero_mul, neg_zero, sub_zero] using
      hasDerivAt_coupledOscEnergy (hsol s).1 (hsol s).2.1 (hsol s).2.2.1 (hsol s).2.2.2
  have hmono := monotone_of_hasDerivAt_nonneg hderiv fun _ ↦ le_rfl
  have hanti := antitone_of_hasDerivAt_nonpos hderiv fun _ ↦ le_rfl
  rcases le_total 0 t with ht | ht
  · exact le_antisymm (hanti ht) (hmono ht)
  · exact le_antisymm (hmono ht) (hanti ht)

/-- **Energy conservation** phrased directly on `IsCoupledOscillatorSol ω₀ 0 0 γ r φ x₁ x₂`. -/
theorem coupledOscEnergy_eq_initial_of_sol {ω₀ γ r φ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hsol : IsCoupledOscillatorSol ω₀ 0 0 γ r φ x₁ x₂) (t : ℝ) :
    coupledOscEnergy ω₀ x₁ x₂ (deriv x₁) (deriv x₂) t =
      coupledOscEnergy ω₀ x₁ x₂ (deriv x₁) (deriv x₂) 0 := by
  obtain ⟨y₁, y₂, hy⟩ := hsol
  have hy₁ : y₁ = deriv x₁ := funext fun s ↦ (hy s).1.deriv.symm
  have hy₂ : y₂ = deriv x₂ := funext fun s ↦ (hy s).2.1.deriv.symm
  rw [← hy₁, ← hy₂]
  exact coupledOscEnergy_eq_initial_of_undamped_unforced hy t

/-- **Energy dissipation** when `h = 0` and `0 ≤ ω₀ * g`, independent of the coupling `r`. -/
theorem coupledOscEnergy_antitone_of_unforced_damped {ω₀ g γ r φ : ℝ} (hωg : 0 ≤ ω₀ * g)
    {x₁ x₂ y₁ y₂ : ℝ → ℝ}
    (hsol : ∀ t : ℝ,
      HasDerivAt x₁ (y₁ t) t ∧ HasDerivAt x₂ (y₂ t) t ∧
      HasDerivAt y₁ (-ω₀ ^ 2 * (1 + 0 * Real.sin (γ * t + φ / 2)) * x₁ t -
        ω₀ * g * y₁ t + ω₀ * r * y₂ t) t ∧
      HasDerivAt y₂ (-ω₀ ^ 2 * (1 + 0 * Real.sin (γ * t - φ / 2)) * x₂ t -
        ω₀ * g * y₂ t - ω₀ * r * y₁ t) t) :
    Antitone (coupledOscEnergy ω₀ x₁ x₂ y₁ y₂) := by
  refine antitone_of_hasDerivAt_nonpos (f' := fun t ↦ -ω₀ * g * (y₁ t ^ 2 + y₂ t ^ 2))
    (fun t ↦ ?_) fun t ↦ ?_
  · exact (hasDerivAt_coupledOscEnergy (hsol t).1 (hsol t).2.1
      (hsol t).2.2.1 (hsol t).2.2.2).congr_deriv (by ring)
  · simp only [Pi.zero_apply]
    nlinarith [sq_nonneg (y₁ t), sq_nonneg (y₂ t)]

/-- **Energy dissipation** on `IsCoupledOscillatorSol ω₀ g 0 γ r φ x₁ x₂` when `0 ≤ ω₀ * g`. -/
theorem coupledOscEnergy_antitone_of_sol {ω₀ g γ r φ : ℝ} (hωg : 0 ≤ ω₀ * g)
    {x₁ x₂ : ℝ → ℝ} (hsol : IsCoupledOscillatorSol ω₀ g 0 γ r φ x₁ x₂) :
    Antitone (coupledOscEnergy ω₀ x₁ x₂ (deriv x₁) (deriv x₂)) := by
  obtain ⟨y₁, y₂, hy⟩ := hsol
  have hy₁ : y₁ = deriv x₁ := funext fun s ↦ (hy s).1.deriv.symm
  have hy₂ : y₂ = deriv x₂ := funext fun s ↦ (hy s).2.1.deriv.symm
  rw [← hy₁, ← hy₂]
  exact coupledOscEnergy_antitone_of_unforced_damped hωg hy

/-- Planar `SO(2)` rotational equivariance at zero phase difference `φ = 0`. -/
theorem IsCoupledOscillatorSol.rotate {ω₀ g h γ r : ℝ} (θ : ℝ) {x₁ x₂ : ℝ → ℝ}
    (hx : IsCoupledOscillatorSol ω₀ g h γ r 0 x₁ x₂) :
    IsCoupledOscillatorSol ω₀ g h γ r 0
      (fun t ↦ Real.cos θ * x₁ t + Real.sin θ * x₂ t)
      (fun t ↦ -Real.sin θ * x₁ t + Real.cos θ * x₂ t) := by
  obtain ⟨y₁, y₂, hy⟩ := hx
  refine ⟨fun t ↦ Real.cos θ * y₁ t + Real.sin θ * y₂ t,
    fun t ↦ -Real.sin θ * y₁ t + Real.cos θ * y₂ t, fun t ↦ ?_⟩
  have h1 := (hy t).1; have h2 := (hy t).2.1
  have h3 := (hy t).2.2.1; have h4 := (hy t).2.2.2
  simp only [zero_div, add_zero, sub_zero] at h3 h4 ⊢
  refine ⟨(h1.const_mul _).add (h2.const_mul _), (h1.const_mul _).add (h2.const_mul _), ?_, ?_⟩
  · exact ((h3.const_mul (Real.cos θ)).add (h4.const_mul (Real.sin θ))).congr_deriv (by ring)
  · exact ((h3.const_mul (-Real.sin θ)).add (h4.const_mul (Real.cos θ))).congr_deriv (by ring)

/-- Bidirectional `SO(2)` rotational invariance of the solution space at `φ = 0`. -/
theorem isCoupledOscillatorSol_rotate_iff {ω₀ g h γ r : ℝ} (θ : ℝ) {x₁ x₂ : ℝ → ℝ} :
    IsCoupledOscillatorSol ω₀ g h γ r 0
        (fun t ↦ Real.cos θ * x₁ t + Real.sin θ * x₂ t)
        (fun t ↦ -Real.sin θ * x₁ t + Real.cos θ * x₂ t) ↔
      IsCoupledOscillatorSol ω₀ g h γ r 0 x₁ x₂ := by
  refine ⟨fun hrot ↦ ?_, fun hx ↦ hx.rotate θ⟩
  have hback := hrot.rotate (-θ)
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have heq₁ : (fun t ↦ Real.cos (-θ) * (Real.cos θ * x₁ t + Real.sin θ * x₂ t) +
      Real.sin (-θ) * (-Real.sin θ * x₁ t + Real.cos θ * x₂ t)) = x₁ := by
    ext t; simp only [Real.cos_neg, Real.sin_neg]
    calc Real.cos θ * (Real.cos θ * x₁ t + Real.sin θ * x₂ t) +
          -Real.sin θ * (-Real.sin θ * x₁ t + Real.cos θ * x₂ t)
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * x₁ t := by ring
      _ = x₁ t := by rw [hcs, one_mul]
  have heq₂ : (fun t ↦ -Real.sin (-θ) * (Real.cos θ * x₁ t + Real.sin θ * x₂ t) +
      Real.cos (-θ) * (-Real.sin θ * x₁ t + Real.cos θ * x₂ t)) = x₂ := by
    ext t; simp only [Real.cos_neg, Real.sin_neg]
    calc -(-Real.sin θ) * (Real.cos θ * x₁ t + Real.sin θ * x₂ t) +
          Real.cos θ * (-Real.sin θ * x₁ t + Real.cos θ * x₂ t)
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * x₂ t := by ring
      _ = x₂ t := by rw [hcs, one_mul]
  rwa [heq₁, heq₂] at hback

/-- A real trajectory `x` solves the single damped Mathieu equation with phase `ψ`. -/
@[expose, nolint defsWithUnderscore]
def IsDampedMathieuSol (ω₀ g h γ ψ : ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ y : ℝ → ℝ, ∀ t : ℝ,
    HasDerivAt x (y t) t ∧
    HasDerivAt y (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + ψ)) * x t - ω₀ * g * y t) t

/-- Definitional formula for `IsDampedMathieuSol`. -/
theorem isDampedMathieuSol_def (ω₀ g h γ ψ : ℝ) (x : ℝ → ℝ) :
    IsDampedMathieuSol ω₀ g h γ ψ x =
      (∃ y : ℝ → ℝ, ∀ t : ℝ,
        HasDerivAt x (y t) t ∧
        HasDerivAt y (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + ψ)) * x t - ω₀ * g * y t) t) := rfl

/-- Characterization of `IsDampedMathieuSol`. -/
@[simp, grind =] theorem isDampedMathieuSol_iff {ω₀ g h γ ψ : ℝ} {x : ℝ → ℝ} :
    IsDampedMathieuSol ω₀ g h γ ψ x ↔
      ∃ y : ℝ → ℝ, ∀ t : ℝ,
        HasDerivAt x (y t) t ∧
        HasDerivAt y (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + ψ)) * x t - ω₀ * g * y t) t := Iff.rfl

/-- Second-order `iteratedDeriv 2` characterization of `IsDampedMathieuSol`. -/
theorem isDampedMathieuSol_iff_iteratedDeriv {ω₀ g h γ ψ : ℝ} {x : ℝ → ℝ} :
    IsDampedMathieuSol ω₀ g h γ ψ x ↔
      Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
      ∀ t : ℝ,
        iteratedDeriv 2 x t + ω₀ ^ 2 * (1 + h * Real.sin (γ * t + ψ)) * x t +
          ω₀ * g * deriv x t = 0 := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨hx, hdx, heq⟩ ↦ ?_⟩
  · have hy_eq : y = deriv x := funext fun t ↦ (hy t).1.deriv.symm
    refine ⟨fun t ↦ (hy t).1.differentiableAt, fun t ↦ hy_eq ▸ (hy t).2.differentiableAt, ?_⟩
    intro t
    have h2 : iteratedDeriv 2 x t = deriv y t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, ← hy_eq]
    rw [h2, (hy t).2.deriv, (hy t).1.deriv]; ring
  · refine ⟨deriv x, fun t ↦ ⟨(hx t).hasDerivAt, ?_⟩⟩
    have h := heq t; rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    exact (hdx t).hasDerivAt.congr_deriv (by linarith)

/-- **Zero-coupling Mathieu decoupling (`r = 0`)**: the coupled system decouples into two
independent damped Mathieu equations with phases `± φ / 2`. -/
theorem isCoupledOscillatorSol_zero_coupling_iff {ω₀ g h γ φ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsCoupledOscillatorSol ω₀ g h γ 0 φ x₁ x₂ ↔
      IsDampedMathieuSol ω₀ g h γ (φ / 2) x₁ ∧ IsDampedMathieuSol ω₀ g h γ (-φ / 2) x₂ := by
  have harg : ∀ t : ℝ, γ * t - φ / 2 = γ * t + -φ / 2 := fun t ↦ by rw [sub_eq_add_neg, neg_div]
  refine ⟨fun ⟨y₁, y₂, hy⟩ ↦ ⟨⟨y₁, fun t ↦ ?_⟩, ⟨y₂, fun t ↦ ?_⟩⟩,
    fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦ ⟨y₁, y₂, fun t ↦ ?_⟩⟩
  · have h3 := (hy t).2.2.1; simp only [mul_zero, zero_mul, add_zero] at h3; exact ⟨(hy t).1, h3⟩
  · have h4 := (hy t).2.2.2; simp only [mul_zero, zero_mul, sub_zero, harg t] at h4
    exact ⟨(hy t).2.1, h4⟩
  · simp only [mul_zero, zero_mul, add_zero, sub_zero, harg t]
    exact ⟨(hy₁ t).1, (hy₂ t).1, (hy₁ t).2, (hy₂ t).2⟩

/-- Flipping the sign of `x₂` negates the coupling `r ↦ -r` for arbitrary phase `φ`. -/
theorem isCoupledOscillatorSol_neg_coupling_snd_neg {ω₀ g h γ r φ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsCoupledOscillatorSol ω₀ g h γ (-r) φ x₁ (-x₂) ↔
      IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ := by
  have helper : ∀ r₀ {u₁ u₂ : ℝ → ℝ}, IsCoupledOscillatorSol ω₀ g h γ r₀ φ u₁ u₂ →
      IsCoupledOscillatorSol ω₀ g h γ (-r₀) φ u₁ (-u₂) := by
    intro r₀ u₁ u₂ ⟨y₁, y₂, hy⟩
    refine ⟨y₁, -y₂, fun t ↦ ⟨(hy t).1, (hy t).2.1.neg, ?_, ?_⟩⟩
    · exact (hy t).2.2.1.congr_deriv (by simp only [Pi.neg_apply]; ring)
    · exact (hy t).2.2.2.neg.congr_deriv (by simp only [Pi.neg_apply]; ring)
  exact ⟨fun hneg ↦ by simpa only [neg_neg] using helper (-r) hneg, helper r⟩

/-- Swapping `(x₁, x₂)` negates both the coupling `r` and the phase difference `φ`. -/
theorem isCoupledOscillatorSol_swap_neg_coupling_neg_phase {ω₀ g h γ r φ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsCoupledOscillatorSol ω₀ g h γ (-r) (-φ) x₁ x₂ ↔
      IsCoupledOscillatorSol ω₀ g h γ r φ x₂ x₁ := by
  have helper : ∀ r₀ φ₀ {u₁ u₂ : ℝ → ℝ}, IsCoupledOscillatorSol ω₀ g h γ r₀ φ₀ u₁ u₂ →
      IsCoupledOscillatorSol ω₀ g h γ (-r₀) (-φ₀) u₂ u₁ := by
    intro r₀ φ₀ u₁ u₂ ⟨y₁, y₂, hy⟩
    refine ⟨y₂, y₁, fun t ↦ ⟨(hy t).2.1, (hy t).1, ?_, ?_⟩⟩
    · exact (hy t).2.2.2.congr_deriv (by simp only [neg_div, ← sub_eq_add_neg]; ring)
    · exact (hy t).2.2.1.congr_deriv (by simp only [neg_div, sub_neg_eq_add]; ring)
  exact ⟨fun hswap ↦ by simpa only [neg_neg] using helper (-r) (-φ) hswap, helper r φ⟩

/-- At `φ = 0`, negating the coupling `r ↦ -r` swaps the roles of `x₁` and `x₂`. -/
theorem isCoupledOscillatorSol_swap_neg_coupling {ω₀ g h γ r : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsCoupledOscillatorSol ω₀ g h γ (-r) 0 x₁ x₂ ↔
      IsCoupledOscillatorSol ω₀ g h γ r 0 x₂ x₁ := by
  simpa only [neg_zero] using
    (isCoupledOscillatorSol_swap_neg_coupling_neg_phase (ω₀ := ω₀) (g := g) (h := h) (γ := γ)
      (r := r) (φ := 0) (x₁ := x₁) (x₂ := x₂))

/-- Effective coupled resonance frequency `Ω_r = ω₀ * √(1 + (r² - g²) / 4)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def omegaR (ω₀ g r : ℝ) : ℝ := ω₀ * Real.sqrt (1 + (r ^ 2 - g ^ 2) / 4)

/-- Definitional formula for `omegaR`. -/
theorem omegaR_def (ω₀ g r : ℝ) :
    omegaR ω₀ g r = ω₀ * Real.sqrt (1 + (r ^ 2 - g ^ 2) / 4) := rfl

/-- Square identity for `omegaR` whenever `0 ≤ 1 + (r² - g²) / 4`. -/
theorem omegaR_sq {ω₀ g r : ℝ} (hpos : 0 ≤ 1 + (r ^ 2 - g ^ 2) / 4) :
    omegaR ω₀ g r ^ 2 = ω₀ ^ 2 * (1 + (r ^ 2 - g ^ 2) / 4) := by
  rw [omegaR_def, mul_pow, Real.sq_sqrt hpos]

/-- Nonnegativity of `omegaR` for `0 ≤ ω₀`. -/
theorem omegaR_nonneg {ω₀ g r : ℝ} (hω : 0 ≤ ω₀) : 0 ≤ omegaR ω₀ g r :=
  mul_nonneg hω (Real.sqrt_nonneg _)

/-- Strict positivity of `omegaR` for `0 < ω₀` and `0 < 1 + (r² - g²) / 4`. -/
theorem omegaR_pos {ω₀ g r : ℝ} (hω : 0 < ω₀) (hpos : 0 < 1 + (r ^ 2 - g ^ 2) / 4) :
    0 < omegaR ω₀ g r := mul_pos hω (Real.sqrt_pos.mpr hpos)

/-- Specialization of `omegaR` at zero coupling `r = 0`. -/
theorem omegaR_zero_coupling (ω₀ g : ℝ) : omegaR ω₀ g 0 = ω₀ * Real.sqrt (1 - g ^ 2 / 4) := by
  rw [omegaR_def]; ring_nf

/-- Specialization of `omegaR` at `g = 0, r = 0`. -/
theorem omegaR_zero_damping_zero_coupling (ω₀ : ℝ) : omegaR ω₀ 0 0 = ω₀ := by simp [omegaR_def]

/-- Separation between `2 * Ω_r - ω₀ * r`, `2 * Ω_r`, and `2 * Ω_r + ω₀ * r`. -/
theorem resonance_freq_diff (ω₀ g r : ℝ) :
    (2 * omegaR ω₀ g r + ω₀ * r) - 2 * omegaR ω₀ g r = ω₀ * r ∧
    2 * omegaR ω₀ g r - (2 * omegaR ω₀ g r - ω₀ * r) = ω₀ * r := ⟨by ring, by ring⟩

/-- Pairwise distinctness of the three resonance frequencies when `ω₀ ≠ 0` and `r ≠ 0`. -/
theorem resonance_freq_distinct {ω₀ g r : ℝ} (hω : ω₀ ≠ 0) (hr : r ≠ 0) :
    2 * omegaR ω₀ g r - ω₀ * r ≠ 2 * omegaR ω₀ g r ∧
    2 * omegaR ω₀ g r ≠ 2 * omegaR ω₀ g r + ω₀ * r ∧
    2 * omegaR ω₀ g r - ω₀ * r ≠ 2 * omegaR ω₀ g r + ω₀ * r := by
  have hωr : ω₀ * r ≠ 0 := mul_ne_zero hω hr
  exact ⟨fun h ↦ hωr (by linarith), fun h ↦ hωr (by linarith), fun h ↦ hωr (by linarith)⟩

/-- Difference-of-squares identity `(2 * Ω_r)² - (ω₀ * r)² = ω₀² * (4 - g²)`. -/
theorem two_omegaR_sq_sub_coupling_sq {ω₀ g r : ℝ} (hpos : 0 ≤ 1 + (r ^ 2 - g ^ 2) / 4) :
    (2 * omegaR ω₀ g r) ^ 2 - (ω₀ * r) ^ 2 = ω₀ ^ 2 * (4 - g ^ 2) := by
  rw [mul_pow, omegaR_sq hpos]; ring

/-- In the underdamped regime `|g| < 2` with `0 < ω₀`, all three resonance frequencies are
strictly positive. -/
theorem resonance_freq_pos_of_abs_lt_two {ω₀ g r : ℝ} (hω : 0 < ω₀) (hg : |g| < 2) :
    0 < 2 * omegaR ω₀ g r - ω₀ * r ∧ 0 < 2 * omegaR ω₀ g r ∧ 0 < 2 * omegaR ω₀ g r + ω₀ * r := by
  have hg2 : g ^ 2 < 4 := by have := sq_lt_sq' (abs_lt.mp hg).1 (abs_lt.mp hg).2; linarith
  have hpos : 0 < 1 + (r ^ 2 - g ^ 2) / 4 := by nlinarith [sq_nonneg r]
  have hOm_pos : 0 < 2 * omegaR ω₀ g r := mul_pos two_pos (omegaR_pos hω hpos)
  have hsq : (ω₀ * r) ^ 2 < (2 * omegaR ω₀ g r) ^ 2 := by
    have hdiff := two_omegaR_sq_sub_coupling_sq (ω₀ := ω₀) (g := g) (r := r) hpos.le
    have hpos_rhs : 0 < ω₀ ^ 2 * (4 - g ^ 2) := mul_pos (sq_pos_of_pos hω) (by linarith)
    linarith
  have habs : |ω₀ * r| < 2 * omegaR ω₀ g r := by
    have h1 := sq_lt_sq.mp hsq; rwa [abs_of_pos hOm_pos] at h1
  have hbd := abs_lt.mp habs
  exact ⟨by linarith, hOm_pos, by linarith⟩

/-! ### 3. Autonomous 6D Polynomial Lift and 4D Reduction -/

/-- Six-dimensional autonomous polynomial vector field at `φ = 0` in coordinates
`(x₁, x₂, y₁, y₂, x₃, x₄)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coupledOscPolyField (ω₀ g h γ r : ℝ) : Fin 6 → MvPolynomial (Fin 6) ℝ :=
  ![X 2, X 3,
    -C (ω₀ ^ 2) * (1 + C h * X 4) * X 0 - C (ω₀ * g) * X 2 + C (ω₀ * r) * X 3,
    -C (ω₀ ^ 2) * (1 + C h * X 4) * X 1 - C (ω₀ * g) * X 3 - C (ω₀ * r) * X 2,
    C γ * X 5, -C γ * X 4]

/-- Definitional formula for `coupledOscPolyField`. -/
theorem coupledOscPolyField_def (ω₀ g h γ r : ℝ) :
    coupledOscPolyField ω₀ g h γ r =
      ![X 2, X 3,
        -C (ω₀ ^ 2) * (1 + C h * X 4) * X 0 - C (ω₀ * g) * X 2 + C (ω₀ * r) * X 3,
        -C (ω₀ ^ 2) * (1 + C h * X 4) * X 1 - C (ω₀ * g) * X 3 - C (ω₀ * r) * X 2,
        C γ * X 5, -C γ * X 4] := rfl

/-- Six-dimensional autonomous polynomial vector field for general phase difference `φ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coupledOscPolyFieldPhase (ω₀ g h γ r φ : ℝ) :
    Fin 6 → MvPolynomial (Fin 6) ℝ :=
  ![X 2, X 3,
    -C (ω₀ ^ 2) * (1 + C h * (C (Real.cos (φ / 2)) * X 4 + C (Real.sin (φ / 2)) * X 5)) * X 0 -
      C (ω₀ * g) * X 2 + C (ω₀ * r) * X 3,
    -C (ω₀ ^ 2) * (1 + C h * (C (Real.cos (φ / 2)) * X 4 - C (Real.sin (φ / 2)) * X 5)) * X 1 -
      C (ω₀ * g) * X 3 - C (ω₀ * r) * X 2,
    C γ * X 5, -C γ * X 4]

/-- Definitional formula for `coupledOscPolyFieldPhase`. -/
theorem coupledOscPolyFieldPhase_def (ω₀ g h γ r φ : ℝ) :
    coupledOscPolyFieldPhase ω₀ g h γ r φ =
      ![X 2, X 3,
        -C (ω₀ ^ 2) *
            (1 + C h * (C (Real.cos (φ / 2)) * X 4 + C (Real.sin (φ / 2)) * X 5)) * X 0 -
          C (ω₀ * g) * X 2 + C (ω₀ * r) * X 3,
        -C (ω₀ ^ 2) *
            (1 + C h * (C (Real.cos (φ / 2)) * X 4 - C (Real.sin (φ / 2)) * X 5)) * X 1 -
          C (ω₀ * g) * X 3 - C (ω₀ * r) * X 2,
        C γ * X 5, -C γ * X 4] := rfl

/-- At `φ = 0`, `coupledOscPolyFieldPhase` equals `coupledOscPolyField`. -/
@[simp] theorem coupledOscPolyFieldPhase_zero (ω₀ g h γ r : ℝ) :
    coupledOscPolyFieldPhase ω₀ g h γ r 0 = coupledOscPolyField ω₀ g h γ r := by
  ext i; fin_cases i <;> simp [coupledOscPolyFieldPhase_def, coupledOscPolyField_def]

/-- Coordinate evaluation of `coupledOscPolyFieldPhase`. -/
@[simp, grind =] theorem eval_coupledOscPolyFieldPhase (ω₀ g h γ r φ : ℝ) (z : Fin 6 → ℝ)
    (i : Fin 6) :
    eval z (coupledOscPolyFieldPhase ω₀ g h γ r φ i) =
      ![z 2, z 3,
        -ω₀ ^ 2 * (1 + h * (Real.cos (φ / 2) * z 4 + Real.sin (φ / 2) * z 5)) * z 0 -
          ω₀ * g * z 2 + ω₀ * r * z 3,
        -ω₀ ^ 2 * (1 + h * (Real.cos (φ / 2) * z 4 - Real.sin (φ / 2) * z 5)) * z 1 -
          ω₀ * g * z 3 - ω₀ * r * z 2,
        γ * z 5, -γ * z 4] i := by
  fin_cases i <;> simp [coupledOscPolyFieldPhase_def]

/-- Unit-circle constraint polynomial `1 - x₃² - x₄²` in `MvPolynomial (Fin 6) ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def circleConstraintPoly6 : MvPolynomial (Fin 6) ℝ := 1 - X 4 ^ 2 - X 5 ^ 2

/-- Definitional formula for `circleConstraintPoly6`. -/
theorem circleConstraintPoly6_def :
    circleConstraintPoly6 = (1 : MvPolynomial (Fin 6) ℝ) - X 4 ^ 2 - X 5 ^ 2 := rfl

/-- Pointwise evaluation of `circleConstraintPoly6`. -/
@[simp, grind =] theorem eval_circleConstraintPoly6 (z : Fin 6 → ℝ) :
    eval z circleConstraintPoly6 = 1 - z 4 ^ 2 - z 5 ^ 2 := by simp [circleConstraintPoly6_def]

/-- Zero locus characterization of `circleConstraintPoly6`. -/
theorem eval_circleConstraintPoly6_eq_zero_iff (z : Fin 6 → ℝ) :
    eval z circleConstraintPoly6 = 0 ↔ z 4 ^ 2 + z 5 ^ 2 = 1 := by
  rw [eval_circleConstraintPoly6]; constructor <;> intro hz <;> linarith

/-- Along any trajectory of `coupledOscPolyFieldPhase`, `circleConstraintPoly6` vanishes
identically
if and only if it vanishes at `t = 0`. -/
theorem eval_circleConstraintPoly6_eq_zero_iff_initial {ω₀ g h γ r φ : ℝ} {z : ℝ → Fin 6 → ℝ}
    (hz : ∀ t : ℝ, HasDerivAt z (fun i ↦ eval (z t) (coupledOscPolyFieldPhase ω₀ g h γ r φ i)) t) :
    (∀ t : ℝ, eval (z t) circleConstraintPoly6 = 0) ↔ eval (z 0) circleConstraintPoly6 = 0 := by
  have h4 : ∀ t : ℝ, HasDerivAt (fun s ↦ z s 4) (γ * z t 5) t := fun t ↦ by
    simpa only [eval_coupledOscPolyFieldPhase, Matrix.cons_val] using (hasDerivAt_pi.mp (hz t) 4)
  have h5 : ∀ t : ℝ, HasDerivAt (fun s ↦ z s 5) (-γ * z t 4) t := fun t ↦ by
    simpa only [eval_coupledOscPolyFieldPhase, Matrix.cons_val] using (hasDerivAt_pi.mp (hz t) 5)
  simp only [eval_circleConstraintPoly6_eq_zero_iff]
  exact ⟨fun h ↦ h 0, fun h0 t ↦ (Dynamics.AuxiliaryFunction.harmonic_sin_cos_add_sq_eq_initial h4
  h5 t).trans h0⟩

private lemma hasDerivAt_coupledOscPolyFieldPhase_of_trig (ω₀ g h γ r φ θ : ℝ)
    {z : ℝ → Fin 6 → ℝ}
    (hode : ∀ t : ℝ,
      HasDerivAt (fun s ↦ z s 0) (z t 2) t ∧
      HasDerivAt (fun s ↦ z s 1) (z t 3) t ∧
      HasDerivAt (fun s ↦ z s 2)
        (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + θ + φ / 2)) * z t 0 -
          ω₀ * g * z t 2 + ω₀ * r * z t 3) t ∧
      HasDerivAt (fun s ↦ z s 3)
        (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + θ - φ / 2)) * z t 1 -
          ω₀ * g * z t 3 - ω₀ * r * z t 2) t)
    (hsc : ∀ t : ℝ, z t 4 = Real.sin (γ * t + θ) ∧ z t 5 = Real.cos (γ * t + θ)) (t : ℝ) :
    HasDerivAt z (fun i ↦ eval (z t) (coupledOscPolyFieldPhase ω₀ g h γ r φ i)) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hode_t := hode t; have hsc_t := hsc t
  fin_cases i
  · simp only [eval_coupledOscPolyFieldPhase]; exact hode_t.1
  · simp only [eval_coupledOscPolyFieldPhase]; exact hode_t.2.1
  · simp only [eval_coupledOscPolyFieldPhase]
    exact hode_t.2.2.1.congr_deriv (by dsimp; rw [(hsc t).1, (hsc t).2, Real.sin_add]; ring)
  · simp only [eval_coupledOscPolyFieldPhase]
    exact hode_t.2.2.2.congr_deriv (by dsimp; rw [(hsc t).1, (hsc t).2, Real.sin_sub]; ring)
  · have hs := (Real.hasDerivAt_sin (γ * t + θ)).comp t
      (((hasDerivAt_id t).const_mul γ).add_const θ)
    have hsin := hs.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hsc s).1)
    simp only [eval_coupledOscPolyFieldPhase]
    exact hsin.congr_deriv (by dsimp; rw [(hsc t).2]; ring)
  · have hc := (Real.hasDerivAt_cos (γ * t + θ)).comp t
      (((hasDerivAt_id t).const_mul γ).add_const θ)
    have hcos := hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hsc s).2)
    simp only [eval_coupledOscPolyFieldPhase]
    exact hcos.congr_deriv (by dsimp; rw [(hsc t).1]; ring)

private lemma coupledOsc_coords_of_polyField (ω₀ g h γ r φ θ : ℝ) {z : ℝ → Fin 6 → ℝ}
    (hz : ∀ t : ℝ, HasDerivAt z (fun i ↦ eval (z t) (coupledOscPolyFieldPhase ω₀ g h γ r φ i)) t)
    (hsc : ∀ t : ℝ, z t 4 = Real.sin (γ * t + θ) ∧ z t 5 = Real.cos (γ * t + θ)) (t : ℝ) :
    HasDerivAt (fun s ↦ z s 0) (z t 2) t ∧
    HasDerivAt (fun s ↦ z s 1) (z t 3) t ∧
    HasDerivAt (fun s ↦ z s 2)
      (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + θ + φ / 2)) * z t 0 -
        ω₀ * g * z t 2 + ω₀ * r * z t 3) t ∧
    HasDerivAt (fun s ↦ z s 3)
      (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + θ - φ / 2)) * z t 1 -
        ω₀ * g * z t 3 - ω₀ * r * z t 2) t := by
  have hi := hasDerivAt_pi.mp (hz t)
  have ht0 := hi 0; have ht1 := hi 1; have ht2 := hi 2; have ht3 := hi 3
  simp only [eval_coupledOscPolyFieldPhase, Matrix.cons_val] at ht0 ht1 ht2 ht3
  rw [(hsc t).1, (hsc t).2] at ht2 ht3
  exact ⟨ht0, ht1, ht2.congr_deriv (by rw [Real.sin_add (γ * t + θ) (φ / 2)]; ring),
    ht3.congr_deriv (by rw [Real.sin_sub (γ * t + θ) (φ / 2)]; ring)⟩

/-- **Exact ODE equivalence at zero initial harmonic phase** `(z 0 4, z 0 5) = (0, 1)`. -/
theorem hasDerivAt_coupledOscPolyFieldPhase_zero_phase_iff (ω₀ g h γ r φ : ℝ)
    {z : ℝ → Fin 6 → ℝ} :
    ((∀ t : ℝ, HasDerivAt z (fun i ↦ eval (z t) (coupledOscPolyFieldPhase ω₀ g h γ r φ i)) t) ∧
        z 0 4 = 0 ∧ z 0 5 = 1) ↔
      (∀ t : ℝ,
        HasDerivAt (fun s ↦ z s 0) (z t 2) t ∧ HasDerivAt (fun s ↦ z s 1) (z t 3) t ∧
        HasDerivAt (fun s ↦ z s 2)
          (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + φ / 2)) * z t 0 -
            ω₀ * g * z t 2 + ω₀ * r * z t 3) t ∧
        HasDerivAt (fun s ↦ z s 3)
          (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t - φ / 2)) * z t 1 -
            ω₀ * g * z t 3 - ω₀ * r * z t 2) t) ∧
      ∀ t : ℝ, z t 4 = Real.sin (γ * t) ∧ z t 5 = Real.cos (γ * t) := by
  refine ⟨fun ⟨hz, hz4, hz5⟩ ↦ ?_, fun ⟨hode, hsc⟩ ↦ ?_⟩
  · have h45 : (∀ t, HasDerivAt (fun s ↦ z s 4) (γ * z t 5) t ∧
        HasDerivAt (fun s ↦ z s 5) (-γ * z t 4) t) ∧ z 0 4 ^ 2 + z 0 5 ^ 2 = 1 := by
      refine ⟨fun t ↦ ?_, by rw [hz4, hz5]; norm_num⟩
      have hi := hasDerivAt_pi.mp (hz t)
      exact ⟨by simpa only [eval_coupledOscPolyFieldPhase, Matrix.cons_val] using hi 4,
        by simpa only [eval_coupledOscPolyFieldPhase, Matrix.cons_val] using hi 5⟩
    obtain ⟨θ, hθ⟩ := Dynamics.AuxiliaryFunction.harmonic_sin_cos_iff.mp h45
    have hs0 : Real.sin θ = 0 := by simpa only [mul_zero, zero_add, hz4] using (hθ 0).1.symm
    have hc0 : Real.cos θ = 1 := by simpa only [mul_zero, zero_add, hz5] using (hθ 0).2.symm
    have hsc : ∀ t, z t 4 = Real.sin (γ * t) ∧ z t 5 = Real.cos (γ * t) := fun t ↦
      ⟨by rw [(hθ t).1, Real.sin_add, hs0, hc0]; ring,
       by rw [(hθ t).2, Real.cos_add, hs0, hc0]; ring⟩
    refine ⟨fun t ↦ ?_, hsc⟩
    simpa only [add_zero] using coupledOsc_coords_of_polyField ω₀ g h γ r φ 0 hz
      (fun s ↦ by simpa only [add_zero] using hsc s) t
  · refine ⟨hasDerivAt_coupledOscPolyFieldPhase_of_trig ω₀ g h γ r φ 0
        (by simpa only [add_zero] using hode) (by simpa only [add_zero] using hsc),
      by simpa only [mul_zero, Real.sin_zero] using (hsc 0).1,
      by simpa only [mul_zero, Real.cos_zero] using (hsc 0).2⟩

/-- Extracting `IsCoupledOscillatorSol` from a 6D polynomial-field trajectory initialized at
`(x₃(0), x₄(0)) = (0, 1)`. -/
theorem isCoupledOscillatorSol_of_coupledOscPolyFieldPhase_zero_phase {ω₀ g h γ r φ : ℝ}
    {z : ℝ → Fin 6 → ℝ}
    (hz : ∀ t : ℝ, HasDerivAt z (fun i ↦ eval (z t) (coupledOscPolyFieldPhase ω₀ g h γ r φ i)) t)
    (hz4 : z 0 4 = 0) (hz5 : z 0 5 = 1) :
    IsCoupledOscillatorSol ω₀ g h γ r φ (fun t ↦ z t 0) (fun t ↦ z t 1) ∧
      ∀ t : ℝ, z t 4 = Real.sin (γ * t) ∧ z t 5 = Real.cos (γ * t) := by
  obtain ⟨hode, hsc⟩ :=
    (hasDerivAt_coupledOscPolyFieldPhase_zero_phase_iff ω₀ g h γ r φ).mp ⟨hz, hz4, hz5⟩
  exact ⟨⟨fun t ↦ z t 2, fun t ↦ z t 3, hode⟩, hsc⟩

/-- **Exact lifting equivalence**: `(x₁, x₂)` solves the non-autonomous coupled oscillator ODE iff
it is the `(x₁, x₂)` projection of a 6D autonomous polynomial-field trajectory initialized with
`(z 0 4, z 0 5) = (0, 1)`. -/
theorem isCoupledOscillatorSol_iff_exists_polyLift {ω₀ g h γ r φ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ ↔
      ∃ z : ℝ → Fin 6 → ℝ,
        (∀ t : ℝ, z t 0 = x₁ t ∧ z t 1 = x₂ t) ∧
        (∀ t : ℝ,
          HasDerivAt z (fun i ↦ eval (z t) (coupledOscPolyFieldPhase ω₀ g h γ r φ i)) t) ∧
        z 0 4 = 0 ∧ z 0 5 = 1 := by
  refine ⟨fun ⟨y₁, y₂, hy⟩ ↦ ?_, fun ⟨z, hproj, hz, hz4, hz5⟩ ↦ ?_⟩
  · let z : ℝ → Fin 6 → ℝ :=
      fun t ↦ ![x₁ t, x₂ t, y₁ t, y₂ t, Real.sin (γ * t), Real.cos (γ * t)]
    refine ⟨z, fun t ↦ ⟨rfl, rfl⟩,
      (hasDerivAt_coupledOscPolyFieldPhase_zero_phase_iff ω₀ g h γ r φ).mpr
        ⟨fun t ↦ by simpa only [z, Matrix.cons_val] using hy t, fun _ ↦ ⟨rfl, rfl⟩⟩⟩
  · have hsol := (isCoupledOscillatorSol_of_coupledOscPolyFieldPhase_zero_phase hz hz4 hz5).1
    have hx₁ : (fun t ↦ z t 0) = x₁ := funext fun t ↦ (hproj t).1
    have hx₂ : (fun t ↦ z t 1) = x₂ := funext fun t ↦ (hproj t).2
    rwa [hx₁, hx₂] at hsol

/-- **Exact ODE equivalence on the unit circle** `x₃(0)² + x₄(0)² = 1`: solving
`coupledOscPolyFieldPhase` on `circleConstraintPoly6 = 0` introduces an arbitrary phase shift `θ`
with `(x₃(t), x₄(t)) = (sin(γ t + θ), cos(γ t + θ))`. -/
theorem hasDerivAt_coupledOscPolyFieldPhase_circle_iff (ω₀ g h γ r φ : ℝ) {z : ℝ → Fin 6 → ℝ} :
    ((∀ t : ℝ, HasDerivAt z (fun i ↦ eval (z t) (coupledOscPolyFieldPhase ω₀ g h γ r φ i)) t) ∧
        eval (z 0) circleConstraintPoly6 = 0) ↔
      ∃ θ : ℝ,
        (∀ t : ℝ, z t 4 = Real.sin (γ * t + θ) ∧ z t 5 = Real.cos (γ * t + θ)) ∧
        ∀ t : ℝ,
          HasDerivAt (fun s ↦ z s 0) (z t 2) t ∧ HasDerivAt (fun s ↦ z s 1) (z t 3) t ∧
          HasDerivAt (fun s ↦ z s 2)
            (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + θ + φ / 2)) * z t 0 -
              ω₀ * g * z t 2 + ω₀ * r * z t 3) t ∧
          HasDerivAt (fun s ↦ z s 3)
            (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + θ - φ / 2)) * z t 1 -
              ω₀ * g * z t 3 - ω₀ * r * z t 2) t := by
  refine ⟨fun ⟨hz, hcirc⟩ ↦ ?_, fun ⟨θ, hsc, hode⟩ ↦ ?_⟩
  · have h45 : (∀ t, HasDerivAt (fun s ↦ z s 4) (γ * z t 5) t ∧
        HasDerivAt (fun s ↦ z s 5) (-γ * z t 4) t) ∧ z 0 4 ^ 2 + z 0 5 ^ 2 = 1 := by
      refine ⟨fun t ↦ ?_, (eval_circleConstraintPoly6_eq_zero_iff (z 0)).mp hcirc⟩
      have hi := hasDerivAt_pi.mp (hz t)
      exact ⟨by simpa only [eval_coupledOscPolyFieldPhase, Matrix.cons_val] using hi 4,
        by simpa only [eval_coupledOscPolyFieldPhase, Matrix.cons_val] using hi 5⟩
    obtain ⟨θ, hθ⟩ := Dynamics.AuxiliaryFunction.harmonic_sin_cos_iff.mp h45
    exact ⟨θ, hθ, coupledOsc_coords_of_polyField ω₀ g h γ r φ θ hz hθ⟩
  · refine ⟨hasDerivAt_coupledOscPolyFieldPhase_of_trig ω₀ g h γ r φ θ hode hsc, ?_⟩
    rw [eval_circleConstraintPoly6_eq_zero_iff, (hsc 0).1, (hsc 0).2, mul_zero, zero_add]
    exact Real.sin_sq_add_cos_sq θ

/-- When `γ ≠ 0`, any trajectory `z` of `coupledOscPolyFieldPhase` on `circleConstraintPoly6 = 0`
yields a time-shifted solution `t ↦ (z (t - θ / γ) 0, z (t - θ / γ) 1)`. -/
theorem isCoupledOscillatorSol_shift_of_coupledOscPolyFieldPhase_circle {ω₀ g h γ r φ : ℝ}
    (hγ : γ ≠ 0) {z : ℝ → Fin 6 → ℝ}
    (hz : ∀ t : ℝ, HasDerivAt z (fun i ↦ eval (z t) (coupledOscPolyFieldPhase ω₀ g h γ r φ i)) t)
    (hcirc : eval (z 0) circleConstraintPoly6 = 0) :
    ∃ θ : ℝ,
      (∀ t : ℝ, z t 4 = Real.sin (γ * t + θ) ∧ z t 5 = Real.cos (γ * t + θ)) ∧
      IsCoupledOscillatorSol ω₀ g h γ r φ
        (fun t ↦ z (t - θ / γ) 0) (fun t ↦ z (t - θ / γ) 1) := by
  obtain ⟨θ, hsc, hode⟩ :=
    (hasDerivAt_coupledOscPolyFieldPhase_circle_iff ω₀ g h γ r φ).mp ⟨hz, hcirc⟩
  refine ⟨θ, hsc, fun t ↦ z (t - θ / γ) 2, fun t ↦ z (t - θ / γ) 3, fun t ↦ ?_⟩
  have hshift : HasDerivAt (fun s : ℝ ↦ s - θ / γ) 1 t := (hasDerivAt_id t).sub_const (θ / γ)
  have ht := hode (t - θ / γ)
  have harg : γ * (t - θ / γ) + θ = γ * t := by field_simp [hγ]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change HasDerivAt ((fun s ↦ z s 0) ∘ (fun s ↦ s - θ / γ)) _ t
    exact (ht.1.comp t hshift).congr_deriv (by ring)
  · change HasDerivAt ((fun s ↦ z s 1) ∘ (fun s ↦ s - θ / γ)) _ t
    exact (ht.2.1.comp t hshift).congr_deriv (by ring)
  · change HasDerivAt ((fun s ↦ z s 2) ∘ (fun s ↦ s - θ / γ)) _ t
    exact (ht.2.2.1.comp t hshift).congr_deriv (by rw [harg]; ring)
  · change HasDerivAt ((fun s ↦ z s 3) ∘ (fun s ↦ s - θ / γ)) _ t
    exact (ht.2.2.2.comp t hshift).congr_deriv (by rw [harg]; ring)

/-- Autonomous 4D linear vector field at `γ = 0` and `φ = 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coupledOscPolyField4D (ω₀ g r : ℝ) : Fin 4 → MvPolynomial (Fin 4) ℝ :=
  ![X 2, X 3,
    -C (ω₀ ^ 2) * X 0 - C (ω₀ * g) * X 2 + C (ω₀ * r) * X 3,
    -C (ω₀ ^ 2) * X 1 - C (ω₀ * g) * X 3 - C (ω₀ * r) * X 2]

/-- Definitional formula for `coupledOscPolyField4D`. -/
theorem coupledOscPolyField4D_def (ω₀ g r : ℝ) :
    coupledOscPolyField4D ω₀ g r =
      ![X 2, X 3,
        -C (ω₀ ^ 2) * X 0 - C (ω₀ * g) * X 2 + C (ω₀ * r) * X 3,
        -C (ω₀ ^ 2) * X 1 - C (ω₀ * g) * X 3 - C (ω₀ * r) * X 2] := rfl

/-- Coordinate evaluation of `coupledOscPolyField4D`. -/
@[simp, grind =] theorem eval_coupledOscPolyField4D (ω₀ g r : ℝ) (w : Fin 4 → ℝ) (i : Fin 4) :
    eval w (coupledOscPolyField4D ω₀ g r i) =
      ![w 2, w 3,
        -ω₀ ^ 2 * w 0 - ω₀ * g * w 2 + ω₀ * r * w 3,
        -ω₀ ^ 2 * w 1 - ω₀ * g * w 3 - ω₀ * r * w 2] i := by
  fin_cases i <;> simp [coupledOscPolyField4D_def]

/-- Summed squared amplitude `x₁² + x₂²` on the four-dimensional phase space. -/
@[expose, nolint defsWithUnderscore]
noncomputable def meanSqAmpPoly4D : MvPolynomial (Fin 4) ℝ := X 0 ^ 2 + X 1 ^ 2

/-- Definitional formula for `meanSqAmpPoly4D`. -/
theorem meanSqAmpPoly4D_def :
    meanSqAmpPoly4D = (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 4) ℝ) := rfl

/-- Pointwise evaluation of `meanSqAmpPoly4D`. -/
@[simp, grind =] theorem eval_meanSqAmpPoly4D (w : Fin 4 → ℝ) :
    eval w meanSqAmpPoly4D = w 0 ^ 2 + w 1 ^ 2 := by simp [meanSqAmpPoly4D_def]

/-- **4D autonomous reduction at `γ = 0, φ = 0`**: solutions of `IsCoupledOscillatorSol ω₀ g h 0 0`
are independent of `h` and correspond to trajectories of `coupledOscPolyField4D`. -/
theorem isCoupledOscillatorSol_zero_freq_zero_phase_iff_4D (ω₀ g h r : ℝ) {x₁ x₂ : ℝ → ℝ} :
    IsCoupledOscillatorSol ω₀ g h 0 r 0 x₁ x₂ ↔
      ∃ w : ℝ → Fin 4 → ℝ,
        (∀ t : ℝ, w t 0 = x₁ t ∧ w t 1 = x₂ t) ∧
        ∀ t : ℝ, HasDerivAt w (fun i ↦ eval (w t) (coupledOscPolyField4D ω₀ g r i)) t := by
  refine ⟨fun ⟨y₁, y₂, hy⟩ ↦ ?_, fun ⟨w, hproj, hw⟩ ↦ ?_⟩
  · let w : ℝ → Fin 4 → ℝ := fun t ↦ ![x₁ t, x₂ t, y₁ t, y₂ t]
    refine ⟨w, fun t ↦ ⟨rfl, rfl⟩, fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩
    have ht := hy t
    simp only [zero_mul, zero_div, add_zero, sub_zero, Real.sin_zero, mul_zero] at ht
    fin_cases i
    · simp only [w, eval_coupledOscPolyField4D]; exact ht.1
    · simp only [w, eval_coupledOscPolyField4D]; exact ht.2.1
    · simp only [w, eval_coupledOscPolyField4D]
      exact ht.2.2.1.congr_deriv (by dsimp; ring)
    · simp only [w, eval_coupledOscPolyField4D]
      exact ht.2.2.2.congr_deriv (by dsimp; ring)
  · refine ⟨fun t ↦ w t 2, fun t ↦ w t 3, fun t ↦ ?_⟩
    have hi := hasDerivAt_pi.mp (hw t)
    have hx₁ : (fun s ↦ w s 0) = x₁ := funext fun s ↦ (hproj s).1
    have hx₂ : (fun s ↦ w s 1) = x₂ := funext fun s ↦ (hproj s).2
    have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3
    simp only [zero_mul, zero_div, add_zero, sub_zero, Real.sin_zero]
    simp only [eval_coupledOscPolyField4D] at h0 h1 h2 h3
    rw [hx₁] at h0
    rw [hx₂] at h1
    exact ⟨h0, h1, h2.congr_deriv (by dsimp; rw [(hproj t).1]; ring),
      h3.congr_deriv (by dsimp; rw [(hproj t).2]; ring)⟩

/-- At `γ = 0, φ = 0`, 6D trajectories with `(z 0 4, z 0 5) = (0, 1)` have constant
`(z t 4, z t 5) = (0, 1)` and project onto trajectories of `coupledOscPolyField4D`. -/
theorem hasDerivAt_coupledOscPolyField_zero_freq_zero_phase_iff_4D (ω₀ g h r : ℝ)
    {z : ℝ → Fin 6 → ℝ} :
    ((∀ t : ℝ, HasDerivAt z (fun i ↦ eval (z t) (coupledOscPolyField ω₀ g h 0 r i)) t) ∧
        z 0 4 = 0 ∧ z 0 5 = 1) ↔
      (∀ t : ℝ, HasDerivAt (fun s i ↦ z s (i.castAdd 2))
        (fun i ↦ eval (fun j ↦ z t (j.castAdd 2)) (coupledOscPolyField4D ω₀ g r i)) t) ∧
      ∀ t : ℝ, z t 4 = 0 ∧ z t 5 = 1 := by
  have heq := hasDerivAt_coupledOscPolyFieldPhase_zero_phase_iff ω₀ g h 0 r 0 (z := z)
  simp only [coupledOscPolyFieldPhase_zero, zero_mul, zero_div, add_zero, sub_zero,
    Real.sin_zero, Real.cos_zero, mul_zero, mul_one] at heq
  rw [heq]
  refine ⟨fun ⟨hode, hconst⟩ ↦ ⟨fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_, hconst⟩,
    fun ⟨h4d, hconst⟩ ↦ ⟨fun t ↦ ?_, hconst⟩⟩
  · fin_cases i
    · simp only [eval_coupledOscPolyField4D]; exact (hode t).1
    · simp only [eval_coupledOscPolyField4D]; exact (hode t).2.1
    · simp only [eval_coupledOscPolyField4D]; exact (hode t).2.2.1
    · simp only [eval_coupledOscPolyField4D]; exact (hode t).2.2.2
  · have hi := hasDerivAt_pi.mp (h4d t)
    have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3
    simp only [eval_coupledOscPolyField4D] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩

/-! ### 4. SOS Program Soundness, Unconstrained 4D Bound, and Erratum Counterexamples -/

/-- Summed mean-squared amplitude observable `x₁² + x₂²` on the 6D lifted phase space. -/
@[expose, nolint defsWithUnderscore]
noncomputable def meanSqAmpPoly : MvPolynomial (Fin 6) ℝ := X 0 ^ 2 + X 1 ^ 2

/-- Definitional formula for `meanSqAmpPoly`. -/
theorem meanSqAmpPoly_def :
    meanSqAmpPoly = (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 6) ℝ) := rfl

/-- Pointwise evaluation of `meanSqAmpPoly`. -/
@[simp, grind =] theorem eval_meanSqAmpPoly (z : Fin 6 → ℝ) :
    eval z meanSqAmpPoly = z 0 ^ 2 + z 1 ^ 2 := by simp [meanSqAmpPoly_def]

private theorem isCoupledOscillatorSol_lift_trajectory {ω₀ g h γ r φ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hsol : IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂) :
    let z : ℝ → Fin 6 → ℝ :=
      fun t ↦ ![x₁ t, x₂ t, deriv x₁ t, deriv x₂ t, Real.sin (γ * t), Real.cos (γ * t)]
    (∀ t : ℝ, HasDerivAt z (fun i ↦ eval (z t) (coupledOscPolyFieldPhase ω₀ g h γ r φ i)) t) ∧
      ∀ t : ℝ, eval (z t) circleConstraintPoly6 = 0 := by
  obtain ⟨y₁, y₂, hy⟩ := hsol
  have hy₁ : y₁ = deriv x₁ := funext fun s ↦ (hy s).1.deriv.symm
  have hy₂ : y₂ = deriv x₂ := funext fun s ↦ (hy s).2.1.deriv.symm
  let z : ℝ → Fin 6 → ℝ :=
    fun t ↦ ![x₁ t, x₂ t, deriv x₁ t, deriv x₂ t, Real.sin (γ * t), Real.cos (γ * t)]
  have hz := ((hasDerivAt_coupledOscPolyFieldPhase_zero_phase_iff ω₀ g h γ r φ (z := z)).mpr
    ⟨fun t ↦ by have ht := hy t; rw [hy₁, hy₂] at ht; simpa only [z, Matrix.cons_val] using ht,
     fun _ ↦ ⟨rfl, rfl⟩⟩).1
  refine ⟨hz, fun t ↦ ?_⟩
  rw [eval_circleConstraintPoly6_eq_zero_iff]
  simpa only [z, Matrix.cons_val] using Real.sin_sq_add_cos_sq (γ * t)

private lemma box6_of_state_vel_box {γ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hbox : ∃ M : ℝ, ∀ t ≥ 0, |x₁ t| ≤ M ∧ |x₂ t| ≤ M ∧ |deriv x₁ t| ≤ M ∧ |deriv x₂ t| ≤ M) :
    ∃ M' : ℝ, ∀ t ≥ 0, ∀ i : Fin 6,
      |![x₁ t, x₂ t, deriv x₁ t, deriv x₂ t, Real.sin (γ * t), Real.cos (γ * t)] i| ≤ M' := by
  obtain ⟨M, hM⟩ := hbox
  refine ⟨max M 1, fun t ht i ↦ ?_⟩
  have hm := hM t ht
  fin_cases i <;> dsimp
  · exact hm.1.trans (le_max_left _ _)
  · exact hm.2.1.trans (le_max_left _ _)
  · exact hm.2.2.1.trans (le_max_left _ _)
  · exact hm.2.2.2.trans (le_max_left _ _)
  · exact (Real.abs_sin_le_one _).trans (le_max_right _ _)
  · exact (Real.abs_cos_le_one _).trans (le_max_right _ _)

/-- **Finite-horizon SOS bound soundness** for `Dynamics.AuxiliaryFunction.IsEqualitySOSCert`. -/
theorem timeAvg_le_of_isEqualitySOSCert {ω₀ g h γ r φ U : ℝ} {V S : MvPolynomial (Fin 6) ℝ}
    (hcert : Dynamics.AuxiliaryFunction.IsEqualitySOSCert (coupledOscPolyFieldPhase ω₀ g h γ r φ)
      meanSqAmpPoly circleConstraintPoly6 U V S)
    {x₁ x₂ : ℝ → ℝ} (hsol : IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂) {T : ℝ} (hT : 0 < T) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2) ≤
      U + (eval ![x₁ 0, x₂ 0, deriv x₁ 0, deriv x₂ 0, 0, 1] V -
        eval ![x₁ T, x₂ T, deriv x₁ T, deriv x₂ T, Real.sin (γ * T), Real.cos (γ * T)] V) / T := by
  obtain ⟨hz, hcirc⟩ := isCoupledOscillatorSol_lift_trajectory hsol
  simpa only [eval_meanSqAmpPoly, Matrix.cons_val, mul_zero, Real.sin_zero, Real.cos_zero] using
    hcert.timeAvg_le_of_hasDerivAt hT (fun t _ ↦ hz t) (fun t _ ↦ hcirc t)

/-- **Asymptotic long-time average SOS bound soundness** for
`Dynamics.AuxiliaryFunction.IsEqualitySOSCert`. -/
theorem limsup_timeAvg_le_of_isEqualitySOSCert {ω₀ g h γ r φ U : ℝ} {V S : MvPolynomial (Fin 6) ℝ}
    (hcert : Dynamics.AuxiliaryFunction.IsEqualitySOSCert (coupledOscPolyFieldPhase ω₀ g h γ r φ)
      meanSqAmpPoly circleConstraintPoly6 U V S)
    {x₁ x₂ : ℝ → ℝ} (hsol : IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂)
    (hbox : ∃ M : ℝ, ∀ t ≥ 0, |x₁ t| ≤ M ∧ |x₂ t| ≤ M ∧ |deriv x₁ t| ≤ M ∧ |deriv x₂ t| ≤ M) :
    Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2))
      Filter.atTop ≤ U := by
  obtain ⟨hz, hcirc⟩ := isCoupledOscillatorSol_lift_trajectory hsol
  simpa only [eval_meanSqAmpPoly, Matrix.cons_val] using
    hcert.limsup_timeAvg_le (fun t _ ↦ hz t) (box6_of_state_vel_box hbox) (fun t _ ↦ hcirc t)

/-- **Finite-horizon bounded-degree $\mathcal{S}$-procedure soundness**. -/
theorem timeAvg_le_of_isSOSSProcedureCert {ι : Type*} [Fintype ι] {ω₀ g h γ r φ U : ℝ}
    {gIneq : ι → MvPolynomial (Fin 6) ℝ} {dV dS dQ : ℕ} {V : MvPolynomial (Fin 6) ℝ}
    (hcert : Dynamics.AuxiliaryFunction.IsSOSSProcedureCert (coupledOscPolyFieldPhase ω₀ g h γ r φ)
      meanSqAmpPoly gIneq (fun _ : Unit ↦ circleConstraintPoly6) dV dS dQ U V)
    {x₁ x₂ : ℝ → ℝ} (hsol : IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂)
    (hgIneq : ∀ t ≥ 0, ∀ j,
      0 ≤ eval ![x₁ t, x₂ t, deriv x₁ t, deriv x₂ t, Real.sin (γ * t), Real.cos (γ * t)]
        (gIneq j))
    {T : ℝ} (hT : 0 < T) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2) ≤
      U + (eval ![x₁ 0, x₂ 0, deriv x₁ 0, deriv x₂ 0, 0, 1] V -
        eval ![x₁ T, x₂ T, deriv x₁ T, deriv x₂ T, Real.sin (γ * T), Real.cos (γ * T)] V) / T := by
  obtain ⟨hz, hcirc⟩ := isCoupledOscillatorSol_lift_trajectory hsol
  simpa only [eval_meanSqAmpPoly, Matrix.cons_val, mul_zero, Real.sin_zero, Real.cos_zero] using
    hcert.timeAvg_le_of_hasDerivAt hT (fun t _ ↦ hz t)
      (fun t ht ↦ ⟨hgIneq t ht, fun _ ↦ hcirc t⟩)

/-- **Asymptotic bounded-degree $\mathcal{S}$-procedure soundness**. -/
theorem limsup_timeAvg_le_of_isSOSSProcedureCert {ι : Type*} [Fintype ι] {ω₀ g h γ r φ U : ℝ}
    {gIneq : ι → MvPolynomial (Fin 6) ℝ} {dV dS dQ : ℕ} {V : MvPolynomial (Fin 6) ℝ}
    (hcert : Dynamics.AuxiliaryFunction.IsSOSSProcedureCert (coupledOscPolyFieldPhase ω₀ g h γ r φ)
      meanSqAmpPoly gIneq (fun _ : Unit ↦ circleConstraintPoly6) dV dS dQ U V)
    {x₁ x₂ : ℝ → ℝ} (hsol : IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂)
    (hbox : ∃ M : ℝ, ∀ t ≥ 0, |x₁ t| ≤ M ∧ |x₂ t| ≤ M ∧ |deriv x₁ t| ≤ M ∧ |deriv x₂ t| ≤ M)
    (hgIneq : ∀ t ≥ 0, ∀ j,
      0 ≤ eval ![x₁ t, x₂ t, deriv x₁ t, deriv x₂ t, Real.sin (γ * t), Real.cos (γ * t)]
        (gIneq j)) :
    Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2))
      Filter.atTop ≤ U := by
  obtain ⟨hz, hcirc⟩ := isCoupledOscillatorSol_lift_trajectory hsol
  simpa only [eval_meanSqAmpPoly, Matrix.cons_val] using
    hcert.limsup_timeAvg_le (fun t _ ↦ hz t) (box6_of_state_vel_box hbox)
      (fun t ht ↦ ⟨hgIneq t ht, fun _ ↦ hcirc t⟩)

/-- **Unconstrained 4D SOS soundness at `γ = 0, φ = 0`**: when `γ = φ = 0`, an unconstrained 4D
sum-of-squares certificate bounds `limsup` without an $\mathcal{S}$-procedure multiplier. -/
theorem limsup_timeAvg_le_of_isSumSq_4D {ω₀ g h r U : ℝ} {V : MvPolynomial (Fin 4) ℝ}
    (hsos : IsSumSq (C U - meanSqAmpPoly4D -
      Dynamics.AuxiliaryFunction.polyLieDeriv (coupledOscPolyField4D ω₀ g r) V))
    {x₁ x₂ : ℝ → ℝ} (hsol : IsCoupledOscillatorSol ω₀ g h 0 r 0 x₁ x₂)
    (hbox : ∃ M : ℝ, ∀ t ≥ 0, |x₁ t| ≤ M ∧ |x₂ t| ≤ M ∧ |deriv x₁ t| ≤ M ∧ |deriv x₂ t| ≤ M) :
    Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2))
      Filter.atTop ≤ U := by
  obtain ⟨w, hproj, hw⟩ := (isCoupledOscillatorSol_zero_freq_zero_phase_iff_4D ω₀ g h r).mp hsol
  have hcert : Dynamics.AuxiliaryFunction.IsEqualitySOSCert (coupledOscPolyField4D ω₀ g r)
      meanSqAmpPoly4D 0 U V 0 := by
    simpa only [Dynamics.AuxiliaryFunction.isEqualitySOSCert_iff, zero_mul, add_zero] using hsos
  obtain ⟨M, hM⟩ := hbox
  have hw2 : ∀ t : ℝ, w t 2 = deriv x₁ t := fun t ↦ by
    have h0 := (hasDerivAt_pi.mp (hw t) 0).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hproj s).1.symm)
    simp only [eval_coupledOscPolyField4D] at h0
    exact h0.deriv.symm
  have hw3 : ∀ t : ℝ, w t 3 = deriv x₂ t := fun t ↦ by
    have h1 := (hasDerivAt_pi.mp (hw t) 1).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hproj s).2.symm)
    simp only [eval_coupledOscPolyField4D] at h1
    exact h1.deriv.symm
  have hbox4 : ∃ M' : ℝ, ∀ t ≥ 0, ∀ i : Fin 4, |w t i| ≤ M' := by
    refine ⟨M, fun t ht i ↦ ?_⟩
    have hm := hM t ht
    fin_cases i <;> dsimp
    · rw [(hproj t).1]; exact hm.1
    · rw [(hproj t).2]; exact hm.2.1
    · rw [hw2 t]; exact hm.2.2.1
    · rw [hw3 t]; exact hm.2.2.2
  have heq : (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, eval (w t) meanSqAmpPoly4D) =
      fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2) := by
    ext T; congr 2; ext t; rw [eval_meanSqAmpPoly4D, (hproj t).1, (hproj t).2]
  rw [← heq]
  exact hcert.limsup_timeAvg_le (fun t _ ↦ hw t) hbox4 (fun _ _ ↦ by simp)

/-- Any polynomial `S` satisfying `IsSumSq (S * circleConstraintPoly6)` must vanish identically on
the unit circle `x₃² + x₄² = 1`. -/
theorem eval_eq_zero_on_circle_of_isSumSq_mul_circleConstraintPoly6
    {S : MvPolynomial (Fin 6) ℝ} (hsos : IsSumSq (S * circleConstraintPoly6))
    {z : Fin 6 → ℝ} (hz : eval z circleConstraintPoly6 = 0) :
    eval z S = 0 := by
  let γcurve : ℝ → Fin 6 → ℝ :=
    fun t i ↦ if i = 4 then t * z 4 else if i = 5 then t * z 5 else z i
  have hcont : Continuous (fun t ↦ eval (γcurve t) S) :=
    (MvPolynomial.continuous_eval S).comp <|
      continuous_pi fun i ↦ by
        fin_cases i <;>
          simp only [γcurve, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Fin.reduceEq, ↓reduceIte] <;>
          fun_prop
  have hγ1 : γcurve 1 = z := by ext i; fin_cases i <;> simp [γcurve]
  have hcirc_z : z 4 ^ 2 + z 5 ^ 2 = 1 := (eval_circleConstraintPoly6_eq_zero_iff z).mp hz
  have hnn : ∀ t : ℝ, 0 ≤ eval (γcurve t) S * (1 - t ^ 2) := fun t ↦ by
    have hct : eval (γcurve t) circleConstraintPoly6 = 1 - t ^ 2 := by
      rw [eval_circleConstraintPoly6]
      simp only [γcurve, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      calc 1 - (t * z 4) ^ 2 - (t * z 5) ^ 2
          = 1 - t ^ 2 * (z 4 ^ 2 + z 5 ^ 2) := by ring
        _ = 1 - t ^ 2 := by rw [hcirc_z, mul_one]
    simpa only [map_mul, hct] using MvPolynomial.isSumSq_eval_nonneg hsos (γcurve t)
  have hge : 0 ≤ eval z S := by
    have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    refine ge_of_tendsto (by rw [← hγ1]; exact hcont.continuousAt.tendsto.comp htend)
      (Eventually.of_forall fun n : ℕ ↦ ?_)
    dsimp only [Function.comp_apply]
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hx1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hn]; linarith [show (0 : ℝ) ≤ n from by positivity]
    have hpos : 0 < 1 - ((1 : ℝ) - 1 / ((n : ℝ) + 2)) ^ 2 := by
      nlinarith [div_pos one_pos hn, hx1]
    exact nonneg_of_mul_nonneg_left (hnn _) hpos
  have hle : eval z S ≤ 0 := by
    have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using tendsto_const_nhds.add hdiv
    refine le_of_tendsto (by rw [← hγ1]; exact hcont.continuousAt.tendsto.comp htend)
      (Eventually.of_forall fun n : ℕ ↦ ?_)
    dsimp only [Function.comp_apply]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hneg : 1 - ((1 : ℝ) + 1 / ((n : ℝ) + 1)) ^ 2 < 0 := by nlinarith [div_pos one_pos hn]
    nlinarith [hnn (1 + 1 / ((n : ℝ) + 1))]
  exact le_antisymm hle hge

/-- A constant multiplier `C c` satisfies `IsSumSq (C c * circleConstraintPoly6)` iff `c = 0`. -/
theorem isSumSq_C_mul_circleConstraintPoly6_iff (c : ℝ) :
    IsSumSq (C c * circleConstraintPoly6) ↔ c = 0 :=
  ⟨fun hsos ↦ by
    simpa only [eval_C] using eval_eq_zero_on_circle_of_isSumSq_mul_circleConstraintPoly6 hsos
      (z := ![0, 0, 0, 0, 1, 0]) (by simp),
   by rintro rfl; simp [IsSumSq.zero]⟩

/-- Negative constant multiplier counterexample (`c < 0`) evaluated at `0`. -/
theorem not_isSumSq_C_mul_circleConstraintPoly6_of_neg {c : ℝ} (hc : c < 0) :
    ¬ IsSumSq (C c * circleConstraintPoly6) := fun hsos ↦ by
  have hnn := MvPolynomial.isSumSq_eval_nonneg hsos 0
  simp only [map_mul, eval_C, eval_circleConstraintPoly6, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, mul_one] at hnn
  linarith

/-- Explicit counterexample at `S = C (-1 / 2)`. -/
theorem not_isSumSq_neg_half_mul_circleConstraintPoly6 :
    ¬ IsSumSq (C (-1 / 2 : ℝ) * circleConstraintPoly6) :=
  not_isSumSq_C_mul_circleConstraintPoly6_of_neg (by norm_num)

/-- Positive constant multiplier counterexample (`0 < c`) evaluated at `x₃ = 2`. -/
theorem not_isSumSq_C_mul_circleConstraintPoly6_of_pos {c : ℝ} (hc : 0 < c) :
    ¬ IsSumSq (C c * circleConstraintPoly6) := fun hsos ↦ by
  have hnn := MvPolynomial.isSumSq_eval_nonneg hsos (fun i ↦ if i = 4 then 2 else 0)
  simp only [map_mul, eval_C, eval_circleConstraintPoly6, ↓reduceIte, Fin.reduceEq] at hnn
  nlinarith

/-- Explicit counterexample at `S = C (1 / 2)`. -/
theorem not_isSumSq_pos_half_mul_circleConstraintPoly6 :
    ¬ IsSumSq (C (1 / 2 : ℝ) * circleConstraintPoly6) :=
  not_isSumSq_C_mul_circleConstraintPoly6_of_pos (by norm_num)

private lemma eval_polyLieDeriv_quad6 {h γ r φ a b c : ℝ} (z : Fin 6 → ℝ) :
    eval z (Dynamics.AuxiliaryFunction.polyLieDeriv (coupledOscPolyFieldPhase 1 1 h γ r φ)
      (C a * (X 0 ^ 2 + X 1 ^ 2) + C b * (X 0 * X 2 + X 1 * X 3) +
        C c * (X 2 ^ 2 + X 3 ^ 2))) =
      z 2 * (2 * a * z 0 + b * z 2) + z 3 * (2 * a * z 1 + b * z 3) +
      (-(1 + h * (Real.cos (φ / 2) * z 4 + Real.sin (φ / 2) * z 5)) * z 0 - z 2 + r * z 3) *
        (b * z 0 + 2 * c * z 2) +
      (-(1 + h * (Real.cos (φ / 2) * z 4 - Real.sin (φ / 2) * z 5)) * z 1 - z 3 - r * z 2) *
        (b * z 1 + 2 * c * z 3) := by
  simp only [sq, Dynamics.AuxiliaryFunction.polyLieDeriv_add,
    Dynamics.AuxiliaryFunction.polyLieDeriv_mul, Dynamics.AuxiliaryFunction.polyLieDeriv_X,
    Dynamics.AuxiliaryFunction.polyLieDeriv_C, map_add, map_mul, map_zero, eval_C, eval_X,
    eval_coupledOscPolyFieldPhase, Matrix.cons_val]
  ring

/-- Quadratic auxiliary polynomial certifying `U = 0` at `ω₀ = 1, g = 1, h = 0, r = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessUnforcedAuxV : MvPolynomial (Fin 6) ℝ :=
  C 1 * (X 0 ^ 2 + X 1 ^ 2) + C 1 * (X 0 * X 2 + X 1 * X 3) + C (1 / 2) * (X 2 ^ 2 + X 3 ^ 2)

/-- Positive witness at `h = 0` (`ω₀ = 1, g = 1, r = 0`):
`Dynamics.AuxiliaryFunction.IsEqualitySOSCert` holds at
`U = 0` with `S = 0` for every `γ` and `φ`. -/
theorem isEqualitySOSCert_damped_unforced (γ φ : ℝ) :
    Dynamics.AuxiliaryFunction.IsEqualitySOSCert (coupledOscPolyFieldPhase 1 1 0 γ 0 φ)
      meanSqAmpPoly circleConstraintPoly6 0 witnessUnforcedAuxV 0 := by
  rw [Dynamics.AuxiliaryFunction.isEqualitySOSCert_iff]
  have hid : C (0 : ℝ) - meanSqAmpPoly -
      Dynamics.AuxiliaryFunction.polyLieDeriv (coupledOscPolyFieldPhase 1 1 0 γ 0 φ)
      witnessUnforcedAuxV +
        0 * circleConstraintPoly6 = 0 := by
    refine MvPolynomial.funext fun z ↦ ?_
    simp only [map_sub, eval_meanSqAmpPoly, zero_mul, add_zero, map_zero]
    rw [witnessUnforcedAuxV, eval_polyLieDeriv_quad6]
    ring
  rw [hid]
  exact IsSumSq.zero

/-- Four-dimensional unconstrained SOS witness at `ω₀ = 1, g = 1, r = 0` (`U = 0`). -/
theorem isSumSq_damped_unforced_4D :
    IsSumSq (C (0 : ℝ) - meanSqAmpPoly4D -
      Dynamics.AuxiliaryFunction.polyLieDeriv (coupledOscPolyField4D 1 1 0)
        (X 0 ^ 2 + X 1 ^ 2 + X 0 * X 2 + X 1 * X 3 + C (1 / 2) * (X 2 ^ 2 + X 3 ^ 2))) := by
  have hid : C (0 : ℝ) - meanSqAmpPoly4D -
      Dynamics.AuxiliaryFunction.polyLieDeriv (coupledOscPolyField4D 1 1 0)
        (X 0 ^ 2 + X 1 ^ 2 + X 0 * X 2 + X 1 * X 3 + C (1 / 2) * (X 2 ^ 2 + X 3 ^ 2)) = 0 := by
    refine MvPolynomial.funext fun w ↦ ?_
    simp only [sq, Dynamics.AuxiliaryFunction.polyLieDeriv_add,
      Dynamics.AuxiliaryFunction.polyLieDeriv_mul, Dynamics.AuxiliaryFunction.polyLieDeriv_X,
      Dynamics.AuxiliaryFunction.polyLieDeriv_C, map_sub, map_add, map_mul, eval_C,
      eval_meanSqAmpPoly4D, eval_X,
      eval_coupledOscPolyField4D, Matrix.cons_val, map_zero]
    ring
  rw [hid]
  exact IsSumSq.zero

/-- Quadratic auxiliary polynomial for the parametric stability witness at `h = 1 / 4`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessParamQuadV : MvPolynomial (Fin 6) ℝ :=
  C 6 * (X 0 ^ 2 + X 1 ^ 2) + C 4 * (X 0 * X 2 + X 1 * X 3) + C 4 * (X 2 ^ 2 + X 3 ^ 2)

/-- Negative-definite quadratic $\mathcal{S}$-procedure multiplier pairing with
`witnessParamQuadV`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessParamQuadS : MvPolynomial (Fin 6) ℝ :=
  -(X 0 ^ 2 + 2 * X 0 * X 2 + 2 * X 2 ^ 2 + X 1 ^ 2 + 2 * X 1 * X 3 + 2 * X 3 ^ 2)

private noncomputable def sosPair (x y : MvPolynomial (Fin 6) ℝ) : MvPolynomial (Fin 6) ℝ :=
  (x + C (1 / 2) * x * X 4 + y * X 4) ^ 2 + (x - y) ^ 2 + y ^ 2 +
    (C (1 / 2) * x * X 4 + y * X 4) ^ 2 + (C (Real.sqrt (1 / 2)) * x * X 4) ^ 2 +
    ((x + y) * X 5) ^ 2 + (y * X 5) ^ 2

private lemma isSumSq_sosPair (x y : MvPolynomial (Fin 6) ℝ) : IsSumSq (sosPair x y) := by
  unfold sosPair
  exact (((((((IsSquare.sq _).isSumSq).add (IsSquare.sq _).isSumSq).add
    (IsSquare.sq _).isSumSq).add (IsSquare.sq _).isSumSq).add
      (IsSquare.sq _).isSumSq).add (IsSquare.sq _).isSumSq).add (IsSquare.sq _).isSumSq

/-- Positive `h ≠ 0` witness at `(ω₀, g, h, r, φ) = (1, 1, 1 / 4, 0, 0)`: `(witnessParamQuadV,
witnessParamQuadS)` gives a valid `Dynamics.AuxiliaryFunction.IsEqualitySOSCert` certifying `U = 0`
for all `γ`. -/
theorem isEqualitySOSCert_parametric_stable_witness (γ : ℝ) :
    Dynamics.AuxiliaryFunction.IsEqualitySOSCert (coupledOscPolyFieldPhase 1 1 (1 / 4) γ 0 0)
      meanSqAmpPoly circleConstraintPoly6 0 witnessParamQuadV witnessParamQuadS := by
  rw [Dynamics.AuxiliaryFunction.isEqualitySOSCert_iff]
  have hid : C (0 : ℝ) - meanSqAmpPoly -
      Dynamics.AuxiliaryFunction.polyLieDeriv (coupledOscPolyFieldPhase 1 1 (1 / 4) γ 0 0)
      witnessParamQuadV +
        witnessParamQuadS * circleConstraintPoly6 = sosPair (X 0) (X 2) + sosPair (X 1) (X 3) := by
    refine MvPolynomial.funext fun z ↦ ?_
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, eval_C, eval_meanSqAmpPoly,
      eval_circleConstraintPoly6, witnessParamQuadS, sosPair, eval_X]
    rw [witnessParamQuadV, eval_polyLieDeriv_quad6]
    have hrt : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    simp only [zero_div, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, sub_zero,
      mul_pow, hrt]
    ring
  rw [hid]
  exact (isSumSq_sosPair (X 0) (X 2)).add (isSumSq_sosPair (X 1) (X 3))

/-- The nonzero negative quadratic multiplier `witnessParamQuadS` violates
`IsSumSq (S * circleConstraintPoly6)`. -/
theorem not_isSumSq_witnessParamQuadS_mul_circleConstraintPoly6 :
    ¬ IsSumSq (witnessParamQuadS * circleConstraintPoly6) := fun hsos ↦ by
  have hnn := MvPolynomial.isSumSq_eval_nonneg hsos ![1, 0, 0, 0, 0, 0]
  simp only [map_mul, witnessParamQuadS, eval_circleConstraintPoly6, map_neg, map_add, map_pow,
    map_ofNat, eval_X, Matrix.cons_val] at hnn
  norm_num at hnn

/-- Every bounded coupled oscillator trajectory at `(ω₀, g, h, γ, r, φ) = (1, 1, 1 / 4, γ, 0, 0)`
has asymptotic mean-squared amplitude `0`, certified via
`Dynamics.AuxiliaryFunction.IsEqualitySOSCert` despite
`¬ IsSumSq (witnessParamQuadS * circleConstraintPoly6)`. -/
theorem limsup_timeAvg_eq_zero_of_parametric_stable_witness {γ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hsol : IsCoupledOscillatorSol 1 1 (1 / 4) γ 0 0 x₁ x₂)
    (hbox : ∃ M : ℝ, ∀ t ≥ 0, |x₁ t| ≤ M ∧ |x₂ t| ≤ M ∧ |deriv x₁ t| ≤ M ∧ |deriv x₂ t| ≤ M) :
    Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2))
      Filter.atTop = 0 := by
  have hle := limsup_timeAvg_le_of_isEqualitySOSCert
    (isEqualitySOSCert_parametric_stable_witness γ) hsol hbox
  have hge : 0 ≤ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2))
      Filter.atTop := by
    obtain ⟨M, hM⟩ := hbox
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2)) := by
      refine ⟨2 * M ^ 2, Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩⟩
      have hT0 : 0 < T := by linarith
      have hx_cont : ContinuousOn (fun t ↦ x₁ t ^ 2 + x₂ t ^ 2) (Set.uIcc 0 T) := by
        obtain ⟨y₁, y₂, hy⟩ := hsol
        exact (((continuous_iff_continuousAt.mpr fun t ↦ (hy t).1.continuousAt).pow 2).add
          ((continuous_iff_continuousAt.mpr fun t ↦ (hy t).2.1.continuousAt).pow 2)).continuousOn
      have hint := intervalIntegral.integral_mono_on hT0.le hx_cont.intervalIntegrable
        (intervalIntegrable_const (μ := MeasureTheory.volume) (c := 2 * M ^ 2)) fun t ht ↦ by
        have hm := hM t ht.1
        nlinarith [sq_abs (x₁ t), sq_abs (x₂ t), abs_nonneg (x₁ t), abs_nonneg (x₂ t)]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
      exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT0.le)).trans_eq
        (by field_simp [hT0.ne'])
    refine Filter.le_limsup_of_frequently_le
      ((Filter.eventually_ge_atTop (1 : ℝ)).frequently.mono fun T hT ↦ ?_) hbdd
    exact mul_nonneg (inv_nonneg.mpr (by linarith))
      (intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ by positivity)
  exact le_antisymm hle hge

end Papers.arxiv_2110_12021
