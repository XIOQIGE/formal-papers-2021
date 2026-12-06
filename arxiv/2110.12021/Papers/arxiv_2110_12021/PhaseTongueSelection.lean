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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2110_12021.CoupledOscillator
public import Papers.arxiv_2110_12021.DispersionAnalysis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Parametric Phase Effects and Three-Regime Tongue Multiplicity

Formalization of Section 5.4 (`template.tex`, lines 360–371, Fig. 5 mathematical content) of
Andrew McMillan, Yin Lu Young, and Mary Robinson, *"Stability of a Parametrically Driven, Coupled
Oscillator System: An Auxillary Function Method Approach"* (`arXiv:2110.12021v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2110_12021.normalModePlus`, `Papers.arxiv_2110_12021.normalModeMinus`,
  `Papers.arxiv_2110_12021.parametricForcing_phase_zero`,
  `Papers.arxiv_2110_12021.parametricForcing_phase_pi`,
  `Papers.arxiv_2110_12021.parametricForcing_phase_half_pi`,
  `Papers.arxiv_2110_12021.IsComplexNormalModeSol`,
  `Papers.arxiv_2110_12021.isCoupledOscillatorSol_iff_complexNormalMode`,
  `Papers.arxiv_2110_12021.complexNormalMode_iteratedDeriv`:
  complex normal-mode equations for $x_\pm = x_1 \pm i x_2$ at arbitrary phase $\phi$.
* `Papers.arxiv_2110_12021.coupled_harmonic_balance_recurrence`,
  `Papers.arxiv_2110_12021.coupled_harmonic_balance_recurrence_of_isCoupledOscillatorSol`:
  coupled three-term Floquet harmonic-balance recurrence at arbitrary phase $\phi$.
* `Papers.arxiv_2110_12021.intraModeDispersionMatrix2`,
  `Papers.arxiv_2110_12021.crossModeDispersionMatrix2`,
  `Papers.arxiv_2110_12021.coupledModeDispersionMatrix4`,
  `Papers.arxiv_2110_12021.det_coupledModeDispersionMatrix4_phase_zero`,
  `Papers.arxiv_2110_12021.det_coupledModeDispersionMatrix4_phase_pi`,
  `Papers.arxiv_2110_12021.exists_unstable_root_intraModeDispersionMatrix2_iff`,
  `Papers.arxiv_2110_12021.exists_unstable_root_crossModeDispersionMatrix2_iff`,
  `Papers.arxiv_2110_12021.centralTongueFreqs`, `Papers.arxiv_2110_12021.sidebandTongueFreqs`,
  `Papers.arxiv_2110_12021.candidateTongueFreqs`, `Papers.arxiv_2110_12021.activeTongueFreqs`,
  `Papers.arxiv_2110_12021.three_regime_tongue_selection`,
  `Papers.arxiv_2110_12021.six_tongue_freqs_pairwise_distinct`:
  coupled Floquet harmonic-balance dispersion matrices, exact Arnold-tongue instability thresholds,
  and the one-, two-, and three-tongue resonance selection theorem for $\phi \in \{0, \pi, \pi/2\}$.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2110.12021v1`), Section 5.4 (lines 360–371, Fig. 5).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2110_12021

/-! ### 1. Complex Normal-Mode Formulation at Arbitrary Phase (Section 5.4) -/

/-- Complex normal-mode coordinate `x₊(t) = x₁(t) + i x₂(t)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def normalModePlus (x₁ x₂ : ℝ → ℝ) (t : ℝ) : ℂ :=
  (x₁ t : ℂ) + Complex.I * (x₂ t : ℂ)

/-- Definitional formula for `normalModePlus`. -/
theorem normalModePlus_def (x₁ x₂ : ℝ → ℝ) :
    normalModePlus x₁ x₂ = fun t ↦ (x₁ t : ℂ) + Complex.I * (x₂ t : ℂ) := rfl

/-- Pointwise evaluation of `normalModePlus`. -/
@[simp, grind =] theorem normalModePlus_apply (x₁ x₂ : ℝ → ℝ) (t : ℝ) :
    normalModePlus x₁ x₂ t = (x₁ t : ℂ) + Complex.I * (x₂ t : ℂ) := rfl

/-- Complex normal-mode coordinate `x₋(t) = x₁(t) - i x₂(t)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def normalModeMinus (x₁ x₂ : ℝ → ℝ) (t : ℝ) : ℂ :=
  (x₁ t : ℂ) - Complex.I * (x₂ t : ℂ)

/-- Definitional formula for `normalModeMinus`. -/
theorem normalModeMinus_def (x₁ x₂ : ℝ → ℝ) :
    normalModeMinus x₁ x₂ = fun t ↦ (x₁ t : ℂ) - Complex.I * (x₂ t : ℂ) := rfl

/-- Pointwise evaluation of `normalModeMinus`. -/
@[simp, grind =] theorem normalModeMinus_apply (x₁ x₂ : ℝ → ℝ) (t : ℝ) :
    normalModeMinus x₁ x₂ t = (x₁ t : ℂ) - Complex.I * (x₂ t : ℂ) := rfl

/-- Exact parametric forcing factors at `φ = 0`: both oscillators receive identical modulation
`1 + h * sin(γ t)`. -/
theorem parametricForcing_phase_zero (h γ t : ℝ) :
    1 + h * Real.sin (γ * t + 0 / 2) = 1 + h * Real.sin (γ * t) ∧
      1 + h * Real.sin (γ * t - 0 / 2) = 1 + h * Real.sin (γ * t) := by
  simp only [zero_div, add_zero, sub_zero, and_self]

/-- Exact parametric forcing factors at `φ = π`: the two oscillators receive anti-phase
modulations `1 + h * cos(γ t)` and `1 - h * cos(γ t)`. -/
theorem parametricForcing_phase_pi (h γ t : ℝ) :
    1 + h * Real.sin (γ * t + Real.pi / 2) = 1 + h * Real.cos (γ * t) ∧
      1 + h * Real.sin (γ * t - Real.pi / 2) = 1 - h * Real.cos (γ * t) := by
  refine ⟨by rw [Real.sin_add_pi_div_two], ?_⟩
  have hsub : Real.sin (γ * t - Real.pi / 2) = -Real.cos (γ * t) := by
    rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  rw [hsub]; ring

/-- Exact parametric forcing factors at `φ = π / 2`: the two oscillators receive quadrature-shifted
modulations `1 + h * (√2 / 2) * (sin(γ t) ± cos(γ t))`. -/
theorem parametricForcing_phase_half_pi (h γ t : ℝ) :
    1 + h * Real.sin (γ * t + (Real.pi / 2) / 2) =
        1 + h * (Real.sqrt 2 / 2) * (Real.sin (γ * t) + Real.cos (γ * t)) ∧
      1 + h * Real.sin (γ * t - (Real.pi / 2) / 2) =
        1 + h * (Real.sqrt 2 / 2) * (Real.sin (γ * t) - Real.cos (γ * t)) := by
  have harg : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  rw [harg]
  refine ⟨?_, ?_⟩
  · rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  · rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring

private lemma complexNormalMode_algebra_plus (ω₀ g h γ r φ t x₁ x₂ y₁ y₂ : ℝ) :
    ((-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + φ / 2)) * x₁ - ω₀ * g * y₁ + ω₀ * r * y₂ : ℝ) : ℂ) +
      Complex.I *
        ((-ω₀ ^ 2 * (1 + h * Real.sin (γ * t - φ / 2)) * x₂ - ω₀ * g * y₂ - ω₀ * r * y₁ : ℝ) :
          ℂ) =
      -((ω₀ : ℂ) ^ 2 *
          (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) *
          ((x₁ : ℂ) + Complex.I * (x₂ : ℂ)) -
        (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
          ((x₁ : ℂ) - Complex.I * (x₂ : ℂ)) -
        (ω₀ : ℂ) * ((g : ℂ) + Complex.I * (r : ℂ)) * ((y₁ : ℂ) + Complex.I * (y₂ : ℂ)) := by
  push_cast
  rw [Complex.sin_add, Complex.sin_sub]
  linear_combination (ω₀ : ℂ) * (r : ℂ) * (y₂ : ℂ) * Complex.I_sq

private lemma complexNormalMode_algebra_minus (ω₀ g h γ r φ t x₁ x₂ y₁ y₂ : ℝ) :
    ((-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + φ / 2)) * x₁ - ω₀ * g * y₁ + ω₀ * r * y₂ : ℝ) : ℂ) -
      Complex.I *
        ((-ω₀ ^ 2 * (1 + h * Real.sin (γ * t - φ / 2)) * x₂ - ω₀ * g * y₂ - ω₀ * r * y₁ : ℝ) :
          ℂ) =
      -((ω₀ : ℂ) ^ 2 *
          (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) *
          ((x₁ : ℂ) - Complex.I * (x₂ : ℂ)) -
        (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
          ((x₁ : ℂ) + Complex.I * (x₂ : ℂ)) -
        (ω₀ : ℂ) * ((g : ℂ) - Complex.I * (r : ℂ)) * ((y₁ : ℂ) - Complex.I * (y₂ : ℂ)) := by
  push_cast
  rw [Complex.sin_add, Complex.sin_sub]
  linear_combination (ω₀ : ℂ) * (r : ℂ) * (y₂ : ℂ) * Complex.I_sq

/-- **Complex Normal-Mode Parametric Coupling Theorem (First-Order Equivalence)**: for arbitrary
phase `φ ∈ ℝ`, `(x₁, x₂)` solves Eq. (11) if and only if the complex normal-mode coordinates
`x₊ = x₁ + i x₂` and `x₋ = x₁ - i x₂` satisfy the coupled complex first-order system with
diagonal modulation `cos(φ / 2) sin(γ t)` and cross-mode coupling `sin(φ / 2) cos(γ t)`. -/
theorem isCoupledOscillatorSol_iff_complexNormalMode (ω₀ g h γ r φ : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ ↔
      ∃ vPlus vMinus : ℝ → ℂ,
        (∀ t : ℝ, HasDerivAt (normalModePlus x₁ x₂) (vPlus t) t) ∧
        (∀ t : ℝ, HasDerivAt (normalModeMinus x₁ x₂) (vMinus t) t) ∧
        (∀ t : ℝ, HasDerivAt vPlus
          (-((ω₀ : ℂ) ^ 2 *
              (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) *
              normalModePlus x₁ x₂ t -
            (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
              normalModeMinus x₁ x₂ t -
            (ω₀ : ℂ) * ((g : ℂ) + Complex.I * (r : ℂ)) * vPlus t) t) ∧
        (∀ t : ℝ, HasDerivAt vMinus
          (-((ω₀ : ℂ) ^ 2 *
              (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) *
              normalModeMinus x₁ x₂ t -
            (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
              normalModePlus x₁ x₂ t -
            (ω₀ : ℂ) * ((g : ℂ) - Complex.I * (r : ℂ)) * vMinus t) t) := by
  constructor
  · rintro ⟨y₁, y₂, hy⟩
    refine ⟨fun t ↦ (y₁ t : ℂ) + Complex.I * (y₂ t : ℂ),
      fun t ↦ (y₁ t : ℂ) - Complex.I * (y₂ t : ℂ), fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).1).fun_add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).2.1).const_mul Complex.I)
    · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).1).fun_sub
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).2.1).const_mul Complex.I)
    · refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).2.2.1).fun_add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).2.2.2).const_mul
          Complex.I)).congr_deriv ?_
      simpa only [Complex.ofRealCLM_apply, normalModePlus_apply, normalModeMinus_apply] using
        complexNormalMode_algebra_plus ω₀ g h γ r φ t (x₁ t) (x₂ t) (y₁ t) (y₂ t)
    · refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).2.2.1).fun_sub
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).2.2.2).const_mul
          Complex.I)).congr_deriv ?_
      simpa only [Complex.ofRealCLM_apply, normalModePlus_apply, normalModeMinus_apply] using
        complexNormalMode_algebra_minus ω₀ g h γ r φ t (x₁ t) (x₂ t) (y₁ t) (y₂ t)
  · rintro ⟨vPlus, vMinus, hxPlus, hxMinus, hvPlus, hvMinus⟩
    refine ⟨fun t ↦ (2 : ℝ)⁻¹ * (vPlus t + vMinus t).re,
      fun t ↦ (2 : ℝ)⁻¹ * (vPlus t - vMinus t).im, fun t ↦ ?_⟩
    have hvPlus_t := hvPlus t; have hvMinus_t := hvMinus t
    have hx_sum : (fun s : ℝ ↦ (2 : ℝ)⁻¹ *
        Complex.reCLM (normalModePlus x₁ x₂ s + normalModeMinus x₁ x₂ s)) = x₁ := funext fun s ↦ by
      simp only [normalModePlus_apply, normalModeMinus_apply, Complex.reCLM_apply,
        add_add_sub_cancel, Complex.add_re, Complex.ofReal_re]; ring
    have hx_diff : (fun s : ℝ ↦ (2 : ℝ)⁻¹ *
        Complex.imCLM (normalModePlus x₁ x₂ s - normalModeMinus x₁ x₂ s)) = x₂ := funext fun s ↦ by
      simp only [normalModePlus_apply, normalModeMinus_apply, Complex.imCLM_apply,
        add_sub_sub_cancel, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        ((hxPlus t).fun_add (hxMinus t))).const_mul (2 : ℝ)⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (congrFun hx_sum s).symm)
    · exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
        ((hxPlus t).fun_sub (hxMinus t))).const_mul (2 : ℝ)⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (congrFun hx_diff s).symm)
    · refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hvPlus_t.fun_add hvMinus_t)).const_mul
        (2 : ℝ)⁻¹).congr_deriv ?_
      have hsin_add := Real.sin_add (γ * t) (φ / 2)
      simp only [normalModePlus_apply, normalModeMinus_apply, Complex.reCLM_apply,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, sq]
      rw [hsin_add]; ring
    · refine ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hvPlus_t.fun_sub hvMinus_t)).const_mul
        (2 : ℝ)⁻¹).congr_deriv ?_
      have hsin_sub := Real.sin_sub (γ * t) (φ / 2)
      simp only [normalModePlus_apply, normalModeMinus_apply, Complex.imCLM_apply,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, sq]
      rw [hsin_sub]; ring

/-- **Complex Normal-Mode Parametric Coupling Theorem (Second-Order ODEs)**: along any solution
`(x₁, x₂)` of Eq. (11), the complex normal modes `x₊ = x₁ + i x₂` and `x₋ = x₁ - i x₂` satisfy
the exact second-order `iteratedDeriv 2` equations. -/
theorem complexNormalMode_iteratedDeriv {ω₀ g h γ r φ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hsol : IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂) (t : ℝ) :
    iteratedDeriv 2 (normalModePlus x₁ x₂) t +
        (ω₀ : ℂ) ^ 2 * (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ)) *
          normalModePlus x₁ x₂ t +
        (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
          normalModeMinus x₁ x₂ t +
        (ω₀ : ℂ) * ((g : ℂ) + Complex.I * (r : ℂ)) * deriv (normalModePlus x₁ x₂) t = 0 ∧
      iteratedDeriv 2 (normalModeMinus x₁ x₂) t +
        (ω₀ : ℂ) ^ 2 * (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ)) *
          normalModeMinus x₁ x₂ t +
        (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
          normalModePlus x₁ x₂ t +
        (ω₀ : ℂ) * ((g : ℂ) - Complex.I * (r : ℂ)) * deriv (normalModeMinus x₁ x₂) t = 0 := by
  obtain ⟨vPlus, vMinus, hxPlus, hxMinus, hvPlus, hvMinus⟩ :=
    (isCoupledOscillatorSol_iff_complexNormalMode ω₀ g h γ r φ x₁ x₂).mp hsol
  have hvPlus_eq : vPlus = deriv (normalModePlus x₁ x₂) := funext fun s ↦ (hxPlus s).deriv.symm
  have hvMinus_eq : vMinus = deriv (normalModeMinus x₁ x₂) := funext fun s ↦ (hxMinus s).deriv.symm
  have h2Plus : iteratedDeriv 2 (normalModePlus x₁ x₂) t = deriv vPlus t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← hvPlus_eq]
  have h2Minus : iteratedDeriv 2 (normalModeMinus x₁ x₂) t = deriv vMinus t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← hvMinus_eq]
  rw [h2Plus, h2Minus, (hvPlus t).deriv, (hvMinus t).deriv, (hxPlus t).deriv, (hxMinus t).deriv]
  exact ⟨by ring, by ring⟩

/-- Complex normal-mode first-order ODE system `IsComplexNormalModeSol` on `(x₊, x₋) : ℝ → ℂ`
equivalent to `IsCoupledOscillatorSol` on real coordinates `(x₁, x₂)`. -/
@[expose, nolint defsWithUnderscore]
def IsComplexNormalModeSol (ω₀ g h γ r φ : ℝ) (xPlus xMinus : ℝ → ℂ) : Prop :=
  ∃ vPlus vMinus : ℝ → ℂ,
    (∀ t : ℝ, HasDerivAt xPlus (vPlus t) t) ∧
    (∀ t : ℝ, HasDerivAt xMinus (vMinus t) t) ∧
    (∀ t : ℝ, HasDerivAt vPlus
      (-((ω₀ : ℂ) ^ 2 *
          (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) * xPlus t -
        (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) * xMinus t -
        (ω₀ : ℂ) * ((g : ℂ) + Complex.I * (r : ℂ)) * vPlus t) t) ∧
    (∀ t : ℝ, HasDerivAt vMinus
      (-((ω₀ : ℂ) ^ 2 *
          (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) * xMinus t -
        (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) * xPlus t -
        (ω₀ : ℂ) * ((g : ℂ) - Complex.I * (r : ℂ)) * vMinus t) t)

/-- Definitional formula for `IsComplexNormalModeSol`. -/
theorem isComplexNormalModeSol_def (ω₀ g h γ r φ : ℝ) (xPlus xMinus : ℝ → ℂ) :
    IsComplexNormalModeSol ω₀ g h γ r φ xPlus xMinus =
      ∃ vPlus vMinus : ℝ → ℂ,
        (∀ t : ℝ, HasDerivAt xPlus (vPlus t) t) ∧
        (∀ t : ℝ, HasDerivAt xMinus (vMinus t) t) ∧
        (∀ t : ℝ, HasDerivAt vPlus
          (-((ω₀ : ℂ) ^ 2 *
              (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) * xPlus t -
            (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
              xMinus t -
            (ω₀ : ℂ) * ((g : ℂ) + Complex.I * (r : ℂ)) * vPlus t) t) ∧
        (∀ t : ℝ, HasDerivAt vMinus
          (-((ω₀ : ℂ) ^ 2 *
              (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) * xMinus t -
            (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
              xPlus t -
            (ω₀ : ℂ) * ((g : ℂ) - Complex.I * (r : ℂ)) * vMinus t) t) := rfl

/-- Real coupled oscillator solutions correspond iff to complex normal-mode solutions. -/
theorem isCoupledOscillatorSol_iff_isComplexNormalModeSol (ω₀ g h γ r φ : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ ↔
      IsComplexNormalModeSol ω₀ g h γ r φ (normalModePlus x₁ x₂) (normalModeMinus x₁ x₂) :=
  isCoupledOscillatorSol_iff_complexNormalMode ω₀ g h γ r φ x₁ x₂

/-! ### 2. Coupled Floquet Harmonic-Balance Recurrence and Dispersion Matrices -/

private theorem hasDerivAt_cexp_const_mul_sc (α : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ))) (α * Complex.exp (α * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) α t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
  exact ((Complex.hasDerivAt_exp (α * (t : ℂ))).scomp t hlin).congr_deriv (by simp [smul_eq_mul])

private theorem csin_eq_cexp_sub_sc (θ : ℝ) :
    (Real.sin θ : ℂ) =
      -(Complex.I / 2) *
        (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) := by
  have h1 :
      Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]; simp
  have h2 :
      Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  rw [h1, h2]
  linear_combination (Real.sin θ : ℂ) * Complex.I_sq

private theorem ccos_eq_cexp_add_sc (θ : ℝ) :
    (Real.cos θ : ℂ) =
      (1 / 2 : ℂ) *
        (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) := by
  have h1 :
      Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]; simp
  have h2 :
      Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  rw [h1, h2]
  ring

private lemma coupled_hb_component {ω₀ g h γ r φ s_sign : ℝ} (hγ : γ ≠ 0)
    {fMain fOther : ℝ → ℂ} (hperM : Function.Periodic fMain (2 * Real.pi / γ))
    {μ : ℂ} {vMain : ℝ → ℂ}
    (hx : ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ ↦ Complex.exp (-Complex.I * μ * (τ : ℂ)) * fMain τ) (vMain t) t)
    (hv : ∀ t : ℝ, HasDerivAt vMain
      (-((ω₀ : ℂ) ^ 2 *
          (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) *
          (Complex.exp (-Complex.I * μ * (t : ℂ)) * fMain t) -
        (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
          (Complex.exp (-Complex.I * μ * (t : ℂ)) * fOther t) -
        (ω₀ : ℂ) * ((g : ℂ) + (s_sign : ℂ) * Complex.I * (r : ℂ)) * vMain t) t)
    (hOther_cont : Continuous fOther) (n : ℤ) :
    directDispersionDiag ω₀ g r s_sign γ n μ * bilateralFourierCoeff fMain γ n +
      (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) *
        (bilateralFourierCoeff fMain γ (n + 1) - bilateralFourierCoeff fMain γ (n - 1)) +
      ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) *
        (bilateralFourierCoeff fOther γ (n + 1) +
          bilateralFourierCoeff fOther γ (n - 1)) = 0 := by
  let T : ℝ := 2 * Real.pi / γ
  let xM : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * μ * (t : ℂ)) * fMain t
  have hx_diff : Differentiable ℝ xM := fun t ↦ (hx t).differentiableAt
  have hv_diff : Differentiable ℝ vMain := fun t ↦ (hv t).differentiableAt
  have hf_eq (t : ℝ) : fMain t = Complex.exp (Complex.I * μ * (t : ℂ)) * xM t := by
    dsimp only [xM]
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  let damp : ℂ := (ω₀ : ℂ) * ((g : ℂ) + (s_sign : ℂ) * Complex.I * (r : ℂ))
  let f₁ : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * μ * (t : ℂ)) * (vMain t + Complex.I * μ * xM t)
  let f₂ : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * μ * (t : ℂ)) *
      (-((ω₀ : ℂ) ^ 2 * (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) *
          xM t -
        (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
          (Complex.exp (-Complex.I * μ * (t : ℂ)) * fOther t) -
        damp * vMain t + 2 * Complex.I * μ * vMain t - μ ^ 2 * xM t)
  have hf₁_deriv (t : ℝ) : HasDerivAt fMain (f₁ t) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * μ * (τ : ℂ)) * xM τ)
        ((Complex.I * μ * Complex.exp (Complex.I * μ * (t : ℂ))) * xM t +
          Complex.exp (Complex.I * μ * (t : ℂ)) * vMain t) t :=
      (hasDerivAt_cexp_const_mul_sc (Complex.I * μ) t).mul (hx t)
    have heq : (fun τ : ℝ ↦ Complex.exp (Complex.I * μ * (τ : ℂ)) * xM τ) = fMain :=
      funext fun τ ↦ (hf_eq τ).symm
    rw [heq] at h1
    refine h1.congr_deriv ?_
    dsimp only [f₁]; ring
  have hf₂_deriv (t : ℝ) : HasDerivAt f₁ (f₂ t) t := by
    have hinner : HasDerivAt (fun τ : ℝ ↦ vMain τ + Complex.I * μ * xM τ)
        (-((ω₀ : ℂ) ^ 2 *
            (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) * xM t -
          (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
            (Complex.exp (-Complex.I * μ * (t : ℂ)) * fOther t) -
          damp * vMain t + Complex.I * μ * vMain t) t := by
      have hyc : HasDerivAt (fun τ : ℝ ↦ Complex.I * μ * xM τ) (Complex.I * μ * vMain t) t :=
        (hx t).const_mul (Complex.I * μ)
      exact (hv t).add hyc
    have hprod := (hasDerivAt_cexp_const_mul_sc (Complex.I * μ) t).mul hinner
    refine hprod.congr_deriv ?_
    dsimp only [f₂, damp]
    linear_combination Complex.exp (Complex.I * μ * (t : ℂ)) * xM t * μ ^ 2 * Complex.I_sq
  have hf₁_per : Function.Periodic f₁ T := by
    intro t
    have hcomp : HasDerivAt (fun τ : ℝ ↦ fMain (τ + T)) (f₁ (t + T)) t :=
      (hf₁_deriv (t + T)).comp_add_const t T
    have hsame : (fun τ : ℝ ↦ fMain (τ + T)) = fMain := funext hperM
    rw [hsame] at hcomp
    exact hcomp.unique (hf₁_deriv t)
  have hf_cont : Continuous fMain :=
    continuous_iff_continuousAt.mpr fun t ↦ (hf₁_deriv t).continuousAt
  have hf₁_cont : Continuous f₁ := by
    have : Continuous xM := hx_diff.continuous
    have : Continuous vMain := hv_diff.continuous
    dsimp only [f₁]; fun_prop
  have hf₂_cont : Continuous f₂ := by
    have : Continuous xM := hx_diff.continuous
    have : Continuous vMain := hv_diff.continuous
    dsimp only [f₂]; fun_prop
  let e : ℤ → ℝ → ℂ := fun m t ↦ Complex.exp (-Complex.I * (m : ℂ) * (γ : ℂ) * (t : ℂ))
  have he_deriv (m : ℤ) (t : ℝ) :
      HasDerivAt (e m) ((-Complex.I * (m : ℂ) * (γ : ℂ)) * e m t) t :=
    hasDerivAt_cexp_const_mul_sc (-Complex.I * (m : ℂ) * (γ : ℂ)) t
  have he_per (m : ℤ) : e m T = e m 0 := by
    dsimp only [e, T]
    have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ
    have harg : -Complex.I * (m : ℂ) * (γ : ℂ) * ((2 * Real.pi / γ : ℝ) : ℂ) =
        ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hγc]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]; simp
  have hibp₁ :
      ∫ t in (0 : ℝ)..T, f₁ t * e n t =
        Complex.I * (n : ℂ) * (γ : ℂ) * ∫ t in (0 : ℝ)..T, fMain t * e n t := by
    have hderiv_e : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (e n) ((-Complex.I * (n : ℂ) * (γ : ℂ)) * e n t) t := fun t _ ↦ he_deriv n t
    have hderiv_f : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt fMain (f₁ t) t := fun t _ ↦ hf₁_deriv t
    have hint_f₁ : IntervalIntegrable f₁ MeasureTheory.volume 0 T :=
      hf₁_cont.intervalIntegrable 0 T
    have hint_e' : IntervalIntegrable (fun t ↦ (-Complex.I * (n : ℂ) * (γ : ℂ)) * e n t)
        MeasureTheory.volume 0 T :=
      Continuous.intervalIntegrable (by dsimp only [e]; fun_prop) 0 T
    have hparts :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_f hderiv_e hint_f₁ hint_e'
    have hbdy : fMain T * e n T - fMain 0 * e n 0 = 0 := by
      have hfT : fMain T = fMain 0 := by simpa using hperM 0
      rw [hfT, he_per n, sub_self]
    have hswap : ∫ t in (0 : ℝ)..T, fMain t * ((-Complex.I * (n : ℂ) * (γ : ℂ)) * e n t) =
        (-Complex.I * (n : ℂ) * (γ : ℂ)) * ∫ t in (0 : ℝ)..T, fMain t * e n t := by
      calc ∫ t in (0 : ℝ)..T, fMain t * ((-Complex.I * (n : ℂ) * (γ : ℂ)) * e n t)
          = ∫ t in (0 : ℝ)..T, (-Complex.I * (n : ℂ) * (γ : ℂ)) * (fMain t * e n t) := by
              refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
        _ = (-Complex.I * (n : ℂ) * (γ : ℂ)) * ∫ t in (0 : ℝ)..T, fMain t * e n t :=
              intervalIntegral.integral_const_mul _ _
    rw [hbdy, zero_sub] at hparts
    calc ∫ t in (0 : ℝ)..T, f₁ t * e n t
        = - - ∫ t in (0 : ℝ)..T, f₁ t * e n t := (neg_neg _).symm
      _ = -(∫ t in (0 : ℝ)..T, fMain t * ((-Complex.I * (n : ℂ) * (γ : ℂ)) * e n t)) :=
            congrArg Neg.neg hparts.symm
      _ = -((-Complex.I * (n : ℂ) * (γ : ℂ)) * ∫ t in (0 : ℝ)..T, fMain t * e n t) := by
            rw [hswap]
      _ = Complex.I * (n : ℂ) * (γ : ℂ) * ∫ t in (0 : ℝ)..T, fMain t * e n t := by ring
  have hibp₂ :
      ∫ t in (0 : ℝ)..T, f₂ t * e n t =
        -((n : ℂ) * (γ : ℂ)) ^ 2 * ∫ t in (0 : ℝ)..T, fMain t * e n t := by
    have hderiv_e : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (e n) ((-Complex.I * (n : ℂ) * (γ : ℂ)) * e n t) t := fun t _ ↦ he_deriv n t
    have hderiv_f₁ : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt f₁ (f₂ t) t := fun t _ ↦ hf₂_deriv t
    have hint_f₂ : IntervalIntegrable f₂ MeasureTheory.volume 0 T :=
      hf₂_cont.intervalIntegrable 0 T
    have hint_e' : IntervalIntegrable (fun t ↦ (-Complex.I * (n : ℂ) * (γ : ℂ)) * e n t)
        MeasureTheory.volume 0 T :=
      Continuous.intervalIntegrable (by dsimp only [e]; fun_prop) 0 T
    have hparts :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_f₁ hderiv_e hint_f₂ hint_e'
    have hbdy : f₁ T * e n T - f₁ 0 * e n 0 = 0 := by
      have hf₁T : f₁ T = f₁ 0 := by simpa using hf₁_per 0
      rw [hf₁T, he_per n, sub_self]
    have hswap : ∫ t in (0 : ℝ)..T, f₁ t * ((-Complex.I * (n : ℂ) * (γ : ℂ)) * e n t) =
        (-Complex.I * (n : ℂ) * (γ : ℂ)) * ∫ t in (0 : ℝ)..T, f₁ t * e n t := by
      calc ∫ t in (0 : ℝ)..T, f₁ t * ((-Complex.I * (n : ℂ) * (γ : ℂ)) * e n t)
          = ∫ t in (0 : ℝ)..T, (-Complex.I * (n : ℂ) * (γ : ℂ)) * (f₁ t * e n t) := by
              refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
        _ = (-Complex.I * (n : ℂ) * (γ : ℂ)) * ∫ t in (0 : ℝ)..T, f₁ t * e n t :=
              intervalIntegral.integral_const_mul _ _
    rw [hbdy, zero_sub] at hparts
    calc ∫ t in (0 : ℝ)..T, f₂ t * e n t
        = - - ∫ t in (0 : ℝ)..T, f₂ t * e n t := (neg_neg _).symm
      _ = -(∫ t in (0 : ℝ)..T, f₁ t * ((-Complex.I * (n : ℂ) * (γ : ℂ)) * e n t)) :=
            congrArg Neg.neg hparts.symm
      _ = -((-Complex.I * (n : ℂ) * (γ : ℂ)) * ∫ t in (0 : ℝ)..T, f₁ t * e n t) := by
            rw [hswap]
      _ = -((-Complex.I * (n : ℂ) * (γ : ℂ)) *
            (Complex.I * (n : ℂ) * (γ : ℂ) * ∫ t in (0 : ℝ)..T, fMain t * e n t)) := by
            rw [hibp₁]
      _ = -((n : ℂ) * (γ : ℂ)) ^ 2 * ∫ t in (0 : ℝ)..T, fMain t * e n t := by
            linear_combination (n : ℂ) ^ 2 * (γ : ℂ) ^ 2 *
              (∫ t in (0 : ℝ)..T, fMain t * e n t) * Complex.I_sq
  have hode_pt (t : ℝ) :
      f₂ t + (damp - 2 * Complex.I * μ) * f₁ t +
        ((ω₀ : ℂ) ^ 2 * (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ)) -
          Complex.I * μ * damp - μ ^ 2) * fMain t +
        (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) * fOther t =
      0 := by
    dsimp only [f₁, f₂, damp]
    have hfy : fMain t = Complex.exp (Complex.I * μ * (t : ℂ)) * xM t := hf_eq t
    have hexp_cancel :
        Complex.exp (Complex.I * μ * (t : ℂ)) * Complex.exp (-Complex.I * μ * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hfy]
    calc Complex.exp (Complex.I * μ * ↑t) *
            (-((ω₀ : ℂ) ^ 2 * (1 + ↑h * ↑(Real.cos (φ / 2)) * ↑(Real.sin (γ * t)))) * xM t -
              ↑ω₀ ^ 2 * ↑h * ↑(Real.sin (φ / 2)) * ↑(Real.cos (γ * t)) *
                (Complex.exp (-Complex.I * μ * ↑t) * fOther t) -
              ↑ω₀ * (↑g + ↑s_sign * Complex.I * ↑r) * vMain t + 2 * Complex.I * μ * vMain t -
              μ ^ 2 * xM t) +
          (↑ω₀ * (↑g + ↑s_sign * Complex.I * ↑r) - 2 * Complex.I * μ) *
            (Complex.exp (Complex.I * μ * ↑t) * (vMain t + Complex.I * μ * xM t)) +
          ((ω₀ : ℂ) ^ 2 * (1 + ↑h * ↑(Real.cos (φ / 2)) * ↑(Real.sin (γ * t))) -
            Complex.I * μ * (↑ω₀ * (↑g + ↑s_sign * Complex.I * ↑r)) - μ ^ 2) *
            (Complex.exp (Complex.I * μ * ↑t) * xM t) +
          ↑ω₀ ^ 2 * ↑h * ↑(Real.sin (φ / 2)) * ↑(Real.cos (γ * t)) * fOther t
        = ↑ω₀ ^ 2 * ↑h * ↑(Real.sin (φ / 2)) * ↑(Real.cos (γ * t)) * fOther t *
            (1 - Complex.exp (Complex.I * μ * ↑t) * Complex.exp (-Complex.I * μ * ↑t)) -
          2 * Complex.exp (Complex.I * μ * ↑t) * μ ^ 2 * xM t * (Complex.I ^ 2 + 1) := by ring
      _ = 0 := by rw [hexp_cancel, Complex.I_sq]; ring
  have hode_mul (t : ℝ) :
      f₂ t * e n t + (damp - 2 * Complex.I * μ) * (f₁ t * e n t) +
        ((ω₀ : ℂ) ^ 2 - Complex.I * μ * damp - μ ^ 2) * (fMain t * e n t) +
        (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) *
          (fMain t * e (n + 1) t - fMain t * e (n - 1) t) +
        ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) *
          (fOther t * e (n + 1) t + fOther t * e (n - 1) t) = 0 := by
    have he_p : e n t * Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ)) = e (n - 1) t := by
      dsimp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he_m : e n t * Complex.exp (-Complex.I * ((γ * t : ℝ) : ℂ)) = e (n + 1) t := by
      dsimp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hpt := congrArg (· * e n t) (hode_pt t)
    rw [zero_mul] at hpt
    rw [← hpt, csin_eq_cexp_sub_sc (γ * t), ccos_eq_cexp_add_sc (γ * t)]
    have hm1 : fMain t * e n t * Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ)) =
        fMain t * e (n - 1) t := by rw [mul_assoc, he_p]
    have hm2 : fMain t * e n t * Complex.exp (-Complex.I * ((γ * t : ℝ) : ℂ)) =
        fMain t * e (n + 1) t := by rw [mul_assoc, he_m]
    have ho1 : fOther t * e n t * Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ)) =
        fOther t * e (n - 1) t := by rw [mul_assoc, he_p]
    have ho2 : fOther t * e n t * Complex.exp (-Complex.I * ((γ * t : ℝ) : ℂ)) =
        fOther t * e (n + 1) t := by rw [mul_assoc, he_m]
    linear_combination
      (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) * hm1 -
        (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) * hm2 -
        ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) * ho1 -
        ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) * ho2
  have hint_f₂e : IntervalIntegrable (fun t ↦ f₂ t * e n t) MeasureTheory.volume 0 T :=
    Continuous.intervalIntegrable (by dsimp only [e]; fun_prop) 0 T
  have hint_f₁e : IntervalIntegrable (fun t ↦ f₁ t * e n t) MeasureTheory.volume 0 T :=
    Continuous.intervalIntegrable (by dsimp only [e]; fun_prop) 0 T
  have hint_fe (m : ℤ) : IntervalIntegrable (fun t ↦ fMain t * e m t) MeasureTheory.volume 0 T :=
    Continuous.intervalIntegrable (by dsimp only [e]; fun_prop) 0 T
  have hint_oe (m : ℤ) : IntervalIntegrable (fun t ↦ fOther t * e m t) MeasureTheory.volume 0 T :=
    Continuous.intervalIntegrable (by dsimp only [e]; fun_prop) 0 T
  have hint_zero :
      ∫ t in (0 : ℝ)..T,
        (f₂ t * e n t + (damp - 2 * Complex.I * μ) * (f₁ t * e n t) +
          ((ω₀ : ℂ) ^ 2 - Complex.I * μ * damp - μ ^ 2) * (fMain t * e n t) +
          (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) *
            (fMain t * e (n + 1) t - fMain t * e (n - 1) t) +
          ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) *
            (fOther t * e (n + 1) t + fOther t * e (n - 1) t)) = 0 := by
    simp_rw [hode_mul, intervalIntegral.integral_zero]
  have hint_split :
      (∫ t in (0 : ℝ)..T, f₂ t * e n t) +
        (damp - 2 * Complex.I * μ) * (∫ t in (0 : ℝ)..T, f₁ t * e n t) +
        ((ω₀ : ℂ) ^ 2 - Complex.I * μ * damp - μ ^ 2) * (∫ t in (0 : ℝ)..T, fMain t * e n t) +
        (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) *
          ((∫ t in (0 : ℝ)..T, fMain t * e (n + 1) t) -
            (∫ t in (0 : ℝ)..T, fMain t * e (n - 1) t)) +
        ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) *
          ((∫ t in (0 : ℝ)..T, fOther t * e (n + 1) t) +
            (∫ t in (0 : ℝ)..T, fOther t * e (n - 1) t)) = 0 := by
    have h12 : IntervalIntegrable
        (fun t ↦ f₂ t * e n t + (damp - 2 * Complex.I * μ) * (f₁ t * e n t))
        MeasureTheory.volume 0 T := hint_f₂e.add (hint_f₁e.const_mul _)
    have h3 : IntervalIntegrable
        (fun t ↦ ((ω₀ : ℂ) ^ 2 - Complex.I * μ * damp - μ ^ 2) * (fMain t * e n t))
        MeasureTheory.volume 0 T := (hint_fe n).const_mul _
    have h4 : IntervalIntegrable
        (fun t ↦ (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) *
          (fMain t * e (n + 1) t - fMain t * e (n - 1) t)) MeasureTheory.volume 0 T :=
      ((hint_fe (n + 1)).sub (hint_fe (n - 1))).const_mul _
    have h5 : IntervalIntegrable
        (fun t ↦ ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) *
          (fOther t * e (n + 1) t + fOther t * e (n - 1) t)) MeasureTheory.volume 0 T :=
      ((hint_oe (n + 1)).add (hint_oe (n - 1))).const_mul _
    rw [intervalIntegral.integral_add (((h12.add h3).add h4)) h5,
        intervalIntegral.integral_add (h12.add h3) h4,
        intervalIntegral.integral_add h12 h3,
        intervalIntegral.integral_add hint_f₂e (hint_f₁e.const_mul _),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hint_fe (n + 1)) (hint_fe (n - 1)),
        intervalIntegral.integral_add (hint_oe (n + 1)) (hint_oe (n - 1))] at hint_zero
    exact hint_zero
  rw [hibp₂, hibp₁] at hint_split
  have hscaled := congrArg (((γ / (2 * Real.pi) : ℝ) : ℂ) * ·) hint_split
  rw [mul_zero] at hscaled
  simp_rw [bilateralFourierCoeff_def, directDispersionDiag_def]
  have hI :
      (((ω₀ : ℂ) ^ 2 - ((n : ℂ) * (γ : ℂ) - μ) ^ 2 +
          Complex.I * (ω₀ : ℂ) * ((g : ℂ) + (s_sign : ℂ) * Complex.I * (r : ℂ)) *
            ((n : ℂ) * (γ : ℂ) - μ)) *
          (((γ / (2 * Real.pi) : ℝ) : ℂ) * (∫ t in (0 : ℝ)..T, fMain t * e n t))) +
        (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) *
          (((γ / (2 * Real.pi) : ℝ) : ℂ) * (∫ t in (0 : ℝ)..T, fMain t * e (n + 1) t) -
            ((γ / (2 * Real.pi) : ℝ) : ℂ) * (∫ t in (0 : ℝ)..T, fMain t * e (n - 1) t)) +
        ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) *
          (((γ / (2 * Real.pi) : ℝ) : ℂ) * (∫ t in (0 : ℝ)..T, fOther t * e (n + 1) t) +
            ((γ / (2 * Real.pi) : ℝ) : ℂ) * (∫ t in (0 : ℝ)..T, fOther t * e (n - 1) t)) =
      ((γ / (2 * Real.pi) : ℝ) : ℂ) *
        ((-((n : ℂ) * (γ : ℂ)) ^ 2 * (∫ t in (0 : ℝ)..T, fMain t * e n t) +
          (damp - 2 * Complex.I * μ) *
            (Complex.I * (n : ℂ) * (γ : ℂ) * (∫ t in (0 : ℝ)..T, fMain t * e n t)) +
          ((ω₀ : ℂ) ^ 2 - Complex.I * μ * damp - μ ^ 2) *
            (∫ t in (0 : ℝ)..T, fMain t * e n t)) +
          (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) *
            ((∫ t in (0 : ℝ)..T, fMain t * e (n + 1) t) -
              (∫ t in (0 : ℝ)..T, fMain t * e (n - 1) t)) +
          ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) *
            ((∫ t in (0 : ℝ)..T, fOther t * e (n + 1) t) +
              (∫ t in (0 : ℝ)..T, fOther t * e (n - 1) t))) := by
    dsimp only [damp]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    simp only [hI2]
    ring
  exact hI.trans hscaled

/-- **Coupled Floquet Harmonic-Balance Recurrence (arbitrary phase `φ`)**: if `(x₊, x₋)` solves
`IsComplexNormalModeSol ω₀ g h γ r φ` (`γ ≠ 0`) with Floquet representation
`x₊(t) = exp(-i μ t) f₊(t)` and `x₋(t) = exp(-i μ t) f₋(t)` for `(2π / γ)`-periodic factors
`f₊, f₋`, then the Fourier coefficients `Ap = bilateralFourierCoeff f₊ γ` and
`Am = bilateralFourierCoeff f₋ γ` satisfy the coupled three-term harmonic-balance recurrence with
intra-mode coupling `(i ω₀² h cos(φ/2) / 2)` and cross-mode coupling `(ω₀² h sin(φ/2) / 2)`. -/
theorem coupled_harmonic_balance_recurrence {ω₀ g h γ r φ : ℝ} (hγ : γ ≠ 0)
    {fPlus fMinus : ℝ → ℂ} (hperP : Function.Periodic fPlus (2 * Real.pi / γ))
    (hperM : Function.Periodic fMinus (2 * Real.pi / γ)) {μ : ℂ}
    (hsol : IsComplexNormalModeSol ω₀ g h γ r φ
      (fun t : ℝ ↦ Complex.exp (-Complex.I * μ * (t : ℂ)) * fPlus t)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * μ * (t : ℂ)) * fMinus t))
    (n : ℤ) :
    (directDispersionDiag ω₀ g r 1 γ n μ * bilateralFourierCoeff fPlus γ n +
        (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) *
          (bilateralFourierCoeff fPlus γ (n + 1) - bilateralFourierCoeff fPlus γ (n - 1)) +
        ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) *
          (bilateralFourierCoeff fMinus γ (n + 1) +
            bilateralFourierCoeff fMinus γ (n - 1)) = 0) ∧
      (directDispersionDiag ω₀ g r (-1) γ n μ * bilateralFourierCoeff fMinus γ n +
        (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) *
          (bilateralFourierCoeff fMinus γ (n + 1) - bilateralFourierCoeff fMinus γ (n - 1)) +
        ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) *
          (bilateralFourierCoeff fPlus γ (n + 1) +
            bilateralFourierCoeff fPlus γ (n - 1)) = 0) := by
  obtain ⟨vPlus, vMinus, hxP, hxM, hvP, hvM⟩ := hsol
  have hfP_cont : Continuous fPlus := by
    have hxP_cont : Continuous (fun t : ℝ ↦ Complex.exp (-Complex.I * μ * (t : ℂ)) * fPlus t) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hxP t).continuousAt
    have heq : fPlus = fun t : ℝ ↦ Complex.exp (Complex.I * μ * (t : ℂ)) *
        (Complex.exp (-Complex.I * μ * (t : ℂ)) * fPlus t) := funext fun t : ℝ ↦ by
      rw [← mul_assoc, ← Complex.exp_add]; simp
    rw [heq]; fun_prop
  have hfM_cont : Continuous fMinus := by
    have hxM_cont : Continuous (fun t : ℝ ↦ Complex.exp (-Complex.I * μ * (t : ℂ)) * fMinus t) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hxM t).continuousAt
    have heq : fMinus = fun t : ℝ ↦ Complex.exp (Complex.I * μ * (t : ℂ)) *
        (Complex.exp (-Complex.I * μ * (t : ℂ)) * fMinus t) := funext fun t : ℝ ↦ by
      rw [← mul_assoc, ← Complex.exp_add]; simp
    rw [heq]; fun_prop
  refine ⟨?_, ?_⟩
  · exact coupled_hb_component (ω₀ := ω₀) (g := g) (h := h) (γ := γ) (r := r) (φ := φ)
      (s_sign := 1) hγ hperP hxP (fun t ↦ by simpa using hvP t) hfM_cont n
  · exact coupled_hb_component (ω₀ := ω₀) (g := g) (h := h) (γ := γ) (r := r) (φ := φ)
      (s_sign := -1) hγ hperM hxM (fun t ↦ by
        refine (hvM t).congr_deriv ?_
        push_cast; ring) hfP_cont n

/-- Specialization of `coupled_harmonic_balance_recurrence` to real solutions
`IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂` whose normal-mode coordinates have Floquet form. -/
theorem coupled_harmonic_balance_recurrence_of_isCoupledOscillatorSol {ω₀ g h γ r φ : ℝ}
    (hγ : γ ≠ 0) {x₁ x₂ : ℝ → ℝ} (hsol : IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂)
    {fPlus fMinus : ℝ → ℂ} (hperP : Function.Periodic fPlus (2 * Real.pi / γ))
    (hperM : Function.Periodic fMinus (2 * Real.pi / γ)) {μ : ℂ}
    (hrepP : ∀ t : ℝ, normalModePlus x₁ x₂ t = Complex.exp (-Complex.I * μ * (t : ℂ)) * fPlus t)
    (hrepM : ∀ t : ℝ, normalModeMinus x₁ x₂ t = Complex.exp (-Complex.I * μ * (t : ℂ)) * fMinus t)
    (n : ℤ) :
    (directDispersionDiag ω₀ g r 1 γ n μ * bilateralFourierCoeff fPlus γ n +
        (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) *
          (bilateralFourierCoeff fPlus γ (n + 1) - bilateralFourierCoeff fPlus γ (n - 1)) +
        ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) *
          (bilateralFourierCoeff fMinus γ (n + 1) +
            bilateralFourierCoeff fMinus γ (n - 1)) = 0) ∧
      (directDispersionDiag ω₀ g r (-1) γ n μ * bilateralFourierCoeff fMinus γ n +
        (Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) *
          (bilateralFourierCoeff fMinus γ (n + 1) - bilateralFourierCoeff fMinus γ (n - 1)) +
        ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) *
          (bilateralFourierCoeff fPlus γ (n + 1) +
            bilateralFourierCoeff fPlus γ (n - 1)) = 0) := by
  have hc := (isCoupledOscillatorSol_iff_isComplexNormalModeSol ω₀ g h γ r φ x₁ x₂).mp hsol
  rw [show normalModePlus x₁ x₂ =
        fun t : ℝ ↦ Complex.exp (-Complex.I * μ * (t : ℂ)) * fPlus t from funext hrepP,
    show normalModeMinus x₁ x₂ =
        fun t : ℝ ↦ Complex.exp (-Complex.I * μ * (t : ℂ)) * fMinus t from funext hrepM] at hc
  exact coupled_harmonic_balance_recurrence hγ hperP hperM hc n

/-- Two-mode `(n = 0, 1)` intra-mode harmonic-balance dispersion matrix for polarization `s`
and diagonal modulation `h cos(φ / 2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def intraModeDispersionMatrix2 (ω₀ g r s h γ φ : ℝ) (μ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then directDispersionDiag ω₀ g r s γ 0 μ
      else Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2
    else
      if j = 0 then -Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2
      else directDispersionDiag ω₀ g r s γ 1 μ

/-- Closed-form determinant of `intraModeDispersionMatrix2`. -/
theorem det_intraModeDispersionMatrix2 (ω₀ g r s h γ φ : ℝ) (μ : ℂ) :
    (intraModeDispersionMatrix2 ω₀ g r s h γ φ μ).det =
      directDispersionDiag ω₀ g r s γ 0 μ * directDispersionDiag ω₀ g r s γ 1 μ -
        ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [intraModeDispersionMatrix2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Two-mode `(n = 0, 1)` cross-mode harmonic-balance dispersion matrix coupling `(s, n = 0)`
with `(-s, n = 1)` via `h sin(φ / 2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def crossModeDispersionMatrix2 (ω₀ g r s h γ φ : ℝ) (μ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then directDispersionDiag ω₀ g r s γ 0 μ
      else (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2
    else
      if j = 0 then (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2
      else directDispersionDiag ω₀ g r (-s) γ 1 μ

/-- Closed-form determinant of `crossModeDispersionMatrix2`. -/
theorem det_crossModeDispersionMatrix2 (ω₀ g r s h γ φ : ℝ) (μ : ℂ) :
    (crossModeDispersionMatrix2 ω₀ g r s h γ φ μ).det =
      directDispersionDiag ω₀ g r s γ 0 μ * directDispersionDiag ω₀ g r (-s) γ 1 μ -
        ((ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [crossModeDispersionMatrix2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

/-- Four-by-four coupled normal-mode dispersion matrix on `(A₊₀, A₋₀, A₊₁, A₋₁)` obtained by
truncating `coupled_harmonic_balance_recurrence` to modes `n ∈ {0, 1}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coupledModeDispersionMatrix4 (ω₀ g r h γ φ : ℝ) (μ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let c : ℂ := Complex.I * (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.cos (φ / 2) : ℂ) / 2
  let s : ℂ := (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) / 2
  !![directDispersionDiag ω₀ g r 1 γ 0 μ, 0, c, s;
     0, directDispersionDiag ω₀ g r (-1) γ 0 μ, s, c;
     -c, s, directDispersionDiag ω₀ g r 1 γ 1 μ, 0;
     s, -c, 0, directDispersionDiag ω₀ g r (-1) γ 1 μ]

private def swap12Equiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 2
    | Sum.inr 0 => 1
    | Sum.inr 1 => 3
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
    | 2 => Sum.inl 1
    | 3 => Sum.inr 1
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl

private def crossPairEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 3
    | Sum.inr 0 => 1
    | Sum.inr 1 => 2
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
    | 2 => Sum.inr 1
    | 3 => Sum.inl 1
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl

/-- At `φ = 0`, `coupledModeDispersionMatrix4` decouples into the two `2 × 2` intra-mode
dispersion matrices for `s = 1` and `s = -1`. -/
theorem det_coupledModeDispersionMatrix4_phase_zero (ω₀ g r h γ : ℝ) (μ : ℂ) :
    (coupledModeDispersionMatrix4 ω₀ g r h γ 0 μ).det =
      (intraModeDispersionMatrix2 ω₀ g r 1 h γ 0 μ).det *
        (intraModeDispersionMatrix2 ω₀ g r (-1) h γ 0 μ).det := by
  let M := coupledModeDispersionMatrix4 ω₀ g r h γ 0 μ
  have hreidx : (M.submatrix swap12Equiv swap12Equiv).det = M.det := by simp
  have hblocks :
      M.submatrix swap12Equiv swap12Equiv =
        Matrix.fromBlocks (intraModeDispersionMatrix2 ω₀ g r 1 h γ 0 μ) 0 0
          (intraModeDispersionMatrix2 ω₀ g r (-1) h γ 0 μ) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [M, coupledModeDispersionMatrix4, intraModeDispersionMatrix2, swap12Equiv, neg_div]
  change M.det = _
  rw [← hreidx, hblocks, Matrix.det_fromBlocks_zero₁₂]

/-- At `φ = π`, `coupledModeDispersionMatrix4` decouples into the two `2 × 2` cross-mode
dispersion matrices for `s = 1` and `s = -1`. -/
theorem det_coupledModeDispersionMatrix4_phase_pi (ω₀ g r h γ : ℝ) (μ : ℂ) :
    (coupledModeDispersionMatrix4 ω₀ g r h γ Real.pi μ).det =
      (crossModeDispersionMatrix2 ω₀ g r 1 h γ Real.pi μ).det *
        (crossModeDispersionMatrix2 ω₀ g r (-1) h γ Real.pi μ).det := by
  let M := coupledModeDispersionMatrix4 ω₀ g r h γ Real.pi μ
  have hreidx : (M.submatrix crossPairEquiv crossPairEquiv).det = M.det := by simp
  have hblocks :
      M.submatrix crossPairEquiv crossPairEquiv =
        Matrix.fromBlocks (crossModeDispersionMatrix2 ω₀ g r 1 h γ Real.pi μ) 0 0
          (crossModeDispersionMatrix2 ω₀ g r (-1) h γ Real.pi μ) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [M, coupledModeDispersionMatrix4, crossModeDispersionMatrix2, crossPairEquiv]
  change M.det = _
  rw [← hreidx, hblocks, Matrix.det_fromBlocks_zero₁₂]

/-! ### 3. Three-Regime Tongue Selection via Floquet Instability (Fig. 5) -/

private lemma biquadratic_unstable_root_iff (Ω Δ K : ℝ) :
    (∃ ν : ℂ, 0 < ν.im ∧
        (ν ^ 2 - ((Ω ^ 2 + Δ ^ 2 / 4 : ℝ) : ℂ)) ^ 2 -
          ((Ω ^ 2 * Δ ^ 2 + K ^ 2 : ℝ) : ℂ) = 0) ↔
      |Δ ^ 2 - 4 * Ω ^ 2| < 4 * |K| := by
  let C : ℝ := Ω ^ 2 + Δ ^ 2 / 4
  let R : ℝ := Real.sqrt (Ω ^ 2 * Δ ^ 2 + K ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = Ω ^ 2 * Δ ^ 2 + K ^ 2 := Real.sq_sqrt (by positivity)
  have hR_sq_c : (R : ℂ) ^ 2 = ((Ω ^ 2 * Δ ^ 2 + K ^ 2 : ℝ) : ℂ) := by exact_mod_cast hR_sq
  have hlt_iff : C - R < 0 ↔ |Δ ^ 2 - 4 * Ω ^ 2| < 4 * |K| := by
    have hC0 : 0 ≤ C := by dsimp only [C]; positivity
    have h1 : C - R < 0 ↔ C ^ 2 < R ^ 2 := by
      rw [sub_lt_zero]
      constructor <;> intro h <;> nlinarith
    have h2 : C ^ 2 < R ^ 2 ↔ |Δ ^ 2 - 4 * Ω ^ 2| ^ 2 < (4 * |K|) ^ 2 := by
      rw [hR_sq, sq_abs]
      have habsK : (4 * |K|) ^ 2 = 16 * K ^ 2 := by
        calc (4 * |K|) ^ 2 = 16 * |K| ^ 2 := by ring
          _ = 16 * K ^ 2 := by rw [sq_abs]
      rw [habsK]
      dsimp only [C]
      constructor <;> intro h <;> nlinarith
    have h3 : |Δ ^ 2 - 4 * Ω ^ 2| ^ 2 < (4 * |K|) ^ 2 ↔ |Δ ^ 2 - 4 * Ω ^ 2| < 4 * |K| := by
      have ha : 0 ≤ |Δ ^ 2 - 4 * Ω ^ 2| := abs_nonneg _
      have hb : 0 ≤ 4 * |K| := by positivity
      constructor <;> intro h <;> nlinarith
    exact h1.trans (h2.trans h3)
  rw [← hlt_iff]
  constructor
  · rintro ⟨ν, hν_im, hν_eq⟩
    rw [← hR_sq_c, sq_sub_sq, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero] at hν_eq
    have hbranch : ν ^ 2 = ((C - R : ℝ) : ℂ) ∨ ν ^ 2 = ((C + R : ℝ) : ℂ) := by
      push_cast
      rcases hν_eq with h1 | h2
      · left; linear_combination h1
      · right; linear_combination h2
    have hneg_im {x : ℝ} (hz : ν ^ 2 = (x : ℂ)) (hx : 0 ≤ x) : False := by
      have hre := congrArg Complex.re hz
      have him := congrArg Complex.im hz
      simp only [sq, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] at hre him
      have hre0 : ν.re = 0 := by
        have hmul : ν.re * ν.im = 0 := by linarith
        exact (mul_eq_zero.1 hmul).resolve_right hν_im.ne'
      rw [hre0] at hre
      nlinarith
    rcases hbranch with hminus | hplus
    · by_contra hle; rw [not_lt] at hle
      exact hneg_im hminus hle
    · exfalso
      exact hneg_im hplus (by dsimp only [C]; positivity)
  · intro hlt
    let a : ℝ := Real.sqrt (R - C)
    have ha_pos : 0 < a := Real.sqrt_pos.2 (by linarith)
    have ha_sq : a ^ 2 = R - C := Real.sq_sqrt (by linarith)
    refine ⟨Complex.I * (a : ℂ), by simp [ha_pos], ?_⟩
    have ha_sq_c : (a : ℂ) ^ 2 = ((R - C : ℝ) : ℂ) := by exact_mod_cast ha_sq
    have hν_sq : (Complex.I * (a : ℂ)) ^ 2 = ((C - R : ℝ) : ℂ) := by
      calc (Complex.I * (a : ℂ)) ^ 2 = Complex.I ^ 2 * (a : ℂ) ^ 2 := by ring
        _ = (-1) * ((R - C : ℝ) : ℂ) := by rw [Complex.I_sq, ha_sq_c]
        _ = ((C - R : ℝ) : ℂ) := by push_cast; ring
    rw [hν_sq, ← hR_sq_c]
    push_cast [C]
    ring

private lemma directDispersionDiag_undamped (ω₀ r s γ : ℝ) (hs : s ^ 2 = 1) (n : ℤ) (μ : ℂ) :
    directDispersionDiag ω₀ 0 r s γ n μ =
      (omegaR ω₀ 0 r : ℂ) ^ 2 -
        ((n : ℂ) * (γ : ℂ) - μ + (s : ℂ) * (ω₀ : ℂ) * (r : ℂ) / 2) ^ 2 := by
  have hpos : 0 ≤ 1 + (r ^ 2 - 0 ^ 2) / 4 := by linarith [sq_nonneg r]
  have hOm : (omegaR ω₀ 0 r : ℂ) ^ 2 = (ω₀ : ℂ) ^ 2 * (1 + (r : ℂ) ^ 2 / 4) := by
    exact_mod_cast (by simpa using omegaR_sq hpos (ω₀ := ω₀) (g := 0) (r := r))
  have hs_c : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  rw [directDispersionDiag_def, hOm]
  push_cast
  simp only [zero_add]
  linear_combination
    (s : ℂ) * (ω₀ : ℂ) * (r : ℂ) * ((n : ℂ) * (γ : ℂ) - μ) * Complex.I_sq +
      ((ω₀ : ℂ) ^ 2 * (r : ℂ) ^ 2 / 4) * hs_c

/-- **Exact intra-mode instability characterization (`g = 0`)**: for `s ∈ {1, -1}`,
`intraModeDispersionMatrix2 ω₀ 0 r s h γ φ` admits an unstable Floquet root `0 < μ.im` iff
`|γ² - 4 Ω₀²| < 2 * |h * cos(φ / 2)| * ω₀²`. -/
theorem exists_unstable_root_intraModeDispersionMatrix2_iff {ω₀ r s : ℝ} (hs : s = 1 ∨ s = -1)
    (h γ φ : ℝ) :
    (∃ μ : ℂ, 0 < μ.im ∧ (intraModeDispersionMatrix2 ω₀ 0 r s h γ φ μ).det = 0) ↔
      |γ ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| < 2 * |h * Real.cos (φ / 2)| * ω₀ ^ 2 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hdet (μ : ℂ) :
      (intraModeDispersionMatrix2 ω₀ 0 r s h γ φ μ).det =
        ((μ - (γ : ℂ) / 2 - (s : ℂ) * (ω₀ : ℂ) * (r : ℂ) / 2) ^ 2 -
          ((omegaR ω₀ 0 r ^ 2 + γ ^ 2 / 4 : ℝ) : ℂ)) ^ 2 -
        ((omegaR ω₀ 0 r ^ 2 * γ ^ 2 + (ω₀ ^ 2 * h * Real.cos (φ / 2) / 2) ^ 2 : ℝ) : ℂ) := by
    rw [det_intraModeDispersionMatrix2, directDispersionDiag_undamped ω₀ r s γ hs2 0 μ,
      directDispersionDiag_undamped ω₀ r s γ hs2 1 μ]
    push_cast
    ring
  have hshift :
      (∃ μ : ℂ, 0 < μ.im ∧ (intraModeDispersionMatrix2 ω₀ 0 r s h γ φ μ).det = 0) ↔
        (∃ ν : ℂ, 0 < ν.im ∧
          (ν ^ 2 - ((omegaR ω₀ 0 r ^ 2 + γ ^ 2 / 4 : ℝ) : ℂ)) ^ 2 -
            ((omegaR ω₀ 0 r ^ 2 * γ ^ 2 +
              (ω₀ ^ 2 * h * Real.cos (φ / 2) / 2) ^ 2 : ℝ) : ℂ) = 0) := by
    constructor
    · rintro ⟨μ, hμ, h0⟩
      refine ⟨μ - (γ : ℂ) / 2 - (s : ℂ) * (ω₀ : ℂ) * (r : ℂ) / 2, by simpa using hμ, ?_⟩
      simpa only [hdet μ] using h0
    · rintro ⟨ν, hν, h0⟩
      refine ⟨ν + (γ : ℂ) / 2 + (s : ℂ) * (ω₀ : ℂ) * (r : ℂ) / 2, by simpa using hν, ?_⟩
      rw [hdet]
      simpa [sub_eq_add_neg, add_assoc] using h0
  rw [hshift, biquadratic_unstable_root_iff]
  have hrhs :
      4 * |ω₀ ^ 2 * h * Real.cos (φ / 2) / 2| = 2 * |h * Real.cos (φ / 2)| * ω₀ ^ 2 := by
    simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_sq]
    ring
  rw [hrhs]

/-- **Exact cross-mode instability characterization (`g = 0`)**: for `s ∈ {1, -1}`,
`crossModeDispersionMatrix2 ω₀ 0 r s h γ φ` admits an unstable Floquet root `0 < μ.im` iff
`|(γ - s ω₀ r)² - 4 Ω₀²| < 2 * |h * sin(φ / 2)| * ω₀²`. -/
theorem exists_unstable_root_crossModeDispersionMatrix2_iff {ω₀ r s : ℝ} (hs : s = 1 ∨ s = -1)
    (h γ φ : ℝ) :
    (∃ μ : ℂ, 0 < μ.im ∧ (crossModeDispersionMatrix2 ω₀ 0 r s h γ φ μ).det = 0) ↔
      |(γ - s * ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| <
        2 * |h * Real.sin (φ / 2)| * ω₀ ^ 2 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hns2 : (-s) ^ 2 = 1 := by rw [neg_sq, hs2]
  have hdet (μ : ℂ) :
      (crossModeDispersionMatrix2 ω₀ 0 r s h γ φ μ).det =
        ((μ - (γ : ℂ) / 2) ^ 2 -
          ((omegaR ω₀ 0 r ^ 2 + (γ - s * ω₀ * r) ^ 2 / 4 : ℝ) : ℂ)) ^ 2 -
        ((omegaR ω₀ 0 r ^ 2 * (γ - s * ω₀ * r) ^ 2 +
          (ω₀ ^ 2 * h * Real.sin (φ / 2) / 2) ^ 2 : ℝ) : ℂ) := by
    rw [det_crossModeDispersionMatrix2, directDispersionDiag_undamped ω₀ r s γ hs2 0 μ,
      directDispersionDiag_undamped ω₀ r (-s) γ hns2 1 μ]
    push_cast
    ring
  have hshift :
      (∃ μ : ℂ, 0 < μ.im ∧ (crossModeDispersionMatrix2 ω₀ 0 r s h γ φ μ).det = 0) ↔
        (∃ ν : ℂ, 0 < ν.im ∧
          (ν ^ 2 - ((omegaR ω₀ 0 r ^ 2 + (γ - s * ω₀ * r) ^ 2 / 4 : ℝ) : ℂ)) ^ 2 -
            ((omegaR ω₀ 0 r ^ 2 * (γ - s * ω₀ * r) ^ 2 +
              (ω₀ ^ 2 * h * Real.sin (φ / 2) / 2) ^ 2 : ℝ) : ℂ) = 0) := by
    constructor
    · rintro ⟨μ, hμ, h0⟩
      refine ⟨μ - (γ : ℂ) / 2, by simpa using hμ, ?_⟩
      simpa only [hdet μ] using h0
    · rintro ⟨ν, hν, h0⟩
      refine ⟨ν + (γ : ℂ) / 2, by simpa using hν, ?_⟩
      rw [hdet, add_sub_cancel_right]
      exact h0
  rw [hshift, biquadratic_unstable_root_iff]
  have hrhs :
      4 * |ω₀ ^ 2 * h * Real.sin (φ / 2) / 2| = 2 * |h * Real.sin (φ / 2)| * ω₀ ^ 2 := by
    simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_sq]
    ring
  rw [hrhs]

/-- Central parametric resonance frequency pair `{-2 Ω_r, 2 Ω_r}` (`template.tex`, line 369). -/
@[expose, nolint defsWithUnderscore]
noncomputable def centralTongueFreqs (ω₀ g r : ℝ) : Set ℝ :=
  {-2 * omegaR ω₀ g r, 2 * omegaR ω₀ g r}

/-- Definitional formula for `centralTongueFreqs`. -/
theorem centralTongueFreqs_def (ω₀ g r : ℝ) :
    centralTongueFreqs ω₀ g r = {-2 * omegaR ω₀ g r, 2 * omegaR ω₀ g r} := rfl

/-- Cross-mode sideband resonance frequency pairs `{-2 Ω_r ± ω₀ r, 2 Ω_r ± ω₀ r}`
(`template.tex`, line 369). -/
@[expose, nolint defsWithUnderscore]
noncomputable def sidebandTongueFreqs (ω₀ g r : ℝ) : Set ℝ :=
  {-2 * omegaR ω₀ g r - ω₀ * r, -2 * omegaR ω₀ g r + ω₀ * r,
    2 * omegaR ω₀ g r - ω₀ * r, 2 * omegaR ω₀ g r + ω₀ * r}

/-- Definitional formula for `sidebandTongueFreqs`. -/
theorem sidebandTongueFreqs_def (ω₀ g r : ℝ) :
    sidebandTongueFreqs ω₀ g r =
      {-2 * omegaR ω₀ g r - ω₀ * r, -2 * omegaR ω₀ g r + ω₀ * r,
        2 * omegaR ω₀ g r - ω₀ * r, 2 * omegaR ω₀ g r + ω₀ * r} := rfl

/-- Candidate resonance tongue frequency set
`centralTongueFreqs ω₀ g r ∪ sidebandTongueFreqs ω₀ g r`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def candidateTongueFreqs (ω₀ g r : ℝ) : Set ℝ :=
  centralTongueFreqs ω₀ g r ∪ sidebandTongueFreqs ω₀ g r

/-- Definitional formula for `candidateTongueFreqs`. -/
theorem candidateTongueFreqs_def (ω₀ g r : ℝ) :
    candidateTongueFreqs ω₀ g r = centralTongueFreqs ω₀ g r ∪ sidebandTongueFreqs ω₀ g r := rfl

/-- Active parametric resonance tongue frequencies: the candidate frequencies `γ` at which the
coupled Floquet harmonic-balance dispersion matrices `intraModeDispersionMatrix2` or
`crossModeDispersionMatrix2` (derived from `coupled_harmonic_balance_recurrence`) admit an
unstable Floquet exponent `0 < μ.im`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def activeTongueFreqs (ω₀ h r φ : ℝ) : Set ℝ :=
  {γ ∈ candidateTongueFreqs ω₀ 0 r |
    (∃ s ∈ ({(1 : ℝ), -1} : Set ℝ),
      ∃ μ : ℂ, 0 < μ.im ∧ (intraModeDispersionMatrix2 ω₀ 0 r s h γ φ μ).det = 0) ∨
      (∃ s ∈ ({(1 : ℝ), -1} : Set ℝ),
        ∃ μ : ℂ, 0 < μ.im ∧ (crossModeDispersionMatrix2 ω₀ 0 r s h γ φ μ).det = 0)}

/-- Definitional formula for `activeTongueFreqs`. -/
theorem activeTongueFreqs_def (ω₀ h r φ : ℝ) :
    activeTongueFreqs ω₀ h r φ =
      {γ ∈ candidateTongueFreqs ω₀ 0 r |
        (∃ s ∈ ({(1 : ℝ), -1} : Set ℝ),
          ∃ μ : ℂ, 0 < μ.im ∧ (intraModeDispersionMatrix2 ω₀ 0 r s h γ φ μ).det = 0) ∨
          (∃ s ∈ ({(1 : ℝ), -1} : Set ℝ),
            ∃ μ : ℂ, 0 < μ.im ∧ (crossModeDispersionMatrix2 ω₀ 0 r s h γ φ μ).det = 0)} := rfl

private lemma central_sideband_separation_bound {ω₀ h r : ℝ} (hω : 0 < ω₀)
    (hsep : 2 * |h| < |r| * (2 * Real.sqrt (4 + r ^ 2) - |r|)) :
    2 * |h| * ω₀ ^ 2 ≤ |4 * omegaR ω₀ 0 r * ω₀ * r - ω₀ ^ 2 * r ^ 2| ∧
      2 * |h| * ω₀ ^ 2 ≤ |-(4 * omegaR ω₀ 0 r * ω₀ * r) + ω₀ ^ 2 * r ^ 2| := by
  have hOm : 2 * omegaR ω₀ 0 r = ω₀ * Real.sqrt (4 + r ^ 2) := by
    rw [omegaR_def]
    have h4 : 1 + (r ^ 2 - 0 ^ 2) / 4 = (4 + r ^ 2) / 4 := by ring
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, Real.sqrt_div (by positivity), hsqrt4]
    ring
  have hsqrt_gt : |r| < Real.sqrt (4 + r ^ 2) := by
    rw [← sq_abs r]
    have h2 : |r| < Real.sqrt (|r| ^ 2 + 4) := by
      rw [Real.lt_sqrt (abs_nonneg r)]
      linarith [sq_abs r]
    simpa [sq_abs, add_comm] using h2
  have hdiff_pos : 0 < 2 * Real.sqrt (4 + r ^ 2) - |r| := by linarith [abs_nonneg r]
  have hr_abs : |r| * (2 * Real.sqrt (4 + r ^ 2) - |r|) ≤
      2 * Real.sqrt (4 + r ^ 2) * |r| - r ^ 2 := by
    rw [← sq_abs r]; nlinarith [sq_abs r]
  have hgap1 : 2 * |h| * ω₀ ^ 2 ≤ 4 * omegaR ω₀ 0 r * ω₀ * |r| - ω₀ ^ 2 * r ^ 2 := by
    have h1 : 2 * |h| ≤ |r| * (2 * Real.sqrt (4 + r ^ 2) - |r|) := hsep.le
    have h2 : 2 * |h| * ω₀ ^ 2 ≤ (2 * Real.sqrt (4 + r ^ 2) * |r| - r ^ 2) * ω₀ ^ 2 :=
      mul_le_mul_of_nonneg_right (h1.trans hr_abs) (sq_nonneg ω₀)
    have h3 : (2 * Real.sqrt (4 + r ^ 2) * |r| - r ^ 2) * ω₀ ^ 2 =
        4 * omegaR ω₀ 0 r * ω₀ * |r| - ω₀ ^ 2 * r ^ 2 := by
      have : 4 * omegaR ω₀ 0 r = 2 * ω₀ * Real.sqrt (4 + r ^ 2) := by linarith
      rw [this]; ring
    linarith
  have hpos_diff : 0 ≤ 4 * omegaR ω₀ 0 r * ω₀ * |r| - ω₀ ^ 2 * r ^ 2 := by
    linarith [show (0 : ℝ) ≤ 2 * |h| * ω₀ ^ 2 by positivity]
  have hle_plus :
      4 * omegaR ω₀ 0 r * ω₀ * |r| - ω₀ ^ 2 * r ^ 2 ≤
        4 * omegaR ω₀ 0 r * ω₀ * |r| + ω₀ ^ 2 * r ^ 2 := by
    nlinarith [sq_nonneg ω₀, sq_nonneg r]
  have hOm0 : 0 ≤ omegaR ω₀ 0 r := omegaR_nonneg hω.le
  rcases abs_cases r with ⟨hr_eq, _⟩ | ⟨hr_eq, _⟩
  · have h1 : |4 * omegaR ω₀ 0 r * ω₀ * r - ω₀ ^ 2 * r ^ 2| =
        4 * omegaR ω₀ 0 r * ω₀ * |r| - ω₀ ^ 2 * r ^ 2 := by
      rw [show 4 * omegaR ω₀ 0 r * ω₀ * r - ω₀ ^ 2 * r ^ 2 =
          4 * omegaR ω₀ 0 r * ω₀ * |r| - ω₀ ^ 2 * r ^ 2 by rw [hr_eq],
        abs_of_nonneg hpos_diff]
    have h2 : |-(4 * omegaR ω₀ 0 r * ω₀ * r) + ω₀ ^ 2 * r ^ 2| =
        4 * omegaR ω₀ 0 r * ω₀ * |r| - ω₀ ^ 2 * r ^ 2 := by
      rw [show -(4 * omegaR ω₀ 0 r * ω₀ * r) + ω₀ ^ 2 * r ^ 2 =
          -(4 * omegaR ω₀ 0 r * ω₀ * |r| - ω₀ ^ 2 * r ^ 2) by rw [hr_eq]; ring,
        abs_neg, abs_of_nonneg hpos_diff]
    exact ⟨by linarith, by linarith⟩
  · have h1 : |4 * omegaR ω₀ 0 r * ω₀ * r - ω₀ ^ 2 * r ^ 2| =
        4 * omegaR ω₀ 0 r * ω₀ * |r| + ω₀ ^ 2 * r ^ 2 := by
      rw [show 4 * omegaR ω₀ 0 r * ω₀ * r - ω₀ ^ 2 * r ^ 2 =
          -(4 * omegaR ω₀ 0 r * ω₀ * |r| + ω₀ ^ 2 * r ^ 2) by rw [hr_eq]; ring,
        abs_neg, abs_of_nonneg (by positivity)]
    have h2 : |-(4 * omegaR ω₀ 0 r * ω₀ * r) + ω₀ ^ 2 * r ^ 2| =
        4 * omegaR ω₀ 0 r * ω₀ * |r| + ω₀ ^ 2 * r ^ 2 := by
      rw [show -(4 * omegaR ω₀ 0 r * ω₀ * r) + ω₀ ^ 2 * r ^ 2 =
          4 * omegaR ω₀ 0 r * ω₀ * |r| + ω₀ ^ 2 * r ^ 2 by rw [hr_eq]; ring,
        abs_of_nonneg (by positivity)]
    exact ⟨by linarith, by linarith⟩

/-- **Three-Regime Tongue Selection Theorem** (`template.tex`, line 369, Fig. 5):
in the weakly driven regime `0 < ω₀`, `r ≠ 0`, `h ≠ 0`, `2 |h| < |r| (2 √(4 + r²) - |r|)`
where the central and sideband Arnold tongues do not overlap:
1. At `φ = 0`: `activeTongueFreqs ω₀ h r 0 = centralTongueFreqs ω₀ 0 r`, and on
   `candidateTongueFreqs ω₀ 0 r` the full 4×4 Floquet matrix `coupledModeDispersionMatrix4` has an
   unstable root `0 < μ.im` iff `γ ∈ centralTongueFreqs ω₀ 0 r` (one central pair `± 2 Ω₀`).
2. At `φ = π`: `activeTongueFreqs ω₀ h r Real.pi = sidebandTongueFreqs ω₀ 0 r`, and on
   `candidateTongueFreqs ω₀ 0 r` `coupledModeDispersionMatrix4` has an unstable root `0 < μ.im`
   iff `γ ∈ sidebandTongueFreqs ω₀ 0 r` (two sideband pairs `± 2 Ω₀ ± ω₀ r`).
3. At `φ = π / 2`: `activeTongueFreqs ω₀ h r (Real.pi / 2) = candidateTongueFreqs ω₀ 0 r`
   (all three resonance pairs `± 2 Ω₀` and `± 2 Ω₀ ± ω₀ r` are Floquet-unstable). -/
theorem three_regime_tongue_selection {ω₀ h r : ℝ} (hω : 0 < ω₀) (hh : h ≠ 0)
    (hsep : 2 * |h| < |r| * (2 * Real.sqrt (4 + r ^ 2) - |r|)) :
    (activeTongueFreqs ω₀ h r 0 = centralTongueFreqs ω₀ 0 r ∧
        ∀ γ ∈ candidateTongueFreqs ω₀ 0 r,
          (∃ μ : ℂ, 0 < μ.im ∧ (coupledModeDispersionMatrix4 ω₀ 0 r h γ 0 μ).det = 0) ↔
            γ ∈ centralTongueFreqs ω₀ 0 r) ∧
      (activeTongueFreqs ω₀ h r Real.pi = sidebandTongueFreqs ω₀ 0 r ∧
        ∀ γ ∈ candidateTongueFreqs ω₀ 0 r,
          (∃ μ : ℂ, 0 < μ.im ∧ (coupledModeDispersionMatrix4 ω₀ 0 r h γ Real.pi μ).det = 0) ↔
            γ ∈ sidebandTongueFreqs ω₀ 0 r) ∧
      activeTongueFreqs ω₀ h r (Real.pi / 2) =
        centralTongueFreqs ω₀ 0 r ∪ sidebandTongueFreqs ω₀ 0 r := by
  obtain ⟨hgap_pos, hgap_neg⟩ := central_sideband_separation_bound hω hsep
  have hOm_neg : omegaR ω₀ 0 (-r) = omegaR ω₀ 0 r := by rw [omegaR_def, omegaR_def, neg_sq]
  have hsep_neg : 2 * |h| < |-r| * (2 * Real.sqrt (4 + (-r) ^ 2) - |-r|) := by
    simpa only [abs_neg, neg_sq] using hsep
  have hgap_neg' := central_sideband_separation_bound (hω := hω) (r := -r) hsep_neg
  have hintra_iff (γ φ : ℝ) :
      (∃ s ∈ ({(1 : ℝ), -1} : Set ℝ),
          ∃ μ : ℂ, 0 < μ.im ∧ (intraModeDispersionMatrix2 ω₀ 0 r s h γ φ μ).det = 0) ↔
        |γ ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| < 2 * |h * Real.cos (φ / 2)| * ω₀ ^ 2 := by
    constructor
    · rintro ⟨s, hs, μ, hμ, hdet⟩
      exact (exists_unstable_root_intraModeDispersionMatrix2_iff hs h γ φ).1 ⟨μ, hμ, hdet⟩
    · intro hlt
      exact ⟨1, Or.inl rfl,
        (exists_unstable_root_intraModeDispersionMatrix2_iff (Or.inl rfl) h γ φ).2 hlt⟩
  have hcross_iff (γ φ : ℝ) :
      (∃ s ∈ ({(1 : ℝ), -1} : Set ℝ),
          ∃ μ : ℂ, 0 < μ.im ∧ (crossModeDispersionMatrix2 ω₀ 0 r s h γ φ μ).det = 0) ↔
        |(γ - ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| < 2 * |h * Real.sin (φ / 2)| * ω₀ ^ 2 ∨
          |(γ + ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| < 2 * |h * Real.sin (φ / 2)| * ω₀ ^ 2 := by
    constructor
    · rintro ⟨s, hs, μ, hμ, hdet⟩
      have hlt := (exists_unstable_root_crossModeDispersionMatrix2_iff hs h γ φ).1 ⟨μ, hμ, hdet⟩
      rcases hs with rfl | rfl
      · left; simpa [one_mul] using hlt
      · right; simpa [sub_neg_eq_add, neg_mul, one_mul] using hlt
    · rintro (hlt | hlt)
      · refine ⟨1, Or.inl rfl,
          (exists_unstable_root_crossModeDispersionMatrix2_iff (Or.inl rfl) h γ φ).2 ?_⟩
        simpa [one_mul] using hlt
      · refine ⟨-1, Or.inr rfl,
          (exists_unstable_root_crossModeDispersionMatrix2_iff (Or.inr rfl) h γ φ).2 ?_⟩
        simpa [sub_neg_eq_add, neg_mul, one_mul] using hlt
  have hcentral_intra {γ φ : ℝ} (hγ : γ ∈ centralTongueFreqs ω₀ 0 r)
      (hcos : Real.cos (φ / 2) ≠ 0) :
      |γ ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| < 2 * |h * Real.cos (φ / 2)| * ω₀ ^ 2 := by
    have hzero : γ ^ 2 - 4 * omegaR ω₀ 0 r ^ 2 = 0 := by
      rcases hγ with rfl | rfl <;> ring
    rw [hzero, abs_zero]
    have hhc : 0 < |h * Real.cos (φ / 2)| := abs_pos.mpr (mul_ne_zero hh hcos)
    positivity
  have hcentral_no_cross {γ φ : ℝ} (hγ : γ ∈ centralTongueFreqs ω₀ 0 r) :
      ¬ (|(γ - ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| < 2 * |h * Real.sin (φ / 2)| * ω₀ ^ 2 ∨
        |(γ + ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| < 2 * |h * Real.sin (φ / 2)| * ω₀ ^ 2) := by
    have hle_rhs : 2 * |h * Real.sin (φ / 2)| * ω₀ ^ 2 ≤ 2 * |h| * ω₀ ^ 2 := by
      rw [abs_mul]
      have hsin1 : |Real.sin (φ / 2)| ≤ 1 := Real.abs_sin_le_one (φ / 2)
      calc 2 * (|h| * |Real.sin (φ / 2)|) * ω₀ ^ 2
          ≤ 2 * (|h| * 1) * ω₀ ^ 2 := by gcongr
        _ = 2 * |h| * ω₀ ^ 2 := by ring
    intro hdisj
    rcases hγ with rfl | rfl <;> rcases hdisj with hlt | hlt
    · have hlow :
          2 * |h| * ω₀ ^ 2 ≤ |(-2 * omegaR ω₀ 0 r - ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| := by
        have h1 := hgap_neg'.2
        rw [hOm_neg] at h1
        convert h1 using 2; ring
      linarith
    · have hid : (-2 * omegaR ω₀ 0 r + ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2 =
          -(4 * omegaR ω₀ 0 r * ω₀ * r - ω₀ ^ 2 * r ^ 2) := by ring
      rw [hid, abs_neg] at hlt
      linarith
    · have hid : (2 * omegaR ω₀ 0 r - ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2 =
          -(4 * omegaR ω₀ 0 r * ω₀ * r) + ω₀ ^ 2 * r ^ 2 := by ring
      rw [hid] at hlt
      linarith
    · have hlow :
          2 * |h| * ω₀ ^ 2 ≤ |(2 * omegaR ω₀ 0 r + ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| := by
        have h1 := hgap_neg'.2
        rw [hOm_neg] at h1
        convert h1 using 2; ring
      linarith
  have hside_cross {γ φ : ℝ} (hγ : γ ∈ sidebandTongueFreqs ω₀ 0 r)
      (hsin : Real.sin (φ / 2) ≠ 0) :
      |(γ - ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| < 2 * |h * Real.sin (φ / 2)| * ω₀ ^ 2 ∨
        |(γ + ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| < 2 * |h * Real.sin (φ / 2)| * ω₀ ^ 2 := by
    have hhs : 0 < 2 * |h * Real.sin (φ / 2)| * ω₀ ^ 2 := by
      have : 0 < |h * Real.sin (φ / 2)| := abs_pos.mpr (mul_ne_zero hh hsin)
      positivity
    rcases hγ with rfl | rfl | rfl | rfl
    · right
      rw [show (-2 * omegaR ω₀ 0 r - ω₀ * r + ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2 = 0 by ring,
        abs_zero]
      exact hhs
    · left
      rw [show (-2 * omegaR ω₀ 0 r + ω₀ * r - ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2 = 0 by ring,
        abs_zero]
      exact hhs
    · right
      rw [show (2 * omegaR ω₀ 0 r - ω₀ * r + ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2 = 0 by ring,
        abs_zero]
      exact hhs
    · left
      rw [show (2 * omegaR ω₀ 0 r + ω₀ * r - ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2 = 0 by ring,
        abs_zero]
      exact hhs
  have hside_no_intra {γ φ : ℝ} (hγ : γ ∈ sidebandTongueFreqs ω₀ 0 r) :
      ¬ |γ ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| < 2 * |h * Real.cos (φ / 2)| * ω₀ ^ 2 := by
    have hle_rhs : 2 * |h * Real.cos (φ / 2)| * ω₀ ^ 2 ≤ 2 * |h| * ω₀ ^ 2 := by
      rw [abs_mul]
      have hcos1 : |Real.cos (φ / 2)| ≤ 1 := Real.abs_cos_le_one (φ / 2)
      calc 2 * (|h| * |Real.cos (φ / 2)|) * ω₀ ^ 2
          ≤ 2 * (|h| * 1) * ω₀ ^ 2 := by gcongr
        _ = 2 * |h| * ω₀ ^ 2 := by ring
    intro hlt
    rcases hγ with rfl | rfl | rfl | rfl
    · have hlow : 2 * |h| * ω₀ ^ 2 ≤
          |(-2 * omegaR ω₀ 0 r - ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| := by
        have h1 := hgap_neg'.2
        rw [hOm_neg] at h1
        convert h1 using 2; ring
      linarith
    · rw [show (-2 * omegaR ω₀ 0 r + ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2 =
          -(4 * omegaR ω₀ 0 r * ω₀ * r - ω₀ ^ 2 * r ^ 2) by ring, abs_neg] at hlt
      linarith
    · rw [show (2 * omegaR ω₀ 0 r - ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2 =
          -(4 * omegaR ω₀ 0 r * ω₀ * r) + ω₀ ^ 2 * r ^ 2 by ring] at hlt
      linarith
    · have hlow : 2 * |h| * ω₀ ^ 2 ≤
          |(2 * omegaR ω₀ 0 r + ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| := by
        have h1 := hgap_neg'.2
        rw [hOm_neg] at h1
        convert h1 using 2; ring
      linarith
  have hsqrt : Real.sqrt 2 / 2 ≠ 0 := div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) two_ne_zero
  have hcos_half_pi : Real.cos ((Real.pi / 2) / 2) ≠ 0 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]; exact hsqrt
  have hsin_half_pi : Real.sin ((Real.pi / 2) / 2) ≠ 0 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]; exact hsqrt
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · ext γ
    simp only [activeTongueFreqs_def, Set.mem_ofPred_eq, hintra_iff, hcross_iff, zero_div,
      Real.cos_zero, mul_one, Real.sin_zero, mul_zero, abs_zero, zero_mul]
    constructor
    · rintro ⟨hmem, hintra | hcross⟩
      · rcases hmem with hcent | hside
        · exact hcent
        · exfalso
          exact hside_no_intra (φ := 0) hside (by simpa [zero_div, Real.cos_zero] using hintra)
      · exfalso
        rcases hcross with hlt | hlt
        · linarith [abs_nonneg ((γ - ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2)]
        · linarith [abs_nonneg ((γ + ω₀ * r) ^ 2 - 4 * omegaR ω₀ 0 r ^ 2)]
    · intro hcent
      refine ⟨Or.inl hcent, Or.inl ?_⟩
      simpa [zero_div, Real.cos_zero] using hcentral_intra (φ := 0) hcent (by simp)
  · intro γ hmem
    simp only [det_coupledModeDispersionMatrix4_phase_zero, mul_eq_zero]
    constructor
    · rintro ⟨μ, hμ, h0 | h0⟩
      · have hlt := (exists_unstable_root_intraModeDispersionMatrix2_iff (Or.inl rfl) h γ 0).1
          ⟨μ, hμ, h0⟩
        rcases hmem with hcent | hside
        · exact hcent
        · exfalso; exact hside_no_intra hside hlt
      · have hlt := (exists_unstable_root_intraModeDispersionMatrix2_iff (Or.inr rfl) h γ 0).1
          ⟨μ, hμ, h0⟩
        rcases hmem with hcent | hside
        · exact hcent
        · exfalso; exact hside_no_intra hside hlt
    · intro hcent
      have hlt : |γ ^ 2 - 4 * omegaR ω₀ 0 r ^ 2| < 2 * |h * Real.cos (0 / 2)| * ω₀ ^ 2 :=
        hcentral_intra hcent (by simp)
      obtain ⟨μ, hμ, h0⟩ :=
        (exists_unstable_root_intraModeDispersionMatrix2_iff (Or.inl rfl) h γ 0).2 hlt
      exact ⟨μ, hμ, Or.inl h0⟩
  · ext γ
    simp only [activeTongueFreqs_def, Set.mem_ofPred_eq, hintra_iff, hcross_iff,
      Real.cos_pi_div_two, mul_zero, abs_zero, zero_mul, Real.sin_pi_div_two, mul_one]
    constructor
    · rintro ⟨hmem, hintra | hcross⟩
      · exfalso; linarith [abs_nonneg (γ ^ 2 - 4 * omegaR ω₀ 0 r ^ 2)]
      · rcases hmem with hcent | hside
        · exfalso
          exact hcentral_no_cross (φ := Real.pi) hcent
            (by simpa [Real.sin_pi_div_two] using hcross)
        · exact hside
    · intro hside
      refine ⟨Or.inr hside, Or.inr ?_⟩
      simpa [Real.sin_pi_div_two] using hside_cross (φ := Real.pi) hside (by simp)
  · intro γ hmem
    simp only [det_coupledModeDispersionMatrix4_phase_pi, mul_eq_zero]
    constructor
    · rintro ⟨μ, hμ, h0 | h0⟩
      · have hlt := (exists_unstable_root_crossModeDispersionMatrix2_iff (Or.inl rfl)
          h γ Real.pi).1 ⟨μ, hμ, h0⟩
        rcases hmem with hcent | hside
        · exfalso
          exact hcentral_no_cross (φ := Real.pi) hcent (Or.inl (by simpa [one_mul] using hlt))
        · exact hside
      · have hlt := (exists_unstable_root_crossModeDispersionMatrix2_iff (Or.inr rfl)
          h γ Real.pi).1 ⟨μ, hμ, h0⟩
        rcases hmem with hcent | hside
        · exfalso
          exact hcentral_no_cross (φ := Real.pi) hcent
            (Or.inr (by simpa [sub_neg_eq_add, neg_mul, one_mul] using hlt))
        · exact hside
    · intro hside
      rcases hside_cross (φ := Real.pi) hside (by simp) with hlt | hlt
      · obtain ⟨μ, hμ, h0⟩ :=
          (exists_unstable_root_crossModeDispersionMatrix2_iff (Or.inl rfl) h γ Real.pi).2
            (by simpa [one_mul] using hlt)
        exact ⟨μ, hμ, Or.inl h0⟩
      · obtain ⟨μ, hμ, h0⟩ :=
          (exists_unstable_root_crossModeDispersionMatrix2_iff (Or.inr rfl) h γ Real.pi).2
            (by simpa [sub_neg_eq_add, neg_mul, one_mul] using hlt)
        exact ⟨μ, hμ, Or.inr h0⟩
  · ext γ
    simp only [activeTongueFreqs_def, candidateTongueFreqs_def, Set.mem_ofPred_eq,
      hintra_iff, hcross_iff, Set.mem_union]
    constructor
    · rintro ⟨hmem, _⟩; exact hmem
    · rintro (hcent | hside)
      · exact ⟨Or.inl hcent, Or.inl (hcentral_intra hcent hcos_half_pi)⟩
      · exact ⟨Or.inr hside, Or.inr (hside_cross hside hsin_half_pi)⟩

/-- **Distinctness of all six tongue frequencies in the underdamped regime**: when `0 < ω₀`,
`r ≠ 0`, and `|g| < 2`, the three positive tongue frequencies `2 Ω_r - ω₀ r`, `2 Ω_r`, and
`2 Ω_r + ω₀ r` are strictly positive and pairwise distinct, so the full `φ = π / 2` resonance
set `centralTongueFreqs ω₀ g r ∪ sidebandTongueFreqs ω₀ g r` consists of six distinct
frequencies. -/
theorem six_tongue_freqs_pairwise_distinct {ω₀ g r : ℝ}
    (hω : 0 < ω₀) (hr : r ≠ 0) (hg : |g| < 2) :
    let f₁ := -2 * omegaR ω₀ g r - ω₀ * r
    let f₂ := -2 * omegaR ω₀ g r
    let f₃ := -2 * omegaR ω₀ g r + ω₀ * r
    let f₄ := 2 * omegaR ω₀ g r - ω₀ * r
    let f₅ := 2 * omegaR ω₀ g r
    let f₆ := 2 * omegaR ω₀ g r + ω₀ * r
    f₁ < 0 ∧ f₂ < 0 ∧ f₃ < 0 ∧ 0 < f₄ ∧ 0 < f₅ ∧ 0 < f₆ ∧
      f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃ ∧ f₄ ≠ f₅ ∧ f₄ ≠ f₆ ∧ f₅ ≠ f₆ := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := resonance_freq_pos_of_abs_lt_two hω hg
  obtain ⟨hd₁, hd₂, hd₃⟩ := resonance_freq_distinct (g := g) hω.ne' hr
  refine ⟨by linarith, by linarith, by linarith, hp₁, hp₂, hp₃,
    fun h ↦ hd₂ (by linarith), fun h ↦ hd₃ (by linarith), fun h ↦ hd₁ (by linarith),
    hd₁, hd₃, hd₂⟩

end Papers.arxiv_2110_12021
