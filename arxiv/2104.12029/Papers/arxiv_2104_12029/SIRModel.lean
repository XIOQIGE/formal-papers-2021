module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William G. Faris, "The SIR model of an
   epidemic", arXiv:2104.12029, https://arxiv.org/abs/2104.12029. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.ODE.GlobalSolution
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.IntermediateValue

/-!
# The SIR Model of an Epidemic: Equations, Invariants, and Global Existence

This module formalizes the mathematical foundation of the classical SIR epidemic model following
Sections 1–3 of William G. Faris, *"The SIR model of an epidemic"* (`arXiv:2104.12029v1`).

In a closed population partitioned into susceptible proportion `S`, infected proportion `I`, and
removed proportion `R`, the dynamics are governed by the transmission rate `b > 0` and removal
rate `a > 0`. Rescaling time by `τ = a * t` reduces the system to a single dimensionless
parameter, the basic reproduction number `r₀ = b / a`.

## Main declarations

* `basicReproNumber` and `effectiveReproNumber`: the basic reproduction number `b / a` and
  effective reproduction number `r₀ * S`.
* `IsSIRSolution` and `IsRescaledSIRSolution`: differential equation predicates on `[0, ∞)` in
  physical time `t` and rescaled time `τ = a * t`, together with
  `isSIRSolution_iff_isRescaledSIRSolution`.
* `IsRescaledSIRSolution.sum_eq_one`, `IsSIRSolution.sum_eq_one`,
  `isRescaledSIRSolution_of_s_r`, `isRescaledSIRSolution_of_s_i`, and
  `isRescaledSIRSolution_of_i_r`: total-population conservation `S + I + R = 1` and reduction of
  the three-equation system to two equations.
* `IsRescaledSIRSolution.s_mul_exp_eq`, `IsRescaledSIRSolution.s_eq_exp`,
  `IsRescaledSIRSolution.r_eq_log`, `IsRescaledSIRSolution.i_eq_of_r`, and
  `IsRescaledSIRSolution.i_eq_of_s` (and their physical-time counterparts): exact exponential and
  logarithmic first integrals, positivity, and strict monotonicity on `[0, ∞)`.
* `timeOfRemoved` and `timeOfSusceptible`, with `IsSIRSolution.timeOfRemoved_eq` and
  `IsSIRSolution.timeOfSusceptible_eq`: explicit integral formulas expressing physical time `t`
  in terms of `R t` and `S t`.
* `sirRescaledR`, `sirRescaledS`, `sirRescaledI`, `sirR`, `sirS`, `sirI`,
  `isRescaledSIRSolution_sirRescaled`, `isSIRSolution_sir`, `eqOn_Ici_of_isRescaledSIRSolution`,
  `eqOn_Ici_of_isSIRSolution`, and `existsUnique_sirSolution_on_Ici`: global existence and
  uniqueness on `[0, ∞)`.

## Source correspondence

* Section 1: `basicReproNumber`, `effectiveReproNumber`, and positivity lemmas.
* Section 2: `IsSIRSolution`, `IsRescaledSIRSolution`,
  `isSIRSolution_iff_isRescaledSIRSolution`, conservation laws, and two-equation reductions
  (`isRescaledSIRSolution_of_s_r`, `isRescaledSIRSolution_of_s_i`,
  `isRescaledSIRSolution_of_i_r`).
* Section 3: first integrals, monotonicity on `[0, ∞)`, `timeOfRemoved`, `timeOfSusceptible`,
  and global existence and uniqueness on `[0, ∞)`.
-/

public section

namespace Papers.arxiv_2104_12029

open Filter MeasureTheory Set Topology
open scoped NNReal

/-! ### Reproduction numbers -/

/-- The basic reproduction number `r₀ = b / a`, measuring new infections per removal at the
start of an epidemic with transmission rate `b` and removal rate `a`. -/
@[expose] noncomputable def basicReproNumber (b a : ℝ) : ℝ := b / a

/-- Unfolding lemma for `basicReproNumber`. -/
@[simp, grind =]
theorem basicReproNumber_def (b a : ℝ) : basicReproNumber b a = b / a := rfl

/-- The basic reproduction number is positive when `b > 0` and `a > 0`. -/
theorem basicReproNumber_pos {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    0 < basicReproNumber b a := by
  rw [basicReproNumber_def]
  exact div_pos hb ha

/-- The effective reproduction number `r₀ * S`, measuring new infections per removal when the
susceptible proportion is `S`. -/
@[expose] def effectiveReproNumber (r₀ S : ℝ) : ℝ := r₀ * S

/-- Unfolding lemma for `effectiveReproNumber`. -/
@[simp, grind =]
theorem effectiveReproNumber_def (r₀ S : ℝ) : effectiveReproNumber r₀ S = r₀ * S := rfl

/-- The effective reproduction number is positive when `r₀ > 0` and `S > 0`. -/
theorem effectiveReproNumber_pos {r₀ S : ℝ} (hr₀ : 0 < r₀) (hS : 0 < S) :
    0 < effectiveReproNumber r₀ S := by
  rw [effectiveReproNumber_def]
  exact mul_pos hr₀ hS

/-! ### Solution predicates and time rescaling -/

/-- Predicate stating that `(S, I, R)` solves the physical-time SIR differential equations on
`[0, ∞)` with transmission rate `b`, removal rate `a`, and initial values `S 0 = S₀`, `I 0 = I₀`,
and `R 0 = 0`. -/
@[expose] def IsSIRSolution (b a S₀ I₀ : ℝ) (S I R : ℝ → ℝ) : Prop :=
  S 0 = S₀ ∧ I 0 = I₀ ∧ R 0 = 0 ∧
    (∀ t ≥ 0, HasDerivAt S (-b * S t * I t) t) ∧
    (∀ t ≥ 0, HasDerivAt I (b * S t * I t - a * I t) t) ∧
    (∀ t ≥ 0, HasDerivAt R (a * I t) t)

/-- Characterization of `IsSIRSolution` in terms of initial conditions and derivatives. -/
theorem isSIRSolution_iff {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ} :
    IsSIRSolution b a S₀ I₀ S I R ↔
      S 0 = S₀ ∧ I 0 = I₀ ∧ R 0 = 0 ∧
        (∀ t ≥ 0, HasDerivAt S (-b * S t * I t) t) ∧
        (∀ t ≥ 0, HasDerivAt I (b * S t * I t - a * I t) t) ∧
        (∀ t ≥ 0, HasDerivAt R (a * I t) t) :=
  Iff.rfl

/-- Initial susceptible proportion `S 0 = S₀` for an SIR solution. -/
theorem IsSIRSolution.s_zero {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) : S 0 = S₀ :=
  h.1

/-- Initial infected proportion `I 0 = I₀` for an SIR solution. -/
theorem IsSIRSolution.i_zero {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) : I 0 = I₀ :=
  h.2.1

/-- Initial removed proportion `R 0 = 0` for an SIR solution. -/
theorem IsSIRSolution.r_zero {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) : R 0 = 0 :=
  h.2.2.1

/-- Derivative of `S` along an SIR solution for `t ≥ 0`. -/
theorem IsSIRSolution.hasDerivAt_s {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt S (-b * S t * I t) t :=
  h.2.2.2.1 t ht

/-- Derivative of `I` along an SIR solution for `t ≥ 0`. -/
theorem IsSIRSolution.hasDerivAt_i {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt I (b * S t * I t - a * I t) t :=
  h.2.2.2.2.1 t ht

/-- Derivative of `R` along an SIR solution for `t ≥ 0`. -/
theorem IsSIRSolution.hasDerivAt_r {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt R (a * I t) t :=
  h.2.2.2.2.2 t ht

/-- Continuity of `S` on `[0, ∞)` along an SIR solution. -/
theorem IsSIRSolution.continuousOn_s {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) : ContinuousOn S (Set.Ici 0) :=
  fun _ ht ↦ (h.hasDerivAt_s ht).continuousAt.continuousWithinAt

/-- Continuity of `I` on `[0, ∞)` along an SIR solution. -/
theorem IsSIRSolution.continuousOn_i {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) : ContinuousOn I (Set.Ici 0) :=
  fun _ ht ↦ (h.hasDerivAt_i ht).continuousAt.continuousWithinAt

/-- Continuity of `R` on `[0, ∞)` along an SIR solution. -/
theorem IsSIRSolution.continuousOn_r {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) : ContinuousOn R (Set.Ici 0) :=
  fun _ ht ↦ (h.hasDerivAt_r ht).continuousAt.continuousWithinAt

/-- Predicate stating that `(S, I, R)` solves the rescaled-time SIR differential equations on
`[0, ∞)` with basic reproduction number `r₀` and initial values `S 0 = S₀`, `I 0 = I₀`, and
`R 0 = 0`. -/
@[expose] def IsRescaledSIRSolution (r₀ S₀ I₀ : ℝ) (S I R : ℝ → ℝ) : Prop :=
  S 0 = S₀ ∧ I 0 = I₀ ∧ R 0 = 0 ∧
    (∀ τ ≥ 0, HasDerivAt S (-r₀ * S τ * I τ) τ) ∧
    (∀ τ ≥ 0, HasDerivAt I ((r₀ * S τ - 1) * I τ) τ) ∧
    (∀ τ ≥ 0, HasDerivAt R (I τ) τ)

/-- Characterization of `IsRescaledSIRSolution` in terms of initial conditions and derivatives. -/
theorem isRescaledSIRSolution_iff {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ} :
    IsRescaledSIRSolution r₀ S₀ I₀ S I R ↔
      S 0 = S₀ ∧ I 0 = I₀ ∧ R 0 = 0 ∧
        (∀ τ ≥ 0, HasDerivAt S (-r₀ * S τ * I τ) τ) ∧
        (∀ τ ≥ 0, HasDerivAt I ((r₀ * S τ - 1) * I τ) τ) ∧
        (∀ τ ≥ 0, HasDerivAt R (I τ) τ) :=
  Iff.rfl

/-- Initial susceptible proportion `S 0 = S₀` for a rescaled SIR solution. -/
theorem IsRescaledSIRSolution.s_zero {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) : S 0 = S₀ :=
  h.1

/-- Initial infected proportion `I 0 = I₀` for a rescaled SIR solution. -/
theorem IsRescaledSIRSolution.i_zero {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) : I 0 = I₀ :=
  h.2.1

/-- Initial removed proportion `R 0 = 0` for a rescaled SIR solution. -/
theorem IsRescaledSIRSolution.r_zero {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) : R 0 = 0 :=
  h.2.2.1

/-- Derivative of `S` along a rescaled SIR solution for `τ ≥ 0`. -/
theorem IsRescaledSIRSolution.hasDerivAt_s {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt S (-r₀ * S τ * I τ) τ :=
  h.2.2.2.1 τ hτ

/-- Derivative of `I` along a rescaled SIR solution for `τ ≥ 0`. -/
theorem IsRescaledSIRSolution.hasDerivAt_i {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt I ((r₀ * S τ - 1) * I τ) τ :=
  h.2.2.2.2.1 τ hτ

/-- Derivative of `R` along a rescaled SIR solution for `τ ≥ 0`. -/
theorem IsRescaledSIRSolution.hasDerivAt_r {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt R (I τ) τ :=
  h.2.2.2.2.2 τ hτ

/-- Continuity of `S` on `[0, ∞)` along a rescaled SIR solution. -/
theorem IsRescaledSIRSolution.continuousOn_s {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) : ContinuousOn S (Set.Ici 0) :=
  fun _ hτ ↦ (h.hasDerivAt_s hτ).continuousAt.continuousWithinAt

/-- Continuity of `I` on `[0, ∞)` along a rescaled SIR solution. -/
theorem IsRescaledSIRSolution.continuousOn_i {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) : ContinuousOn I (Set.Ici 0) :=
  fun _ hτ ↦ (h.hasDerivAt_i hτ).continuousAt.continuousWithinAt

/-- Continuity of `R` on `[0, ∞)` along a rescaled SIR solution. -/
theorem IsRescaledSIRSolution.continuousOn_r {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) : ContinuousOn R (Set.Ici 0) :=
  fun _ hτ ↦ (h.hasDerivAt_r hτ).continuousAt.continuousWithinAt

/-- Equivalence between physical-time SIR solutions and rescaled-time (`τ = a * t`) SIR
solutions when `a > 0`. -/
theorem isSIRSolution_iff_isRescaledSIRSolution {b a S₀ I₀ : ℝ} (ha : 0 < a)
    {S I R : ℝ → ℝ} :
    IsSIRSolution b a S₀ I₀ S I R ↔
      IsRescaledSIRSolution (b / a) S₀ I₀
        (fun τ ↦ S (τ / a)) (fun τ ↦ I (τ / a)) (fun τ ↦ R (τ / a)) := by
  constructor
  · intro h
    refine ⟨by simpa using h.s_zero, by simpa using h.i_zero, by simpa using h.r_zero,
      fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · have ht : 0 ≤ τ / a := div_nonneg hτ ha.le
      have hc := (h.hasDerivAt_s ht).comp τ ((hasDerivAt_id τ).div_const a)
      refine hc.congr_deriv ?_
      ring
    · have ht : 0 ≤ τ / a := div_nonneg hτ ha.le
      have hc := (h.hasDerivAt_i ht).comp τ ((hasDerivAt_id τ).div_const a)
      refine hc.congr_deriv ?_
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp
    · have ht : 0 ≤ τ / a := div_nonneg hτ ha.le
      have hc := (h.hasDerivAt_r ht).comp τ ((hasDerivAt_id τ).div_const a)
      refine hc.congr_deriv ?_
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp
  · intro h
    have hS0 : S 0 = S₀ := by simpa using h.s_zero
    have hI0 : I 0 = I₀ := by simpa using h.i_zero
    have hR0 : R 0 = 0 := by simpa using h.r_zero
    refine ⟨hS0, hI0, hR0, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hτ : 0 ≤ a * t := mul_nonneg ha.le ht
      have hc := (h.hasDerivAt_s hτ).comp t ((hasDerivAt_id t).const_mul a)
      have hc' : HasDerivAt S (-(b / a) * S (a * t / a) * I (a * t / a) * (a * 1)) t :=
        hc.congr_of_eventuallyEq (.of_forall fun x ↦ by simp [mul_div_cancel_left₀ x ha.ne'])
      refine hc'.congr_deriv ?_
      rw [mul_div_cancel_left₀ t ha.ne']
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp
    · have hτ : 0 ≤ a * t := mul_nonneg ha.le ht
      have hc := (h.hasDerivAt_i hτ).comp t ((hasDerivAt_id t).const_mul a)
      have hc' : HasDerivAt I
          (((b / a) * S (a * t / a) - 1) * I (a * t / a) * (a * 1)) t :=
        hc.congr_of_eventuallyEq (.of_forall fun x ↦ by simp [mul_div_cancel_left₀ x ha.ne'])
      refine hc'.congr_deriv ?_
      rw [mul_div_cancel_left₀ t ha.ne']
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp
    · have hτ : 0 ≤ a * t := mul_nonneg ha.le ht
      have hc := (h.hasDerivAt_r hτ).comp t ((hasDerivAt_id t).const_mul a)
      have hc' : HasDerivAt R (I (a * t / a) * (a * 1)) t :=
        hc.congr_of_eventuallyEq (.of_forall fun x ↦ by simp [mul_div_cancel_left₀ x ha.ne'])
      refine hc'.congr_deriv ?_
      rw [mul_div_cancel_left₀ t ha.ne']
      ring

/-- Rescaled-time SIR solution induced by a physical-time SIR solution when `a > 0`. -/
theorem IsSIRSolution.rescaled {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (ha : 0 < a) :
    IsRescaledSIRSolution (b / a) S₀ I₀
      (fun τ ↦ S (τ / a)) (fun τ ↦ I (τ / a)) (fun τ ↦ R (τ / a)) :=
  (isSIRSolution_iff_isRescaledSIRSolution ha).mp h

/-! ### Conservation laws and reduction to two equations -/

private lemma eq_zero_val_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) ht_pos
      (fun x hx ↦ (hf x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x hx.1.le)
    have hne : t - 0 ≠ 0 := sub_ne_zero.mpr ht_pos.ne'
    have hsub : f t - f 0 = 0 := by
      have h0 : (f t - f 0) / (t - 0) = 0 := hc.symm
      rw [div_eq_zero_iff] at h0
      exact h0.resolve_right hne
    exact sub_eq_zero.mp hsub

/-- Total population sum `S τ + I τ + R τ = S₀ + I₀` along a rescaled SIR solution. -/
theorem IsRescaledSIRSolution.sum_eq {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) {τ : ℝ} (hτ : 0 ≤ τ) :
    S τ + I τ + R τ = S₀ + I₀ := by
  have hderiv : ∀ s ≥ 0, HasDerivAt (fun x ↦ S x + I x + R x) 0 s := by
    intro s hs
    have hd := ((h.hasDerivAt_s hs).add (h.hasDerivAt_i hs)).add (h.hasDerivAt_r hs)
    refine hd.congr_deriv ?_
    ring
  have heq := eq_zero_val_of_hasDerivAt_zero hderiv hτ
  simpa [h.s_zero, h.i_zero, h.r_zero] using heq

/-- Conservation law `S τ + I τ + R τ = 1` along a rescaled SIR solution when `S₀ + I₀ = 1`. -/
theorem IsRescaledSIRSolution.sum_eq_one {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hsum : S₀ + I₀ = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) : S τ + I τ + R τ = 1 :=
  (h.sum_eq hτ).trans hsum

/-- Total population sum `S t + I t + R t = S₀ + I₀` along a physical-time SIR solution. -/
theorem IsSIRSolution.sum_eq {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) {t : ℝ} (ht : 0 ≤ t) :
    S t + I t + R t = S₀ + I₀ := by
  have hderiv : ∀ s ≥ 0, HasDerivAt (fun x ↦ S x + I x + R x) 0 s := by
    intro s hs
    have hd := ((h.hasDerivAt_s hs).add (h.hasDerivAt_i hs)).add (h.hasDerivAt_r hs)
    refine hd.congr_deriv ?_
    ring
  have heq := eq_zero_val_of_hasDerivAt_zero hderiv ht
  simpa [h.s_zero, h.i_zero, h.r_zero] using heq

/-- Conservation law `S t + I t + R t = 1` along a physical-time SIR solution when `S₀ + I₀ = 1`. -/
theorem IsSIRSolution.sum_eq_one {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hsum : S₀ + I₀ = 1)
    {t : ℝ} (ht : 0 ≤ t) : S t + I t + R t = 1 :=
  (h.sum_eq ht).trans hsum

/-- Under `S + I + R = 1`, the differential equations for `S` and `R` imply the third equation
for `I`, yielding a rescaled SIR solution. -/
theorem isRescaledSIRSolution_of_s_r {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (hS0 : S 0 = S₀) (hI0 : I 0 = I₀) (hR0 : R 0 = 0)
    (hsum : ∀ τ, S τ + I τ + R τ = 1)
    (hS : ∀ τ ≥ 0, HasDerivAt S (-r₀ * S τ * I τ) τ)
    (hR : ∀ τ ≥ 0, HasDerivAt R (I τ) τ) :
    IsRescaledSIRSolution r₀ S₀ I₀ S I R := by
  refine ⟨hS0, hI0, hR0, hS, fun τ hτ ↦ ?_, hR⟩
  have hd := ((hasDerivAt_const τ (1 : ℝ)).sub (hS τ hτ)).sub (hR τ hτ)
  have hd' : HasDerivAt I (0 - -r₀ * S τ * I τ - I τ) τ :=
    hd.congr_of_eventuallyEq (.of_forall fun x ↦ by simp only [Pi.sub_apply]; linarith [hsum x])
  refine hd'.congr_deriv ?_
  ring

/-- Under `S + I + R = 1`, the differential equations for `S` and `I` imply the third equation
for `R`, yielding a rescaled SIR solution. -/
theorem isRescaledSIRSolution_of_s_i {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (hS0 : S 0 = S₀) (hI0 : I 0 = I₀) (hR0 : R 0 = 0)
    (hsum : ∀ τ, S τ + I τ + R τ = 1)
    (hS : ∀ τ ≥ 0, HasDerivAt S (-r₀ * S τ * I τ) τ)
    (hI : ∀ τ ≥ 0, HasDerivAt I ((r₀ * S τ - 1) * I τ) τ) :
    IsRescaledSIRSolution r₀ S₀ I₀ S I R := by
  refine ⟨hS0, hI0, hR0, hS, hI, fun τ hτ ↦ ?_⟩
  have hd := ((hasDerivAt_const τ (1 : ℝ)).sub (hS τ hτ)).sub (hI τ hτ)
  have hd' : HasDerivAt R (0 - -r₀ * S τ * I τ - (r₀ * S τ - 1) * I τ) τ :=
    hd.congr_of_eventuallyEq
      (.of_forall fun x ↦ by simp only [Pi.sub_apply]; linarith [hsum x])
  refine hd'.congr_deriv ?_
  ring

/-- Under `S + I + R = 1`, the differential equations for `I` and `R` imply the third equation
for `S`, yielding a rescaled SIR solution. -/
theorem isRescaledSIRSolution_of_i_r {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (hS0 : S 0 = S₀) (hI0 : I 0 = I₀) (hR0 : R 0 = 0)
    (hsum : ∀ τ, S τ + I τ + R τ = 1)
    (hI : ∀ τ ≥ 0, HasDerivAt I ((r₀ * S τ - 1) * I τ) τ)
    (hR : ∀ τ ≥ 0, HasDerivAt R (I τ) τ) :
    IsRescaledSIRSolution r₀ S₀ I₀ S I R := by
  refine ⟨hS0, hI0, hR0, fun τ hτ ↦ ?_, hI, hR⟩
  have hd := ((hasDerivAt_const τ (1 : ℝ)).sub (hI τ hτ)).sub (hR τ hτ)
  have hd' : HasDerivAt S (0 - (r₀ * S τ - 1) * I τ - I τ) τ :=
    hd.congr_of_eventuallyEq
      (.of_forall fun x ↦ by simp only [Pi.sub_apply]; linarith [hsum x])
  refine hd'.congr_deriv ?_
  ring

/-! ### First integrals, positivity, and monotonicity -/

/-- Integrating-factor invariant `S τ * exp (r₀ * R τ) = S₀` along a rescaled SIR solution. -/
theorem IsRescaledSIRSolution.s_mul_exp_eq {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) {τ : ℝ} (hτ : 0 ≤ τ) :
    S τ * Real.exp (r₀ * R τ) = S₀ := by
  have hderiv : ∀ s ≥ 0, HasDerivAt (fun x ↦ S x * Real.exp (r₀ * R x)) 0 s := by
    intro s hs
    have hexp : HasDerivAt (fun x ↦ Real.exp (r₀ * R x))
        (Real.exp (r₀ * R s) * (r₀ * I s)) s :=
      ((h.hasDerivAt_r hs).const_mul r₀).exp
    have hd := (h.hasDerivAt_s hs).mul hexp
    refine hd.congr_deriv ?_
    ring
  have heq := eq_zero_val_of_hasDerivAt_zero hderiv hτ
  simpa [h.s_zero, h.r_zero] using heq

/-- Exponential formula `S τ = S₀ * exp (-r₀ * R τ)` along a rescaled SIR solution. -/
theorem IsRescaledSIRSolution.s_eq_exp {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) {τ : ℝ} (hτ : 0 ≤ τ) :
    S τ = S₀ * Real.exp (-r₀ * R τ) := by
  have hmul := h.s_mul_exp_eq hτ
  have hexp : Real.exp (-r₀ * R τ) = (Real.exp (r₀ * R τ))⁻¹ := by
    rw [← Real.exp_neg, neg_mul]
  rw [hexp, eq_mul_inv_iff_mul_eq₀ (Real.exp_pos _).ne']
  exact hmul

/-- Positivity of `S τ` for `τ ≥ 0` along a rescaled SIR solution with `S₀ > 0`. -/
theorem IsRescaledSIRSolution.s_pos {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hS₀ : 0 < S₀)
    {τ : ℝ} (hτ : 0 ≤ τ) : 0 < S τ := by
  rw [h.s_eq_exp hτ]
  exact mul_pos hS₀ (Real.exp_pos _)

/-- Positivity of `I τ` for `τ ≥ 0` along a rescaled SIR solution with `I₀ > 0`. -/
theorem IsRescaledSIRSolution.i_pos {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hI₀ : 0 < I₀)
    {τ : ℝ} (hτ : 0 ≤ τ) : 0 < I τ := by
  let g : ℝ → ℝ := fun s ↦ r₀ * S (max s 0) - 1
  have hg_cont : Continuous g := by
    have hSmax : Continuous (fun s : ℝ ↦ S (max s 0)) :=
      h.continuousOn_s.comp_continuous (continuous_id.max continuous_const)
        (fun s ↦ le_max_right s 0)
    exact (continuous_const.mul hSmax).sub continuous_const
  let P : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, g s
  have hP_deriv : ∀ x, HasDerivAt P (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
      (hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter) hg_cont.continuousAt
  have hprod_deriv : ∀ s ≥ 0, HasDerivAt (fun x ↦ I x * Real.exp (-P x)) 0 s := by
    intro s hs
    have hexp : HasDerivAt (fun x ↦ Real.exp (-P x)) (Real.exp (-P s) * (-g s)) s :=
      (hP_deriv s).neg.exp
    have hd := (h.hasDerivAt_i hs).mul hexp
    have hgs : g s = r₀ * S s - 1 := by simp [g, max_eq_left hs]
    refine hd.congr_deriv ?_
    rw [hgs]
    ring
  have heq := eq_zero_val_of_hasDerivAt_zero hprod_deriv hτ
  have hP0 : P 0 = 0 := intervalIntegral.integral_same
  rw [h.i_zero, hP0, neg_zero, Real.exp_zero, mul_one] at heq
  have hI_eq : I τ = I₀ * Real.exp (P τ) := by
    have hexp : Real.exp (P τ) = (Real.exp (-P τ))⁻¹ := by
      rw [← Real.exp_neg, neg_neg]
    rw [hexp, eq_mul_inv_iff_mul_eq₀ (Real.exp_pos _).ne']
    exact heq
  rw [hI_eq]
  exact mul_pos hI₀ (Real.exp_pos _)

/-- Logarithmic relation `R τ = -(1 / r₀) * log (S τ / S₀)` along a rescaled SIR solution when
`r₀ ≠ 0` and `S₀ > 0`. -/
theorem IsRescaledSIRSolution.r_eq_log {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : r₀ ≠ 0) (hS₀ : 0 < S₀)
    {τ : ℝ} (hτ : 0 ≤ τ) : R τ = -(1 / r₀) * Real.log (S τ / S₀) := by
  have hdiv : S τ / S₀ = Real.exp (-r₀ * R τ) := by
    rw [h.s_eq_exp hτ, mul_div_cancel_left₀ _ hS₀.ne']
  rw [hdiv, Real.log_exp]
  field_simp

/-- Expression for `I τ` in terms of `R τ` along a rescaled SIR solution when `S₀ + I₀ = 1`. -/
theorem IsRescaledSIRSolution.i_eq_of_r {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hsum : S₀ + I₀ = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) : I τ = 1 - S₀ * Real.exp (-r₀ * R τ) - R τ := by
  linarith [h.sum_eq_one hsum hτ, h.s_eq_exp hτ]

/-- Expression for `I τ` in terms of `S τ` along a rescaled SIR solution when `r₀ ≠ 0`, `S₀ > 0`,
and `S₀ + I₀ = 1`. -/
theorem IsRescaledSIRSolution.i_eq_of_s {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : r₀ ≠ 0) (hS₀ : 0 < S₀)
    (hsum : S₀ + I₀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    I τ = 1 - S τ + (1 / r₀) * Real.log (S τ / S₀) := by
  linarith [h.sum_eq_one hsum hτ, h.r_eq_log hr₀ hS₀ hτ]

/-- Strict monotonicity of `R` on `[0, ∞)` along a rescaled SIR solution with `I₀ > 0`. -/
theorem IsRescaledSIRSolution.strictMonoOn_r {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hI₀ : 0 < I₀) :
    StrictMonoOn R (Set.Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := I) (convex_Ici (0 : ℝ)) h.continuousOn_r
    (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
  · rw [interior_Ici] at hτ
    exact (h.hasDerivAt_r hτ.le).hasDerivWithinAt
  · rw [interior_Ici] at hτ
    exact h.i_pos hI₀ hτ.le

/-- Strict antitonicity of `S` on `[0, ∞)` along a rescaled SIR solution with `r₀ > 0`,
`S₀ > 0`, and `I₀ > 0`. -/
theorem IsRescaledSIRSolution.strictAntiOn_s {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) : StrictAntiOn S (Set.Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun τ ↦ -r₀ * S τ * I τ)
    (convex_Ici (0 : ℝ)) h.continuousOn_s (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
  · rw [interior_Ici] at hτ
    exact (h.hasDerivAt_s hτ.le).hasDerivWithinAt
  · rw [interior_Ici] at hτ
    have hS_pos : 0 < S τ := h.s_pos hS₀ hτ.le
    have hI_pos : 0 < I τ := h.i_pos hI₀ hτ.le
    linarith [mul_pos (mul_pos hr₀ hS_pos) hI_pos]

/-- Nonnegativity of `R τ` for `τ ≥ 0` along a rescaled SIR solution with `I₀ > 0`. -/
theorem IsRescaledSIRSolution.r_nonneg {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hI₀ : 0 < I₀)
    {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ R τ := by
  rw [← h.r_zero]
  exact (h.strictMonoOn_r hI₀).monotoneOn le_rfl hτ hτ

/-- Strict positivity of `R τ` for `τ > 0` along a rescaled SIR solution with `I₀ > 0`. -/
theorem IsRescaledSIRSolution.r_pos {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hI₀ : 0 < I₀)
    {τ : ℝ} (hτ : 0 < τ) : 0 < R τ := by
  rw [← h.r_zero]
  exact h.strictMonoOn_r hI₀ le_rfl hτ.le hτ

/-- Upper bound `R τ < 1` for `τ ≥ 0` along a rescaled SIR solution with `S₀ > 0`, `I₀ > 0`,
and `S₀ + I₀ = 1`. -/
theorem IsRescaledSIRSolution.r_lt_one {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀)
    (hsum : S₀ + I₀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) : R τ < 1 := by
  linarith [h.sum_eq_one hsum hτ, h.s_pos hS₀ hτ, h.i_pos hI₀ hτ]

/-- Upper bound `S τ ≤ S₀` for `τ ≥ 0` along a rescaled SIR solution with `r₀ > 0`, `S₀ > 0`,
and `I₀ > 0`. -/
theorem IsRescaledSIRSolution.s_le_s₀ {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) {τ : ℝ} (hτ : 0 ≤ τ) : S τ ≤ S₀ := by
  rw [← h.s_zero]
  exact (h.strictAntiOn_s hr₀ hS₀ hI₀).antitoneOn le_rfl hτ hτ

/-! ### Physical-time invariant and monotonicity transfers -/

/-- Integrating-factor invariant `S t * exp ((b / a) * R t) = S₀` along a physical-time SIR
solution when `a > 0`. -/
theorem IsSIRSolution.s_mul_exp_eq {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    S t * Real.exp ((b / a) * R t) = S₀ := by
  have hres := (h.rescaled ha).s_mul_exp_eq (mul_nonneg ha.le ht)
  simpa [mul_div_cancel_left₀ t ha.ne'] using hres

/-- Exponential formula `S t = S₀ * exp (-(b / a) * R t)` along a physical-time SIR solution when
`a > 0`. -/
theorem IsSIRSolution.s_eq_exp {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    S t = S₀ * Real.exp (-(b / a) * R t) := by
  have hres := (h.rescaled ha).s_eq_exp (mul_nonneg ha.le ht)
  simpa [mul_div_cancel_left₀ t ha.ne'] using hres

/-- Positivity of `S t` for `t ≥ 0` along a physical-time SIR solution when `a > 0` and
`S₀ > 0`. -/
theorem IsSIRSolution.s_pos {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (ha : 0 < a) (hS₀ : 0 < S₀)
    {t : ℝ} (ht : 0 ≤ t) : 0 < S t := by
  have hres := (h.rescaled ha).s_pos hS₀ (mul_nonneg ha.le ht)
  simpa [mul_div_cancel_left₀ t ha.ne'] using hres

/-- Positivity of `I t` for `t ≥ 0` along a physical-time SIR solution when `a > 0` and
`I₀ > 0`. -/
theorem IsSIRSolution.i_pos {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (ha : 0 < a) (hI₀ : 0 < I₀)
    {t : ℝ} (ht : 0 ≤ t) : 0 < I t := by
  have hres := (h.rescaled ha).i_pos hI₀ (mul_nonneg ha.le ht)
  simpa [mul_div_cancel_left₀ t ha.ne'] using hres

/-- Logarithmic relation `R t = -(1 / (b / a)) * log (S t / S₀)` along a physical-time SIR
solution when `b ≠ 0`, `a > 0`, and `S₀ > 0`. -/
theorem IsSIRSolution.r_eq_log {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : b ≠ 0) (ha : 0 < a) (hS₀ : 0 < S₀)
    {t : ℝ} (ht : 0 ≤ t) : R t = -(1 / (b / a)) * Real.log (S t / S₀) := by
  have hres := (h.rescaled ha).r_eq_log (div_ne_zero hb ha.ne') hS₀ (mul_nonneg ha.le ht)
  simpa [mul_div_cancel_left₀ t ha.ne'] using hres

/-- Expression for `I t` in terms of `R t` along a physical-time SIR solution when `a > 0` and
`S₀ + I₀ = 1`. -/
theorem IsSIRSolution.i_eq_of_r {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (ha : 0 < a) (hsum : S₀ + I₀ = 1)
    {t : ℝ} (ht : 0 ≤ t) : I t = 1 - S₀ * Real.exp (-(b / a) * R t) - R t := by
  have hres := (h.rescaled ha).i_eq_of_r hsum (mul_nonneg ha.le ht)
  simpa [mul_div_cancel_left₀ t ha.ne'] using hres

/-- Expression for `I t` in terms of `S t` along a physical-time SIR solution when `b ≠ 0`,
`a > 0`, `S₀ > 0`, and `S₀ + I₀ = 1`. -/
theorem IsSIRSolution.i_eq_of_s {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : b ≠ 0) (ha : 0 < a) (hS₀ : 0 < S₀)
    (hsum : S₀ + I₀ = 1) {t : ℝ} (ht : 0 ≤ t) :
    I t = 1 - S t + (1 / (b / a)) * Real.log (S t / S₀) := by
  have hres := (h.rescaled ha).i_eq_of_s (div_ne_zero hb ha.ne') hS₀ hsum (mul_nonneg ha.le ht)
  simpa [mul_div_cancel_left₀ t ha.ne'] using hres

/-- Strict monotonicity of `R` on `[0, ∞)` along a physical-time SIR solution when `a > 0` and
`I₀ > 0`. -/
theorem IsSIRSolution.strictMonoOn_r {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (ha : 0 < a) (hI₀ : 0 < I₀) :
    StrictMonoOn R (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hres := (h.rescaled ha).strictMonoOn_r hI₀
    (mul_nonneg ha.le ht₁) (mul_nonneg ha.le ht₂) (mul_lt_mul_of_pos_left hlt ha)
  simpa [mul_div_cancel_left₀ _ ha.ne'] using hres

/-- Strict antitonicity of `S` on `[0, ∞)` along a physical-time SIR solution when `b > 0`,
`a > 0`, `S₀ > 0`, and `I₀ > 0`. -/
theorem IsSIRSolution.strictAntiOn_s {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) : StrictAntiOn S (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hres := (h.rescaled ha).strictAntiOn_s (div_pos hb ha) hS₀ hI₀
    (mul_nonneg ha.le ht₁) (mul_nonneg ha.le ht₂) (mul_lt_mul_of_pos_left hlt ha)
  simpa [mul_div_cancel_left₀ _ ha.ne'] using hres

/-- Nonnegativity of `R t` for `t ≥ 0` along a physical-time SIR solution when `a > 0` and
`I₀ > 0`. -/
theorem IsSIRSolution.r_nonneg {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (ha : 0 < a) (hI₀ : 0 < I₀)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ R t := by
  have hres := (h.rescaled ha).r_nonneg hI₀ (mul_nonneg ha.le ht)
  simpa [mul_div_cancel_left₀ t ha.ne'] using hres

/-- Strict positivity of `R t` for `t > 0` along a physical-time SIR solution when `a > 0` and
`I₀ > 0`. -/
theorem IsSIRSolution.r_pos {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (ha : 0 < a) (hI₀ : 0 < I₀)
    {t : ℝ} (ht : 0 < t) : 0 < R t := by
  have hres := (h.rescaled ha).r_pos hI₀ (mul_pos ha ht)
  simpa [mul_div_cancel_left₀ t ha.ne'] using hres

/-- Upper bound `R t < 1` for `t ≥ 0` along a physical-time SIR solution when `a > 0`, `S₀ > 0`,
`I₀ > 0`, and `S₀ + I₀ = 1`. -/
theorem IsSIRSolution.r_lt_one {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (ha : 0 < a) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀)
    (hsum : S₀ + I₀ = 1) {t : ℝ} (ht : 0 ≤ t) : R t < 1 := by
  have hres := (h.rescaled ha).r_lt_one hS₀ hI₀ hsum (mul_nonneg ha.le ht)
  simpa [mul_div_cancel_left₀ t ha.ne'] using hres

/-- Upper bound `S t ≤ S₀` for `t ≥ 0` along a physical-time SIR solution when `b > 0`,
`a > 0`, `S₀ > 0`, and `I₀ > 0`. -/
theorem IsSIRSolution.s_le_s₀ {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) {t : ℝ} (ht : 0 ≤ t) : S t ≤ S₀ := by
  have hres := (h.rescaled ha).s_le_s₀ (div_pos hb ha) hS₀ hI₀ (mul_nonneg ha.le ht)
  simpa [mul_div_cancel_left₀ t ha.ne'] using hres

/-! ### Integral expressions for time -/

/-- Integral expression giving the physical time `t` as a function of the removed proportion
`R`, with removal rate `a`, basic reproduction number `r₀`, and initial susceptible proportion
`S₀`. -/
@[expose] noncomputable def timeOfRemoved (a r₀ S₀ R : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..R, (a * (1 - S₀ * Real.exp (-r₀ * u) - u))⁻¹

/-- Unfolding lemma for `timeOfRemoved`. -/
theorem timeOfRemoved_def (a r₀ S₀ R : ℝ) :
    timeOfRemoved a r₀ S₀ R =
      ∫ u in (0 : ℝ)..R, (a * (1 - S₀ * Real.exp (-r₀ * u) - u))⁻¹ :=
  rfl

/-- Integral expression giving the physical time `t` as a function of the susceptible proportion
`S`, with transmission rate `b`, basic reproduction number `r₀`, and initial susceptible
proportion `S₀`. -/
@[expose] noncomputable def timeOfSusceptible (b r₀ S₀ S : ℝ) : ℝ :=
  ∫ v in S..S₀, (b * v * (1 - v + (1 / r₀) * Real.log (v / S₀)))⁻¹

/-- Unfolding lemma for `timeOfSusceptible`. -/
theorem timeOfSusceptible_def (b r₀ S₀ S : ℝ) :
    timeOfSusceptible b r₀ S₀ S =
      ∫ v in S..S₀, (b * v * (1 - v + (1 / r₀) * Real.log (v / S₀)))⁻¹ :=
  rfl

/-- Physical time `t ≥ 0` recovered by integrating the removed proportion `R` from `0` to `R t`. -/
theorem IsSIRSolution.timeOfRemoved_eq {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (ha : 0 < a) (hI₀ : 0 < I₀)
    (hsum : S₀ + I₀ = 1) {t : ℝ} (ht : 0 ≤ t) :
    timeOfRemoved a (b / a) S₀ (R t) = t := by
  rw [timeOfRemoved_def]
  set r₀ : ℝ := b / a
  let D : ℝ → ℝ := fun u ↦ a * (1 - S₀ * Real.exp (-r₀ * u) - u)
  let f : ℝ → ℝ := fun u ↦ (D u)⁻¹
  have hD_cont : Continuous D := by fun_prop
  have hf_meas : Measurable f := hD_cont.measurable.inv
  have hR_nonneg : ∀ τ ≥ 0, 0 ≤ R τ := fun τ hτ ↦ by
    rw [← h.r_zero]
    exact (h.strictMonoOn_r ha hI₀).monotoneOn le_rfl hτ hτ
  have hD_ne : ∀ u ∈ Set.Icc (0 : ℝ) (R t), D u ≠ 0 := by
    intro u hu
    have hRcont : ContinuousOn R (Set.Icc 0 t) := h.continuousOn_r.mono Icc_subset_Ici_self
    have hu' : u ∈ Set.Icc (R 0) (R t) := by simpa [h.r_zero] using hu
    obtain ⟨τ, hτ, rfl⟩ := intermediate_value_Icc ht hRcont hu'
    have hDτ : D (R τ) = a * I τ := by
      dsimp [D]
      rw [h.i_eq_of_r ha hsum hτ.1]
    rw [hDτ]
    exact (mul_pos ha (h.i_pos ha hI₀ hτ.1)).ne'
  let U : Set ℝ := {u : ℝ | D u ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage hD_cont
  have hf_contOn : ContinuousOn f U :=
    fun u hu ↦ (hD_cont.continuousAt.inv₀ hu).continuousWithinAt
  have hIcc_sub : Set.Icc (0 : ℝ) (R t) ⊆ U := hD_ne
  let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, f u
  have hF_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (R t), HasDerivAt F (f x) x := by
    intro x hx
    have hxU : x ∈ U := hIcc_sub hx
    have hint : IntervalIntegrable f volume 0 x := by
      refine (hf_contOn.mono ?_).intervalIntegrable
      rw [uIcc_of_le hx.1]
      exact (Icc_subset_Icc_right hx.2).trans hIcc_sub
    have hcontAt : ContinuousAt f x := (hf_contOn x hxU).continuousAt (hU_open.mem_nhds hxU)
    exact intervalIntegral.integral_hasDerivAt_right hint
      hf_meas.aestronglyMeasurable.stronglyMeasurableAtFilter hcontAt
  have hG_deriv : ∀ τ ∈ Set.Icc 0 t, HasDerivAt (fun s ↦ F (R s)) 1 τ := by
    intro τ hτ
    have hRτ : R τ ∈ Set.Icc 0 (R t) :=
      ⟨hR_nonneg τ hτ.1, (h.strictMonoOn_r ha hI₀).monotoneOn hτ.1 ht hτ.2⟩
    have hc := (hF_deriv (R τ) hRτ).comp τ (h.hasDerivAt_r hτ.1)
    have hDτ : D (R τ) = a * I τ := by
      dsimp [D]
      rw [h.i_eq_of_r ha hsum hτ.1]
    have hne : a * I τ ≠ 0 := (mul_pos ha (h.i_pos ha hI₀ hτ.1)).ne'
    refine hc.congr_deriv ?_
    change f (R τ) * (a * I τ) = 1
    dsimp [f]
    rw [hDτ, inv_mul_cancel₀ hne]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 t := intervalIntegrable_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hG_deriv τ (uIcc_of_le ht ▸ hτ)) hint1
  have hG0 : F (R 0) = 0 := by
    dsimp [F]
    rw [h.r_zero, intervalIntegral.integral_same]
  rw [hG0, sub_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hftc
  exact hftc.symm

/-- Physical time `t ≥ 0` recovered by integrating the susceptible proportion `S` from `S t` to
`S₀`. -/
theorem IsSIRSolution.timeOfSusceptible_eq {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) (hsum : S₀ + I₀ = 1) {t : ℝ} (ht : 0 ≤ t) :
    timeOfSusceptible b (b / a) S₀ (S t) = t := by
  rw [timeOfSusceptible_def]
  set r₀ : ℝ := b / a
  let D : ℝ → ℝ := fun v ↦ b * v * (1 - v + (1 / r₀) * Real.log (v / S₀))
  let f : ℝ → ℝ := fun v ↦ (D v)⁻¹
  have hf_meas : Measurable f := by
    have hlog_m : Measurable (fun x : ℝ ↦ Real.log (x / S₀)) :=
      Real.measurable_log.comp (measurable_id.div_const S₀)
    have hD_m : Measurable D :=
      (measurable_const.mul measurable_id).mul
        ((measurable_const.sub measurable_id).add (measurable_const.mul hlog_m))
    exact hD_m.inv
  have hS_pos_t : 0 < S t := h.s_pos ha hS₀ ht
  have hD_contOn : ContinuousOn D (Set.Ioi 0) := by
    intro v (hv : 0 < v)
    have hdiv_c : ContinuousAt (fun x : ℝ ↦ x / S₀) v :=
      ContinuousAt.div_const (continuousAt_id : ContinuousAt id v) S₀
    have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (x / S₀)) v :=
      ContinuousAt.comp (g := Real.log) (f := fun x : ℝ ↦ x / S₀) (x := v)
        (Real.continuousAt_log (div_pos hv hS₀).ne') hdiv_c
    have hinner : ContinuousAt (fun x : ℝ ↦ 1 - x + (1 / r₀) * Real.log (x / S₀)) v :=
      (continuousAt_const.sub continuousAt_id).add (continuousAt_const.mul hlog)
    exact ((continuousAt_const.mul continuousAt_id).mul hinner).continuousWithinAt
  have hD_ne : ∀ v ∈ Set.Icc (S t) S₀, D v ≠ 0 := by
    intro v hv
    have hScont : ContinuousOn S (Set.Icc 0 t) := h.continuousOn_s.mono Icc_subset_Ici_self
    have hv' : v ∈ Set.Icc (S t) (S 0) := by simpa [h.s_zero] using hv
    obtain ⟨τ, hτ, rfl⟩ := intermediate_value_Icc' ht hScont hv'
    have hDτ : D (S τ) = b * S τ * I τ := by
      dsimp [D]
      rw [h.i_eq_of_s hb.ne' ha hS₀ hsum hτ.1]
    rw [hDτ]
    exact (mul_pos (mul_pos hb (h.s_pos ha hS₀ hτ.1)) (h.i_pos ha hI₀ hτ.1)).ne'
  let U : Set ℝ := Set.Ioi 0 ∩ {v : ℝ | D v ≠ 0}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro v₀ hv₀
    have hmem_ioi : Set.Ioi (0 : ℝ) ∈ 𝓝 v₀ := isOpen_Ioi.mem_nhds hv₀.1
    have hcont_v₀ : ContinuousAt D v₀ := (hD_contOn v₀ hv₀.1).continuousAt hmem_ioi
    exact Filter.inter_mem hmem_ioi (hcont_v₀.eventually_ne hv₀.2)
  have hf_contOn : ContinuousOn f U :=
    fun v hv ↦ ((hD_contOn v hv.1).continuousAt (isOpen_Ioi.mem_nhds hv.1)).inv₀
      hv.2 |>.continuousWithinAt
  have hIcc_sub : Set.Icc (S t) S₀ ⊆ U :=
    fun v hv ↦ ⟨hS_pos_t.trans_le hv.1, hD_ne v hv⟩
  let F : ℝ → ℝ := fun x ↦ ∫ v in x..S₀, f v
  have hF_deriv : ∀ x ∈ Set.Icc (S t) S₀, HasDerivAt F (-f x) x := by
    intro x hx
    have hxU : x ∈ U := hIcc_sub hx
    have hint : IntervalIntegrable f volume x S₀ := by
      refine (hf_contOn.mono ?_).intervalIntegrable
      rw [uIcc_of_le hx.2]
      exact (Icc_subset_Icc_left hx.1).trans hIcc_sub
    have hcontAt : ContinuousAt f x := (hf_contOn x hxU).continuousAt (hU_open.mem_nhds hxU)
    exact intervalIntegral.integral_hasDerivAt_left hint
      hf_meas.aestronglyMeasurable.stronglyMeasurableAtFilter hcontAt
  have hG_deriv : ∀ τ ∈ Set.Icc 0 t, HasDerivAt (fun s ↦ F (S s)) 1 τ := by
    intro τ hτ
    have hSτ : S τ ∈ Set.Icc (S t) S₀ := by
      refine ⟨(h.strictAntiOn_s hb ha hS₀ hI₀).antitoneOn hτ.1 ht hτ.2, ?_⟩
      rw [← h.s_zero]
      exact (h.strictAntiOn_s hb ha hS₀ hI₀).antitoneOn le_rfl hτ.1 hτ.1
    have hc := (hF_deriv (S τ) hSτ).comp τ (h.hasDerivAt_s hτ.1)
    have hDτ : D (S τ) = b * S τ * I τ := by
      dsimp [D]
      rw [h.i_eq_of_s hb.ne' ha hS₀ hsum hτ.1]
    have hS_ne : S τ ≠ 0 := (h.s_pos ha hS₀ hτ.1).ne'
    have hI_ne : I τ ≠ 0 := (h.i_pos ha hI₀ hτ.1).ne'
    have hb_ne : b ≠ 0 := hb.ne'
    refine hc.congr_deriv ?_
    change -f (S τ) * (-b * S τ * I τ) = 1
    dsimp [f]
    rw [hDτ]
    field_simp
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 t := intervalIntegrable_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hG_deriv τ (uIcc_of_le ht ▸ hτ)) hint1
  have hG0 : F (S 0) = 0 := by
    dsimp [F]
    rw [h.s_zero, intervalIntegral.integral_same]
  rw [hG0, sub_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hftc
  exact hftc.symm

/-! ### Global existence and uniqueness on `[0, ∞)` -/

private lemma abs_exp_sub_exp_le {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  have hlt : ∀ u v : ℝ, u < v → v ≤ M →
      Real.exp v - Real.exp u ≤ Real.exp M * (v - u) := by
    intro u v huv hvM
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp huv
      (fun z _ ↦ (Real.hasDerivAt_exp z).continuousAt.continuousWithinAt)
      (fun z _ ↦ Real.hasDerivAt_exp z)
    have hsub : Real.exp v - Real.exp u = Real.exp c * (v - u) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]
    rw [hsub]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hc.2.le.trans hvM))
      (sub_pos.mpr huv).le
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_sub_comm (Real.exp x) (Real.exp y), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy.le)),
      abs_of_pos (sub_pos.mpr hxy)]
    exact hlt x y hxy hy
  · simp
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx.le)),
      abs_of_pos (sub_pos.mpr hyx)]
    exact hlt y x hyx hx

private noncomputable def sirRescaledRField (r₀ S₀ r : ℝ) : ℝ :=
  1 - S₀ * Real.exp (-(max r₀ 0) * max r (-1)) - r

private lemma lipschitzWith_sirRescaledRField (r₀ S₀ : ℝ) :
    LipschitzWith
      ⟨|S₀| * (Real.exp (max r₀ 0) * max r₀ 0) + 1, by positivity⟩
      (sirRescaledRField r₀ S₀) := by
  refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
  set a₀ : ℝ := max r₀ 0
  have ha₀ : 0 ≤ a₀ := le_max_right r₀ 0
  have hx₁ : -a₀ * max r₁ (-1) ≤ a₀ := by
    nlinarith [le_max_right r₁ (-1)]
  have hx₂ : -a₀ * max r₂ (-1) ≤ a₀ := by
    nlinarith [le_max_right r₂ (-1)]
  have hexp : |Real.exp (-a₀ * max r₂ (-1)) - Real.exp (-a₀ * max r₁ (-1))| ≤
      Real.exp a₀ * a₀ * |r₁ - r₂| := by
    refine (abs_exp_sub_exp_le hx₂ hx₁).trans ?_
    have harg : |-a₀ * max r₂ (-1) - (-a₀ * max r₁ (-1))| =
        a₀ * |max r₁ (-1) - max r₂ (-1)| := by
      have h1 : -a₀ * max r₂ (-1) - (-a₀ * max r₁ (-1)) =
          a₀ * (max r₁ (-1) - max r₂ (-1)) := by ring
      rw [h1, abs_mul, abs_of_nonneg ha₀]
    rw [harg, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs r₁ r₂ (-1)) ha₀)
      (Real.exp_pos a₀).le
  rw [Real.dist_eq, Real.dist_eq]
  have hdiff : sirRescaledRField r₀ S₀ r₁ - sirRescaledRField r₀ S₀ r₂ =
      S₀ * (Real.exp (-a₀ * max r₂ (-1)) - Real.exp (-a₀ * max r₁ (-1))) +
        (r₂ - r₁) := by
    simp only [sirRescaledRField]
    ring
  rw [hdiff]
  calc
    |S₀ * (Real.exp (-a₀ * max r₂ (-1)) - Real.exp (-a₀ * max r₁ (-1))) + (r₂ - r₁)|
      ≤ |S₀ * (Real.exp (-a₀ * max r₂ (-1)) - Real.exp (-a₀ * max r₁ (-1)))| + |r₂ - r₁| :=
        abs_add_le _ _
    _ = |S₀| * |Real.exp (-a₀ * max r₂ (-1)) - Real.exp (-a₀ * max r₁ (-1))| + |r₁ - r₂| := by
        rw [abs_mul, abs_sub_comm r₂ r₁]
    _ ≤ |S₀| * (Real.exp a₀ * a₀ * |r₁ - r₂|) + |r₁ - r₂| := by
        gcongr
    _ = (|S₀| * (Real.exp a₀ * a₀) + 1) * |r₁ - r₂| := by ring

private lemma strict_lt_of_deriv_neg_at_hit {f : ℝ → ℝ} {a b c : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (ha : f a < c)
    (hderiv : ∀ s ∈ Set.Ioc a b, f s = c → ∃ d < 0, HasDerivAt f d s) :
    ∀ s ∈ Set.Icc a b, f s < c := by
  by_contra hnot
  push Not at hnot
  obtain ⟨s₁, hs₁_mem, hs₁_ge⟩ := hnot
  let E : Set ℝ := Set.Icc a b ∩ f ⁻¹' Set.Ici c
  have hs₁_E : s₁ ∈ E := ⟨hs₁_mem, hs₁_ge⟩
  have hE_bdd : BddBelow E := ⟨a, fun s hs ↦ hs.1.1⟩
  have hE_closed : IsClosed E :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let s₀ : ℝ := sInf E
  have hs₀_E : s₀ ∈ E := hE_closed.csInf_mem ⟨s₁, hs₁_E⟩ hE_bdd
  have hs₀_mem : s₀ ∈ Set.Icc a b := hs₀_E.1
  have hc_le : c ≤ f s₀ := hs₀_E.2
  have ha_lt : a < s₀ := by
    refine lt_of_le_of_ne hs₀_mem.1 ?_
    intro hEq
    rw [hEq] at ha
    linarith
  have hs₀_Ioc : s₀ ∈ Set.Ioc a b := ⟨ha_lt, hs₀_mem.2⟩
  have hf_lt : ∀ s ∈ Set.Ico a s₀, f s < c := by
    intro s hs
    by_contra hle
    push Not at hle
    have hs_sub : Set.Ico a s₀ ⊆ Set.Icc a b :=
      Ico_subset_Icc_self.trans (Icc_subset_Icc_right hs₀_mem.2)
    have hsE : s ∈ E := ⟨hs_sub hs, hle⟩
    exact (notMem_of_lt_csInf hs.2 hE_bdd) hsE
  have hf_le : f s₀ ≤ c := by
    have hcw : ContinuousWithinAt f (Set.Ico a s₀) s₀ :=
      (hcont s₀ hs₀_mem).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hs₀_mem.2))
    have hne : (𝓝[Set.Ico a s₀] s₀).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ico ha_lt.ne ▸ ⟨hs₀_mem.1, le_rfl⟩)
    exact isClosed_Iic.mem_of_tendsto hcw
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hf_lt s hs).le)
  have hf_eq : f s₀ = c := le_antisymm hf_le hc_le
  obtain ⟨d, hd_neg, hd⟩ := hderiv s₀ hs₀_Ioc hf_eq
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have hev : ∀ᶠ s in 𝓝[≠] s₀, slope f s₀ s < 0 := hslope (Iio_mem_nhds hd_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let s : ℝ := max a (s₀ - δ / 2)
  have has : a ≤ s := le_max_left _ _
  have hss₀ : s < s₀ := max_lt ha_lt (by linarith)
  have hfs_lt : f s < c := hf_lt s ⟨has, hss₀⟩
  have hdist : dist s s₀ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hss₀)]
    linarith [le_max_right a (s₀ - δ / 2)]
  have hslope_neg : slope f s₀ s < 0 := hδ hdist hss₀.ne
  rw [slope_def_field, hf_eq] at hslope_neg
  have hnum_pos : 0 < f s - c := by
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ (f s - c) / (s - s₀) :=
      div_nonneg_of_nonpos hle (sub_neg.mpr hss₀).le
    exact hslope_neg.not_ge hnonneg
  linarith

/-- Global rescaled removed proportion `R(τ)` solving the rescaled SIR ODE with `R(0) = 0`. -/
noncomputable def sirRescaledR (r₀ S₀ : ℝ) : ℝ → ℝ :=
  ODE.globalSolution (sirRescaledRField r₀ S₀) (lipschitzWith_sirRescaledRField r₀ S₀) 0

/-- Initial value `sirRescaledR r₀ S₀ 0 = 0`. -/
@[simp]
theorem sirRescaledR_zero (r₀ S₀ : ℝ) : sirRescaledR r₀ S₀ 0 = 0 :=
  ODE.globalSolution_zero _ _ 0

/-- Continuity of `sirRescaledR r₀ S₀` on `ℝ`. -/
theorem continuous_sirRescaledR (r₀ S₀ : ℝ) : Continuous (sirRescaledR r₀ S₀) :=
  ODE.continuous_globalSolution_apply _ _ 0

/-- Global rescaled susceptible proportion `S(τ) = S₀ * exp (-r₀ * R(τ))`. -/
@[expose] noncomputable def sirRescaledS (r₀ S₀ τ : ℝ) : ℝ :=
  S₀ * Real.exp (-r₀ * sirRescaledR r₀ S₀ τ)

/-- Unfolding lemma for `sirRescaledS`. -/
@[simp, grind =]
theorem sirRescaledS_apply (r₀ S₀ τ : ℝ) :
    sirRescaledS r₀ S₀ τ = S₀ * Real.exp (-r₀ * sirRescaledR r₀ S₀ τ) :=
  rfl

/-- Global rescaled infected proportion `I(τ) = 1 - S(τ) - R(τ)`. -/
@[expose] noncomputable def sirRescaledI (r₀ S₀ τ : ℝ) : ℝ :=
  1 - sirRescaledS r₀ S₀ τ - sirRescaledR r₀ S₀ τ

/-- Unfolding lemma for `sirRescaledI`. -/
@[simp, grind =]
theorem sirRescaledI_apply (r₀ S₀ τ : ℝ) :
    sirRescaledI r₀ S₀ τ = 1 - sirRescaledS r₀ S₀ τ - sirRescaledR r₀ S₀ τ :=
  rfl

private lemma sirRescaledR_mem_Ico {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1)
    {τ : ℝ} (hτ : 0 ≤ τ) : sirRescaledR r₀ S₀ τ ∈ Set.Ico 0 1 := by
  let R := sirRescaledR r₀ S₀
  have hR_deriv : ∀ s, HasDerivAt R (sirRescaledRField r₀ S₀ (R s)) s :=
    ODE.hasDerivAt_globalSolution (sirRescaledRField r₀ S₀)
      (lipschitzWith_sirRescaledRField r₀ S₀) 0
  have hR0 : R 0 = 0 := sirRescaledR_zero r₀ S₀
  have hR_cont : Continuous R := continuous_sirRescaledR r₀ S₀
  have hv0 : sirRescaledRField r₀ S₀ 0 = 1 - S₀ := by
    simp [sirRescaledRField]
  have hv1 : sirRescaledRField r₀ S₀ 1 = -S₀ * Real.exp (-r₀) := by
    simp [sirRescaledRField, max_eq_left hr₀.le]
  have hlt1 : R τ < 1 := by
    refine strict_lt_of_deriv_neg_at_hit hR_cont.continuousOn (by linarith) ?_ τ
      ⟨hτ, le_rfl⟩
    intro s _ hs
    refine ⟨-S₀ * Real.exp (-r₀), by linarith [mul_pos hS₀.1 (Real.exp_pos (-r₀))], ?_⟩
    have hd := hR_deriv s
    rwa [hs, hv1] at hd
  have hge0 : 0 ≤ R τ := by
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · exact hR0.ge
    · have hslope0 := hasDerivAt_iff_tendsto_slope.mp (hR_deriv 0)
      rw [hR0, hv0] at hslope0
      have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < slope R 0 s :=
        hslope0 (Ioi_mem_nhds (sub_pos.mpr hS₀.2))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε_pos, hε⟩ := hev
      let δ : ℝ := min (ε / 2) τ
      have hδ_pos : 0 < δ := lt_min (by linarith) hτ_pos
      have hδ_le : δ ≤ τ := min_le_right _ _
      have hδ_dist : dist δ 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        linarith [min_le_left (ε / 2) τ]
      have hRδ_pos : 0 < R δ := by
        have hsp := hε hδ_dist hδ_pos.ne'
        rw [slope_def_field, hR0, sub_zero, sub_zero, div_pos_iff_of_pos_right hδ_pos] at hsp
        exact hsp
      have hneg_lt : (-R) τ < 0 := by
        refine strict_lt_of_deriv_neg_at_hit hR_cont.neg.continuousOn
          (neg_lt_zero.mpr hRδ_pos) ?_ τ ⟨hδ_le, le_rfl⟩
        intro s _ hs
        have hRs0 : R s = 0 := neg_eq_zero.mp hs
        refine ⟨-(1 - S₀), by linarith [hS₀.2], ?_⟩
        have hd := (hR_deriv s).neg
        rwa [hRs0, hv0] at hd
      exact (neg_lt_zero.mp hneg_lt).le
  exact ⟨hge0, hlt1⟩

/-- The constructed rescaled trajectory `(sirRescaledS, sirRescaledI, sirRescaledR)` solves the
rescaled SIR differential equations on `[0, ∞)` when `r₀ > 0`, `S₀ ∈ (0, 1)`, and
`I₀ = 1 - S₀`. -/
theorem isRescaledSIRSolution_sirRescaled {r₀ S₀ I₀ : ℝ} (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) :
    IsRescaledSIRSolution r₀ S₀ I₀
      (sirRescaledS r₀ S₀) (sirRescaledI r₀ S₀) (sirRescaledR r₀ S₀) := by
  have hR_deriv : ∀ τ, HasDerivAt (sirRescaledR r₀ S₀)
      (sirRescaledRField r₀ S₀ (sirRescaledR r₀ S₀ τ)) τ :=
    ODE.hasDerivAt_globalSolution (sirRescaledRField r₀ S₀)
      (lipschitzWith_sirRescaledRField r₀ S₀) 0
  have hR_eq : ∀ τ ≥ 0, HasDerivAt (sirRescaledR r₀ S₀) (sirRescaledI r₀ S₀ τ) τ := by
    intro τ hτ
    have hmem := sirRescaledR_mem_Ico hr₀ hS₀ hτ
    have hd := hR_deriv τ
    have hfield : sirRescaledRField r₀ S₀ (sirRescaledR r₀ S₀ τ) = sirRescaledI r₀ S₀ τ := by
      simp only [sirRescaledRField, sirRescaledI_apply, sirRescaledS_apply,
        max_eq_left hr₀.le, max_eq_left (by linarith [hmem.1] : (-1 : ℝ) ≤ sirRescaledR r₀ S₀ τ)]
    rwa [hfield] at hd
  have hS_eq : ∀ τ ≥ 0, HasDerivAt (sirRescaledS r₀ S₀)
      (-r₀ * sirRescaledS r₀ S₀ τ * sirRescaledI r₀ S₀ τ) τ := by
    intro τ hτ
    have hd := (((hR_eq τ hτ).const_mul (-r₀)).exp).const_mul S₀
    refine hd.congr_deriv ?_
    simp only [sirRescaledS_apply]
    ring
  refine isRescaledSIRSolution_of_s_r ?_ ?_ (sirRescaledR_zero r₀ S₀) ?_ hS_eq hR_eq
  · simp [sirRescaledS_apply]
  · simp [sirRescaledI_apply, sirRescaledS_apply, hI₀]
  · intro τ
    simp only [sirRescaledI_apply, sirRescaledS_apply]
    ring

/-- Global physical-time removed proportion `R(t) = sirRescaledR (b / a) S₀ (a * t)`. -/
@[expose] noncomputable def sirR (b a S₀ t : ℝ) : ℝ :=
  sirRescaledR (b / a) S₀ (a * t)

/-- Unfolding lemma for `sirR`. -/
@[simp, grind =]
theorem sirR_apply (b a S₀ t : ℝ) :
    sirR b a S₀ t = sirRescaledR (b / a) S₀ (a * t) :=
  rfl

/-- Global physical-time susceptible proportion `S(t) = sirRescaledS (b / a) S₀ (a * t)`. -/
@[expose] noncomputable def sirS (b a S₀ t : ℝ) : ℝ :=
  sirRescaledS (b / a) S₀ (a * t)

/-- Unfolding lemma for `sirS`. -/
@[simp, grind =]
theorem sirS_apply (b a S₀ t : ℝ) :
    sirS b a S₀ t = sirRescaledS (b / a) S₀ (a * t) :=
  rfl

/-- Global physical-time infected proportion `I(t) = sirRescaledI (b / a) S₀ (a * t)`. -/
@[expose] noncomputable def sirI (b a S₀ t : ℝ) : ℝ :=
  sirRescaledI (b / a) S₀ (a * t)

/-- Unfolding lemma for `sirI`. -/
@[simp, grind =]
theorem sirI_apply (b a S₀ t : ℝ) :
    sirI b a S₀ t = sirRescaledI (b / a) S₀ (a * t) :=
  rfl

/-- The constructed physical-time trajectory `(sirS, sirI, sirR)` solves the SIR differential
equations on `[0, ∞)` when `b > 0`, `a > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`. -/
theorem isSIRSolution_sir {b a S₀ I₀ : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) :
    IsSIRSolution b a S₀ I₀ (sirS b a S₀) (sirI b a S₀) (sirR b a S₀) := by
  have hres := isRescaledSIRSolution_sirRescaled (div_pos hb ha) hS₀ hI₀
  rw [isSIRSolution_iff_isRescaledSIRSolution ha]
  have hS_eq : (fun τ ↦ sirS b a S₀ (τ / a)) = sirRescaledS (b / a) S₀ := by
    ext τ
    simp [mul_div_cancel₀ τ ha.ne']
  have hI_eq : (fun τ ↦ sirI b a S₀ (τ / a)) = sirRescaledI (b / a) S₀ := by
    ext τ
    simp [mul_div_cancel₀ τ ha.ne']
  have hR_eq : (fun τ ↦ sirR b a S₀ (τ / a)) = sirRescaledR (b / a) S₀ := by
    ext τ
    simp [mul_div_cancel₀ τ ha.ne']
  rwa [hS_eq, hI_eq, hR_eq]

/-- Uniqueness on `[0, ∞)` for solutions of the rescaled SIR differential equations with the
same initial conditions. -/
theorem eqOn_Ici_of_isRescaledSIRSolution {r₀ S₀ I₀ : ℝ}
    {S₁ I₁ R₁ S₂ I₂ R₂ : ℝ → ℝ}
    (h₁ : IsRescaledSIRSolution r₀ S₀ I₀ S₁ I₁ R₁)
    (h₂ : IsRescaledSIRSolution r₀ S₀ I₀ S₂ I₂ R₂) :
    Set.EqOn S₁ S₂ (Set.Ici 0) ∧ Set.EqOn I₁ I₂ (Set.Ici 0) ∧
      Set.EqOn R₁ R₂ (Set.Ici 0) := by
  let w : ℝ → ℝ := fun r ↦ (S₀ + I₀) - S₀ * Real.exp (-r₀ * r) - r
  have hR₁_deriv : ∀ τ ≥ 0, HasDerivAt R₁ (w (R₁ τ)) τ := by
    intro τ hτ
    have hI : I₁ τ = w (R₁ τ) := by
      dsimp [w]
      linarith [h₁.sum_eq hτ, h₁.s_eq_exp hτ]
    exact hI ▸ h₁.hasDerivAt_r hτ
  have hR₂_deriv : ∀ τ ≥ 0, HasDerivAt R₂ (w (R₂ τ)) τ := by
    intro τ hτ
    have hI : I₂ τ = w (R₂ τ) := by
      dsimp [w]
      linarith [h₂.sum_eq hτ, h₂.s_eq_exp hτ]
    exact hI ▸ h₂.hasDerivAt_r hτ
  have hR_eq : Set.EqOn R₁ R₂ (Set.Ici 0) := by
    intro T (hT : 0 ≤ T)
    have hcont₁ : ContinuousOn R₁ (Set.Icc 0 T) := h₁.continuousOn_r.mono Icc_subset_Ici_self
    have hcont₂ : ContinuousOn R₂ (Set.Icc 0 T) := h₂.continuousOn_r.mono Icc_subset_Ici_self
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₁
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₂
    let M : ℝ := max (max M₁ M₂) 0
    have hmem₁ : ∀ τ ∈ Set.Icc 0 T, R₁ τ ∈ Set.Icc (-M) M := fun τ hτ ↦
      abs_le.mp ((hM₁ τ hτ).trans ((le_max_left M₁ M₂).trans (le_max_left _ 0)))
    have hmem₂ : ∀ τ ∈ Set.Icc 0 T, R₂ τ ∈ Set.Icc (-M) M := fun τ hτ ↦
      abs_le.mp ((hM₂ τ hτ).trans ((le_max_right M₁ M₂).trans (le_max_left _ 0)))
    let K : ℝ≥0 := ⟨|S₀| * (Real.exp (|r₀| * M) * |r₀|) + 1, by positivity⟩
    have hw_lip : LipschitzOnWith K w (Set.Icc (-M) M) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      have hx_le : -r₀ * x ≤ |r₀| * M := by
        have h1 : -r₀ * x ≤ |-r₀ * x| := le_abs_self _
        rw [abs_mul, abs_neg] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg r₀))
      have hy_le : -r₀ * y ≤ |r₀| * M := by
        have h1 : -r₀ * y ≤ |-r₀ * y| := le_abs_self _
        rw [abs_mul, abs_neg] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg r₀))
      have hexp : |Real.exp (-r₀ * y) - Real.exp (-r₀ * x)| ≤
          Real.exp (|r₀| * M) * |r₀| * |x - y| := by
        refine (abs_exp_sub_exp_le hy_le hx_le).trans ?_
        have harg : |-r₀ * y - (-r₀ * x)| = |r₀| * |x - y| := by
          have h1 : -r₀ * y - (-r₀ * x) = (-r₀) * (y - x) := by ring
          rw [h1, abs_mul, abs_neg, abs_sub_comm y x]
        rw [harg, mul_assoc]
      rw [Real.dist_eq, Real.dist_eq]
      have hdiff : w x - w y = S₀ * (Real.exp (-r₀ * y) - Real.exp (-r₀ * x)) + (y - x) := by
        dsimp [w]
        ring
      rw [hdiff]
      calc
        |S₀ * (Real.exp (-r₀ * y) - Real.exp (-r₀ * x)) + (y - x)|
          ≤ |S₀ * (Real.exp (-r₀ * y) - Real.exp (-r₀ * x))| + |y - x| := abs_add_le _ _
        _ = |S₀| * |Real.exp (-r₀ * y) - Real.exp (-r₀ * x)| + |x - y| := by
            rw [abs_mul, abs_sub_comm y x]
        _ ≤ |S₀| * (Real.exp (|r₀| * M) * |r₀| * |x - y|) + |x - y| := by gcongr
        _ = (K : ℝ) * |x - y| := by
            change |S₀| * (Real.exp (|r₀| * M) * |r₀| * |x - y|) + |x - y| =
              (|S₀| * (Real.exp (|r₀| * M) * |r₀|) + 1) * |x - y|
            ring
    have heqOn := ODE_solution_unique_of_mem_Icc_right
      (v := fun _ ↦ w) (s := fun _ ↦ Set.Icc (-M) M) (K := K) (a := 0) (b := T)
      (fun _ _ ↦ hw_lip) hcont₁ (fun τ hτ ↦ (hR₁_deriv τ hτ.1).hasDerivWithinAt)
      (fun τ hτ ↦ hmem₁ τ (Ico_subset_Icc_self hτ))
      hcont₂ (fun τ hτ ↦ (hR₂_deriv τ hτ.1).hasDerivWithinAt)
      (fun τ hτ ↦ hmem₂ τ (Ico_subset_Icc_self hτ))
      (h₁.r_zero.trans h₂.r_zero.symm)
    exact heqOn ⟨hT, le_rfl⟩
  have hS_eq : Set.EqOn S₁ S₂ (Set.Ici 0) := by
    intro τ hτ
    rw [h₁.s_eq_exp hτ, h₂.s_eq_exp hτ, hR_eq hτ]
  have hI_eq : Set.EqOn I₁ I₂ (Set.Ici 0) := by
    intro τ hτ
    linarith [h₁.sum_eq hτ, h₂.sum_eq hτ, hS_eq hτ, hR_eq hτ]
  exact ⟨hS_eq, hI_eq, hR_eq⟩

/-- Uniqueness on `[0, ∞)` for solutions of the physical-time SIR differential equations with
`a > 0` and the same initial conditions. -/
theorem eqOn_Ici_of_isSIRSolution {b a S₀ I₀ : ℝ} (ha : 0 < a)
    {S₁ I₁ R₁ S₂ I₂ R₂ : ℝ → ℝ}
    (h₁ : IsSIRSolution b a S₀ I₀ S₁ I₁ R₁)
    (h₂ : IsSIRSolution b a S₀ I₀ S₂ I₂ R₂) :
    Set.EqOn S₁ S₂ (Set.Ici 0) ∧ Set.EqOn I₁ I₂ (Set.Ici 0) ∧
      Set.EqOn R₁ R₂ (Set.Ici 0) := by
  obtain ⟨hS, hI, hR⟩ := eqOn_Ici_of_isRescaledSIRSolution (h₁.rescaled ha) (h₂.rescaled ha)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := hS (mul_nonneg ha.le ht)
    simpa [mul_div_cancel_left₀ t ha.ne'] using h
  · have h := hI (mul_nonneg ha.le ht)
    simpa [mul_div_cancel_left₀ t ha.ne'] using h
  · have h := hR (mul_nonneg ha.le ht)
    simpa [mul_div_cancel_left₀ t ha.ne'] using h

/-- Global existence and uniqueness on `[0, ∞)` for the rescaled SIR initial value problem with
`r₀ > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`. -/
theorem existsUnique_rescaledSIRSolution_on_Ici {r₀ S₀ I₀ : ℝ} (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) :
    ∃ S I R : ℝ → ℝ, IsRescaledSIRSolution r₀ S₀ I₀ S I R ∧
      ∀ S' I' R', IsRescaledSIRSolution r₀ S₀ I₀ S' I' R' →
        Set.EqOn S' S (Set.Ici 0) ∧ Set.EqOn I' I (Set.Ici 0) ∧
          Set.EqOn R' R (Set.Ici 0) :=
  ⟨sirRescaledS r₀ S₀, sirRescaledI r₀ S₀, sirRescaledR r₀ S₀,
    isRescaledSIRSolution_sirRescaled hr₀ hS₀ hI₀,
    fun _ _ _ h' ↦ eqOn_Ici_of_isRescaledSIRSolution h'
      (isRescaledSIRSolution_sirRescaled hr₀ hS₀ hI₀)⟩

/-- Global existence and uniqueness on `[0, ∞)` for the physical-time SIR initial value problem
with `b > 0`, `a > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`. -/
theorem existsUnique_sirSolution_on_Ici {b a S₀ I₀ : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) :
    ∃ S I R : ℝ → ℝ, IsSIRSolution b a S₀ I₀ S I R ∧
      ∀ S' I' R', IsSIRSolution b a S₀ I₀ S' I' R' →
        Set.EqOn S' S (Set.Ici 0) ∧ Set.EqOn I' I (Set.Ici 0) ∧
          Set.EqOn R' R (Set.Ici 0) :=
  ⟨sirS b a S₀, sirI b a S₀, sirR b a S₀,
    isSIRSolution_sir hb ha hS₀ hI₀,
    fun _ _ _ h' ↦ eqOn_Ici_of_isSIRSolution ha h' (isSIRSolution_sir hb ha hS₀ hI₀)⟩

end Papers.arxiv_2104_12029
