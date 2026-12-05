module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, "Existence of steady
   states of the massless Einstein-Vlasov system surrounding a Schwarzschild black hole",
   arXiv:2102.08170 (v1), https://arxiv.org/abs/2102.08170, DOI:
   https://doi.org/10.1007/s00023-021-01104-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08170.Compactness
public import Papers.arxiv_2102_08170.PolytropicZeroHalf
public import Papers.arxiv_2102_08170.Vacuum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relativistic Shell Matter Bounds, Initial Growth, and Return Radius

Formalizes the first half of Section 4 of Håkan Andréasson's proof of Theorem 3.10
(`arXiv:2102.08170v1`) for the `(k = 0, l = 1 / 2, E₀ = 1)` massless Einstein–Vlasov shell system
on `[R₀, R₀ + 50 δ]` under standard Lean axioms:

- **Reduced ODE solution interface (`IsShellOdeSolOn`, `shellLambda`)**: Hawking mass equivalence,
  reduced-to-full Einstein equations, monotonicity of `m` and `μ`, boundary vanishing at `R₀`,
  logarithmic bound `γ(r) ≤ log (r / R₀) ≤ (r - R₀) / R₀`, and the specialized generalized TOV
  integral identity `shell_tov_integral_eq`.
- **Asymptotic matter bounds (`L_thresh`, `L₀_div_sq_bounds_on_shell`,
  `polytropicRhoZeroHalf_approx_on_shell`, `polytropicPressZeroHalf_approx_on_shell`)**: explicit
  `(1 ± 1 / 100)` lower and upper bounds for `ρ(r)` and `p(r)` on `[R₀, R₀ + 50 δ]`.
- **Initial shell growth and return radius (`gammaStar`, `gamma_deriv_ge_half_div_on_I₁`,
  `gamma_ge_on_I₁`, `exists_return_radius_le`)**: `γ'(r) ≥ 1 / (2 r)` on `[R₀, R₀ + δ]` and
  existence of the first return radius `r₂ ∈ (R₀ + δ, R₀ + 11 δ]` where
  `γ(r₂) = γ_* = δ / (2 (R₀ + δ))`.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Section 4,
lines 347–475): equations (21)–(25) and the first two auxiliary lemmas on
`γ'` and `r₂`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2102_08170

section ShellOdeSystem

/-- Solution predicate on `[R₀, Rmax]` for the reduced `(k = 0, l = 1 / 2, E₀ = 1)` static
massless Einstein–Vlasov shell ODE system with Schwarzschild interior data `(M₀, R₀)`. -/
def IsShellOdeSolOn (M₀ L₀ R₀ Rmax : ℝ) (μ m : ℝ → ℝ) : Prop :=
  ContinuousOn μ (Set.Icc R₀ Rmax) ∧
    ContinuousOn m (Set.Icc R₀ Rmax) ∧
    m R₀ = M₀ ∧
    Real.exp (2 * μ R₀) = 1 - 2 * M₀ / R₀ ∧
    (∀ r ∈ Set.Icc R₀ Rmax, 2 * m r / r < 8 / 9) ∧
    (∀ r ∈ Set.Ioo R₀ Rmax,
      HasDerivAt m (4 * Real.pi * r ^ 2 * polytropicRhoZeroHalf 1 L₀ μ r) r) ∧
    (∀ r ∈ Set.Ioo R₀ Rmax,
      HasDerivAt μ
        ((m r / r ^ 2 + 4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ μ r) /
          (1 - 2 * m r / r)) r)

@[simp, grind =]
theorem isShellOdeSolOn_iff (M₀ L₀ R₀ Rmax : ℝ) (μ m : ℝ → ℝ) :
    IsShellOdeSolOn M₀ L₀ R₀ Rmax μ m ↔
      ContinuousOn μ (Set.Icc R₀ Rmax) ∧
        ContinuousOn m (Set.Icc R₀ Rmax) ∧
        m R₀ = M₀ ∧
        Real.exp (2 * μ R₀) = 1 - 2 * M₀ / R₀ ∧
        (∀ r ∈ Set.Icc R₀ Rmax, 2 * m r / r < 8 / 9) ∧
        (∀ r ∈ Set.Ioo R₀ Rmax,
          HasDerivAt m (4 * Real.pi * r ^ 2 * polytropicRhoZeroHalf 1 L₀ μ r) r) ∧
        (∀ r ∈ Set.Ioo R₀ Rmax,
          HasDerivAt μ
            ((m r / r ^ 2 + 4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ μ r) /
              (1 - 2 * m r / r)) r) :=
  Iff.rfl

/-- Restriction of `IsShellOdeSolOn` to a subinterval `[R₀, R'] ⊆ [R₀, Rmax]`. -/
theorem IsShellOdeSolOn.mono {M₀ L₀ R₀ R' Rmax : ℝ} {μ m : ℝ → ℝ}
    (h : IsShellOdeSolOn M₀ L₀ R₀ Rmax μ m) (hR : R' ≤ Rmax) :
    IsShellOdeSolOn M₀ L₀ R₀ R' μ m := by
  rcases h with ⟨hμ, hm, hm0, hμ0, hcomp, hdm, hdμ⟩
  have hsub_cc : Icc R₀ R' ⊆ Icc R₀ Rmax := Icc_subset_Icc_right hR
  have hsub_oo : Ioo R₀ R' ⊆ Ioo R₀ Rmax := Ioo_subset_Ioo_right hR
  exact ⟨hμ.mono hsub_cc, hm.mono hsub_cc, hm0, hμ0, fun r hr ↦ hcomp r (hsub_cc hr),
    fun r hr ↦ hdm r (hsub_oo hr), fun r hr ↦ hdμ r (hsub_oo hr)⟩

/-- Metric coefficient `λ(r) = -(1 / 2) log (1 - 2 m(r) / r)` reconstructed from `m`. -/
noncomputable def shellLambda (m : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / 2) * Real.log (1 - 2 * m r / r)

theorem shellLambda_def (m : ℝ → ℝ) (r : ℝ) :
    shellLambda m r = -(1 / 2) * Real.log (1 - 2 * m r / r) := by rfl

theorem exp_neg_two_mul_shellLambda {m : ℝ → ℝ} {r : ℝ} (h : 2 * m r / r < 1) :
    Real.exp (-2 * shellLambda m r) = 1 - 2 * m r / r := by
  rw [shellLambda_def, show -2 * (-(1 / 2) * Real.log (1 - 2 * m r / r)) =
    Real.log (1 - 2 * m r / r) by ring, Real.exp_log (by linarith)]

theorem exp_neg_shellLambda {m : ℝ → ℝ} {r : ℝ} (h : 2 * m r / r < 1) :
    Real.exp (-shellLambda m r) = Real.sqrt (1 - 2 * m r / r) := by
  have hpos : 0 < 1 - 2 * m r / r := by linarith
  rw [shellLambda_def, show -(-(1 / 2) * Real.log (1 - 2 * m r / r)) =
    Real.log (1 - 2 * m r / r) * (1 / 2) by ring, Real.exp_mul, Real.exp_log hpos,
    Real.sqrt_eq_rpow]

private theorem continuousOn_separable_matter {L₀ : ℝ} (hL₀ : 0 < L₀) {μ M : ℝ → ℝ}
    {U : Set ℝ} (hU : ∀ r ∈ U, 0 < r) (hμ : ContinuousOn μ U) (k : ℕ)
    (P : ℝ → ℝ) (hP : Continuous P)
    (hM : ∀ {r : ℝ}, 0 < r →
      M r = Real.pi ^ 2 * 1 ^ 5 * r * Real.exp (-5 * μ r) *
        ((max (r * 1 * Real.exp (-μ r) / Real.sqrt L₀ - 1) 0) ^ k *
          (P (r * 1 * Real.exp (-μ r) / Real.sqrt L₀) /
            (60 * (r * 1 * Real.exp (-μ r) / Real.sqrt L₀) ^ 5)))) :
    ContinuousOn M U := by
  let τ : ℝ → ℝ := fun r ↦ r * 1 * Real.exp (-μ r) / Real.sqrt L₀
  have hτ : ContinuousOn τ U :=
    ((continuousOn_id.mul continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn hμ.neg)).div_const _
  have hτ_ne : ∀ r ∈ U, 60 * τ r ^ 5 ≠ 0 := fun r hr ↦ by
    have hr_pos : 0 < r := hU r hr
    have hτ_pos : 0 < τ r := div_pos (mul_pos (mul_pos hr_pos zero_lt_one) (Real.exp_pos _))
      (Real.sqrt_pos.mpr hL₀)
    positivity
  have hmax : ContinuousOn (fun r ↦ (max (τ r - 1) 0) ^ k) U :=
    ((hτ.sub continuousOn_const).sup continuousOn_const).pow k
  have hrat : ContinuousOn (fun r ↦ P (τ r) / (60 * τ r ^ 5)) U :=
    (hP.comp_continuousOn hτ).div (continuousOn_const.mul (hτ.pow 5)) hτ_ne
  refine ((((continuousOn_const.mul continuousOn_id).mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hμ))).mul
    (hmax.mul hrat))).congr fun r hr ↦ hM (hU r hr)

private theorem continuousOn_polytropicZeroHalf_triple {L₀ R₀ Rmax : ℝ} (hL₀ : 0 < L₀)
    (hR₀ : 0 < R₀) {μ : ℝ → ℝ} (hμ : ContinuousOn μ (Icc R₀ Rmax)) :
    ContinuousOn (polytropicRhoZeroHalf 1 L₀ μ) (Icc R₀ Rmax) ∧
      ContinuousOn (polytropicPressZeroHalf 1 L₀ μ) (Icc R₀ Rmax) ∧
      ContinuousOn (polytropicTangPressZeroHalf 1 L₀ μ) (Icc R₀ Rmax) := by
  have hU : ∀ r ∈ Icc R₀ Rmax, 0 < r := fun r hr ↦ lt_of_lt_of_le hR₀ hr.1
  refine ⟨continuousOn_separable_matter hL₀ hU hμ 2
      (fun y ↦ 4 * (3 * y ^ 3 + 6 * y ^ 2 + 4 * y + 2)) (by fun_prop) fun hr ↦ ?_,
    continuousOn_separable_matter hL₀ hU hμ 3
      (fun y ↦ 3 * y ^ 2 + 9 * y + 8) (by fun_prop) fun hr ↦ ?_,
    continuousOn_separable_matter hL₀ hU hμ 2
      (fun y ↦ (9 * y ^ 3 + 18 * y ^ 2 + 17 * y + 16) / 2) (by fun_prop) fun hr ↦ ?_⟩
  · rw [polytropicRhoZeroHalf_eq_separable zero_lt_one hL₀ μ hr]
    ring
  · rw [polytropicPressZeroHalf_eq_separable zero_lt_one hL₀ μ hr]
  · rw [polytropicTangPressZeroHalf_eq_separable zero_lt_one hL₀ μ hr]
    ring

/-- On `[R₀, Rmax]`, the mass function `m` of `IsShellOdeSolOn` agrees identically with
`hawkingMass M₀ R₀ (polytropicRhoZeroHalf 1 L₀ μ)`. -/
theorem eq_hawkingMass_of_isShellOdeSolOn {M₀ L₀ R₀ Rmax : ℝ} {μ m : ℝ → ℝ}
    (hL₀ : 0 < L₀) (hR₀ : 0 < R₀) (hsol : IsShellOdeSolOn M₀ L₀ R₀ Rmax μ m) :
    ∀ r ∈ Set.Icc R₀ Rmax,
      m r = hawkingMass M₀ R₀ (polytropicRhoZeroHalf 1 L₀ μ) r := by
  rcases hsol with ⟨hμ, hm, hm0, _, _, hdm, _⟩
  obtain ⟨hρ_cont, _, _⟩ := continuousOn_polytropicZeroHalf_triple hL₀ hR₀ hμ
  intro r hr
  rw [hawkingMass_def]
  rcases eq_or_lt_of_le hr.1 with rfl | hlt
  · simp [hm0]
  · have hint : IntervalIntegrable
        (fun s ↦ s ^ 2 * polytropicRhoZeroHalf 1 L₀ μ s) volume R₀ r :=
      ((continuousOn_pow 2).mul
        (hρ_cont.mono (Icc_subset_Icc_right hr.2))).intervalIntegrable_of_Icc hr.1
    have hftc : ∫ s in R₀..r, 4 * Real.pi * (s ^ 2 * polytropicRhoZeroHalf 1 L₀ μ s) =
        m r - m R₀ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
        (hm.mono (Icc_subset_Icc_right hr.2)) (fun s hs ↦ ?_) (hint.const_mul (4 * Real.pi))
      simpa [mul_assoc] using hdm s ⟨hs.1, hs.2.trans_le hr.2⟩
    rw [intervalIntegral.integral_const_mul] at hftc
    linarith [hm0, hftc]

/-- Monotonicity of `m` on `[R₀, Rmax]` for any solution of `IsShellOdeSolOn`. -/
theorem monotoneOn_mass_of_isShellOdeSolOn {M₀ L₀ R₀ Rmax : ℝ} {μ m : ℝ → ℝ}
    (hL₀ : 0 ≤ L₀) (hR₀ : 0 ≤ R₀) (hsol : IsShellOdeSolOn M₀ L₀ R₀ Rmax μ m) :
    MonotoneOn m (Set.Icc R₀ Rmax) := by
  rcases hsol with ⟨_, hm, _, _, _, hdm, _⟩
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc R₀ Rmax) hm
    (fun r hr ↦ (hdm r (by rwa [interior_Icc] at hr)).hasDerivWithinAt) fun r hr ↦ ?_
  rw [interior_Icc] at hr
  have hr_nn : 0 ≤ r := le_trans hR₀ hr.1.le
  have hρ_nn := polytropicRhoZeroHalf_nonneg 1 hL₀ μ hr_nn
  positivity

/-- Nonnegativity of `deriv μ` on `(R₀, Rmax)` and monotonicity of `μ` on `[R₀, Rmax]`. -/
theorem deriv_mu_nonneg_and_monotoneOn {M₀ L₀ R₀ Rmax : ℝ} {μ m : ℝ → ℝ}
    (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀) (hR₀ : 0 < R₀) (hRmax : R₀ ≤ Rmax)
    (hsol : IsShellOdeSolOn M₀ L₀ R₀ Rmax μ m) :
    (∀ r ∈ Set.Ioo R₀ Rmax, 0 ≤ deriv μ r) ∧ MonotoneOn μ (Set.Icc R₀ Rmax) := by
  have hm_mono := monotoneOn_mass_of_isShellOdeSolOn hL₀ hR₀.le hsol
  rcases hsol with ⟨hμ, _, hm0, _, hcomp, _, hdμ⟩
  have hnn : ∀ r ∈ Set.Ioo R₀ Rmax,
      0 ≤ (m r / r ^ 2 + 4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ μ r) /
        (1 - 2 * m r / r) := by
    intro r hr
    have hr_cc : r ∈ Icc R₀ Rmax := Ioo_subset_Icc_self hr
    have hr_pos : 0 < r := lt_trans hR₀ hr.1
    have hmr : 0 ≤ m r := by
      have hge := hm_mono (left_mem_Icc.mpr hRmax) hr_cc hr.1.le
      linarith [hm0]
    have hp_nn := polytropicPressZeroHalf_nonneg 1 hL₀ μ hr_pos.le
    have hden : 0 < 1 - 2 * m r / r := by linarith [hcomp r hr_cc]
    positivity
  refine ⟨fun r hr ↦ by
      rw [(hdμ r hr).deriv]
      exact hnn r hr,
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc R₀ Rmax) hμ
      (fun r hr ↦ (hdμ r (by rwa [interior_Icc] at hr)).hasDerivWithinAt)
      (fun r hr ↦ hnn r (by rwa [interior_Icc] at hr))⟩

/-- At the inner radius `R₀ = innerShellRadius M₀ L₀`, `γ(R₀) = 0` and all three matter
components `ρ, p, p_T` vanish. -/
theorem gammaExponent_and_matter_init_eq_zero {M₀ L₀ Rmax : ℝ} {μ m : ℝ → ℝ}
    (hM₀ : 0 ≤ M₀) (hL₀ : criticalAngularMomentum M₀ 1 < L₀)
    (hsol : IsShellOdeSolOn M₀ L₀ (innerShellRadius M₀ L₀) Rmax μ m) :
    let R₀ := innerShellRadius M₀ L₀
    gammaExponent μ L₀ R₀ = 0 ∧
      polytropicRhoZeroHalf 1 L₀ μ R₀ = 0 ∧
      polytropicPressZeroHalf 1 L₀ μ R₀ = 0 ∧
      polytropicTangPressZeroHalf 1 L₀ μ R₀ = 0 := by
  intro R₀
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hL₀
  have hL₀_pos : 0 < L₀ := by
    have h0 : 0 ≤ criticalAngularMomentum M₀ 1 := by
      rw [criticalAngularMomentum_def]
      positivity
    exact lt_of_le_of_lt h0 hL₀
  have hspec := innerShellRadius_spec hM₀ hL₀
  rw [vacuumPhotonEq_iff, one_pow] at hspec
  have hμ0 := hsol.2.2.2.1
  have hprod : Real.exp (2 * μ R₀) * (L₀ / R₀ ^ 2) = 1 := by
    rw [hμ0]
    exact hspec
  have hlog : 2 * μ R₀ + Real.log (L₀ / R₀ ^ 2) = 0 := by
    have h1 := congrArg Real.log hprod
    rw [Real.log_mul (Real.exp_ne_zero _) (div_pos hL₀_pos (sq_pos_of_pos hR₀_pos)).ne',
      Real.log_exp, Real.log_one] at h1
    exact h1
  have hγ0 : gammaExponent μ L₀ R₀ = 0 := by
    rw [gammaExponent_def]
    linarith
  have hthresh : R₀ * 1 * Real.exp (-μ R₀) ≤ Real.sqrt L₀ := by
    have hexp := exp_gammaExponent hL₀_pos hR₀_pos (μ := μ)
    rw [hγ0, Real.exp_zero] at hexp
    have hsqrt_pos : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀_pos
    have heq : R₀ * Real.exp (-μ R₀) = Real.sqrt L₀ := by
      simpa using (div_eq_iff hsqrt_pos.ne').mp hexp.symm
    linarith
  exact ⟨hγ0, polytropicRhoZeroHalf_eq_zero_of_le hthresh,
    polytropicPressZeroHalf_eq_zero_of_le hthresh,
    polytropicTangPressZeroHalf_eq_zero_of_le hthresh⟩

/-- Continuity of `gammaExponent μ L₀` on `[R₀, Rmax]` and radial derivative
`γ'(r) = 1 / r - μ'(r)`. -/
theorem continuousOn_and_hasDerivAt_gammaExponent {L₀ R₀ Rmax : ℝ} {μ : ℝ → ℝ}
    (hL₀ : 0 < L₀) (hR₀ : 0 < R₀) (hμ : ContinuousOn μ (Set.Icc R₀ Rmax)) :
    ContinuousOn (gammaExponent μ L₀) (Set.Icc R₀ Rmax) ∧
      ∀ r ∈ Set.Ioo R₀ Rmax, ∀ μ' : ℝ,
        HasDerivAt μ μ' r → HasDerivAt (gammaExponent μ L₀) (1 / r - μ') r := by
  have hquot_cont : ContinuousOn (fun r ↦ L₀ / r ^ 2) (Icc R₀ Rmax) :=
    continuousOn_const.div (continuousOn_pow 2) fun r hr ↦
      pow_ne_zero 2 (lt_of_lt_of_le hR₀ hr.1).ne'
  have hquot_ne : ∀ r ∈ Icc R₀ Rmax, L₀ / r ^ 2 ≠ 0 := fun r hr ↦
    (div_pos hL₀ (sq_pos_of_pos (lt_of_lt_of_le hR₀ hr.1))).ne'
  have hγ_cont : ContinuousOn (gammaExponent μ L₀) (Icc R₀ Rmax) := by
    have heq : gammaExponent μ L₀ = fun r ↦ -μ r - (1 / 2) * Real.log (L₀ / r ^ 2) := by
      ext r
      exact gammaExponent_def μ L₀ r
    rw [heq]
    exact hμ.neg.sub (continuousOn_const.mul (Real.continuousOn_log.comp hquot_cont hquot_ne))
  refine ⟨hγ_cont, fun r hr μ' hμ' ↦ ?_⟩
  have hr_pos : 0 < r := lt_trans hR₀ hr.1
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa [pow_one] using hasDerivAt_pow 2 r
  have hdiv : HasDerivAt (fun s : ℝ ↦ L₀ / s ^ 2) (-(L₀ * (2 * r) / (r ^ 2) ^ 2)) r := by
    convert (hpow.inv (pow_ne_zero 2 hr_pos.ne')).const_mul L₀ using 1
    · ext s
      simp [div_eq_mul_inv]
    · ring
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (L₀ / s ^ 2)) (-2 / r) r := by
    refine (hdiv.log (div_pos hL₀ (sq_pos_of_pos hr_pos)).ne').congr_deriv ?_
    field_simp [hL₀.ne', hr_pos.ne']
  have heq : gammaExponent μ L₀ = fun s ↦ -μ s - (1 / 2) * Real.log (L₀ / s ^ 2) := by
    ext s
    exact gammaExponent_def μ L₀ s
  rw [heq]
  refine (hμ'.neg.sub (hlog.const_mul (1 / 2))).congr_deriv ?_
  ring

/-- Upper bound `γ(r) ≤ log (r / R₀) ≤ (r - R₀) / R₀` on `[R₀, Rmax]` for any solution of
`IsShellOdeSolOn` with `R₀ = innerShellRadius M₀ L₀`. -/
theorem gammaExponent_le_log_and_sub_div {M₀ L₀ Rmax : ℝ} {μ m : ℝ → ℝ}
    (hM₀ : 0 ≤ M₀) (hL₀ : criticalAngularMomentum M₀ 1 < L₀)
    (hRmax : innerShellRadius M₀ L₀ ≤ Rmax)
    (hsol : IsShellOdeSolOn M₀ L₀ (innerShellRadius M₀ L₀) Rmax μ m)
    {r : ℝ} (hr : r ∈ Set.Icc (innerShellRadius M₀ L₀) Rmax) :
    let R₀ := innerShellRadius M₀ L₀
    gammaExponent μ L₀ r ≤ Real.log (r / R₀) ∧
      Real.log (r / R₀) ≤ (r - R₀) / R₀ := by
  intro R₀
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hL₀
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr.1
  have hL₀_pos : 0 < L₀ := by
    have h0 : 0 ≤ criticalAngularMomentum M₀ 1 := by
      rw [criticalAngularMomentum_def]
      positivity
    exact lt_of_le_of_lt h0 hL₀
  obtain ⟨_, hμ_mono⟩ := deriv_mu_nonneg_and_monotoneOn hM₀ hL₀_pos.le hR₀_pos hRmax hsol
  have hμ_ge : μ R₀ ≤ μ r := hμ_mono (left_mem_Icc.mpr hRmax) hr hr.1
  obtain ⟨hγ0, _, _, _⟩ := gammaExponent_and_matter_init_eq_zero hM₀ hL₀ hsol
  have hlog_id : -(1 / 2) * Real.log (L₀ / r ^ 2) + (1 / 2) * Real.log (L₀ / R₀ ^ 2) =
      Real.log (r / R₀) := by
    have h1 : Real.log (L₀ / r ^ 2) = Real.log L₀ - 2 * Real.log r := by
      rw [Real.log_div hL₀_pos.ne' (sq_pos_of_pos hr_pos).ne', Real.log_pow]
      ring
    have h2 : Real.log (L₀ / R₀ ^ 2) = Real.log L₀ - 2 * Real.log R₀ := by
      rw [Real.log_div hL₀_pos.ne' (sq_pos_of_pos hR₀_pos).ne', Real.log_pow]
      ring
    rw [h1, h2, Real.log_div hr_pos.ne' hR₀_pos.ne']
    ring
  have hle1 : gammaExponent μ L₀ r ≤ Real.log (r / R₀) := by
    have hdiff : gammaExponent μ L₀ r = gammaExponent μ L₀ r - gammaExponent μ L₀ R₀ := by
      rw [hγ0, sub_zero]
    rw [hdiff, gammaExponent_def, gammaExponent_def]
    linarith
  have hle2 : Real.log (r / R₀) ≤ (r - R₀) / R₀ := by
    have h := Real.log_le_sub_one_of_pos (div_pos hr_pos hR₀_pos)
    have hsub : r / R₀ - 1 = (r - R₀) / R₀ := by field_simp [hR₀_pos.ne']
    linarith
  exact ⟨hle1, hle2⟩

/-- Packaged generalized TOV integral identity on `[R₀, r]` (`r ∈ [R₀, Rmax]`) directly from
`IsShellOdeSolOn`, using the massless trace relation `ρ + p + 2 p_T = 2 ρ`. -/
theorem shell_tov_integral_eq {M₀ L₀ Rmax : ℝ} {μ m : ℝ → ℝ}
    (hM₀ : 0 ≤ M₀) (hL₀ : criticalAngularMomentum M₀ 1 < L₀)
    (hsol : IsShellOdeSolOn M₀ L₀ (innerShellRadius M₀ L₀) Rmax μ m)
    {r : ℝ} (hr : r ∈ Set.Icc (innerShellRadius M₀ L₀) Rmax) :
    let R₀ := innerShellRadius M₀ L₀
    let lam := shellLambda m
    let ρ := polytropicRhoZeroHalf 1 L₀ μ
    let p := polytropicPressZeroHalf 1 L₀ μ
    (m r / r ^ 2 + 4 * Real.pi * r * p r) * Real.exp (μ r + lam r) - M₀ / r ^ 2 =
      (1 / r ^ 2) * ∫ η in R₀..r,
        8 * Real.pi * η ^ 2 * Real.exp (μ η + lam η) * ρ η := by
  intro R₀ lam ρ p
  set pT := polytropicTangPressZeroHalf 1 L₀ μ
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hL₀
  have hL₀_pos : 0 < L₀ := by
    have h0 : 0 ≤ criticalAngularMomentum M₀ 1 := by
      rw [criticalAngularMomentum_def]
      positivity
    exact lt_of_le_of_lt h0 hL₀
  have hRmax : R₀ ≤ Rmax := hr.1.trans hr.2
  have hsol_r : IsShellOdeSolOn M₀ L₀ R₀ r μ m := hsol.mono hr.2
  have hm_eq := eq_hawkingMass_of_isShellOdeSolOn hL₀_pos hR₀_pos hsol_r
  rcases hsol_r with ⟨hμ_cont, hm_cont, hm0, hμ0, hcomp, hdm, hdμ⟩
  obtain ⟨hρ_cont, hp_cont, hpT_cont⟩ :=
    continuousOn_polytropicZeroHalf_triple hL₀_pos hR₀_pos hμ_cont
  let μ_rhs : ℝ → ℝ := fun s ↦ (m s / s ^ 2 + 4 * Real.pi * s * p s) / (1 - 2 * m s / s)
  let lam_rhs : ℝ → ℝ := fun s ↦ (4 * Real.pi * s * ρ s - m s / s ^ 2) / (1 - 2 * m s / s)
  have hs_ne : ∀ s ∈ Icc R₀ r, s ≠ 0 := fun s hs ↦ (lt_of_lt_of_le hR₀_pos hs.1).ne'
  have hden_pos : ∀ s ∈ Icc R₀ r, 0 < 1 - 2 * m s / s := fun s hs ↦ by linarith [hcomp s hs]
  have hden_cont : ContinuousOn (fun s ↦ 1 - 2 * m s / s) (Icc R₀ r) :=
    continuousOn_const.sub ((continuousOn_const.mul hm_cont).div continuousOn_id hs_ne)
  have hμ'_cont : ContinuousOn μ_rhs (Icc R₀ r) :=
    ((hm_cont.div (continuousOn_pow 2) fun s hs ↦ pow_ne_zero 2 (hs_ne s hs)).add
      ((continuousOn_const.mul continuousOn_id).mul hp_cont)).div
      hden_cont fun s hs ↦ (hden_pos s hs).ne'
  have hlam_cont : ContinuousOn lam (Icc R₀ r) := by
    have heq : lam = fun s ↦ -(1 / 2) * Real.log (1 - 2 * m s / s) := by
      ext s
      exact shellLambda_def m s
    rw [heq]
    exact continuousOn_const.mul
      (Real.continuousOn_log.comp hden_cont fun s hs ↦ (hden_pos s hs).ne')
  have hee12 : ∀ s ∈ Icc R₀ r,
      Real.exp (-2 * lam s) * (2 * s * lam_rhs s - 1) + 1 = 8 * Real.pi * s ^ 2 * ρ s := by
    intro s hs
    have hlt1 : 2 * m s / s < 1 := by linarith [hcomp s hs]
    rw [exp_neg_two_mul_shellLambda hlt1]
    dsimp only [lam_rhs]
    have hd : 1 - 2 * m s / s ≠ 0 := (hden_pos s hs).ne'
    have hs0 : s ≠ 0 := hs_ne s hs
    calc (1 - 2 * m s / s) * (2 * s * ((4 * Real.pi * s * ρ s - m s / s ^ 2) /
          (1 - 2 * m s / s)) - 1) + 1
        = 2 * s * (4 * Real.pi * s * ρ s - m s / s ^ 2) - (1 - 2 * m s / s) + 1 := by
          rw [mul_sub, mul_one, mul_comm (2 * s), div_mul_eq_mul_div, mul_div_cancel₀ _ hd]
          ring
      _ = 8 * Real.pi * s ^ 2 * ρ s := by
          field_simp [hs0]
          ring
  have hee22 : ∀ s ∈ Icc R₀ r,
      Real.exp (-2 * lam s) * (2 * s * μ_rhs s + 1) - 1 = 8 * Real.pi * s ^ 2 * p s := by
    intro s hs
    have hlt1 : 2 * m s / s < 1 := by linarith [hcomp s hs]
    rw [exp_neg_two_mul_shellLambda hlt1]
    dsimp only [μ_rhs]
    have hd : 1 - 2 * m s / s ≠ 0 := (hden_pos s hs).ne'
    have hs0 : s ≠ 0 := hs_ne s hs
    calc (1 - 2 * m s / s) * (2 * s * ((m s / s ^ 2 + 4 * Real.pi * s * p s) /
          (1 - 2 * m s / s)) + 1) - 1
        = 2 * s * (m s / s ^ 2 + 4 * Real.pi * s * p s) + (1 - 2 * m s / s) - 1 := by
          rw [mul_add, mul_one, mul_comm (2 * s), div_mul_eq_mul_div, mul_div_cancel₀ _ hd]
          ring
      _ = 8 * Real.pi * s ^ 2 * p s := by
          field_simp [hs0]
          ring
  have hlam_deriv : ∀ s ∈ Ioo R₀ r, HasDerivAt lam (lam_rhs s) s := by
    intro s hs
    have hs_cc := Ioo_subset_Icc_self hs
    have hs_pos : 0 < s := lt_trans hR₀_pos hs.1
    have hqm : HasDerivAt (fun t ↦ 2 * m t / t)
        ((2 * (4 * Real.pi * s ^ 2 * ρ s) * s - 2 * m s * 1) / s ^ 2) s :=
      ((hdm s hs).const_mul 2).div (hasDerivAt_id s) hs_pos.ne'
    have h1m : HasDerivAt (fun t ↦ 1 - 2 * m t / t)
        (-((2 * (4 * Real.pi * s ^ 2 * ρ s) * s - 2 * m s * 1) / s ^ 2)) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub hqm).congr_deriv (by ring)
    have hlog := h1m.log (hden_pos s hs_cc).ne'
    have heq : lam = fun t ↦ -(1 / 2) * Real.log (1 - 2 * m t / t) := by
      ext t
      exact shellLambda_def m t
    rw [heq]
    refine (hlog.const_mul (-(1 / 2))).congr_deriv ?_
    dsimp only [lam_rhs]
    have hd : 1 - 2 * m s / s ≠ 0 := (hden_pos s hs_cc).ne'
    field_simp [hs_pos.ne', hd]
  have hμ'_diff : ∀ s ∈ Ioo R₀ r, DifferentiableAt ℝ μ_rhs s := by
    intro s hs
    have hs_cc := Ioo_subset_Icc_self hs
    have hs_pos : 0 < s := lt_trans hR₀_pos hs.1
    have hm_d : DifferentiableAt ℝ m s := (hdm s hs).differentiableAt
    have hμ_d : DifferentiableAt ℝ μ s := (hdμ s hs).differentiableAt
    have hp_d : DifferentiableAt ℝ p s :=
      differentiableAt_polytropicPressZeroHalf zero_lt_one hL₀_pos hs_pos hμ_d
    exact ((hm_d.div (differentiableAt_id.pow 2) (pow_ne_zero 2 hs_pos.ne')).add
      (((differentiableAt_const _).mul differentiableAt_id).mul hp_d)).div
      ((differentiableAt_const 1).sub ((hm_d.const_mul 2).div differentiableAt_id hs_pos.ne'))
      (hden_pos s hs_cc).ne'
  have hee4 : ∀ s ∈ Ioo R₀ r,
      deriv μ_rhs s + (μ_rhs s - lam_rhs s) * (μ_rhs s + 1 / s) =
        8 * Real.pi * pT s * Real.exp (2 * lam s) := by
    intro s hs
    have hs_pos : 0 < s := lt_trans hR₀_pos hs.1
    have hev_μ' : deriv μ =ᶠ[𝓝 s] μ_rhs := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact (hdμ t ht).deriv
    have hμ''_eq : deriv (deriv μ) s = deriv μ_rhs s := hev_μ'.deriv_eq
    have hμ'_d : DifferentiableAt ℝ (deriv μ) s := (hμ'_diff s hs).congr_of_eventuallyEq hev_μ'
    have h12_s : einsteinEq12 lam ρ s := by
      rw [einsteinEq12_iff, (hlam_deriv s hs).deriv]
      exact hee12 s (Ioo_subset_Icc_self hs)
    have h22_nhds : ∀ᶠ t in 𝓝 s, einsteinEq22 μ lam p t := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      rw [einsteinEq22_iff, (hdμ t ht).deriv]
      exact hee22 t (Ioo_subset_Icc_self ht)
    have htov_s : tovConservation μ ρ p pT s :=
      tov_polytropicZeroHalf zero_lt_one hL₀_pos hs_pos (hdμ s hs).differentiableAt
    have h4 := einsteinEq4_of_reduced_and_tov hs_pos.ne' hμ'_d
      (hlam_deriv s hs).differentiableAt
      (differentiableAt_polytropicPressZeroHalf zero_lt_one hL₀_pos hs_pos
        (hdμ s hs).differentiableAt) h12_s h22_nhds htov_s
    rw [einsteinEq4_iff, hμ''_eq, (hdμ s hs).deriv, (hlam_deriv s hs).deriv] at h4
    exact h4
  have hlam0 : Real.exp (-2 * lam R₀) = 1 - 2 * M₀ / R₀ := by
    have hlt1 : 2 * m R₀ / R₀ < 1 := by linarith [hcomp R₀ (left_mem_Icc.mpr hr.1)]
    rw [exp_neg_two_mul_shellLambda hlt1, hm0]
  obtain ⟨_, _, hp0, _⟩ := gammaExponent_and_matter_init_eq_zero hM₀ hL₀ hsol
  have hml0 : μ R₀ + lam R₀ = 0 := by
    have h2μ : 2 * μ R₀ = Real.log (1 - 2 * M₀ / R₀) := by rw [← hμ0, Real.log_exp]
    change μ R₀ + shellLambda m R₀ = 0
    rw [shellLambda_def, hm0]
    linarith
  have hint_rhs : IntervalIntegrable
      (fun η ↦ 4 * Real.pi * η ^ 2 * Real.exp (μ η + lam η) * (ρ η + p η + 2 * pT η))
      volume R₀ r :=
    ((((continuousOn_const.mul (continuousOn_pow 2)).mul
      (Real.continuous_exp.comp_continuousOn (hμ_cont.add hlam_cont))).mul
      ((hρ_cont.add hp_cont).add (continuousOn_const.mul hpT_cont)))).intervalIntegrable_of_Icc hr.1
  have hftov := fundamental_tov_integral_eq hR₀_pos hr.1 hμ_cont hμ'_cont hlam_cont
    (fun s hs ↦ ⟨hdμ s hs, (hμ'_diff s hs).hasDerivAt, hlam_deriv s hs⟩)
    hρ_cont hee12 hee22 hee4 hlam0 hp0 hml0 hint_rhs
  dsimp only at hftov
  rw [← hm_eq r (right_mem_Icc.mpr hr.1)] at hftov
  rw [hftov]
  congr 1
  refine intervalIntegral.integral_congr fun η hη ↦ ?_
  have htrace := polytropicPressZeroHalf_add_two_mul_tang 1 L₀ μ η
  change 4 * Real.pi * η ^ 2 * Real.exp (μ η + lam η) *
      (ρ η + p η + 2 * pT η) =
    8 * Real.pi * η ^ 2 * Real.exp (μ η + lam η) * ρ η
  have hsum : ρ η + p η + 2 * pT η = 2 * ρ η := by linarith
  rw [hsum]
  ring

end ShellOdeSystem

section MatterApproximations

/-- Explicit angular momentum threshold `L_thresh M₀` above which `R₀ ≥ 10¹⁰ (M₀ + 1)` and all
Section 4 asymptotic bounds hold with relative error `η = 1 / 100`. -/
noncomputable def L_thresh (M₀ : ℝ) : ℝ :=
  max (54 * M₀ ^ 2 + 1) ((10 ^ 10 * (M₀ + 1) + 4 * M₀ + 1) ^ 2)

theorem L_thresh_def (M₀ : ℝ) :
    L_thresh M₀ = max (54 * M₀ ^ 2 + 1) ((10 ^ 10 * (M₀ + 1) + 4 * M₀ + 1) ^ 2) := by rfl

/-- `L_thresh M₀` lies strictly above `criticalAngularMomentum M₀ 1 = 27 M₀²`. -/
theorem criticalAngularMomentum_lt_L_thresh (M₀ : ℝ) :
    criticalAngularMomentum M₀ 1 < L_thresh M₀ := by
  rw [criticalAngularMomentum_def, L_thresh_def]
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  nlinarith [sq_nonneg M₀]

/-- Lower bound `10¹⁰ (M₀ + 1) ≤ innerShellRadius M₀ L₀` (in particular `R₀ ≥ 1000`) whenever
`M₀ ≥ 0` and `L₀ ≥ L_thresh M₀`. -/
theorem innerShellRadius_ge_of_L_thresh {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀) :
    10 ^ 10 * (M₀ + 1) ≤ innerShellRadius M₀ L₀ ∧ 1000 ≤ innerShellRadius M₀ L₀ := by
  rw [L_thresh_def] at hL₀
  have h54 : 54 * M₀ ^ 2 + 1 ≤ L₀ := le_trans (le_max_left _ _) hL₀
  have hsq : (10 ^ 10 * (M₀ + 1) + 4 * M₀ + 1) ^ 2 ≤ L₀ := le_trans (le_max_right _ _) hL₀
  have hL₀_pos : 0 < L₀ := by nlinarith [sq_nonneg M₀]
  have hsqrtL_pos : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀_pos
  have hsqrt_ge : 10 ^ 10 * (M₀ + 1) + 4 * M₀ + 1 ≤ Real.sqrt L₀ :=
    Real.le_sqrt_of_sq_le hsq
  obtain ⟨hasymp, _⟩ := innerShellRadius_asymptotic hM₀ h54
  have hmul := mul_le_mul_of_nonneg_right hasymp hsqrtL_pos.le
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hsqrtL_pos.ne',
    div_mul_cancel₀ _ hsqrtL_pos.ne'] at hmul
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
  have hmain : 10 ^ 10 * (M₀ + 1) ≤ innerShellRadius M₀ L₀ := by nlinarith
  exact ⟨hmain, by linarith⟩

private theorem L_thresh_shell_params {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀) :
    criticalAngularMomentum M₀ 1 < L₀ ∧ 0 < L₀ ∧
      10 ^ 10 * (M₀ + 1) ≤ innerShellRadius M₀ L₀ ∧ 0 < innerShellRadius M₀ L₀ := by
  have hcrit : criticalAngularMomentum M₀ 1 < L₀ :=
    lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀
  have hR₀_big : 10 ^ 10 * (M₀ + 1) ≤ innerShellRadius M₀ L₀ :=
    (innerShellRadius_ge_of_L_thresh hM₀ hL₀).1
  have hL₀_pos : 0 < L₀ := lt_of_le_of_lt
    (by
      rw [criticalAngularMomentum_def]
      positivity) hcrit
  exact ⟨hcrit, hL₀_pos, hR₀_big, by linarith⟩

/-- Uniform `(1 ± 1 / 500)` control of `L₀ / r²` (Eq. (21)) and `(√L₀ / r)⁵` on
`[R₀, R₀ + 50 δ]` for `L₀ ≥ L_thresh M₀`. -/
theorem L₀_div_sq_bounds_on_shell {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀)
    (hr : r ∈ Set.Icc (innerShellRadius M₀ L₀) (innerShellRadius M₀ L₀ + 50 * shellScale)) :
    (1 - 1 / 500 ≤ L₀ / r ^ 2 ∧ L₀ / r ^ 2 ≤ 1 + 1 / 500) ∧
      (997 / 1000 ≤ (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) ∧
        (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) ≤ 1001 / 1000) := by
  set R₀ := innerShellRadius M₀ L₀
  obtain ⟨hcrit, hL₀_pos, hR₀_big, hR₀_pos⟩ := L_thresh_shell_params hM₀ hL₀
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr.1
  have hspec := innerShellRadius_spec hM₀ hcrit
  rw [vacuumPhotonEq_iff, one_pow] at hspec
  have h2M_le : 2 * M₀ / R₀ ≤ 1 / 50000 := by
    rw [div_le_div_iff₀ hR₀_pos (by norm_num : (0 : ℝ) < 50000)]
    linarith
  have h1_sub_pos : 0 < 1 - 2 * M₀ / R₀ := by linarith
  have hLR0_eq : L₀ / R₀ ^ 2 = 1 / (1 - 2 * M₀ / R₀) := by
    rw [eq_div_iff h1_sub_pos.ne']
    linarith
  have hLR0_ge : 1 ≤ L₀ / R₀ ^ 2 := by
    rw [hLR0_eq, le_div_iff₀ h1_sub_pos]
    linarith [div_nonneg (mul_nonneg zero_le_two hM₀) hR₀_pos.le]
  have hLR0_le : L₀ / R₀ ^ 2 ≤ (10000 / 9999 : ℝ) ^ 2 := by
    rw [hLR0_eq, div_le_iff₀ h1_sub_pos]
    have hlow : (49999 : ℝ) / 50000 ≤ 1 - 2 * M₀ / R₀ := by linarith
    calc (1 : ℝ) ≤ (10000 / 9999 : ℝ) ^ 2 * (49999 / 50000) := by norm_num
      _ ≤ (10000 / 9999 : ℝ) ^ 2 * (1 - 2 * M₀ / R₀) := by gcongr
  have hR0_div_r_ge : 2000 / 2001 ≤ R₀ / r := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2001) hr_pos]
    have h50 : r ≤ R₀ + 50 := by linarith [hr.2, shellScale_lt_one]
    linarith
  have hR0_div_r_le : R₀ / r ≤ 1 := (div_le_one hr_pos).mpr hr.1
  have hLr_eq : L₀ / r ^ 2 = (L₀ / R₀ ^ 2) * (R₀ / r) ^ 2 := by
    have hR₀_ne : R₀ ≠ 0 := hR₀_pos.ne'
    field_simp [hR₀_ne, hr_pos.ne']
  have hLr_ge : (2000 / 2001 : ℝ) ^ 2 ≤ L₀ / r ^ 2 := by
    rw [hLr_eq]
    have hsq : (2000 / 2001 : ℝ) ^ 2 ≤ (R₀ / r) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hR0_div_r_ge 2
    nlinarith
  have hLr_le : L₀ / r ^ 2 ≤ (10000 / 9999 : ℝ) ^ 2 := by
    rw [hLr_eq]
    have hsq : (R₀ / r) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by positivity) hR0_div_r_le 2
    nlinarith [div_pos hL₀_pos (sq_pos_of_pos hR₀_pos)]
  have hsqrt_eq : (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) = (Real.sqrt (L₀ / r ^ 2)) ^ 5 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((L₀ / r ^ 2) ^ ((1 : ℝ) / 2)) 5,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hs_ge : 2000 / 2001 ≤ Real.sqrt (L₀ / r ^ 2) :=
    Real.le_sqrt_of_sq_le hLr_ge
  have hs_le : Real.sqrt (L₀ / r ^ 2) ≤ 10000 / 9999 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000 / 9999)]
    exact Real.sqrt_le_sqrt hLr_le
  refine ⟨⟨by linarith [show (1 : ℝ) - 1 / 500 ≤ (2000 / 2001) ^ 2 by norm_num],
      by linarith [show ((10000 : ℝ) / 9999) ^ 2 ≤ 1 + 1 / 500 by norm_num]⟩,
    ⟨?_, ?_⟩⟩
  · rw [hsqrt_eq]
    calc (997 / 1000 : ℝ) ≤ (2000 / 2001) ^ 5 := by norm_num
      _ ≤ (Real.sqrt (L₀ / r ^ 2)) ^ 5 := pow_le_pow_left₀ (by norm_num) hs_ge 5
  · rw [hsqrt_eq]
    calc (Real.sqrt (L₀ / r ^ 2)) ^ 5 ≤ (10000 / 9999) ^ 5 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_le 5
      _ ≤ 1001 / 1000 := by norm_num

private theorem exp_sub_one_bounds_of_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2000) :
    x ≤ Real.exp x - 1 ∧ Real.exp x - 1 ≤ (2000 / 1999) * x ∧
      1 ≤ Real.exp x ∧ Real.exp x ≤ 2000 / 1999 := by
  have hlow : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hlt1 : x < 1 := by linarith
  have hexp_le : Real.exp x ≤ 1 / (1 - x) :=
    Real.exp_bound_div_one_sub_of_interval hx0 hlt1
  have h1x_pos : 0 < 1 - x := by linarith
  have hinv_le : 1 / (1 - x) ≤ 2000 / 1999 := by
    rw [div_le_div_iff₀ h1x_pos (by norm_num : (0 : ℝ) < 1999)]
    linarith
  have hsub_le : Real.exp x - 1 ≤ (2000 / 1999) * x := by
    have h1 : 1 / (1 - x) - 1 = x * (1 / (1 - x)) := by
      field_simp [h1x_pos.ne']
      ring
    calc Real.exp x - 1 ≤ 1 / (1 - x) - 1 := by linarith
      _ = x * (1 / (1 - x)) := h1
      _ ≤ x * (2000 / 1999) := mul_le_mul_of_nonneg_left hinv_le hx0
      _ = (2000 / 1999) * x := by ring
  exact ⟨hlow, hsub_le, Real.one_le_exp hx0, hexp_le.trans hinv_le⟩

/-- Asymptotic `(1 ± 1 / 100)` lower and upper bounds (Eq. (23)) for
`polytropicRhoZeroHalf 1 L₀ μ r` on `[R₀, R₀ + 50 δ]` wherever `γ(r) ≥ 0`. -/
theorem polytropicRhoZeroHalf_approx_on_shell {M₀ L₀ : ℝ} {μ m : ℝ → ℝ}
    (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀)
    (hsol : IsShellOdeSolOn M₀ L₀ (innerShellRadius M₀ L₀)
      (innerShellRadius M₀ L₀ + 50 * shellScale) μ m)
    {r : ℝ} (hr : r ∈ Set.Icc (innerShellRadius M₀ L₀)
      (innerShellRadius M₀ L₀ + 50 * shellScale))
    (hγ_nn : 0 ≤ gammaExponent μ L₀ r) :
    (99 / 100) * Real.pi ^ 2 * r * (gammaExponent μ L₀ r) ^ 2 ≤
        polytropicRhoZeroHalf 1 L₀ μ r ∧
      polytropicRhoZeroHalf 1 L₀ μ r ≤
        (101 / 100) * Real.pi ^ 2 * r * (gammaExponent μ L₀ r) ^ 2 := by
  set R₀ := innerShellRadius M₀ L₀
  set γ := gammaExponent μ L₀ r
  obtain ⟨hcrit, hL₀_pos, hR₀_big, hR₀_pos⟩ := L_thresh_shell_params hM₀ hL₀
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr.1
  have hRmax : R₀ ≤ R₀ + 50 * shellScale := by linarith [shellScale_pos]
  obtain ⟨hγ_log, hlog_sub⟩ := gammaExponent_le_log_and_sub_div hM₀ hcrit hRmax hsol hr
  have hγ_small : γ ≤ 1 / 2000 := by
    have h50 : r - R₀ ≤ 50 := by linarith [hr.2, shellScale_lt_one]
    have hdiv : (r - R₀) / R₀ ≤ 1 / 2000 := by
      rw [div_le_div_iff₀ hR₀_pos (by norm_num : (0 : ℝ) < 2000)]
      linarith
    exact (hγ_log.trans hlog_sub).trans hdiv
  obtain ⟨_, h5_ge, h5_le⟩ := L₀_div_sq_bounds_on_shell hM₀ hL₀ hr
  obtain ⟨hexp_ge, hexp_le, ht_ge1, ht_le⟩ := exp_sub_one_bounds_of_le hγ_nn hγ_small
  have ht_eq : r * 1 * Real.exp (-μ r) / Real.sqrt L₀ = Real.exp γ := by
    rw [mul_one, ← exp_gammaExponent hL₀_pos hr_pos]
  rw [polytropicRhoZeroHalf_def]
  split_ifs with hle
  · have ht_le1 : Real.exp γ ≤ 1 := by
      rw [← ht_eq]
      exact (div_le_one (Real.sqrt_pos.mpr hL₀_pos)).mpr hle
    have hγ_zero : γ = 0 := le_antisymm (Real.exp_le_one_iff.mp ht_le1) hγ_nn
    simp [hγ_zero]
  · dsimp only
    rw [ht_eq]
    set t := Real.exp γ
    have hpoly_ge : 1 ≤ (3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) / 15 := by
      have ht2 : 1 ≤ t ^ 2 := by nlinarith
      have ht3 : 1 ≤ t ^ 3 := by nlinarith
      linarith
    have hpoly_le : (3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) / 15 ≤ (2000 / 1999) ^ 3 := by
      have ht2_t3 : t ^ 2 ≤ t ^ 3 := by nlinarith
      have ht1_t3 : t ≤ t ^ 3 := by nlinarith
      have h1_t3 : 1 ≤ t ^ 3 := by nlinarith
      have hp_t3 : (3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) / 15 ≤ t ^ 3 := by linarith
      exact hp_t3.trans (pow_le_pow_left₀ (by linarith) ht_le 3)
    have hsq_ge : γ ^ 2 ≤ (t - 1) ^ 2 := pow_le_pow_left₀ hγ_nn hexp_ge 2
    have hsq_le : (t - 1) ^ 2 ≤ (2000 / 1999) ^ 2 * γ ^ 2 := by
      calc (t - 1) ^ 2 ≤ ((2000 / 1999) * γ) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hexp_le 2
        _ = (2000 / 1999) ^ 2 * γ ^ 2 := by ring
    refine ⟨?_, ?_⟩
    · calc (99 / 100) * Real.pi ^ 2 * r * γ ^ 2
          ≤ (997 / 1000) * Real.pi ^ 2 * r * γ ^ 2 := by
            have hnn : 0 ≤ Real.pi ^ 2 * r * γ ^ 2 := by positivity
            nlinarith
        _ = Real.pi ^ 2 * r * (997 / 1000) * γ ^ 2 * 1 := by ring
        _ ≤ Real.pi ^ 2 * r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) * (t - 1) ^ 2 *
              ((3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) / 15) := by
            gcongr
    · have hnum : (1001 / 1000 : ℝ) * (2000 / 1999) ^ 2 * (2000 / 1999) ^ 3 ≤ 101 / 100 := by
        norm_num
      calc Real.pi ^ 2 * r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) * (t - 1) ^ 2 *
            ((3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) / 15)
          ≤ Real.pi ^ 2 * r * (1001 / 1000) * ((2000 / 1999) ^ 2 * γ ^ 2) *
              (2000 / 1999) ^ 3 := by
            gcongr
        _ = ((1001 / 1000) * (2000 / 1999) ^ 2 * (2000 / 1999) ^ 3) *
              (Real.pi ^ 2 * r * γ ^ 2) := by ring
        _ ≤ (101 / 100) * (Real.pi ^ 2 * r * γ ^ 2) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = (101 / 100) * Real.pi ^ 2 * r * γ ^ 2 := by ring

/-- Asymptotic `(1 ± 1 / 100)` lower and upper bounds (Eq. (24)) for
`polytropicPressZeroHalf 1 L₀ μ r` on `[R₀, R₀ + 50 δ]` wherever `γ(r) ≥ 0`. -/
theorem polytropicPressZeroHalf_approx_on_shell {M₀ L₀ : ℝ} {μ m : ℝ → ℝ}
    (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀)
    (hsol : IsShellOdeSolOn M₀ L₀ (innerShellRadius M₀ L₀)
      (innerShellRadius M₀ L₀ + 50 * shellScale) μ m)
    {r : ℝ} (hr : r ∈ Set.Icc (innerShellRadius M₀ L₀)
      (innerShellRadius M₀ L₀ + 50 * shellScale))
    (hγ_nn : 0 ≤ gammaExponent μ L₀ r) :
    (99 / 100) * (Real.pi ^ 2 / 3) * r * (gammaExponent μ L₀ r) ^ 3 ≤
        polytropicPressZeroHalf 1 L₀ μ r ∧
      polytropicPressZeroHalf 1 L₀ μ r ≤
        (101 / 100) * (Real.pi ^ 2 / 3) * r * (gammaExponent μ L₀ r) ^ 3 := by
  set R₀ := innerShellRadius M₀ L₀
  set γ := gammaExponent μ L₀ r
  obtain ⟨hcrit, hL₀_pos, hR₀_big, hR₀_pos⟩ := L_thresh_shell_params hM₀ hL₀
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr.1
  have hRmax : R₀ ≤ R₀ + 50 * shellScale := by linarith [shellScale_pos]
  obtain ⟨hγ_log, hlog_sub⟩ := gammaExponent_le_log_and_sub_div hM₀ hcrit hRmax hsol hr
  have hγ_small : γ ≤ 1 / 2000 := by
    have h50 : r - R₀ ≤ 50 := by linarith [hr.2, shellScale_lt_one]
    have hdiv : (r - R₀) / R₀ ≤ 1 / 2000 := by
      rw [div_le_div_iff₀ hR₀_pos (by norm_num : (0 : ℝ) < 2000)]
      linarith
    exact (hγ_log.trans hlog_sub).trans hdiv
  obtain ⟨_, h5_ge, h5_le⟩ := L₀_div_sq_bounds_on_shell hM₀ hL₀ hr
  obtain ⟨hexp_ge, hexp_le, ht_ge1, ht_le⟩ := exp_sub_one_bounds_of_le hγ_nn hγ_small
  have ht_eq : r * 1 * Real.exp (-μ r) / Real.sqrt L₀ = Real.exp γ := by
    rw [mul_one, ← exp_gammaExponent hL₀_pos hr_pos]
  rw [polytropicPressZeroHalf_def]
  split_ifs with hle
  · have ht_le1 : Real.exp γ ≤ 1 := by
      rw [← ht_eq]
      exact (div_le_one (Real.sqrt_pos.mpr hL₀_pos)).mpr hle
    have hγ_zero : γ = 0 := le_antisymm (Real.exp_le_one_iff.mp ht_le1) hγ_nn
    simp [hγ_zero]
  · dsimp only
    rw [ht_eq]
    set t := Real.exp γ
    have hpoly_ge : 1 / 3 ≤ (3 * t ^ 2 + 9 * t + 8) / 60 := by
      have ht2 : 1 ≤ t ^ 2 := by nlinarith
      linarith
    have hpoly_le : (3 * t ^ 2 + 9 * t + 8) / 60 ≤ (1 / 3) * (2000 / 1999) ^ 2 := by
      have ht1_t2 : t ≤ t ^ 2 := by nlinarith
      have h1_t2 : 1 ≤ t ^ 2 := by nlinarith
      have hp_t2 : (3 * t ^ 2 + 9 * t + 8) / 60 ≤ (1 / 3) * t ^ 2 := by linarith
      exact hp_t2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ht_le 2)
        (by norm_num))
    have hcb_ge : γ ^ 3 ≤ (t - 1) ^ 3 := pow_le_pow_left₀ hγ_nn hexp_ge 3
    have hcb_le : (t - 1) ^ 3 ≤ (2000 / 1999) ^ 3 * γ ^ 3 := by
      calc (t - 1) ^ 3 ≤ ((2000 / 1999) * γ) ^ 3 :=
            pow_le_pow_left₀ (by linarith) hexp_le 3
        _ = (2000 / 1999) ^ 3 * γ ^ 3 := by ring
    refine ⟨?_, ?_⟩
    · calc (99 / 100) * (Real.pi ^ 2 / 3) * r * γ ^ 3
          ≤ (997 / 1000) * (Real.pi ^ 2 / 3) * r * γ ^ 3 := by
            have hnn : 0 ≤ (Real.pi ^ 2 / 3) * r * γ ^ 3 := by positivity
            nlinarith
        _ = Real.pi ^ 2 * r * (997 / 1000) * γ ^ 3 * (1 / 3) := by ring
        _ ≤ Real.pi ^ 2 * r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) * (t - 1) ^ 3 *
              ((3 * t ^ 2 + 9 * t + 8) / 60) := by
            gcongr
    · have hnum : (1001 / 1000 : ℝ) * (2000 / 1999) ^ 3 * (2000 / 1999) ^ 2 ≤ 101 / 100 := by
        norm_num
      calc Real.pi ^ 2 * r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) * (t - 1) ^ 3 *
            ((3 * t ^ 2 + 9 * t + 8) / 60)
          ≤ Real.pi ^ 2 * r * (1001 / 1000) * ((2000 / 1999) ^ 3 * γ ^ 3) *
              ((1 / 3) * (2000 / 1999) ^ 2) := by
            gcongr
        _ = ((1001 / 1000) * (2000 / 1999) ^ 3 * (2000 / 1999) ^ 2) *
              ((Real.pi ^ 2 / 3) * r * γ ^ 3) := by ring
        _ ≤ (101 / 100) * ((Real.pi ^ 2 / 3) * r * γ ^ 3) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = (101 / 100) * (Real.pi ^ 2 / 3) * r * γ ^ 3 := by ring

private theorem matter_upper_of_gamma_le {M₀ L₀ : ℝ} {μ m : ℝ → ℝ}
    (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀)
    (hsol : IsShellOdeSolOn M₀ L₀ (innerShellRadius M₀ L₀)
      (innerShellRadius M₀ L₀ + 50 * shellScale) μ m)
    {r B : ℝ} (hr : r ∈ Set.Icc (innerShellRadius M₀ L₀)
      (innerShellRadius M₀ L₀ + 50 * shellScale))
    (hB_nn : 0 ≤ B) (hγ_le : gammaExponent μ L₀ r ≤ B) :
    polytropicRhoZeroHalf 1 L₀ μ r ≤ (101 / 100) * Real.pi ^ 2 * r * B ^ 2 ∧
      polytropicPressZeroHalf 1 L₀ μ r ≤ (101 / 100) * (Real.pi ^ 2 / 3) * r * B ^ 3 := by
  have hcrit : criticalAngularMomentum M₀ 1 < L₀ :=
    lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀
  have hR₀_pos : 0 < innerShellRadius M₀ L₀ := innerShellRadius_pos hM₀ hcrit
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr.1
  have hL₀_pos : 0 < L₀ := by
    have h0 : 0 ≤ criticalAngularMomentum M₀ 1 := by
      rw [criticalAngularMomentum_def]
      positivity
    exact lt_of_le_of_lt h0 hcrit
  rcases le_or_gt (gammaExponent μ L₀ r) 0 with hγ_np | hγ_pos
  · have hthresh : r * 1 * Real.exp (-μ r) ≤ Real.sqrt L₀ := by
      have hexp := exp_gammaExponent hL₀_pos hr_pos (μ := μ)
      have hle1 : Real.exp (gammaExponent μ L₀ r) ≤ 1 := Real.exp_le_one_iff.mpr hγ_np
      rw [hexp] at hle1
      have h := (div_le_one (Real.sqrt_pos.mpr hL₀_pos)).mp hle1
      linarith
    rw [polytropicRhoZeroHalf_eq_zero_of_le hthresh,
      polytropicPressZeroHalf_eq_zero_of_le hthresh]
    exact ⟨by positivity, by positivity⟩
  · have hρ := (polytropicRhoZeroHalf_approx_on_shell hM₀ hL₀ hsol hr hγ_pos.le).2
    have hp := (polytropicPressZeroHalf_approx_on_shell hM₀ hL₀ hsol hr hγ_pos.le).2
    refine ⟨hρ.trans ?_, hp.trans ?_⟩
    · gcongr
    · gcongr

end MatterApproximations

section InitialGrowthAndReturnRadius

/-- Reference shell level `γ_* = δ / (2 (R₀ + δ))` achieved after the initial interval
`I₁ = [R₀, R₀ + δ]` and crossed again at `r₂`. -/
noncomputable def gammaStar (R₀ : ℝ) : ℝ :=
  shellScale / (2 * (R₀ + shellScale))

theorem gammaStar_def (R₀ : ℝ) :
    gammaStar R₀ = shellScale / (2 * (R₀ + shellScale)) := by rfl

theorem gammaStar_pos {R₀ : ℝ} (hR₀ : 0 ≤ R₀) : 0 < gammaStar R₀ := by
  rw [gammaStar_def]
  have hδ : 0 < shellScale := shellScale_pos
  positivity

/-- Lower bound `γ'(r) ≥ 1 / (2 r)` on the initial interval `I₁ = [R₀, R₀ + δ]`
(stated both for `deriv` on `(R₀, R₀ + δ]` and `derivWithin` on `[R₀, R₀ + δ]`). -/
theorem gamma_deriv_ge_half_div_on_I₁ {M₀ L₀ : ℝ} {μ m : ℝ → ℝ}
    (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀)
    (hsol : IsShellOdeSolOn M₀ L₀ (innerShellRadius M₀ L₀)
      (innerShellRadius M₀ L₀ + 50 * shellScale) μ m) :
    let R₀ := innerShellRadius M₀ L₀
    (∀ r ∈ Set.Ioc R₀ (R₀ + shellScale), 1 / (2 * r) ≤ deriv (gammaExponent μ L₀) r) ∧
      (∀ r ∈ Set.Icc R₀ (R₀ + shellScale),
        1 / (2 * r) ≤ derivWithin (gammaExponent μ L₀) (Set.Icc R₀ (R₀ + shellScale)) r) := by
  intro R₀
  have hcrit : criticalAngularMomentum M₀ 1 < L₀ :=
    lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀
  obtain ⟨hR₀_big, _⟩ := innerShellRadius_ge_of_L_thresh hM₀ hL₀
  have hR₀_pos : 0 < R₀ := by linarith
  have hL₀_pos : 0 < L₀ := by
    have h0 : 0 ≤ criticalAngularMomentum M₀ 1 := by
      rw [criticalAngularMomentum_def]
      positivity
    exact lt_of_le_of_lt h0 hcrit
  have hδ_pos : 0 < shellScale := shellScale_pos
  have hRmax : R₀ ≤ R₀ + 50 * shellScale := by linarith
  have hρp_I₁ : ∀ s ∈ Icc R₀ (R₀ + shellScale),
      polytropicRhoZeroHalf 1 L₀ μ s ≤
          (101 / 100) * Real.pi ^ 2 * s * (shellScale / R₀) ^ 2 ∧
        polytropicPressZeroHalf 1 L₀ μ s ≤
          (101 / 100) * (Real.pi ^ 2 / 3) * s * (shellScale / R₀) ^ 3 := by
    intro s hs
    have hs50 : s ∈ Icc R₀ (R₀ + 50 * shellScale) := ⟨hs.1, by linarith [hs.2]⟩
    obtain ⟨hγ_log, hlog_sub⟩ := gammaExponent_le_log_and_sub_div hM₀ hcrit hRmax hsol hs50
    have hγ_le : gammaExponent μ L₀ s ≤ shellScale / R₀ :=
      (hγ_log.trans hlog_sub).trans (div_le_div_of_nonneg_right (by linarith [hs.2]) hR₀_pos.le)
    exact matter_upper_of_gamma_le hM₀ hL₀ hsol hs50 (by positivity) hγ_le
  have hm_eq := eq_hawkingMass_of_isShellOdeSolOn hL₀_pos hR₀_pos hsol
  obtain ⟨hρ_cont, hp_cont, _⟩ := continuousOn_polytropicZeroHalf_triple hL₀_pos hR₀_pos hsol.1
  have hrhs_bound : ∀ r ∈ Icc R₀ (R₀ + shellScale),
      r * ((m r / r ^ 2 + 4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ μ r) /
        (1 - 2 * m r / r)) ≤ 1 / 2 := by
    intro r hr
    have hr50 : r ∈ Icc R₀ (R₀ + 50 * shellScale) := ⟨hr.1, by linarith [hr.2]⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr.1
    have hratio : r / R₀ ≤ 2001 / 2000 := by
      rw [div_le_div_iff₀ hR₀_pos (by norm_num : (0 : ℝ) < 2000)]
      linarith [hr.2, shellScale_lt_one]
    have hint_le : ∫ s in R₀..r, s ^ 2 * polytropicRhoZeroHalf 1 L₀ μ s ≤
        (r - R₀) * ((101 / 100) * Real.pi ^ 2 * (shellScale / R₀) ^ 2 * r ^ 3) := by
      have hint1 : IntervalIntegrable (fun s ↦ s ^ 2 * polytropicRhoZeroHalf 1 L₀ μ s)
          volume R₀ r :=
        ((continuousOn_pow 2).mul
          (hρ_cont.mono (Icc_subset_Icc_right hr50.2))).intervalIntegrable_of_Icc hr.1
      have hconst : ∫ _ in R₀..r, (101 / 100) * Real.pi ^ 2 * (shellScale / R₀) ^ 2 * r ^ 3 =
          (r - R₀) * ((101 / 100) * Real.pi ^ 2 * (shellScale / R₀) ^ 2 * r ^ 3) := by
        simp [intervalIntegral.integral_const]
        ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hr.1 hint1 intervalIntegrable_const fun s hs ↦ ?_
      have hs_I₁ : s ∈ Icc R₀ (R₀ + shellScale) := ⟨hs.1, hs.2.trans hr.2⟩
      have hρ_s := (hρp_I₁ s hs_I₁).1
      have hs_pos : 0 ≤ s := le_trans hR₀_pos.le hs.1
      have hs3 : s ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hs_pos hs.2 3
      calc s ^ 2 * polytropicRhoZeroHalf 1 L₀ μ s
          ≤ s ^ 2 * ((101 / 100) * Real.pi ^ 2 * s * (shellScale / R₀) ^ 2) :=
            mul_le_mul_of_nonneg_left hρ_s (sq_nonneg s)
        _ = (101 / 100) * Real.pi ^ 2 * (shellScale / R₀) ^ 2 * s ^ 3 := by ring
        _ ≤ (101 / 100) * Real.pi ^ 2 * (shellScale / R₀) ^ 2 * r ^ 3 := by gcongr
    have hmr_div : m r / r ≤ 203 / 1000 := by
      rw [hm_eq r hr50, hawkingMass_def, add_div]
      have hM_div : M₀ / r ≤ 1 / 100000 := by
        have h1 : M₀ / r ≤ M₀ / R₀ := div_le_div_of_nonneg_left hM₀ hR₀_pos hr.1
        have h2 : M₀ / R₀ ≤ 1 / 100000 := by
          rw [div_le_div_iff₀ hR₀_pos (by norm_num : (0 : ℝ) < 100000)]
          linarith
        exact h1.trans h2
      have h2_div : (4 * Real.pi * ∫ s in R₀..r, s ^ 2 * polytropicRhoZeroHalf 1 L₀ μ s) / r ≤
          (101 / 500) * (2001 / 2000) ^ 2 := by
        have hstep1 : (4 * Real.pi * ∫ s in R₀..r, s ^ 2 * polytropicRhoZeroHalf 1 L₀ μ s) / r ≤
            (4 * Real.pi * ((r - R₀) *
              ((101 / 100) * Real.pi ^ 2 * (shellScale / R₀) ^ 2 * r ^ 3))) / r := by
          gcongr
        have hr_sub : r - R₀ ≤ shellScale := by linarith [hr.2]
        have hstep2 : (4 * Real.pi * ((r - R₀) *
            ((101 / 100) * Real.pi ^ 2 * (shellScale / R₀) ^ 2 * r ^ 3))) / r ≤
            (4 * Real.pi * (shellScale *
              ((101 / 100) * Real.pi ^ 2 * (shellScale / R₀) ^ 2 * r ^ 3))) / r := by
          gcongr
        have hid : (4 * Real.pi * (shellScale *
            ((101 / 100) * Real.pi ^ 2 * (shellScale / R₀) ^ 2 * r ^ 3))) / r =
            (101 / 25) * (Real.pi ^ 3 * shellScale ^ 3) * (r / R₀) ^ 2 := by
          field_simp [hr_pos.ne', hR₀_pos.ne']
          ring
        have hpiδ : Real.pi ^ 3 * shellScale ^ 3 = 1 / 20 := by
          rw [shellScale_pow_three]
          field_simp [Real.pi_ne_zero]
        have hsq_r : (r / R₀) ^ 2 ≤ (2001 / 2000) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hratio 2
        calc (4 * Real.pi * ∫ s in R₀..r, s ^ 2 * polytropicRhoZeroHalf 1 L₀ μ s) / r
            ≤ (4 * Real.pi * (shellScale *
                ((101 / 100) * Real.pi ^ 2 * (shellScale / R₀) ^ 2 * r ^ 3))) / r :=
              hstep1.trans hstep2
          _ = (101 / 25) * (1 / 20) * (r / R₀) ^ 2 := by rw [hid, hpiδ]
          _ = (101 / 500) * (r / R₀) ^ 2 := by ring
          _ ≤ (101 / 500) * (2001 / 2000) ^ 2 := by gcongr
      linarith [show (1 : ℝ) / 100000 + (101 / 500) * (2001 / 2000) ^ 2 ≤ 203 / 1000 by norm_num]
    have hp_term : 4 * Real.pi * r ^ 2 * polytropicPressZeroHalf 1 L₀ μ r ≤ 68 / 1000 := by
      have hp_r := (hρp_I₁ r hr).2
      have hpiδ : Real.pi ^ 3 * shellScale ^ 3 = 1 / 20 := by
        rw [shellScale_pow_three]
        field_simp [Real.pi_ne_zero]
      have hcb_r : (r / R₀) ^ 3 ≤ (2001 / 2000) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hratio 3
      calc 4 * Real.pi * r ^ 2 * polytropicPressZeroHalf 1 L₀ μ r
          ≤ 4 * Real.pi * r ^ 2 * ((101 / 100) * (Real.pi ^ 2 / 3) * r * (shellScale / R₀) ^ 3) :=
            mul_le_mul_of_nonneg_left hp_r (by positivity)
        _ = (101 / 75) * (Real.pi ^ 3 * shellScale ^ 3) * (r / R₀) ^ 3 := by
            field_simp [hR₀_pos.ne']
            ring
        _ = (101 / 1500) * (r / R₀) ^ 3 := by
            rw [hpiδ]
            ring
        _ ≤ (101 / 1500) * (2001 / 2000) ^ 3 := by gcongr
        _ ≤ 68 / 1000 := by norm_num
    have hden_ge : 297 / 500 ≤ 1 - 2 * m r / r := by
      rw [mul_div_assoc]
      linarith
    have hden_pos : 0 < 1 - 2 * m r / r := by linarith
    have hrew : r * ((m r / r ^ 2 + 4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ μ r) /
        (1 - 2 * m r / r)) =
        (m r / r + 4 * Real.pi * r ^ 2 * polytropicPressZeroHalf 1 L₀ μ r) /
          (1 - 2 * m r / r) := by
      field_simp [hr_pos.ne', hden_pos.ne']
    rw [hrew, div_le_iff₀ hden_pos]
    linarith
  obtain ⟨hγ_cont, hγ_deriv⟩ := continuousOn_and_hasDerivAt_gammaExponent hL₀_pos hR₀_pos hsol.1
  have hIoc : ∀ r ∈ Ioc R₀ (R₀ + shellScale), 1 / (2 * r) ≤ deriv (gammaExponent μ L₀) r := by
    intro r hr
    have hr_oo : r ∈ Ioo R₀ (R₀ + 50 * shellScale) := ⟨hr.1, by linarith [hr.2]⟩
    have hr_cc : r ∈ Icc R₀ (R₀ + shellScale) := ⟨hr.1.le, hr.2⟩
    have hr_pos : 0 < r := lt_trans hR₀_pos hr.1
    have hd := hγ_deriv r hr_oo _ (hsol.2.2.2.2.2.2 r hr_oo)
    rw [hd.deriv]
    have hmul := hrhs_bound r hr_cc
    have hle : (m r / r ^ 2 + 4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ μ r) /
        (1 - 2 * m r / r) ≤ 1 / (2 * r) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hhalf : 1 / r - 1 / (2 * r) = 1 / (2 * r) := by
      field_simp [hr_pos.ne']
      ring
    linarith
  refine ⟨hIoc, fun r hr ↦ ?_⟩
  have huniq : UniqueDiffWithinAt ℝ (Icc R₀ (R₀ + shellScale)) r :=
    uniqueDiffOn_Icc (by linarith) r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hgt
  · let q : ℝ → ℝ := fun s ↦ 1 / s -
      (m s / s ^ 2 + 4 * Real.pi * s * polytropicPressZeroHalf 1 L₀ μ s) / (1 - 2 * m s / s)
    have hq_cont : ContinuousWithinAt q (Icc R₀ (R₀ + shellScale)) R₀ := by
      have hs_ne : ∀ s ∈ Icc R₀ (R₀ + shellScale), s ≠ 0 := fun s hs ↦
        (lt_of_lt_of_le hR₀_pos hs.1).ne'
      have hd_ne : ∀ s ∈ Icc R₀ (R₀ + shellScale), 1 - 2 * m s / s ≠ 0 := fun s hs ↦ by
        have hcomp := hsol.2.2.2.2.1 s ⟨hs.1, by linarith [hs.2]⟩
        linarith
      have hm_c : ContinuousOn m (Icc R₀ (R₀ + shellScale)) :=
        hsol.2.1.mono (Icc_subset_Icc_right (by linarith))
      have hp_c : ContinuousOn (polytropicPressZeroHalf 1 L₀ μ) (Icc R₀ (R₀ + shellScale)) :=
        hp_cont.mono (Icc_subset_Icc_right (by linarith))
      have hq_on : ContinuousOn q (Icc R₀ (R₀ + shellScale)) :=
        (continuousOn_const.div continuousOn_id hs_ne).sub
          (((hm_c.div (continuousOn_pow 2) fun s hs ↦ pow_ne_zero 2 (hs_ne s hs)).add
            ((continuousOn_const.mul continuousOn_id).mul hp_c)).div
            (continuousOn_const.sub ((continuousOn_const.mul hm_c).div continuousOn_id hs_ne))
            hd_ne)
      exact hq_on R₀ hr
    have hd_within : HasDerivWithinAt (gammaExponent μ L₀) (q R₀)
        (Icc R₀ (R₀ + shellScale)) R₀ := by
      rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp hq_cont ε hε
      refine ⟨η, hη_pos, fun s hs hdist ↦ ?_⟩
      have hs_ioc : s ∈ Ioc R₀ (R₀ + shellScale) :=
        ⟨lt_of_le_of_ne hs.1.1 (Ne.symm hs.2), hs.1.2⟩
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (gammaExponent μ L₀) q hs_ioc.1
        (hγ_cont.mono (Icc_subset_Icc_right (by linarith [hs_ioc.2])))
        fun t ht ↦ hγ_deriv t ⟨ht.1, by linarith [ht.2, hs_ioc.2]⟩ _
          (hsol.2.2.2.2.2.2 t ⟨ht.1, by linarith [ht.2, hs_ioc.2]⟩)
      have hslope_eq : slope (gammaExponent μ L₀) R₀ s = q ξ := by
        rw [slope_def_field]
        exact hξ_eq.symm
      rw [hslope_eq]
      have hξ_cc : ξ ∈ Icc R₀ (R₀ + shellScale) := ⟨hξ_mem.1.le, hξ_mem.2.le.trans hs_ioc.2⟩
      have hξ_dist : dist ξ R₀ < η := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ_mem.1)]
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_ioc.1)] at hdist
        linarith [hξ_mem.2]
      exact hη hξ_cc hξ_dist
    rw [hd_within.derivWithin huniq]
    have hmul := hrhs_bound R₀ ⟨le_rfl, by linarith⟩
    have hle : (m R₀ / R₀ ^ 2 + 4 * Real.pi * R₀ * polytropicPressZeroHalf 1 L₀ μ R₀) /
        (1 - 2 * m R₀ / R₀) ≤ 1 / (2 * R₀) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hhalf : 1 / R₀ - 1 / (2 * R₀) = 1 / (2 * R₀) := by
      field_simp [hR₀_pos.ne']
      ring
    dsimp only [q]
    linarith
  · have hd := hγ_deriv r ⟨hgt, by linarith [hr.2]⟩ _
      (hsol.2.2.2.2.2.2 r ⟨hgt, by linarith [hr.2]⟩)
    rw [hd.hasDerivWithinAt.derivWithin huniq, ← hd.deriv]
    exact hIoc r ⟨hgt, hr.2⟩

/-- Pointwise lower bound `γ(r) ≥ (r - R₀) / (2 r)` on `[R₀, R₀ + δ]` and
`γ(R₀ + δ) ≥ γ_* > 0`. -/
theorem gamma_ge_on_I₁ {M₀ L₀ : ℝ} {μ m : ℝ → ℝ}
    (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀)
    (hsol : IsShellOdeSolOn M₀ L₀ (innerShellRadius M₀ L₀)
      (innerShellRadius M₀ L₀ + 50 * shellScale) μ m) :
    let R₀ := innerShellRadius M₀ L₀
    (∀ r ∈ Set.Icc R₀ (R₀ + shellScale), (r - R₀) / (2 * r) ≤ gammaExponent μ L₀ r) ∧
      gammaStar R₀ ≤ gammaExponent μ L₀ (R₀ + shellScale) := by
  intro R₀
  have hcrit : criticalAngularMomentum M₀ 1 < L₀ :=
    lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hcrit
  have hL₀_pos : 0 < L₀ := by
    have h0 : 0 ≤ criticalAngularMomentum M₀ 1 := by
      rw [criticalAngularMomentum_def]
      positivity
    exact lt_of_le_of_lt h0 hcrit
  obtain ⟨hIoc, _⟩ := gamma_deriv_ge_half_div_on_I₁ hM₀ hL₀ hsol
  obtain ⟨hγ0, _, _, _⟩ := gammaExponent_and_matter_init_eq_zero hM₀ hcrit hsol
  obtain ⟨hγ_cont, hγ_deriv⟩ := continuousOn_and_hasDerivAt_gammaExponent hL₀_pos hR₀_pos hsol.1
  have hmain : ∀ r ∈ Icc R₀ (R₀ + shellScale), (r - R₀) / (2 * r) ≤ gammaExponent μ L₀ r := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hgt
    · rw [sub_self, zero_div]
      exact hγ0.ge
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (gammaExponent μ L₀)
        (deriv (gammaExponent μ L₀)) hgt
        (hγ_cont.mono (Icc_subset_Icc_right (by linarith [hr.2, shellScale_pos])))
        fun t ht ↦ by
          have ht_oo : t ∈ Ioo R₀ (R₀ + 50 * shellScale) :=
            ⟨ht.1, by linarith [ht.2, hr.2, shellScale_pos]⟩
          exact (hγ_deriv t ht_oo _ (hsol.2.2.2.2.2.2 t ht_oo)).differentiableAt.hasDerivAt
      rw [hγ0, sub_zero, eq_div_iff (sub_pos.mpr hgt).ne'] at hξ_eq
      have hξ_pos : 0 < ξ := lt_trans hR₀_pos hξ_mem.1
      have hr_pos : 0 < r := lt_trans hR₀_pos hgt
      have h1 : 1 / (2 * r) ≤ 1 / (2 * ξ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [hξ_mem.2])
      have h2 : 1 / (2 * r) ≤ deriv (gammaExponent μ L₀) ξ :=
        h1.trans (hIoc ξ ⟨hξ_mem.1, hξ_mem.2.le.trans hr.2⟩)
      have hmul := mul_le_mul_of_nonneg_right h2 (sub_pos.mpr hgt).le
      rw [one_div_mul_eq_div] at hmul
      linarith
  refine ⟨hmain, ?_⟩
  rw [gammaStar_def]
  have h := hmain (R₀ + shellScale) ⟨by linarith [shellScale_pos], le_rfl⟩
  ring_nf at h ⊢
  exact h

private theorem exists_first_zero_on_Ioc {a b : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hnear : ∃ a' ∈ Set.Ioo a b, ∀ s ∈ Set.Ioc a a', 0 < g s)
    (hneg : ∃ b' ∈ Set.Ioc a b, g b' ≤ 0) :
    ∃ r ∈ Set.Ioc a b, g r = 0 ∧ ∀ s ∈ Set.Ioo a r, 0 < g s := by
  obtain ⟨a', ha'_mem, ha'_pos⟩ := hnear
  obtain ⟨b', hb'_mem, hb'_le⟩ := hneg
  let S : Set ℝ := {s ∈ Icc a b | a < s ∧ g s ≤ 0}
  have hS_ne : S.Nonempty := ⟨b', ⟨hb'_mem.1.le, hb'_mem.2⟩, hb'_mem.1, hb'_le⟩
  have hS_lb : ∀ s ∈ S, a' ≤ s := by
    intro s hs
    by_contra! hlt
    exact absurd (ha'_pos s ⟨hs.2.1, hlt.le⟩) (not_lt_of_ge hs.2.2)
  have hS_bdd : BddBelow S := ⟨a', hS_lb⟩
  set r := sInf S
  have ha'_le_r : a' ≤ r := le_csInf hS_ne hS_lb
  have hr_le_b' : r ≤ b' := csInf_le hS_bdd ⟨⟨hb'_mem.1.le, hb'_mem.2⟩, hb'_mem.1, hb'_le⟩
  have hr_ioc : r ∈ Ioc a b := ⟨lt_of_lt_of_le ha'_mem.1 ha'_le_r, hr_le_b'.trans hb'_mem.2⟩
  have hr_cc : r ∈ Icc a b := ⟨hr_ioc.1.le, hr_ioc.2⟩
  have hpos_left : ∀ s ∈ Ioo a r, 0 < g s := by
    intro s hs
    by_contra! hle
    have hs_mem : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans hr_ioc.2⟩, hs.1, hle⟩
    exact not_lt_of_ge (csInf_le hS_bdd hs_mem) hs.2
  have hgr_le : g r ≤ 0 := by
    by_contra! hpos
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp (hg_cont r hr_cc) (g r) hpos
    obtain ⟨s, hs_S, hs_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right r hη_pos)
    have hr_le_s : r ≤ s := csInf_le hS_bdd hs_S
    have hdist : dist s r < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_le_s)]
      linarith
    have hlt := hη hs_S.1 hdist
    rw [Real.dist_eq] at hlt
    have hgs_pos : 0 < g s := by linarith [(abs_lt.mp hlt).1]
    exact not_lt_of_ge hs_S.2.2 hgs_pos
  have hgr_ge : 0 ≤ g r := by
    by_contra! hneg_r
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp (hg_cont r hr_cc) (-g r)
      (neg_pos.mpr hneg_r)
    set s := max ((a + r) / 2) (r - η / 2)
    have hs_gt : a < s := lt_max_of_lt_left (by linarith [hr_ioc.1])
    have hs_lt : s < r := max_lt (by linarith [hr_ioc.1]) (by linarith)
    have hs_cc : s ∈ Icc a b := ⟨hs_gt.le, hs_lt.le.trans hr_ioc.2⟩
    have hdist : dist s r < η := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      have hge : r - η / 2 ≤ s := le_max_right _ _
      linarith
    have hlt := hη hs_cc hdist
    rw [Real.dist_eq] at hlt
    have hgs_pos : 0 < g s := hpos_left s ⟨hs_gt, hs_lt⟩
    linarith [(abs_lt.mp hlt).2]
  exact ⟨r, hr_ioc, le_antisymm hgr_le hgr_ge, hpos_left⟩

/-- Existence of the return radius `r₂ ∈ (R₀ + δ, R₀ + 11 δ]` where `γ(r₂) = γ_*` and
`γ(r) > γ_*` for all `r ∈ (R₀ + δ, r₂)`. -/
theorem exists_return_radius_le {M₀ L₀ : ℝ} {μ m : ℝ → ℝ}
    (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀)
    (hsol : IsShellOdeSolOn M₀ L₀ (innerShellRadius M₀ L₀)
      (innerShellRadius M₀ L₀ + 50 * shellScale) μ m) :
    let R₀ := innerShellRadius M₀ L₀
    ∃ r₂ ∈ Set.Ioc (R₀ + shellScale) (R₀ + 11 * shellScale),
      gammaExponent μ L₀ r₂ = gammaStar R₀ ∧
        ∀ r ∈ Set.Ioo (R₀ + shellScale) r₂, gammaStar R₀ < gammaExponent μ L₀ r := by
  intro R₀
  have hcrit : criticalAngularMomentum M₀ 1 < L₀ :=
    lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀
  obtain ⟨hR₀_big, _⟩ := innerShellRadius_ge_of_L_thresh hM₀ hL₀
  have hR₀_pos : 0 < R₀ := by linarith
  have hL₀_pos : 0 < L₀ := by
    have h0 : 0 ≤ criticalAngularMomentum M₀ 1 := by
      rw [criticalAngularMomentum_def]
      positivity
    exact lt_of_le_of_lt h0 hcrit
  have hδ_pos : 0 < shellScale := shellScale_pos
  set r₁ := R₀ + shellScale
  set r_end := R₀ + 11 * shellScale
  obtain ⟨hIoc, _⟩ := gamma_deriv_ge_half_div_on_I₁ hM₀ hL₀ hsol
  obtain ⟨_, hγ_r₁_ge⟩ := gamma_ge_on_I₁ hM₀ hL₀ hsol
  obtain ⟨hγ_cont, hγ_deriv⟩ := continuousOn_and_hasDerivAt_gammaExponent hL₀_pos hR₀_pos hsol.1
  have hr₁_oo : r₁ ∈ Ioo R₀ (R₀ + 50 * shellScale) := ⟨by linarith, by linarith⟩
  have hd_r₁ : HasDerivAt (gammaExponent μ L₀) (deriv (gammaExponent μ L₀) r₁) r₁ :=
    (hγ_deriv r₁ hr₁_oo _ (hsol.2.2.2.2.2.2 r₁ hr₁_oo)).differentiableAt.hasDerivAt
  have hd_r₁_pos : 0 < deriv (gammaExponent μ L₀) r₁ := by
    have hpos1 : 0 < 1 / (2 * r₁) := by positivity
    exact lt_of_lt_of_le hpos1 (hIoc r₁ ⟨by linarith, le_rfl⟩)
  have hnear : ∃ a' ∈ Ioo r₁ r_end, ∀ s ∈ Ioc r₁ a',
      0 < gammaExponent μ L₀ s - gammaStar R₀ := by
    have hslope := hd_r₁.tendsto_slope_zero_right
    obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope
      (deriv (gammaExponent μ L₀) r₁ / 2) (by linarith)
    set a' := r₁ + min (η / 2) shellScale
    have ha'_mem : a' ∈ Ioo r₁ r_end := by
      refine ⟨by linarith [lt_min (half_pos hη_pos) hδ_pos], ?_⟩
      have hle : min (η / 2) shellScale ≤ shellScale := min_le_right _ _
      linarith
    refine ⟨a', ha'_mem, fun s hs ↦ ?_⟩
    set t := s - r₁
    have ht_pos : 0 < t := sub_pos.mpr hs.1
    have ht_lt : dist t 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      have hle : min (η / 2) shellScale ≤ η / 2 := min_le_left _ _
      linarith [hs.2]
    have hlt := hη ht_pos ht_lt
    rw [Real.dist_eq] at hlt
    have hquot_pos : 0 < t⁻¹ • (gammaExponent μ L₀ (r₁ + t) - gammaExponent μ L₀ r₁) := by
      linarith [(abs_lt.mp hlt).1]
    rw [smul_eq_mul, show r₁ + t = s by simp [t]] at hquot_pos
    have hdiff_pos : 0 < gammaExponent μ L₀ s - gammaExponent μ L₀ r₁ := by
      by_contra! hnp
      have : t⁻¹ * (gammaExponent μ L₀ s - gammaExponent μ L₀ r₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht_pos).le hnp
      linarith
    linarith
  have hnot_all_ge : ∃ b' ∈ Ioc r₁ r_end, gammaExponent μ L₀ b' - gammaStar R₀ ≤ 0 := by
    by_contra! hall
    have hall_ge : ∀ s ∈ Icc r₁ r_end, gammaStar R₀ ≤ gammaExponent μ L₀ s := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · exact hγ_r₁_ge
      · linarith [hall s ⟨hgt, hs.2⟩]
    have hm_eq := eq_hawkingMass_of_isShellOdeSolOn hL₀_pos hR₀_pos hsol
    obtain ⟨hρ_cont, _, _⟩ := continuousOn_polytropicZeroHalf_triple hL₀_pos hR₀_pos hsol.1
    have hint1 : IntervalIntegrable (fun s ↦ s ^ 2 * polytropicRhoZeroHalf 1 L₀ μ s)
        volume R₀ r₁ :=
      ((continuousOn_pow 2).mul
        (hρ_cont.mono (Icc_subset_Icc_right (by linarith)))).intervalIntegrable_of_Icc
        (by linarith)
    have hint2 : IntervalIntegrable (fun s ↦ s ^ 2 * polytropicRhoZeroHalf 1 L₀ μ s)
        volume r₁ r_end :=
      ((continuousOn_pow 2).mul (hρ_cont.mono (by
        intro s hs
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))).intervalIntegrable_of_Icc
        (by linarith)
    have hint1_nn : 0 ≤ ∫ s in R₀..r₁, s ^ 2 * polytropicRhoZeroHalf 1 L₀ μ s :=
      intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
        mul_nonneg (sq_nonneg s)
          (polytropicRhoZeroHalf_nonneg 1 hL₀_pos.le μ (by linarith [hs.1]))
    have hint2_ge : (10 * shellScale) *
        ((99 / 100) * Real.pi ^ 2 * (gammaStar R₀) ^ 2 * r₁ ^ 3) ≤
        ∫ s in r₁..r_end, s ^ 2 * polytropicRhoZeroHalf 1 L₀ μ s := by
      have hconst : ∫ _ in r₁..r_end,
          (99 / 100) * Real.pi ^ 2 * (gammaStar R₀) ^ 2 * r₁ ^ 3 =
          (10 * shellScale) * ((99 / 100) * Real.pi ^ 2 * (gammaStar R₀) ^ 2 * r₁ ^ 3) := by
        simp [intervalIntegral.integral_const, r₁, r_end]
        ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint2
        fun s hs ↦ ?_
      have hs50 : s ∈ Icc R₀ (R₀ + 50 * shellScale) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hγs_ge : gammaStar R₀ ≤ gammaExponent μ L₀ s := hall_ge s hs
      have hγs_nn : 0 ≤ gammaExponent μ L₀ s :=
        le_trans (gammaStar_pos hR₀_pos.le).le hγs_ge
      have hρ_s := (polytropicRhoZeroHalf_approx_on_shell hM₀ hL₀ hsol hs50 hγs_nn).1
      have hsq_ge : (gammaStar R₀) ^ 2 ≤ (gammaExponent μ L₀ s) ^ 2 :=
        pow_le_pow_left₀ (gammaStar_pos hR₀_pos.le).le hγs_ge 2
      have hr₁_nn : 0 ≤ r₁ := by positivity
      have hs3_ge : r₁ ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hr₁_nn hs.1 3
      calc (99 / 100) * Real.pi ^ 2 * (gammaStar R₀) ^ 2 * r₁ ^ 3
          ≤ (99 / 100) * Real.pi ^ 2 * (gammaExponent μ L₀ s) ^ 2 * s ^ 3 := by gcongr
        _ = s ^ 2 * ((99 / 100) * Real.pi ^ 2 * s * (gammaExponent μ L₀ s) ^ 2) := by ring
        _ ≤ s ^ 2 * polytropicRhoZeroHalf 1 L₀ μ s :=
            mul_le_mul_of_nonneg_left hρ_s (sq_nonneg s)
    have hm_end_ge : (99 / 200) * r₁ ≤ m r_end := by
      have hrend50 : r_end ∈ Icc R₀ (R₀ + 50 * shellScale) := ⟨by linarith, by linarith⟩
      rw [hm_eq r_end hrend50, hawkingMass_def,
        ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hpiδ : Real.pi ^ 3 * shellScale ^ 3 = 1 / 20 := by
        rw [shellScale_pow_three]
        field_simp [Real.pi_ne_zero]
      have hr₁_pos : 0 < r₁ := by positivity
      have hval : 4 * Real.pi * ((10 * shellScale) *
          ((99 / 100) * Real.pi ^ 2 * (gammaStar R₀) ^ 2 * r₁ ^ 3)) = (99 / 200) * r₁ := by
        rw [gammaStar_def]
        change 4 * Real.pi * ((10 * shellScale) *
            ((99 / 100) * Real.pi ^ 2 * (shellScale / (2 * r₁)) ^ 2 * r₁ ^ 3)) =
          (99 / 200) * r₁
        calc 4 * Real.pi * ((10 * shellScale) *
              ((99 / 100) * Real.pi ^ 2 * (shellScale / (2 * r₁)) ^ 2 * r₁ ^ 3))
            = (99 / 10) * (Real.pi ^ 3 * shellScale ^ 3) * r₁ := by
              field_simp [hr₁_pos.ne']
              ring
          _ = (99 / 200) * r₁ := by
              rw [hpiδ]
              ring
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) hint1_nn,
        mul_le_mul_of_nonneg_left hint2_ge (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
    have hrend_pos : 0 < r_end := by positivity
    have hrat_ge : 9 / 10 ≤ r₁ / r_end := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) hrend_pos]
      dsimp only [r₁, r_end]
      linarith [shellScale_lt_one]
    have hcomp_ge : 891 / 1000 ≤ 2 * m r_end / r_end := by
      calc (891 / 1000 : ℝ) = 2 * (99 / 200) * (9 / 10) := by norm_num
        _ ≤ 2 * (99 / 200) * (r₁ / r_end) := by gcongr
        _ = 2 * ((99 / 200) * r₁) / r_end := by ring
        _ ≤ 2 * m r_end / r_end := by gcongr
    have hcomp_lt := hsol.2.2.2.2.1 r_end ⟨by linarith, by linarith⟩
    linarith
  have hg_cont : ContinuousOn (fun s ↦ gammaExponent μ L₀ s - gammaStar R₀) (Icc r₁ r_end) :=
    (hγ_cont.mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩).sub continuousOn_const
  obtain ⟨r₂, hr₂_mem, hr₂_eq, hr₂_pos⟩ := exists_first_zero_on_Ioc hg_cont hnear hnot_all_ge
  exact ⟨r₂, hr₂_mem, sub_eq_zero.mp hr₂_eq, fun r hr ↦ sub_pos.mp (hr₂_pos r hr)⟩

end InitialGrowthAndReturnRadius

end Papers.arxiv_2102_08170

