module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janne Heittokangas, Katsuya Ishizaki,
   Kazuya Tohge, Zhi-Tao Wen, "Dual exponential polynomials and a problem of Ozawa",
   arXiv:2101.12473, https://arxiv.org/abs/2101.12473, DOI: https://doi.org/10.1017/prm.2021.29.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Complex.ExpPoly.ValueDistribution
public import Papers.arxiv_2101_12473.Defs

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.RationalFunction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2101_12473.IntroExamples

/-!
# Example 1.6: Infinite-Order Solutions, Reduction-of-Order Errata, and Perturbation

This module formalizes Example 1.6 and its perturbation from Section 1 of `arXiv:2101.12473`
under standard Lean axioms:

1. **Unperturbed equation (`\eqref{f1}`)**: coefficients `infiniteOrderA n` (exact order `1`) and
   `infiniteOrderB n` (exact order `0`, with `T(r, B) = o(T(r, A))`), and zero-free infinite-order
   solution `infiniteOrderF₁ n`.
2. **Reduction-of-order errata and companion solution**:
   - Disproof of the printed reduction-of-order integrand
     (`infiniteOrder_printed_integrand_erratum`), which differs from
     `exp(-ζ) / infiniteOrderF₁ n ζ` and yields a function failing the second-order ODE at
     `z = π * I` for every primitive `P_wrong`.
   - Proof of the true first-order reduction equation and disproof of the printed first-order ODE
     (`infiniteOrder_firstOrder_ode_and_printed_erratum`).
   - Existence of a linearly independent entire infinite-order companion `g`
     (`exists_infiniteOrder_companion`), and proof that every nontrivial entire solution of the
     unperturbed equation has infinite Nevanlinna order (`infiniteOrder_all_nontrivial_solutions`).
3. **Perturbed equation (`\eqref{f2}`) and logarithmic derivatives**:
   - Perturbed coefficients `perturbedA n`, `perturbedB n` and exponential polynomial solution
     `perturbedF₂ n` (`perturbedF₂_props`, strongly dual to `perturbedA n`).
   - Comparison of logarithmic derivatives: `(infiniteOrderF₁ n)' / infiniteOrderF₁ n` is an
     exponential polynomial of exact order `1`, whereas `(perturbedF₂ n)' / perturbedF₂ n` equals an
     irreducible rational function in `exp z` and is not an exponential polynomial.

## Source correspondence

Corresponds to `main.tex` lines 281–317 (`\label{infiniteorder}`,
`\eqref{f1}`, `\eqref{f2}`), including definitional expansions `infiniteOrderF₁_def`,
`perturbedF₂_def`, `perturbedF₂LogDerivNum_def`, and `perturbedF₂LogDerivDen_def`.
-/

public section

namespace Papers.arxiv_2101_12473

open Asymptotics Complex Filter Polynomial Real Set
open scoped ENNReal NNReal Topology

/-! ### Private Analytic, Growth, and Arithmetic Helpers -/

private lemma meromorphic_of_differentiable {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Meromorphic g :=
  fun z ↦ ((hg.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt

private lemma nevanlinnaOrder_eq_top_of_eventually_posLog_ge_exp {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hw : ∃ z : ℝ → ℂ, (∀ᶠ r in atTop, ‖z r‖ ≤ r / 2) ∧
      ∀ᶠ r in atTop, c * Real.exp (b * r) ≤ Real.posLog ‖f (z r)‖) :
    ValueDistribution.nevanlinnaOrder f = ⊤ ∧ ¬ IsExpPoly f := by
  obtain ⟨z, hz_norm, hz_log⟩ := hw
  have hnot : ¬ ValueDistribution.IsFiniteNevanlinnaOrder f := by
    intro hfin
    obtain ⟨σ, _, hσ⟩ := ValueDistribution.isFiniteNevanlinnaOrder_iff.mp hfin
    have hexp_le : ∀ᶠ r in atTop,
        (c / 3) * Real.exp (b * r) ≤ ValueDistribution.characteristic f ⊤ r := by
      filter_upwards [hz_norm, hz_log, eventually_ge_atTop (1 : ℝ)] with r hzn hzl hr
      have hlt : ‖z r‖ < r := hzn.trans_lt (by linarith)
      have hposlog :=
        ValueDistribution.posLog_norm_le_characteristic_of_differentiable hf (z r) hlt
      have hquot : (r + ‖z r‖) / (r - ‖z r‖) ≤ 3 :=
        (div_le_iff₀ (sub_pos.mpr hlt)).mpr (by linarith)
      have h3 : Real.posLog ‖f (z r)‖ ≤ 3 * ValueDistribution.characteristic f ⊤ r :=
        hposlog.trans (mul_le_mul_of_nonneg_right hquot
          (ValueDistribution.characteristic_nonneg hr))
      linarith
    have hexp_O : (fun r : ℝ ↦ Real.exp (b * r)) =O[atTop] fun r : ℝ ↦ r ^ (σ + 1) := by
      refine (IsBigO.of_bound (3 / c) ?_).trans (hσ (σ + 1) (by linarith))
      filter_upwards [hexp_le, eventually_ge_atTop (1 : ℝ)] with r hr hpos
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (ValueDistribution.characteristic_nonneg hpos)]
      calc Real.exp (b * r) = (3 / c) * ((c / 3) * Real.exp (b * r)) := by field_simp [hc.ne']
        _ ≤ (3 / c) * ValueDistribution.characteristic f ⊤ r :=
            mul_le_mul_of_nonneg_left hr (by positivity)
    have ho : (fun r : ℝ ↦ r ^ (σ + 1)) =o[atTop] fun r : ℝ ↦ r ^ (σ + 1) :=
      (isLittleO_rpow_exp_pos_mul_atTop (σ + 1) hb).trans_isBigO hexp_O
    obtain ⟨r, hr_bd, hr1⟩ :=
      ((ho.bound (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop (1 : ℝ))).exists
    have hr_pos := Real.rpow_pos_of_pos (zero_lt_one.trans_le hr1) (σ + 1)
    rw [Real.norm_of_nonneg hr_pos.le] at hr_bd
    linarith
  exact ⟨ValueDistribution.nevanlinnaOrder_eq_top_iff.mpr hnot,
    fun hep ↦ hnot hep.isFiniteNevanlinnaOrder⟩

private lemma order_one_exp_neg {f F₀ : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hF₀ : IsExpPolyOfOrderLe 0 F₀) (hf : ∀ z : ℂ, f z = F₀ z + a * Complex.exp (-z)) :
    IsExpPolyOfOrderLe 1 f ∧ exactExpOrder f = 1 := by
  have hu := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl (f := f) (W := {-1})
    (F := fun _ _ ↦ a) (by norm_num) hF₀ (fun _ _ ↦ isExpPolyOfOrderLe_const 0 a)
    (fun _ _ h0 ↦ ha (congr_fun h0 0)) fun z ↦ by
      rw [Finset.sum_singleton, pow_one, neg_one_mul, hf z]
  exact ⟨hu.1, (exactExpOrder_eq_iff hu.1).mpr (Or.inr ⟨-1, hu.2.1 ▸ by simp⟩)⟩

private lemma characteristic_const_isLittleO_expPoly {A : ℂ → ℂ} (b : ℂ)
    (hA_ep : IsExpPoly A) (hA_ord : 1 ≤ exactExpOrder A) :
    ValueDistribution.characteristic (fun _ : ℂ ↦ b) ⊤ =o[atTop]
      ValueDistribution.characteristic A ⊤ := by
  have hBc : (fun _ : ℂ ↦ b) = ValueDistribution.evalRatFunc (RatFunc.C b) :=
    funext fun z ↦ (ValueDistribution.evalRatFunc_C b z).symm
  rw [hBc]
  exact (ValueDistribution.isBigO_characteristic_evalRatFunc_log _).trans_isLittleO
    ((Complex.isLittleO_log_characteristic_iff hA_ep).mpr hA_ord)

private lemma int_three_sub_ne_zero (c : ℤ) (hc : c % 3 ≠ 0) (n : ℤ) :
    ((c : ℂ) - 3 * (n : ℂ)) ≠ 0 := by
  intro h
  have hz : (((c - 3 * n : ℤ) : ℂ)) = 0 := by push_cast; exact h
  have hi : c - 3 * n = 0 := Int.cast_eq_zero.mp hz
  omega

private lemma denom_ne_zero_real (n : ℤ) (k : ℕ) :
    ((k : ℝ) + 8 / 3 - (n : ℝ)) ≠ 0 := by
  intro h
  have h3 : (((3 * (k : ℤ) + 8 - 3 * n : ℤ) : ℝ)) = 0 := by push_cast; linarith
  have hi : 3 * (k : ℤ) + 8 - 3 * n = 0 := Int.cast_eq_zero.mp h3
  omega

private lemma nevanlinnaOrder_eq_top_of_const_mul {f : ℂ → ℂ} {c : ℂ} (_hc : c ≠ 0)
    (hf_mero : Meromorphic f)
    (hord : ValueDistribution.nevanlinnaOrder (fun z ↦ c * f z) = ⊤) :
    ValueDistribution.nevanlinnaOrder f = ⊤ := by
  have hmul : (fun z ↦ c * f z) = (fun _ ↦ c) * f := rfl
  have hle : ValueDistribution.nevanlinnaOrder (fun z ↦ c * f z) ≤
      ValueDistribution.nevanlinnaOrder f := by
    rw [hmul]
    have h0 : ValueDistribution.nevanlinnaOrder (fun _ : ℂ ↦ c) = 0 := by
      simpa using ValueDistribution.nevanlinnaOrder_polynomial_eval (Polynomial.C c)
    exact (ValueDistribution.nevanlinnaOrder_mul_le
      (meromorphic_of_differentiable (differentiable_const c)) hf_mero).trans (by simp [h0])
  rw [hord] at hle
  exact top_le_iff.mp hle

/-! ### 1. Unperturbed Equation (`\eqref{f1}`) -/

/-- First-order coefficient `A₁(n, z) = -5/3 + n + (2/3) exp (-z)` of the unperturbed
infinite-order equation. -/
noncomputable def infiniteOrderA (n : ℤ) (z : ℂ) : ℂ :=
  -5 / 3 + (n : ℂ) + (2 / 3 : ℂ) * Complex.exp (-z)

/-- Unapplied definitional expansion of `infiniteOrderA`. -/
theorem infiniteOrderA_def (n : ℤ) :
    infiniteOrderA n = fun z ↦ -5 / 3 + (n : ℂ) + (2 / 3 : ℂ) * Complex.exp (-z) := by rfl

/-- Pointwise evaluation of `infiniteOrderA`. -/
@[simp, grind =]
theorem infiniteOrderA_apply (n : ℤ) (z : ℂ) :
    infiniteOrderA n z = -5 / 3 + (n : ℂ) + (2 / 3 : ℂ) * Complex.exp (-z) := by rfl

/-- Zeroth-order coefficient `B₁(n, z) = -8/3 + n` of the unperturbed infinite-order
equation. -/
noncomputable def infiniteOrderB (n : ℤ) (_ : ℂ) : ℂ :=
  -8 / 3 + (n : ℂ)

/-- Unapplied definitional expansion of `infiniteOrderB`. -/
theorem infiniteOrderB_def (n : ℤ) :
    infiniteOrderB n = fun _ ↦ -8 / 3 + (n : ℂ) := by rfl

/-- Pointwise evaluation of `infiniteOrderB`. -/
@[simp, grind =]
theorem infiniteOrderB_apply (n : ℤ) (z : ℂ) :
    infiniteOrderB n z = -8 / 3 + (n : ℂ) := by rfl

/-- Zero-free infinite-order solution `f₁(z) = exp ((2/3) exp (-z) + (8/3 - n) z)` of
`f'' + infiniteOrderA n f' + infiniteOrderB n f = 0`. -/
noncomputable def infiniteOrderF₁ (n : ℤ) (z : ℂ) : ℂ :=
  Complex.exp ((2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ)) * z)

/-- Unapplied definitional expansion of `infiniteOrderF₁`. -/
theorem infiniteOrderF₁_def (n : ℤ) :
    infiniteOrderF₁ n =
      fun z ↦ Complex.exp ((2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ)) * z) := by rfl

/-- Pointwise evaluation of `infiniteOrderF₁`. -/
@[simp, grind =]
theorem infiniteOrderF₁_apply (n : ℤ) (z : ℂ) :
    infiniteOrderF₁ n z =
      Complex.exp ((2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ)) * z) := by rfl

private lemma hasDerivAt_infiniteOrderF₁ (n : ℤ) (z : ℂ) :
    HasDerivAt (infiniteOrderF₁ n)
      ((-(2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ))) * infiniteOrderF₁ n z) z := by
  have harg : HasDerivAt (fun w ↦ (2 / 3 : ℂ) * Complex.exp (-w) + (8 / 3 - (n : ℂ)) * w)
      (-(2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ))) z := by
    have h1 := ((hasDerivAt_neg z).cexp.const_mul (2 / 3 : ℂ))
    have h2 := (hasDerivAt_id' z).const_mul (8 / 3 - (n : ℂ))
    convert h1.add h2 using 1
    ring
  rw [infiniteOrderF₁_def]
  convert harg.cexp using 1
  ring

private lemma differentiable_infiniteOrderF₁ (n : ℤ) : Differentiable ℂ (infiniteOrderF₁ n) :=
  fun z ↦ (hasDerivAt_infiniteOrderF₁ n z).differentiableAt

/-- Coefficient growth and exponential-order properties for the unperturbed equation:
`infiniteOrderA n` is an exponential polynomial of exact order `1`, `infiniteOrderB n` has
exact order `0`, `nevanlinnaOrder (infiniteOrderB n) < nevanlinnaOrder (infiniteOrderA n)`,
and `T(r, infiniteOrderB n) = o(T(r, infiniteOrderA n))`. -/
theorem infiniteOrder_unperturbed_coeffs_props (n : ℤ) :
    IsExpPoly (infiniteOrderA n) ∧ exactExpOrder (infiniteOrderA n) = 1 ∧
      IsExpPoly (infiniteOrderB n) ∧ exactExpOrder (infiniteOrderB n) = 0 ∧
      ValueDistribution.nevanlinnaOrder (infiniteOrderB n) <
        ValueDistribution.nevanlinnaOrder (infiniteOrderA n) ∧
      ValueDistribution.characteristic (infiniteOrderB n) ⊤ =o[atTop]
        ValueDistribution.characteristic (infiniteOrderA n) ⊤ := by
  obtain ⟨hA_le, hA_ord⟩ := order_one_exp_neg (f := infiniteOrderA n)
    (F₀ := fun _ ↦ -5 / 3 + (n : ℂ)) (a := 2 / 3) (by norm_num)
    (isExpPolyOfOrderLe_const 0 _) (fun z ↦ rfl)
  have hB_eq : infiniteOrderB n = (Polynomial.C (-8 / 3 + (n : ℂ))).eval :=
    funext fun z ↦ by simp
  have hB_ep : IsExpPoly (infiniteOrderB n) := by
    rw [hB_eq]; exact IsExpPoly.polynomial_eval _
  have hB_ord : exactExpOrder (infiniteOrderB n) = 0 := by
    rw [hB_eq]; exact exactExpOrder_polynomial_eval _
  refine ⟨hA_le.isExpPoly, hA_ord, hB_ep, hB_ord, ?_, ?_⟩
  · rw [nevanlinnaOrder_eq_exactExpOrder hB_ep, nevanlinnaOrder_eq_exactExpOrder hA_le.isExpPoly,
      hB_ord, hA_ord]
    simp
  · rw [infiniteOrderB_def]
    exact characteristic_const_isLittleO_expPoly _ hA_le.isExpPoly (by omega)

/-- Properties of `infiniteOrderF₁ n`: zero-free on `ℂ`, exponent of exact exponential order `1`,
solves the unperturbed ODE, has `nevanlinnaOrder = ⊤`, and is not an exponential polynomial. -/
theorem infiniteOrderF₁_props (n : ℤ) :
    (∀ z : ℂ, infiniteOrderF₁ n z ≠ 0) ∧
      (IsExpPoly (fun z ↦ (2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ)) * z) ∧
        exactExpOrder (fun z ↦ (2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ)) * z) = 1) ∧
      IsSecondOrderLinearODESolution (infiniteOrderA n) (infiniteOrderB n) (infiniteOrderF₁ n) ∧
      ValueDistribution.nevanlinnaOrder (infiniteOrderF₁ n) = ⊤ ∧
      ¬ IsExpPoly (infiniteOrderF₁ n) := by
  have hne : ∀ z : ℂ, infiniteOrderF₁ n z ≠ 0 := fun z ↦ Complex.exp_ne_zero _
  have hexp : IsExpPoly (fun z ↦ (2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ)) * z) ∧
      exactExpOrder (fun z ↦ (2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ)) * z) = 1 := by
    have hF0 : IsExpPolyOfOrderLe 0 (fun z : ℂ ↦ (8 / 3 - (n : ℂ)) * z) := by
      have hp := isExpPolyOfOrderLe_polynomial_eval 0
        (Polynomial.C (8 / 3 - (n : ℂ)) * Polynomial.X)
      have heq : (fun z : ℂ ↦ (Polynomial.C (8 / 3 - (n : ℂ)) * Polynomial.X).eval z) =
          fun z ↦ (8 / 3 - (n : ℂ)) * z := funext fun z ↦ by simp
      rwa [heq] at hp
    obtain ⟨h1, h2⟩ := order_one_exp_neg
      (f := fun z ↦ (2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ)) * z)
      (a := (2 / 3 : ℂ)) (by norm_num) hF0 (fun z ↦ by ring)
    exact ⟨h1.isExpPoly, h2⟩
  have hode : IsSecondOrderLinearODESolution (infiniteOrderA n) (infiniteOrderB n)
      (infiniteOrderF₁ n) := by
    rw [isSecondOrderLinearODESolution_iff]
    intro z
    have hd1 : deriv (infiniteOrderF₁ n) = fun w ↦
        (-(2 / 3 : ℂ) * Complex.exp (-w) + (8 / 3 - (n : ℂ))) * infiniteOrderF₁ n w :=
      funext fun w ↦ (hasDerivAt_infiniteOrderF₁ n w).deriv
    have hfac : HasDerivAt (fun w ↦ -(2 / 3 : ℂ) * Complex.exp (-w) + (8 / 3 - (n : ℂ)))
        ((2 / 3 : ℂ) * Complex.exp (-z)) z := by
      have h0 := ((hasDerivAt_neg z).cexp.const_mul (-(2 / 3 : ℂ))).add_const (8 / 3 - (n : ℂ))
      convert h0 using 1
      ring
    have hd2 : deriv (deriv (infiniteOrderF₁ n)) z =
        ((2 / 3 : ℂ) * Complex.exp (-z) +
          (-(2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ))) ^ 2) *
          infiniteOrderF₁ n z := by
      rw [hd1]
      convert (hfac.fun_mul (hasDerivAt_infiniteOrderF₁ n z)).deriv using 1
      ring
    rw [hd2, congr_fun hd1 z, infiniteOrderA_apply, infiniteOrderB_apply]
    ring
  have hgrow : ValueDistribution.nevanlinnaOrder (infiniteOrderF₁ n) = ⊤ ∧
      ¬ IsExpPoly (infiniteOrderF₁ n) := by
    refine nevanlinnaOrder_eq_top_of_eventually_posLog_ge_exp (differentiable_infiniteOrderF₁ n)
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 2)
      ⟨fun r ↦ -((r / 2 : ℝ) : ℂ), ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · have ho : (fun r : ℝ ↦ (-(8 / 3 - (n : ℝ)) / 2) * r ^ (1 : ℕ)) =o[atTop]
          fun r : ℝ ↦ Real.exp ((1 / 2 : ℝ) * r) :=
        (isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left _
      filter_upwards [ho.bound (by norm_num : (0 : ℝ) < 1 / 3)] with r hr
      have hpow : (-(8 / 3 - (n : ℝ)) / 2) * r ^ (1 : ℕ) = -(8 / 3 - (n : ℝ)) * (r / 2) := by
        ring
      rw [hpow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le] at hr
      have hre_ge : (1 / 3 : ℝ) * Real.exp ((1 / 2 : ℝ) * r) ≤
          (2 / 3 : ℝ) * Real.exp (r / 2) - (8 / 3 - (n : ℝ)) * (r / 2) := by
        have h2 := (abs_le.mp hr).1
        rw [show (1 / 2 : ℝ) * r = r / 2 by ring] at h2 ⊢
        linarith
      have hnorm : ‖infiniteOrderF₁ n (-((r / 2 : ℝ) : ℂ))‖ =
          Real.exp ((2 / 3 : ℝ) * Real.exp (r / 2) - (8 / 3 - (n : ℝ)) * (r / 2)) := by
        rw [infiniteOrderF₁_apply, Complex.norm_exp, neg_neg]
        congr 1
        have hre : ((2 / 3 : ℂ) * Complex.exp ((r / 2 : ℝ) : ℂ) +
            (8 / 3 - (n : ℂ)) * -((r / 2 : ℝ) : ℂ)).re =
            (2 / 3 : ℝ) * Real.exp (r / 2) - (8 / 3 - (n : ℝ)) * (r / 2) := by
          rw [← Complex.ofReal_exp]
          have hcast : (8 / 3 - (n : ℂ)) * -((r / 2 : ℝ) : ℂ) =
              ((-(8 / 3 - (n : ℝ)) * (r / 2) : ℝ) : ℂ) := by push_cast; ring
          have hcast2 : (2 / 3 : ℂ) * (Real.exp (r / 2) : ℂ) =
              (((2 / 3 : ℝ) * Real.exp (r / 2) : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, hcast2, ← Complex.ofReal_add, Complex.ofReal_re]
          ring
        exact hre
      rw [hnorm, Real.posLog_apply, Real.log_exp]
      exact hre_ge.trans (le_max_right 0 _)
  exact ⟨hne, hexp, hode, hgrow.1, hgrow.2⟩

/-! ### 2. Reduction-of-Order Errata and True First-Order Equation -/

/-- Disproof of the printed reduction-of-order integrand (`main.tex:292`):
the printed integrand differs from `exp(-ζ) / infiniteOrderF₁ n ζ` at `ζ = 0`, and for every
primitive `P_wrong` of the printed integrand, `infiniteOrderF₁ n * P_wrong` fails the second-order
ODE at `z = π * I`. -/
theorem infiniteOrder_printed_integrand_erratum (n : ℤ) :
    let q_printed : ℂ → ℂ := fun ζ ↦
      Complex.exp ((2 / 3 : ℂ) * Complex.exp (-ζ) + (5 / 3 - (n : ℂ)) * ζ)
    let q_true : ℂ → ℂ := fun ζ ↦ Complex.exp (-ζ) / infiniteOrderF₁ n ζ
    q_printed 0 ≠ q_true 0 ∧ q_printed ≠ q_true ∧
      ∀ P_wrong : ℂ → ℂ, (∀ z : ℂ, HasDerivAt P_wrong (q_printed z) z) →
        (let g_wrong : ℂ → ℂ := fun z ↦ infiniteOrderF₁ n z * P_wrong z
         deriv (deriv g_wrong) (Real.pi * Complex.I) +
           infiniteOrderA n (Real.pi * Complex.I) * deriv g_wrong (Real.pi * Complex.I) +
           infiniteOrderB n (Real.pi * Complex.I) * g_wrong (Real.pi * Complex.I) ≠ 0) ∧
        ¬ IsSecondOrderLinearODESolution (infiniteOrderA n) (infiniteOrderB n)
            (fun z ↦ infiniteOrderF₁ n z * P_wrong z) := by
  intro q_printed q_true
  have h0 : q_printed 0 ≠ q_true 0 := by
    intro heq
    have hre : Real.exp (2 / 3 : ℝ) = Real.exp (-2 / 3 : ℝ) := by
      have hp : q_printed 0 = ((Real.exp (2 / 3 : ℝ) : ℝ) : ℂ) := by
        dsimp only [q_printed]
        rw [neg_zero, Complex.exp_zero, mul_one, mul_zero, add_zero, Complex.ofReal_exp]
        push_cast; rfl
      have ht : q_true 0 = ((Real.exp (-2 / 3 : ℝ) : ℝ) : ℂ) := by
        dsimp only [q_true]
        rw [infiniteOrderF₁_apply, neg_zero, Complex.exp_zero, mul_one, mul_zero, add_zero,
          one_div, ← Complex.exp_neg, Complex.ofReal_exp]
        push_cast; ring_nf
      rw [hp, ht] at heq
      exact Complex.ofReal_injective heq
    have hlin : (2 / 3 : ℝ) = -2 / 3 := Real.exp_injective hre
    linarith
  refine ⟨h0, fun h ↦ h0 (congr_fun h 0), fun P_wrong hP ↦ ?_⟩
  let g_wrong : ℂ → ℂ := fun z ↦ infiniteOrderF₁ n z * P_wrong z
  have hQ_deriv : ∀ z : ℂ, HasDerivAt q_printed
      ((-(2 / 3 : ℂ) * Complex.exp (-z) + (5 / 3 - (n : ℂ))) * q_printed z) z := fun z ↦ by
    have harg : HasDerivAt (fun w ↦ (2 / 3 : ℂ) * Complex.exp (-w) + (5 / 3 - (n : ℂ)) * w)
        (-(2 / 3 : ℂ) * Complex.exp (-z) + (5 / 3 - (n : ℂ))) z := by
      convert ((hasDerivAt_neg z).cexp.const_mul (2 / 3 : ℂ)).add
        ((hasDerivAt_id' z).const_mul (5 / 3 - (n : ℂ))) using 1
      ring
    convert harg.cexp using 1; ring
  have hd1 : deriv g_wrong = fun z ↦
      deriv (infiniteOrderF₁ n) z * P_wrong z + infiniteOrderF₁ n z * q_printed z :=
    funext fun z ↦ by
      have hda := ((hasDerivAt_infiniteOrderF₁ n z).fun_mul (hP z)).deriv
      rwa [← (hasDerivAt_infiniteOrderF₁ n z).deriv] at hda
  have hf1_deriv_diff : ∀ z : ℂ, HasDerivAt (deriv (infiniteOrderF₁ n))
      (deriv (deriv (infiniteOrderF₁ n)) z) z := fun z ↦
    ((ContDiff.differentiable_deriv_two (differentiable_infiniteOrderF₁ n).contDiff) z).hasDerivAt
  have hd2_pi : deriv (deriv g_wrong) (Real.pi * Complex.I) =
      deriv (deriv (infiniteOrderF₁ n)) (Real.pi * Complex.I) *
        P_wrong (Real.pi * Complex.I) +
        2 * deriv (infiniteOrderF₁ n) (Real.pi * Complex.I) * q_printed (Real.pi * Complex.I) +
        infiniteOrderF₁ n (Real.pi * Complex.I) *
          ((-(2 / 3 : ℂ) * Complex.exp (-(Real.pi * Complex.I)) + (5 / 3 - (n : ℂ))) *
            q_printed (Real.pi * Complex.I)) := by
    rw [hd1]
    have h1 := (hf1_deriv_diff (Real.pi * Complex.I)).fun_mul (hP (Real.pi * Complex.I))
    have h2 := (hasDerivAt_infiniteOrderF₁ n (Real.pi * Complex.I)).fun_mul
      (hQ_deriv (Real.pi * Complex.I))
    rw [← (hasDerivAt_infiniteOrderF₁ n (Real.pi * Complex.I)).deriv] at h2
    convert (h1.fun_add h2).deriv using 1
    ring
  have hf1_ode := (isSecondOrderLinearODESolution_iff _ _ _).mp
    (infiniteOrderF₁_props n).2.2.1 (Real.pi * Complex.I)
  have hexp_pi : Complex.exp (-(Real.pi * Complex.I)) = -1 := Complex.exp_neg_pi_mul_I
  have hf1_d_pi : deriv (infiniteOrderF₁ n) (Real.pi * Complex.I) =
      ((10 / 3 - (n : ℂ)) * infiniteOrderF₁ n (Real.pi * Complex.I)) := by
    rw [(hasDerivAt_infiniteOrderF₁ n (Real.pi * Complex.I)).deriv, hexp_pi]; ring
  have hval : deriv (deriv g_wrong) (Real.pi * Complex.I) +
      infiniteOrderA n (Real.pi * Complex.I) * deriv g_wrong (Real.pi * Complex.I) +
      infiniteOrderB n (Real.pi * Complex.I) * g_wrong (Real.pi * Complex.I) =
      (20 / 3 - 2 * (n : ℂ)) *
        (infiniteOrderF₁ n (Real.pi * Complex.I) * q_printed (Real.pi * Complex.I)) := by
    rw [hd2_pi, congr_fun hd1 (Real.pi * Complex.I)]
    dsimp only [g_wrong]
    rw [infiniteOrderA_apply, infiniteOrderB_apply, hexp_pi] at hf1_ode ⊢
    rw [hf1_d_pi] at hf1_ode ⊢
    linear_combination P_wrong (Real.pi * Complex.I) * hf1_ode
  have h20 : (20 / 3 - 2 * (n : ℂ)) ≠ 0 := by
    intro h
    have hz : (((20 - 6 * n : ℤ) : ℂ)) = 0 := by push_cast; linear_combination 3 * h
    have hi : 20 - 6 * n = 0 := Int.cast_eq_zero.mp hz
    omega
  have hne0 : deriv (deriv g_wrong) (Real.pi * Complex.I) +
      infiniteOrderA n (Real.pi * Complex.I) * deriv g_wrong (Real.pi * Complex.I) +
      infiniteOrderB n (Real.pi * Complex.I) * g_wrong (Real.pi * Complex.I) ≠ 0 := by
    rw [hval]
    exact mul_ne_zero h20 (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  exact ⟨hne0, fun hsol ↦ hne0 ((isSecondOrderLinearODESolution_iff _ _ _).mp hsol _)⟩

/-- True reduction-of-order first-order equation and disproof of the printed first-order ODE:
for every primitive `P` of `exp(-z) / infiniteOrderF₁ n z`, `g = infiniteOrderF₁ n * P` solves
both the second-order ODE and `g'(z) + ((2/3) exp(-z) - (8/3 - n)) g(z) = exp(-z)`, whereas no
differentiable solution of this true first-order ODE solves the printed first-order ODE. -/
theorem infiniteOrder_firstOrder_ode_and_printed_erratum (n : ℤ) :
    (∀ P : ℂ → ℂ, (∀ z : ℂ, HasDerivAt P (Complex.exp (-z) / infiniteOrderF₁ n z) z) →
      let g : ℂ → ℂ := fun z ↦ infiniteOrderF₁ n z * P z
      IsSecondOrderLinearODESolution (infiniteOrderA n) (infiniteOrderB n) g ∧
        ∀ z : ℂ, deriv g z + ((2 / 3 : ℂ) * Complex.exp (-z) - (8 / 3 - (n : ℂ))) * g z =
          Complex.exp (-z)) ∧
      ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ z : ℂ, deriv g z + ((2 / 3 : ℂ) * Complex.exp (-z) - (8 / 3 - (n : ℂ))) * g z =
          Complex.exp (-z)) →
        ¬ ∀ z : ℂ, deriv g z + (-(2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ))) * g z =
            Complex.exp ((4 / 3 : ℂ) * Complex.exp (-z) + (13 / 3 - 2 * (n : ℂ)) * z) := by
  refine ⟨fun P hP ↦ ?_, fun g _ htrue hprint ↦ ?_⟩
  · intro g
    have hg_deriv : ∀ z : ℂ, HasDerivAt g
        ((-(2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ))) * g z + Complex.exp (-z)) z :=
      fun z ↦ by
        have h0 := (hasDerivAt_infiniteOrderF₁ n z).fun_mul (hP z)
        rw [mul_div_cancel₀ _ ((infiniteOrderF₁_props n).1 z)] at h0
        convert h0 using 1
        dsimp only [g]; ring
    have hode1 : ∀ z : ℂ,
        deriv g z + ((2 / 3 : ℂ) * Complex.exp (-z) - (8 / 3 - (n : ℂ))) * g z =
          Complex.exp (-z) := fun z ↦ by
      rw [(hg_deriv z).deriv]; ring
    have hode2 : IsSecondOrderLinearODESolution (infiniteOrderA n) (infiniteOrderB n) g := by
      rw [isSecondOrderLinearODESolution_iff]
      intro z
      have hd1 : deriv g = fun w ↦
          (-(2 / 3 : ℂ) * Complex.exp (-w) + (8 / 3 - (n : ℂ))) * g w + Complex.exp (-w) :=
        funext fun w ↦ (hg_deriv w).deriv
      have hfac : HasDerivAt (fun w ↦ -(2 / 3 : ℂ) * Complex.exp (-w) + (8 / 3 - (n : ℂ)))
          ((2 / 3 : ℂ) * Complex.exp (-z)) z := by
        convert ((hasDerivAt_neg z).cexp.const_mul (-(2 / 3 : ℂ))).add_const
          (8 / 3 - (n : ℂ)) using 1
        ring
      have heneg : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (-Complex.exp (-z)) z := by
        simpa using (hasDerivAt_id' z).neg.cexp
      have hd2 : deriv (deriv g) z = (2 / 3 : ℂ) * Complex.exp (-z) * g z +
          (-(2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ))) * deriv g z -
          Complex.exp (-z) := by
        rw [hd1]
        convert ((hfac.fun_mul (hg_deriv z)).fun_add heneg).deriv using 1
      rw [hd2, congr_fun hd1 z, infiniteOrderA_apply, infiniteOrderB_apply]
      ring
    exact ⟨hode2, hode1⟩
  · let c₀ : ℂ := 4 - 3 / 2 * (n : ℂ)
    have hc₀ : c₀ ≠ 0 := by
      intro h
      have hz : (((8 - 3 * n : ℤ) : ℂ)) = 0 := by push_cast; linear_combination 2 * h
      have hi : 8 - 3 * n = 0 := Int.cast_eq_zero.mp hz
      omega
    let z₀ : ℂ := -Complex.log c₀
    let z₁ : ℂ := z₀ + 2 * Real.pi * Complex.I
    have hexp0 : Complex.exp (-z₀) = c₀ := by
      dsimp only [z₀]; rw [neg_neg, Complex.exp_log hc₀]
    have hexp1 : Complex.exp (-z₁) = c₀ := by
      dsimp only [z₁]
      rw [neg_add, Complex.exp_add, hexp0,
        show -(2 * (Real.pi : ℂ) * Complex.I) = (-1 : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hcoeff0 : (2 / 3 : ℂ) * Complex.exp (-z₀) - (8 / 3 - (n : ℂ)) = 0 := by
      rw [hexp0]; dsimp only [c₀]; ring
    have hcoeff1 : (2 / 3 : ℂ) * Complex.exp (-z₁) - (8 / 3 - (n : ℂ)) = 0 := by
      rw [hexp1]; dsimp only [c₀]; ring
    have hdg0 : deriv g z₀ = c₀ := by
      have h := htrue z₀
      rw [hcoeff0, zero_mul, add_zero, hexp0] at h; exact h
    have hdg1 : deriv g z₁ = c₀ := by
      have h := htrue z₁
      rw [hcoeff1, zero_mul, add_zero, hexp1] at h; exact h
    have hp0 : deriv g z₀ =
        Complex.exp ((4 / 3 : ℂ) * c₀ + (13 / 3 - 2 * (n : ℂ)) * z₀) := by
      have h := hprint z₀
      rw [show -(2 / 3 : ℂ) * Complex.exp (-z₀) + (8 / 3 - (n : ℂ)) =
          -((2 / 3 : ℂ) * Complex.exp (-z₀) - (8 / 3 - (n : ℂ))) by ring,
        hcoeff0, neg_zero, zero_mul, add_zero, hexp0] at h
      exact h
    have hp1 : deriv g z₁ =
        Complex.exp ((4 / 3 : ℂ) * c₀ + (13 / 3 - 2 * (n : ℂ)) * z₀) *
          Complex.exp ((13 / 3 - 2 * (n : ℂ)) * (2 * Real.pi * Complex.I)) := by
      have h := hprint z₁
      rw [show -(2 / 3 : ℂ) * Complex.exp (-z₁) + (8 / 3 - (n : ℂ)) =
          -((2 / 3 : ℂ) * Complex.exp (-z₁) - (8 / 3 - (n : ℂ))) by ring,
        hcoeff1, neg_zero, zero_mul, add_zero, hexp1,
        show (4 / 3 : ℂ) * c₀ + (13 / 3 - 2 * (n : ℂ)) * z₁ =
          ((4 / 3 : ℂ) * c₀ + (13 / 3 - 2 * (n : ℂ)) * z₀) +
            (13 / 3 - 2 * (n : ℂ)) * (2 * Real.pi * Complex.I) by dsimp only [z₁]; ring,
        Complex.exp_add] at h
      exact h
    have heq : Complex.exp ((13 / 3 - 2 * (n : ℂ)) * (2 * Real.pi * Complex.I)) = 1 := by
      have hmul := hp1.symm.trans (hdg1.trans (hdg0.symm.trans hp0))
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hmul.trans (mul_one _).symm)
    have hsplit : Complex.exp ((13 / 3 - 2 * (n : ℂ)) * (2 * Real.pi * Complex.I)) =
        Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      rw [show (13 / 3 - 2 * (n : ℂ)) * (2 * Real.pi * Complex.I) =
          (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) +
            ((4 - 2 * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hsplit] at heq
    have hcos : Real.cos (2 * Real.pi / 3) = 1 := by
      have hre := congrArg Complex.re heq
      rwa [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hcos_val : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      ring
    linarith

/-! ### 3. Periodic Companion Power Series and Infinite Order of All Solutions -/

private noncomputable def companionCoeff (n : ℤ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(11 / 3 - (n : ℝ))⁻¹
  | k + 2 =>
      (2 / 3 : ℝ) * (((k + 2 : ℕ) : ℝ) + 8 / 3 - (n : ℝ))⁻¹ * companionCoeff n (k + 1)

private lemma companionCoeff_succ (n : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    companionCoeff n (k + 1) =
      (2 / 3 : ℝ) * (((k + 1 : ℕ) : ℝ) + 8 / 3 - (n : ℝ))⁻¹ * companionCoeff n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private lemma companionCoeff_ne_zero (n : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    companionCoeff n k ≠ 0 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [companionCoeff, neg_ne_zero]
      refine inv_ne_zero ?_
      have h1 : (11 / 3 : ℝ) - (n : ℝ) = ((1 : ℕ) : ℝ) + 8 / 3 - (n : ℝ) := by norm_num
      rw [h1]; exact denom_ne_zero_real n 1
    · rw [companionCoeff_succ n (Nat.pos_of_ne_zero hm0)]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero (denom_ne_zero_real n (m + 1))))
        (ih (Nat.pos_of_ne_zero hm0))

private lemma tail_denom_bounds (n : ℤ) (j : ℕ) :
    let k₁ : ℕ := n.natAbs + 4
    let d : ℝ := ((k₁ + j + 1 : ℕ) : ℝ) + 8 / 3 - (n : ℝ)
    0 < d ∧ ((j + 1 : ℕ) : ℝ) ≤ d ∧ d ≤ 2 * ((k₁ + j + 1 : ℕ) : ℝ) := by
  intro k₁ d
  have hn_le : (n : ℝ) ≤ (n.natAbs : ℝ) := by
    simpa only [Int.cast_natCast] using
      (Int.cast_le (R := ℝ)).mpr (show n ≤ (n.natAbs : ℤ) by omega)
  have hneg_le : -(n.natAbs : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show -(n.natAbs : ℤ) ≤ n by omega)
  have hk₁ : (k₁ : ℝ) = (n.natAbs : ℝ) + 4 := by dsimp only [k₁]; push_cast; rfl
  have hd : d = (k₁ : ℝ) + (j : ℝ) + 1 + 8 / 3 - (n : ℝ) := by
    dsimp only [d]; push_cast; ring
  refine ⟨by linarith, by push_cast; linarith, by push_cast; linarith⟩

private lemma abs_companionCoeff_tail_le (n : ℤ) (j : ℕ) :
    let k₁ : ℕ := n.natAbs + 4
    |companionCoeff n (k₁ + j)| ≤
      |companionCoeff n k₁| * (2 / 3 : ℝ) ^ j / (j.factorial : ℝ) := by
  intro k₁
  induction j with
  | zero => simp
  | succ m ih =>
    obtain ⟨hd_pos, hjm_le, _⟩ := tail_denom_bounds n m
    have hk₁ : 1 ≤ k₁ + m := by dsimp only [k₁]; omega
    rw [show k₁ + (m + 1) = (k₁ + m) + 1 by omega, companionCoeff_succ n hk₁, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), abs_of_pos (inv_pos.mpr hd_pos)]
    have hinv : (((k₁ + m + 1 : ℕ) : ℝ) + 8 / 3 - (n : ℝ))⁻¹ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hjm_le
    calc (2 / 3 : ℝ) * (((k₁ + m + 1 : ℕ) : ℝ) + 8 / 3 - (n : ℝ))⁻¹ * |companionCoeff n (k₁ + m)|
        ≤ (2 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ *
            (|companionCoeff n k₁| * (2 / 3 : ℝ) ^ m / (m.factorial : ℝ)) := by
          gcongr
      _ = |companionCoeff n k₁| * (2 / 3 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
          field_simp

private lemma sign_mul_companionCoeff_tail (n : ℤ) (j : ℕ) :
    let k₁ : ℕ := n.natAbs + 4
    let s : ℝ := if 0 ≤ companionCoeff n k₁ then 1 else -1
    s * companionCoeff n (k₁ + j) = |companionCoeff n (k₁ + j)| := by
  intro k₁ s
  induction j with
  | zero =>
    simp only [Nat.add_zero, s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  | succ m ih =>
    obtain ⟨hd_pos, _, _⟩ := tail_denom_bounds n m
    have hk₁ : 1 ≤ k₁ + m := by dsimp only [k₁]; omega
    have hc_pos : 0 < (2 / 3 : ℝ) * (((k₁ + m + 1 : ℕ) : ℝ) + 8 / 3 - (n : ℝ))⁻¹ :=
      mul_pos (by norm_num) (inv_pos.mpr hd_pos)
    rw [show k₁ + (m + 1) = (k₁ + m) + 1 by omega, companionCoeff_succ n hk₁,
      show s * ((2 / 3 : ℝ) * (((k₁ + m + 1 : ℕ) : ℝ) + 8 / 3 - (n : ℝ))⁻¹ *
          companionCoeff n (k₁ + m)) =
        ((2 / 3 : ℝ) * (((k₁ + m + 1 : ℕ) : ℝ) + 8 / 3 - (n : ℝ))⁻¹) *
          (s * companionCoeff n (k₁ + m)) by ring,
      ih, abs_mul, abs_of_pos hc_pos]

private lemma abs_companionCoeff_tail_ge (n : ℤ) (j : ℕ) :
    let k₁ : ℕ := n.natAbs + 4
    |companionCoeff n k₁| * (k₁.factorial : ℝ) * (1 / 3 : ℝ) ^ j / ((k₁ + j).factorial : ℝ) ≤
      |companionCoeff n (k₁ + j)| := by
  intro k₁
  induction j with
  | zero =>
    have hf : (k₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k₁)
    simp only [Nat.add_zero, pow_zero, mul_one]
    rw [mul_div_cancel_right₀ _ hf]
  | succ m ih =>
    obtain ⟨hd_pos, _, hd_le⟩ := tail_denom_bounds n m
    have hk₁ : 1 ≤ k₁ + m := by dsimp only [k₁]; omega
    rw [show k₁ + (m + 1) = (k₁ + m) + 1 by omega, companionCoeff_succ n hk₁, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), abs_of_pos (inv_pos.mpr hd_pos)]
    have hinv : (2 * ((k₁ + m + 1 : ℕ) : ℝ))⁻¹ ≤
        (((k₁ + m + 1 : ℕ) : ℝ) + 8 / 3 - (n : ℝ))⁻¹ :=
      inv_anti₀ hd_pos hd_le
    calc |companionCoeff n k₁| * (k₁.factorial : ℝ) * (1 / 3 : ℝ) ^ (m + 1) /
            ((k₁ + m + 1).factorial : ℝ)
        = (2 / 3 : ℝ) * (2 * ((k₁ + m + 1 : ℕ) : ℝ))⁻¹ *
            (|companionCoeff n k₁| * (k₁.factorial : ℝ) * (1 / 3 : ℝ) ^ m /
              ((k₁ + m).factorial : ℝ)) := by
          rw [Nat.factorial_succ (k₁ + m), Nat.cast_mul, pow_succ]
          field_simp
      _ ≤ (2 / 3 : ℝ) * (((k₁ + m + 1 : ℕ) : ℝ) + 8 / 3 - (n : ℝ))⁻¹ *
            |companionCoeff n (k₁ + m)| := by
          gcongr

private lemma summable_companionCoeff_deriv_bound (n : ℤ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ (k : ℝ) * |companionCoeff n k| * R ^ (k - 1) := by
  let k₁ : ℕ := n.natAbs + 4
  rw [← summable_nat_add_iff k₁]
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    (Summable.mul_left (|companionCoeff n k₁| * (k₁ + 1 : ℝ) * R ^ (k₁ - 1))
      (Real.summable_pow_div_factorial (4 / 3 * R)))
  rw [add_comm j k₁]
  have h1 : (j + 1 : ℝ) ≤ (2 : ℝ) ^ j := by
    induction j with
    | zero => norm_num
    | succ m ihm =>
      have : (m + 1 : ℝ) + 1 ≤ 2 * (m + 1 : ℝ) := by linarith
      calc ((m + 1 : ℕ) : ℝ) + 1 = (m + 1 : ℝ) + 1 := by push_cast; rfl
        _ ≤ 2 * (m + 1 : ℝ) := this
        _ ≤ 2 * (2 : ℝ) ^ m := by gcongr
        _ = (2 : ℝ) ^ (m + 1) := by ring
  have hk_le : ((k₁ + j : ℕ) : ℝ) ≤ (k₁ + 1 : ℝ) * (2 : ℝ) ^ j := by
    have hkj : (k₁ : ℝ) + (j : ℝ) ≤ ((k₁ : ℝ) + 1) * ((j : ℝ) + 1) := by nlinarith
    push_cast
    exact hkj.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hexp : k₁ + j - 1 = (k₁ - 1) + j := by dsimp only [k₁]; omega
  have htail := abs_companionCoeff_tail_le n j
  rw [hexp, pow_add]
  calc ((k₁ + j : ℕ) : ℝ) * |companionCoeff n (k₁ + j)| * (R ^ (k₁ - 1) * R ^ j)
      ≤ ((k₁ + 1 : ℝ) * (2 : ℝ) ^ j) *
          (|companionCoeff n k₁| * (2 / 3 : ℝ) ^ j / (j.factorial : ℝ)) *
          (R ^ (k₁ - 1) * R ^ j) := by
        gcongr
    _ = |companionCoeff n k₁| * (k₁ + 1 : ℝ) * R ^ (k₁ - 1) *
          ((4 / 3 * R) ^ j / (j.factorial : ℝ)) := by
        rw [mul_pow]
        have : (4 / 3 : ℝ) ^ j = (2 : ℝ) ^ j * (2 / 3 : ℝ) ^ j := by rw [← mul_pow]; norm_num
        rw [this]
        ring

private lemma summable_companionCoeff_mul_pow (n : ℤ) (w : ℂ) :
    Summable fun k : ℕ ↦ (companionCoeff n k : ℂ) * w ^ k := by
  let k₁ : ℕ := n.natAbs + 4
  refine Summable.of_norm ?_
  rw [← summable_nat_add_iff k₁]
  refine Summable.of_nonneg_of_le (fun j ↦ norm_nonneg _) (fun j ↦ ?_)
    (Summable.mul_left (|companionCoeff n k₁| * ‖w‖ ^ k₁)
      (Real.summable_pow_div_factorial (2 / 3 * ‖w‖)))
  rw [add_comm j k₁]
  have htail := abs_companionCoeff_tail_le n j
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, pow_add]
  calc |companionCoeff n (k₁ + j)| * (‖w‖ ^ k₁ * ‖w‖ ^ j)
      ≤ (|companionCoeff n k₁| * (2 / 3 : ℝ) ^ j / (j.factorial : ℝ)) *
          (‖w‖ ^ k₁ * ‖w‖ ^ j) := by
        gcongr
    _ = |companionCoeff n k₁| * ‖w‖ ^ k₁ * ((2 / 3 * ‖w‖) ^ j / (j.factorial : ℝ)) := by
        rw [mul_pow]; ring

private lemma summable_companionCoeff_deriv_series (n : ℤ) (w : ℂ) :
    Summable fun k : ℕ ↦ (k : ℂ) * (companionCoeff n k : ℂ) * w ^ (k - 1) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_companionCoeff_deriv_bound n (norm_nonneg w))
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, norm_pow]

private noncomputable def companionSeries (n : ℤ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, (companionCoeff n k : ℂ) * w ^ k

private lemma hasDerivAt_companionSeries (n : ℤ) (w : ℂ) :
    HasDerivAt (companionSeries n)
      (∑' k : ℕ, (k : ℂ) * (companionCoeff n k : ℂ) * w ^ (k - 1)) w := by
  let R : ℝ := ‖w‖ + 1
  have hR_pos : 0 < R := by positivity
  unfold companionSeries
  let g : ℕ → ℂ → ℂ := fun k z ↦ (companionCoeff n k : ℂ) * z ^ k
  let g' : ℕ → ℂ → ℂ := fun k z ↦ (k : ℂ) * (companionCoeff n k : ℂ) * z ^ (k - 1)
  have hterm_deriv : ∀ k : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt (g k) (g' k y) y := fun k y _ ↦ by
    dsimp only [g, g']
    cases k with
    | zero =>
      simp only [companionCoeff, Complex.ofReal_zero, zero_mul, Nat.cast_zero]
      exact hasDerivAt_const y 0
    | succ m =>
      convert ((hasDerivAt_pow (m + 1) y).const_mul (companionCoeff n (m + 1) : ℂ)) using 1
      push_cast; ring
  have hterm_bound : ∀ k : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) R,
      ‖g' k y‖ ≤ (k : ℝ) * |companionCoeff n k| * R ^ (k - 1) := fun k y hy ↦ by
    dsimp only [g']
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have hy_le : ‖y‖ ≤ R := by simpa [dist_zero_right] using (Metric.mem_ball.mp hy).le
    gcongr
  have hsum0 : Summable fun k : ℕ ↦ g k 0 := by
    refine summable_of_ne_finset_zero (s := ∅) fun k _ ↦ ?_
    dsimp only [g]
    cases k with
    | zero => simp [companionCoeff]
    | succ m => simp
  exact hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') (y := w)
    (summable_companionCoeff_deriv_bound n hR_pos.le)
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hterm_deriv hterm_bound
    (Metric.mem_ball_self hR_pos) hsum0 (Metric.mem_ball.mpr (by simp [R]))

private noncomputable def companionPer (n : ℤ) (z : ℂ) : ℂ :=
  companionSeries n (Complex.exp (-z))

private lemma companionPer_periodic (n : ℤ) (z : ℂ) :
    companionPer n (z + 2 * Real.pi * Complex.I) = companionPer n z := by
  dsimp only [companionPer]
  rw [neg_add, Complex.exp_add,
    show -(2 * (Real.pi : ℂ) * Complex.I) = (-1 : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma companionPer_differentiable_and_ode (n : ℤ) :
    Differentiable ℂ (companionPer n) ∧
      ∀ z : ℂ, deriv (companionPer n) z +
        ((2 / 3 : ℂ) * Complex.exp (-z) - (8 / 3 - (n : ℂ))) * companionPer n z =
        Complex.exp (-z) := by
  have hseries_ode : ∀ w : ℂ,
      -w * (∑' k : ℕ, (k : ℂ) * (companionCoeff n k : ℂ) * w ^ (k - 1)) +
        ((2 / 3 : ℂ) * w - (8 / 3 - (n : ℂ))) * companionSeries n w = w := fun w ↦ by
    have hs0 := summable_companionCoeff_mul_pow n w
    have hsd := summable_companionCoeff_deriv_series n w
    have hd_shift :
        ∑' k : ℕ, (k : ℂ) * (companionCoeff n k : ℂ) * w ^ (k - 1) =
          ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (companionCoeff n (k + 1) : ℂ) * w ^ k := by
      rw [hsd.tsum_eq_zero_add]; simp
    have hh_shift : companionSeries n w =
        ∑' k : ℕ, (companionCoeff n (k + 1) : ℂ) * w ^ (k + 1) := by
      dsimp only [companionSeries]; rw [hs0.tsum_eq_zero_add]; simp [companionCoeff]
    have ht1 :
        -w * (∑' k : ℕ, (k : ℂ) * (companionCoeff n k : ℂ) * w ^ (k - 1)) =
          ∑' k : ℕ, (-((k + 1 : ℕ) : ℂ) * (companionCoeff n (k + 1) : ℂ)) * w ^ (k + 1) := by
      rw [hd_shift, ← tsum_mul_left]; refine tsum_congr fun k ↦ by ring
    have ht2 :
        (2 / 3 : ℂ) * w * companionSeries n w =
          ∑' k : ℕ, ((2 / 3 : ℂ) * (companionCoeff n k : ℂ)) * w ^ (k + 1) := by
      dsimp only [companionSeries]; rw [← tsum_mul_left]; refine tsum_congr fun k ↦ by ring
    have ht3 :
        -(8 / 3 - (n : ℂ)) * companionSeries n w =
          ∑' k : ℕ, (-(8 / 3 - (n : ℂ)) * (companionCoeff n (k + 1) : ℂ)) * w ^ (k + 1) := by
      rw [hh_shift, ← tsum_mul_left]; refine tsum_congr fun k ↦ by ring
    have hs1 : Summable fun k : ℕ ↦
        (-((k + 1 : ℕ) : ℂ) * (companionCoeff n (k + 1) : ℂ)) * w ^ (k + 1) := by
      convert ((summable_nat_add_iff 1).mpr hsd).mul_left (-w) using 1
      ext k; simp only [Nat.add_sub_cancel]; ring
    have hs2 : Summable fun k : ℕ ↦
        ((2 / 3 : ℂ) * (companionCoeff n k : ℂ)) * w ^ (k + 1) := by
      convert hs0.mul_left ((2 / 3 : ℂ) * w) using 1
      ext k; ring
    have hs3 : Summable fun k : ℕ ↦
        (-(8 / 3 - (n : ℂ)) * (companionCoeff n (k + 1) : ℂ)) * w ^ (k + 1) := by
      convert ((summable_nat_add_iff 1).mpr hs0).mul_left (-(8 / 3 - (n : ℂ))) using 1
      ext k; ring
    have hsplit : ((2 / 3 : ℂ) * w - (8 / 3 - (n : ℂ))) * companionSeries n w =
        (2 / 3 : ℂ) * w * companionSeries n w +
          (-(8 / 3 - (n : ℂ)) * companionSeries n w) := by ring
    rw [hsplit, ht1, ht2, ht3, ← add_assoc, ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
    have hterm : (fun k : ℕ ↦
        (-((k + 1 : ℕ) : ℂ) * (companionCoeff n (k + 1) : ℂ)) * w ^ (k + 1) +
          ((2 / 3 : ℂ) * (companionCoeff n k : ℂ)) * w ^ (k + 1) +
          (-(8 / 3 - (n : ℂ)) * (companionCoeff n (k + 1) : ℂ)) * w ^ (k + 1)) =
        fun k : ℕ ↦ if k = 0 then w else 0 := by
      ext k
      cases k with
      | zero =>
        simp only [↓reduceIte, zero_add, pow_one, companionCoeff, Complex.ofReal_zero, mul_zero,
          Nat.cast_one]
        have h11 : (11 : ℂ) - (n : ℂ) * 3 ≠ 0 := fun h0 ↦
          int_three_sub_ne_zero 11 (by omega) n (by linear_combination h0)
        push_cast
        rw [show (11 / 3 : ℂ) - (n : ℂ) = ((11 : ℂ) - (n : ℂ) * 3) / 3 by ring, inv_div]
        field_simp [h11]
        linear_combination w * mul_inv_cancel₀ h11
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [companionCoeff_succ n (by omega)]
        have hd : (14 + (m : ℂ) * 3 - (n : ℂ) * 3) ≠ 0 := by
          intro h
          have hz : (((14 + 3 * (m : ℤ) - 3 * n : ℤ) : ℂ)) = 0 := by
            push_cast; linear_combination h
          have hi : 14 + 3 * (m : ℤ) - 3 * n = 0 := Int.cast_eq_zero.mp hz
          omega
        push_cast
        rw [show (m : ℂ) + 1 + 1 + 8 / 3 - (n : ℂ) =
            (14 + (m : ℂ) * 3 - (n : ℂ) * 3) / 3 by ring, inv_div]
        field_simp [hd]
        linear_combination -2 * (companionCoeff n (m + 1) : ℂ) * w ^ 2 * w ^ m *
          mul_inv_cancel₀ hd
    rw [hterm, tsum_ite_eq]
  have hderiv : ∀ z : ℂ, HasDerivAt (companionPer n)
      (-Complex.exp (-z) * ∑' k : ℕ,
        (k : ℂ) * (companionCoeff n k : ℂ) * Complex.exp (-z) ^ (k - 1)) z := fun z ↦ by
    have he : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (-Complex.exp (-z)) z := by
      convert (hasDerivAt_neg z).cexp using 1; ring
    exact (hasDerivAt_companionSeries n (Complex.exp (-z))).comp z he |>.congr_deriv (by ring)
  refine ⟨fun z ↦ (hderiv z).differentiableAt, fun z ↦ ?_⟩
  rw [(hderiv z).deriv]; simpa [companionPer] using hseries_ode (Complex.exp (-z))

private lemma companionPer_nevanlinnaOrder (n : ℤ) :
    ValueDistribution.nevanlinnaOrder (companionPer n) = ⊤ := by
  let k₁ : ℕ := n.natAbs + 4
  have hk₁_pos : 1 ≤ k₁ := by dsimp only [k₁]; omega
  let s : ℝ := if 0 ≤ companionCoeff n k₁ then 1 else -1
  let C₁ : ℝ := |companionCoeff n k₁| * (k₁.factorial : ℝ) * (3 : ℝ) ^ k₁
  have hC₁_pos : 0 < C₁ := by
    have ha := abs_pos.mpr (companionCoeff_ne_zero n hk₁_pos)
    positivity
  let B : ℝ := ∑ k ∈ Finset.range k₁,
    (|companionCoeff n k| + C₁ * (1 / 3 : ℝ) ^ k / (k.factorial : ℝ))
  have hpoly_o : (fun x : ℝ ↦ B * x ^ k₁) =o[atTop] fun x : ℝ ↦ Real.exp ((1 / 3 : ℝ) * x) :=
    (isLittleO_pow_exp_pos_mul_atTop k₁ (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_left B
  have hexp_tend : Tendsto (fun r : ℝ ↦ Real.exp (r / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)
  have hbd_ev : ∀ᶠ r in atTop,
      (C₁ / 2) * Real.exp ((1 / 3 : ℝ) * Real.exp (r / 2)) ≤
        ‖companionPer n (-((r / 2 : ℝ) : ℂ))‖ := by
    filter_upwards [hexp_tend.eventually (hpoly_o.bound (half_pos hC₁_pos)),
      eventually_ge_atTop (0 : ℝ)] with r hr_poly hr0
    set x : ℝ := Real.exp (r / 2)
    have hx1 : 1 ≤ x := Real.one_le_exp (by positivity)
    have hs_real : companionPer n (-((r / 2 : ℝ) : ℂ)) =
        ((∑' k : ℕ, companionCoeff n k * x ^ k : ℝ) : ℂ) := by
      dsimp only [companionPer, companionSeries]
      rw [neg_neg, ← Complex.ofReal_exp, Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ by
        rw [Complex.ofReal_mul, Complex.ofReal_pow]
    have hs_sum : Summable fun k : ℕ ↦ companionCoeff n k * x ^ k := by
      have hsc := summable_companionCoeff_mul_pow n (x : ℂ)
      rw [show (fun k : ℕ ↦ (companionCoeff n k : ℂ) * (x : ℂ) ^ k) =
          fun k : ℕ ↦ ((companionCoeff n k * x ^ k : ℝ) : ℂ) from funext fun k ↦ by
            push_cast; rfl] at hsc
      exact Complex.summable_ofReal.mp hsc
    have hsplit : ∑' k : ℕ, companionCoeff n k * x ^ k =
        (∑ k ∈ Finset.range k₁, companionCoeff n k * x ^ k) +
          ∑' j : ℕ, companionCoeff n (k₁ + j) * x ^ (k₁ + j) := by
      rw [← hs_sum.sum_add_tsum_nat_add k₁]
      congr 1; exact tsum_congr fun j ↦ by rw [add_comm]
    have hs_tail : s * ∑' j : ℕ, companionCoeff n (k₁ + j) * x ^ (k₁ + j) =
        ∑' j : ℕ, |companionCoeff n (k₁ + j)| * x ^ (k₁ + j) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ by
        rw [← mul_assoc, sign_mul_companionCoeff_tail n j]
    have hexp_tail : Summable fun j : ℕ ↦
        C₁ * (((1 / 3 : ℝ) * x) ^ (k₁ + j) / ((k₁ + j).factorial : ℝ)) :=
      Summable.mul_left C₁ (Summable.comp_injective
        (Real.summable_pow_div_factorial ((1 / 3 : ℝ) * x)) (add_right_injective k₁))
    have htail_ge : C₁ * (Real.exp ((1 / 3 : ℝ) * x) -
          ∑ k ∈ Finset.range k₁, ((1 / 3 : ℝ) * x) ^ k / (k.factorial : ℝ)) ≤
        s * ∑' j : ℕ, companionCoeff n (k₁ + j) * x ^ (k₁ + j) := by
      have hrexp : Real.exp ((1 / 3 : ℝ) * x) =
          (∑ k ∈ Finset.range k₁, ((1 / 3 : ℝ) * x) ^ k / (k.factorial : ℝ)) +
            ∑' j : ℕ, ((1 / 3 : ℝ) * x) ^ (k₁ + j) / ((k₁ + j).factorial : ℝ) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        dsimp only
        rw [← (Real.summable_pow_div_factorial ((1 / 3 : ℝ) * x)).sum_add_tsum_nat_add k₁]
        congr 1; exact tsum_congr fun j ↦ by rw [add_comm]
      rw [hrexp, add_sub_cancel_left, hs_tail, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun j ↦ ?_) hexp_tail ?_
      · have hge := abs_companionCoeff_tail_ge n j
        have hC₁_eq : C₁ = |companionCoeff n k₁| * (k₁.factorial : ℝ) * (3 : ℝ) ^ k₁ := rfl
        have hk3 : (3 : ℝ) ^ k₁ * (1 / 3 : ℝ) ^ k₁ = 1 := by rw [← mul_pow]; norm_num
        calc C₁ * (((1 / 3 : ℝ) * x) ^ (k₁ + j) / ((k₁ + j).factorial : ℝ))
            = (|companionCoeff n k₁| * (k₁.factorial : ℝ) *
                ((3 : ℝ) ^ k₁ * (1 / 3 : ℝ) ^ k₁) * (1 / 3 : ℝ) ^ j /
                  ((k₁ + j).factorial : ℝ)) * x ^ (k₁ + j) := by
              rw [hC₁_eq, mul_pow, pow_add, pow_add]; ring
          _ = (|companionCoeff n k₁| * (k₁.factorial : ℝ) * (1 / 3 : ℝ) ^ j /
                ((k₁ + j).factorial : ℝ)) * x ^ (k₁ + j) := by
              rw [hk3, mul_one]
          _ ≤ |companionCoeff n (k₁ + j)| * x ^ (k₁ + j) := by gcongr
      · refine (((summable_nat_add_iff k₁).mpr hs_sum).mul_left s).congr fun j ↦ ?_
        rw [add_comm j k₁, ← mul_assoc, sign_mul_companionCoeff_tail n j]
    have hhead_le : ∑ k ∈ Finset.range k₁,
          (|companionCoeff n k| + C₁ * (1 / 3 : ℝ) ^ k / (k.factorial : ℝ)) * x ^ k ≤
        B * x ^ k₁ := by
      calc ∑ k ∈ Finset.range k₁,
            (|companionCoeff n k| + C₁ * (1 / 3 : ℝ) ^ k / (k.factorial : ℝ)) * x ^ k
          ≤ ∑ k ∈ Finset.range k₁,
              (|companionCoeff n k| + C₁ * (1 / 3 : ℝ) ^ k / (k.factorial : ℝ)) * x ^ k₁ := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hx1 (Finset.mem_range.mp hk).le) (by positivity)
        _ = B * x ^ k₁ := by rw [← Finset.sum_mul]
    have hs_head : -∑ k ∈ Finset.range k₁, |companionCoeff n k| * x ^ k ≤
        s * ∑ k ∈ Finset.range k₁, companionCoeff n k * x ^ k := by
      have hs_abs : |s * ∑ k ∈ Finset.range k₁, companionCoeff n k * x ^ k| ≤
          ∑ k ∈ Finset.range k₁, |companionCoeff n k| * x ^ k := by
        rw [abs_mul, show |s| = 1 by dsimp only [s]; split_ifs <;> norm_num, one_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hx1) k)]
      exact neg_le_of_abs_le hs_abs
    have hpoly_le : B * x ^ k₁ ≤ (C₁ / 2) * Real.exp ((1 / 3 : ℝ) * x) := by
      have h1 : ‖B * x ^ k₁‖ ≤ (C₁ / 2) * ‖Real.exp ((1 / 3 : ℝ) * x)‖ := hr_poly
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      exact (le_abs_self _).trans h1
    have hmain : (C₁ / 2) * Real.exp ((1 / 3 : ℝ) * x) ≤
        s * ∑' k : ℕ, companionCoeff n k * x ^ k := by
      rw [hsplit, mul_add]
      have hsum_split : ∑ k ∈ Finset.range k₁,
            (|companionCoeff n k| + C₁ * (1 / 3 : ℝ) ^ k / (k.factorial : ℝ)) * x ^ k =
          (∑ k ∈ Finset.range k₁, |companionCoeff n k| * x ^ k) +
            C₁ * ∑ k ∈ Finset.range k₁, ((1 / 3 : ℝ) * x) ^ k / (k.factorial : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
      linarith
    rw [hs_real, Complex.norm_real, Real.norm_eq_abs]
    calc (C₁ / 2) * Real.exp ((1 / 3 : ℝ) * x)
        ≤ s * ∑' k : ℕ, companionCoeff n k * x ^ k := hmain
      _ ≤ |s * ∑' k : ℕ, companionCoeff n k * x ^ k| := le_abs_self _
      _ = |∑' k : ℕ, companionCoeff n k * x ^ k| := by
          rw [abs_mul, show |s| = 1 by dsimp only [s]; split_ifs <;> norm_num, one_mul]
  refine (nevanlinnaOrder_eq_top_of_eventually_posLog_ge_exp
    (companionPer_differentiable_and_ode n).1
    (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num : (0 : ℝ) < 1 / 2)
    ⟨fun r ↦ -((r / 2 : ℝ) : ℂ), ?_, ?_⟩).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · have hlog : ∀ᶠ r in atTop,
        (1 / 6 : ℝ) * Real.exp ((1 / 2 : ℝ) * r) ≤
          Real.log (C₁ / 2) + (1 / 3 : ℝ) * Real.exp (r / 2) := by
      have hbound : ∀ᶠ r in atTop,
          -Real.log (C₁ / 2) ≤ (1 / 6 : ℝ) * Real.exp (r / 2) := by
        have ht : Tendsto (fun r : ℝ ↦ (1 / 6 : ℝ) * Real.exp (r / 2)) atTop atTop :=
          (hexp_tend.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 6))
        exact ht.eventually_ge_atTop (-Real.log (C₁ / 2))
      filter_upwards [hbound] with r hr
      rw [show (1 / 2 : ℝ) * r = r / 2 by ring]
      linarith
    filter_upwards [hbd_ev, hlog] with r hnorm hl
    have hpos : 0 < (C₁ / 2) * Real.exp ((1 / 3 : ℝ) * Real.exp (r / 2)) := by positivity
    have hlog_le : Real.log ((C₁ / 2) * Real.exp ((1 / 3 : ℝ) * Real.exp (r / 2))) ≤
        Real.log ‖companionPer n (-((r / 2 : ℝ) : ℂ))‖ :=
      Real.log_le_log hpos hnorm
    rw [Real.log_mul (half_pos hC₁_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    rw [Real.posLog_apply]
    exact (hl.trans hlog_le).trans (le_max_right 0 _)

private lemma infiniteOrder_firstOrder_sol_infinite_order (n : ℤ) {g : ℂ → ℂ}
    (hg_diff : Differentiable ℂ g)
    (hg_ode : ∀ z : ℂ, deriv g z + ((2 / 3 : ℂ) * Complex.exp (-z) - (8 / 3 - (n : ℂ))) * g z =
      Complex.exp (-z)) :
    ValueDistribution.nevanlinnaOrder g = ⊤ ∧ ¬ IsExpPoly g := by
  obtain ⟨hper_diff, hper_ode⟩ := companionPer_differentiable_and_ode n
  have hquot_const : ∃ c : ℂ, ∀ z : ℂ,
      (g z - companionPer n z) / infiniteOrderF₁ n z = c := by
    have hq_diff : Differentiable ℂ fun z ↦ (g z - companionPer n z) / infiniteOrderF₁ n z :=
      (hg_diff.sub hper_diff).div (differentiable_infiniteOrderF₁ n)
        (fun z ↦ Complex.exp_ne_zero _)
    have hq_deriv : ∀ z : ℂ,
        deriv (fun w ↦ (g w - companionPer n w) / infiniteOrderF₁ n w) z = 0 := fun z ↦ by
      have hnum : HasDerivAt (fun w ↦ g w - companionPer n w)
          (deriv g z - deriv (companionPer n) z) z :=
        (hg_diff z).hasDerivAt.sub (hper_diff z).hasDerivAt
      change deriv ((fun w ↦ g w - companionPer n w) / infiniteOrderF₁ n) z = 0
      rw [(hnum.div (hasDerivAt_infiniteOrderF₁ n z) ((infiniteOrderF₁_props n).1 z)).deriv,
        div_eq_zero_iff]
      left
      linear_combination infiniteOrderF₁ n z * (hg_ode z - hper_ode z)
    exact ⟨(g 0 - companionPer n 0) / infiniteOrderF₁ n 0,
      fun z ↦ is_const_of_deriv_eq_zero hq_diff hq_deriv z 0⟩
  obtain ⟨lam, hlam⟩ := hquot_const
  have hg_eq : ∀ z : ℂ, g z = companionPer n z + lam * infiniteOrderF₁ n z := fun z ↦ by
    have hz := hlam z
    rw [div_eq_iff ((infiniteOrderF₁_props n).1 z)] at hz
    linear_combination hz
  have hord_top : ValueDistribution.nevanlinnaOrder g = ⊤ := by
    rcases eq_or_ne lam 0 with rfl | hlam0
    · have hg_per : g = companionPer n := funext fun z ↦ by simp [hg_eq z]
      rw [hg_per]
      exact companionPer_nevanlinnaOrder n
    · let κ : ℂ := lam * (Complex.exp ((4 * Real.pi / 3 : ℝ) * Complex.I) - 1)
      have hκ : κ ≠ 0 := by
        refine mul_ne_zero hlam0 (sub_ne_zero.mpr fun h ↦ ?_)
        have hcos : Real.cos (4 * Real.pi / 3) = 1 := by
          have hre := congrArg Complex.re h
          rwa [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
        have hval : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
          rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add,
            Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
          ring
        linarith
      have hdiff_eq : (fun z ↦ g (z + 2 * Real.pi * Complex.I) - g z) =
          fun z ↦ κ * infiniteOrderF₁ n z := funext fun z ↦ by
        rw [hg_eq (z + 2 * Real.pi * Complex.I), hg_eq z, companionPer_periodic n z]
        have hf1_shift : infiniteOrderF₁ n (z + 2 * Real.pi * Complex.I) =
            Complex.exp ((4 * Real.pi / 3 : ℝ) * Complex.I) * infiniteOrderF₁ n z := by
          have hexp_shift :
              Complex.exp (-(z + 2 * Real.pi * Complex.I)) = Complex.exp (-z) := by
            rw [neg_add, Complex.exp_add,
              show -(2 * (Real.pi : ℂ) * Complex.I) = (-1 : ℤ) * (2 * Real.pi * Complex.I) by
                push_cast; ring,
              Complex.exp_int_mul_two_pi_mul_I, mul_one]
          rw [infiniteOrderF₁_apply, infiniteOrderF₁_apply, hexp_shift, mul_add, ← add_assoc,
            Complex.exp_add, mul_comm (Complex.exp _),
            show (8 / 3 - (n : ℂ)) * (2 * Real.pi * Complex.I) =
              ((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I +
                ((2 - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hf1_shift]
        dsimp only [κ]; ring
      have hf1_le : ValueDistribution.nevanlinnaOrder (infiniteOrderF₁ n) ≤
          ValueDistribution.nevanlinnaOrder g := by
        have h1 : ValueDistribution.nevanlinnaOrder (fun z ↦ κ * infiniteOrderF₁ n z) ≤
            ValueDistribution.nevanlinnaOrder g := by
          rw [← hdiff_eq]
          exact ValueDistribution.nevanlinnaOrder_fwdDiff_le
            (meromorphic_of_differentiable hg_diff) _
        have hinv : infiniteOrderF₁ n = (fun _ ↦ κ⁻¹) * (fun z ↦ κ * infiniteOrderF₁ n z) :=
          funext fun z ↦ by simp [Pi.mul_apply, inv_mul_cancel_left₀ hκ]
        have h0 : ValueDistribution.nevanlinnaOrder (fun _ : ℂ ↦ κ⁻¹) = 0 := by
          simpa using ValueDistribution.nevanlinnaOrder_polynomial_eval (Polynomial.C κ⁻¹)
        have h2 : ValueDistribution.nevanlinnaOrder (infiniteOrderF₁ n) ≤
            ValueDistribution.nevanlinnaOrder (fun z ↦ κ * infiniteOrderF₁ n z) := by
          nth_rw 1 [hinv]
          exact (ValueDistribution.nevanlinnaOrder_mul_le
            (meromorphic_of_differentiable (differentiable_const κ⁻¹))
            (meromorphic_of_differentiable ((differentiable_infiniteOrderF₁ n).const_mul κ))).trans
              (by simp [h0])
        exact h2.trans h1
      rw [(infiniteOrderF₁_props n).2.2.2.1] at hf1_le
      exact top_le_iff.mp hf1_le
  exact ⟨hord_top, fun hep ↦
    (ValueDistribution.nevanlinnaOrder_eq_top_iff.mp hord_top) hep.isFiniteNevanlinnaOrder⟩

/-- Existence of a linearly independent infinite-order companion solution
`g = infiniteOrderF₁ n * P` for the unperturbed equation (`main.tex:287-305`). -/
theorem exists_infiniteOrder_companion (n : ℤ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      IsSecondOrderLinearODESolution (infiniteOrderA n) (infiniteOrderB n) g ∧
      LinearIndependent ℂ ![infiniteOrderF₁ n, g] ∧
      ValueDistribution.nevanlinnaOrder g = ⊤ ∧ ¬ IsExpPoly g := by
  have hq_diff : Differentiable ℂ (fun ζ ↦ Complex.exp (-ζ) / infiniteOrderF₁ n ζ) :=
    differentiable_id.neg.cexp.div (differentiable_infiniteOrderF₁ n)
      (fun ζ ↦ Complex.exp_ne_zero _)
  obtain ⟨P, hP0, hPd⟩ := hq_diff.isExactOn_univ.with_val_at 0 0
  let g : ℂ → ℂ := fun z ↦ infiniteOrderF₁ n z * P z
  have hg_diff : Differentiable ℂ g := (differentiable_infiniteOrderF₁ n).mul
    fun z ↦ (hPd z trivial).differentiableAt
  obtain ⟨hode2, hode1⟩ := (infiniteOrder_firstOrder_ode_and_printed_erratum n).1 P
    (fun z ↦ hPd z trivial)
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [hP0, mul_zero]
  have hdg0 : deriv g 0 = 1 := by
    have h0 := hode1 0
    change deriv g 0 + _ * g 0 = _ at h0
    rw [hg0, mul_zero, add_zero, neg_zero, Complex.exp_zero] at h0
    exact h0
  have hli : LinearIndependent ℂ ![infiniteOrderF₁ n, g] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have heval : ∀ z : ℂ, c 0 * infiniteOrderF₁ n z + c 1 * g z = 0 := fun z ↦ by
      simpa [Fin.sum_univ_two] using congr_fun hc z
    have h0 := heval 0
    rw [hg0, mul_zero, add_zero, mul_eq_zero] at h0
    have hc0 : c 0 = 0 := h0.resolve_right (Complex.exp_ne_zero _)
    have hc1_fun : (fun z ↦ c 1 * g z) = 0 := funext fun z ↦ by
      have hz := heval z
      rwa [hc0, zero_mul, zero_add] at hz
    have hc1_deriv := congrArg (fun φ : ℂ → ℂ ↦ deriv φ 0) hc1_fun
    rw [deriv_const_mul _ (hg_diff 0), hdg0, mul_one,
      show (0 : ℂ → ℂ) = fun _ ↦ (0 : ℂ) from rfl, deriv_const] at hc1_deriv
    fin_cases i
    · exact hc0
    · exact hc1_deriv
  obtain ⟨hord, hnot⟩ := infiniteOrder_firstOrder_sol_infinite_order n hg_diff hode1
  exact ⟨g, hg_diff, hode2, hli, hord, hnot⟩

/-- Every nontrivial entire solution of the unperturbed equation
`h'' + infiniteOrderA n h' + infiniteOrderB n h = 0` has infinite Nevanlinna order and is not
an exponential polynomial (`main.tex:304-305`). -/
theorem infiniteOrder_all_nontrivial_solutions (n : ℤ) {h : ℂ → ℂ} (hh_diff : Differentiable ℂ h)
    (hh_ode : IsSecondOrderLinearODESolution (infiniteOrderA n) (infiniteOrderB n) h)
    (hh_ne : h ≠ 0) :
    ValueDistribution.nevanlinnaOrder h = ⊤ ∧ ¬ IsExpPoly h := by
  let f₁ := infiniteOrderF₁ n
  let W : ℂ → ℂ := fun z ↦ f₁ z * deriv h z - deriv f₁ z * h z
  let denom : ℂ → ℂ := fun z ↦ f₁ z * Complex.exp (-z)
  have hf1_diff : Differentiable ℂ f₁ := differentiable_infiniteOrderF₁ n
  have hdh_diff : Differentiable ℂ (deriv h) :=
    ContDiff.differentiable_deriv_two hh_diff.contDiff
  have hdf1_diff : Differentiable ℂ (deriv f₁) :=
    ContDiff.differentiable_deriv_two hf1_diff.contDiff
  have hW_diff : Differentiable ℂ W := (hf1_diff.mul hdh_diff).sub (hdf1_diff.mul hh_diff)
  have hden_diff : Differentiable ℂ denom := hf1_diff.mul differentiable_id.neg.cexp
  have hden_ne : ∀ z : ℂ, denom z ≠ 0 := fun z ↦
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hW_deriv : ∀ z : ℂ, HasDerivAt W (-infiniteOrderA n z * W z) z := fun z ↦ by
    have hd := ((hf1_diff z).hasDerivAt.mul (hdh_diff z).hasDerivAt).sub
      ((hdf1_diff z).hasDerivAt.mul (hh_diff z).hasDerivAt)
    have hf1_ode := (isSecondOrderLinearODESolution_iff _ _ _).mp
      (infiniteOrderF₁_props n).2.2.1 z
    have hh_ode_z := (isSecondOrderLinearODESolution_iff _ _ _).mp hh_ode z
    convert hd using 1
    dsimp only [W, f₁]
    linear_combination (h z * hf1_ode - infiniteOrderF₁ n z * hh_ode_z)
  have hden_deriv : ∀ z : ℂ, HasDerivAt denom (-infiniteOrderA n z * denom z) z := fun z ↦ by
    have heneg : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (-Complex.exp (-z)) z := by
      simpa using (hasDerivAt_id' z).neg.cexp
    have hd := (hasDerivAt_infiniteOrderF₁ n z).mul heneg
    convert hd using 1
    dsimp only [denom, f₁]
    rw [infiniteOrderA_apply]
    ring
  have hQ_const : ∃ c : ℂ, ∀ z : ℂ, W z / denom z = c := by
    have hQ_diff : Differentiable ℂ fun z ↦ W z / denom z :=
      hW_diff.div hden_diff hden_ne
    have hQ_deriv : ∀ z : ℂ, deriv (fun w ↦ W w / denom w) z = 0 := fun z ↦ by
      change deriv (W / denom) z = 0
      rw [((hW_deriv z).div (hden_deriv z) (hden_ne z)).deriv, div_eq_zero_iff]
      left; ring
    exact ⟨W 0 / denom 0, fun z ↦ is_const_of_deriv_eq_zero hQ_diff hQ_deriv z 0⟩
  obtain ⟨c, hc⟩ := hQ_const
  have hW_eq : ∀ z : ℂ, W z = c * denom z := fun z ↦ by
    have hz := hc z
    rw [div_eq_iff (hden_ne z)] at hz
    exact hz
  have hord_top : ValueDistribution.nevanlinnaOrder h = ⊤ := by
    rcases eq_or_ne c 0 with rfl | hc0
    · have hq_const : ∃ μ : ℂ, ∀ z : ℂ, h z / f₁ z = μ := by
        have hq_diff : Differentiable ℂ fun z ↦ h z / f₁ z :=
          hh_diff.div hf1_diff (fun z ↦ Complex.exp_ne_zero _)
        have hq_deriv : ∀ z : ℂ, deriv (fun w ↦ h w / f₁ w) z = 0 := fun z ↦ by
          change deriv (h / f₁) z = 0
          rw [((hh_diff z).hasDerivAt.div (hf1_diff z).hasDerivAt
              (Complex.exp_ne_zero _)).deriv, div_eq_zero_iff]
          left
          have h0 := hW_eq z
          dsimp only [W] at h0
          linear_combination h0
        exact ⟨h 0 / f₁ 0, fun z ↦ is_const_of_deriv_eq_zero hq_diff hq_deriv z 0⟩
      obtain ⟨μ, hμ⟩ := hq_const
      have h_eq : h = fun z ↦ μ * f₁ z := funext fun z ↦ by
        have hz := hμ z
        have hf1z : f₁ z ≠ 0 := Complex.exp_ne_zero _
        rw [div_eq_iff hf1z] at hz
        linear_combination hz
      have hμ0 : μ ≠ 0 := fun h0 ↦ hh_ne (funext fun z ↦ by simpa [h0] using congr_fun h_eq z)
      have hf1_eq : (fun z ↦ μ⁻¹ * h z) = f₁ := funext fun z ↦ by
        rw [h_eq]; simp [inv_mul_cancel_left₀ hμ0]
      exact nevanlinnaOrder_eq_top_of_const_mul (inv_ne_zero hμ0)
        (meromorphic_of_differentiable hh_diff)
        (by rw [hf1_eq]; exact (infiniteOrderF₁_props n).2.2.2.1)
    · let g : ℂ → ℂ := fun z ↦ c⁻¹ * h z
      have hg_diff : Differentiable ℂ g := hh_diff.const_mul c⁻¹
      have hg_ode : ∀ z : ℂ,
          deriv g z + ((2 / 3 : ℂ) * Complex.exp (-z) - (8 / 3 - (n : ℂ))) * g z =
            Complex.exp (-z) := fun z ↦ by
        have hW_z := hW_eq z
        have hdg : deriv g z = c⁻¹ * deriv h z := deriv_const_mul c⁻¹ (hh_diff z)
        have hmul : f₁ z * (deriv g z +
            ((2 / 3 : ℂ) * Complex.exp (-z) - (8 / 3 - (n : ℂ))) * g z) =
            f₁ z * Complex.exp (-z) := by
          have hdf1 := (hasDerivAt_infiniteOrderF₁ n z).deriv
          dsimp only [g, W, denom, f₁] at hdg hW_z ⊢
          rw [hdg]
          calc infiniteOrderF₁ n z * (c⁻¹ * deriv h z +
                  ((2 / 3 : ℂ) * Complex.exp (-z) - (8 / 3 - (n : ℂ))) * (c⁻¹ * h z))
              = c⁻¹ * (infiniteOrderF₁ n z * deriv h z - deriv (infiniteOrderF₁ n) z * h z) := by
                rw [hdf1]; ring
            _ = c⁻¹ * (c * (infiniteOrderF₁ n z * Complex.exp (-z))) := by rw [hW_z]
            _ = infiniteOrderF₁ n z * Complex.exp (-z) := by
                rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
        exact mul_left_cancel₀ (Complex.exp_ne_zero _) hmul
      have hord_g := (infiniteOrder_firstOrder_sol_infinite_order n hg_diff hg_ode).1
      exact nevanlinnaOrder_eq_top_of_const_mul (inv_ne_zero hc0)
        (meromorphic_of_differentiable hh_diff) hord_g
  exact ⟨hord_top, fun hep ↦
    (ValueDistribution.nevanlinnaOrder_eq_top_iff.mp hord_top) hep.isFiniteNevanlinnaOrder⟩

/-! ### 4. Perturbed Equation (`\eqref{f2}`) and Logarithmic Derivatives -/

/-- First-order coefficient `A₂(n, z) = -5/3 - n + (2/3) exp (-z)` of the perturbed equation. -/
noncomputable def perturbedA (n : ℤ) (z : ℂ) : ℂ :=
  -5 / 3 - (n : ℂ) + (2 / 3 : ℂ) * Complex.exp (-z)

/-- Unapplied definitional expansion of `perturbedA`. -/
theorem perturbedA_def (n : ℤ) :
    perturbedA n = fun z ↦ -5 / 3 - (n : ℂ) + (2 / 3 : ℂ) * Complex.exp (-z) := by rfl

/-- Pointwise evaluation of `perturbedA`. -/
@[simp, grind =]
theorem perturbedA_apply (n : ℤ) (z : ℂ) :
    perturbedA n z = -5 / 3 - (n : ℂ) + (2 / 3 : ℂ) * Complex.exp (-z) := by rfl

/-- Zeroth-order coefficient `B₂(n, z) = -2/3 + 2n` of the perturbed equation. -/
noncomputable def perturbedB (n : ℤ) (_ : ℂ) : ℂ :=
  -2 / 3 + 2 * (n : ℂ)

/-- Unapplied definitional expansion of `perturbedB`. -/
theorem perturbedB_def (n : ℤ) :
    perturbedB n = fun _ ↦ -2 / 3 + 2 * (n : ℂ) := by rfl

/-- Pointwise evaluation of `perturbedB`. -/
@[simp, grind =]
theorem perturbedB_apply (n : ℤ) (z : ℂ) :
    perturbedB n z = -2 / 3 + 2 * (n : ℂ) := by rfl

/-- Perturbed exponential-sum solution `f₂(z) = 1 + (1 - 3n) exp z + (1 - 3n)(1 - 3n/4) exp (2z)`
solving `f'' + perturbedA n f' + perturbedB n f = 0`. -/
noncomputable def perturbedF₂ (n : ℤ) (z : ℂ) : ℂ :=
  1 + (1 - 3 * (n : ℂ)) * Complex.exp z +
    (1 - 3 * (n : ℂ)) * (1 - 3 / 4 * (n : ℂ)) * Complex.exp (2 * z)

/-- Unapplied definitional expansion of `perturbedF₂`. -/
theorem perturbedF₂_def (n : ℤ) :
    perturbedF₂ n = fun z ↦
      1 + (1 - 3 * (n : ℂ)) * Complex.exp z +
        (1 - 3 * (n : ℂ)) * (1 - 3 / 4 * (n : ℂ)) * Complex.exp (2 * z) := by rfl

/-- Pointwise evaluation of `perturbedF₂`. -/
@[simp, grind =]
theorem perturbedF₂_apply (n : ℤ) (z : ℂ) :
    perturbedF₂ n z =
      1 + (1 - 3 * (n : ℂ)) * Complex.exp z +
        (1 - 3 * (n : ℂ)) * (1 - 3 / 4 * (n : ℂ)) * Complex.exp (2 * z) := by rfl

/-- Properties of the perturbed solution `perturbedF₂ n` (`\eqref{f2}`): ODE solution, exact
exponential order `1`, frequency set `{1, 2}`, simplicity, commensurable frequencies, strong
duality with `perturbedA n`, and slow growth `T(r, perturbedB n) = o(T(r, perturbedA n))`. -/
theorem perturbedF₂_props (n : ℤ) :
    IsSecondOrderLinearODESolution (perturbedA n) (perturbedB n) (perturbedF₂ n) ∧
      IsExpPolyOfOrderLe 1 (perturbedF₂ n) ∧ exactExpOrder (perturbedF₂ n) = 1 ∧
      expFreqSet 1 (perturbedF₂ n) = {1, 2} ∧ IsSimpleExpPoly (perturbedF₂ n) ∧
      HasCommensurableExpFreqs (perturbedF₂ n) ∧
      AreStronglyDualExpPoly (perturbedF₂ n) (perturbedA n) ∧
      ValueDistribution.characteristic (perturbedB n) ⊤ =o[atTop]
        ValueDistribution.characteristic (perturbedA n) ⊤ := by
  have h13 : (n : ℂ) ≠ 1 / 3 := fun h ↦
    int_three_sub_ne_zero 1 (by omega) n (by linear_combination -3 * h)
  have h43 : (n : ℂ) ≠ 4 / 3 := fun h ↦
    int_three_sub_ne_zero 4 (by omega) n (by linear_combination -3 * h)
  have hex := example_1_2_repaired
  have hB_eq : perturbedB n = fun _ ↦ 2 * (n : ℂ) - 2 / 3 := funext fun z ↦ by simp; ring
  have hsol := hex.1 (n : ℂ)
  have hprops := hex.2 (n : ℂ) h13 h43
  dsimp only at hsol hprops
  rw [← perturbedA_def n, ← hB_eq, ← perturbedF₂_def n] at hsol
  rw [← perturbedA_def n, ← perturbedF₂_def n] at hprops
  obtain ⟨hA_le, hA_ord⟩ := order_one_exp_neg (f := perturbedA n)
    (F₀ := fun _ ↦ -5 / 3 - (n : ℂ)) (a := 2 / 3) (by norm_num)
    (isExpPolyOfOrderLe_const 0 _) (fun z ↦ rfl)
  refine ⟨hsol, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2.1,
    hprops.2.2.2.2.2, ?_⟩
  rw [perturbedB_def]
  exact characteristic_const_isLittleO_expPoly _ hA_le.isExpPoly (by omega)

/-- Logarithmic derivative of `infiniteOrderF₁ n`: equals `-(2/3) exp(-z) + (8/3 - n)` everywhere
and is an exponential polynomial of exact order `1`. -/
theorem infiniteOrderF₁_logDeriv_isExpPoly (n : ℤ) :
    (∀ z : ℂ, deriv (infiniteOrderF₁ n) z / infiniteOrderF₁ n z =
        -(2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ))) ∧
      IsExpPoly (fun z ↦ deriv (infiniteOrderF₁ n) z / infiniteOrderF₁ n z) ∧
      exactExpOrder (fun z ↦ deriv (infiniteOrderF₁ n) z / infiniteOrderF₁ n z) = 1 := by
  have hval : ∀ z : ℂ, deriv (infiniteOrderF₁ n) z / infiniteOrderF₁ n z =
      -(2 / 3 : ℂ) * Complex.exp (-z) + (8 / 3 - (n : ℂ)) := fun z ↦ by
    rw [(hasDerivAt_infiniteOrderF₁ n z).deriv,
      mul_div_cancel_right₀ _ ((infiniteOrderF₁_props n).1 z)]
  obtain ⟨h_le, h_ord⟩ := order_one_exp_neg
    (f := fun z ↦ deriv (infiniteOrderF₁ n) z / infiniteOrderF₁ n z)
    (F₀ := fun _ ↦ 8 / 3 - (n : ℂ)) (a := -(2 / 3 : ℂ)) (by norm_num)
    (isExpPolyOfOrderLe_const 0 _) (fun z ↦ by rw [hval z]; ring)
  exact ⟨hval, h_le.isExpPoly, h_ord⟩

/-- Numerator polynomial in `exp z` for the logarithmic derivative
`(perturbedF₂ n)' / perturbedF₂ n`. -/
noncomputable def perturbedF₂LogDerivNum (n : ℤ) : ℂ[X] :=
  Polynomial.C (1 - 3 * (n : ℂ)) * Polynomial.X +
    Polynomial.C (2 * (1 - 3 * (n : ℂ)) * (1 - 3 / 4 * (n : ℂ))) * Polynomial.X ^ 2

/-- Definitional expansion of `perturbedF₂LogDerivNum`. -/
theorem perturbedF₂LogDerivNum_def (n : ℤ) :
    perturbedF₂LogDerivNum n =
      Polynomial.C (1 - 3 * (n : ℂ)) * Polynomial.X +
        Polynomial.C (2 * (1 - 3 * (n : ℂ)) * (1 - 3 / 4 * (n : ℂ))) *
          Polynomial.X ^ 2 := by
  rfl

/-- Denominator polynomial in `exp z` for the logarithmic derivative
`(perturbedF₂ n)' / perturbedF₂ n`. -/
noncomputable def perturbedF₂LogDerivDen (n : ℤ) : ℂ[X] :=
  1 + Polynomial.C (1 - 3 * (n : ℂ)) * Polynomial.X +
    Polynomial.C ((1 - 3 * (n : ℂ)) * (1 - 3 / 4 * (n : ℂ))) * Polynomial.X ^ 2

/-- Definitional expansion of `perturbedF₂LogDerivDen`. -/
theorem perturbedF₂LogDerivDen_def (n : ℤ) :
    perturbedF₂LogDerivDen n =
      1 + Polynomial.C (1 - 3 * (n : ℂ)) * Polynomial.X +
        Polynomial.C ((1 - 3 * (n : ℂ)) * (1 - 3 / 4 * (n : ℂ))) * Polynomial.X ^ 2 := by
  rfl

/-- Logarithmic derivative of `perturbedF₂ n`: agrees away from zeros with the coprime rational
function `(perturbedF₂LogDerivNum n).eval (exp z) / (perturbedF₂LogDerivDen n).eval (exp z)`, and
is not an exponential polynomial. -/
theorem perturbedF₂_logDeriv_props (n : ℤ) :
    (∀ z : ℂ, perturbedF₂ n z ≠ 0 →
        deriv (perturbedF₂ n) z / perturbedF₂ n z =
          (perturbedF₂LogDerivNum n).eval (Complex.exp z) /
            (perturbedF₂LogDerivDen n).eval (Complex.exp z)) ∧
      IsCoprime (perturbedF₂LogDerivNum n) (perturbedF₂LogDerivDen n) ∧
      ¬ IsExpPoly (fun z ↦ deriv (perturbedF₂ n) z / perturbedF₂ n z) := by
  let a : ℂ := 1 - 3 * (n : ℂ)
  let b : ℂ := (1 - 3 * (n : ℂ)) * (1 - 3 / 4 * (n : ℂ))
  have ha : a ≠ 0 := by simpa using int_three_sub_ne_zero 1 (by omega) n
  have h34 : 1 - 3 / 4 * (n : ℂ) ≠ 0 := fun h ↦
    int_three_sub_ne_zero 4 (by omega) n (by linear_combination 4 * h)
  have hb : b ≠ 0 := mul_ne_zero ha h34
  have hden_eval : ∀ z : ℂ,
      perturbedF₂ n z = (perturbedF₂LogDerivDen n).eval (Complex.exp z) := fun z ↦ by
    rw [perturbedF₂_apply, perturbedF₂LogDerivDen_def]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    rw [← Complex.exp_nat_mul]
    push_cast; ring_nf
  have hderiv_eval : ∀ z : ℂ,
      HasDerivAt (perturbedF₂ n) ((perturbedF₂LogDerivNum n).eval (Complex.exp z)) z := fun z ↦ by
    have hd1 : HasDerivAt (fun w ↦ a * Complex.exp w) (a * Complex.exp z) z :=
      (Complex.hasDerivAt_exp z).const_mul a
    have hd2 : HasDerivAt (fun w ↦ b * Complex.exp (2 * w)) (2 * b * Complex.exp (2 * z)) z := by
      convert (((hasDerivAt_id' z).const_mul (2 : ℂ)).cexp.const_mul b) using 1
      ring
    have hsum : HasDerivAt (perturbedF₂ n) (a * Complex.exp z + 2 * b * Complex.exp (2 * z)) z := by
      rw [perturbedF₂_def]
      convert ((hasDerivAt_const z (1 : ℂ)).fun_add hd1).fun_add hd2 using 1
      ring
    convert hsum using 1
    rw [perturbedF₂LogDerivNum_def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    rw [← Complex.exp_nat_mul]
    dsimp only [a, b]; push_cast; ring_nf
  have hquot : ∀ z : ℂ,
      deriv (perturbedF₂ n) z / perturbedF₂ n z =
        (perturbedF₂LogDerivNum n).eval (Complex.exp z) /
          (perturbedF₂LogDerivDen n).eval (Complex.exp z) := fun z ↦ by
    rw [(hderiv_eval z).deriv, hden_eval z]
  have hcop : IsCoprime (perturbedF₂LogDerivNum n) (perturbedF₂LogDerivDen n) := by
    have hfac : perturbedF₂LogDerivNum n =
        Polynomial.X * (Polynomial.C a + Polynomial.C (2 * b) * Polynomial.X) := by
      rw [perturbedF₂LogDerivNum_def]; dsimp only [a, b]; ring
    have hcopX : IsCoprime Polynomial.X (perturbedF₂LogDerivDen n) :=
      ⟨-(Polynomial.C a + Polynomial.C b * Polynomial.X), 1, by
        rw [perturbedF₂LogDerivDen_def]; ring⟩
    let c : ℂ := 3 * (1 - 3 * (n : ℂ))
    have hc : c ≠ 0 := mul_ne_zero (by norm_num) ha
    have hcab : 4 * b - a ^ 2 = c := by dsimp only [a, b, c]; ring
    have hcopL : IsCoprime (Polynomial.C a + Polynomial.C (2 * b) * Polynomial.X)
        (perturbedF₂LogDerivDen n) := by
      refine ⟨-Polynomial.C c⁻¹ * (Polynomial.C a + Polynomial.C (2 * b) * Polynomial.X),
        Polynomial.C (c⁻¹ * (4 * b)), ?_⟩
      rw [perturbedF₂LogDerivDen_def]
      calc (-Polynomial.C c⁻¹ * (Polynomial.C a + Polynomial.C (2 * b) * Polynomial.X)) *
              (Polynomial.C a + Polynomial.C (2 * b) * Polynomial.X) +
            Polynomial.C (c⁻¹ * (4 * b)) *
              (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2)
          = Polynomial.C c⁻¹ * (Polynomial.C (4 * b) - Polynomial.C a ^ 2) := by
            simp only [map_mul, map_ofNat]; ring
        _ = Polynomial.C (c⁻¹ * (4 * b - a ^ 2)) := by
            rw [← Polynomial.C_pow, ← Polynomial.C_sub, ← Polynomial.C_mul]
        _ = 1 := by rw [hcab, inv_mul_cancel₀ hc, Polynomial.C_1]
    rw [hfac]
    exact hcopX.mul_left hcopL
  have hnot_ep : ¬ IsExpPoly (fun z ↦ deriv (perturbedF₂ n) z / perturbedF₂ n z) := by
    intro hep
    have hdeg_pos : 0 < (perturbedF₂LogDerivDen n).degree := by
      have hden_eq : perturbedF₂LogDerivDen n =
          Polynomial.C b * Polynomial.X ^ 2 + (1 + Polynomial.C a * Polynomial.X) := by
        rw [perturbedF₂LogDerivDen_def]; ring
      have hlt : (1 + Polynomial.C a * Polynomial.X).degree <
          (Polynomial.C b * Polynomial.X ^ 2).degree := by
        rw [Polynomial.degree_C_mul_X_pow 2 hb]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · exact (Polynomial.degree_one_le).trans_lt (by norm_num)
        · exact (Polynomial.degree_C_mul_X_le a).trans_lt (by norm_num)
      rw [hden_eq, Polynomial.degree_add_eq_left_of_degree_lt hlt,
        Polynomial.degree_C_mul_X_pow 2 hb]
      norm_num
    obtain ⟨w₀, hw₀⟩ := Complex.exists_root hdeg_pos
    have hw₀_ne : w₀ ≠ 0 := by
      rintro rfl
      have h0 := hw₀
      rw [Polynomial.IsRoot, perturbedF₂LogDerivDen_def] at h0
      simp at h0
    let z₀ : ℂ := Complex.log w₀
    have hexp_z₀ : Complex.exp z₀ = w₀ := Complex.exp_log hw₀_ne
    have hf₂_z₀ : perturbedF₂ n z₀ = 0 := by
      rw [hden_eval z₀, hexp_z₀]; exact hw₀
    have hnum_ne : (perturbedF₂LogDerivNum n).eval w₀ ≠ 0 := by
      intro h0
      obtain ⟨U, V, hUV⟩ := hcop
      have h1 := congrArg (Polynomial.eval w₀) hUV
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, h0,
        show (perturbedF₂LogDerivDen n).eval w₀ = 0 from hw₀, mul_zero, zero_add] at h1
      exact one_ne_zero h1.symm
    have hdz₀ : deriv (perturbedF₂ n) z₀ ≠ 0 := by
      rw [(hderiv_eval z₀).deriv, hexp_z₀]; exact hnum_ne
    have hlim_zero : Tendsto
        (fun z ↦ (z - z₀) * (deriv (perturbedF₂ n) z / perturbedF₂ n z))
        (𝓝[≠] z₀) (𝓝 0) := by
      have hcont := hep.differentiable.continuous.continuousWithinAt (s := {z₀}ᶜ) (x := z₀)
      have hsub : ContinuousWithinAt (fun z ↦ z - z₀) {z₀}ᶜ z₀ :=
        continuousWithinAt_id.sub continuousWithinAt_const
      have hmul : ContinuousWithinAt
          (fun z ↦ (z - z₀) * (deriv (perturbedF₂ n) z / perturbedF₂ n z)) {z₀}ᶜ z₀ :=
        hsub.mul hcont
      simpa using hmul.tendsto
    have hderiv_cont : Continuous (deriv (perturbedF₂ n)) := by
      have heq : deriv (perturbedF₂ n) =
          fun z ↦ (perturbedF₂LogDerivNum n).eval (Complex.exp z) :=
        funext fun z ↦ (hderiv_eval z).deriv
      rw [heq]
      exact (perturbedF₂LogDerivNum n).continuous.comp Complex.continuous_exp
    have hlim_deriv : Tendsto (deriv (perturbedF₂ n)) (𝓝[≠] z₀) (𝓝 (deriv (perturbedF₂ n) z₀)) :=
      hderiv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_slope : Tendsto (slope (perturbedF₂ n) z₀) (𝓝[≠] z₀)
        (𝓝 (deriv (perturbedF₂ n) z₀)) :=
      ((hderiv_eval z₀).deriv ▸ (hderiv_eval z₀)).tendsto_slope
    have hlim_one : Tendsto
        (fun z ↦ (z - z₀) * (deriv (perturbedF₂ n) z / perturbedF₂ n z))
        (𝓝[≠] z₀) (𝓝 1) := by
      have hdiv := hlim_deriv.div hlim_slope hdz₀
      rw [div_self hdz₀] at hdiv
      refine hdiv.congr (fun z ↦ ?_)
      dsimp only [Pi.div_apply]
      rw [slope_def_field, hf₂_z₀, sub_zero, div_div_eq_mul_div, mul_comm, mul_div_assoc]
    exact zero_ne_one (tendsto_nhds_unique hlim_zero hlim_one)
  exact ⟨fun z _ ↦ hquot z, hcop, hnot_ep⟩

end Papers.arxiv_2101_12473
