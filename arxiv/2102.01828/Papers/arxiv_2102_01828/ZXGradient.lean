module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01828.ZXCalculus

import Papers.arxiv_2102_01828.UnitaryDesign
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ZX-Calculus Gradients, Parameter-Shift Rule, and Zero Expectation

Formalization of Sections 3.1 and 3.2 (Theorem 2, Parameter-Shift Rule, Lemma 1, Theorem 3,
Corollary 1) of Chen Zhao and Xiao-Shan Gao, *Analyzing the barren plateau phenomenon in training
quantum neural networks with the ZX-calculus* (`arXiv:2102.01828`, `main.tex:188-309, 793-830`).

## Main definitions

* `ParamGraphLikeZX.baseWeight`, `ParamGraphLikeZX.doubleWeight`: parameter-independent weights in
  the Fourier expansion of `Tr(ρ G(θ)† H G(θ))`.

## Main results

* `zx_gradient_spider_pair`, `zx_gradient_paramGraphLike`, `paramGraphLike_parameter_shift_rule`,
  `pqc_parameter_shift_rule`: Theorem 2 (`thm:zx-gradient`, `main.tex:216-246`) and graphical
  parameter-shift rule.
* `zx_integration_one`: Lemma 1 (`thm:integration-1`, `main.tex:278`).
* `integral_partialDeriv_paramGraphLike_eq_zero`, `integral_partialDeriv_pqc_eq_zero`,
  `expectation_partialDeriv_paramGraphLike_eq_zero`, `expectation_partialDeriv_pqc_eq_zero`:
  Theorem 3 (`main.tex:293`) and Corollary 1 (`main.tex:304`).
* `integral_uniformExpect_swap`, `uniformExpect_peel_coord`: Fubini / coordinate-peeling lemmas for
  `uniformExpect`.
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum

/-! ### Elementary Fourier integrals over `[-π, π]` -/

/-- Interval integral distributes over finite sums of interval-integrable functions. -/
theorem intervalIntegral_finset_sum {ι : Type*} {a b : ℝ} {s : Finset ι}
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hint : ∀ (u : Finset ι), (∀ i ∈ u, IntervalIntegrable (f i) MeasureTheory.volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ u, f i x) MeasureTheory.volume a b := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp [intervalIntegrable_const]
    | @insert i t hi ih =>
      intro hfu
      simp_rw [Finset.sum_insert hi]
      exact (hfu i (Finset.mem_insert_self i t)).add
        (ih fun k hk => hfu k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs := hint s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [intervalIntegral.integral_add hfi hfs, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Exact complex Fourier integral `(2π)⁻¹ ∫_{-π}^{π} e^{i k θ} dθ = δ_{k, 0}` for `k : ℤ`
(`main.tex:285, 333`). -/
theorem integral_exp_int_mul_I (k : ℤ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ θ in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))) =
      if k = 0 then 1 else 0 := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, ↓reduceIte]
    have hsub : ((Real.pi - -Real.pi : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub, mul_one, inv_mul_cancel₀ hpi]
  · simp only [hk, ↓reduceIte]
    have hki : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt
          (fun t : ℝ => Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)) / ((k : ℂ) * Complex.I))
          (Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (k : ℂ) * Complex.I * (t : ℂ))
          ((k : ℂ) * Complex.I) θ := by
        simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul ((k : ℂ) * Complex.I)
      have h2 := (h1.cexp).div_const ((k : ℂ) * Complex.I)
      convert h2 using 1
      field_simp [hki]
    have hint : IntervalIntegrable
        (fun t : ℝ => Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) MeasureTheory.volume
        (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have heq : Complex.exp ((k : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : (k : ℂ) * Complex.I * (Real.pi : ℂ) =
          (k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [heq, sub_self, mul_zero]

/-- `∫_{-π}^{π} cos θ dθ = 0`. -/
theorem integral_cos_neg_pi_pi : ∫ θ in (-Real.pi)..Real.pi, Real.cos θ = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt Real.sin (Real.cos θ) θ :=
    fun θ _ => Real.hasDerivAt_sin θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Real.continuous_cos.intervalIntegrable _ _)]
  simp [Real.sin_pi]

/-- `∫_{-π}^{π} sin θ dθ = 0`. -/
theorem integral_sin_neg_pi_pi : ∫ θ in (-Real.pi)..Real.pi, Real.sin θ = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ => -Real.cos t) (Real.sin θ) θ := fun θ _ => by
    have h := (Real.hasDerivAt_cos θ).neg
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Real.continuous_sin.intervalIntegrable _ _)]
  simp [Real.cos_neg]

/-- `(2π)⁻¹ ∫_{-π}^{π} cos² θ dθ = 1 / 2`. -/
theorem integral_cos_sq_neg_pi_pi :
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, (Real.cos θ) ^ 2 = 1 / 2 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t => t / 2 + Real.sin (2 * t) / 4) ((Real.cos θ) ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) * 2 / 4) θ :=
      (h2.sin).div_const 4
    convert h1.add h3 using 1
    rw [Real.cos_two_mul]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_pow 2).comp Real.continuous_cos).intervalIntegrable _ _)]
  have hs1 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  have hs2 : Real.sin (2 * -Real.pi) = 0 := by
    rw [mul_neg, Real.sin_neg, Real.sin_two_pi, neg_zero]
  rw [hs1, hs2]
  field_simp [hpi]
  ring

/-- `(2π)⁻¹ ∫_{-π}^{π} sin² θ dθ = 1 / 2`. -/
theorem integral_sin_sq_neg_pi_pi :
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, (Real.sin θ) ^ 2 = 1 / 2 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsum : (∫ θ in (-Real.pi)..Real.pi, (Real.sin θ) ^ 2) +
      (∫ θ in (-Real.pi)..Real.pi, (Real.cos θ) ^ 2) = 2 * Real.pi := by
    have hsin_int : IntervalIntegrable (fun θ : ℝ => (Real.sin θ) ^ 2) MeasureTheory.volume
        (-Real.pi) Real.pi :=
      ((continuous_pow 2).comp Real.continuous_sin).intervalIntegrable _ _
    have hcos_int : IntervalIntegrable (fun θ : ℝ => (Real.cos θ) ^ 2) MeasureTheory.volume
        (-Real.pi) Real.pi :=
      ((continuous_pow 2).comp Real.continuous_cos).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hsin_int hcos_int]
    simp_rw [Real.sin_sq_add_cos_sq]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hcos := integral_cos_sq_neg_pi_pi
  have hcos' : ∫ θ in (-Real.pi)..Real.pi, (Real.cos θ) ^ 2 = Real.pi := by
    have := congrArg ((2 * Real.pi) * ·) hcos
    rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at this
    linarith
  have hsin' : ∫ θ in (-Real.pi)..Real.pi, (Real.sin θ) ^ 2 = Real.pi := by linarith
  rw [hsin']
  field_simp [hpi]

/-- `∫_{-π}^{π} cos θ sin θ dθ = 0`. -/
theorem integral_cos_mul_sin_neg_pi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ * Real.sin θ = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ => (Real.sin t) ^ 2 / 2) (Real.cos θ * Real.sin θ) θ := by
    intro θ _
    have hs := ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)).div_const 2
    have hfn : (fun t : ℝ => (Real.sin t) ^ 2 / 2) = fun t => (Real.sin * Real.sin) t / 2 := by
      funext t; simp [sq]
    rw [hfn]
    convert hs using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
  simp [Real.sin_pi]

/-! ### Theorem 2: ZX-diagram gradients and the parameter-shift rule (`main.tex:216-246`) -/

private theorem cexp_I_add_pi_div_two (θ : ℝ) :
    Complex.exp (Complex.I * ((θ + Real.pi / 2 : ℝ) : ℂ)) =
      Complex.I * Complex.exp (Complex.I * (θ : ℂ)) := by
  have hpi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    have h : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have h : Complex.I * ((θ + Real.pi / 2 : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.exp_add, hpi2]; ring

private theorem cexp_I_neg_add_pi_div_two (θ : ℝ) :
    Complex.exp (Complex.I * ((-(θ + Real.pi / 2) : ℝ) : ℂ)) =
      -Complex.I * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
  have hmpi2 : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
    have h : Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have h : Complex.I * ((-(θ + Real.pi / 2) : ℝ) : ℂ) =
      Complex.I * ((-θ : ℝ) : ℂ) + Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.exp_add, hmpi2]; ring

private theorem hasDerivAt_cexp_I_mul (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I θ := by
    simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul Complex.I
  simpa [mul_comm] using h1.cexp

private theorem hasDerivAt_cexp_neg_I_mul (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((-t : ℝ) : ℂ)))
      (-Complex.I * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) θ := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((-t : ℝ) : ℂ)) (-Complex.I) θ := by
    have hneg : HasDerivAt (fun t : ℝ => ((-t : ℝ) : ℂ)) (-1) θ := by
      simpa using ((hasDerivAt_id θ).neg).ofReal_comp
    simpa using hneg.const_mul Complex.I
  simpa [mul_comm] using h1.cexp

/-- **Theorem 2 (Spider-pair form, `thm:zx-gradient`, `main.tex:216-226`, Appendix B)**:
differentiating the conjugate spider pair `Z_{k₁}^{l₁}(θ) ⊗ Z_{k₂}^{l₂}(-θ)` with respect to `θ`
yields the exact ZX-diagram with `X_0^2(π)` attached to shifted spiders `Z(θ + π/2)` and
`Z(-(θ + π/2))`. -/
theorem zx_gradient_spider_pair (k₁ l₁ k₂ l₂ : ℕ) (θ : ℝ)
    (y₁ : Fin l₁ → Bool) (x₁ : Fin k₁ → Bool)
    (y₂ : Fin l₂ → Bool) (x₂ : Fin k₂ → Bool) :
    deriv (fun t => zSpider k₁ l₁ t y₁ x₁ * zSpider k₂ l₂ (-t) y₂ x₂) θ =
      ∑ b₁ : Bool, ∑ b₂ : Bool,
        xSpider 0 2 Real.pi ![b₁, b₂] Fin.elim0 *
          zSpider k₁ (l₁ + 1) (θ + Real.pi / 2) (Fin.cons b₁ y₁) x₁ *
          zSpider k₂ (l₂ + 1) (-(θ + Real.pi / 2)) (Fin.cons b₂ y₂) x₂ := by
  set a₀ : ℂ := if (∀ i, y₁ i = false) ∧ (∀ j, x₁ j = false) then 1 else 0
  set a₁ : ℂ := if (∀ i, y₁ i = true) ∧ (∀ j, x₁ j = true) then 1 else 0
  set b₀ : ℂ := if (∀ i, y₂ i = false) ∧ (∀ j, x₂ j = false) then 1 else 0
  set b₁ : ℂ := if (∀ i, y₂ i = true) ∧ (∀ j, x₂ j = true) then 1 else 0
  have hfn : (fun t : ℝ => zSpider k₁ l₁ t y₁ x₁ * zSpider k₂ l₂ (-t) y₂ x₂) =
      fun t : ℝ => a₀ * b₀ + a₁ * b₁ +
        a₁ * b₀ * Complex.exp (Complex.I * (t : ℂ)) +
        a₀ * b₁ * Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) := by
    funext t
    simp only [zSpider_apply, a₀, a₁, b₀, b₁]
    have hmul : Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) =
        1 := by
      rw [← Complex.exp_add]
      have h0 : Complex.I * (t : ℂ) + Complex.I * ((-t : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    linear_combination (a₁ * b₁) * hmul
  rw [hfn]
  have hd : HasDerivAt
      (fun t : ℝ => a₀ * b₀ + a₁ * b₁ +
        a₁ * b₀ * Complex.exp (Complex.I * (t : ℂ)) +
        a₀ * b₁ * Complex.exp (Complex.I * ((-t : ℝ) : ℂ)))
      (Complex.I * a₁ * b₀ * Complex.exp (Complex.I * (θ : ℂ)) -
        Complex.I * a₀ * b₁ * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) θ := by
    have h1 := ((hasDerivAt_cexp_I_mul θ).const_mul (a₁ * b₀)).const_add (a₀ * b₀ + a₁ * b₁)
    have h2 := (hasDerivAt_cexp_neg_I_mul θ).const_mul (a₀ * b₁)
    convert h1.add h2 using 1
    ring
  rw [hd.deriv]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  simp only [Fintype.sum_bool, xSpider_apply, zSpider_apply, hpi, show (2 : ℕ) + 0 = 2 from rfl,
    h2, Fin.prod_univ_two, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, true_and, false_and, mul_one, mul_zero, add_zero, zero_add,
    cexp_I_add_pi_div_two, cexp_I_neg_add_pi_div_two]
  dsimp only [a₀, a₁, b₀, b₁]
  ring

/-- **Parameter-shift rule for a spider pair (`main.tex:229-246`)**:
`∂_θ (Z(θ) ⊗ Z(-θ)) = (1/2) (Z(θ + π/2) ⊗ Z(-(θ + π/2)) - Z(θ - π/2) ⊗ Z(-(θ - π/2)))`. -/
theorem zx_gradient_spider_pair_param_shift (k₁ l₁ k₂ l₂ : ℕ) (θ : ℝ)
    (y₁ : Fin l₁ → Bool) (x₁ : Fin k₁ → Bool)
    (y₂ : Fin l₂ → Bool) (x₂ : Fin k₂ → Bool) :
    deriv (fun t => zSpider k₁ l₁ t y₁ x₁ * zSpider k₂ l₂ (-t) y₂ x₂) θ =
      (1 / 2 : ℂ) *
        (zSpider k₁ l₁ (θ + Real.pi / 2) y₁ x₁ * zSpider k₂ l₂ (-(θ + Real.pi / 2)) y₂ x₂ -
          zSpider k₁ l₁ (θ - Real.pi / 2) y₁ x₁ * zSpider k₂ l₂ (-(θ - Real.pi / 2)) y₂ x₂) := by
  rw [zx_gradient_spider_pair]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hexp_neg_shift : Complex.exp (Complex.I * ((θ - Real.pi / 2 : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * ((θ + Real.pi / 2 : ℝ) : ℂ)) := by
    have h : Complex.I * ((θ + Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * ((θ - Real.pi / 2 : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ) := by push_cast; ring
    rw [h, Complex.exp_add, hpi]; ring
  have hexp_neg_shift' : Complex.exp (Complex.I * ((-(θ - Real.pi / 2) : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * ((-(θ + Real.pi / 2) : ℝ) : ℂ)) := by
    have h : Complex.I * ((-(θ - Real.pi / 2) : ℝ) : ℂ) =
        Complex.I * ((-(θ + Real.pi / 2) : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ) := by
      push_cast; ring
    rw [h, Complex.exp_add, hpi]; ring
  simp only [Fintype.sum_bool, xSpider_apply, zSpider_apply, hpi, show (2 : ℕ) + 0 = 2 from rfl,
    h2, Fin.prod_univ_two, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, true_and, false_and, mul_one, mul_zero, add_zero, zero_add,
    hexp_neg_shift, hexp_neg_shift']
  ring

/-- Non-parameter weight of a vertex assignment `b : G.base.Vertex → Bool` in `G.eval θ`
(boundary matching, unparameterized phases, and Hadamard edges). -/
noncomputable def ParamGraphLikeZX.baseWeight {nIn nOut m : ℕ}
    (G : ParamGraphLikeZX nIn nOut m) (y : Fin nOut → Bool) (x : Fin nIn → Bool)
    (b : G.base.Vertex → Bool) : ℂ :=
  if (∀ i : Fin nIn, b (G.base.boundary (Sum.inl i)) = x i) ∧
     (∀ o : Fin nOut, b (G.base.boundary (Sum.inr o)) = y o) then
    (∏ v ∈ Finset.univ.filter (fun v => ∀ k : Fin m, G.paramVertex k ≠ v),
        if b v then Complex.exp (Complex.I * (G.base.phase v : ℂ)) else 1) *
      (∏ e ∈ G.base.edgeSet, Gate.hadamardMatrix (b e.1) (b e.2))
  else 0

/-- Exact factorization of `G.eval θ` separating parameter phases `∏_k e^{i θ_k b(v_k)}` from the
parameter-independent weight `G.baseWeight`. -/
theorem ParamGraphLikeZX.eval_eq_sum_baseWeight {nIn nOut m : ℕ}
    (G : ParamGraphLikeZX nIn nOut m) (θ : Fin m → ℝ)
    (y : Fin nOut → Bool) (x : Fin nIn → Bool) :
    G.eval θ y x =
      ∑ b : G.base.Vertex → Bool,
        G.baseWeight y x b *
          ∏ k : Fin m,
            if b (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1 := by
  rw [ParamGraphLikeZX.eval_eq, GraphLikeZX.eval_apply]
  have hedge : (G.instantiate θ).edgeSet = G.base.edgeSet := G.instantiate_edgeSet θ
  change (∑ b : G.base.Vertex → Bool,
      if (∀ i : Fin nIn, b (G.base.boundary (Sum.inl i)) = x i) ∧
         (∀ o : Fin nOut, b (G.base.boundary (Sum.inr o)) = y o) then
        (∏ v : G.base.Vertex,
          if b v then Complex.exp (Complex.I * ((G.instantiate θ).phase v : ℂ)) else 1) *
        (∏ e ∈ (G.instantiate θ).edgeSet, Gate.hadamardMatrix (b e.1) (b e.2))
      else 0) = _
  rw [hedge]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold baseWeight
  split_ifs with hbd
  · have hsplit :
        (∏ v : G.base.Vertex,
            if b v then Complex.exp (Complex.I * ((G.instantiate θ).phase v : ℂ)) else 1) =
        (∏ v ∈ Finset.univ.filter (fun v => ∃ k : Fin m, G.paramVertex k = v),
            if b v then Complex.exp (Complex.I * ((G.instantiate θ).phase v : ℂ)) else 1) *
          (∏ v ∈ Finset.univ.filter (fun v => ∀ k : Fin m, G.paramVertex k ≠ v),
            if b v then Complex.exp (Complex.I * ((G.instantiate θ).phase v : ℂ)) else 1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun v => ∃ k : Fin m, G.paramVertex k = v)]
      congr 1
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    have hparam :
        (∏ v ∈ Finset.univ.filter (fun v => ∃ k : Fin m, G.paramVertex k = v),
            if b v then Complex.exp (Complex.I * ((G.instantiate θ).phase v : ℂ)) else 1) =
        ∏ k : Fin m,
          if b (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1 := by
      have himg : Finset.univ.filter (fun v => ∃ k : Fin m, G.paramVertex k = v) =
          Finset.univ.map G.paramVertex := by
        ext v; simp
      rw [himg, Finset.prod_map]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [G.instantiate_phase_param θ k]
    have hnonparam :
        (∏ v ∈ Finset.univ.filter (fun v => ∀ k : Fin m, G.paramVertex k ≠ v),
            if b v then Complex.exp (Complex.I * ((G.instantiate θ).phase v : ℂ)) else 1) =
        ∏ v ∈ Finset.univ.filter (fun v => ∀ k : Fin m, G.paramVertex k ≠ v),
            if b v then Complex.exp (Complex.I * (G.base.phase v : ℂ)) else 1 := by
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [G.instantiate_phase_nonparam θ (Finset.mem_filter.mp hv).2]
    rw [hsplit, hparam, hnonparam, mul_assoc, mul_comm (∏ k : Fin m, _)]
    rfl
  · simp

/-- Parameter-independent double-copy weight `W(b₁, b₂)` in `Tr(ρ G(θ)† H G(θ))`:
`costExpectation ρ H (c • G.eval θ) = ‖c‖² ∑_{b₁, b₂} W(b₁, b₂) ∏_k e^{i θ_k (b₁(v_k) - b₂(v_k))}`.
-/
noncomputable def ParamGraphLikeZX.doubleWeight {n m : ℕ}
    (G : ParamGraphLikeZX n n m) (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (b₁ b₂ : G.base.Vertex → Bool) : ℂ :=
  ∑ x₁ : Fin n → Bool, ∑ x₂ : Fin n → Bool, ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
    ρ x₁ x₂ * H y₂ y₁ * G.baseWeight y₁ x₁ b₁ * star (G.baseWeight y₂ x₂ b₂)

/-- Exact Fourier expansion of `costExpectation ρ H (c • G.eval θ)` over vertex assignments
`(b₁, b₂)` of the two copies `(G(θ), G(θ)†)`. -/
theorem ParamGraphLikeZX.costExpectation_eq_sum_doubleWeight {n m : ℕ}
    (G : ParamGraphLikeZX n n m) (c : ℂ) (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (θ : Fin m → ℝ) :
    costExpectation ρ H (c • G.eval θ) =
      (((‖c‖ ^ 2 : ℝ) : ℂ)) *
        ∑ b₁ : G.base.Vertex → Bool, ∑ b₂ : G.base.Vertex → Bool,
          G.doubleWeight ρ H b₁ b₂ *
            ∏ k : Fin m,
              (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
              (if b₂ (G.paramVertex k) then
                Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1) := by
  have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hstar_exp : ∀ (b : Bool) (t : ℝ),
      star (if b then Complex.exp (Complex.I * (t : ℂ)) else (1 : ℂ)) =
        if b then Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) else 1 := by
    intro b t
    cases b
    · simp
    · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_I]
  rw [costExpectation_eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, star_mul]
  have hlhs :
      (∑ x₁ : Fin n → Bool,
        ∑ y₁ : Fin n → Bool,
          (∑ y₂ : Fin n → Bool,
            (∑ x₂ : Fin n → Bool, ρ x₁ x₂ * (star (G.eval θ y₂ x₂) * star c)) * H y₂ y₁) *
          (c * G.eval θ y₁ x₁)) =
      ∑ x₁ : Fin n → Bool, ∑ x₂ : Fin n → Bool, ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
        (c * star c) * (ρ x₁ x₂ * H y₂ y₁ * G.eval θ y₁ x₁ * star (G.eval θ y₂ x₂)) := by
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    trans (∑ y₁ : Fin n → Bool, ∑ x₂ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
        (c * star c) * (ρ x₁ x₂ * H y₂ y₁ * G.eval θ y₁ x₁ * star (G.eval θ y₂ x₂)))
    · refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.sum_mul]
      trans (∑ y₂ : Fin n → Bool, ∑ x₂ : Fin n → Bool,
          (c * star c) * (ρ x₁ x₂ * H y₂ y₁ * G.eval θ y₁ x₁ * star (G.eval θ y₂ x₂)))
      · refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₂ _ => by ring
      · exact Finset.sum_comm
    · exact Finset.sum_comm
  rw [hlhs]
  have hprod_expand : ∀ x₁ x₂ y₁ y₂ : Fin n → Bool,
      (c * star c) * (ρ x₁ x₂ * H y₂ y₁ * G.eval θ y₁ x₁ * star (G.eval θ y₂ x₂)) =
        ∑ b₁ : G.base.Vertex → Bool, ∑ b₂ : G.base.Vertex → Bool,
          (c * star c) *
            (ρ x₁ x₂ * H y₂ y₁ * G.baseWeight y₁ x₁ b₁ * star (G.baseWeight y₂ x₂ b₂)) *
            ∏ k : Fin m,
              (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
              (if b₂ (G.paramVertex k) then
                Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1) := by
    intro x₁ x₂ y₁ y₂
    rw [G.eval_eq_sum_baseWeight θ y₁ x₁, G.eval_eq_sum_baseWeight θ y₂ x₂]
    simp only [star_sum, star_mul, star_prod, hstar_exp, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hprod_expand]
  have hcomm :
      ∀ (F : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) →
          (G.base.Vertex → Bool) → (G.base.Vertex → Bool) → ℂ),
      (∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, ∑ b₁, ∑ b₂, F x₁ x₂ y₁ y₂ b₁ b₂) =
        ∑ b₁, ∑ b₂, ∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, F x₁ x₂ y₁ y₂ b₁ b₂ := by
    intro F
    calc (∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, ∑ b₁, ∑ b₂, F x₁ x₂ y₁ y₂ b₁ b₂)
        = ∑ x₁, ∑ x₂, ∑ y₁, ∑ b₁, ∑ b₂, ∑ y₂, F x₁ x₂ y₁ y₂ b₁ b₂ := by
            refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
              Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
      _ = ∑ x₁, ∑ x₂, ∑ b₁, ∑ b₂, ∑ y₁, ∑ y₂, F x₁ x₂ y₁ y₂ b₁ b₂ := by
            refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
      _ = ∑ x₁, ∑ b₁, ∑ b₂, ∑ x₂, ∑ y₁, ∑ y₂, F x₁ x₂ y₁ y₂ b₁ b₂ := by
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
      _ = ∑ b₁, ∑ b₂, ∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, F x₁ x₂ y₁ y₂ b₁ b₂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
  rw [hcomm, ← hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  unfold doubleWeight
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
    Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by ring

/-- **Theorem 2 (Full parameterized graph-like ZX-diagram, `thm:zx-gradient`, `main.tex:216-246`)**:
for any `G : ParamGraphLikeZX n n m` with `U(θ) = c · [G(θ)]`, the derivative of `⟨H⟩` with respect
to `θ_j` is given by attaching `X_0^2(π)` with shifted phases `θ_j + π/2` and `-(θ_j + π/2)` at
vertex `G.paramVertex j`. -/
theorem zx_gradient_paramGraphLike {n m : ℕ}
    (G : ParamGraphLikeZX n n m) (c : ℂ) (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (j : Fin m) (θ : Fin m → ℝ) :
    deriv (fun t => costExpectation ρ H (c • G.eval (Function.update θ j t))) (θ j) =
      (((‖c‖ ^ 2 : ℝ) : ℂ)) *
        ∑ b₁ : G.base.Vertex → Bool, ∑ b₂ : G.base.Vertex → Bool,
          G.doubleWeight ρ H b₁ b₂ *
            (xSpider 0 2 Real.pi ![b₁ (G.paramVertex j), b₂ (G.paramVertex j)] Fin.elim0 *
              (if b₁ (G.paramVertex j) then
                Complex.exp (Complex.I * ((θ j + Real.pi / 2 : ℝ) : ℂ)) else 1) *
              (if b₂ (G.paramVertex j) then
                Complex.exp (Complex.I * ((-(θ j + Real.pi / 2) : ℝ) : ℂ)) else 1)) *
            ∏ k ∈ Finset.univ.erase j,
              (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
              (if b₂ (G.paramVertex k) then
                Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1) := by
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hfactor : ∀ (b₁ b₂ : G.base.Vertex → Bool) (t : ℝ),
      (∏ k : Fin m,
        (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * ((Function.update θ j t k : ℝ) : ℂ))
          else 1) *
        (if b₂ (G.paramVertex k) then
          Complex.exp (Complex.I * ((-(Function.update θ j t k) : ℝ) : ℂ)) else 1)) =
      ((if b₁ (G.paramVertex j) then Complex.exp (Complex.I * (t : ℂ)) else 1) *
       (if b₂ (G.paramVertex j) then Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) else 1)) *
      ∏ k ∈ Finset.univ.erase j,
        (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
        (if b₂ (G.paramVertex k) then Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1) := by
    intro b₁ b₂ t
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hfn : (fun t : ℝ => costExpectation ρ H (c • G.eval (Function.update θ j t))) =
      fun t : ℝ => (((‖c‖ ^ 2 : ℝ) : ℂ)) *
        ∑ b₁ : G.base.Vertex → Bool, ∑ b₂ : G.base.Vertex → Bool,
          G.doubleWeight ρ H b₁ b₂ *
            ((if b₁ (G.paramVertex j) then Complex.exp (Complex.I * (t : ℂ)) else 1) *
             (if b₂ (G.paramVertex j) then Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) else 1)) *
            ∏ k ∈ Finset.univ.erase j,
              (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
              (if b₂ (G.paramVertex k) then
                Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1) := by
    funext t
    rw [G.costExpectation_eq_sum_doubleWeight c ρ H (Function.update θ j t)]
    congr 1
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    rw [hfactor b₁ b₂ t, ← mul_assoc]
  rw [hfn]
  have hd_pair : ∀ a b : Bool,
      HasDerivAt
        (fun t : ℝ =>
          (if a then Complex.exp (Complex.I * (t : ℂ)) else 1) *
          (if b then Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) else 1))
        (xSpider 0 2 Real.pi ![a, b] Fin.elim0 *
          (if a then Complex.exp (Complex.I * ((θ j + Real.pi / 2 : ℝ) : ℂ)) else 1) *
          (if b then Complex.exp (Complex.I * ((-(θ j + Real.pi / 2) : ℝ) : ℂ)) else 1))
        (θ j) := by
    intro a b
    cases a <;> cases b <;>
      simp only [xSpider_apply, hpi, show (2 : ℕ) + 0 = 2 from rfl, h2,
        Fin.prod_univ_two, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Bool.false_eq_true, ↓reduceIte, mul_one, cexp_I_add_pi_div_two,
        cexp_I_neg_add_pi_div_two]
    · convert hasDerivAt_const (θ j) (1 : ℂ) using 1; ring
    · convert hasDerivAt_cexp_neg_I_mul (θ j) using 1
      · funext t; simp
      · ring
    · convert hasDerivAt_cexp_I_mul (θ j) using 1; ring
    · have hconst : (fun t : ℝ =>
          Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (Complex.I * ((-t : ℝ) : ℂ))) =
          fun _ => (1 : ℂ) := by
        funext t
        rw [← Complex.exp_add]
        have h0 : Complex.I * (t : ℂ) + Complex.I * ((-t : ℝ) : ℂ) = 0 := by push_cast; ring
        rw [h0, Complex.exp_zero]
      rw [hconst]
      convert hasDerivAt_const (θ j) (1 : ℂ) using 1; ring
  have htotal : HasDerivAt
      (fun t : ℝ => (((‖c‖ ^ 2 : ℝ) : ℂ)) *
        ∑ b₁ : G.base.Vertex → Bool, ∑ b₂ : G.base.Vertex → Bool,
          G.doubleWeight ρ H b₁ b₂ *
            ((if b₁ (G.paramVertex j) then Complex.exp (Complex.I * (t : ℂ)) else 1) *
             (if b₂ (G.paramVertex j) then Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) else 1)) *
            ∏ k ∈ Finset.univ.erase j,
              (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
              (if b₂ (G.paramVertex k) then
                Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1))
      ((((‖c‖ ^ 2 : ℝ) : ℂ)) *
        ∑ b₁ : G.base.Vertex → Bool, ∑ b₂ : G.base.Vertex → Bool,
          G.doubleWeight ρ H b₁ b₂ *
            (xSpider 0 2 Real.pi ![b₁ (G.paramVertex j), b₂ (G.paramVertex j)] Fin.elim0 *
              (if b₁ (G.paramVertex j) then
                Complex.exp (Complex.I * ((θ j + Real.pi / 2 : ℝ) : ℂ)) else 1) *
              (if b₂ (G.paramVertex j) then
                Complex.exp (Complex.I * ((-(θ j + Real.pi / 2) : ℝ) : ℂ)) else 1)) *
            ∏ k ∈ Finset.univ.erase j,
              (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
              (if b₂ (G.paramVertex k) then
                Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1))
      (θ j) := by
    apply HasDerivAt.const_mul
    refine HasDerivAt.fun_sum fun b₁ _ => HasDerivAt.fun_sum fun b₂ _ => ?_
    exact ((hd_pair (b₁ (G.paramVertex j)) (b₂ (G.paramVertex j))).const_mul _).mul_const _
  exact htotal.deriv

/-- **Parameter-shift rule for `ParamGraphLikeZX` (`main.tex:229-246`)**:
`∂⟨H⟩ / ∂θ_j = (1/2) (⟨H⟩_{θ_j + π/2} - ⟨H⟩_{θ_j - π/2})`. -/
theorem paramGraphLike_parameter_shift_rule {n m : ℕ}
    (G : ParamGraphLikeZX n n m) (c : ℂ) (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (j : Fin m) (θ : Fin m → ℝ) :
    deriv (fun t => costExpectation ρ H (c • G.eval (Function.update θ j t))) (θ j) =
      (1 / 2 : ℂ) *
        (costExpectation ρ H (c • G.eval (Function.update θ j (θ j + Real.pi / 2))) -
          costExpectation ρ H (c • G.eval (Function.update θ j (θ j - Real.pi / 2)))) := by
  rw [zx_gradient_paramGraphLike, G.costExpectation_eq_sum_doubleWeight,
    G.costExpectation_eq_sum_doubleWeight]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hexp_shift1 : Complex.exp (Complex.I * ((θ j - Real.pi / 2 : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * ((θ j + Real.pi / 2 : ℝ) : ℂ)) := by
    have h : Complex.I * ((θ j + Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * ((θ j - Real.pi / 2 : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ) := by push_cast; ring
    rw [h, Complex.exp_add, hpi]; ring
  have hexp_shift2 : Complex.exp (Complex.I * ((-(θ j - Real.pi / 2) : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * ((-(θ j + Real.pi / 2) : ℝ) : ℂ)) := by
    have h : Complex.I * ((-(θ j - Real.pi / 2) : ℝ) : ℂ) =
        Complex.I * ((-(θ j + Real.pi / 2) : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ) := by
      push_cast; ring
    rw [h, Complex.exp_add, hpi]; ring
  have hfactor : ∀ (b₁ b₂ : G.base.Vertex → Bool) (t : ℝ),
      (∏ k : Fin m,
        (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * ((Function.update θ j t k : ℝ) : ℂ))
          else 1) *
        (if b₂ (G.paramVertex k) then
          Complex.exp (Complex.I * ((-(Function.update θ j t k) : ℝ) : ℂ)) else 1)) =
      ((if b₁ (G.paramVertex j) then Complex.exp (Complex.I * (t : ℂ)) else 1) *
       (if b₂ (G.paramVertex j) then Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) else 1)) *
      ∏ k ∈ Finset.univ.erase j,
        (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
        (if b₂ (G.paramVertex k) then Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1) := by
    intro b₁ b₂ t
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp_rw [hfactor]
  rw [← mul_sub, mul_left_comm]
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  have hpt :
      xSpider 0 2 Real.pi ![b₁ (G.paramVertex j), b₂ (G.paramVertex j)] Fin.elim0 *
        (if b₁ (G.paramVertex j) then
          Complex.exp (Complex.I * ((θ j + Real.pi / 2 : ℝ) : ℂ)) else 1) *
        (if b₂ (G.paramVertex j) then
          Complex.exp (Complex.I * ((-(θ j + Real.pi / 2) : ℝ) : ℂ)) else 1) =
      (1 / 2 : ℂ) *
        ((if b₁ (G.paramVertex j) then
            Complex.exp (Complex.I * ((θ j + Real.pi / 2 : ℝ) : ℂ)) else 1) *
          (if b₂ (G.paramVertex j) then
            Complex.exp (Complex.I * ((-(θ j + Real.pi / 2) : ℝ) : ℂ)) else 1) -
          (if b₁ (G.paramVertex j) then
            Complex.exp (Complex.I * ((θ j - Real.pi / 2 : ℝ) : ℂ)) else 1) *
          (if b₂ (G.paramVertex j) then
            Complex.exp (Complex.I * ((-(θ j - Real.pi / 2) : ℝ) : ℂ)) else 1)) := by
    cases b₁ (G.paramVertex j) <;> cases b₂ (G.paramVertex j) <;>
      simp only [xSpider_apply, hpi, show (2 : ℕ) + 0 = 2 from rfl, h2,
        Fin.prod_univ_two, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Bool.false_eq_true, ↓reduceIte, mul_one, hexp_shift1, hexp_shift2] <;>
      ring
  rw [hpt]
  ring

/-! ### Trigonometric structure & parameter-shift rule for general `PQC`s -/

private theorem pqc_unitary_eq_of_count_zero {n m : ℕ} (C : PQC n m) (j : Fin m)
    (h0 : C.paramCount j = 0) (θ : Fin m → ℝ) (t : ℝ) :
    C.unitary (Function.update θ j t) = C.unitary θ := by
  induction C with
  | nil => simp [PQC.unitary_nil]
  | cons g gs ih =>
    rw [PQC.paramCount_cons] at h0
    have hgn : g.param? ≠ some j := by
      intro heq; simp [heq] at h0
    have hgs0 : PQC.paramCount gs j = 0 := by
      simpa [hgn] using h0
    rw [PQC.unitary_cons, PQC.unitary_cons, ih hgs0]
    congr 1
    cases g with
    | rotX q p =>
      have hp : p ≠ j := fun h => hgn (by simp [h])
      simp [Function.update_of_ne hp]
    | rotZ q p =>
      have hp : p ≠ j := fun h => hgn (by simp [h])
      simp [Function.update_of_ne hp]
    | hadamard q => simp
    | cnot a b h => simp
    | fixedRotZ q φ => simp

private theorem pqc_split_of_count_one {n m : ℕ} (C : PQC n m) (j : Fin m)
    (h1 : C.paramCount j = 1) :
    ∃ (C₁ C₂ : PQC n m) (g : ParameterizedGate n m),
      C = C₁ ++ g :: C₂ ∧ C₁.paramCount j = 0 ∧ C₂.paramCount j = 0 ∧ g.param? = some j := by
  induction C with
  | nil => rw [PQC.paramCount_nil] at h1; exact absurd h1 (by decide)
  | cons g gs ih =>
    rw [PQC.paramCount_cons] at h1
    by_cases hg : g.param? = some j
    · have hgs : PQC.paramCount gs j = 0 := by
        simpa [hg] using h1
      exact ⟨[], gs, g, rfl, PQC.paramCount_nil j, hgs, hg⟩
    · have hgs : PQC.paramCount gs j = 1 := by
        simpa [hg] using h1
      rcases ih hgs with ⟨C₁, C₂, g₀, rfl, hC₁, hC₂, hg₀⟩
      refine ⟨g :: C₁, C₂, g₀, rfl, ?_, hC₂, hg₀⟩
      rw [PQC.paramCount_cons]; simp [hg, hC₁]

private theorem place_single_rotX_eq_genUnitary {n : ℕ} (q : Fin n) (t : ℝ) :
    (place (singleWire q) (gateRotX t) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      genUnitary (place (singleWire q) ⟨pauliX.submatrix (Equiv.funUnique (Fin 1) Bool)
        (Equiv.funUnique (Fin 1) Bool),
        Matrix.submatrix_equiv_mem_unitary.mpr
          (by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
            pauliX_isHermitian.eq, pauliX_mul_self])⟩ : Matrix _ _ ℂ) t := by
  ext y x
  rw [genUnitary_eq, place_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, place_apply, smul_eq_mul, smul_eq_mul, gateRotX_apply, rotX_apply]
  simp only [Matrix.submatrix_apply, Equiv.funUnique_apply, pauliX_apply, Function.comp_apply,
    singleWire_apply]
  have hcond : (∀ j : Fin n, (¬∃ _ : Fin 1, q = j) → y j = x j) ↔
      ∀ j : Fin n, j ≠ q → y j = x j := by
    constructor
    · intro h j hj; exact h j (fun ⟨_, hqj⟩ => hj hqj.symm)
    · intro h j hj; exact h j (fun hqj => hj ⟨0, hqj.symm⟩)
  rw [if_congr hcond rfl rfl, if_congr hcond rfl rfl]
  by_cases hrest : ∀ j : Fin n, j ≠ q → y j = x j
  · simp only [iff_true_intro hrest, ↓reduceIte]
    have heq : y = x ↔ y q = x q := by
      constructor
      · intro h; exact congrFun h q
      · intro hq; funext j; by_cases hj : j = q
        · subst hj; exact hq
        · exact hrest j hj
    rw [if_congr heq rfl rfl]
    cases y q <;> cases x q <;> simp
  · have hne : y ≠ x := fun h => hrest (fun j _ => congrFun h j)
    simp only [iff_false_intro hrest, hne, ↓reduceIte]
    ring

private theorem place_single_rotZ_eq_genUnitary {n : ℕ} (q : Fin n) (t : ℝ) :
    (place (singleWire q) (gateRotZ t) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      genUnitary (place (singleWire q) ⟨pauliZ.submatrix (Equiv.funUnique (Fin 1) Bool)
        (Equiv.funUnique (Fin 1) Bool),
        Matrix.submatrix_equiv_mem_unitary.mpr
          (by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
            pauliZ_isHermitian.eq, pauliZ_mul_self])⟩ : Matrix _ _ ℂ) t := by
  ext y x
  rw [genUnitary_eq, place_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, place_apply, smul_eq_mul, smul_eq_mul, gateRotZ_apply, rotZ_apply]
  simp only [Matrix.submatrix_apply, Equiv.funUnique_apply, pauliZ_apply, Function.comp_apply,
    singleWire_apply]
  have hcond : (∀ j : Fin n, (¬∃ _ : Fin 1, q = j) → y j = x j) ↔
      ∀ j : Fin n, j ≠ q → y j = x j := by
    constructor
    · intro h j hj; exact h j (fun ⟨_, hqj⟩ => hj hqj.symm)
    · intro h j hj; exact h j (fun hqj => hj ⟨0, hqj.symm⟩)
  rw [if_congr hcond rfl rfl, if_congr hcond rfl rfl]
  by_cases hrest : ∀ j : Fin n, j ≠ q → y j = x j
  · simp only [iff_true_intro hrest, ↓reduceIte]
    have heq : y = x ↔ y q = x q := by
      constructor
      · intro h; exact congrFun h q
      · intro hq; funext j; by_cases hj : j = q
        · subst hj; exact hq
        · exact hrest j hj
    rw [if_congr heq rfl rfl]
    cases hy : y q <;> cases hx : x q <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, mul_one, mul_zero, mul_neg, sub_zero, sub_neg_eq_add]
    · have h1 : -Complex.I * ((t / 2 : ℝ) : ℂ) = ((-(t / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    · have h1 : Complex.I * ((t / 2 : ℝ) : ℂ) = ((t / 2 : ℝ) : ℂ) * Complex.I := by ring
      rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
  · have hne : y ≠ x := fun h => hrest (fun j _ => congrFun h j)
    simp only [iff_false_intro hrest, hne, ↓reduceIte]
    ring

private theorem costExpectation_genUnitary_trig {n : ℕ}
    (ρ H Hj V W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hHj_herm : Hj.IsHermitian) :
    ∃ a b c : ℂ, ∀ t : ℝ,
      costExpectation ρ H (V * genUnitary Hj t * W) =
        a + b * ((Real.cos t : ℝ) : ℂ) + c * ((Real.sin t : ℝ) : ℂ) := by
  set R := W * ρ * Wᴴ
  set K := Vᴴ * H * V
  refine ⟨((R * K).trace + (Hj * R * Hj * K).trace) / 2,
    ((R * K).trace - (Hj * R * Hj * K).trace) / 2,
    (Complex.I / 2) * ((R * Hj - Hj * R) * K).trace, fun t => ?_⟩
  have hcyc : costExpectation ρ H (V * genUnitary Hj t * W) =
      (genUnitary Hj t * R * (genUnitary Hj t)ᴴ * K).trace := by
    rw [costExpectation_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    set U := genUnitary Hj t
    calc (ρ * (Wᴴ * (Uᴴ * Vᴴ)) * H * (V * U * W)).trace
        = ((V * U * W) * (ρ * (Wᴴ * (Uᴴ * Vᴴ)) * H)).trace := Matrix.trace_mul_comm _ _
      _ = (V * (U * R * Uᴴ * Vᴴ * H)).trace := by simp only [R, Matrix.mul_assoc]
      _ = ((U * R * Uᴴ * Vᴴ * H) * V).trace := Matrix.trace_mul_comm _ _
      _ = (U * R * Uᴴ * K).trace := by simp only [K, Matrix.mul_assoc]
  rw [hcyc, conjTranspose_genUnitary hHj_herm, genUnitary_eq, genUnitary_eq]
  have hcos : Real.cos (-t / 2) = Real.cos (t / 2) := by rw [neg_div, Real.cos_neg]
  have hsin : Real.sin (-t / 2) = -Real.sin (t / 2) := by rw [neg_div, Real.sin_neg]
  rw [hcos, hsin, Complex.ofReal_neg, mul_neg, neg_smul, sub_neg_eq_add]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hmul :
      (((Real.cos (t / 2) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) -
          (Complex.I * ((Real.sin (t / 2) : ℝ) : ℂ)) • Hj) * R *
        (((Real.cos (t / 2) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) +
          (Complex.I * ((Real.sin (t / 2) : ℝ) : ℂ)) • Hj) =
      (((Real.cos (t / 2) : ℝ) : ℂ) ^ 2) • R +
        (Complex.I * ((Real.cos (t / 2) : ℝ) : ℂ) * ((Real.sin (t / 2) : ℝ) : ℂ)) •
          (R * Hj - Hj * R) -
        (Complex.I * Complex.I * ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2) • (Hj * R * Hj) := by
    ext y x
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmul, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hcos2 : ((Real.cos t : ℝ) : ℂ) =
      2 * ((Real.cos (t / 2) : ℝ) : ℂ) ^ 2 - 1 := by
    have h := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    exact_mod_cast h
  have hsin2 : ((Real.sin t : ℝ) : ℂ) =
      2 * ((Real.sin (t / 2) : ℝ) : ℂ) * ((Real.cos (t / 2) : ℝ) : ℂ) := by
    have h := Real.sin_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    exact_mod_cast h
  have hpyth : ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2 + ((Real.cos (t / 2) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (t / 2)
  rw [hcos2, hsin2]
  linear_combination
    -(((Real.sin (t / 2) : ℝ) : ℂ) ^ 2 * (Hj * R * Hj * K).trace) * hI +
    ((Hj * R * Hj * K).trace) * hpyth

private theorem place_single_isHermitian {n : ℕ} (q : Fin n) (M : Matrix Bool Bool ℂ)
    (hMh : M.IsHermitian) (hMu : M ∈ Matrix.unitaryGroup Bool ℂ) :
    (place (singleWire q) ⟨M.submatrix (Equiv.funUnique (Fin 1) Bool)
      (Equiv.funUnique (Fin 1) Bool), Matrix.submatrix_equiv_mem_unitary.mpr hMu⟩ :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ).IsHermitian := by
  ext y x
  rw [Matrix.conjTranspose_apply, place_apply, place_apply]
  have hsym : (∀ j : Fin n, (¬∃ i : Fin 1, singleWire q i = j) → x j = y j) ↔
      (∀ j : Fin n, (¬∃ i : Fin 1, singleWire q i = j) → y j = x j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  rw [if_congr hsym rfl rfl]
  split_ifs
  · simp only [Matrix.submatrix_apply, Equiv.funUnique_apply, Function.comp_apply, singleWire_apply]
    have := congr_fun (congr_fun hMh.eq (y q)) (x q)
    simpa [Matrix.conjTranspose_apply] using this
  · simp

/-- Any `PQC` with `DistinctParams` has a first-order trigonometric dependence
`t ↦ a + b cos t + c sin t` in each parameter `θ_j`. -/
theorem pqc_realCostExpectation_trig {n m : ℕ} (C : PQC n m) (hdist : C.DistinctParams)
    (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (j : Fin m) (θ : Fin m → ℝ) :
    ∃ a b c : ℝ, ∀ t : ℝ,
      realCostExpectation ρ H (C.unitary (Function.update θ j t) : Matrix _ _ ℂ) =
        a + b * Real.cos t + c * Real.sin t := by
  have hle := PQC.distinctParams_apply hdist j
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · refine ⟨realCostExpectation ρ H (C.unitary θ : Matrix _ _ ℂ), 0, 0, fun t => ?_⟩
    rw [pqc_unitary_eq_of_count_zero C j h0 θ t]
    ring
  · rcases pqc_split_of_count_one C j h1 with ⟨C₁, C₂, g, rfl, hC₁, hC₂, hg⟩
    have hsplit : ∀ t : ℝ,
        ((C₁ ++ g :: C₂).unitary (Function.update θ j t) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
          (C₂.unitary θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            ((g.toPlacedGate (Function.update θ j t)).matrix :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            (C₁.unitary θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      intro t
      rw [PQC.unitary_append, PQC.unitary_cons,
        pqc_unitary_eq_of_count_zero C₁ j hC₁ θ t,
        pqc_unitary_eq_of_count_zero C₂ j hC₂ θ t]
      rfl
    cases g with
    | rotX q p =>
      have hp : p = j := Option.some.inj (by simpa using hg)
      subst hp
      have hXu : pauliX ∈ Matrix.unitaryGroup Bool ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          pauliX_isHermitian.eq, pauliX_mul_self]
      rcases costExpectation_genUnitary_trig ρ H _
        (C₂.unitary θ : Matrix _ _ ℂ) (C₁.unitary θ : Matrix _ _ ℂ)
        (place_single_isHermitian q pauliX pauliX_isHermitian hXu) with ⟨a, b, c, htrig⟩
      refine ⟨a.re, b.re, c.re, fun t => ?_⟩
      rw [realCostExpectation_eq, hsplit t]
      have hgmat : ((ParameterizedGate.rotX q p).toPlacedGate (Function.update θ p t)).matrix =
          place (singleWire q) (gateRotX t) := by
        rw [ParameterizedGate.toPlacedGate_rotX, Function.update_self]; rfl
      rw [hgmat, place_single_rotX_eq_genUnitary, htrig t]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    | rotZ q p =>
      have hp : p = j := Option.some.inj (by simpa using hg)
      subst hp
      have hZu : pauliZ ∈ Matrix.unitaryGroup Bool ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          pauliZ_isHermitian.eq, pauliZ_mul_self]
      rcases costExpectation_genUnitary_trig ρ H _
        (C₂.unitary θ : Matrix _ _ ℂ) (C₁.unitary θ : Matrix _ _ ℂ)
        (place_single_isHermitian q pauliZ pauliZ_isHermitian hZu) with ⟨a, b, c, htrig⟩
      refine ⟨a.re, b.re, c.re, fun t => ?_⟩
      rw [realCostExpectation_eq, hsplit t]
      have hgmat : ((ParameterizedGate.rotZ q p).toPlacedGate (Function.update θ p t)).matrix =
          place (singleWire q) (gateRotZ t) := by
        rw [ParameterizedGate.toPlacedGate_rotZ, Function.update_self]; rfl
      rw [hgmat, place_single_rotZ_eq_genUnitary, htrig t]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    | hadamard _ => simp at hg
    | cnot _ _ _ => simp at hg
    | fixedRotZ _ _ => simp at hg

/-- **Parameter-shift rule for any `PQC` with `DistinctParams` (`main.tex:229-246`)**:
`∂⟨H⟩ / ∂θ_j = (1/2) (⟨H⟩_{θ_j + π/2} - ⟨H⟩_{θ_j - π/2})`. -/
theorem pqc_parameter_shift_rule {n m : ℕ} (C : PQC n m) (hdist : C.DistinctParams)
    (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (j : Fin m) (θ : Fin m → ℝ) :
    partialDeriv (fun φ => realCostExpectation ρ H (C.unitary φ : Matrix _ _ ℂ)) j θ =
      (1 / 2) *
        (realCostExpectation ρ H
            (C.unitary (Function.update θ j (θ j + Real.pi / 2)) : Matrix _ _ ℂ) -
          realCostExpectation ρ H
            (C.unitary (Function.update θ j (θ j - Real.pi / 2)) : Matrix _ _ ℂ)) := by
  rcases pqc_realCostExpectation_trig C hdist ρ H j θ with ⟨a, b, c, htrig⟩
  rw [partialDeriv_eq]
  have hfn : (fun t => realCostExpectation ρ H (C.unitary (Function.update θ j t) : Matrix _ _ ℂ)) =
      fun t => a + b * Real.cos t + c * Real.sin t := funext htrig
  rw [hfn, htrig (θ j + Real.pi / 2), htrig (θ j - Real.pi / 2)]
  have hd : HasDerivAt (fun t => a + b * Real.cos t + c * Real.sin t)
      (-b * Real.sin (θ j) + c * Real.cos (θ j)) (θ j) := by
    have h1 := ((Real.hasDerivAt_cos (θ j)).const_mul b).const_add a
    have h2 := (Real.hasDerivAt_sin (θ j)).const_mul c
    convert h1.add h2 using 1
    ring
  rw [hd.deriv, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two]
  ring

/-! ### Lemma 1, Theorem 3, and Corollary 1: Zero expectation of gradients (`main.tex:278-308`) -/

/-- **Lemma 1 (`thm:integration-1`, `main.tex:278`, Appendix C)**:
`(2π)⁻¹ ∫_{-π}^{π} Z_{k₁}^{l₁}(α) ⊗ Z_{k₂}^{l₂}(-α) dα = |0⋯0⟩⟨0⋯0| + |1⋯1⟩⟨1⋯1|`
(the fused zero-phase spider `Z_{k₁+k₂}^{l₁+l₂}(0)`). -/
theorem zx_integration_one (k₁ l₁ k₂ l₂ : ℕ)
    (y₁ : Fin l₁ → Bool) (x₁ : Fin k₁ → Bool)
    (y₂ : Fin l₂ → Bool) (x₂ : Fin k₂ → Bool) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ α in (-Real.pi)..Real.pi, zSpider k₁ l₁ α y₁ x₁ * zSpider k₂ l₂ (-α) y₂ x₂) =
      (if ((∀ i, y₁ i = false) ∧ (∀ j, x₁ j = false)) ∧
          ((∀ i, y₂ i = false) ∧ (∀ j, x₂ j = false)) then 1 else 0) +
      (if ((∀ i, y₁ i = true) ∧ (∀ j, x₁ j = true)) ∧
          ((∀ i, y₂ i = true) ∧ (∀ j, x₂ j = true)) then 1 else 0) := by
  set a₀ : ℂ := if (∀ i, y₁ i = false) ∧ (∀ j, x₁ j = false) then 1 else 0
  set a₁ : ℂ := if (∀ i, y₁ i = true) ∧ (∀ j, x₁ j = true) then 1 else 0
  set b₀ : ℂ := if (∀ i, y₂ i = false) ∧ (∀ j, x₂ j = false) then 1 else 0
  set b₁ : ℂ := if (∀ i, y₂ i = true) ∧ (∀ j, x₂ j = true) then 1 else 0
  have hfn : (fun α : ℝ => zSpider k₁ l₁ α y₁ x₁ * zSpider k₂ l₂ (-α) y₂ x₂) =
      fun α : ℝ => (a₀ * b₀ + a₁ * b₁) +
        a₁ * b₀ * Complex.exp (((1 : ℤ) : ℂ) * Complex.I * (α : ℂ)) +
        a₀ * b₁ * Complex.exp (((-1 : ℤ) : ℂ) * Complex.I * (α : ℂ)) := by
    funext α
    simp only [zSpider_apply, a₀, a₁, b₀, b₁, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
    have hmul : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) =
        1 := by
      rw [← Complex.exp_add]
      have h0 : Complex.I * (α : ℂ) + Complex.I * ((-α : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    have hneg : Complex.I * ((-α : ℝ) : ℂ) = -(Complex.I * (α : ℂ)) := by push_cast; ring
    rw [hneg] at hmul ⊢
    linear_combination (a₁ * b₁) * hmul
  rw [hfn]
  have hint_c : IntervalIntegrable (fun _ : ℝ => a₀ * b₀ + a₁ * b₁) MeasureTheory.volume
      (-Real.pi) Real.pi := intervalIntegrable_const
  have hint1 : IntervalIntegrable
      (fun α : ℝ => a₁ * b₀ * Complex.exp ((1 : ℤ) * Complex.I * (α : ℂ))) MeasureTheory.volume
      (-Real.pi) Real.pi :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun α : ℝ => a₀ * b₁ * Complex.exp ((-1 : ℤ) * Complex.I * (α : ℂ))) MeasureTheory.volume
      (-Real.pi) Real.pi :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hint_c.add hint1) hint2,
    intervalIntegral.integral_add hint_c hint1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, Complex.real_smul]
  have h0 := integral_exp_int_mul_I 1
  have h1 := integral_exp_int_mul_I (-1)
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hi1 : ∫ α in (-Real.pi)..Real.pi, Complex.exp ((1 : ℤ) * Complex.I * (α : ℂ)) = 0 := by
    simp only [one_ne_zero, ↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hpi)
  have hi2 : ∫ α in (-Real.pi)..Real.pi, Complex.exp ((-1 : ℤ) * Complex.I * (α : ℂ)) = 0 := by
    simp only [neg_eq_zero, one_ne_zero, ↓reduceIte] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hpi)
  rw [hi1, hi2, mul_zero, mul_zero, add_zero, add_zero]
  have hsub : ((Real.pi - -Real.pi : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  dsimp only [a₀, a₁, b₀, b₁]
  have hmul_ite : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
    intro P Q _ _
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  rw [hmul_ite, hmul_ite]

/-- **Theorem 3 (ZX-diagram form, `main.tex:293`)**:
`(2π)⁻¹ ∫_{-π}^{π} (∂⟨H⟩ / ∂θ_j) dθ_j = 0`. -/
theorem integral_partialDeriv_paramGraphLike_eq_zero {n m : ℕ}
    (G : ParamGraphLikeZX n n m) (c : ℂ) (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (j : Fin m) (θ : Fin m → ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t in (-Real.pi)..Real.pi,
        deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) t) = 0 := by
  have h1 : ∀ t : ℝ,
      deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) t =
        deriv (fun s => costExpectation ρ H
          (c • G.eval (Function.update (Function.update θ j t) j s)))
          (Function.update θ j t j) := by
    intro t
    simp only [Function.update_idem, Function.update_self]
  simp_rw [h1, zx_gradient_paramGraphLike, Function.update_self]
  have hupd_erase : ∀ (t : ℝ) (b₁ b₂ : G.base.Vertex → Bool),
      (∏ k ∈ Finset.univ.erase j,
        (if b₁ (G.paramVertex k) then
            Complex.exp (Complex.I * ((Function.update θ j t k : ℝ) : ℂ)) else 1) *
        (if b₂ (G.paramVertex k) then
            Complex.exp (Complex.I * ((-(Function.update θ j t k) : ℝ) : ℂ)) else 1)) =
      ∏ k ∈ Finset.univ.erase j,
        (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
        (if b₂ (G.paramVertex k) then
          Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1) := by
    intro t b₁ b₂
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp_rw [hupd_erase]
  rw [intervalIntegral.integral_const_mul]
  have hcont : ∀ b₁ b₂ : G.base.Vertex → Bool,
      IntervalIntegrable (fun t : ℝ =>
        G.doubleWeight ρ H b₁ b₂ *
          (xSpider 0 2 Real.pi ![b₁ (G.paramVertex j), b₂ (G.paramVertex j)] Fin.elim0 *
            (if b₁ (G.paramVertex j) then
              Complex.exp (Complex.I * ((t + Real.pi / 2 : ℝ) : ℂ)) else 1) *
            (if b₂ (G.paramVertex j) then
              Complex.exp (Complex.I * ((-(t + Real.pi / 2) : ℝ) : ℂ)) else 1)) *
          ∏ k ∈ Finset.univ.erase j,
            (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
            (if b₂ (G.paramVertex k) then
              Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1))
        MeasureTheory.volume (-Real.pi) Real.pi := by
    intro b₁ b₂
    refine (Continuous.intervalIntegrable ?_ _ _)
    refine (continuous_const.mul ?_).mul continuous_const
    refine (continuous_const.mul ?_).mul ?_
    · cases b₁ (G.paramVertex j)
      · exact continuous_const
      · exact Complex.continuous_exp.comp
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.add continuous_const)))
    · cases b₂ (G.paramVertex j)
      · exact continuous_const
      · exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_id.add continuous_const).neg)))
  have hcont_sum : ∀ b₁ : G.base.Vertex → Bool,
      IntervalIntegrable (fun t : ℝ => ∑ b₂ : G.base.Vertex → Bool,
        G.doubleWeight ρ H b₁ b₂ *
          (xSpider 0 2 Real.pi ![b₁ (G.paramVertex j), b₂ (G.paramVertex j)] Fin.elim0 *
            (if b₁ (G.paramVertex j) then
              Complex.exp (Complex.I * ((t + Real.pi / 2 : ℝ) : ℂ)) else 1) *
            (if b₂ (G.paramVertex j) then
              Complex.exp (Complex.I * ((-(t + Real.pi / 2) : ℝ) : ℂ)) else 1)) *
          ∏ k ∈ Finset.univ.erase j,
            (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
            (if b₂ (G.paramVertex k) then
              Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1))
        MeasureTheory.volume (-Real.pi) Real.pi := by
    intro b₁
    refine (Continuous.intervalIntegrable (continuous_finsetSum _ fun b₂ _ => ?_) _ _)
    refine (continuous_const.mul ?_).mul continuous_const
    refine (continuous_const.mul ?_).mul ?_
    · cases b₁ (G.paramVertex j)
      · exact continuous_const
      · exact Complex.continuous_exp.comp
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.add continuous_const)))
    · cases b₂ (G.paramVertex j)
      · exact continuous_const
      · exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_id.add continuous_const).neg)))
  rw [intervalIntegral_finset_sum fun b₁ _ => hcont_sum b₁]
  have hzero : ∀ b₁ : G.base.Vertex → Bool,
      (∫ t in (-Real.pi)..Real.pi, ∑ b₂ : G.base.Vertex → Bool,
        G.doubleWeight ρ H b₁ b₂ *
          (xSpider 0 2 Real.pi ![b₁ (G.paramVertex j), b₂ (G.paramVertex j)] Fin.elim0 *
            (if b₁ (G.paramVertex j) then
              Complex.exp (Complex.I * ((t + Real.pi / 2 : ℝ) : ℂ)) else 1) *
            (if b₂ (G.paramVertex j) then
              Complex.exp (Complex.I * ((-(t + Real.pi / 2) : ℝ) : ℂ)) else 1)) *
          ∏ k ∈ Finset.univ.erase j,
            (if b₁ (G.paramVertex k) then Complex.exp (Complex.I * (θ k : ℂ)) else 1) *
            (if b₂ (G.paramVertex k) then
              Complex.exp (Complex.I * ((-(θ k) : ℝ) : ℂ)) else 1)) = 0 := by
    intro b₁
    rw [intervalIntegral_finset_sum fun b₂ _ => hcont b₁ b₂]
    refine Finset.sum_eq_zero fun b₂ _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
      rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    have hint_p : ∫ t in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((t + Real.pi / 2 : ℝ) : ℂ)) = 0 := by
      have hsep : (fun t : ℝ => Complex.exp (Complex.I * ((t + Real.pi / 2 : ℝ) : ℂ))) =
          fun t : ℝ => Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
            Complex.exp ((1 : ℤ) * Complex.I * (t : ℂ)) := by
        funext t; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsep, intervalIntegral.integral_const_mul]
      have h0 := integral_exp_int_mul_I 1
      simp only [one_ne_zero, ↓reduceIte] at h0
      rw [(mul_eq_zero.mp h0).resolve_left (inv_ne_zero hpi_ne), mul_zero]
    have hint_m : ∫ t in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((-(t + Real.pi / 2) : ℝ) : ℂ)) = 0 := by
      have hsep : (fun t : ℝ => Complex.exp (Complex.I * ((-(t + Real.pi / 2) : ℝ) : ℂ))) =
          fun t : ℝ => Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) *
            Complex.exp ((-1 : ℤ) * Complex.I * (t : ℂ)) := by
        funext t; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsep, intervalIntegral.integral_const_mul]
      have h0 := integral_exp_int_mul_I (-1)
      simp only [neg_eq_zero, one_ne_zero, ↓reduceIte] at h0
      rw [(mul_eq_zero.mp h0).resolve_left (inv_ne_zero hpi_ne), mul_zero]
    cases hb₁ : b₁ (G.paramVertex j) <;> cases hb₂ : b₂ (G.paramVertex j) <;>
      simp only [xSpider_apply, hpi, show (2 : ℕ) + 0 = 2 from rfl, h2,
        Fin.prod_univ_two, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Bool.false_eq_true, ↓reduceIte, mul_one]
    · simp only [show (1 / 2 : ℂ) * (1 + -1) = 0 by ring, intervalIntegral.integral_zero,
        mul_zero, zero_mul]
    · simp only [show (1 / 2 : ℂ) * (1 + -1 * -1) = 1 by ring, one_mul, hint_m, mul_zero,
        zero_mul]
    · simp only [show (1 / 2 : ℂ) * (1 + -1 * -1) = 1 by ring, one_mul, hint_p, mul_zero,
        zero_mul]
    · simp only [show (1 / 2 : ℂ) * (1 + -1 * (-1 * -1)) = 0 by ring, zero_mul,
        intervalIntegral.integral_zero, mul_zero]
  rw [Finset.sum_eq_zero fun b₁ _ => hzero b₁, mul_zero, mul_zero]

/-- **Theorem 3 (PQC form, `main.tex:293`)**:
under `C.DistinctParams`, `(2π)⁻¹ ∫_{-π}^{π} (∂⟨H⟩ / ∂θ_j) dθ_j = 0`. -/
theorem integral_partialDeriv_pqc_eq_zero {n m : ℕ} (C : PQC n m) (hdist : C.DistinctParams)
    (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (j : Fin m) (θ : Fin m → ℝ) :
    (2 * Real.pi)⁻¹ *
      ∫ t in (-Real.pi)..Real.pi,
        partialDeriv (fun φ => realCostExpectation ρ H (C.unitary φ : Matrix _ _ ℂ)) j
          (Function.update θ j t) = 0 := by
  rcases pqc_realCostExpectation_trig C hdist ρ H j θ with ⟨a, b, c, htrig⟩
  have hd : ∀ t : ℝ,
      partialDeriv (fun φ => realCostExpectation ρ H (C.unitary φ : Matrix _ _ ℂ)) j
        (Function.update θ j t) = -b * Real.sin t + c * Real.cos t := by
    intro t
    rw [partialDeriv_eq]
    simp only [Function.update_idem, Function.update_self]
    have hfn :
        (fun s => realCostExpectation ρ H (C.unitary (Function.update θ j s) : Matrix _ _ ℂ)) =
        fun s => a + b * Real.cos s + c * Real.sin s := funext htrig
    rw [hfn]
    have hder : HasDerivAt (fun s => a + b * Real.cos s + c * Real.sin s)
        (-b * Real.sin t + c * Real.cos t) t := by
      have h1 := ((Real.hasDerivAt_cos t).const_mul b).const_add a
      have h2 := (Real.hasDerivAt_sin t).const_mul c
      convert h1.add h2 using 1
      ring
    exact hder.deriv
  simp_rw [hd]
  rw [intervalIntegral.integral_add
      ((Real.continuous_sin.const_mul (-b)).intervalIntegrable _ _)
      ((Real.continuous_cos.const_mul c).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_neg_pi_pi, integral_cos_neg_pi_pi]
  ring

private theorem continuous_rotZ : Continuous fun t : ℝ => rotZ t := by
  refine continuous_pi fun y => continuous_pi fun x => ?_
  cases y <;> cases x <;>
    simp only [rotZ_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const 2)))
  · exact continuous_const
  · exact continuous_const
  · exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const 2)))

private theorem continuous_rotX : Continuous fun t : ℝ => rotX t := by
  have h : (fun t : ℝ => rotX t) = fun t => Gate.hadamardMatrix * rotZ t * Gate.hadamardMatrix :=
    funext rotX_eq_hadamard_rotZ_hadamard
  rw [h]
  exact (continuous_const.mul continuous_rotZ).mul continuous_const

/-- Continuity of the unitary matrix `θ ↦ (C.unitary θ : Matrix _ _ ℂ)` of any `PQC`. -/
theorem continuous_pqc_unitary {n m : ℕ} (C : PQC n m) :
    Continuous fun θ : Fin m → ℝ => (C.unitary θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  induction C with
  | nil =>
    have h1 : (fun θ : Fin m → ℝ =>
        (PQC.unitary ([] : PQC n m) θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
        fun _ => 1 := by
      funext θ; rw [PQC.unitary_nil]; rfl
    rw [h1]
    exact continuous_const
  | cons g gs ih =>
    have hcons : (fun θ : Fin m → ℝ =>
        (PQC.unitary (g :: gs) θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
        fun θ => (PQC.unitary gs θ : Matrix _ _ ℂ) *
          ((g.toPlacedGate θ).matrix : Matrix _ _ ℂ) := by
      funext θ; rw [PQC.unitary_cons]; rfl
    rw [hcons]
    refine ih.mul ?_
    refine continuous_pi fun y => continuous_pi fun x => ?_
    cases g with
    | rotX q p =>
      simp only [ParameterizedGate.toPlacedGate_rotX]
      simp only [PlacedGate.matrix, place_apply, gateRotX_apply, Function.comp_apply,
        singleWire_apply]
      split_ifs
      · exact ((continuous_apply (x q)).comp ((continuous_apply (y q)).comp continuous_rotX)).comp
          (continuous_apply p)
      · exact continuous_const
    | rotZ q p =>
      simp only [ParameterizedGate.toPlacedGate_rotZ]
      simp only [PlacedGate.matrix, place_apply, gateRotZ_apply, Function.comp_apply,
        singleWire_apply]
      split_ifs
      · exact ((continuous_apply (x q)).comp ((continuous_apply (y q)).comp continuous_rotZ)).comp
          (continuous_apply p)
      · exact continuous_const
    | hadamard q =>
      simp only [ParameterizedGate.toPlacedGate_hadamard]
      exact continuous_const
    | cnot a b h =>
      simp only [ParameterizedGate.toPlacedGate_cnot]
      exact continuous_const
    | fixedRotZ q φ =>
      simp only [ParameterizedGate.toPlacedGate_fixedRotZ]
      exact continuous_const

/-- Continuity of `θ ↦ realCostExpectation ρ H (C.unitary θ)` for any `PQC`. -/
theorem continuous_realCostExpectation_pqc {n m : ℕ} (C : PQC n m)
    (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Continuous fun θ : Fin m → ℝ =>
      realCostExpectation ρ H (C.unitary θ : Matrix _ _ ℂ) := by
  have hre : (fun θ : Fin m → ℝ => realCostExpectation ρ H (C.unitary θ : Matrix _ _ ℂ)) =
      fun θ => (costExpectation ρ H (C.unitary θ : Matrix _ _ ℂ)).re :=
    funext fun θ => realCostExpectation_eq _ _ _
  rw [hre]
  refine Complex.continuous_re.comp ?_
  have hU := continuous_pqc_unitary C
  have hUdag : Continuous fun θ : Fin m → ℝ =>
      (C.unitary θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ :=
    continuous_pi fun y => continuous_pi fun x =>
      continuous_star.comp ((continuous_apply y).comp ((continuous_apply x).comp hU))
  have hmat : Continuous fun θ : Fin m → ℝ =>
      ρ * (C.unitary θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * H *
        (C.unitary θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    (((continuous_const.mul hUdag).mul continuous_const).mul hU)
  have htr : (fun θ : Fin m → ℝ => costExpectation ρ H (C.unitary θ : Matrix _ _ ℂ)) =
      fun θ => ∑ x : Fin n → Bool,
        (ρ * (C.unitary θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * H *
          (C.unitary θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) x x := by
    funext θ; rw [costExpectation_eq]; rfl
  rw [htr]
  exact continuous_finsetSum _ fun x _ =>
    (continuous_apply x).comp ((continuous_apply x).comp hmat)

/-- Continuity of `θ ↦ partialDeriv (fun φ => realCostExpectation ρ H (C.unitary φ)) j θ`
(immediate from the parameter-shift rule). -/
theorem continuous_partialDeriv_pqc {n m : ℕ} (C : PQC n m) (hdist : C.DistinctParams)
    (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (j : Fin m) :
    Continuous fun θ : Fin m → ℝ =>
      partialDeriv (fun φ => realCostExpectation ρ H (C.unitary φ : Matrix _ _ ℂ)) j θ := by
  have hps : (fun θ =>
      partialDeriv (fun φ => realCostExpectation ρ H (C.unitary φ : Matrix _ _ ℂ)) j θ) =
      fun θ => (1 / 2) *
        (realCostExpectation ρ H
            (C.unitary (Function.update θ j (θ j + Real.pi / 2)) : Matrix _ _ ℂ) -
          realCostExpectation ρ H
            (C.unitary (Function.update θ j (θ j - Real.pi / 2)) : Matrix _ _ ℂ)) :=
    funext (pqc_parameter_shift_rule C hdist ρ H j)
  rw [hps]
  have hupd_cont : ∀ δ : ℝ, Continuous fun θ : Fin m → ℝ => Function.update θ j (θ j + δ) := by
    intro δ
    refine continuous_pi fun i => ?_
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; exact (continuous_apply i).add continuous_const
    · simp only [Function.update_of_ne hi]; exact continuous_apply i
  have hc := continuous_realCostExpectation_pqc C ρ H
  exact continuous_const.mul
    ((hc.comp (hupd_cont (Real.pi / 2))).sub (hc.comp (hupd_cont (-(Real.pi / 2)))))

/-- **Corollary 1 (PQC form, `main.tex:304-308`)**:
under `C.DistinctParams`, the uniform expectation of the gradient vanishes identically:
`E[∂⟨H⟩ / ∂θ_j] = 0`. -/
theorem expectation_partialDeriv_pqc_eq_zero {n m : ℕ} (C : PQC n m) (hdist : C.DistinctParams)
    (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (j : Fin m) :
    uniformExpect m
      (fun θ => partialDeriv
        (fun φ => realCostExpectation ρ H (C.unitary φ : Matrix _ _ ℂ)) j θ) = 0 := by
  refine uniformExpect_eq_zero_of_slice_zero (continuous_partialDeriv_pqc C hdist ρ H j) j ?_
  intro θ
  have h := integral_partialDeriv_pqc_eq_zero C hdist ρ H j θ
  have hpi : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  exact (mul_eq_zero.mp h).resolve_left hpi

/-- Continuity of `θ ↦ costExpectation ρ H (c • G.eval θ)` for any `ParamGraphLikeZX`. -/
theorem continuous_costExpectation_paramGraphLike {n m : ℕ}
    (G : ParamGraphLikeZX n n m) (c : ℂ) (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Continuous fun θ : Fin m → ℝ => costExpectation ρ H (c • G.eval θ) := by
  rw [show (fun θ : Fin m → ℝ => costExpectation ρ H (c • G.eval θ)) = _ from
    funext (G.costExpectation_eq_sum_doubleWeight c ρ H)]
  refine continuous_const.mul (continuous_finsetSum _ fun b₁ _ =>
    continuous_finsetSum _ fun b₂ _ =>
      continuous_const.mul (continuous_finsetProd _ fun k _ => Continuous.mul ?_ ?_))
  · cases b₁ (G.paramVertex k)
    · exact continuous_const
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k)))
  · cases b₂ (G.paramVertex k)
    · exact continuous_const
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply k).neg)))

/-- **Corollary 1 (ZX-diagram form, `main.tex:304-308`)**:
for any `G : ParamGraphLikeZX n n m` and Hermitian `ρ, H`, `E[∂⟨H⟩ / ∂θ_j] = 0`. -/
theorem expectation_partialDeriv_paramGraphLike_eq_zero {n m : ℕ}
    (G : ParamGraphLikeZX n n m) (c : ℂ) (ρ H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (j : Fin m) :
    uniformExpect m
      (fun θ => (deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s)))
        (θ j)).re) = 0 := by
  have hce := continuous_costExpectation_paramGraphLike G c ρ H
  have hps : ∀ θ : Fin m → ℝ,
      (deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) (θ j)).re =
        (1 / 2) * ((costExpectation ρ H
            (c • G.eval (Function.update θ j (θ j + Real.pi / 2)))).re -
          (costExpectation ρ H
            (c • G.eval (Function.update θ j (θ j - Real.pi / 2)))).re) := by
    intro θ
    rw [paramGraphLike_parameter_shift_rule G c ρ H j θ]
    simp
  have hcont : Continuous fun θ : Fin m → ℝ =>
      (deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) (θ j)).re := by
    rw [show (fun θ => (deriv (fun s => costExpectation ρ H
        (c • G.eval (Function.update θ j s))) (θ j)).re) = _ from funext hps]
    have hupd_cont : ∀ δ : ℝ, Continuous fun θ : Fin m → ℝ => Function.update θ j (θ j + δ) :=
      fun δ => continuous_pi fun i => by
        by_cases hi : i = j
        · subst hi
          simp only [Function.update_self]
          exact (continuous_apply i).add continuous_const
        · simp only [Function.update_of_ne hi]; exact continuous_apply i
    exact continuous_const.mul
      (((Complex.continuous_re.comp hce).comp (hupd_cont (Real.pi / 2))).sub
        ((Complex.continuous_re.comp hce).comp (hupd_cont (-(Real.pi / 2)))))
  refine uniformExpect_eq_zero_of_slice_zero hcont j ?_
  intro θ
  have hz := integral_partialDeriv_paramGraphLike_eq_zero G c ρ H j θ
  have hpi : ((2 * Real.pi : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity))
  have hz' := (mul_eq_zero.mp hz).resolve_left hpi
  have hre : (∫ t in (-Real.pi)..Real.pi,
      (deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) t).re) =
      (∫ t in (-Real.pi)..Real.pi,
        deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) t).re := by
    have hcont_c : Continuous fun t : ℝ =>
        deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) t := by
      have h1 : ∀ t : ℝ,
          deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) t =
            (1 / 2 : ℂ) *
              (costExpectation ρ H (c • G.eval (Function.update θ j (t + Real.pi / 2))) -
                costExpectation ρ H (c • G.eval (Function.update θ j (t - Real.pi / 2)))) := by
        intro t
        have := paramGraphLike_parameter_shift_rule G c ρ H j (Function.update θ j t)
        simpa [Function.update_idem, Function.update_self] using this
      rw [show (fun t => deriv (fun s => costExpectation ρ H
          (c • G.eval (Function.update θ j s))) t) = _ from funext h1]
      have hu : ∀ δ : ℝ, Continuous fun t : ℝ => Function.update θ j (t + δ) := fun δ =>
        continuous_pi fun i => by
          by_cases hi : i = j
          · subst hi; simp only [Function.update_self]; exact continuous_id.add continuous_const
          · simp only [Function.update_of_ne hi]; exact continuous_const
      exact continuous_const.mul
        ((hce.comp (hu (Real.pi / 2))).sub (hce.comp (hu (-(Real.pi / 2)))))
    simpa using (Complex.reCLM.intervalIntegral_comp_comm
      (hcont_c.intervalIntegrable (-Real.pi) Real.pi))
  have hupd_eq : ∀ t : ℝ,
      (deriv (fun s => costExpectation ρ H
          (c • G.eval (Function.update (Function.update θ j t) j s)))
          (Function.update θ j t j)).re =
      (deriv (fun s => costExpectation ρ H (c • G.eval (Function.update θ j s))) t).re := by
    intro t; simp only [Function.update_idem, Function.update_self]
  simp_rw [hupd_eq]
  rw [hre, hz', Complex.zero_re]

end Papers.arxiv_2102_01828
