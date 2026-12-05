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
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 1: Frei--Ozawa Examples, Basic Properties, and Growth Phenomena

This module formalizes all examples, characterizations, counterexamples, and repairs in Section 1
of `arXiv:2101.12473` (except Theorem A, which belongs in `SingleTerm.lean`) under standard Lean
axioms:

1. **Frei's equation (`main.tex:106-127`)**: substitution identity, coefficient recurrence and
   uniqueness `C j = freiCoeff m j` for polynomial-in-`exp z` solutions of
   `f'' + exp (-z) f' - m^2 f = 0`, and the `α = -1` companion `g(z) = exp (exp (-z) + z)`
   (ODE solution, linear independence with `1 + exp z`, infinite Nevanlinna order, and
   non-exponential-polynomiality).
2. **Example 1.1 (`main.tex:145-151`, `\label{Ozawa-ex}`)**: `f(z) = exp z + 1` solves
   `f'' + (H - 1 + H exp (-z)) f' - H f = 0` for any `H : ℂ → ℂ`.
3. **Example 1.2 (`main.tex:153-158`)**: counterexample showing the printed formula fails the ODE
   (for every `c ≠ 1 / 3`, and explicitly at `c = 0, z = 0`), together with the repaired solution
   `1 + (1 - 3c) exp z + (1 - 3c)(1 - 3c/4) exp (2z)` and its frequency/strong-duality properties.
4. **Example 1.3 (`main.tex:160-171`, `\label{Kazuya-ex}`)**: the two-term solution
   `1 + 3 exp (2z) + √6 i exp (3z)` and its `z ↦ w * z` rescaling.
5. **Single-term polynomial characterization (`main.tex:175-179`)**: counterexample at
   `b = w = 1, P = P₁ = P₂ = 1` for the printed formula missing `-w`, and the repaired equivalence
   `P₁ = C w⁻¹ * P - C w` and `P₂ = C (b * w)⁻¹ * P`.
6. **Order-2 duality, primitives, and ray subalgebra units (`main.tex:208-238`)**: explicit order-2
   dual pair, split primitive formula for `z^n exp (w z)`, existence of non-exponential-polynomial
   entire primitives for `erf` and `exp (-z^q)` (`q ≥ 2`), and units `exp (w z^q + p(z))` in
   `expRaySubalgebra q θ`.
7. **Example 1.5 (`main.tex:240-244`)**: exact Nevanlinna characteristics and `O(1)`/`O(log r)`
   growth reduction for `f(z) = exp z + exp (2z)` paired with `exp (-4z)` and `exp (-z)`, plus
   convex-hull circumferences and duality.

## Source correspondence

Corresponds to `main.tex` lines 106–251.
-/

public section

namespace Papers.arxiv_2101_12473

open Asymptotics Complex Filter MeasureTheory Polynomial Real Set
open scoped ENNReal NNReal

/-! ### Private Growth and Analytic Helpers -/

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

private lemma nevanlinnaOrder_cexp_mul_cexp_neg_add_const_mul {a : ℝ} (ha : 0 < a) (d : ℂ) :
    let f : ℂ → ℂ := fun z ↦ Complex.exp ((a : ℂ) * Complex.exp (-z) + d * z)
    ValueDistribution.nevanlinnaOrder f = ⊤ ∧ ¬ IsExpPoly f := by
  intro f
  have hf_diff : Differentiable ℂ f :=
    (((differentiable_id.neg.cexp).const_mul (a : ℂ)).add (differentiable_id.const_mul d)).cexp
  refine nevanlinnaOrder_eq_top_of_eventually_posLog_ge_exp hf_diff (half_pos ha)
    (by norm_num : (0 : ℝ) < 1 / 2) ⟨fun r ↦ -((r / 2 : ℝ) : ℂ), ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · have ho : (fun r : ℝ ↦ (-d.re / 2) * r ^ (1 : ℕ)) =o[atTop]
        fun r : ℝ ↦ Real.exp ((1 / 2 : ℝ) * r) :=
      (isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left _
    filter_upwards [ho.bound (half_pos ha)] with r hr
    have hpow : (-d.re / 2) * r ^ (1 : ℕ) = -d.re * (r / 2) := by ring
    rw [hpow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le] at hr
    have hre_ge : (a / 2) * Real.exp ((1 / 2 : ℝ) * r) ≤ a * Real.exp (r / 2) - d.re * (r / 2) := by
      have h2 := (abs_le.mp hr).1
      rw [show (1 / 2 : ℝ) * r = r / 2 by ring] at h2 ⊢; linarith
    have hval : ‖f (-((r / 2 : ℝ) : ℂ))‖ = Real.exp (a * Real.exp (r / 2) - d.re * (r / 2)) := by
      dsimp only [f]
      rw [Complex.norm_exp, neg_neg, Complex.add_re, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_neg, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      ring_nf
    rw [hval, Real.posLog_apply, Real.log_exp]; exact hre_ge.trans (le_max_right 0 _)

private lemma hasDerivAt_mul_cexp_mul (c w z : ℂ) :
    HasDerivAt (fun x ↦ c * Complex.exp (w * x)) (c * w * Complex.exp (w * z)) z := by
  convert ((hasDerivAt_id' z).const_mul w).cexp.const_mul c using 1; ring

private lemma hasDerivAt_mul_cexp_two (a₁ w₁ a₂ w₂ z : ℂ) :
    HasDerivAt (fun x ↦ a₁ * Complex.exp (w₁ * x) + a₂ * Complex.exp (w₂ * x))
      (a₁ * w₁ * Complex.exp (w₁ * z) + a₂ * w₂ * Complex.exp (w₂ * z)) z :=
  (hasDerivAt_mul_cexp_mul a₁ w₁ z).fun_add (hasDerivAt_mul_cexp_mul a₂ w₂ z)

private lemma hasDerivAt_const_add_mul_cexp_two (a₀ a₁ w₁ a₂ w₂ z : ℂ) :
    HasDerivAt (fun x ↦ a₀ + a₁ * Complex.exp (w₁ * x) + a₂ * Complex.exp (w₂ * x))
      (a₁ * w₁ * Complex.exp (w₁ * z) + a₂ * w₂ * Complex.exp (w₂ * z)) z := by
  simpa only [zero_add] using
    (((hasDerivAt_const z a₀).fun_add (hasDerivAt_mul_cexp_mul a₁ w₁ z)).fun_add
      (hasDerivAt_mul_cexp_mul a₂ w₂ z))

private lemma order_one_one_term (f : ℂ → ℂ) (a₀ a₁ w₁ : ℂ) (hw₁ : w₁ ≠ 0) (ha₁ : a₁ ≠ 0)
    (hf : ∀ z : ℂ, f z = a₀ + a₁ * Complex.exp (w₁ * z)) :
    IsExpPolyOfOrderLe 1 f ∧ exactExpOrder f = 1 ∧ expFreqSet 1 f = {w₁} := by
  have hu := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl (f := f) (W := {w₁})
    (F := fun _ _ ↦ a₁) (by simp [hw₁.symm]) (isExpPolyOfOrderLe_const 0 a₀)
    (fun _ _ ↦ isExpPolyOfOrderLe_const 0 a₁) (fun _ _ h0 ↦ ha₁ (by simpa using congr_fun h0 0))
    fun z ↦ by rw [Finset.sum_singleton]; simp [hf z]
  exact ⟨hu.1, (exactExpOrder_eq_iff hu.1).mpr (Or.inr ⟨w₁, hu.2.1 ▸ by simp⟩), hu.2.1⟩

private lemma order_one_two_terms (f : ℂ → ℂ) (a₀ a₁ w₁ a₂ w₂ : ℂ) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hw12 : w₁ ≠ w₂) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hf : ∀ z : ℂ, f z = a₀ + a₁ * Complex.exp (w₁ * z) + a₂ * Complex.exp (w₂ * z)) :
    IsExpPolyOfOrderLe 1 f ∧ exactExpOrder f = 1 ∧ expFreqSet 1 f = {w₁, w₂} := by
  have hu := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl (f := f) (W := {w₁, w₂})
    (F := fun w _ ↦ if w = w₁ then a₁ else a₂) (by simp [hw₁.symm, hw₂.symm])
    (isExpPolyOfOrderLe_const 0 a₀) (fun _ _ ↦ isExpPolyOfOrderLe_const 0 _)
    (fun w hw h0 ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact ha₁ (by simpa using congr_fun h0 0)
      · obtain rfl := Finset.mem_singleton.mp hw'
        exact ha₂ (by simpa [hw12.symm] using congr_fun h0 0))
    fun z ↦ by rw [Finset.sum_pair hw12]; simp [hf z, hw12.symm, add_assoc]
  exact ⟨hu.1, (exactExpOrder_eq_iff hu.1).mpr (Or.inr ⟨w₁, hu.2.1 ▸ by simp⟩), hu.2.1⟩

private lemma areStronglyDualExpPoly_of_ray {q : ℕ} (hq : 1 ≤ q) {f g : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) (hg : IsExpPolyOfOrderLe q g)
    (hfq : exactExpOrder f = q) (hgq : exactExpOrder g = q)
    {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    (hcf : ∀ w ∈ expFreqSet q f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀)
    (hcg : ∀ lam ∈ expFreqSet q g, ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ) * (-w₀))
    (hside : (∀ w ∈ expFreqSet q f, ∀ lam ∈ expFreqSet q g,
        ∃ k : ℕ, w + lam = (k : ℂ) * w₀) ∨
      (∀ w ∈ expFreqSet q f, ∀ lam ∈ expFreqSet q g,
        ∃ k : ℕ, w + lam = (k : ℂ) * (-w₀))) :
    AreStronglyDualExpPoly f g := by
  have hpol : ∀ k : ℕ, (k : ℂ) * w₀ =
      (((k : ℝ) * ‖w₀‖ : ℝ) : ℂ) * Complex.exp ((w₀.arg : ℂ) * Complex.I) := fun k ↦ by
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w₀]; push_cast; ring
  have hpol_neg : ∀ k : ℕ, (k : ℂ) * (-w₀) =
      (((k : ℝ) * ‖w₀‖ : ℝ) : ℂ) * Complex.exp (((w₀.arg + Real.pi : ℝ) : ℂ) * Complex.I) :=
    fun k ↦ by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w₀]; push_cast; ring
  refine (areStronglyDualExpPoly_def f g).mpr
    ⟨(areDualExpPoly_def f g).mpr ⟨hf.isExpPoly, hg.isExpPoly, hfq ▸ hq, hfq.trans hgq.symm,
      w₀.arg, fun w hw ↦ ?_, fun lam hlam ↦ ?_⟩, w₀, hw₀, hfq ▸ hcf, hgq ▸ hcg, ?_⟩
  · rw [hfq] at hw; obtain ⟨n, hn, rfl⟩ := hcf w hw
    exact ⟨n * ‖w₀‖, mul_pos (Nat.cast_pos.mpr hn) (norm_pos_iff.mpr hw₀), hpol n⟩
  · rw [hgq] at hlam; obtain ⟨m, hm, rfl⟩ := hcg lam hlam
    exact ⟨m * ‖w₀‖, mul_pos (Nat.cast_pos.mpr hm) (norm_pos_iff.mpr hw₀), hpol_neg m⟩
  · rcases hside with h1 | h2
    · refine ⟨w₀.arg, fun w hw lam hlam ↦ ?_⟩
      rw [hfq] at hw; rw [hgq] at hlam; obtain ⟨k, hsum⟩ := h1 w hw lam hlam
      exact ⟨k * ‖w₀‖, mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _), hsum ▸ hpol k⟩
    · refine ⟨w₀.arg + Real.pi, fun w hw lam hlam ↦ ?_⟩
      rw [hfq] at hw; rw [hgq] at hlam; obtain ⟨k, hsum⟩ := h2 w hw lam hlam
      exact ⟨k * ‖w₀‖, mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _), hsum ▸ hpol_neg k⟩

/-! ### 1. Frei's Equation: Recurrence, Uniqueness, and Infinite-Order Companion -/

/-- Substitution identity for Frei's equation (`main.tex:116-119`): if `C 0 = 1` and
`f(z) = ∑ j ∈ range (m + 1), C j * exp (j * z)`, then `f` solves `f'' + exp (-z) f' - m^2 f = 0`
at `z` if and only if
`∑ j ∈ Icc 1 m, C j * j^2 * exp(jz) + ∑ j ∈ Icc 1 m, C j * j * exp((j-1)z)`
`- m^2 * ∑ j ∈ Icc 1 m, C j * exp(jz) = m^2`. -/
theorem frei_ode_eval_iff {m : ℕ} {C : ℕ → ℂ} (hC0 : C 0 = 1) (z : ℂ) :
    let f : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range (m + 1), C j * Complex.exp ((j : ℂ) * w)
    (deriv (deriv f) z + Complex.exp (-z) * deriv f z - (m : ℂ) ^ 2 * f z = 0) ↔
      (∑ j ∈ Finset.Icc 1 m, C j * (j : ℂ) ^ 2 * Complex.exp ((j : ℂ) * z) +
        ∑ j ∈ Finset.Icc 1 m, C j * (j : ℂ) * Complex.exp (((j - 1 : ℕ) : ℂ) * z) -
        (m : ℂ) ^ 2 * ∑ j ∈ Finset.Icc 1 m, C j * Complex.exp ((j : ℂ) * z) =
        (m : ℂ) ^ 2) := by
  intro f
  have hf_eq : ∀ w : ℂ, f w = 1 + ∑ j ∈ Finset.Icc 1 m, C j * Complex.exp ((j : ℂ) * w) := by
    intro w; dsimp only [f]
    rw [Finset.sum_range_succ', hC0, Nat.cast_zero, zero_mul, Complex.exp_zero, mul_one, add_comm]
    congr 1
    rw [show Finset.Icc 1 m = (Finset.range m).image (· + 1) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, hm⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩,
      Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hd1 : deriv f = fun w ↦
      ∑ j ∈ Finset.Icc 1 m, C j * (j : ℂ) * Complex.exp ((j : ℂ) * w) := funext fun w ↦ by
    have hd1_w : HasDerivAt f
        (0 + ∑ j ∈ Finset.Icc 1 m, C j * (j : ℂ) * Complex.exp ((j : ℂ) * w)) w := by
      rw [show f = fun x ↦ 1 + ∑ j ∈ Finset.Icc 1 m, C j * Complex.exp ((j : ℂ) * x) from
        funext hf_eq]
      exact (hasDerivAt_const w (1 : ℂ)).fun_add
        (HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_mul_cexp_mul (C j) (j : ℂ) w)
    rw [hd1_w.deriv, zero_add]
  have hd2_at : HasDerivAt (deriv f)
      (∑ j ∈ Finset.Icc 1 m, C j * (j : ℂ) ^ 2 * Complex.exp ((j : ℂ) * z)) z := by
    rw [hd1]; refine HasDerivAt.fun_sum fun j _ ↦ ?_
    convert hasDerivAt_mul_cexp_mul (C j * (j : ℂ)) (j : ℂ) z using 1; ring
  have hshift : Complex.exp (-z) *
      ∑ j ∈ Finset.Icc 1 m, C j * (j : ℂ) * Complex.exp ((j : ℂ) * z) =
      ∑ j ∈ Finset.Icc 1 m, C j * (j : ℂ) * Complex.exp (((j - 1 : ℕ) : ℂ) * z) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have he : Complex.exp (-z) * Complex.exp ((j : ℂ) * z) =
        Complex.exp (((j - 1 : ℕ) : ℂ) * z) := by
      rw [← Complex.exp_add, Nat.cast_sub (Finset.mem_Icc.mp hj).1]; congr 1; ring
    linear_combination C j * (j : ℂ) * he
  rw [hd2_at.deriv, congr_fun hd1 z, hshift, hf_eq z]
  constructor <;> intro h <;> linear_combination h

/-- Uniqueness and three-term recurrence for polynomial-in-`exp z` solutions of Frei's equation
(`main.tex:120-124`): if `C 0 = 1` and `f(z) = ∑ j ∈ range (m + 1), C j * exp (j * z)` solves
`f'' + exp (-z) f' - m^2 f = 0`, then `C 1 = m^2` (for `1 ≤ m`),
`(m^2 - j^2) * C j = (j + 1) * C (j + 1)` for `1 ≤ j < m`, and `C j = freiCoeff m j` for all
`j ≤ m`. -/
theorem freiCoeff_eq_of_isSecondOrderLinearODESolution {m : ℕ} {C : ℕ → ℂ} (hC0 : C 0 = 1)
    (hf : IsSecondOrderLinearODESolution (fun z ↦ Complex.exp (-z)) (fun _ ↦ -((m : ℂ) ^ 2))
      fun z ↦ ∑ j ∈ Finset.range (m + 1), C j * Complex.exp ((j : ℂ) * z)) :
    (1 ≤ m → C 1 = (m : ℂ) ^ 2) ∧
      (∀ j : ℕ, 1 ≤ j → j < m →
        ((m : ℂ) ^ 2 - (j : ℂ) ^ 2) * C j = ((j + 1 : ℕ) : ℂ) * C (j + 1)) ∧
      (∀ j ≤ m, C j = freiCoeff m j) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨fun h ↦ by omega, fun j hj hlt ↦ by omega, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj; simp [hC0]
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hrec : C 1 = (m : ℂ) ^ 2 ∧
      ∀ j : ℕ, 1 ≤ j → j < m →
        ((m : ℂ) ^ 2 - (j : ℂ) ^ 2) * C j = ((j + 1 : ℕ) : ℂ) * C (j + 1) := by
    let W : Finset ℂ := (Finset.Icc 1 (m - 1)).image fun j : ℕ ↦ (j : ℂ)
    have hW0 : (0 : ℂ) ∉ W := by
      simp only [W, Finset.mem_image, Finset.mem_Icc, Nat.cast_eq_zero]; omega
    let coeff (j : ℕ) : ℂ := ((j : ℂ) ^ 2 - (m : ℂ) ^ 2) * C j + ((j + 1 : ℕ) : ℂ) * C (j + 1)
    let F : ℂ → ℂ → ℂ := fun w _ ↦ coeff (Nat.floor w.re)
    have hsum : ∀ z : ℂ, (C 1 - (m : ℂ) ^ 2) + ∑ w ∈ W, F w z * Complex.exp (w * z ^ 1) = 0 := by
      intro z
      have hode := (frei_ode_eval_iff (m := m) hC0 z).mp
        (by linear_combination (isSecondOrderLinearODESolution_iff _ _ _).mp hf z)
      have hsplit1 : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by ext j; simp; omega
      have himg : Finset.Icc 2 m = (Finset.Icc 1 (m - 1)).image (· + 1) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_image]
        exact ⟨fun ⟨h2, hm⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩
      have hsplit_shift :
          ∑ j ∈ Finset.Icc 1 m, C j * (j : ℂ) * Complex.exp (((j - 1 : ℕ) : ℂ) * z) =
            C 1 + ∑ k ∈ Finset.Icc 1 (m - 1),
              ((k + 1 : ℕ) : ℂ) * C (k + 1) * Complex.exp ((k : ℂ) * z) := by
        rw [hsplit1, Finset.sum_insert (by simp), himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Complex.exp_zero, mul_one, Nat.cast_one,
          Nat.add_sub_cancel]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsplit_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by ext j; simp; omega
      have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      have hW_sum : ∑ w ∈ W, F w z * Complex.exp (w * z ^ 1) =
          ∑ j ∈ Finset.Icc 1 (m - 1), (C j * (j : ℂ) ^ 2 * Complex.exp ((j : ℂ) * z) +
            ((j + 1 : ℕ) : ℂ) * C (j + 1) * Complex.exp ((j : ℂ) * z) -
            (m : ℂ) ^ 2 * (C j * Complex.exp ((j : ℂ) * z))) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [F, coeff]; simp only [Complex.natCast_re, Nat.floor_natCast, pow_one]; ring
      rw [hW_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsplit_shift, hsplit_m, Finset.sum_insert hnot, Finset.sum_insert hnot,
        mul_add, Finset.mul_sum] at hode
      linear_combination hode
    obtain ⟨h0, hW⟩ := eq_zero_of_add_sum_mul_cexp_eq_zero (q := 1) le_rfl hW0 (F := F)
      (isExpPolyOfOrderLe_const 0 _) (fun _ _ ↦ isExpPolyOfOrderLe_const 0 _) hsum
    refine ⟨sub_eq_zero.mp (congr_fun h0 0), fun j hj1 hjm ↦ ?_⟩
    have hj_mem : (j : ℂ) ∈ W := Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
    have hj0 : coeff j = 0 := by
      have hv := congr_fun (hW (j : ℂ) hj_mem) 0
      dsimp only [F] at hv
      simpa using hv
    dsimp only [coeff] at hj0
    linear_combination -hj0
  refine ⟨fun _ ↦ hrec.1, hrec.2, fun j hj ↦ ?_⟩
  induction j with
  | zero => simp [hC0]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa [freiCoeff_one] using hrec.1
    · have hstep := hrec.2 k (Nat.pos_of_ne_zero hk0) (by omega)
      rw [ih (by omega), ← freiCoeff_succ_mul m k] at hstep
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) hstep.symm

/-- Corollary of `freiCoeff_eq_of_isSecondOrderLinearODESolution`: any polynomial-in-`exp z`
solution of Frei's equation with constant term `1` equals `freiSolution m`. -/
theorem eq_freiSolution_of_isSecondOrderLinearODESolution {m : ℕ} {C : ℕ → ℂ} (hC0 : C 0 = 1)
    (hf : IsSecondOrderLinearODESolution (fun z ↦ Complex.exp (-z)) (fun _ ↦ -((m : ℂ) ^ 2))
      fun z ↦ ∑ j ∈ Finset.range (m + 1), C j * Complex.exp ((j : ℂ) * z)) :
    ∀ z : ℂ, (∑ j ∈ Finset.range (m + 1), C j * Complex.exp ((j : ℂ) * z)) =
      freiSolution m z := by
  have hC := (freiCoeff_eq_of_isSecondOrderLinearODESolution hC0 hf).2.2
  intro z
  rw [Finset.sum_range_succ', hC0, Nat.cast_zero, zero_mul, Complex.exp_zero, mul_one, add_comm,
    freiSolution_apply]
  congr 1
  rw [show Finset.Icc 1 m = (Finset.range m).image (· + 1) by
    ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hm⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩,
    Finset.sum_image (fun a _ b _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hC (j + 1) (by simp only [Finset.mem_range] at hj; omega)]

/-- Companion solution for Frei's equation at `α = -1` (`main.tex:127`):
`g(z) = exp (exp (-z) + z)` solves `g'' + exp (-z) g' - g = 0`, is linearly independent over `ℂ`
with `freiSolution 1 z = 1 + exp z`, has infinite Nevanlinna order (`nevanlinnaOrder g = ⊤`), and
is not an exponential polynomial (`¬ IsExpPoly g`). -/
theorem frei_alpha_neg_one_companion :
    let g : ℂ → ℂ := fun z ↦ Complex.exp (Complex.exp (-z) + z)
    IsSecondOrderLinearODESolution (fun z ↦ Complex.exp (-z)) (fun _ ↦ -1) g ∧
      LinearIndependent ℂ ![freiSolution 1, g] ∧
      ValueDistribution.nevanlinnaOrder g = ⊤ ∧
      ¬ IsExpPoly g := by
  intro g
  have hg_deriv : ∀ z : ℂ, HasDerivAt g ((-Complex.exp (-z) + 1) * g z) z := fun z ↦ by
    have harg : HasDerivAt (fun w ↦ Complex.exp (-w) + w) (-Complex.exp (-z) + 1) z := by
      simpa using ((hasDerivAt_id' z).neg.cexp).fun_add (hasDerivAt_id' z)
    convert harg.cexp using 1; ring
  have hd1 : deriv g = fun z ↦ (-Complex.exp (-z) + 1) * g z := funext fun z ↦ (hg_deriv z).deriv
  have hd2 : ∀ z : ℂ,
      deriv (deriv g) z = (Complex.exp (-z) + (-Complex.exp (-z) + 1) ^ 2) * g z := fun z ↦ by
    have hfac : HasDerivAt (fun w ↦ -Complex.exp (-w) + 1) (Complex.exp (-z)) z := by
      simpa using (((hasDerivAt_id' z).neg.cexp).neg).add_const (1 : ℂ)
    have hda : HasDerivAt (deriv g)
        ((Complex.exp (-z) + (-Complex.exp (-z) + 1) ^ 2) * g z) z := by
      rw [hd1]; convert hfac.fun_mul (hg_deriv z) using 1; ring
    exact hda.deriv
  have hode : IsSecondOrderLinearODESolution (fun z ↦ Complex.exp (-z)) (fun _ ↦ -1) g := by
    rw [isSecondOrderLinearODESolution_iff]; intro z; rw [hd2 z, congr_fun hd1 z]; ring
  have hli : LinearIndependent ℂ ![freiSolution 1, g] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have heval : ∀ z : ℂ, c 0 * freiSolution 1 z + c 1 * g z = 0 := fun z ↦ by
      simpa [Fin.sum_univ_two] using congr_fun hc z
    have hpi := heval (Real.pi * Complex.I)
    have hf_pi : freiSolution 1 (Real.pi * Complex.I) = 0 := by
      rw [freiSolution_apply, Finset.Icc_self, Finset.sum_singleton, freiCoeff_one]
      simp [Complex.exp_pi_mul_I]
    rw [hf_pi, mul_zero, zero_add, mul_eq_zero] at hpi
    have hc1 : c 1 = 0 := hpi.resolve_right (Complex.exp_ne_zero _)
    have h0 := heval 0
    have hf_0 : freiSolution 1 0 = 2 := by
      rw [freiSolution_apply, Finset.Icc_self, Finset.sum_singleton, freiCoeff_one]; norm_num
    rw [hc1, zero_mul, add_zero, hf_0, mul_eq_zero] at h0
    have hc0 : c 0 = 0 := h0.resolve_right (by norm_num)
    fin_cases i <;> assumption
  have hgrow := nevanlinnaOrder_cexp_mul_cexp_neg_add_const_mul (a := 1) one_pos (1 : ℂ)
  have hg_eq : g = fun z ↦ Complex.exp (((1 : ℝ) : ℂ) * Complex.exp (-z) + 1 * z) := by
    ext z; simp [g]
  exact ⟨hode, hli, hg_eq ▸ hgrow.1, hg_eq ▸ hgrow.2⟩

/-! ### 2. Examples 1.1, 1.2, 1.3, and Intro One-Term Characterization -/

/-- **Example 1.1 (`main.tex:145-151`, `\label{Ozawa-ex}`)**: for any function `H : ℂ → ℂ` (in
particular any entire or polynomial `H`), `f(z) = exp z + 1` solves
`f'' + (H - 1 + H exp (-z)) f' - H f = 0`. -/
theorem ozawaExample_isSecondOrderLinearODESolution (H : ℂ → ℂ) :
    IsSecondOrderLinearODESolution (fun z ↦ H z - 1 + H z * Complex.exp (-z))
      (fun z ↦ -H z) (fun z ↦ Complex.exp z + 1) := by
  rw [isSecondOrderLinearODESolution_iff]; intro z
  have hd1 : deriv (fun w : ℂ ↦ Complex.exp w + 1) = Complex.exp :=
    funext fun w ↦ ((Complex.hasDerivAt_exp w).add_const (1 : ℂ)).deriv
  rw [hd1, (Complex.hasDerivAt_exp z).deriv]
  have hmul : Complex.exp (-z) * Complex.exp z = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination H z * hmul

/-- **Example 1.2 printed-formula counterexample (`main.tex:154`)**: the printed function
`1 + (1 - 3c)(exp z + (1 - 3c/4)) exp (2z)` fails the differential equation
`f'' + (-5/3 - c + (2/3) exp (-z)) f' + (2c - 2/3) f = 0` for every `c ≠ 1 / 3` (and at
`c = 0, z = 0` the ODE left-hand side equals `6 ≠ 0`). -/
theorem example_1_2_printed_counterexample :
    let f_printed : ℂ → ℂ → ℂ := fun c z ↦
      1 + (1 - 3 * c) * (Complex.exp z + (1 - 3 / 4 * c)) * Complex.exp (2 * z)
    let A : ℂ → ℂ → ℂ := fun c z ↦ (-5 / 3 : ℂ) - c + (2 / 3 : ℂ) * Complex.exp (-z)
    let B : ℂ → ℂ → ℂ := fun c _ ↦ 2 * c - 2 / 3
    (deriv (deriv (f_printed 0)) 0 + A 0 0 * deriv (f_printed 0) 0 +
        B 0 0 * f_printed 0 0 = 6) ∧
      ∀ c : ℂ, c ≠ 1 / 3 → ¬ IsSecondOrderLinearODESolution (A c) (B c) (f_printed c) := by
  intro f_printed A B
  have hf_eq : ∀ c z : ℂ, f_printed c z =
      1 + (1 - 3 * c) * (1 - 3 / 4 * c) * Complex.exp (2 * z) +
        (1 - 3 * c) * Complex.exp (3 * z) := fun c z ↦ by
    dsimp only [f_printed]
    rw [mul_add, add_mul, mul_assoc, ← Complex.exp_add, show z + 2 * z = 3 * z by ring]; ring
  have hd1 : ∀ c : ℂ, deriv (f_printed c) = fun z ↦
      2 * (1 - 3 * c) * (1 - 3 / 4 * c) * Complex.exp (2 * z) +
        3 * (1 - 3 * c) * Complex.exp (3 * z) := fun c ↦ funext fun z ↦ by
    have hda : HasDerivAt (f_printed c)
        (2 * (1 - 3 * c) * (1 - 3 / 4 * c) * Complex.exp (2 * z) +
          3 * (1 - 3 * c) * Complex.exp (3 * z)) z := by
      rw [funext (hf_eq c)]
      convert hasDerivAt_const_add_mul_cexp_two 1 ((1 - 3 * c) * (1 - 3 / 4 * c)) 2
        (1 - 3 * c) 3 z using 1; ring
    exact hda.deriv
  have hd2 : ∀ c z : ℂ, deriv (deriv (f_printed c)) z =
      4 * (1 - 3 * c) * (1 - 3 / 4 * c) * Complex.exp (2 * z) +
        9 * (1 - 3 * c) * Complex.exp (3 * z) := fun c z ↦ by
    have hda : HasDerivAt (deriv (f_printed c))
        (4 * (1 - 3 * c) * (1 - 3 / 4 * c) * Complex.exp (2 * z) +
          9 * (1 - 3 * c) * Complex.exp (3 * z)) z := by
      rw [hd1 c]
      convert hasDerivAt_mul_cexp_two (2 * (1 - 3 * c) * (1 - 3 / 4 * c)) 2
        (3 * (1 - 3 * c)) 3 z using 1; ring
    exact hda.deriv
  refine ⟨by rw [hd2 0 0, congr_fun (hd1 0) 0, hf_eq 0 0]; dsimp only [A, B]; norm_num,
    fun c hc hsol ↦ ?_⟩
  let W : Finset ℂ := {1, 2, 3}
  let F : ℂ → ℂ → ℂ := fun w _ ↦ if w = 1 then 4 / 3 * (1 - 3 * c) * (1 - 3 / 4 * c)
    else if w = 2 then 2 * (1 - 3 * c) else (1 - 3 * c) * (10 / 3 - c)
  have hsum : ∀ z : ℂ,
      (fun _ ↦ (2 * c - 2 / 3 : ℂ)) z + ∑ w ∈ W, F w z * Complex.exp (w * z ^ 1) = 0 := fun z ↦ by
    have hode := (isSecondOrderLinearODESolution_iff _ _ _).mp hsol z
    rw [hd2 c z, congr_fun (hd1 c) z, hf_eq c z] at hode
    have hexp1 : Complex.exp (-z) * Complex.exp (2 * z) = Complex.exp z := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp2 : Complex.exp (-z) * Complex.exp (3 * z) = Complex.exp (2 * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hW_eval : ∑ w ∈ W, F w z * Complex.exp (w * z ^ 1) =
        4 / 3 * (1 - 3 * c) * (1 - 3 / 4 * c) * Complex.exp z +
          2 * (1 - 3 * c) * Complex.exp (2 * z) +
          (1 - 3 * c) * (10 / 3 - c) * Complex.exp (3 * z) := by
      dsimp only [W, F]
      rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
      simp [show (2 : ℂ) ≠ 1 by norm_num, show (3 : ℂ) ≠ 1 by norm_num]; ring
    rw [hW_eval]; dsimp only [A, B] at hode
    linear_combination hode +
      (-4 / 3 * (1 - 3 * c) * (1 - 3 / 4 * c)) * hexp1 + (-2 * (1 - 3 * c)) * hexp2
  have hzero := eq_zero_of_add_sum_mul_cexp_eq_zero (q := 1) le_rfl (by simp [W])
    (isExpPolyOfOrderLe_const 0 _) (fun _ _ ↦ isExpPolyOfOrderLe_const 0 _) hsum
  exact hc (by linear_combination (by simpa using congr_fun hzero.1 0 : 2 * c - 2 / 3 = 0) / 2)

/-- **Example 1.2 repaired (`main.tex:154-157`, matching `\eqref{f2}` at `main.tex:311`)**:
`f(z) = 1 + (1 - 3c) exp z + (1 - 3c)(1 - 3c/4) exp (2z)` solves
`f'' + (-5/3 - c + (2/3) exp (-z)) f' + (2c - 2/3) f = 0` for all `c : ℂ`, and for
`c ≠ 1/3, 4/3` has exact order `1`, frequency set `{1, 2}`, commensurable frequencies, and is
strongly dual to `A(z) = -5/3 - c + (2/3) exp (-z)`. -/
theorem example_1_2_repaired :
    let f : ℂ → ℂ → ℂ := fun c z ↦
      1 + (1 - 3 * c) * Complex.exp z + (1 - 3 * c) * (1 - 3 / 4 * c) * Complex.exp (2 * z)
    let A : ℂ → ℂ → ℂ := fun c z ↦ (-5 / 3 : ℂ) - c + (2 / 3 : ℂ) * Complex.exp (-z)
    let B : ℂ → ℂ → ℂ := fun c _ ↦ 2 * c - 2 / 3
    (∀ c : ℂ, IsSecondOrderLinearODESolution (A c) (B c) (f c)) ∧
      (∀ c : ℂ, c ≠ 1 / 3 → c ≠ 4 / 3 →
        IsExpPolyOfOrderLe 1 (f c) ∧ exactExpOrder (f c) = 1 ∧
          expFreqSet 1 (f c) = {1, 2} ∧ IsSimpleExpPoly (f c) ∧
          HasCommensurableExpFreqs (f c) ∧ AreStronglyDualExpPoly (f c) (A c)) := by
  intro f A B
  have hsol : ∀ c : ℂ, IsSecondOrderLinearODESolution (A c) (B c) (f c) := fun c ↦ by
    rw [isSecondOrderLinearODESolution_iff]; intro z
    have hd1 : deriv (f c) = fun w ↦ (1 - 3 * c) * Complex.exp w +
        2 * (1 - 3 * c) * (1 - 3 / 4 * c) * Complex.exp (2 * w) := funext fun w ↦ by
      have hda : HasDerivAt (f c) ((1 - 3 * c) * Complex.exp w +
          2 * (1 - 3 * c) * (1 - 3 / 4 * c) * Complex.exp (2 * w)) w := by
        dsimp only [f]
        have h0 := hasDerivAt_const_add_mul_cexp_two 1 (1 - 3 * c) 1
          ((1 - 3 * c) * (1 - 3 / 4 * c)) 2 w
        simp only [one_mul] at h0; convert h0 using 1; ring
      exact hda.deriv
    have hd2 : deriv (deriv (f c)) z = (1 - 3 * c) * Complex.exp z +
        4 * (1 - 3 * c) * (1 - 3 / 4 * c) * Complex.exp (2 * z) := by
      have hda : HasDerivAt (deriv (f c)) ((1 - 3 * c) * Complex.exp z +
          4 * (1 - 3 * c) * (1 - 3 / 4 * c) * Complex.exp (2 * z)) z := by
        rw [hd1]
        have h0 := hasDerivAt_mul_cexp_two (1 - 3 * c) 1 (2 * (1 - 3 * c) * (1 - 3 / 4 * c)) 2 z
        simp only [one_mul] at h0; convert h0 using 1; ring
      exact hda.deriv
    rw [hd2, congr_fun hd1 z]; dsimp only [f, A, B]
    have he1 : Complex.exp (-z) * Complex.exp z = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have he2 : Complex.exp (-z) * Complex.exp (2 * z) = Complex.exp z := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination (2 / 3 * (1 - 3 * c)) * he1 +
      (4 / 3 * (1 - 3 * c) * (1 - 3 / 4 * c)) * he2
  refine ⟨hsol, fun c hc1 hc2 ↦ ?_⟩
  have h13 : 1 - 3 * c ≠ 0 := fun h ↦ hc1 (by linear_combination -h / 3)
  have h34 : 1 - 3 / 4 * c ≠ 0 := fun h ↦ hc2 (by linear_combination -4 / 3 * h)
  obtain ⟨hf_ep, hf_ord, hf_fr⟩ := order_one_two_terms (f c) 1 (1 - 3 * c) 1
    ((1 - 3 * c) * (1 - 3 / 4 * c)) 2 one_ne_zero two_ne_zero (by norm_num) h13
    (mul_ne_zero h13 h34) fun z ↦ by dsimp only [f]; ring_nf
  obtain ⟨hA_ep, hA_ord, hA_fr⟩ := order_one_one_term (A c) ((-5 / 3 : ℂ) - c) (2 / 3) (-1)
    (by norm_num) (by norm_num) fun z ↦ by dsimp only [A]; ring_nf
  have hstrong : AreStronglyDualExpPoly (f c) (A c) :=
    areStronglyDualExpPoly_of_ray le_rfl hf_ep hA_ep hf_ord hA_ord one_ne_zero
      (fun w hw ↦ by
        rw [hf_fr] at hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact ⟨1, le_rfl, by ring⟩
        · rw [Finset.mem_singleton.mp hw']; exact ⟨2, by omega, by ring⟩)
      (fun lam hlam ↦ by
        rw [hA_fr, Finset.mem_singleton] at hlam; subst hlam; exact ⟨1, le_rfl, by ring⟩)
      (Or.inl fun w hw lam hlam ↦ by
        rw [hf_fr] at hw; rw [hA_fr, Finset.mem_singleton] at hlam; subst hlam
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact ⟨0, by norm_num⟩
        · rw [Finset.mem_singleton.mp hw']; exact ⟨1, by norm_num⟩)
  exact ⟨hf_ep, hf_ord, hf_fr, hstrong.areDualExpPoly.isSimpleExpPoly_left,
    hstrong.hasCommensurableExpFreqs_left, hstrong⟩

/-- **Example 1.3 (`main.tex:160-171`, `\label{Kazuya-ex}`)**:
`f(z) = 1 + 3 exp (2z) + √6 i exp (3z)` solves
`f'' + (1 - √6 i exp (-z) + 2 exp (-2z)) f' - 12 f = 0`, has frequency set `{2, 3}` while `A`
has frequency set `{-1, -2}`, is strongly dual to `A`, and for every `w ≠ 0`, `g(z) = f(w * z)`
solves the rescaled ODE and remains strongly dual to `z ↦ w * A (w * z)`. -/
theorem example_1_3 :
    let s : ℂ := (Real.sqrt 6 : ℂ) * Complex.I
    let f : ℂ → ℂ := fun z ↦ 1 + 3 * Complex.exp (2 * z) + s * Complex.exp (3 * z)
    let A : ℂ → ℂ := fun z ↦ 1 - s * Complex.exp (-z) + 2 * Complex.exp (-2 * z)
    IsSecondOrderLinearODESolution A (fun _ ↦ -12) f ∧
      IsExpPolyOfOrderLe 1 f ∧ exactExpOrder f = 1 ∧ expFreqSet 1 f = {2, 3} ∧
      IsExpPolyOfOrderLe 1 A ∧ exactExpOrder A = 1 ∧ expFreqSet 1 A = {-1, -2} ∧
      AreStronglyDualExpPoly f A ∧
      ∀ {w : ℂ}, w ≠ 0 →
        IsSecondOrderLinearODESolution (fun z ↦ w * A (w * z)) (fun _ ↦ -12 * w ^ 2)
          (fun z ↦ f (w * z)) ∧
        exactExpOrder (fun z ↦ f (w * z)) = 1 ∧
        expFreqSet 1 (fun z ↦ f (w * z)) = {2 * w, 3 * w} ∧
        AreStronglyDualExpPoly (fun z ↦ f (w * z)) (fun z ↦ w * A (w * z)) := by
  intro s f A
  have hs2 : s ^ 2 = -6 := by
    calc s ^ 2 = ((Real.sqrt 6 ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 := by dsimp only [s]; push_cast; ring
      _ = -6 := by rw [Real.sq_sqrt (by norm_num), Complex.I_sq]; norm_num
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs2; norm_num at hs2
  have hsol : IsSecondOrderLinearODESolution A (fun _ ↦ -12) f := by
    rw [isSecondOrderLinearODESolution_iff]; intro z
    have hd1 : deriv f = fun x ↦ 6 * Complex.exp (2 * x) + 3 * s * Complex.exp (3 * x) :=
      funext fun x ↦ by
        have hda : HasDerivAt f (6 * Complex.exp (2 * x) + 3 * s * Complex.exp (3 * x)) x := by
          dsimp only [f]; convert hasDerivAt_const_add_mul_cexp_two 1 3 2 s 3 x using 1; ring
        exact hda.deriv
    have hd2 : deriv (deriv f) z = 12 * Complex.exp (2 * z) + 9 * s * Complex.exp (3 * z) := by
      have hda : HasDerivAt (deriv f)
          (12 * Complex.exp (2 * z) + 9 * s * Complex.exp (3 * z)) z := by
        rw [hd1]; convert hasDerivAt_mul_cexp_two 6 2 (3 * s) 3 z using 1; ring
      exact hda.deriv
    rw [hd2, congr_fun hd1 z]; dsimp only [f, A]
    have e1 : Complex.exp (-z) * Complex.exp (2 * z) = Complex.exp z := by
      rw [← Complex.exp_add]; congr 1; ring
    have e2 : Complex.exp (-z) * Complex.exp (3 * z) = Complex.exp (2 * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e3 : Complex.exp (-2 * z) * Complex.exp (2 * z) = 1 := by
      rw [← Complex.exp_add, show -2 * z + 2 * z = 0 by ring, Complex.exp_zero]
    have e4 : Complex.exp (-2 * z) * Complex.exp (3 * z) = Complex.exp z := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination (-6 * s) * e1 + (-3 * s ^ 2) * e2 + 12 * e3 + (6 * s) * e4 +
      (-3 * Complex.exp (2 * z)) * (add_eq_zero_iff_eq_neg.mpr hs2)
  obtain ⟨hf_ep, hf_ord, hf_fr⟩ := order_one_two_terms f 1 3 2 s 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs_ne fun z ↦ rfl
  obtain ⟨hA_ep, hA_ord, hA_fr⟩ := order_one_two_terms A 1 (-s) (-1) 2 (-2) (by norm_num)
    (by norm_num) (by norm_num) (neg_ne_zero.mpr hs_ne) (by norm_num)
    fun z ↦ by dsimp only [A]; ring_nf
  have hdual_pair : ∀ {w : ℂ}, w ≠ 0 →
      ∀ {F G : ℂ → ℂ}, IsExpPolyOfOrderLe 1 F → IsExpPolyOfOrderLe 1 G →
        exactExpOrder F = 1 → exactExpOrder G = 1 →
        expFreqSet 1 F = {2 * w, 3 * w} → expFreqSet 1 G = {-w, -2 * w} →
        AreStronglyDualExpPoly F G := fun {w} hw {F G} hFe hGe hFo hGo hFf hGf ↦
    areStronglyDualExpPoly_of_ray le_rfl hFe hGe hFo hGo hw
      (fun v hv ↦ by
        rw [hFf] at hv; rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact ⟨2, by omega, rfl⟩
        · rw [Finset.mem_singleton.mp hv']; exact ⟨3, by omega, rfl⟩)
      (fun lam hlam ↦ by
        rw [hGf] at hlam; rcases Finset.mem_insert.mp hlam with rfl | hlam'
        · exact ⟨1, le_rfl, by ring⟩
        · rw [Finset.mem_singleton.mp hlam']; exact ⟨2, by omega, by ring⟩)
      (Or.inl fun v hv lam hlam ↦ by
        rw [hFf] at hv; rw [hGf] at hlam
        rcases Finset.mem_insert.mp hv with rfl | hv' <;>
          rcases Finset.mem_insert.mp hlam with rfl | hlam'
        · exact ⟨1, by push_cast; ring⟩
        · rw [Finset.mem_singleton.mp hlam']; exact ⟨0, by push_cast; ring⟩
        · rw [Finset.mem_singleton.mp hv']; exact ⟨2, by push_cast; ring⟩
        · rw [Finset.mem_singleton.mp hv', Finset.mem_singleton.mp hlam']
          exact ⟨1, by push_cast; ring⟩)
  have hstrong : AreStronglyDualExpPoly f A :=
    hdual_pair one_ne_zero hf_ep hA_ep hf_ord hA_ord (by simpa using hf_fr) (by simpa using hA_fr)
  refine ⟨hsol, hf_ep, hf_ord, hf_fr, hA_ep, hA_ord, hA_fr, hstrong, fun {w} hw ↦ ?_⟩
  have hsol_w : IsSecondOrderLinearODESolution (fun z ↦ w * A (w * z)) (fun _ ↦ -12 * w ^ 2)
      (fun z ↦ f (w * z)) := by convert hsol.comp_mul_const hf_ep.differentiable w using 2; ring
  have hfw_ep : IsExpPolyOfOrderLe 1 (fun z ↦ f (w * z)) :=
    (hf_ep.comp_affine w 0).congr fun z ↦ by simp
  have hAw_ep : IsExpPolyOfOrderLe 1 (fun z ↦ w * A (w * z)) :=
    ((hA_ep.comp_affine w 0).const_mul w).congr fun z ↦ by simp
  have hfw_ord : exactExpOrder (fun z ↦ f (w * z)) = 1 := by
    rw [exactExpOrder_comp_mul_zero f hw, hf_ord]
  have hAw_ord : exactExpOrder (fun z ↦ w * A (w * z)) = 1 := by
    rw [exactExpOrder_const_mul _ hw, exactExpOrder_comp_mul_zero A hw, hA_ord]
  have hfw_freq : expFreqSet 1 (fun z ↦ f (w * z)) = {2 * w, 3 * w} := by
    rw [expFreqSet_comp_mul_zero 1 f hw, hf_fr]; ext x; simp [mul_comm]
  have hAw_freq : expFreqSet 1 (fun z ↦ w * A (w * z)) = {-w, -2 * w} := by
    rw [expFreqSet_const_mul 1 _ hw, expFreqSet_comp_mul_zero 1 A hw, hA_fr]
    ext x; simp [mul_comm]
  exact ⟨hsol_w, hfw_ord, hfw_freq,
    hdual_pair hw hfw_ep hAw_ep hfw_ord hAw_ord hfw_freq hAw_freq⟩

/-- **Printed intro one-term characterization counterexample (`main.tex:175-179`)**:
for `b = w = 1` and `P = P₁ = P₂ = 1`, the printed condition `P₁ = w⁻¹ • P` and `P₂ = (b * w)⁻¹ • P`
holds, yet `f(z) = 1 + exp z` fails `f'' + (1 + exp (-z)) f' - f = 0` (at every `z`, the LHS equals
`exp z ≠ 0`). -/
theorem intro_oneTerm_printed_counterexample :
    let b : ℂ := 1
    let w : ℂ := 1
    let P : ℂ[X] := 1
    let P₁ : ℂ[X] := 1
    let P₂ : ℂ[X] := 1
    (P₁ = Polynomial.C w⁻¹ * P ∧ P₂ = Polynomial.C (b * w)⁻¹ * P) ∧
      ¬ IsSecondOrderLinearODESolution (fun z ↦ P₁.eval z + P₂.eval z * Complex.exp (-w * z))
        (fun z ↦ -P.eval z) (fun z ↦ 1 + b * Complex.exp (w * z)) := by
  intro b w P P₁ P₂
  refine ⟨⟨by simp [P, P₁, w], by simp [P, P₂, b, w]⟩, fun hsol ↦ ?_⟩
  have hz := (isSecondOrderLinearODESolution_iff _ _ _).mp hsol 0
  have hd1 : deriv (fun x : ℂ ↦ 1 + b * Complex.exp (w * x)) = fun x ↦ Complex.exp x :=
    funext fun x ↦ by simp [b, w]
  have hd2 : deriv (deriv (fun x : ℂ ↦ 1 + b * Complex.exp (w * x))) 0 = 1 := by
    rw [hd1, (Complex.hasDerivAt_exp 0).deriv, Complex.exp_zero]
  rw [hd2, congr_fun hd1 0] at hz; simp [b, w, P, P₁, P₂] at hz; norm_num at hz

/-- **Repaired intro one-term characterization (`main.tex:175-179`)**: for `b, w ≠ 0` and
`P, P₁, P₂ : ℂ[X]`, `f(z) = 1 + b exp (w z)` solves
`f'' + (P₁(z) + P₂(z) exp (-w z)) f' - P(z) f = 0` if and only if
`P₁ = C w⁻¹ * P - C w` and `P₂ = C (b * w)⁻¹ * P`. -/
theorem intro_oneTerm_isSecondOrderLinearODESolution_iff {b w : ℂ} (hb : b ≠ 0) (hw : w ≠ 0)
    (P P₁ P₂ : ℂ[X]) :
    IsSecondOrderLinearODESolution (fun z ↦ P₁.eval z + P₂.eval z * Complex.exp (-w * z))
      (fun z ↦ -P.eval z) (fun z ↦ 1 + b * Complex.exp (w * z)) ↔
      P₁ = Polynomial.C w⁻¹ * P - Polynomial.C w ∧ P₂ = Polynomial.C (b * w)⁻¹ * P := by
  let f : ℂ → ℂ := fun z ↦ 1 + b * Complex.exp (w * z)
  have hd1 : deriv f = fun z ↦ b * w * Complex.exp (w * z) := funext fun z ↦ by
    simpa [f, zero_add] using ((hasDerivAt_const z (1 : ℂ)).fun_add
      (hasDerivAt_mul_cexp_mul b w z)).deriv
  have hd2 : ∀ z : ℂ, deriv (deriv f) z = b * w ^ 2 * Complex.exp (w * z) := fun z ↦ by
    rw [hd1]; convert (hasDerivAt_mul_cexp_mul (b * w) w z).deriv using 1; ring
  have hbw : b * w ≠ 0 := mul_ne_zero hb hw
  have hide : ∀ z : ℂ,
      deriv (deriv f) z + (P₁.eval z + P₂.eval z * Complex.exp (-w * z)) * deriv f z -
        P.eval z * f z =
      (b * w * P₂.eval z - P.eval z) +
        (b * w ^ 2 + b * w * P₁.eval z - b * P.eval z) * Complex.exp (w * z) := fun z ↦ by
    rw [hd2 z, congr_fun hd1 z]; dsimp only [f]
    have hmul : Complex.exp (-w * z) * Complex.exp (w * z) = 1 := by
      rw [← Complex.exp_add, show -w * z + w * z = 0 by ring, Complex.exp_zero]
    linear_combination (b * w * P₂.eval z) * hmul
  constructor
  · intro hsol
    have hsum : ∀ z : ℂ,
        (Polynomial.C (b * w) * P₂ - P).eval z +
          ∑ u ∈ ({w} : Finset ℂ),
            (Polynomial.C (b * w ^ 2) + Polynomial.C (b * w) * P₁ -
              Polynomial.C b * P).eval z * Complex.exp (u * z ^ 1) = 0 := fun z ↦ by
      rw [Finset.sum_singleton, pow_one]
      have hz := (isSecondOrderLinearODESolution_iff _ _ _).mp hsol z
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      linear_combination (hz - hide z)
    obtain ⟨h0, hw_zero⟩ := eq_zero_of_add_sum_mul_cexp_eq_zero (q := 1) le_rfl
      (by simp [hw.symm]) (isExpPolyOfOrderLe_polynomial_eval 0 _)
      (fun _ _ ↦ isExpPolyOfOrderLe_polynomial_eval 0 _) hsum
    have hP₂_eval : Polynomial.C (b * w) * P₂ - P = 0 :=
      Polynomial.funext fun z ↦ by simpa using congr_fun h0 z
    have hP₁_eval : Polynomial.C (b * w ^ 2) + Polynomial.C (b * w) * P₁ -
        Polynomial.C b * P = 0 :=
      Polynomial.funext fun z ↦ by simpa using congr_fun (hw_zero w (Finset.mem_singleton_self w)) z
    refine ⟨?_, ?_⟩
    · have hmul := congrArg (Polynomial.C (b * w)⁻¹ * ·) (sub_eq_zero.mp hP₁_eval)
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
        ← Polynomial.C_mul, show (b * w)⁻¹ * (b * w ^ 2) = w by field_simp [hb, hw],
        inv_mul_cancel₀ hbw, Polynomial.C_1, one_mul,
        show (b * w)⁻¹ * b = w⁻¹ by field_simp [hb, hw]] at hmul
      exact eq_sub_of_add_eq' hmul
    · have hmul := congrArg (Polynomial.C (b * w)⁻¹ * ·) (sub_eq_zero.mp hP₂_eval)
      simpa only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hbw, Polynomial.C_1,
        one_mul] using hmul
  · rintro ⟨rfl, rfl⟩
    rw [isSecondOrderLinearODESolution_iff]; intro z
    have h1 := hide z
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at h1
    rw [show b * w * ((b * w)⁻¹ * P.eval z) - P.eval z = 0 by field_simp [hb, hw]; ring,
      show b * w ^ 2 + b * w * (w⁻¹ * P.eval z - w) - b * P.eval z = 0 by field_simp [hb, hw]; ring,
      zero_mul, add_zero] at h1
    dsimp only [f] at h1 ⊢
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination h1

/-! ### 3. Order-2 Dual Example, Primitives, and Ray Subalgebra Units -/

/-- **Order-2 dual example (`main.tex:208`)**:
`f(z) = z^2 exp (-i z) + z exp (z^2) + exp (2 z^2 + (1 - i) z)` and
`g(z) = 2 exp (-z^2 + (1 + i) z) + z^2 exp (-4 z^2 + i z)` are dual exponential polynomials of
exact order `2` with commensurable frequencies (and are not strongly dual). -/
theorem example_order_two_dual :
    let f : ℂ → ℂ := fun z ↦
      z ^ 2 * Complex.exp (-Complex.I * z) + z * Complex.exp (z ^ 2) +
        Complex.exp (2 * z ^ 2 + (1 - Complex.I) * z)
    let g : ℂ → ℂ := fun z ↦
      2 * Complex.exp (-z ^ 2 + (1 + Complex.I) * z) +
        z ^ 2 * Complex.exp (-4 * z ^ 2 + Complex.I * z)
    exactExpOrder f = 2 ∧ exactExpOrder g = 2 ∧
      expFreqSet 2 f = {1, 2} ∧ expFreqSet 2 g = {-1, -4} ∧
      AreDualExpPoly f g ∧ HasCommensurableExpFreqs f ∧ HasCommensurableExpFreqs g ∧
      ¬ AreStronglyDualExpPoly f g := by
  intro f g
  have hf_sum : ∀ z : ℂ, f z = (z ^ 2 * Complex.exp (-Complex.I * z)) +
      ∑ w ∈ ({1, 2} : Finset ℂ),
        (if w = 1 then (fun x : ℂ ↦ x) else (fun x : ℂ ↦ Complex.exp ((1 - Complex.I) * x))) z *
          Complex.exp (w * z ^ 2) := fun z ↦ by
    rw [Finset.sum_pair (by norm_num : (1 : ℂ) ≠ 2)]
    simp only [↓reduceIte, show (2 : ℂ) ≠ 1 by norm_num, one_mul]
    dsimp only [f]; rw [Complex.exp_add]; ring
  have hf_uniq := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 2) (by omega) (f := f) (W := {1, 2})
    (by norm_num)
    ((isExpPolyOfOrderLe_polynomial_eval 1 (Polynomial.X ^ 2) |>.congr fun z ↦ by simp).mul
      (isExpPolyOfOrderLe_cexp_mul_pow (q := 1) (-Complex.I) le_rfl |>.congr fun z ↦ by simp))
    (fun w _ ↦ by
      split_ifs
      · exact (isExpPolyOfOrderLe_polynomial_eval 1 Polynomial.X).congr fun z ↦ by simp
      · exact (isExpPolyOfOrderLe_cexp_mul_pow (q := 1) (1 - Complex.I) le_rfl).congr
          fun z ↦ by simp)
    (fun w hw h0 ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 (1 : ℂ))
      · obtain rfl := Finset.mem_singleton.mp hw'
        exact Complex.exp_ne_zero 0
          (by simpa [show (2 : ℂ) ≠ 1 by norm_num] using congr_fun h0 0))
    hf_sum
  have hg_sum : ∀ z : ℂ, g z = 0 +
      ∑ w ∈ ({-1, -4} : Finset ℂ),
        (if w = -1 then (fun x : ℂ ↦ 2 * Complex.exp ((1 + Complex.I) * x))
          else (fun x : ℂ ↦ x ^ 2 * Complex.exp (Complex.I * x))) z *
          Complex.exp (w * z ^ 2) := fun z ↦ by
    rw [Finset.sum_pair (by norm_num : (-1 : ℂ) ≠ -4)]
    simp only [↓reduceIte, show (-4 : ℂ) ≠ -1 by norm_num, zero_add]; dsimp only [g]
    rw [show -z ^ 2 + (1 + Complex.I) * z = (1 + Complex.I) * z + (-1) * z ^ 2 by ring,
      show -4 * z ^ 2 + Complex.I * z = Complex.I * z + (-4) * z ^ 2 by ring,
      Complex.exp_add, Complex.exp_add]; ring
  have hg_uniq := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 2) (by omega) (f := g) (W := {-1, -4})
    (by norm_num) (isExpPolyOfOrderLe_zero_fun 1)
    (fun w _ ↦ by
      split_ifs
      · exact ((isExpPolyOfOrderLe_cexp_mul_pow (q := 1) (1 + Complex.I) le_rfl).const_mul 2).congr
          fun z ↦ by simp
      · exact (isExpPolyOfOrderLe_polynomial_eval 1 (Polynomial.X ^ 2) |>.congr fun z ↦ by simp).mul
          (isExpPolyOfOrderLe_cexp_mul_pow (q := 1) Complex.I le_rfl |>.congr fun z ↦ by simp))
    (fun w hw h0 ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (by norm_num : (2 : ℂ) ≠ 0) (by simpa using congr_fun h0 0)
      · obtain rfl := Finset.mem_singleton.mp hw'
        exact Complex.exp_ne_zero Complex.I
          (by simpa [show (-4 : ℂ) ≠ -1 by norm_num] using congr_fun h0 (1 : ℂ)))
    hg_sum
  have hford : exactExpOrder f = 2 :=
    (exactExpOrder_eq_iff hf_uniq.1).mpr (Or.inr ⟨1, hf_uniq.2.1 ▸ by simp⟩)
  have hgord : exactExpOrder g = 2 :=
    (exactExpOrder_eq_iff hg_uniq.1).mpr (Or.inr ⟨-1, hg_uniq.2.1 ▸ by simp⟩)
  have hdual : AreDualExpPoly f g := by
    refine (areDualExpPoly_def f g).mpr
      ⟨hf_uniq.1.isExpPoly, hg_uniq.1.isExpPoly, by omega, hford.trans hgord.symm, 0,
        fun w hw ↦ ?_, fun lam hlam ↦ ?_⟩
    · rw [hford, hf_uniq.2.1] at hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact ⟨1, one_pos, by simp⟩
      · rw [Finset.mem_singleton.mp hw']; exact ⟨2, two_pos, by simp⟩
    · rw [hgord, hg_uniq.2.1] at hlam; rcases Finset.mem_insert.mp hlam with rfl | hlam'
      · exact ⟨1, one_pos, by simp [Complex.exp_pi_mul_I]⟩
      · rw [Finset.mem_singleton.mp hlam']; exact ⟨4, by norm_num, by simp [Complex.exp_pi_mul_I]⟩
  have hcomm_f : HasCommensurableExpFreqs f :=
    (hasCommensurableExpFreqs_def f).mpr ⟨hdual.isSimpleExpPoly_left, 1, one_ne_zero, fun w hw ↦ by
      rw [hford, hf_uniq.2.1] at hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact ⟨1, le_rfl, by ring⟩
      · rw [Finset.mem_singleton.mp hw']; exact ⟨2, by omega, by ring⟩⟩
  have hcomm_g : HasCommensurableExpFreqs g :=
    (hasCommensurableExpFreqs_def g).mpr ⟨hdual.isSimpleExpPoly_right, -1, by norm_num,
      fun lam hlam ↦ by
        rw [hgord, hg_uniq.2.1] at hlam; rcases Finset.mem_insert.mp hlam with rfl | hlam'
        · exact ⟨1, le_rfl, by ring⟩
        · rw [Finset.mem_singleton.mp hlam']; exact ⟨4, by omega, by ring⟩⟩
  have hnot_strong : ¬ AreStronglyDualExpPoly f g := fun hs ↦ by
    obtain ⟨_, _, _, _, _, η, hη⟩ := (areStronglyDualExpPoly_def f g).mp hs
    obtain ⟨r₁, hr₁, h₁⟩ := hη 2 (by rw [hford, hf_uniq.2.1]; simp) (-1)
      (by rw [hgord, hg_uniq.2.1]; simp)
    obtain ⟨r₂, hr₂, h₂⟩ := hη 1 (by rw [hford, hf_uniq.2.1]; simp) (-4)
      (by rw [hgord, hg_uniq.2.1]; simp)
    have hpos : (1 : ℂ) = (r₁ : ℂ) * Complex.exp ((η : ℂ) * Complex.I) := by linear_combination h₁
    have hneg : (-3 : ℂ) = (r₂ : ℂ) * Complex.exp ((η : ℂ) * Complex.I) := by linear_combination h₂
    have hr1_ne : r₁ ≠ 0 := fun h ↦ by simp [h] at hpos
    have hexp : Complex.exp ((η : ℂ) * Complex.I) = ((r₁⁻¹ : ℝ) : ℂ) := by
      have hmul := congrArg (((r₁⁻¹ : ℝ) : ℂ) * ·) hpos
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr1_ne, Complex.ofReal_one,
        one_mul, mul_one] at hmul; exact hmul.symm
    rw [hexp, ← Complex.ofReal_mul] at hneg
    have hre := congrArg Complex.re hneg
    simp only [Complex.re_ofNat, Complex.neg_re, Complex.ofReal_re] at hre
    linarith [mul_nonneg hr₂ (inv_nonneg.mpr hr₁)]
  exact ⟨hford, hgord, hf_uniq.2.1, hg_uniq.2.1, hdual, hcomm_f, hcomm_g, hnot_strong⟩

/-- Split-term primitive formula (`main.tex:217-218`): for `n : ℕ` and `w ≠ 0`,
`(w⁻¹ z^n + ∑ ν < n, (-1)^(n - ν) * n! / (w^(n - ν + 1) * ν!) * z^ν) * exp (w * z)` equals
`expMonomialPrimitive n w z`, lies in `IsExpPolyOfOrderLe 1`, and has derivative
`z^n * exp (w * z)` everywhere on `ℂ`. -/
theorem hasDerivAt_expMonomialPrimitive_split (n : ℕ) {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    let F : ℂ → ℂ := fun ζ ↦
      (w⁻¹ * ζ ^ n + ∑ ν ∈ Finset.range n,
        ((-1 : ℂ) ^ (n - ν) * (n.factorial : ℂ) /
          (w ^ (n - ν + 1) * (ν.factorial : ℂ))) * ζ ^ ν) * Complex.exp (w * ζ)
    F = expMonomialPrimitive n w ∧ IsExpPolyOfOrderLe 1 F ∧
      HasDerivAt F (z ^ n * Complex.exp (w * z)) z := by
  intro F
  have hF_eq : F = expMonomialPrimitive n w := by
    ext ζ; dsimp only [F]
    rw [expMonomialPrimitive_def, Finset.sum_range_succ, add_comm]
    congr 1; congr 1
    have hn_fact : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [Nat.sub_self, pow_zero, one_mul, zero_add, pow_one]; field_simp [hw, hn_fact]
  rw [hF_eq]
  exact ⟨rfl, isExpPolyOfOrderLe_expMonomialPrimitive n w, hasDerivAt_expMonomialPrimitive n hw z⟩

/-- Existence of the entire complex error-function primitive (`main.tex:222-227`): there exists an
entire function `E : ℂ → ℂ` with `E 0 = 0` and `E'(z) = (2 / √π) exp (-z^2)` everywhere on `ℂ`,
and no such primitive is a complex exponential polynomial. -/
theorem exists_erf_primitive_not_isExpPoly :
    ∃ E : ℂ → ℂ, E 0 = 0 ∧
      (∀ z : ℂ, HasDerivAt E ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-z ^ 2)) z) ∧
      ¬ IsExpPoly E := by
  let g : ℂ → ℂ := fun z ↦ (2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-z ^ 2)
  obtain ⟨E, hE0, hEd⟩ :=
    (((differentiable_id.pow 2).neg.cexp).const_mul _).isExactOn_univ.with_val_at 0 0
  have hE_deriv : deriv E = g := funext fun z ↦ (hEd z trivial).deriv
  have hg_eq : g = fun z ↦ ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (-z ^ 2) := by
    ext z; dsimp only [g]; push_cast; rfl
  exact ⟨E, hE0, fun z ↦ hEd z trivial,
    not_isExpPoly_of_deriv_eq_erf_integrand (hE_deriv.trans hg_eq)⟩

/-- Non-exponential-polynomiality of higher-order Gaussian primitives (`main.tex:221, 227-230`):
for every `q ≥ 2`, there exists an entire function `E : ℂ → ℂ` with `E 0 = 0` and
`E'(z) = exp (-z^q)` everywhere on `ℂ`, and no such primitive is a complex exponential
polynomial. -/
theorem exists_cexp_neg_pow_primitive_not_isExpPoly {q : ℕ} (hq : 2 ≤ q) :
    ∃ E : ℂ → ℂ, E 0 = 0 ∧
      (∀ z : ℂ, HasDerivAt E (Complex.exp (-z ^ q)) z) ∧
      ¬ IsExpPoly E := by
  obtain ⟨E, hE0, hEd⟩ :=
    ((differentiable_id.pow q).neg.cexp).isExactOn_univ.with_val_at 0 0
  have hQ : 2 ≤ (-(Polynomial.X ^ q : ℂ[X])).natDegree := by
    simpa [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow] using hq
  have hE_deriv : deriv E = fun z ↦ (1 : ℂ) * Complex.exp ((-(Polynomial.X ^ q : ℂ[X])).eval z) :=
    funext fun z ↦ by
      rw [(hEd z trivial).deriv, one_mul]
      simp
  exact ⟨E, hE0, fun z ↦ hEd z trivial,
    not_isExpPoly_of_hasDerivAt_cexp_poly one_ne_zero hQ hE_deriv⟩

private lemma exp_cexp_ray_props {q : ℕ} (hq : 1 ≤ q) (θ : ℝ) {r : ℝ} (hr : 0 < r)
    {p : ℂ[X]} (hp : p.natDegree ≤ q - 1) :
    let w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let u : ℂ → ℂ := fun z ↦ Complex.exp (w * z ^ q + p.eval z)
    u ∈ expRaySubalgebra q θ ∧ exactExpOrder u = q ∧ expFreqSet q u = {w} := by
  intro w u
  have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  let Q : ℂ[X] := Polynomial.C w * Polynomial.X ^ q + p
  have hQ_deg : Q.natDegree = q := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by
      rw [Polynomial.natDegree_C_mul_X_pow q w hw_ne]; omega),
      Polynomial.natDegree_C_mul_X_pow q w hw_ne]
  have hu_eq : u = fun z ↦ Complex.exp (Q.eval z) := by ext z; simp [u, Q]
  have hu_ep : IsExpPolyOfOrderLe q u := hu_eq ▸ isExpPolyOfOrderLe_cexp_eval hQ_deg.le
  have hu_ord : exactExpOrder u = q := by rw [hu_eq, exactExpOrder_cexp_eval, hQ_deg]
  have hu_freq : expFreqSet q u = {w} := by
    have hu_sum : ∀ z : ℂ, u z = 0 + ∑ ξ ∈ ({w} : Finset ℂ),
        (fun x ↦ Complex.exp (p.eval x)) z * Complex.exp (ξ * z ^ q) := fun z ↦ by
      dsimp only [u]; rw [Finset.sum_singleton, zero_add, add_comm, ← Complex.exp_add]
    exact (eq_zero_and_expFreqSet_eq_of_sum_eq hq (by simp [hw_ne.symm])
      (isExpPolyOfOrderLe_zero_fun _) (fun _ _ ↦ isExpPolyOfOrderLe_cexp_eval hp)
      (fun _ _ h0 ↦ Complex.exp_ne_zero (p.eval 0) (by simpa using congr_fun h0 0)) hu_sum).2.1
  refine ⟨mem_expRaySubalgebra_iff.mpr ⟨hu_ep, fun ξ hξ ↦ ?_⟩, hu_ord, hu_freq⟩
  rw [hu_freq, Finset.mem_singleton] at hξ; exact ⟨r, hr, hξ⟩

/-- Units in `expRaySubalgebra q θ` (`main.tex:233-236`): for `1 ≤ q`, `r > 0`,
`w = r * exp (θ * I)`, and `p : ℂ[X]` with `p.natDegree ≤ q - 1`, the function
`u(z) = exp (w z^q + p(z))` lies in `expRaySubalgebra q θ` with exact order `q`, its reciprocal
`v(z) = exp (-(w z^q + p(z)))` lies in `expRaySubalgebra q (θ + π)`, and `u`, `v` are
strongly dual (hence dual). -/
theorem exp_cexp_mem_expRaySubalgebra_unit {q : ℕ} (hq : 1 ≤ q) {θ r : ℝ} (hr : 0 < r)
    {p : ℂ[X]} (hp : p.natDegree ≤ q - 1) :
    let w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let u : ℂ → ℂ := fun z ↦ Complex.exp (w * z ^ q + p.eval z)
    let v : ℂ → ℂ := fun z ↦ Complex.exp (-(w * z ^ q + p.eval z))
    u ∈ expRaySubalgebra q θ ∧ exactExpOrder u = q ∧
      (∀ z : ℂ, v z = (u z)⁻¹) ∧ (∀ z : ℂ, u z * v z = 1) ∧
      v ∈ expRaySubalgebra q (θ + Real.pi) ∧
      AreDualExpPoly u v ∧ AreStronglyDualExpPoly u v := by
  intro w u v
  have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hup := exp_cexp_ray_props hq θ hr hp
  have hu_mem : u ∈ expRaySubalgebra q θ := hup.1
  have hu_ord : exactExpOrder u = q := hup.2.1
  have hu_freq : expFreqSet q u = {w} := hup.2.2
  have hw_neg : -w = (r : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; dsimp only [w]; ring
  have hv_eq : v = fun z ↦ Complex.exp ((-w) * z ^ q + (-p).eval z) := by
    ext z; dsimp only [v]; rw [Polynomial.eval_neg]; congr 1; ring
  have hvp := exp_cexp_ray_props hq (θ + Real.pi) hr (p := -p) (by simpa using hp)
  have hv_mem : v ∈ expRaySubalgebra q (θ + Real.pi) := by rw [hv_eq, hw_neg]; exact hvp.1
  have hv_ord : exactExpOrder v = q := by rw [hv_eq, hw_neg]; exact hvp.2.1
  have hv_freq : expFreqSet q v = {-w} := by rw [hv_eq, hw_neg]; exact hvp.2.2
  have hstrong : AreStronglyDualExpPoly u v :=
    areStronglyDualExpPoly_of_ray hq (mem_expRaySubalgebra_iff.mp hu_mem).1
      (mem_expRaySubalgebra_iff.mp hv_mem).1 hu_ord hv_ord hw_ne
      (fun ξ hξ ↦ by rw [hu_freq, Finset.mem_singleton] at hξ; exact ⟨1, le_rfl, by simp [hξ]⟩)
      (fun lam hlam ↦ by
        rw [hv_freq, Finset.mem_singleton] at hlam; exact ⟨1, le_rfl, by simp [hlam]⟩)
      (Or.inl fun ξ hξ lam hlam ↦ by
        rw [hu_freq, Finset.mem_singleton] at hξ
        rw [hv_freq, Finset.mem_singleton] at hlam
        exact ⟨0, by simp [hξ, hlam]⟩)
  exact ⟨hu_mem, hu_ord, fun z ↦ by dsimp only [v, u]; rw [Complex.exp_neg],
    fun z ↦ by dsimp only [v, u]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero],
    hv_mem, hstrong.areDualExpPoly, hstrong⟩

/-! ### 4. Example 1.5: Exact Characteristics, Growth Reduction, and Circumferences -/

private lemma integral_max_zero_cos_two_pi :
    ∫ θ in (0 : ℝ)..2 * Real.pi, max 0 (Real.cos θ) = 2 := by
  have hi (a b : ℝ) : IntervalIntegrable (fun θ ↦ max 0 (Real.cos θ)) volume a b :=
    (continuous_const.max Real.continuous_cos).intervalIntegrable _ _
  have h1 : ∫ θ in (0 : ℝ)..Real.pi / 2, max 0 (Real.cos θ) = 1 := by
    rw [show ∫ θ in (0 : ℝ)..Real.pi / 2, max 0 (Real.cos θ) =
        ∫ θ in (0 : ℝ)..Real.pi / 2, Real.cos θ from intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le (by positivity)] at hθ
      exact max_eq_right (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩),
      integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have h2 : ∫ θ in Real.pi / 2..3 * Real.pi / 2, max 0 (Real.cos θ) = 0 := by
    rw [show ∫ θ in Real.pi / 2..3 * Real.pi / 2, max 0 (Real.cos θ) =
        ∫ _ in Real.pi / 2..3 * Real.pi / 2, (0 : ℝ) from intervalIntegral.integral_congr
      fun θ hθ ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        exact max_eq_left (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])),
      intervalIntegral.integral_zero]
  have h3 : ∫ θ in 3 * Real.pi / 2..2 * Real.pi, max 0 (Real.cos θ) = 1 := by
    rw [show ∫ θ in 3 * Real.pi / 2..2 * Real.pi, max 0 (Real.cos θ) =
        ∫ θ in 3 * Real.pi / 2..2 * Real.pi, Real.cos θ from intervalIntegral.integral_congr
      fun θ hθ ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        exact max_eq_right (by
          rw [← Real.cos_sub_two_pi θ]
          exact Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩),
      integral_cos, Real.sin_two_pi, show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring,
      Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 3 * Real.pi / 2)
      ((hi 0 (Real.pi / 2)).trans (hi _ _)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2) (hi _ _) (hi _ _),
    h1, h2, h3]
  norm_num

private lemma characteristic_cexp_real_mul (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ValueDistribution.characteristic (fun z ↦ Complex.exp ((a : ℂ) * z)) ⊤ r =
      (|a| / Real.pi) * r := by
  have hd : Differentiable ℂ (fun z ↦ Complex.exp ((a : ℂ) * z)) :=
    (differentiable_id.const_mul (a : ℂ)).cexp
  rw [ValueDistribution.characteristic_top_eq_proximity_of_differentiable hd,
    ValueDistribution.proximity_top, Real.circleAverage_def, smul_eq_mul]
  have hpt : ∀ θ : ℝ, Real.posLog ‖Complex.exp ((a : ℂ) * circleMap 0 r θ)‖ =
      max 0 (a * r * Real.cos θ) := fun θ ↦ by
    have hre : ((a : ℂ) * circleMap 0 r θ).re = a * r * Real.cos θ := by
      simp [circleMap, Complex.exp_ofReal_mul_I_re]; ring
    rw [Complex.norm_exp, hre, Real.posLog_apply, Real.log_exp]
  simp_rw [hpt]
  rcases le_total 0 a with ha | ha
  · have hpos : ∀ θ : ℝ, max 0 (a * r * Real.cos θ) = (a * r) * max 0 (Real.cos θ) := fun θ ↦ by
      rw [mul_max_of_nonneg _ _ (mul_nonneg ha hr), mul_zero]
    simp_rw [hpos, intervalIntegral.integral_const_mul, integral_max_zero_cos_two_pi]
    rw [abs_of_nonneg ha]; field_simp [Real.pi_ne_zero]
  · have hneg : ∀ θ : ℝ, max 0 (a * r * Real.cos θ) =
        (-a * r) * (max 0 (Real.cos θ) - Real.cos θ) := fun θ ↦ by
      have har : a * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hr
      rcases le_total 0 (Real.cos θ) with hc | hc
      · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg har hc), max_eq_right hc]; ring
      · rw [max_eq_right (mul_nonneg_of_nonpos_of_nonpos har hc), max_eq_left hc]; ring
    have hcos : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ = 0 := by
      rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self]
    simp_rw [hneg, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub
      ((continuous_const.max Real.continuous_cos).intervalIntegrable _ _)
      (Real.continuous_cos.intervalIntegrable _ _),
      integral_max_zero_cos_two_pi, hcos, sub_zero, abs_of_nonpos ha]
    field_simp [Real.pi_ne_zero]

private lemma abs_posLog_cexp_add_cexp_sub_le {m n : ℝ} (hn : 0 ≤ n) (hnm : n < m) (w : ℂ) :
    |Real.posLog ‖Complex.exp ((m : ℂ) * w) + Complex.exp ((n : ℂ) * w)‖ -
      Real.posLog ‖Complex.exp ((m : ℂ) * w)‖| ≤ m / (m - n) * Real.log 2 := by
  set d : ℝ := m - n
  have hd : 0 < d := sub_pos.mpr hnm
  have hm_pos : 0 < m := hn.trans_lt hnm
  have h1_le : 1 ≤ m / d := (one_le_div hd).mpr (by dsimp only [d]; linarith)
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hm_re : ∀ a : ℝ, ‖Complex.exp ((a : ℂ) * w)‖ = Real.exp (a * w.re) := fun a ↦ by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpm : Real.posLog ‖Complex.exp ((m : ℂ) * w)‖ = max 0 (m * w.re) := by
    rw [hm_re m, Real.posLog_apply, Real.log_exp]
  have hlog2_le : Real.log 2 ≤ m / d * Real.log 2 := le_mul_of_one_le_left hlog2_pos h1_le
  have hup : Real.posLog ‖Complex.exp ((m : ℂ) * w) + Complex.exp ((n : ℂ) * w)‖ ≤
      max 0 (m * w.re) + Real.log 2 := by
    have hmax : max (m * w.re) (n * w.re) ≤ max 0 (m * w.re) := by
      rcases le_total 0 w.re with hre | hre
      · exact max_le (le_max_right _ _)
          ((mul_le_mul_of_nonneg_right hnm.le hre).trans (le_max_right _ _))
      · exact max_le ((mul_nonpos_of_nonneg_of_nonpos hm_pos.le hre).trans (le_max_left _ _))
          ((mul_nonpos_of_nonneg_of_nonpos hn hre).trans (le_max_left _ _))
    have hle_exp : ‖Complex.exp ((m : ℂ) * w) + Complex.exp ((n : ℂ) * w)‖ ≤
        Real.exp (Real.log 2 + max 0 (m * w.re)) := by
      calc ‖Complex.exp ((m : ℂ) * w) + Complex.exp ((n : ℂ) * w)‖
          ≤ Real.exp (m * w.re) + Real.exp (n * w.re) := by
            simpa [hm_re m, hm_re n] using
              norm_add_le (Complex.exp ((m : ℂ) * w)) (Complex.exp ((n : ℂ) * w))
        _ ≤ 2 * Real.exp (max (m * w.re) (n * w.re)) := by
            linarith [Real.exp_le_exp.mpr (le_max_left (m * w.re) (n * w.re)),
              Real.exp_le_exp.mpr (le_max_right (m * w.re) (n * w.re))]
        _ ≤ Real.exp (Real.log 2) * Real.exp (max 0 (m * w.re)) := by
            rw [Real.exp_log two_pos]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmax) (by positivity)
        _ = Real.exp (Real.log 2 + max 0 (m * w.re)) := (Real.exp_add _ _).symm
    rw [Real.posLog_apply]; refine max_le (add_nonneg (le_max_left _ _) hlog2_pos) ?_
    rcases eq_or_lt_of_le (norm_nonneg (Complex.exp ((m : ℂ) * w) + Complex.exp ((n : ℂ) * w)))
      with hz | hpos
    · rw [← hz, Real.log_zero]; positivity
    · exact ((Real.log_le_iff_le_exp hpos).mpr hle_exp).trans (by linarith)
  have hlo : max 0 (m * w.re) - m / d * Real.log 2 ≤
      Real.posLog ‖Complex.exp ((m : ℂ) * w) + Complex.exp ((n : ℂ) * w)‖ := by
    rcases le_or_gt w.re (Real.log 2 / d) with hsmall | hlarge
    · have hmu : m * w.re ≤ m / d * Real.log 2 :=
        (mul_le_mul_of_nonneg_left hsmall hm_pos.le).trans_eq (by ring)
      exact (sub_nonpos.mpr (max_le (by positivity) hmu)).trans Real.posLog_nonneg
    · have hdw : Real.log 2 < d * w.re := (div_lt_iff₀' hd).mp hlarge
      have he_lt : Real.exp (-d * w.re) < 1 / 2 := by
        rw [one_div, ← Real.exp_log two_pos, ← Real.exp_neg]
        exact Real.exp_lt_exp.mpr (by linarith)
      have hfac : Complex.exp ((m : ℂ) * w) + Complex.exp ((n : ℂ) * w) =
          Complex.exp ((m : ℂ) * w) * (1 + Complex.exp (-(d : ℂ) * w)) := by
        rw [mul_add, mul_one, ← Complex.exp_add]; congr 2; dsimp only [d]; push_cast; ring
      have hnorm_fac : 1 / 2 ≤ ‖1 + Complex.exp (-(d : ℂ) * w)‖ := by
        have hrev : ‖(1 : ℂ)‖ - ‖Complex.exp (-(d : ℂ) * w)‖ ≤
            ‖1 + Complex.exp (-(d : ℂ) * w)‖ := by
          simpa using norm_sub_norm_le (1 : ℂ) (-Complex.exp (-(d : ℂ) * w))
        have hnorm_d : ‖Complex.exp (-(d : ℂ) * w)‖ = Real.exp (-d * w.re) := by
          simpa using hm_re (-d)
        rw [norm_one, hnorm_d] at hrev; linarith
      have hm_ge2 : 2 ≤ Real.exp (m * w.re) := by
        rw [← Real.exp_log two_pos]
        exact Real.exp_le_exp.mpr (by
          have : m * (Real.log 2 / d) ≤ m * w.re := mul_le_mul_of_nonneg_left hlarge.le hm_pos.le
          linarith [show m * (Real.log 2 / d) = m / d * Real.log 2 by ring])
      have hm_pos' : 0 ≤ m * w.re :=
        mul_nonneg hm_pos.le ((div_nonneg hlog2_pos hd.le).trans hlarge.le)
      have hlb_one : 1 ≤ ‖Complex.exp ((m : ℂ) * w) + Complex.exp ((n : ℂ) * w)‖ := by
        rw [hfac, norm_mul, hm_re m]; nlinarith
      rw [Real.posLog_apply, max_eq_right (Real.log_nonneg hlb_one), hfac, norm_mul, hm_re m,
        Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp, max_eq_right hm_pos']
      have hlog_ge : -Real.log 2 ≤ Real.log ‖1 + Complex.exp (-(d : ℂ) * w)‖ := by
        rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
      linarith
  rw [hpm, abs_le]; exact ⟨by linarith, by linarith⟩

private lemma abs_characteristic_cexp_add_cexp_sub_le {m n : ℝ} (hn : 0 ≤ n) (hnm : n < m)
    (s : ℝ) (hs : s = 1 ∨ s = -1) {r : ℝ} (hr : 0 ≤ r) :
    |ValueDistribution.characteristic
        (fun z ↦ Complex.exp ((m : ℂ) * ((s : ℂ) * z)) +
          Complex.exp ((n : ℂ) * ((s : ℂ) * z))) ⊤ r -
        (m / Real.pi) * r| ≤ m / (m - n) * Real.log 2 := by
  let h : ℂ → ℂ := fun z ↦
    Complex.exp ((m : ℂ) * ((s : ℂ) * z)) + Complex.exp ((n : ℂ) * ((s : ℂ) * z))
  let hm : ℂ → ℂ := fun z ↦ Complex.exp (((m * s : ℝ) : ℂ) * z)
  have hd_h : Differentiable ℂ h :=
    ((differentiable_id.const_mul _).const_mul _).cexp.add
      ((differentiable_id.const_mul _).const_mul _).cexp
  have hd_hm : Differentiable ℂ hm := (differentiable_id.const_mul _).cexp
  have hi_h : IntervalIntegrable (fun θ ↦ Real.posLog ‖h (circleMap 0 r θ)‖) volume
      0 (2 * Real.pi) :=
    (Real.continuous_posLog.comp
      (hd_h.continuous.comp (continuous_circleMap 0 r)).norm).intervalIntegrable _ _
  have hi_hm : IntervalIntegrable (fun θ ↦ Real.posLog ‖hm (circleMap 0 r θ)‖) volume
      0 (2 * Real.pi) :=
    (Real.continuous_posLog.comp
      (hd_hm.continuous.comp (continuous_circleMap 0 r)).norm).intervalIntegrable _ _
  have hchar_hm : ValueDistribution.characteristic hm ⊤ r = (m / Real.pi) * r := by
    rw [characteristic_cexp_real_mul (m * s) hr, abs_mul, abs_of_pos (hn.trans_lt hnm),
      show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, mul_one]
  rw [← hchar_hm, ValueDistribution.characteristic_top_eq_proximity_of_differentiable hd_h,
    ValueDistribution.characteristic_top_eq_proximity_of_differentiable hd_hm,
    ValueDistribution.proximity_top, ValueDistribution.proximity_top,
    Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul, ← mul_sub,
    ← intervalIntegral.integral_sub hi_h hi_hm,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  have hint_bd :
      |∫ θ in (0 : ℝ)..2 * Real.pi,
        (Real.posLog ‖h (circleMap 0 r θ)‖ - Real.posLog ‖hm (circleMap 0 r θ)‖)| ≤
      (2 * Real.pi) * (m / (m - n) * Real.log 2) := by
    have hconst : ∫ _ in (0 : ℝ)..2 * Real.pi, (m / (m - n) * Real.log 2) =
        (2 * Real.pi) * (m / (m - n) * Real.log 2) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans
      (intervalIntegral.integral_mono_on Real.two_pi_pos.le (hi_h.sub hi_hm).abs
        intervalIntegrable_const fun θ _ ↦ ?_)
    convert abs_posLog_cexp_add_cexp_sub_le hn hnm ((s : ℂ) * circleMap 0 r θ) using 4
    dsimp only [hm]; push_cast; ring
  calc (2 * Real.pi)⁻¹ *
        |∫ θ in (0 : ℝ)..2 * Real.pi,
          (Real.posLog ‖h (circleMap 0 r θ)‖ - Real.posLog ‖hm (circleMap 0 r θ)‖)|
      ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (m / (m - n) * Real.log 2)) :=
        mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = m / (m - n) * Real.log 2 := by field_simp [Real.two_pi_pos.ne']

private lemma isBigO_log_and_isLittleO_id_of_sub_le {T : ℝ → ℝ} {c C : ℝ}
    (hbd : ∀ r : ℝ, 0 ≤ r → |T r - c * r| ≤ C) :
    (fun r : ℝ ↦ T r - c * r) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (fun r : ℝ ↦ T r - c * r) =O[atTop] Real.log := by
  have hO1 : (fun r : ℝ ↦ T r - c * r) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    IsBigO.of_bound C (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      simpa [Real.norm_eq_abs] using hbd r hr)
  have hOlog : (fun r : ℝ ↦ T r - c * r) =O[atTop] Real.log :=
    hO1.trans (IsBigO.of_bound 1 (by
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with r hr
      have h1 : 1 ≤ Real.log r := by simpa using Real.log_le_log (Real.exp_pos 1) hr
      rw [norm_one, Real.norm_of_nonneg (zero_le_one.trans h1), one_mul]; exact h1))
  exact ⟨hO1, hOlog⟩

/-- **Example 1.5 (`main.tex:240-244`) — exact Nevanlinna characteristics and growth reduction**:
for `f(z) = exp z + exp (2z)`, `g₁(z) = exp (-4z)`, and `g₂(z) = exp (-z)`:
`T(r, f) = (2 / π) r + O(1)` (hence `O(log r)`),
`T(r, g₁) = (4 / π) r`, `T(r, f * g₁) = (3 / π) r + O(1)`,
`T(r, g₂) = (1 / π) r`, and `T(r, f * g₂) = (1 / π) r + O(1)`. -/
theorem example_1_5_characteristics :
    let f : ℂ → ℂ := fun z ↦ Complex.exp z + Complex.exp (2 * z)
    let g₁ : ℂ → ℂ := fun z ↦ Complex.exp (-4 * z)
    let g₂ : ℂ → ℂ := fun z ↦ Complex.exp (-z)
    (∀ r : ℝ, 0 ≤ r →
        |ValueDistribution.characteristic f ⊤ r - (2 / Real.pi) * r| ≤ 2 * Real.log 2) ∧
      ((fun r : ℝ ↦ ValueDistribution.characteristic f ⊤ r - (2 / Real.pi) * r) =O[atTop]
          Real.log) ∧
      (∀ r : ℝ, 0 ≤ r →
        ValueDistribution.characteristic g₁ ⊤ r = (4 / Real.pi) * r) ∧
      (∀ r : ℝ, 0 ≤ r →
        |ValueDistribution.characteristic (f * g₁) ⊤ r - (3 / Real.pi) * r| ≤ 3 * Real.log 2) ∧
      ((fun r : ℝ ↦ ValueDistribution.characteristic (f * g₁) ⊤ r - (3 / Real.pi) * r) =O[atTop]
          Real.log) ∧
      (∀ r : ℝ, 0 ≤ r →
        ValueDistribution.characteristic g₂ ⊤ r = (1 / Real.pi) * r) ∧
      (∀ r : ℝ, 0 ≤ r →
        |ValueDistribution.characteristic (f * g₂) ⊤ r - (1 / Real.pi) * r| ≤ Real.log 2) ∧
      ((fun r : ℝ ↦ ValueDistribution.characteristic (f * g₂) ⊤ r - (1 / Real.pi) * r) =O[atTop]
          (fun _ : ℝ ↦ (1 : ℝ))) := by
  intro f g₁ g₂
  have hf_bd : ∀ r : ℝ, 0 ≤ r →
      |ValueDistribution.characteristic f ⊤ r - (2 / Real.pi) * r| ≤ 2 * Real.log 2 := fun r hr ↦ by
    have heq : f = fun z ↦ Complex.exp (((2 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * z)) +
        Complex.exp (((1 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * z)) := by ext z; simp [f, add_comm]
    have h0 := abs_characteristic_cexp_add_cexp_sub_le (m := 2) (n := 1)
      zero_le_one one_lt_two 1 (Or.inl rfl) hr
    rw [← heq] at h0; convert h0 using 1; norm_num
  have hg1_eq : ∀ r : ℝ, 0 ≤ r →
      ValueDistribution.characteristic g₁ ⊤ r = (4 / Real.pi) * r := fun r hr ↦ by
    have heq : g₁ = fun z ↦ Complex.exp (((-4 : ℝ) : ℂ) * z) := by ext z; simp [g₁]
    simpa [heq, abs_of_neg (by norm_num : (-4 : ℝ) < 0)] using
      characteristic_cexp_real_mul (-4) hr
  have hfg1_bd : ∀ r : ℝ, 0 ≤ r →
      |ValueDistribution.characteristic (f * g₁) ⊤ r - (3 / Real.pi) * r| ≤ 3 * Real.log 2 :=
    fun r hr ↦ by
      have heq : f * g₁ = fun z ↦ Complex.exp (((3 : ℝ) : ℂ) * (((-1 : ℝ) : ℂ) * z)) +
          Complex.exp (((2 : ℝ) : ℂ) * (((-1 : ℝ) : ℂ) * z)) := by
        ext z; dsimp only [Pi.mul_apply, f, g₁]; rw [add_mul]
        congr 1 <;> rw [← Complex.exp_add] <;> congr 1 <;> norm_num <;> ring
      have h0 := abs_characteristic_cexp_add_cexp_sub_le (m := 3) (n := 2)
        zero_le_two (by norm_num) (-1) (Or.inr rfl) hr
      rw [← heq] at h0; convert h0 using 1; norm_num
  have hg2_eq : ∀ r : ℝ, 0 ≤ r →
      ValueDistribution.characteristic g₂ ⊤ r = (1 / Real.pi) * r := fun r hr ↦ by
    have heq : g₂ = fun z ↦ Complex.exp (((-1 : ℝ) : ℂ) * z) := by ext z; simp [g₂]
    simpa [heq] using characteristic_cexp_real_mul (-1) hr
  have hfg2_bd : ∀ r : ℝ, 0 ≤ r →
      |ValueDistribution.characteristic (f * g₂) ⊤ r - (1 / Real.pi) * r| ≤ Real.log 2 :=
    fun r hr ↦ by
      have heq : f * g₂ = fun z ↦ Complex.exp (((1 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * z)) +
          Complex.exp (((0 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * z)) := by
        ext z; dsimp only [Pi.mul_apply, f, g₂]; rw [add_mul, add_comm]
        congr 1 <;> rw [← Complex.exp_add] <;> congr 1 <;> norm_num; ring
      simpa [heq] using abs_characteristic_cexp_add_cexp_sub_le (m := 1) (n := 0)
        le_rfl zero_lt_one 1 (Or.inl rfl) hr
  exact ⟨hf_bd, (isBigO_log_and_isLittleO_id_of_sub_le hf_bd).2, hg1_eq, hfg1_bd,
    (isBigO_log_and_isLittleO_id_of_sub_le hfg1_bd).2, hg2_eq, hfg2_bd,
    (isBigO_log_and_isLittleO_id_of_sub_le hfg2_bd).1⟩

/-- **Example 1.5 (`main.tex:240-244`) — strong duality and convex-hull circumferences**:
`f(z) = exp z + exp (2z)` is strongly dual to both `g₁(z) = exp (-4z)` and `g₂(z) = exp (-z)`,
with `conjExpFreqSetZero 1` circumferences `4, 8, 6, 2, 2` for `f, g₁, f * g₁, g₂, f * g₂`
respectively. -/
theorem example_1_5_duality_and_circumferences :
    let f : ℂ → ℂ := fun z ↦ Complex.exp z + Complex.exp (2 * z)
    let g₁ : ℂ → ℂ := fun z ↦ Complex.exp (-4 * z)
    let g₂ : ℂ → ℂ := fun z ↦ Complex.exp (-z)
    AreStronglyDualExpPoly f g₁ ∧ AreStronglyDualExpPoly f g₂ ∧
      convexHullCircumference (conjExpFreqSetZero 1 f) = 4 ∧
      convexHullCircumference (conjExpFreqSetZero 1 g₁) = 8 ∧
      convexHullCircumference (conjExpFreqSetZero 1 (f * g₁)) = 6 ∧
      convexHullCircumference (conjExpFreqSetZero 1 g₂) = 2 ∧
      convexHullCircumference (conjExpFreqSetZero 1 (f * g₂)) = 2 := by
  intro f g₁ g₂
  obtain ⟨hf_ep, hf_ord, hf_fr⟩ := order_one_two_terms f 0 1 1 1 2 one_ne_zero two_ne_zero
    (by norm_num) one_ne_zero one_ne_zero fun z ↦ by simp [f]
  obtain ⟨hg1_ep, hg1_ord, hg1_fr⟩ := order_one_one_term g₁ 0 1 (-4) (by norm_num) one_ne_zero
    fun z ↦ by simp [g₁]
  obtain ⟨_, _, hfg1_fr⟩ := order_one_two_terms (f * g₁) 0 1 (-2) 1 (-3) (by norm_num) (by norm_num)
    (by norm_num) one_ne_zero one_ne_zero fun z ↦ by
      dsimp only [Pi.mul_apply, f, g₁]; rw [zero_add, add_mul, add_comm, one_mul, one_mul]
      congr 1 <;> rw [← Complex.exp_add] <;> congr 1 <;> ring
  obtain ⟨hg2_ep, hg2_ord, hg2_fr⟩ := order_one_one_term g₂ 0 1 (-1) (by norm_num) one_ne_zero
    fun z ↦ by simp [g₂]
  obtain ⟨_, _, hfg2_fr⟩ := order_one_one_term (f * g₂) 1 1 1 one_ne_zero one_ne_zero fun z ↦ by
    dsimp only [Pi.mul_apply, f, g₂]
    rw [add_mul, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      show 2 * z + -z = 1 * z by ring]; ring
  have hst1 : AreStronglyDualExpPoly f g₁ :=
    areStronglyDualExpPoly_of_ray le_rfl hf_ep hg1_ep hf_ord hg1_ord one_ne_zero
      (fun w hw ↦ by
        rw [hf_fr] at hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact ⟨1, le_rfl, by ring⟩
        · rw [Finset.mem_singleton.mp hw']; exact ⟨2, by omega, by ring⟩)
      (fun lam hlam ↦ by
        rw [hg1_fr, Finset.mem_singleton] at hlam; subst hlam; exact ⟨4, by omega, by ring⟩)
      (Or.inr fun w hw lam hlam ↦ by
        rw [hf_fr] at hw; rw [hg1_fr, Finset.mem_singleton] at hlam; subst hlam
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact ⟨3, by norm_num⟩
        · rw [Finset.mem_singleton.mp hw']; exact ⟨2, by norm_num⟩)
  have hst2 : AreStronglyDualExpPoly f g₂ :=
    areStronglyDualExpPoly_of_ray le_rfl hf_ep hg2_ep hf_ord hg2_ord one_ne_zero
      (fun w hw ↦ by
        rw [hf_fr] at hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact ⟨1, le_rfl, by ring⟩
        · rw [Finset.mem_singleton.mp hw']; exact ⟨2, by omega, by ring⟩)
      (fun lam hlam ↦ by
        rw [hg2_fr, Finset.mem_singleton] at hlam; subst hlam; exact ⟨1, le_rfl, by ring⟩)
      (Or.inl fun w hw lam hlam ↦ by
        rw [hf_fr] at hw; rw [hg2_fr, Finset.mem_singleton] at hlam; subst hlam
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact ⟨0, by norm_num⟩
        · rw [Finset.mem_singleton.mp hw']; exact ⟨1, by norm_num⟩)
  have hconj {h : ℂ → ℂ} {S : Finset ℂ} (hfS : expFreqSet 1 h = S)
      (hS : ∀ w ∈ S, star w = w) : conjExpFreqSetZero 1 h = insert 0 S := by
    ext w; rw [mem_conjExpFreqSetZero_iff, hfS, Finset.mem_insert]
    exact or_congr_right ⟨fun hw ↦ by
      have hs := hS (star w) hw; rw [star_star] at hs; rwa [← hs] at hw,
      fun hw ↦ by rwa [hS w hw]⟩
  have hcf_f : conjExpFreqSetZero 1 f = {0, 1, 2} :=
    hconj hf_fr fun w hw ↦ by rcases Finset.mem_insert.mp hw with rfl | hw' <;> simp_all
  have hcf_g1 : conjExpFreqSetZero 1 g₁ = {0, -4} :=
    hconj hg1_fr fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; simp
  have hcf_fg1 : conjExpFreqSetZero 1 (f * g₁) = {0, -2, -3} :=
    hconj hfg1_fr fun w hw ↦ by rcases Finset.mem_insert.mp hw with rfl | hw' <;> simp_all
  have hcf_g2 : conjExpFreqSetZero 1 g₂ = {0, -1} :=
    hconj hg2_fr fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; simp
  have hcf_fg2 : conjExpFreqSetZero 1 (f * g₂) = {0, 1} :=
    hconj hfg2_fr fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; simp
  have hc_f : convexHullCircumference (conjExpFreqSetZero 1 f) = 4 := by
    rw [hcf_f, show (4 : ℝ) = 2 * (2 - 0) by norm_num]
    exact convexHullCircumference_of_subset_ray_segment norm_one zero_le_two
      (by simp) (by simp) fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact ⟨0, le_rfl, zero_le_two, by simp⟩
        · rcases Finset.mem_insert.mp hw' with rfl | hw''
          · exact ⟨1, zero_le_one, one_le_two, by simp⟩
          · rw [Finset.mem_singleton.mp hw'']; exact ⟨2, zero_le_two, le_rfl, by simp⟩
  have hc_fg1 : convexHullCircumference (conjExpFreqSetZero 1 (f * g₁)) = 6 := by
    rw [hcf_fg1, show (6 : ℝ) = 2 * (3 - 0) by norm_num]
    exact convexHullCircumference_of_subset_ray_segment (by simp : ‖(-1 : ℂ)‖ = 1)
      (by norm_num : (0 : ℝ) ≤ 3) (by simp) (by norm_num) fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact ⟨0, le_rfl, by norm_num, by simp⟩
        · rcases Finset.mem_insert.mp hw' with rfl | hw''
          · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
          · rw [Finset.mem_singleton.mp hw'']; exact ⟨3, by norm_num, le_rfl, by norm_num⟩
  refine ⟨hst1, hst2, hc_f, ?_, hc_fg1, ?_, ?_⟩ <;>
    simp only [hcf_g1, hcf_g2, hcf_fg2, convexHullCircumference_pair] <;> norm_num

end Papers.arxiv_2101_12473
