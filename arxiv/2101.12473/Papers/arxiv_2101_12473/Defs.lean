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

public import PaperLib.Analysis.Complex.ExpPoly.Circumference
public import PaperLib.Analysis.Complex.ExpPoly.Classes

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Core ODE Definitions, Frei's Exponential Sums, and Conjugate-Frequency Preliminaries

This module formalizes the core differential-equation predicate, Frei's exponential-sum
solutions, common-factor commensurability predicate, ray segment circumference formula, and
quotient conjugate-frequency-set preliminaries for `arXiv:2101.12473` under standard Lean axioms:

* Second-order homogeneous complex linear differential equations `f'' + A(z) f' + B(z) f = 0`,
  linearity of entire solution spaces, and linear change-of-variable rescaling `z ↦ w * z`.
* Frei's explicit factorial-product coefficients `freiCoeff`, three-term recurrence, sharp
  nonvanishing range `j ≤ m`, and exponential-sum solution `freiSolution m` solving
  `f'' + exp(-z) f' - m^2 f = 0`.
* The common-factor predicate `IsExpCommonFactor`, ray convex-hull segment perimeter, and
  quotient conjugate-frequency-set identities together with the sharp characterization and
  `1 + exp z` counterexample for `W_{f/f'} = W_{f'}`.

## Source correspondence

Corresponds to `main.tex`:
* `main.tex:107-125` (`\eqref{Frei-eqn}`, `\eqref{Frei-f}`): `freiCoeff`, `freiCoeff_succ_mul`,
  `freiCoeff_ne_zero`, `freiCoeff_eq_zero_of_lt`, `freiSolution`,
  `isExpPolyOfOrderLe_one_freiSolution`, `hasCommensurableExpFreqs_freiSolution`,
  `isSecondOrderLinearODESolution_freiSolution`.
* `main.tex:166-170`, `main.tex:184` (`\eqref{ldeAB}`): `IsSecondOrderLinearODESolution`,
  `IsSecondOrderLinearODESolution.zero`, `IsSecondOrderLinearODESolution.add`,
  `IsSecondOrderLinearODESolution.const_mul`, `IsSecondOrderLinearODESolution.comp_mul_const`.
* `main.tex:341-346` (Definition 2.1): `IsExpCommonFactor`,
  `hasCommensurableExpFreqs_iff_exists_isExpCommonFactor`.
* `main.tex:402-440` (Definition 2.3, ray segment perimeter, and quotient conjugate frequency
  sets): `convexHullCircumference_of_subset_ray_segment`,
  `conjExpFreqSet_const_one_and_circumference`, `conjExpFreqSet_deriv_subset`,
  `conjExpFreqSet_deriv_union_self`, `conjExpFreqSet_union_deriv_eq_iff`,
  `conjExpFreqSet_one_add_cexp_union_deriv_ne`.
-/

public section

namespace Papers.arxiv_2101_12473

open Complex Polynomial Set Filter

/-! ### 1. Second-Order Homogeneous Complex Linear Differential Equations -/

/-- Solution predicate for the homogeneous second-order linear differential equation
`f''(z) + A(z) f'(z) + B(z) f(z) = 0` on `ℂ`. -/
def IsSecondOrderLinearODESolution (A B f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, deriv (deriv f) z + A z * deriv f z + B z * f z = 0

/-- Definitional expansion of `IsSecondOrderLinearODESolution`. -/
theorem isSecondOrderLinearODESolution_def (A B f : ℂ → ℂ) :
    IsSecondOrderLinearODESolution A B f ↔
      ∀ z : ℂ, deriv (deriv f) z + A z * deriv f z + B z * f z = 0 := by
  rfl

/-- Simplifier characterization of `IsSecondOrderLinearODESolution`. -/
@[simp, grind =]
theorem isSecondOrderLinearODESolution_iff (A B f : ℂ → ℂ) :
    IsSecondOrderLinearODESolution A B f ↔
      ∀ z : ℂ, deriv (deriv f) z + A z * deriv f z + B z * f z = 0 := by
  rfl

/-- The identically zero function solves `f'' + A f' + B f = 0` for any coefficients `A, B`. -/
theorem IsSecondOrderLinearODESolution.zero (A B : ℂ → ℂ) :
    IsSecondOrderLinearODESolution A B 0 := by
  intro z
  have hd0 : deriv (0 : ℂ → ℂ) = 0 := by ext w; exact deriv_const w (0 : ℂ)
  simp [hd0]

/-- Constant scalar multiples of solutions to `f'' + A f' + B f = 0` remain solutions. -/
theorem IsSecondOrderLinearODESolution.const_mul {A B f : ℂ → ℂ}
    (hf : IsSecondOrderLinearODESolution A B f) (c : ℂ) :
    IsSecondOrderLinearODESolution A B (fun z ↦ c * f z) := by
  intro z
  have hd1 : deriv (fun w ↦ c * f w) = fun w ↦ c * deriv f w := deriv_const_mul_field' c
  have hd2 : deriv (deriv (fun w ↦ c * f w)) z = c * deriv (deriv f) z := by
    rw [hd1]; exact deriv_const_mul_field c
  rw [hd2, congr_fun hd1 z]
  linear_combination c * hf z

/-- Sums of entire solutions to `f'' + A f' + B f = 0` remain solutions. -/
theorem IsSecondOrderLinearODESolution.add {A B f g : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hg_diff : Differentiable ℂ g)
    (hf : IsSecondOrderLinearODESolution A B f)
    (hg : IsSecondOrderLinearODESolution A B g) :
    IsSecondOrderLinearODESolution A B (fun z ↦ f z + g z) := by
  intro z
  have hd1 : deriv (fun w ↦ f w + g w) = fun w ↦ deriv f w + deriv g w :=
    funext fun w ↦ deriv_add (hf_diff w) (hg_diff w)
  have hdf_diff : Differentiable ℂ (deriv f) :=
    ContDiff.differentiable_deriv_two hf_diff.contDiff
  have hdg_diff : Differentiable ℂ (deriv g) :=
    ContDiff.differentiable_deriv_two hg_diff.contDiff
  have hd2 : deriv (deriv (fun w ↦ f w + g w)) z =
      deriv (deriv f) z + deriv (deriv g) z := by
    rw [hd1]; exact deriv_add (hdf_diff z) (hdg_diff z)
  rw [hd2, congr_fun hd1 z]
  linear_combination hf z + hg z

/-- Linear change of variable `z ↦ w * z` in `f'' + A f' + B f = 0` for an entire solution. -/
theorem IsSecondOrderLinearODESolution.comp_mul_const {A B f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf : IsSecondOrderLinearODESolution A B f) (w : ℂ) :
    IsSecondOrderLinearODESolution (fun z ↦ w * A (w * z))
      (fun z ↦ w ^ 2 * B (w * z)) (fun z ↦ f (w * z)) := by
  intro z
  have hmul_deriv : ∀ u : ℂ, HasDerivAt (fun x ↦ w * x) w u := fun u ↦ by
    simpa only [mul_one] using (hasDerivAt_id' u).const_mul w
  have hd1 : deriv (fun x ↦ f (w * x)) = fun u ↦ w * deriv f (w * u) := by
    ext u
    have hcomp := (hf_diff (w * u)).hasDerivAt.comp u (hmul_deriv u)
    simpa only [Function.comp_def, mul_comm] using hcomp.deriv
  have hdf_diff : Differentiable ℂ (deriv f) :=
    ContDiff.differentiable_deriv_two hf_diff.contDiff
  have hd2 : deriv (fun u ↦ w * deriv f (w * u)) z =
      w * (w * deriv (deriv f) (w * z)) := by
    have hcomp := ((hdf_diff (w * z)).hasDerivAt.comp z (hmul_deriv z)).const_mul w
    simpa only [Function.comp_def, mul_comm (deriv (deriv f) (w * z)) w] using hcomp.deriv
  rw [hd1, hd2]
  linear_combination w ^ 2 * hf (w * z)

/-! ### 2. Frei's Coefficients and Exponential-Sum Solutions -/

/-- Frei's explicit coefficient `C_j = (j!)⁻¹ * ∏_{k = 0}^{j - 1} (m^2 - k^2)` in the
polynomial-in-`exp z` solution of `f'' + exp(-z) f' - m^2 f = 0`. -/
noncomputable def freiCoeff (m j : ℕ) : ℂ :=
  ((j.factorial : ℂ)⁻¹) * ∏ k ∈ Finset.range j, ((m : ℂ) ^ 2 - (k : ℂ) ^ 2)

/-- Definitional expansion of `freiCoeff`. -/
theorem freiCoeff_def (m j : ℕ) :
    freiCoeff m j =
      ((j.factorial : ℂ)⁻¹) * ∏ k ∈ Finset.range j, ((m : ℂ) ^ 2 - (k : ℂ) ^ 2) := by
  rfl

/-- At index `0`, `freiCoeff m 0 = 1`. -/
@[simp, grind =]
theorem freiCoeff_zero (m : ℕ) : freiCoeff m 0 = 1 := by
  simp [freiCoeff_def]

/-- At index `1`, `freiCoeff m 1 = m ^ 2`. -/
@[simp, grind =]
theorem freiCoeff_one (m : ℕ) : freiCoeff m 1 = (m : ℂ) ^ 2 := by
  simp [freiCoeff_def]

/-- Three-term recurrence `(j + 1) * C_{j + 1} = (m^2 - j^2) * C_j` for Frei's coefficients. -/
theorem freiCoeff_succ_mul (m j : ℕ) :
    ((j + 1 : ℕ) : ℂ) * freiCoeff m (j + 1) =
      ((m : ℂ) ^ 2 - (j : ℂ) ^ 2) * freiCoeff m j := by
  rw [freiCoeff_def, freiCoeff_def, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
    mul_inv]
  have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ((j + 1 : ℕ) : ℂ) *
          ((((j + 1 : ℕ) : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) *
            ((∏ k ∈ Finset.range j, ((m : ℂ) ^ 2 - (k : ℂ) ^ 2)) *
              ((m : ℂ) ^ 2 - (j : ℂ) ^ 2)))
      = (((j + 1 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ)⁻¹) *
          (((m : ℂ) ^ 2 - (j : ℂ) ^ 2) *
            ((j.factorial : ℂ)⁻¹ * ∏ k ∈ Finset.range j, ((m : ℂ) ^ 2 - (k : ℂ) ^ 2))) := by
        ring
    _ = ((m : ℂ) ^ 2 - (j : ℂ) ^ 2) *
          ((j.factorial : ℂ)⁻¹ * ∏ k ∈ Finset.range j, ((m : ℂ) ^ 2 - (k : ℂ) ^ 2)) := by
        rw [mul_inv_cancel₀ hj1, one_mul]

/-- Frei's coefficient `freiCoeff m j` is nonzero whenever `j ≤ m`. -/
theorem freiCoeff_ne_zero {m j : ℕ} (hjm : j ≤ m) : freiCoeff m j ≠ 0 := by
  rw [freiCoeff_def]
  refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)) ?_
  rw [Finset.prod_ne_zero_iff]
  intro k hk hsub
  have hkm : k < m := (Finset.mem_range.mp hk).trans_le hjm
  have h0 : (((m : ℝ) ^ 2 - (k : ℝ) ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact hsub
  have hlt : (k : ℝ) ^ 2 < (m : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (Nat.cast_lt.mpr hkm) (Nat.cast_nonneg k) (by omega)
  linarith [Complex.ofReal_eq_zero.mp h0]

/-- Frei's coefficient `freiCoeff m j` vanishes for `m < j`. -/
theorem freiCoeff_eq_zero_of_lt {m j : ℕ} (hmj : m < j) : freiCoeff m j = 0 := by
  rw [freiCoeff_def, Finset.prod_eq_zero (Finset.mem_range.mpr hmj) (sub_self _), mul_zero]

/-- Sharp characterization of nonvanishing for `freiCoeff`: `freiCoeff m j ≠ 0 ↔ j ≤ m`. -/
theorem freiCoeff_ne_zero_iff {m j : ℕ} : freiCoeff m j ≠ 0 ↔ j ≤ m :=
  ⟨fun hne ↦ not_lt.mp fun hlt ↦ hne (freiCoeff_eq_zero_of_lt hlt), freiCoeff_ne_zero⟩

/-- Frei's exponential-sum solution `1 + ∑_{j = 1}^m C_j exp (j z)` to
`f'' + exp(-z) f' - m^2 f = 0`. -/
noncomputable def freiSolution (m : ℕ) (z : ℂ) : ℂ :=
  1 + ∑ j ∈ Finset.Icc 1 m, freiCoeff m j * Complex.exp ((j : ℂ) * z)

/-- Unapplied definitional expansion of `freiSolution`. -/
theorem freiSolution_def (m : ℕ) :
    freiSolution m =
      fun z ↦ 1 + ∑ j ∈ Finset.Icc 1 m, freiCoeff m j * Complex.exp ((j : ℂ) * z) := by
  rfl

/-- Pointwise evaluation of `freiSolution`. -/
@[simp, grind =]
theorem freiSolution_apply (m : ℕ) (z : ℂ) :
    freiSolution m z =
      1 + ∑ j ∈ Finset.Icc 1 m, freiCoeff m j * Complex.exp ((j : ℂ) * z) := by
  rfl

/-- Every `freiSolution m` is a complex exponential polynomial of order at most `1`. -/
theorem isExpPolyOfOrderLe_one_freiSolution (m : ℕ) :
    IsExpPolyOfOrderLe 1 (freiSolution m) := by
  rw [freiSolution_def]
  refine (isExpPolyOfOrderLe_const 1 1).add (IsExpPolyOfOrderLe.sum fun j _ ↦ ?_)
  exact (isExpPolyOfOrderLe_cexp_mul_pow (q := 1) (n := 1) (j : ℂ) le_rfl).congr
    (fun z ↦ by simp) |>.const_mul (freiCoeff m j)

/-- `freiSolution m` solves Frei's differential equation `f'' + exp(-z) f' - m^2 f = 0`. -/
theorem isSecondOrderLinearODESolution_freiSolution (m : ℕ) :
    IsSecondOrderLinearODESolution (fun z ↦ Complex.exp (-z))
      (fun _ ↦ -((m : ℂ) ^ 2)) (freiSolution m) := by
  intro z
  have hterm1 : ∀ (j : ℕ) (w : ℂ),
      HasDerivAt (fun y ↦ freiCoeff m j * Complex.exp ((j : ℂ) * y))
        (freiCoeff m j * (j : ℂ) * Complex.exp ((j : ℂ) * w)) w := fun j w ↦ by
    convert ((hasDerivAt_id' w).const_mul (j : ℂ)).cexp.const_mul (freiCoeff m j) using 1
    ring
  have hd1 : deriv (freiSolution m) = fun w ↦
      ∑ j ∈ Finset.Icc 1 m, freiCoeff m j * (j : ℂ) * Complex.exp ((j : ℂ) * w) := by
    ext w
    have hd1_w : HasDerivAt (freiSolution m)
        (0 + ∑ j ∈ Finset.Icc 1 m,
          freiCoeff m j * (j : ℂ) * Complex.exp ((j : ℂ) * w)) w := by
      rw [freiSolution_def]
      exact (hasDerivAt_const w (1 : ℂ)).add (HasDerivAt.fun_sum fun j _ ↦ hterm1 j w)
    rw [hd1_w.deriv, zero_add]
  have hd2_at : HasDerivAt (deriv (freiSolution m))
      (∑ j ∈ Finset.Icc 1 m,
        freiCoeff m j * (j : ℂ) ^ 2 * Complex.exp ((j : ℂ) * z)) z := by
    rw [hd1]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    convert ((hasDerivAt_id' z).const_mul (j : ℂ)).cexp.const_mul
      (freiCoeff m j * (j : ℂ)) using 1
    ring
  rw [hd2_at.deriv, congr_fun hd1 z, freiSolution_apply]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hshift : Complex.exp (-z) *
        ∑ j ∈ Finset.Icc 1 m, freiCoeff m j * (j : ℂ) * Complex.exp ((j : ℂ) * z) =
        (m : ℂ) ^ 2 + ∑ k ∈ Finset.Icc 1 (m - 1),
          ((m : ℂ) ^ 2 - (k : ℂ) ^ 2) * freiCoeff m k * Complex.exp ((k : ℂ) * z) := by
      rw [Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.Icc 1 m,
          Complex.exp (-z) * (freiCoeff m j * (j : ℂ) * Complex.exp ((j : ℂ) * z)) =
            (j : ℂ) * freiCoeff m j * Complex.exp ((((j - 1 : ℕ) : ℂ)) * z) := fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [mul_comm (Complex.exp (-z)), mul_assoc, ← Complex.exp_add]
        congr 1
        · ring
        · congr 1; rw [Nat.cast_sub hj1]; ring
      rw [Finset.sum_congr rfl hterm]
      have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Complex.exp_zero, mul_one,
        Nat.cast_one, one_mul, freiCoeff_one]
      congr 1
      have himg : Finset.Icc 2 m = (Finset.Icc 1 (m - 1)).image (· + 1) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_image]
        exact ⟨fun ⟨h2, hm⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩
      rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.add_sub_cancel, freiCoeff_succ_mul m k]
    rw [hshift]
    have hsplit_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    rw [hsplit_m, Finset.sum_insert hnot, Finset.sum_insert hnot]
    have hsum_cancel :
        (∑ x ∈ Finset.Icc 1 (m - 1),
            freiCoeff m x * (x : ℂ) ^ 2 * Complex.exp ((x : ℂ) * z)) +
          (∑ k ∈ Finset.Icc 1 (m - 1),
            ((m : ℂ) ^ 2 - (k : ℂ) ^ 2) * freiCoeff m k * Complex.exp ((k : ℂ) * z)) -
          (m : ℂ) ^ 2 *
            ∑ x ∈ Finset.Icc 1 (m - 1), freiCoeff m x * Complex.exp ((x : ℂ) * z) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun k _ ↦ by ring
    linear_combination hsum_cancel

/-! ### 3. Common Factors, Ray Segment Circumference, and Conjugate-Frequency Sets -/

/-- `w₀ : ℂ` is a *common factor* of `f` if `f` is a simple exponential polynomial, `w₀ ≠ 0`,
and every top-order frequency `w ∈ expFreqSet (exactExpOrder f) f` is a positive natural-number
multiple of `w₀`. -/
def IsExpCommonFactor (f : ℂ → ℂ) (w₀ : ℂ) : Prop :=
  IsSimpleExpPoly f ∧ w₀ ≠ 0 ∧
    ∀ w ∈ expFreqSet (exactExpOrder f) f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀

/-- Definitional expansion of `IsExpCommonFactor`. -/
theorem isExpCommonFactor_def (f : ℂ → ℂ) (w₀ : ℂ) :
    IsExpCommonFactor f w₀ ↔ IsSimpleExpPoly f ∧ w₀ ≠ 0 ∧
      ∀ w ∈ expFreqSet (exactExpOrder f) f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀ := by
  rfl

/-- Simplifier characterization of `IsExpCommonFactor`. -/
@[simp, grind =]
theorem isExpCommonFactor_iff (f : ℂ → ℂ) (w₀ : ℂ) :
    IsExpCommonFactor f w₀ ↔ IsSimpleExpPoly f ∧ w₀ ≠ 0 ∧
      ∀ w ∈ expFreqSet (exactExpOrder f) f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀ := by
  rfl

/-- `HasCommensurableExpFreqs f` holds if and only if `f` admits at least one common factor. -/
theorem hasCommensurableExpFreqs_iff_exists_isExpCommonFactor (f : ℂ → ℂ) :
    HasCommensurableExpFreqs f ↔ ∃ w₀ : ℂ, IsExpCommonFactor f w₀ := by
  simp only [hasCommensurableExpFreqs_iff, isExpCommonFactor_iff, exists_and_left]

private lemma isExpCommonFactor_of_common_factor {f : ℂ → ℂ} (hf : IsExpPoly f)
    (hq : 1 ≤ exactExpOrder f) {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    (hcomm : ∀ w ∈ expFreqSet (exactExpOrder f) f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀) :
    IsExpCommonFactor f w₀ := by
  refine (isExpCommonFactor_def f w₀).mpr ⟨(isSimpleExpPoly_def f).mpr ⟨hf, hq, w₀.arg,
    fun w hw ↦ ?_⟩, hw₀, hcomm⟩
  obtain ⟨n, hn, rfl⟩ := hcomm w hw
  refine ⟨(n : ℝ) * ‖w₀‖, mul_pos (Nat.cast_pos.mpr hn) (norm_pos_iff.mpr hw₀), ?_⟩
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w₀]
  push_cast
  ring

private lemma order_one_decomp_of_sum {f : ℂ → ℂ} (W : Finset ℂ) (hW_ne : W.Nonempty)
    (hW0 : (0 : ℂ) ∉ W) (F₀ : ℂ → ℂ) (F : ℂ → ℂ → ℂ)
    (hF₀ : IsExpPolyOfOrderLe 0 F₀) (hF : ∀ w ∈ W, IsExpPolyOfOrderLe 0 (F w))
    (hF_ne : ∀ w ∈ W, F w ≠ 0)
    (hf_eq : ∀ z : ℂ, f z = F₀ z + ∑ w ∈ W, F w z * Complex.exp (w * z)) :
    IsExpPolyOfOrderLe 1 f ∧ exactExpOrder f = 1 ∧ expFreqSet 1 f = W ∧
      expMultiplier 1 f 0 = F₀ := by
  have hd := eq_zero_and_expFreqSet_eq_of_sum_eq (by omega : 1 ≤ 1) hW0 hF₀ hF hF_ne
    fun z ↦ by simpa only [pow_one] using hf_eq z
  exact ⟨hd.1, (exactExpOrder_eq_iff hd.1).mpr (Or.inr (hd.2.1 ▸ hW_ne)), hd.2.1, hd.2.2.1⟩

/-- For `1 ≤ m`, `freiSolution m` has exact exponential order `1` and commensurable frequencies
`{1, …, m}` with common factor `1`. -/
theorem hasCommensurableExpFreqs_freiSolution {m : ℕ} (hm : 1 ≤ m) :
    HasCommensurableExpFreqs (freiSolution m) := by
  let W : Finset ℂ := (Finset.Icc 1 m).image fun j : ℕ ↦ (j : ℂ)
  have hW_ne : W.Nonempty := ⟨1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩,
    Nat.cast_one⟩⟩
  have hW0 : (0 : ℂ) ∉ W := by
    simp only [W, Finset.mem_image, Finset.mem_Icc, Nat.cast_eq_zero]; omega
  let F : ℂ → ℂ → ℂ := fun w _ ↦
    ∑ j ∈ (Finset.Icc 1 m).filter (fun j : ℕ ↦ (j : ℂ) = w), freiCoeff m j
  have hF_val : ∀ j ∈ Finset.Icc 1 m, F (j : ℂ) = fun _ ↦ freiCoeff m j := fun j hj ↦ by
    ext z
    have hfilt : (Finset.Icc 1 m).filter (fun k : ℕ ↦ (k : ℂ) = (j : ℂ)) = {j} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_singleton, Nat.cast_inj]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun hk ↦ ⟨hk ▸ hj, hk⟩⟩
    dsimp only [F]
    rw [hfilt, Finset.sum_singleton]
  have hd := order_one_decomp_of_sum (f := freiSolution m) W hW_ne hW0 (fun _ ↦ 1) F
    (isExpPolyOfOrderLe_const 0 1) (fun _ _ ↦ isExpPolyOfOrderLe_const 0 _)
    (fun w hw ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      rw [hF_val j hj]
      intro h0
      exact freiCoeff_ne_zero (Finset.mem_Icc.mp hj).2 (congr_fun h0 0))
    (fun z ↦ by
      rw [freiSolution_apply, Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ by rw [hF_val j hj])
  refine (hasCommensurableExpFreqs_iff_exists_isExpCommonFactor _).mpr
    ⟨1, isExpCommonFactor_of_common_factor hd.1.isExpPoly (by omega) one_ne_zero ?_⟩
  rw [hd.2.1, hd.2.2.1]
  intro w hw
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (mul_one _).symm⟩

/-- Segment circumference on a ray: if `S` lies on `[a * u, b * u]` (`a ≤ b`, `‖u‖ = 1`) and
contains both endpoints, then `convexHullCircumference S = 2 * (b - a)`. -/
theorem convexHullCircumference_of_subset_ray_segment {S : Finset ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    {a b : ℝ} (hab : a ≤ b) (ha : (a : ℂ) * u ∈ S) (hb : (b : ℂ) * u ∈ S)
    (hseg : ∀ w ∈ S, ∃ r : ℝ, a ≤ r ∧ r ≤ b ∧ w = (r : ℂ) * u) :
    convexHullCircumference S = 2 * (b - a) := by
  let P : Finset ℂ := {(a : ℂ) * u, (b : ℂ) * u}
  have hP_ne : P.Nonempty := ⟨(a : ℂ) * u, by simp [P]⟩
  have hP_union : P ∪ S = S := Finset.union_eq_right.mpr
    (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
  have hsub : (S : Set ℂ) ⊆ convexHull ℝ (P : Set ℂ) := fun w hw ↦ by
    obtain ⟨r, har, hrb, rfl⟩ := hseg w hw
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hra : r = a := le_antisymm hrb har
      subst hra; exact subset_convexHull ℝ _ (by simp [P])
    · have h1 : (a : ℂ) * u ∈ convexHull ℝ (P : Set ℂ) := subset_convexHull ℝ _ (by simp [P])
      have h2 : (b : ℂ) * u ∈ convexHull ℝ (P : Set ℂ) := subset_convexHull ℝ _ (by simp [P])
      let t₁ : ℝ := (b - r) / (b - a)
      let t₂ : ℝ := (r - a) / (b - a)
      have hconv := (convex_convexHull ℝ (P : Set ℂ)) h1 h2
        (show 0 ≤ t₁ from div_nonneg (by linarith) (by linarith))
        (show 0 ≤ t₂ from div_nonneg (by linarith) (by linarith))
        (show t₁ + t₂ = 1 by dsimp only [t₁, t₂]; field_simp; ring)
      have hsum_r : t₁ * a + t₂ * b = r := by
        dsimp only [t₁, t₂]
        have hba : b - a ≠ 0 := by linarith
        field_simp [hba]
        ring
      have heq_u : (r : ℂ) * u = t₁ • ((a : ℂ) * u) + t₂ • ((b : ℂ) * u) := by
        calc (r : ℂ) * u = (((t₁ * a + t₂ * b : ℝ) : ℂ)) * u := by rw [hsum_r]
          _ = t₁ • ((a : ℂ) * u) + t₂ • ((b : ℂ) * u) := by
            simp only [Complex.real_smul]; push_cast; ring
      rwa [heq_u]
  have heq := (convexHullCircumference_union_eq_iff hP_ne S).mpr hsub
  rw [hP_union] at heq
  rw [heq, convexHullCircumference_pair]
  have hnorm : ‖(a : ℂ) * u - (b : ℂ) * u‖ = b - a := by
    rw [show (a : ℂ) * u - (b : ℂ) * u = ((a - b : ℝ) : ℂ) * u by push_cast; ring,
      norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by linarith)]
  rw [hnorm]

/-- For `1 ≤ q`, the constant function `1` has conjugate frequency set `{0}` and zero
convex-hull circumference. -/
theorem conjExpFreqSet_const_one_and_circumference {q : ℕ} (hq : 1 ≤ q) :
    conjExpFreqSet q (fun _ : ℂ ↦ (1 : ℂ)) = {0} ∧
      convexHullCircumference (conjExpFreqSet q (fun _ : ℂ ↦ (1 : ℂ))) = 0 := by
  have h1 : (fun _ : ℂ ↦ (1 : ℂ)) = (Polynomial.C 1).eval := by ext z; simp
  have h0 : IsExpPolyOfOrderLe (q - 1) (fun _ : ℂ ↦ (1 : ℂ)) :=
    h1 ▸ isExpPolyOfOrderLe_polynomial_eval (q - 1) (Polynomial.C 1)
  have hd := eq_zero_and_expFreqSet_eq_of_sum_eq hq (f := fun _ : ℂ ↦ (1 : ℂ)) (W := ∅)
    (F₀ := fun _ ↦ 1) (F := fun _ _ ↦ 0) (by simp) h0
    (fun _ hw ↦ by simp at hw) (fun _ hw ↦ by simp at hw) (fun z ↦ by simp)
  have hc : conjExpFreqSet q (fun _ : ℂ ↦ (1 : ℂ)) = {0} := by
    ext w
    rw [mem_conjExpFreqSet_iff, hd.2.1, hd.2.2.1]
    simp [show (fun _ : ℂ ↦ (1 : ℂ)) ≠ 0 from fun h ↦ one_ne_zero (congr_fun h 0)]
  exact ⟨hc, by rw [hc, convexHullCircumference_singleton]⟩

/-- For `1 ≤ q` and `f ∈ Exp_q`, `conjExpFreqSet q (deriv f) ⊆ conjExpFreqSet q f`. -/
theorem conjExpFreqSet_deriv_subset {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) :
    conjExpFreqSet q (deriv f) ⊆ conjExpFreqSet q f := by
  intro w hw
  rw [mem_conjExpFreqSet_iff] at hw ⊢
  rcases hw with ⟨rfl, h0⟩ | hstar
  · refine Or.inl ⟨rfl, fun hf0 ↦ h0 ?_⟩
    rw [expMultiplier_deriv_zero hq hf, hf0]
    ext z; exact deriv_const z (0 : ℂ)
  · rw [expFreqSet_deriv hq hf] at hstar
    exact Or.inr hstar

/-- Unconditional logarithmic-derivative conjugate-frequency identity `W_{f'/f} = W_f`:
for `1 ≤ q` and `f ∈ Exp_q`, `conjExpFreqSet q (deriv f) ∪ conjExpFreqSet q f =
conjExpFreqSet q f`. -/
theorem conjExpFreqSet_deriv_union_self {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) :
    conjExpFreqSet q (deriv f) ∪ conjExpFreqSet q f = conjExpFreqSet q f :=
  Finset.union_eq_right.mpr (conjExpFreqSet_deriv_subset hq hf)

/-- Sharp characterization of `W_{f/f'} = W_{f'}`: for `1 ≤ q` and `f ∈ Exp_q`,
`conjExpFreqSet q f ∪ conjExpFreqSet q (deriv f) = conjExpFreqSet q (deriv f)` holds if and only
if `expMultiplier q f 0 = 0 ∨ deriv (expMultiplier q f 0) ≠ 0`. -/
theorem conjExpFreqSet_union_deriv_eq_iff {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) :
    conjExpFreqSet q f ∪ conjExpFreqSet q (deriv f) = conjExpFreqSet q (deriv f) ↔
      expMultiplier q f 0 = 0 ∨ deriv (expMultiplier q f 0) ≠ 0 := by
  constructor
  · intro heq
    have hsub : conjExpFreqSet q f ⊆ conjExpFreqSet q (deriv f) :=
      Finset.union_eq_right.mp heq
    exact (conjExpFreqSet_deriv_eq_iff hq hf).mp
      (Finset.Subset.antisymm (conjExpFreqSet_deriv_subset hq hf) hsub)
  · intro hor
    rw [(conjExpFreqSet_deriv_eq_iff hq hf).mpr hor, Finset.union_idempotent]

/-- Counterexample to unconditional `W_{f/f'} = W_{f'}`: for the normalized simple exponential
polynomial `f(z) = 1 + exp z`, `W_{f/f'} = {0, 1}` whereas `W_{f'} = {1}`, and their convex-hull
circumferences (`2` versus `0`) also differ. -/
theorem conjExpFreqSet_one_add_cexp_union_deriv_ne :
    let f : ℂ → ℂ := fun z ↦ 1 + Complex.exp z
    IsSimpleExpPoly f ∧ exactExpOrder f = 1 ∧
      conjExpFreqSet 1 f = {0, 1} ∧ conjExpFreqSet 1 (deriv f) = {1} ∧
      conjExpFreqSet 1 f ∪ conjExpFreqSet 1 (deriv f) ≠ conjExpFreqSet 1 (deriv f) ∧
      convexHullCircumference (conjExpFreqSet 1 f ∪ conjExpFreqSet 1 (deriv f)) ≠
        convexHullCircumference (conjExpFreqSet 1 (deriv f)) := by
  intro f
  have hd := order_one_decomp_of_sum (f := f) {1} ⟨1, by simp⟩ (by norm_num)
    (fun _ ↦ 1) (fun _ _ ↦ 1) (isExpPolyOfOrderLe_const 0 1)
    (fun _ _ ↦ isExpPolyOfOrderLe_const 0 1) (fun _ _ h0 ↦ one_ne_zero (congr_fun h0 0))
    (fun z ↦ by rw [Finset.sum_singleton]; simp [f])
  have hsimp : IsSimpleExpPoly f :=
    (isSimpleExpPoly_def f).mpr ⟨hd.1.isExpPoly, by omega, 0, fun w hw ↦ by
      rw [hd.2.1, hd.2.2.1, Finset.mem_singleton] at hw
      subst hw; exact ⟨1, one_pos, by simp⟩⟩
  have hstar1 : ∀ w : ℂ, star w = 1 ↔ w = 1 := fun w ↦ by
    rw [star_eq_iff_star_eq, star_one, eq_comm]
  have hWf : conjExpFreqSet 1 f = {0, 1} := by
    ext w
    rw [mem_conjExpFreqSet_iff, hd.2.2.1, hd.2.2.2, Finset.mem_singleton, hstar1]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl h0.1) Or.inr, fun h ↦ h.elim
      (fun hw0 ↦ Or.inl ⟨hw0, fun h0 ↦ one_ne_zero (congr_fun h0 0)⟩) Or.inr⟩
  have hWdf : conjExpFreqSet 1 (deriv f) = {1} := by
    ext w
    rw [mem_conjExpFreqSet_iff, expFreqSet_deriv le_rfl hd.1, expMultiplier_deriv_zero le_rfl hd.1,
      hd.2.2.1, hd.2.2.2, Finset.mem_singleton, hstar1]
    have hd0 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = 0 := by ext z; exact deriv_const z (1 : ℂ)
    simp [hd0]
  have hunion : conjExpFreqSet 1 f ∪ conjExpFreqSet 1 (deriv f) = {0, 1} := by
    rw [hWf, hWdf]; ext w; simp
  refine ⟨hsimp, hd.2.1, hWf, hWdf, ?_, ?_⟩
  · rw [hunion, hWdf]
    intro heq
    have h0 : (0 : ℂ) ∈ ({1} : Finset ℂ) := heq ▸ Finset.mem_insert_self 0 {1}
    norm_num at h0
  · rw [hunion, hWdf, convexHullCircumference_pair, convexHullCircumference_singleton]
    norm_num

end Papers.arxiv_2101_12473
