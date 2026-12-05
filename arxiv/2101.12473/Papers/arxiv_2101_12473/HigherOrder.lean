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

public import Papers.arxiv_2101_12473.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Higher-Order Differential Equations and Tohge's Identities

This module formalizes Section 4 of `arXiv:2101.12473` under standard Lean axioms:

* Third-order dual differential-equation families and auxiliary derivative identities for
  `orderTwoExample` (`exp(z^2) + 1`), including the counterexample at `z = 1` to the printed
  auxiliary display and its sharp second-derivative repair.
* Fourth-order dual differential-equation families and auxiliary derivative identities for
  `orderThreeExample` (`exp(z^3) + 1`), together with the third-order removable-singularity
  entire equation illustrating the fragility of Open Problem 2.
* Tohge's recursion polynomials `tohgeP` and Leibniz polynomials `tohgeQ` for `tohgeExpOne q`
  (`exp(z^q) + 1`), proving both differential identities, the exact diagonal formula, vanishing of
  every central odd-row polynomial `tohgeP q (2 * m + 1) (m + 1) = 0`, the complete nonvanishing
  characterization `tohgeP_ne_zero_iff`, and the resulting `(q + 1)`-st order parameterized
  differential-equation family.

## Source correspondence

Corresponds to `main.tex`:
* `main.tex:773-793` (Example 4.1, `\label{ex1}`, `\eqref{third-order-ex}`): `orderTwoExample`,
  `exactExpOrder_orderTwoExample`, `orderTwoExample_third_order_eq_one`,
  `orderTwoExample_third_order_eq_two`, `areDualExpPoly_orderTwoExample_coeffs`,
  `orderTwoExample_aux_identities`, `orderTwoExample_printed_aux_ne_zero`.
* `main.tex:795-814` (Example 4.2, `\label{ex2}`): `orderThreeExample`,
  `exactExpOrder_orderThreeExample`, `orderThreeExample_fourth_order_eqs`,
  `areDualExpPoly_orderThreeExample_coeffs`, `orderThreeExample_aux_identities`.
* `main.tex:826-830` (Open Problem 2 fragility equation): `fragilityOrderThreeCoeff`,
  `differentiable_fragilityOrderThreeCoeff`, `orderThreeExample_fragility_eq`.
* `main.tex:835-890` (Lemma 4.3, `\label{Tohge-lemma}`): `tohgeExpOne`, `tohgeP`, `tohgeQ`,
  `tohgeQ_eval_eq`, `tohgeQ_ne_zero`, `tohgeP_zero_ne_zero`, `tohgeP_diag_eq`,
  `tohgeP_one_one_eq_zero`, `tohgeP_diag_ne_zero_iff`, `tohgeP_central_eq_zero`,
  `tohgeP_ne_zero_iff`, `tohgeExpOne_mul_iteratedDeriv_eq_sum`,
  `tohgeExpOne_iteratedDeriv_succ_eq_sum`.
* `main.tex:892-905` (Example 4.4): `tohgeExpOne_family_identity`, `tohgeExpOne_family_ode`.
-/

public section

namespace Papers.arxiv_2101_12473

open Complex Polynomial Set Filter

/-! ### 1. General `exp(z^q) + 1` Carrier and Coefficient Duality -/

/-- The order-`q` exponential polynomial `exp(z^q) + 1`. -/
noncomputable def tohgeExpOne (q : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (z ^ q) + 1

/-- Unapplied definitional expansion of `tohgeExpOne`. -/
theorem tohgeExpOne_def (q : ℕ) :
    tohgeExpOne q = fun z ↦ Complex.exp (z ^ q) + 1 := by rfl

/-- Pointwise evaluation of `tohgeExpOne`. -/
@[simp, grind =]
theorem tohgeExpOne_apply (q : ℕ) (z : ℂ) :
    tohgeExpOne q z = Complex.exp (z ^ q) + 1 := by rfl

private lemma tohgeExpOne_decomp {q : ℕ} (hq : 1 ≤ q) :
    IsExpPolyOfOrderLe q (tohgeExpOne q) ∧ exactExpOrder (tohgeExpOne q) = q ∧
      expFreqSet q (tohgeExpOne q) = {1} := by
  have hd := eq_zero_and_expFreqSet_eq_of_sum_eq hq (f := tohgeExpOne q) (W := {1})
    (F₀ := fun _ ↦ 1) (F := fun _ _ ↦ 1) (by norm_num) (isExpPolyOfOrderLe_const (q - 1) 1)
    (fun _ _ ↦ isExpPolyOfOrderLe_const (q - 1) 1)
    (fun _ _ h0 ↦ one_ne_zero (congr_fun h0 0))
    (fun z ↦ by rw [Finset.sum_singleton, tohgeExpOne_apply]; simp [add_comm])
  exact ⟨hd.1, (exactExpOrder_eq_iff hd.1).mpr (Or.inr (hd.2.1 ▸ ⟨1, by simp⟩)), hd.2.1⟩

private lemma areDualExpPoly_tohgeExpOne_of_decomp {q : ℕ} (hq : 1 ≤ q) {F₀ H : ℂ → ℂ}
    (hF₀ : IsExpPolyOfOrderLe (q - 1) F₀) (hH : IsExpPolyOfOrderLe (q - 1) H) (hH_ne : H ≠ 0) :
    AreDualExpPoly (tohgeExpOne q) (fun z ↦ F₀ z + H z * Complex.exp (-z ^ q)) := by
  obtain ⟨hf_ep, hfo, hff⟩ := tohgeExpOne_decomp hq
  let A : ℂ → ℂ := fun z ↦ F₀ z + H z * Complex.exp (-z ^ q)
  have hdA := eq_zero_and_expFreqSet_eq_of_sum_eq hq (f := A) (W := {-1})
    (F₀ := F₀) (F := fun _ ↦ H) (by norm_num) hF₀ (fun _ _ ↦ hH) (fun _ _ ↦ hH_ne)
    (fun z ↦ by rw [Finset.sum_singleton]; simp [A])
  have hAo : exactExpOrder A = q :=
    (exactExpOrder_eq_iff hdA.1).mpr (Or.inr (hdA.2.1 ▸ ⟨-1, by simp⟩))
  refine (areDualExpPoly_def _ _).mpr ⟨hf_ep.isExpPoly, hdA.1.isExpPoly, by omega,
    hfo.trans hAo.symm, 0, fun w hw ↦ ?_, fun lam hlam ↦ ?_⟩
  · rw [hfo, hff, Finset.mem_singleton] at hw
    subst hw; exact ⟨1, one_pos, by simp⟩
  · rw [hAo, hdA.2.1, Finset.mem_singleton] at hlam
    subst hlam; exact ⟨1, one_pos, by simp [Complex.exp_pi_mul_I]⟩

/-! ### 2. Example 4.1: Order-2 Function `exp(z^2) + 1` and Third-Order Equations -/

/-- The order-`2` exponential polynomial `exp(z^2) + 1`. -/
noncomputable def orderTwoExample (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) + 1

/-- Unapplied definitional expansion of `orderTwoExample`. -/
theorem orderTwoExample_def :
    orderTwoExample = fun z ↦ Complex.exp (z ^ 2) + 1 := by rfl

/-- Pointwise evaluation of `orderTwoExample`. -/
@[simp, grind =]
theorem orderTwoExample_apply (z : ℂ) :
    orderTwoExample z = Complex.exp (z ^ 2) + 1 := by rfl

/-- `orderTwoExample` has exact exponential order `2`. -/
theorem exactExpOrder_orderTwoExample : exactExpOrder orderTwoExample = 2 :=
  (tohgeExpOne_decomp (q := 2) (by omega)).2.1

private lemma orderTwoExample_iteratedDerivs (z : ℂ) :
    deriv orderTwoExample z = 2 * z * Complex.exp (z ^ 2) ∧
      iteratedDeriv 2 orderTwoExample z = (2 + 4 * z ^ 2) * Complex.exp (z ^ 2) ∧
      iteratedDeriv 3 orderTwoExample z = (12 * z + 8 * z ^ 3) * Complex.exp (z ^ 2) := by
  have hd1 : ∀ w : ℂ, HasDerivAt orderTwoExample (2 * w * Complex.exp (w ^ 2)) w := fun w ↦ by
    rw [orderTwoExample_def]
    convert ((hasDerivAt_pow 2 w).cexp).add (hasDerivAt_const w (1 : ℂ)) using 1
    norm_num; ring
  have hf1 : deriv orderTwoExample = fun w ↦ 2 * w * Complex.exp (w ^ 2) :=
    funext fun w ↦ (hd1 w).deriv
  have hd2 : ∀ w : ℂ,
      HasDerivAt (deriv orderTwoExample) ((2 + 4 * w ^ 2) * Complex.exp (w ^ 2)) w := fun w ↦ by
    rw [hf1]
    convert ((hasDerivAt_id' w).const_mul (2 : ℂ)).mul ((hasDerivAt_pow 2 w).cexp) using 1
    norm_num; ring
  have hf2 : iteratedDeriv 2 orderTwoExample = fun w ↦ (2 + 4 * w ^ 2) * Complex.exp (w ^ 2) :=
    funext fun w ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, (hd2 w).deriv]
  have hd3 : HasDerivAt (iteratedDeriv 2 orderTwoExample)
      ((12 * z + 8 * z ^ 3) * Complex.exp (z ^ 2)) z := by
    rw [hf2]
    have hp : HasDerivAt (fun w : ℂ ↦ 2 + 4 * w ^ 2) (8 * z) z := by
      convert (hasDerivAt_const z (2 : ℂ)).add ((hasDerivAt_pow 2 z).const_mul 4) using 1
      norm_num; ring
    convert hp.mul ((hasDerivAt_pow 2 z).cexp) using 1
    norm_num; ring
  exact ⟨congr_fun hf1 z, congr_fun hf2 z, by rw [iteratedDeriv_succ, hd3.deriv]⟩

/-- First third-order differential equation solved by `orderTwoExample` (`exp(z^2) + 1`) for an
arbitrary complex function `H`. -/
theorem orderTwoExample_third_order_eq_one (H : ℂ → ℂ) (z : ℂ) :
    let f := orderTwoExample
    iteratedDeriv 3 f z + (1 + Complex.exp (-z ^ 2)) * H z * iteratedDeriv 2 f z -
      (6 + 4 * z ^ 2) * deriv f z - (2 + 4 * z ^ 2) * H z * f z = 0 := by
  intro f
  obtain ⟨hd1, hd2, hd3⟩ := orderTwoExample_iteratedDerivs z
  have hexp : Complex.exp (-z ^ 2) * Complex.exp (z ^ 2) = 1 := by rw [← Complex.exp_add]; simp
  dsimp only [f]
  rw [hd1, hd2, hd3, orderTwoExample_apply]
  linear_combination (2 + 4 * z ^ 2) * H z * hexp

/-- Second third-order differential equation solved by `orderTwoExample` (`exp(z^2) + 1`) for an
arbitrary complex function `H`. -/
theorem orderTwoExample_third_order_eq_two (H : ℂ → ℂ) (z : ℂ) :
    let f := orderTwoExample
    iteratedDeriv 3 f z - 2 * z * iteratedDeriv 2 f z +
      (H z - 4 + H z * Complex.exp (-z ^ 2)) * deriv f z - 2 * z * H z * f z = 0 := by
  intro f
  obtain ⟨hd1, hd2, hd3⟩ := orderTwoExample_iteratedDerivs z
  have hexp : Complex.exp (-z ^ 2) * Complex.exp (z ^ 2) = 1 := by rw [← Complex.exp_add]; simp
  dsimp only [f]
  rw [hd1, hd2, hd3, orderTwoExample_apply]
  linear_combination 2 * z * H z * hexp

/-- When `H` is a nonzero exponential polynomial of order at most `1`, both dominant third-order
coefficients `(1 + exp(-z^2)) * H z` and `H z - 4 + H z * exp(-z^2)` are dual to
`orderTwoExample`. -/
theorem areDualExpPoly_orderTwoExample_coeffs {H : ℂ → ℂ} (hH : IsExpPolyOfOrderLe 1 H)
    (hH_ne : H ≠ 0) :
    AreDualExpPoly orderTwoExample (fun z ↦ (1 + Complex.exp (-z ^ 2)) * H z) ∧
      AreDualExpPoly orderTwoExample (fun z ↦ H z - 4 + H z * Complex.exp (-z ^ 2)) := by
  have hd1 := areDualExpPoly_tohgeExpOne_of_decomp (q := 2) (by omega) hH hH hH_ne
  have hd2 := areDualExpPoly_tohgeExpOne_of_decomp (q := 2) (by omega)
    (hH.sub (isExpPolyOfOrderLe_const 1 4)) hH hH_ne
  have heq1 : (fun z ↦ H z + H z * Complex.exp (-z ^ 2)) =
      fun z ↦ (1 + Complex.exp (-z ^ 2)) * H z := by ext z; ring
  rw [heq1] at hd1
  exact ⟨hd1, hd2⟩

/-- Auxiliary derivative relations satisfied by `orderTwoExample` (`exp(z^2) + 1`), including the
repaired third-order homogeneous identity `f''' - 2 z f'' - 4 f' = 0`. -/
theorem orderTwoExample_aux_identities (z : ℂ) :
    let f := orderTwoExample
    z * iteratedDeriv 2 f z = (2 * z ^ 2 + 1) * deriv f z ∧
      iteratedDeriv 3 f z - 2 * z * iteratedDeriv 2 f z - 4 * deriv f z = 0 ∧
      (1 + Complex.exp (-z ^ 2)) * deriv f z - 2 * z * f z = 0 ∧
      (1 + Complex.exp (-z ^ 2)) * iteratedDeriv 2 f z - (2 + 4 * z ^ 2) * f z = 0 := by
  intro f
  obtain ⟨hd1, hd2, hd3⟩ := orderTwoExample_iteratedDerivs z
  have hexp : Complex.exp (-z ^ 2) * Complex.exp (z ^ 2) = 1 := by rw [← Complex.exp_add]; simp
  dsimp only [f]
  rw [hd1, hd2, hd3, orderTwoExample_apply]
  exact ⟨by ring, by ring, by linear_combination 2 * z * hexp,
    by linear_combination (2 + 4 * z ^ 2) * hexp⟩

/-- Counterexample at `z = 1` showing that the printed expression `f'''(z) - 2 z f'(z) - 4 f'(z)`
for `f = orderTwoExample` equals `8 * exp 1 ≠ 0` (confirming the missing prime on `f''`). -/
theorem orderTwoExample_printed_aux_ne_zero :
    iteratedDeriv 3 orderTwoExample 1 - 2 * (1 : ℂ) * deriv orderTwoExample 1 -
      4 * deriv orderTwoExample 1 ≠ 0 := by
  obtain ⟨hd1, -, hd3⟩ := orderTwoExample_iteratedDerivs 1
  rw [hd1, hd3]
  have hval : (12 * (1 : ℂ) + 8 * 1 ^ 3) * Complex.exp (1 ^ 2) -
      2 * 1 * (2 * 1 * Complex.exp (1 ^ 2)) -
      4 * (2 * 1 * Complex.exp (1 ^ 2)) = 8 * Complex.exp 1 := by norm_num; ring
  rw [hval]
  exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero 1)

/-! ### 3. Example 4.2 & Open Problem 2 Fragility: Order-3 Function `exp(z^3) + 1` -/

/-- The order-`3` exponential polynomial `exp(z^3) + 1`. -/
noncomputable def orderThreeExample (z : ℂ) : ℂ :=
  Complex.exp (z ^ 3) + 1

/-- Unapplied definitional expansion of `orderThreeExample`. -/
theorem orderThreeExample_def :
    orderThreeExample = fun z ↦ Complex.exp (z ^ 3) + 1 := by rfl

/-- Pointwise evaluation of `orderThreeExample`. -/
@[simp, grind =]
theorem orderThreeExample_apply (z : ℂ) :
    orderThreeExample z = Complex.exp (z ^ 3) + 1 := by rfl

/-- `orderThreeExample` has exact exponential order `3`. -/
theorem exactExpOrder_orderThreeExample : exactExpOrder orderThreeExample = 3 :=
  (tohgeExpOne_decomp (q := 3) (by omega)).2.1

private lemma orderThreeExample_iteratedDerivs (z : ℂ) :
    deriv orderThreeExample z = 3 * z ^ 2 * Complex.exp (z ^ 3) ∧
      iteratedDeriv 2 orderThreeExample z = (6 * z + 9 * z ^ 4) * Complex.exp (z ^ 3) ∧
      iteratedDeriv 3 orderThreeExample z =
        (6 + 54 * z ^ 3 + 27 * z ^ 6) * Complex.exp (z ^ 3) ∧
      iteratedDeriv 4 orderThreeExample z =
        (180 * z ^ 2 + 324 * z ^ 5 + 81 * z ^ 8) * Complex.exp (z ^ 3) := by
  have hd1 : ∀ w : ℂ, HasDerivAt orderThreeExample (3 * w ^ 2 * Complex.exp (w ^ 3)) w :=
    fun w ↦ by
      rw [orderThreeExample_def]
      convert ((hasDerivAt_pow 3 w).cexp).add (hasDerivAt_const w (1 : ℂ)) using 1
      norm_num; ring
  have hf1 : deriv orderThreeExample = fun w ↦ 3 * w ^ 2 * Complex.exp (w ^ 3) :=
    funext fun w ↦ (hd1 w).deriv
  have hd2 : ∀ w : ℂ, HasDerivAt (deriv orderThreeExample)
      ((6 * w + 9 * w ^ 4) * Complex.exp (w ^ 3)) w := fun w ↦ by
    rw [hf1]
    convert ((hasDerivAt_pow 2 w).const_mul 3).mul ((hasDerivAt_pow 3 w).cexp) using 1
    norm_num; ring
  have hf2 : iteratedDeriv 2 orderThreeExample =
      fun w ↦ (6 * w + 9 * w ^ 4) * Complex.exp (w ^ 3) :=
    funext fun w ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, (hd2 w).deriv]
  have hd3 : ∀ w : ℂ, HasDerivAt (iteratedDeriv 2 orderThreeExample)
      ((6 + 54 * w ^ 3 + 27 * w ^ 6) * Complex.exp (w ^ 3)) w := fun w ↦ by
    rw [hf2]
    have hp : HasDerivAt (fun x : ℂ ↦ 6 * x + 9 * x ^ 4) (6 + 36 * w ^ 3) w := by
      convert ((hasDerivAt_id' w).const_mul 6).add ((hasDerivAt_pow 4 w).const_mul 9) using 1
      norm_num; ring
    convert hp.mul ((hasDerivAt_pow 3 w).cexp) using 1
    norm_num; ring
  have hf3 : iteratedDeriv 3 orderThreeExample =
      fun w ↦ (6 + 54 * w ^ 3 + 27 * w ^ 6) * Complex.exp (w ^ 3) :=
    funext fun w ↦ by rw [iteratedDeriv_succ, (hd3 w).deriv]
  have hd4 : HasDerivAt (iteratedDeriv 3 orderThreeExample)
      ((180 * z ^ 2 + 324 * z ^ 5 + 81 * z ^ 8) * Complex.exp (z ^ 3)) z := by
    rw [hf3]
    have hp : HasDerivAt (fun x : ℂ ↦ 6 + 54 * x ^ 3 + 27 * x ^ 6)
        (162 * z ^ 2 + 162 * z ^ 5) z := by
      convert ((hasDerivAt_const z (6 : ℂ)).add ((hasDerivAt_pow 3 z).const_mul 54)).add
        ((hasDerivAt_pow 6 z).const_mul 27) using 1
      norm_num; ring
    convert hp.mul ((hasDerivAt_pow 3 z).cexp) using 1
    norm_num; ring
  exact ⟨congr_fun hf1 z, congr_fun hf2 z, congr_fun hf3 z,
    by rw [iteratedDeriv_succ, hd4.deriv]⟩

/-- All three fourth-order differential equations solved by `orderThreeExample` (`exp(z^3) + 1`)
for an arbitrary complex function `H`. -/
theorem orderThreeExample_fourth_order_eqs (H : ℂ → ℂ) (z : ℂ) :
    let f := orderThreeExample
    (iteratedDeriv 4 f z + (1 + Complex.exp (-z ^ 3)) * H z * iteratedDeriv 3 f z -
        9 * z ^ 4 * iteratedDeriv 2 f z - 30 * (2 + 3 * z ^ 3) * deriv f z -
        (6 + 54 * z ^ 3 + 27 * z ^ 6) * H z * f z = 0) ∧
      (iteratedDeriv 4 f z - 3 * z ^ 2 * iteratedDeriv 3 f z +
        (H z - 18 * z + H z * Complex.exp (-z ^ 3)) * iteratedDeriv 2 f z -
        18 * deriv f z - H z * (6 * z + 9 * z ^ 4) * f z = 0) ∧
      (iteratedDeriv 4 f z - 3 * z ^ 2 * iteratedDeriv 3 f z - 27 * z * iteratedDeriv 2 f z +
        (H z + 27 * z ^ 3 + H z * Complex.exp (-z ^ 3)) * deriv f z -
        3 * z ^ 2 * H z * f z = 0) := by
  intro f
  obtain ⟨hd1, hd2, hd3, hd4⟩ := orderThreeExample_iteratedDerivs z
  have hexp : Complex.exp (-z ^ 3) * Complex.exp (z ^ 3) = 1 := by rw [← Complex.exp_add]; simp
  dsimp only [f]
  rw [hd1, hd2, hd3, hd4, orderThreeExample_apply]
  exact ⟨by linear_combination (6 + 54 * z ^ 3 + 27 * z ^ 6) * H z * hexp,
    by linear_combination (6 * z + 9 * z ^ 4) * H z * hexp,
    by linear_combination 3 * z ^ 2 * H z * hexp⟩

/-- When `H` is a nonzero exponential polynomial of order at most `2`, all three dominant
fourth-order coefficients are dual to `orderThreeExample`. -/
theorem areDualExpPoly_orderThreeExample_coeffs {H : ℂ → ℂ} (hH : IsExpPolyOfOrderLe 2 H)
    (hH_ne : H ≠ 0) :
    AreDualExpPoly orderThreeExample (fun z ↦ (1 + Complex.exp (-z ^ 3)) * H z) ∧
      AreDualExpPoly orderThreeExample (fun z ↦ H z - 18 * z + H z * Complex.exp (-z ^ 3)) ∧
      AreDualExpPoly orderThreeExample
        (fun z ↦ H z + 27 * z ^ 3 + H z * Complex.exp (-z ^ 3)) := by
  have hp1 : IsExpPolyOfOrderLe 2 (fun z : ℂ ↦ 18 * z) :=
    (isExpPolyOfOrderLe_polynomial_eval 2 (Polynomial.C 18 * Polynomial.X)).congr fun z ↦ by simp
  have hp3 : IsExpPolyOfOrderLe 2 (fun z : ℂ ↦ 27 * z ^ 3) :=
    (isExpPolyOfOrderLe_polynomial_eval 2 (Polynomial.C 27 * Polynomial.X ^ 3)).congr
      fun z ↦ by simp
  have hd1 := areDualExpPoly_tohgeExpOne_of_decomp (q := 3) (by omega) hH hH hH_ne
  have hd2 := areDualExpPoly_tohgeExpOne_of_decomp (q := 3) (by omega) (hH.sub hp1) hH hH_ne
  have hd3 := areDualExpPoly_tohgeExpOne_of_decomp (q := 3) (by omega) (hH.add hp3) hH hH_ne
  have heq1 : (fun z ↦ H z + H z * Complex.exp (-z ^ 3)) =
      fun z ↦ (1 + Complex.exp (-z ^ 3)) * H z := by ext z; ring
  rw [heq1] at hd1
  exact ⟨hd1, hd2, hd3⟩

/-- Derivative recurrence relations and auxiliary identities satisfied by `orderThreeExample`. -/
theorem orderThreeExample_aux_identities (z : ℂ) :
    let f := orderThreeExample
    (z * iteratedDeriv 2 f z = (3 * z ^ 3 + 2) * deriv f z) ∧
      (z * iteratedDeriv 3 f z =
        (3 * z ^ 3 + 1) * iteratedDeriv 2 f z + 9 * z ^ 2 * deriv f z) ∧
      (iteratedDeriv 4 f z - 3 * z ^ 2 * iteratedDeriv 3 f z -
        18 * z * iteratedDeriv 2 f z - 18 * deriv f z = 0) ∧
      ((1 + Complex.exp (-z ^ 3)) * deriv f z - 3 * z ^ 2 * f z = 0) ∧
      ((1 + Complex.exp (-z ^ 3)) * iteratedDeriv 2 f z - (6 * z + 9 * z ^ 4) * f z = 0) ∧
      ((1 + Complex.exp (-z ^ 3)) * iteratedDeriv 3 f z -
        (6 + 54 * z ^ 3 + 27 * z ^ 6) * f z = 0) := by
  intro f
  obtain ⟨hd1, hd2, hd3, hd4⟩ := orderThreeExample_iteratedDerivs z
  have hexp : Complex.exp (-z ^ 3) * Complex.exp (z ^ 3) = 1 := by rw [← Complex.exp_add]; simp
  dsimp only [f]
  rw [hd1, hd2, hd3, hd4, orderThreeExample_apply]
  exact ⟨by ring, by ring, by ring, by linear_combination 3 * z ^ 2 * hexp,
    by linear_combination (6 * z + 9 * z ^ 4) * hexp,
    by linear_combination (6 + 54 * z ^ 3 + 27 * z ^ 6) * hexp⟩

/-- The entire removable-singularity coefficient `(exp(-z^3) - 1) / (2 z)` (`0` at `z = 0`)
appearing in the third-order equation for `exp(z^3) + 1`. -/
noncomputable def fragilityOrderThreeCoeff (z : ℂ) : ℂ :=
  if z = 0 then 0 else (Complex.exp (-z ^ 3) - 1) / (2 * z)

/-- Unapplied definitional expansion of `fragilityOrderThreeCoeff`. -/
theorem fragilityOrderThreeCoeff_def :
    fragilityOrderThreeCoeff =
      fun z ↦ if z = 0 then 0 else (Complex.exp (-z ^ 3) - 1) / (2 * z) := by rfl

/-- Pointwise evaluation of `fragilityOrderThreeCoeff`. -/
@[simp, grind =]
theorem fragilityOrderThreeCoeff_apply (z : ℂ) :
    fragilityOrderThreeCoeff z =
      if z = 0 then 0 else (Complex.exp (-z ^ 3) - 1) / (2 * z) := by rfl

/-- `fragilityOrderThreeCoeff` is entire (`Differentiable ℂ fragilityOrderThreeCoeff`). -/
theorem differentiable_fragilityOrderThreeCoeff : Differentiable ℂ fragilityOrderThreeCoeff := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ 3) - 1
  have hg_diff : Differentiable ℂ g :=
    (isExpPolyOfOrderLe_cexp_mul_pow (q := 3) (n := 3) (-1) le_rfl |>.congr
      (fun z ↦ by simp) |>.sub (isExpPolyOfOrderLe_const 3 1)).differentiable
  have hg_an : AnalyticOnNhd ℂ g Set.univ := hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hds_diff : Differentiable ℂ (dslope g 0) :=
    fun z ↦ ((hg_an.dslope 0) z trivial).differentiableAt
  have hg_deriv0 : deriv g 0 = 0 := by
    have hp : HasDerivAt (fun z : ℂ ↦ -z ^ 3) 0 0 := by
      convert (hasDerivAt_pow 3 (0 : ℂ)).neg using 1; simp
    have hd : HasDerivAt g 0 0 := by
      convert hp.cexp.sub (hasDerivAt_const (0 : ℂ) (1 : ℂ)) using 1; simp
    exact hd.deriv
  have heq : fragilityOrderThreeCoeff = fun z ↦ (1 / 2 : ℂ) * dslope g 0 z := by
    ext z
    rw [fragilityOrderThreeCoeff_apply]
    by_cases hz : z = 0
    · subst hz; simp [dslope_same, hg_deriv0]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, dslope_of_ne g hz, slope_def_field]
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero, sub_zero]
      dsimp only [g]
      field_simp [hz]
  rw [heq]
  exact hds_diff.const_mul (1 / 2 : ℂ)

/-- `orderThreeExample` (`exp(z^3) + 1`) solves the third-order linear differential equation with
entire coefficient `fragilityOrderThreeCoeff`. -/
theorem orderThreeExample_fragility_eq (z : ℂ) :
    let f := orderThreeExample
    iteratedDeriv 3 f z + fragilityOrderThreeCoeff z * iteratedDeriv 2 f z -
      3 * z * (3 * z ^ 3 + 5) * deriv f z -
      (3 / 2 : ℂ) * (3 * z ^ 3 + 2) * f z = 0 := by
  intro f
  obtain ⟨hd1, hd2, hd3, -⟩ := orderThreeExample_iteratedDerivs z
  dsimp only [f]
  rw [hd1, hd2, hd3, orderThreeExample_apply, fragilityOrderThreeCoeff_apply]
  by_cases hz : z = 0
  · subst hz; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
    have hquo : (Complex.exp (-z ^ 3) - 1) / (2 * z) *
        ((6 * z + 9 * z ^ 4) * Complex.exp (z ^ 3)) =
        (3 + 9 / 2 * z ^ 3) * (1 - Complex.exp (z ^ 3)) := by
      have hexp : Complex.exp (-z ^ 3) * Complex.exp (z ^ 3) = 1 := by
        rw [← Complex.exp_add]; simp
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero two_ne_zero hz)]
      linear_combination (6 * z + 9 * z ^ 4) * hexp
    rw [hquo]
    ring

/-! ### 4. Tohge's Lemma and `(q + 1)`-st Order Differential-Equation Family -/

/-- Tohge's doubly-indexed polynomial family `P_{j, k} ∈ ℂ[X]` associated with `exp(z^q) + 1`. -/
noncomputable def tohgeP (q : ℕ) : ℕ → ℕ → ℂ[X]
  | 0, 0 => Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1)
  | 0, _ + 1 => 0
  | j + 1, 0 =>
      (tohgeP q j 0).derivative + Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1) * tohgeP q j 0
  | j + 1, k + 1 =>
      if k = j then tohgeP q j j - Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1)
      else if k < j then
        (tohgeP q j (k + 1)).derivative +
          Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1) * tohgeP q j (k + 1) + tohgeP q j k
      else 0

/-- Base polynomial `tohgeP q 0 0 = q * X ^ (q - 1)`. -/
@[simp, grind =]
theorem tohgeP_zero_zero (q : ℕ) :
    tohgeP q 0 0 = Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1) := by rfl

/-- `tohgeP q j k = 0` whenever `j < k`. -/
theorem tohgeP_eq_zero_of_lt (q : ℕ) : ∀ {j k : ℕ}, j < k → tohgeP q j k = 0
  | 0, _ + 1, _ => by rfl
  | j + 1, k + 1, hlt => by
      change (if k = j then _ else if k < j then _ else 0) = 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Diagonal recurrence `tohgeP q (j + 1) (j + 1) = tohgeP q j j - q * X ^ (q - 1)`. -/
theorem tohgeP_succ_diag (q j : ℕ) :
    tohgeP q (j + 1) (j + 1) = tohgeP q j j - Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1) := by
  change (if j = j then _ else _) = _; simp

/-- Bottom recurrence `tohgeP q (j + 1) 0 = (tohgeP q j 0)' + q * X ^ (q - 1) * tohgeP q j 0`. -/
theorem tohgeP_succ_zero (q j : ℕ) :
    tohgeP q (j + 1) 0 =
      (tohgeP q j 0).derivative + Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1) * tohgeP q j 0 := by
  rfl

/-- Interior recurrence for `tohgeP q (j + 1) (k + 1)` when `k < j`. -/
theorem tohgeP_succ_succ_of_lt (q : ℕ) {j k : ℕ} (hkj : k < j) :
    tohgeP q (j + 1) (k + 1) =
      (tohgeP q j (k + 1)).derivative +
        Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1) * tohgeP q j (k + 1) + tohgeP q j k := by
  change (if k = j then _ else if k < j then _ else 0) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkj.ne, ite_eq_left_iff.mpr fun h ↦ absurd hkj h]

/-- Closed-form diagonal formula `tohgeP q j j = (1 - j) * q * X ^ (q - 1)`. -/
theorem tohgeP_diag_eq (q j : ℕ) :
    tohgeP q j j =
      Polynomial.C ((1 - (j : ℤ) : ℤ) : ℂ) * Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [tohgeP_succ_diag, ih]
    have hc : Polynomial.C ((1 - ((j + 1 : ℕ) : ℤ) : ℤ) : ℂ) =
        Polynomial.C ((1 - (j : ℤ) : ℤ) : ℂ) - 1 := by
      rw [← map_one Polynomial.C, ← map_sub]; congr 1; push_cast; ring
    rw [hc]; ring

/-- Counterexample to universal nonvanishing of `P_{j, k}`: `tohgeP q 1 1 = 0` for every `q`. -/
@[simp, grind =]
theorem tohgeP_one_one_eq_zero (q : ℕ) : tohgeP q 1 1 = 0 := by
  rw [tohgeP_diag_eq]; simp

private lemma poly_deriv_add_mul_ne_zero {M A : ℂ[X]} (hM : M ≠ 0) (hA : A ≠ 0) :
    A.derivative + M * A ≠ 0 := by
  intro hsum
  have heq : A.derivative = -(M * A) := eq_neg_of_add_eq_zero_left hsum
  rcases eq_or_ne A.natDegree 0 with h0 | hpos
  · have hAd : A.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
    rw [hAd] at heq
    exact mul_ne_zero hM hA (neg_eq_zero.mp heq.symm)
  · have hlt : A.derivative.natDegree < A.natDegree := Polynomial.natDegree_derivative_lt hpos
    have hge : A.natDegree ≤ (-(M * A)).natDegree := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul hM hA]; omega
    rw [heq] at hlt
    exact absurd hge (not_le_of_gt hlt)

/-- For `1 ≤ q`, `tohgeP q j 0 ≠ 0` for all `j : ℕ`. -/
theorem tohgeP_zero_ne_zero {q : ℕ} (hq : 1 ≤ q) (j : ℕ) : tohgeP q j 0 ≠ 0 := by
  have hM : Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1) ≠ 0 := fun h0 ↦ by
    have hv := congrArg (Polynomial.eval 1) h0; simp at hv; omega
  induction j with
  | zero => exact hM
  | succ j ih => rw [tohgeP_succ_zero]; exact poly_deriv_add_mul_ne_zero hM ih

/-- For `1 ≤ q`, `tohgeP q j j ≠ 0` if and only if `j ≠ 1`. -/
theorem tohgeP_diag_ne_zero_iff {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    tohgeP q j j ≠ 0 ↔ j ≠ 1 := by
  rw [tohgeP_diag_eq]
  refine ⟨fun hne hj1 ↦ by subst hj1; simp at hne, fun hj1 h0 ↦ ?_⟩
  have hv := congrArg (Polynomial.eval 1) h0
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one, Polynomial.eval_zero, mul_eq_zero, Int.cast_eq_zero,
    Nat.cast_eq_zero] at hv
  omega

private noncomputable def tohgeOp (q : ℕ) (A : ℂ[X]) : ℂ[X] :=
  A.derivative + Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1) * A

private lemma tohgeOp_C_mul (q : ℕ) (c : ℂ) (A : ℂ[X]) :
    tohgeOp q (Polynomial.C c * A) = Polynomial.C c * tohgeOp q A := by
  simp only [tohgeOp, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  ring

private lemma iterate_tohgeOp_ne_zero {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (tohgeOp q)^[n] (Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1)) ≠ 0 := by
  have hM : Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1) ≠ 0 := fun h0 ↦ by
    have hv := congrArg (Polynomial.eval 1) h0; simp at hv; omega
  induction n with
  | zero => exact hM
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact poly_deriv_add_mul_ne_zero hM ih

private def tohgeCoeff : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | j + 1, k + 1 =>
      if k = j then tohgeCoeff j j - 1
      else if k < j then tohgeCoeff j (k + 1) + tohgeCoeff j k
      else 0

private lemma tohgeCoeff_eq_zero_of_lt : ∀ {j k : ℕ}, j < k → tohgeCoeff j k = 0
  | 0, _ + 1, _ => rfl
  | j + 1, k + 1, hlt => by
      change (if k = j then _ else if k < j then _ else 0) = 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma tohgeCoeff_diag (j : ℕ) : tohgeCoeff j j = 1 - (j : ℤ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (if j = j then tohgeCoeff j j - 1 else _) = _
    rw [ite_eq_left rfl, ih]; push_cast; ring

private lemma tohgeCoeff_one {j : ℕ} (hj : 1 ≤ j) : tohgeCoeff j 1 = (j : ℤ) - 1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_ne j 0 with rfl | hj0
    · decide
    · change (if 0 = j then _ else if 0 < j then tohgeCoeff j 1 + tohgeCoeff j 0 else 0) = _
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ih (by omega)]
      have h0 : tohgeCoeff j 0 = 1 := by cases j with | zero => omega | succ m => rfl
      rw [h0]; push_cast; ring

private lemma tohgeCoeff_antisymm (j : ℕ) :
    ∀ {k : ℕ}, 1 ≤ k → k ≤ j → tohgeCoeff j (j + 1 - k) = -tohgeCoeff j k := by
  induction j with
  | zero => intro k hk1 hk0; omega
  | succ j ih =>
    intro k hk1 hkj
    rcases eq_or_ne k 1 with rfl | hk_ne1
    · have hsub : j + 1 + 1 - 1 = j + 1 := by omega
      rw [hsub, tohgeCoeff_diag, tohgeCoeff_one (by omega)]
      push_cast; ring
    · rcases eq_or_ne k (j + 1) with rfl | hk_nej
      · have hsub : j + 1 + 1 - (j + 1) = 1 := by omega
        rw [hsub, tohgeCoeff_diag, tohgeCoeff_one (by omega)]
        push_cast; ring
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        have hm1 : 1 ≤ m := by omega
        have hmj : m < j := by omega
        have hsub : j + 1 + 1 - (m + 1) = (j - m) + 1 := by omega
        rw [hsub]
        have hlhs : tohgeCoeff (j + 1) ((j - m) + 1) =
            tohgeCoeff j ((j - m) + 1) + tohgeCoeff j (j - m) := by
          change (if j - m = j then _ else if j - m < j then _ else 0) = _
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        have hrhs : tohgeCoeff (j + 1) (m + 1) = tohgeCoeff j (m + 1) + tohgeCoeff j m := by
          change (if m = j then _ else if m < j then _ else 0) = _
          rw [ite_eq_right (by omega), ite_eq_left hmj]
        rw [hlhs, hrhs]
        have h1 : tohgeCoeff j ((j - m) + 1) = -tohgeCoeff j m := by
          have ha := ih (k := m) hm1 (by omega)
          rwa [show j + 1 - m = j - m + 1 by omega] at ha
        have h2 : tohgeCoeff j (j - m) = -tohgeCoeff j (m + 1) := by
          have ha := ih (k := m + 1) (by omega) (by omega)
          rwa [show j + 1 - (m + 1) = j - m by omega] at ha
        rw [h1, h2]; ring

private lemma tohgeCoeff_central_eq_zero (m : ℕ) : tohgeCoeff (2 * m + 1) (m + 1) = 0 := by
  have h := tohgeCoeff_antisymm (2 * m + 1) (k := m + 1) (by omega) (by omega)
  have hsub : 2 * m + 1 + 1 - (m + 1) = m + 1 := by omega
  rw [hsub] at h
  omega

private lemma tohgeCoeff_pos_of_two_mul_lt (j : ℕ) :
    ∀ {k : ℕ}, 2 * k < j + 1 → 0 < tohgeCoeff j k := by
  induction j with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; decide
  | succ j ih =>
    intro k hk
    cases k with
    | zero => change (0 : ℤ) < 1; norm_num
    | succ m =>
      have hmj : m < j := by omega
      have hrec : tohgeCoeff (j + 1) (m + 1) = tohgeCoeff j (m + 1) + tohgeCoeff j m := by
        change (if m = j then _ else if m < j then _ else 0) = _
        rw [ite_eq_right (by omega), ite_eq_left hmj]
      rw [hrec]
      have hpm : 0 < tohgeCoeff j m := ih (by omega)
      rcases lt_or_eq_of_le (show 2 * (m + 1) ≤ j + 1 by omega) with hlt | heq
      · linarith [ih hlt]
      · have hzero : tohgeCoeff j (m + 1) = 0 := by
          have ha := tohgeCoeff_antisymm j (k := m + 1) (by omega) (by omega)
          have hsub : j + 1 - (m + 1) = m + 1 := by omega
          rw [hsub] at ha; omega
        omega

private lemma tohgeP_eq_C_tohgeCoeff_mul_iterate (q : ℕ) (j : ℕ) :
    ∀ k : ℕ, tohgeP q j k =
      Polynomial.C ((tohgeCoeff j k : ℤ) : ℂ) *
        (tohgeOp q)^[j - k] (Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1)) := by
  induction j with
  | zero =>
    intro k
    cases k with
    | zero => simp [tohgeCoeff]
    | succ k => change (0 : ℂ[X]) = _; simp [tohgeCoeff]
  | succ j ih =>
    intro k
    cases k with
    | zero =>
      rw [tohgeP_succ_zero, ih 0]
      change tohgeOp q _ = _
      have hc0 : tohgeCoeff j 0 = 1 := by cases j <;> rfl
      have hc1 : tohgeCoeff (j + 1) 0 = 1 := rfl
      rw [hc0, hc1, tohgeOp_C_mul]
      simp [Function.iterate_succ_apply']
    | succ k =>
      rcases lt_trichotomy k j with hkj | rfl | hjk
      · rw [tohgeP_succ_succ_of_lt q hkj, ih (k + 1), ih k]
        have hrec : tohgeCoeff (j + 1) (k + 1) = tohgeCoeff j (k + 1) + tohgeCoeff j k := by
          change (if k = j then _ else if k < j then _ else 0) = _
          rw [ite_eq_right hkj.ne, ite_eq_left hkj]
        have hsub : (j - (k + 1)).succ = j - k := by omega
        have hsub' : j + 1 - (k + 1) = j - k := by omega
        have hterm :
            (Polynomial.C ((tohgeCoeff j (k + 1) : ℤ) : ℂ) *
              (tohgeOp q)^[j - (k + 1)] (Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1))).derivative
              + Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1) *
              (Polynomial.C ((tohgeCoeff j (k + 1) : ℤ) : ℂ) *
                (tohgeOp q)^[j - (k + 1)] (Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1))) =
              Polynomial.C ((tohgeCoeff j (k + 1) : ℤ) : ℂ) *
                (tohgeOp q)^[j - k] (Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1)) := by
          change tohgeOp q _ = _
          rw [tohgeOp_C_mul, ← Function.iterate_succ_apply' (tohgeOp q), hsub]
        rw [hterm, hsub', hrec, Int.cast_add, map_add, add_mul]
      · rw [tohgeP_diag_eq, tohgeCoeff_diag, Nat.sub_self, Function.iterate_zero_apply]
        ring
      · rw [tohgeP_eq_zero_of_lt q (by omega : j + 1 < k + 1),
          tohgeCoeff_eq_zero_of_lt (by omega : j + 1 < k + 1)]
        simp

/-- Every central odd-row polynomial in Lemma 4.3 (`\label{Tohge-lemma}`, `main.tex:844`) vanishes
identically: `tohgeP q (2 * m + 1) (m + 1) = 0` for all `q, m : ℕ` (including `P_{1,1} = 0`,
`P_{3,2} = 0`, `P_{5,3} = 0`, ...). -/
@[simp, grind =]
theorem tohgeP_central_eq_zero (q m : ℕ) : tohgeP q (2 * m + 1) (m + 1) = 0 := by
  rw [tohgeP_eq_C_tohgeCoeff_mul_iterate, tohgeCoeff_central_eq_zero]
  simp

/-- Complete nonvanishing characterization for Tohge's polynomials (`main.tex:844`): for `1 ≤ q`,
`tohgeP q j k ≠ 0` if and only if `k ≤ j` and `(j, k)` is not a central odd-row entry
`(2 * m + 1, m + 1)`. -/
theorem tohgeP_ne_zero_iff {q : ℕ} (hq : 1 ≤ q) (j k : ℕ) :
    tohgeP q j k ≠ 0 ↔ k ≤ j ∧ ¬ (Odd j ∧ 2 * k = j + 1) := by
  rw [tohgeP_eq_C_tohgeCoeff_mul_iterate]
  have hit : (tohgeOp q)^[j - k] (Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1)) ≠ 0 :=
    iterate_tohgeOp_ne_zero hq (j - k)
  constructor
  · intro hne
    have hc : tohgeCoeff j k ≠ 0 := fun h0 ↦ hne (by simp [h0])
    refine ⟨by_contra fun hgt ↦ hc (tohgeCoeff_eq_zero_of_lt (by omega)), ?_⟩
    rintro ⟨⟨m, rfl⟩, heq⟩
    have hk : k = m + 1 := by omega
    subst hk
    exact hc (tohgeCoeff_central_eq_zero m)
  · rintro ⟨hkj, hnot⟩ h0
    have hc : tohgeCoeff j k = 0 := by
      rcases mul_eq_zero.mp h0 with hC | hOp
      · exact Int.cast_eq_zero.mp (Polynomial.C_eq_zero.mp hC)
      · exact absurd hOp hit
    rcases lt_trichotomy (2 * k) (j + 1) with hlt | heq | hgt
    · exact absurd hc (ne_of_gt (tohgeCoeff_pos_of_two_mul_lt j hlt))
    · refine hnot ⟨⟨k - 1, by omega⟩, heq⟩
    · have hk1 : 1 ≤ k := by omega
      have ha := tohgeCoeff_antisymm j hk1 hkj
      have hpos : 0 < tohgeCoeff j (j + 1 - k) := tohgeCoeff_pos_of_two_mul_lt j (by omega)
      omega

private noncomputable def tohgeNegExpPoly (q : ℕ) : ℕ → ℂ[X]
  | 0 => 1
  | m + 1 =>
      (tohgeNegExpPoly q m).derivative -
        Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1) * tohgeNegExpPoly q m

private lemma iteratedDeriv_cexp_neg_pow (q m : ℕ) (z : ℂ) :
    iteratedDeriv m (fun w : ℂ ↦ Complex.exp (-w ^ q)) z =
      (tohgeNegExpPoly q m).eval z * Complex.exp (-z ^ q) := by
  induction m generalizing z with
  | zero => simp [tohgeNegExpPoly]
  | succ m ih =>
    have hfn : iteratedDeriv m (fun w : ℂ ↦ Complex.exp (-w ^ q)) =
        fun w ↦ (tohgeNegExpPoly q m).eval w * Complex.exp (-w ^ q) := funext ih
    rw [iteratedDeriv_succ, hfn]
    have hpow : HasDerivAt (fun w : ℂ ↦ -w ^ q) (-(q : ℂ) * z ^ (q - 1)) z := by
      convert (hasDerivAt_pow q z).neg using 1; ring
    have hdE : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w ^ q))
        ((-(q : ℂ) * z ^ (q - 1)) * Complex.exp (-z ^ q)) z := by
      convert hpow.cexp using 1; ring
    have hd_prod : HasDerivAt
        (fun w ↦ (tohgeNegExpPoly q m).eval w * Complex.exp (-w ^ q))
        ((tohgeNegExpPoly q m).derivative.eval z * Complex.exp (-z ^ q) +
          (tohgeNegExpPoly q m).eval z * (-(q : ℂ) * z ^ (q - 1) * Complex.exp (-z ^ q))) z :=
      (tohgeNegExpPoly q m).hasDerivAt z |>.mul hdE
    rw [hd_prod.deriv]
    simp only [tohgeNegExpPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring

/-- Tohge's polynomial family `Q_ℓ ∈ ℂ[X]` (`1 ≤ ℓ ≤ q`) expressing `f^{(q + 1)}` in terms of
`f', …, f^{(q)}` for `f(z) = exp(z^q) + 1`. -/
noncomputable def tohgeQ (q ℓ : ℕ) : ℂ[X] :=
  -Polynomial.C ((q.choose (ℓ - 1) : ℕ) : ℂ) * tohgeNegExpPoly q (q - ℓ + 1)

/-- Explicit Leibniz formula for `tohgeQ`:
`(tohgeQ q ℓ).eval z = -C(q, ℓ - 1) * (exp(-z^q))^{(q - ℓ + 1)} * exp(z^q)`. -/
theorem tohgeQ_eval_eq (q ℓ : ℕ) (z : ℂ) :
    (tohgeQ q ℓ).eval z =
      -((q.choose (ℓ - 1) : ℕ) : ℂ) *
        iteratedDeriv (q - ℓ + 1) (fun w : ℂ ↦ Complex.exp (-w ^ q)) z *
        Complex.exp (z ^ q) := by
  rw [iteratedDeriv_cexp_neg_pow q]
  have hexp : Complex.exp (-z ^ q) * Complex.exp (z ^ q) = 1 := by rw [← Complex.exp_add]; simp
  simp only [tohgeQ, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
  linear_combination
    ((q.choose (ℓ - 1) : ℕ) : ℂ) * (tohgeNegExpPoly q (q - ℓ + 1)).eval z * hexp

/-- For `1 ≤ q` and `ℓ ∈ [1, q]`, `tohgeQ q ℓ` is a nonzero polynomial. -/
theorem tohgeQ_ne_zero {q ℓ : ℕ} (hq : 1 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q) :
    tohgeQ q ℓ ≠ 0 := by
  have hM : -(Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1)) ≠ 0 := fun h0 ↦ by
    have hv := congrArg (Polynomial.eval 1) (neg_eq_zero.mp h0); simp at hv; omega
  have hR : ∀ m : ℕ, tohgeNegExpPoly q m ≠ 0 := fun m ↦ by
    induction m with
    | zero => exact one_ne_zero
    | succ m ih =>
      change (tohgeNegExpPoly q m).derivative -
          Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1) * tohgeNegExpPoly q m ≠ 0
      rw [sub_eq_add_neg, ← neg_mul]
      exact poly_deriv_add_mul_ne_zero hM ih
  have hch : -Polynomial.C ((q.choose (ℓ - 1) : ℕ) : ℂ) ≠ 0 := by
    rw [neg_ne_zero, Polynomial.C_ne_zero, Nat.cast_ne_zero]
    exact (Nat.choose_pos (by omega)).ne'
  exact mul_ne_zero hch (hR _)

/-- Tohge's first identity: for `1 ≤ q` and `f(z) = exp(z^q) + 1`,
`(1 + exp(-z^q)) * f^{(j + 1)}(z) = ∑_{k = 0}^j P_{j, k}(z) f^{(k)}(z)`. -/
theorem tohgeExpOne_mul_iteratedDeriv_eq_sum {q : ℕ} (hq : 1 ≤ q) (j : ℕ) (z : ℂ) :
    (1 + Complex.exp (-z ^ q)) * iteratedDeriv (j + 1) (tohgeExpOne q) z =
      ∑ k ∈ Finset.Iic j, (tohgeP q j k).eval z * iteratedDeriv k (tohgeExpOne q) z := by
  let f := tohgeExpOne q
  have hdf_iter : ∀ (k : ℕ) (w : ℂ),
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f w) w := fun k w ↦ by
    have hcd : ContDiff ℂ ((k + 1 : ℕ) : WithTop ℕ∞) f :=
      (tohgeExpOne_decomp hq).1.differentiable.contDiff
    have hdiff := hcd.differentiable_iteratedDeriv k (by norm_cast; omega)
    simpa only [iteratedDeriv_succ] using (hdiff w).hasDerivAt
  induction j generalizing z with
  | zero =>
    have hd1 : HasDerivAt (tohgeExpOne q) ((q : ℂ) * z ^ (q - 1) * Complex.exp (z ^ q)) z := by
      rw [tohgeExpOne_def]
      convert ((hasDerivAt_pow q z).cexp).add (hasDerivAt_const z (1 : ℂ)) using 1; ring
    have hexp : Complex.exp (-z ^ q) * Complex.exp (z ^ q) = 1 := by rw [← Complex.exp_add]; simp
    rw [show Finset.Iic 0 = ({0} : Finset ℕ) from rfl, Finset.sum_singleton,
      iteratedDeriv_one, hd1.deriv, iteratedDeriv_zero]
    simp only [tohgeP_zero_zero, tohgeExpOne_apply, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination (q : ℂ) * z ^ (q - 1) * hexp
  | succ j ih =>
    have hpow : HasDerivAt (fun w : ℂ ↦ -w ^ q) (-(q : ℂ) * z ^ (q - 1)) z := by
      convert (hasDerivAt_pow q z).neg using 1; ring
    have hdE : HasDerivAt (fun w : ℂ ↦ 1 + Complex.exp (-w ^ q))
        (-(q : ℂ) * z ^ (q - 1) * Complex.exp (-z ^ q)) z := by
      convert (hasDerivAt_const z (1 : ℂ)).add hpow.cexp using 1; ring
    have hlhs : HasDerivAt (fun w ↦ (1 + Complex.exp (-w ^ q)) * iteratedDeriv (j + 1) f w)
        (-(q : ℂ) * z ^ (q - 1) * Complex.exp (-z ^ q) * iteratedDeriv (j + 1) f z +
          (1 + Complex.exp (-z ^ q)) * iteratedDeriv (j + 2) f z) z :=
      hdE.mul (hdf_iter (j + 1) z)
    have hrhs : HasDerivAt
        (fun w ↦ ∑ k ∈ Finset.Iic j, (tohgeP q j k).eval w * iteratedDeriv k f w)
        (∑ k ∈ Finset.Iic j,
          (((tohgeP q j k).derivative).eval z * iteratedDeriv k f z +
            (tohgeP q j k).eval z * iteratedDeriv (k + 1) f z)) z :=
      HasDerivAt.fun_sum fun k _ ↦ ((tohgeP q j k).hasDerivAt z).mul (hdf_iter k z)
    have heq_fn : (fun w ↦ (1 + Complex.exp (-w ^ q)) * iteratedDeriv (j + 1) f w) =
        fun w ↦ ∑ k ∈ Finset.Iic j, (tohgeP q j k).eval w * iteratedDeriv k f w := funext ih
    rw [heq_fn] at hlhs
    have hderiv_eq := hlhs.unique hrhs
    rw [Finset.sum_add_distrib] at hderiv_eq
    have hrearr : (1 + Complex.exp (-z ^ q)) * iteratedDeriv (j + 2) f z =
        (q : ℂ) * z ^ (q - 1) * ((1 + Complex.exp (-z ^ q)) * iteratedDeriv (j + 1) f z) -
          (q : ℂ) * z ^ (q - 1) * iteratedDeriv (j + 1) f z +
          (∑ k ∈ Finset.Iic j, ((tohgeP q j k).derivative).eval z * iteratedDeriv k f z) +
          ∑ k ∈ Finset.Iic j, (tohgeP q j k).eval z * iteratedDeriv (k + 1) f z := by
      linear_combination hderiv_eq
    rw [ih z, Finset.mul_sum] at hrearr
    change (1 + Complex.exp (-z ^ q)) * iteratedDeriv (j + 2) f z =
      ∑ k ∈ Finset.Iic (j + 1), (tohgeP q (j + 1) k).eval z * iteratedDeriv k f z
    rw [hrearr]
    have hsplit_top : Finset.Iic (j + 1) = insert (j + 1) (Finset.Iic j) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    have hsplit_bot : Finset.Iic j = insert 0 (Finset.Icc 1 j) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
    have himg : (Finset.Iic j).image (· + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext k; simp only [Finset.mem_image, Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
      exact ⟨fun ⟨a, _, _⟩ ↦ by omega, fun _ ↦ ⟨k - 1, by omega, by omega⟩⟩
    have hshift : (∑ k ∈ Finset.Iic j, (tohgeP q j k).eval z * iteratedDeriv (k + 1) f z) =
        (tohgeP q j j).eval z * iteratedDeriv (j + 1) f z +
          ∑ k ∈ Finset.Icc 1 j, (tohgeP q j (k - 1)).eval z * iteratedDeriv k f z := by
      have h1 : (∑ k ∈ Finset.Iic j, (tohgeP q j k).eval z * iteratedDeriv (k + 1) f z) =
          ∑ m ∈ (Finset.Iic j).image (· + 1),
            (tohgeP q j (m - 1)).eval z * iteratedDeriv m f z := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]; simp
      rw [h1, himg, Finset.sum_insert (by simp)]; simp
    rw [hshift, hsplit_top, Finset.sum_insert (by simp), hsplit_bot,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hmid :
        (∑ k ∈ Finset.Icc 1 j,
            (q : ℂ) * z ^ (q - 1) * ((tohgeP q j k).eval z * iteratedDeriv k f z)) +
          (∑ k ∈ Finset.Icc 1 j, ((tohgeP q j k).derivative).eval z * iteratedDeriv k f z) +
          (∑ k ∈ Finset.Icc 1 j, (tohgeP q j (k - 1)).eval z * iteratedDeriv k f z) =
          ∑ k ∈ Finset.Icc 1 j, (tohgeP q (j + 1) k).eval z * iteratedDeriv k f z := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk1, hkj⟩ := Finset.mem_Icc.mp hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [tohgeP_succ_succ_of_lt q (by omega : m < j)]
      simp only [Nat.add_sub_cancel, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [tohgeP_succ_diag, tohgeP_succ_zero]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination hmid

/-- Tohge's second identity: for `1 ≤ q` and `f(z) = exp(z^q) + 1`,
`f^{(q + 1)}(z) = ∑_{ℓ = 1}^q Q_ℓ(z) f^{(ℓ)}(z)`. -/
theorem tohgeExpOne_iteratedDeriv_succ_eq_sum {q : ℕ} (hq : 1 ≤ q) (z : ℂ) :
    iteratedDeriv (q + 1) (tohgeExpOne q) z =
      ∑ ℓ ∈ Finset.Icc 1 q, (tohgeQ q ℓ).eval z * iteratedDeriv ℓ (tohgeExpOne q) z := by
  let f := tohgeExpOne q
  let g : ℂ → ℂ := fun w ↦ Complex.exp (-w ^ q)
  have hdf_cd : ContDiff ℂ (q : WithTop ℕ∞) (deriv f) :=
    ((tohgeExpOne_decomp hq).1.deriv.differentiable).contDiff
  have hg_cd : ContDiff ℂ (q : WithTop ℕ∞) g :=
    (isExpPolyOfOrderLe_cexp_mul_pow (q := q) (n := q) (-1) le_rfl |>.congr
      (fun w ↦ by simp [g]) |>.differentiable).contDiff
  have hprod : deriv f * g = fun w : ℂ ↦ (q : ℂ) * w ^ (q - 1) := by
    ext w
    have hd1 : HasDerivAt f ((q : ℂ) * w ^ (q - 1) * Complex.exp (w ^ q)) w := by
      dsimp only [f]; rw [tohgeExpOne_def]
      convert ((hasDerivAt_pow q w).cexp).add (hasDerivAt_const w (1 : ℂ)) using 1; ring
    simp only [Pi.mul_apply, hd1.deriv, g, mul_assoc, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, mul_one]
  have hzero : iteratedDeriv q (deriv f * g) z = 0 := by
    rw [hprod, iteratedDeriv_const_mul_field, iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : q - 1 < q)]
    simp
  have hleib := iteratedDeriv_mul (x := z) (n := q) hdf_cd.contDiffAt hg_cd.contDiffAt
  rw [hzero, Finset.sum_range_succ] at hleib
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
    ← iteratedDeriv_succ'] at hleib
  have hexp : g z * Complex.exp (z ^ q) = 1 := by dsimp only [g]; rw [← Complex.exp_add]; simp
  have hmul := congrArg (· * Complex.exp (z ^ q)) hleib
  simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
  have htop : iteratedDeriv (q + 1) f z * g z * Complex.exp (z ^ q) =
      iteratedDeriv (q + 1) f z := by linear_combination iteratedDeriv (q + 1) f z * hexp
  rw [htop] at hmul
  have himg : Finset.Icc 1 q = (Finset.range q).image (· + 1) := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hle⟩ ↦ ⟨ℓ - 1, by omega, by omega⟩, fun ⟨i, hi, heq⟩ ↦ by omega⟩
  rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hsum_eq : ∑ i ∈ Finset.range q,
      (tohgeQ q (i + 1)).eval z * iteratedDeriv (i + 1) f z =
      -(∑ i ∈ Finset.range q,
        (q.choose i : ℂ) * iteratedDeriv (i + 1) f z *
          iteratedDeriv (q - i) g z * Complex.exp (z ^ q)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiq : i < q := Finset.mem_range.mp hi
    rw [tohgeQ_eval_eq q (i + 1) z]
    have hsub : q - (i + 1) + 1 = q - i := by omega
    simp only [Nat.add_sub_cancel, hsub, g]; ring
  rw [hsum_eq]
  linear_combination -hmul

/-- Combined identity for `tohgeExpOne q` (`1 ≤ j ≤ q`) and any complex function `H`. -/
theorem tohgeExpOne_family_identity {q j : ℕ} (hq : 1 ≤ q) (hj1 : 1 ≤ j) (H : ℂ → ℂ) (z : ℂ) :
    let f := tohgeExpOne q
    iteratedDeriv (q + 1) f z -
        ∑ ℓ ∈ Finset.Icc 1 q, (tohgeQ q ℓ).eval z * iteratedDeriv ℓ f z =
      H z * ((1 + Complex.exp (-z ^ q)) * iteratedDeriv j f z -
        ∑ k ∈ Finset.Iic (j - 1), (tohgeP q (j - 1) k).eval z * iteratedDeriv k f z) := by
  intro f
  have h1 := tohgeExpOne_iteratedDeriv_succ_eq_sum hq z
  have h2 := tohgeExpOne_mul_iteratedDeriv_eq_sum hq (j - 1) z
  rw [Nat.sub_add_cancel hj1] at h2
  dsimp only [f]
  rw [h1, h2, sub_self, sub_self, mul_zero]

/-- Explicit `(q + 1)`-st order linear differential equation solved by `tohgeExpOne q`
(`exp(z^q) + 1`) for every `1 ≤ j ≤ q` and arbitrary function `H : ℂ → ℂ`. -/
theorem tohgeExpOne_family_ode {q j : ℕ} (hq : 1 ≤ q) (hj1 : 1 ≤ j) (hjq : j ≤ q)
    (H : ℂ → ℂ) (z : ℂ) :
    let f := tohgeExpOne q
    iteratedDeriv (q + 1) f z -
      (∑ ℓ ∈ Finset.Icc (j + 1) q, (tohgeQ q ℓ).eval z * iteratedDeriv ℓ f z) -
      ((1 + Complex.exp (-z ^ q)) * H z + (tohgeQ q j).eval z) * iteratedDeriv j f z +
      (∑ ℓ ∈ Finset.Icc 1 (j - 1),
        ((tohgeP q (j - 1) ℓ).eval z * H z - (tohgeQ q ℓ).eval z) * iteratedDeriv ℓ f z) +
      (tohgeP q (j - 1) 0).eval z * H z * f z = 0 := by
  intro f
  have hid := tohgeExpOne_family_identity hq hj1 H z
  have hsplit_Q : (∑ ℓ ∈ Finset.Icc 1 q, (tohgeQ q ℓ).eval z * iteratedDeriv ℓ f z) =
      (∑ ℓ ∈ Finset.Icc 1 (j - 1), (tohgeQ q ℓ).eval z * iteratedDeriv ℓ f z) +
        (tohgeQ q j).eval z * iteratedDeriv j f z +
        ∑ ℓ ∈ Finset.Icc (j + 1) q, (tohgeQ q ℓ).eval z * iteratedDeriv ℓ f z := by
    have hs1 : Finset.Icc 1 q = Finset.Icc 1 j ∪ Finset.Icc (j + 1) q := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 j) (Finset.Icc (j + 1) q) := by
      rw [Finset.disjoint_left]; intro ℓ h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hs2 : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs1, Finset.sum_union hdisj, hs2, Finset.sum_insert (by simp; omega), add_comm
      ((tohgeQ q j).eval z * iteratedDeriv j f z)]
  have hsplit_P : (∑ k ∈ Finset.Iic (j - 1), (tohgeP q (j - 1) k).eval z * iteratedDeriv k f z) =
      (tohgeP q (j - 1) 0).eval z * f z +
        ∑ ℓ ∈ Finset.Icc 1 (j - 1), (tohgeP q (j - 1) ℓ).eval z * iteratedDeriv ℓ f z := by
    have hs : Finset.Iic (j - 1) = insert 0 (Finset.Icc 1 (j - 1)) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hs, Finset.sum_insert (by simp), iteratedDeriv_zero]
  dsimp only [f] at hid
  rw [hsplit_Q, hsplit_P] at hid
  have hcomb : (∑ ℓ ∈ Finset.Icc 1 (j - 1),
      ((tohgeP q (j - 1) ℓ).eval z * H z - (tohgeQ q ℓ).eval z) * iteratedDeriv ℓ f z) =
      H z * (∑ ℓ ∈ Finset.Icc 1 (j - 1), (tohgeP q (j - 1) ℓ).eval z * iteratedDeriv ℓ f z) -
        ∑ ℓ ∈ Finset.Icc 1 (j - 1), (tohgeQ q ℓ).eval z * iteratedDeriv ℓ f z := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hcomb]
  linear_combination hid

end Papers.arxiv_2101_12473
