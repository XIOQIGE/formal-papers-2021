module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takao Komatsu, Yuan Zhang, "Weighted
   Sylvester sums on the Frobenius set", arXiv:2105.08274, https://arxiv.org/abs/2105.08274.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_08274.SmallMFormula

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Second-Order Rational Formulas ($f''(\lambda)$ and $S_2^{(\lambda)}(a, b)$)

This module formalizes the Section 3 explicit closed-form evaluations for $f''(\lambda)$ and
$S_2^{(\lambda)}(a, b)$ from Komatsu and Zhang (`arXiv:2105.08274v1`, lines 224–237), together
with formal counterexamples to the two misprinted displays on lines 231 and 234–237.

## Main declarations

- `sylvesterSum_two`: repaired explicit closed form for $S_2^{(\lambda)}(a, b)$
- `eval_iterate_two_derivative_sylvesterGapPoly`: repaired explicit closed form for $f''(\lambda)$
- `printed_deriv_two_sylvesterGapPoly_counterexample`: counterexample at
  $(a, b, \lambda) = (2, 3, 2)$ to the printed line 231 formula for $f''(\lambda)$
- `printed_sylvesterSum_two_counterexample`: counterexample at $(a, b, \lambda) = (2, 3, 2)$ to
  the printed lines 234–237 formula for $S_2^{(\lambda)}(a, b)$

## Source correspondence

- `main.tex`, Section 3 (lines 224–237):
  - Explicit formula for $f''(\lambda)$ (lines 229–232):
    `eval_iterate_two_derivative_sylvesterGapPoly`,
    `printed_deriv_two_sylvesterGapPoly_counterexample`
  - Explicit formula for $S_2^{(\lambda)}(a, b)$ (lines 234–237): `sylvesterSum_two`,
    `printed_sylvesterSum_two_counterexample`

## Formalization Notes

- In `main.tex` (`arXiv:2105.08274v1`), Section 3, line 231, the
  final term of the printed formula for $f''(\lambda)$ is
  $2(\lambda^{ab} - 1) X_1 / (\lambda^3 (\lambda^a - 1)^3 (\lambda^b - 1)^3)$ instead of
  $2(\lambda^{ab} - 1) X_1^2 / (\lambda^2 (\lambda^a - 1)^3 (\lambda^b - 1)^3)$. At
  $(a, b, \lambda) = (2, 3, 2)$ over $\mathbb{Q}$, $f''(2) = 0$, whereas the printed expression
  evaluates to $-2720 / 49$ (`eval_iterate_two_derivative_sylvesterGapPoly`,
  `printed_deriv_two_sylvesterGapPoly_counterexample`).
- In `main.tex` (`arXiv:2105.08274v1`), Section 3, lines 234–237,
  the printed formula for $S_2^{(\lambda)}(a, b)$ has $(\lambda - 1)^2$ instead of $(\lambda - 1)^3$
  in the first term and $2(\lambda^{ab} - 1) X_1 / (\lambda^2 (\lambda^a - 1)^3 (\lambda^b - 1)^3)$
  instead of $2(\lambda^{ab} - 1) X_1^2 / (\lambda (\lambda^a - 1)^3 (\lambda^b - 1)^3)$ in the
  final term. At $(a, b, \lambda) = (2, 3, 2)$, $S_2^{(2)}(2, 3) = 1$, whereas the printed
  expression evaluates to $-5391 / 49$ (`sylvesterSum_two`,
  `printed_sylvesterSum_two_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2105_08274

section SecondOrderFormulas

private lemma eval_derivative_two_mul {K : Type*} [CommRing K]
    (P Q : Polynomial K) (x : K) :
    ((P * Q).derivative.derivative).eval x =
      P.eval x * Q.derivative.derivative.eval x +
        2 * P.derivative.eval x * Q.derivative.eval x +
        P.derivative.derivative.eval x * Q.eval x := by
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add,
    Polynomial.eval_add, Polynomial.eval_mul]
  ring

private lemma eval_derivative_brownShiueDen {K : Type*} [CommRing K]
    (a b : ℕ) (lam : K) :
    (((Polynomial.X - 1) ^ 2 * (Polynomial.X ^ a - 1) *
        (Polynomial.X ^ b - 1) : Polynomial K)).derivative.eval lam =
      2 * (lam - 1) * (lam ^ a - 1) * (lam ^ b - 1) +
        (lam - 1) ^ 2 * ((a : K) * lam ^ (a - 1) * (lam ^ b - 1) +
          (lam ^ a - 1) * ((b : K) * lam ^ (b - 1))) := by
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.derivative_one, Nat.cast_ofNat, mul_one, sub_zero,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  ring

private lemma eval_derivative_two_brownShiueDen {K : Type*} [CommRing K]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (lam : K) :
    (((Polynomial.X - 1) ^ 2 * (Polynomial.X ^ a - 1) *
        (Polynomial.X ^ b - 1) : Polynomial K)).derivative.derivative.eval lam =
      2 * (lam ^ a - 1) * (lam ^ b - 1) +
        4 * (lam - 1) * ((a : K) * lam ^ (a - 1) * (lam ^ b - 1) +
          (lam ^ a - 1) * ((b : K) * lam ^ (b - 1))) +
        (lam - 1) ^ 2 * ((a : K) * ((a : K) - 1) * lam ^ (a - 2) * (lam ^ b - 1) +
          2 * (a : K) * (b : K) * lam ^ (a - 1) * lam ^ (b - 1) +
          (lam ^ a - 1) * ((b : K) * ((b : K) - 1) * lam ^ (b - 2))) := by
  have ha_cast : (((a - 1 : ℕ) : K)) = (a : K) - 1 := by exact_mod_cast Nat.cast_sub ha
  have hb_cast : (((b - 1 : ℕ) : K)) = (b : K) - 1 := by exact_mod_cast Nat.cast_sub hb
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_add, Polynomial.derivative_pow,
    Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_C,
    Nat.cast_ofNat, Nat.sub_sub, mul_one, sub_zero, zero_mul, zero_add,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, ha_cast, hb_cast]
  ring

private lemma eval_derivative_two_brownShiueNum {K : Type*} [CommRing K]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (lam : K) :
    (((Polynomial.X ^ (a * b) - 1) * (Polynomial.X - 1) ^ 2 -
        (Polynomial.X ^ a - 1) * (Polynomial.X ^ b - 1) *
          (Polynomial.X - 1) : Polynomial K)).derivative.derivative.eval lam =
      (a : K) * (b : K) * ((a : K) * (b : K) - 1) * lam ^ (a * b - 2) * (lam - 1) ^ 2 +
        4 * (a : K) * (b : K) * lam ^ (a * b - 1) * (lam - 1) +
        2 * (lam ^ (a * b) - 1) -
        (((a : K) * ((a : K) - 1) * lam ^ (a - 2) * (lam ^ b - 1) +
            2 * (a : K) * (b : K) * lam ^ (a - 1) * lam ^ (b - 1) +
            (lam ^ a - 1) * ((b : K) * ((b : K) - 1) * lam ^ (b - 2))) * (lam - 1) +
          2 * ((a : K) * lam ^ (a - 1) * (lam ^ b - 1) +
            (lam ^ a - 1) * ((b : K) * lam ^ (b - 1)))) := by
  have hab : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ha.ne' hb.ne')
  have ha_cast : (((a - 1 : ℕ) : K)) = (a : K) - 1 := by exact_mod_cast Nat.cast_sub ha
  have hb_cast : (((b - 1 : ℕ) : K)) = (b : K) - 1 := by exact_mod_cast Nat.cast_sub hb
  have hab_cast : (((a * b - 1 : ℕ) : K)) = (a : K) * (b : K) - 1 := by
    rw [Nat.cast_sub hab, Nat.cast_mul, Nat.cast_one]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.derivative_one, Polynomial.derivative_C,
    Nat.cast_ofNat, Nat.sub_sub, mul_one, sub_zero, zero_mul, zero_add,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Nat.cast_mul, ha_cast, hb_cast, hab_cast]
  ring

/-- Repaired explicit closed form for $S_2^{(\lambda)}(a, b)$ (Section 3, lines 234–237, correcting
the denominator $(\lambda - 1)^3$ in the first term, the quadratic factor $X_1^2$ in the last
numerator, and the single power $\lambda$ in the last denominator):
$$S_2^{(\lambda)}(a, b) = -\frac{\lambda + 1}{(\lambda - 1)^3} +
\frac{a^2 b^2 \lambda^{a b - 1}}{(\lambda^a - 1)(\lambda^b - 1)} -
\frac{2 a b \lambda^{a b} X_1 + (\lambda^{a b} - 1) X_2}
{\lambda (\lambda^a - 1)^2 (\lambda^b - 1)^2} +
\frac{2 (\lambda^{a b} - 1) X_1^2}{\lambda (\lambda^a - 1)^3 (\lambda^b - 1)^3},$$
where $X_1 = (a + b)\lambda^{a + b} - a \lambda^a - b \lambda^b$ and
$X_2 = (a + b)^2 \lambda^{a + b} - a^2 \lambda^a - b^2 \lambda^b$. -/
theorem sylvesterSum_two {K : Type*} [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {lam : K} (hlam0 : lam ≠ 0) (hlama : lam ^ a ≠ 1) (hlamb : lam ^ b ≠ 1) :
    let X₁ : K := ((a : K) + (b : K)) * lam ^ (a + b) - (a : K) * lam ^ a - (b : K) * lam ^ b
    let X₂ : K :=
      ((a : K) + (b : K)) ^ 2 * lam ^ (a + b) - (a : K) ^ 2 * lam ^ a - (b : K) ^ 2 * lam ^ b
    sylvesterSum hcop lam 2 =
      -(lam + 1) / (lam - 1) ^ 3 +
        (a : K) ^ 2 * (b : K) ^ 2 * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1)) -
        (2 * (a : K) * (b : K) * lam ^ (a * b) * X₁ + (lam ^ (a * b) - 1) * X₂) /
          (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) +
        2 * (lam ^ (a * b) - 1) * X₁ ^ 2 / (lam * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3) := by
  intro X₁ X₂
  have hlam1 : lam ≠ 1 := fun h ↦ hlama (by rw [h, one_pow])
  have hd_lam1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hd_lama : lam ^ a - 1 ≠ 0 := sub_ne_zero.mpr hlama
  have hd_lamb : lam ^ b - 1 ≠ 0 := sub_ne_zero.mpr hlamb
  have hab : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ha.ne' hb.ne')
  have hpowa : lam * lam ^ (a - 1) = lam ^ a := by rw [← pow_succ', Nat.sub_add_cancel ha]
  have hpowb : lam * lam ^ (b - 1) = lam ^ b := by rw [← pow_succ', Nat.sub_add_cancel hb]
  have hpowab : lam * lam ^ (a * b - 1) = lam ^ (a * b) := by
    rw [← pow_succ', Nat.sub_add_cancel hab]
  have hpow_add : lam ^ (a + b) = lam ^ a * lam ^ b := pow_add lam a b
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam0
  have hu1 : lam * lam ^ (a - 1) = lam ^ a := hpowa
  have hu2 : lam * lam ^ (b - 1) = lam ^ b := hpowb
  have hu3 : lam * lam ^ (a * b - 1) = lam ^ (a * b) := hpowab
  have hv1 : lam ^ 2 * ((a : K) * ((a : K) - 1) * lam ^ (a - 2)) =
      (a : K) * ((a : K) - 1) * lam ^ a := by
    rcases eq_or_ne a 1 with rfl | ha1
    · simp
    · have ha2 : 2 ≤ a := by omega
      have hp : lam ^ 2 * lam ^ (a - 2) = lam ^ a := by
        calc lam ^ 2 * lam ^ (a - 2) = lam ^ (2 + (a - 2)) := (pow_add _ _ _).symm
          _ = lam ^ a := by congr 1; omega
      linear_combination (a : K) * ((a : K) - 1) * hp
  have hv2 : lam ^ 2 * ((b : K) * ((b : K) - 1) * lam ^ (b - 2)) =
      (b : K) * ((b : K) - 1) * lam ^ b := by
    rcases eq_or_ne b 1 with rfl | hb1
    · simp
    · have hb2 : 2 ≤ b := by omega
      have hp : lam ^ 2 * lam ^ (b - 2) = lam ^ b := by
        calc lam ^ 2 * lam ^ (b - 2) = lam ^ (2 + (b - 2)) := (pow_add _ _ _).symm
          _ = lam ^ b := by congr 1; omega
      linear_combination (b : K) * ((b : K) - 1) * hp
  have hv3 :
      lam ^ 2 * ((a : K) * (b : K) * ((a : K) * (b : K) - 1) * lam ^ (a * b - 2)) =
        (a : K) * (b : K) * ((a : K) * (b : K) - 1) * lam ^ (a * b) := by
    rcases eq_or_ne a 1 with rfl | ha1
    · rcases eq_or_ne b 1 with rfl | hb1
      · simp
      · have hb2 : 2 ≤ b := by omega
        have hp : lam ^ 2 * lam ^ (1 * b - 2) = lam ^ (1 * b) := by
          calc lam ^ 2 * lam ^ (1 * b - 2) = lam ^ (2 + (b - 2)) := by ring_nf
            _ = lam ^ b := by congr 1; omega
            _ = lam ^ (1 * b) := by ring_nf
        linear_combination (1 : K) * (b : K) * ((1 : K) * (b : K) - 1) * hp
    · have ha2 : 2 ≤ a := by omega
      have hab2 : 2 ≤ a * b := Nat.le_mul_of_pos_right a hb |>.trans' ha2
      have hp : lam ^ 2 * lam ^ (a * b - 2) = lam ^ (a * b) := by
        calc lam ^ 2 * lam ^ (a * b - 2) = lam ^ (2 + (a * b - 2)) := (pow_add _ _ _).symm
          _ = lam ^ (a * b) := by congr 1; omega
      linear_combination (a : K) * (b : K) * ((a : K) * (b : K) - 1) * hp
  have hpoly := cleared_sylvesterGapPoly_eq ha hb hcop K
  rw [sylvesterSum_two_eq_deriv ha hb hcop lam, Function.iterate_succ_apply', Function.iterate_one]
  set f0 := (sylvesterGapPoly a b K).eval lam
  set f1 := (sylvesterGapPoly a b K).derivative.eval lam
  set f2 := (sylvesterGapPoly a b K).derivative.derivative.eval lam
  have hev0 :
      (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1) * f0 =
        (lam ^ (a * b) - 1) * (lam - 1) ^ 2 - (lam ^ a - 1) * (lam ^ b - 1) * (lam - 1) := by
    simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] using congr_arg (Polynomial.eval lam) hpoly
  have hd2_raw :=
    congr_arg (Polynomial.eval lam ∘ Polynomial.derivative ∘ Polynomial.derivative) hpoly
  dsimp only [Function.comp_apply] at hd2_raw
  rw [eval_derivative_two_mul, eval_derivative_brownShiueDen a b,
    eval_derivative_two_brownShiueDen ha hb, eval_derivative_two_brownShiueNum ha hb] at hd2_raw
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hd2_raw
  have hf1_cleared :
      lam * (lam - 1) ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 * f1 =
        lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 +
          (a : K) * (b : K) * lam ^ (a * b) * (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1) -
          (lam - 1) ^ 2 * (lam ^ (a * b) - 1) * X₁ := by
    have hf1_thm :
        f1 = 1 / (lam - 1) ^ 2 +
          (a : K) * (b : K) * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1)) -
          (lam ^ (a * b) - 1) * X₁ / (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) := by
      dsimp only [f1]
      rw [← sylvesterSum_one_eq_deriv ha hb hcop lam]
      exact sylvesterSum_one ha hb hcop hlam0 hlama hlamb
    rw [hf1_thm]
    have hd_lam1_2 : (lam - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hd_lam1
    have hQ_ab : (lam ^ a - 1) * (lam ^ b - 1) ≠ 0 := mul_ne_zero hd_lama hd_lamb
    have hQ_denom : lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hlam0 (pow_ne_zero 2 hd_lama)) (pow_ne_zero 2 hd_lamb)
    have ha1 :
        lam * (lam - 1) ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 * (1 / (lam - 1) ^ 2) =
          lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 := by
      calc lam * (lam - 1) ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 * (1 / (lam - 1) ^ 2)
          = (1 / (lam - 1) ^ 2 * (lam - 1) ^ 2) *
              (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) := by ring
        _ = lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 := by
            rw [div_mul_cancel₀ _ hd_lam1_2]; ring
    have ha2 :
        lam * (lam - 1) ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 *
          ((a : K) * (b : K) * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1))) =
        (a : K) * (b : K) * lam ^ (a * b) * (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1) := by
      calc lam * (lam - 1) ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 *
            ((a : K) * (b : K) * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1)))
          = ((a : K) * (b : K) * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1)) *
              ((lam ^ a - 1) * (lam ^ b - 1))) *
              (lam * (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1)) := by ring
        _ = (a : K) * (b : K) * (lam * lam ^ (a * b - 1)) * (lam - 1) ^ 2 *
              (lam ^ a - 1) * (lam ^ b - 1) := by
            rw [div_mul_cancel₀ _ hQ_ab]; ring
        _ = (a : K) * (b : K) * lam ^ (a * b) * (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1) := by
            rw [hu3]
    have ha3 :
        lam * (lam - 1) ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 *
          ((lam ^ (a * b) - 1) * X₁ / (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2)) =
        (lam - 1) ^ 2 * (lam ^ (a * b) - 1) * X₁ := by
      calc lam * (lam - 1) ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 *
            ((lam ^ (a * b) - 1) * X₁ / (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2))
          = ((lam ^ (a * b) - 1) * X₁ / (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) *
              (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2)) * (lam - 1) ^ 2 := by ring
        _ = (lam - 1) ^ 2 * (lam ^ (a * b) - 1) * X₁ := by
            rw [div_mul_cancel₀ _ hQ_denom]; ring
    rw [mul_sub, mul_add, ha1, ha2, ha3]
  change (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1) * f2 +
      2 * (2 * (lam - 1) * (lam ^ a - 1) * (lam ^ b - 1) +
        (lam - 1) ^ 2 * ((a : K) * lam ^ (a - 1) * (lam ^ b - 1) +
          (lam ^ a - 1) * ((b : K) * lam ^ (b - 1)))) * f1 +
      (2 * (lam ^ a - 1) * (lam ^ b - 1) +
        4 * (lam - 1) * ((a : K) * lam ^ (a - 1) * (lam ^ b - 1) +
          (lam ^ a - 1) * ((b : K) * lam ^ (b - 1))) +
        (lam - 1) ^ 2 * ((a : K) * ((a : K) - 1) * lam ^ (a - 2) * (lam ^ b - 1) +
          2 * (a : K) * (b : K) * lam ^ (a - 1) * lam ^ (b - 1) +
          (lam ^ a - 1) * ((b : K) * ((b : K) - 1) * lam ^ (b - 2)))) * f0 = _ at hd2_raw
  clear_value f0 f1 f2
  have hd_lam1_2 : (lam - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hd_lam1
  have hd_lam1_3 : (lam - 1) ^ 3 ≠ 0 := pow_ne_zero 3 hd_lam1
  have hd_lama_2 : (lam ^ a - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hd_lama
  have hd_lama_3 : (lam ^ a - 1) ^ 3 ≠ 0 := pow_ne_zero 3 hd_lama
  have hd_lamb_2 : (lam ^ b - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hd_lamb
  have hd_lamb_3 : (lam ^ b - 1) ^ 3 ≠ 0 := pow_ne_zero 3 hd_lamb
  have hQ_ab : (lam ^ a - 1) * (lam ^ b - 1) ≠ 0 := mul_ne_zero hd_lama hd_lamb
  have hQ_denom : lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlam0 hd_lama_2) hd_lamb_2
  have hQ_denom3_1 : lam * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlam0 hd_lama_3) hd_lamb_3
  have hD : lam ^ 2 * (lam - 1) ^ 3 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hlam2 hd_lam1_3) hd_lama_3) hd_lamb_3
  change lam * f2 + f1 = _
  apply mul_right_cancel₀ hD
  have hRHS :
      (-(lam + 1) / (lam - 1) ^ 3 +
          (a : K) ^ 2 * (b : K) ^ 2 * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1)) -
          (2 * (a : K) * (b : K) * lam ^ (a * b) * X₁ + (lam ^ (a * b) - 1) * X₂) /
            (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) +
          2 * (lam ^ (a * b) - 1) * X₁ ^ 2 / (lam * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3)) *
        (lam ^ 2 * (lam - 1) ^ 3 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3) =
      -(lam + 1) * lam ^ 2 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3 +
        (a : K) ^ 2 * (b : K) ^ 2 * lam ^ (a * b) * lam * (lam - 1) ^ 3 *
          (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 -
        (2 * (a : K) * (b : K) * lam ^ (a * b) * X₁ + (lam ^ (a * b) - 1) * X₂) *
          lam * (lam - 1) ^ 3 * (lam ^ a - 1) * (lam ^ b - 1) +
        2 * lam * (lam ^ (a * b) - 1) * X₁ ^ 2 * (lam - 1) ^ 3 := by
    have ht1 :
        (-(lam + 1) / (lam - 1) ^ 3) *
          (lam ^ 2 * (lam - 1) ^ 3 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3) =
        -(lam + 1) * lam ^ 2 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3 := by
      calc (-(lam + 1) / (lam - 1) ^ 3) *
            (lam ^ 2 * (lam - 1) ^ 3 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3)
          = (-(lam + 1) / (lam - 1) ^ 3 * (lam - 1) ^ 3) *
              (lam ^ 2 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3) := by ring
        _ = -(lam + 1) * lam ^ 2 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3 := by
            rw [div_mul_cancel₀ _ hd_lam1_3]; ring
    have ht2 :
        ((a : K) ^ 2 * (b : K) ^ 2 * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1))) *
          (lam ^ 2 * (lam - 1) ^ 3 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3) =
        (a : K) ^ 2 * (b : K) ^ 2 * lam ^ (a * b) * lam * (lam - 1) ^ 3 *
          (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 := by
      calc ((a : K) ^ 2 * (b : K) ^ 2 * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1))) *
            (lam ^ 2 * (lam - 1) ^ 3 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3)
          = ((a : K) ^ 2 * (b : K) ^ 2 * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1)) *
              ((lam ^ a - 1) * (lam ^ b - 1))) *
              (lam ^ 2 * (lam - 1) ^ 3 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) := by ring
        _ = (a : K) ^ 2 * (b : K) ^ 2 * (lam * lam ^ (a * b - 1)) * lam * (lam - 1) ^ 3 *
              (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 := by
            rw [div_mul_cancel₀ _ hQ_ab]; ring
        _ = (a : K) ^ 2 * (b : K) ^ 2 * lam ^ (a * b) * lam * (lam - 1) ^ 3 *
              (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 := by rw [hu3]
    have ht3 :
        ((2 * (a : K) * (b : K) * lam ^ (a * b) * X₁ + (lam ^ (a * b) - 1) * X₂) /
          (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2)) *
          (lam ^ 2 * (lam - 1) ^ 3 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3) =
        (2 * (a : K) * (b : K) * lam ^ (a * b) * X₁ + (lam ^ (a * b) - 1) * X₂) *
          lam * (lam - 1) ^ 3 * (lam ^ a - 1) * (lam ^ b - 1) := by
      calc ((2 * (a : K) * (b : K) * lam ^ (a * b) * X₁ + (lam ^ (a * b) - 1) * X₂) /
            (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2)) *
            (lam ^ 2 * (lam - 1) ^ 3 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3)
          = ((2 * (a : K) * (b : K) * lam ^ (a * b) * X₁ + (lam ^ (a * b) - 1) * X₂) /
              (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) *
              (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2)) *
              (lam * (lam - 1) ^ 3 * (lam ^ a - 1) * (lam ^ b - 1)) := by ring
        _ = (2 * (a : K) * (b : K) * lam ^ (a * b) * X₁ + (lam ^ (a * b) - 1) * X₂) *
              lam * (lam - 1) ^ 3 * (lam ^ a - 1) * (lam ^ b - 1) := by
            rw [div_mul_cancel₀ _ hQ_denom]; ring
    have ht4 :
        (2 * (lam ^ (a * b) - 1) * X₁ ^ 2 / (lam * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3)) *
          (lam ^ 2 * (lam - 1) ^ 3 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3) =
        2 * lam * (lam ^ (a * b) - 1) * X₁ ^ 2 * (lam - 1) ^ 3 := by
      calc (2 * (lam ^ (a * b) - 1) * X₁ ^ 2 / (lam * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3)) *
            (lam ^ 2 * (lam - 1) ^ 3 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3)
          = (2 * (lam ^ (a * b) - 1) * X₁ ^ 2 / (lam * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3) *
              (lam * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3)) *
              (lam * (lam - 1) ^ 3) := by ring
        _ = 2 * lam * (lam ^ (a * b) - 1) * X₁ ^ 2 * (lam - 1) ^ 3 := by
            rw [div_mul_cancel₀ _ hQ_denom3_1]; ring
    rw [add_mul, sub_mul, add_mul, ht1, ht2, ht3, ht4]
  rw [hRHS]
  have hLHS :
      (lam * f2 + f1) * (lam ^ 2 * (lam - 1) ^ 3 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3) =
        lam ^ 3 * (lam - 1) * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 *
          ((lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1) * f2) +
        lam * (lam - 1) * (lam ^ a - 1) * (lam ^ b - 1) *
          (lam * (lam - 1) ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 * f1) := by ring
  have hQf2 :
      (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1) * f2 =
        ((a : K) * (b : K) * ((a : K) * (b : K) - 1) * lam ^ (a * b - 2) * (lam - 1) ^ 2 +
            4 * (a : K) * (b : K) * lam ^ (a * b - 1) * (lam - 1) +
            2 * (lam ^ (a * b) - 1) -
            (((a : K) * ((a : K) - 1) * lam ^ (a - 2) * (lam ^ b - 1) +
                2 * (a : K) * (b : K) * lam ^ (a - 1) * lam ^ (b - 1) +
                (lam ^ a - 1) * ((b : K) * ((b : K) - 1) * lam ^ (b - 2))) * (lam - 1) +
              2 * ((a : K) * lam ^ (a - 1) * (lam ^ b - 1) +
                (lam ^ a - 1) * ((b : K) * lam ^ (b - 1))))) -
          2 * (2 * (lam - 1) * (lam ^ a - 1) * (lam ^ b - 1) +
            (lam - 1) ^ 2 * ((a : K) * lam ^ (a - 1) * (lam ^ b - 1) +
              (lam ^ a - 1) * ((b : K) * lam ^ (b - 1)))) * f1 -
          (2 * (lam ^ a - 1) * (lam ^ b - 1) +
            4 * (lam - 1) * ((a : K) * lam ^ (a - 1) * (lam ^ b - 1) +
              (lam ^ a - 1) * ((b : K) * lam ^ (b - 1))) +
            (lam - 1) ^ 2 * ((a : K) * ((a : K) - 1) * lam ^ (a - 2) * (lam ^ b - 1) +
              2 * (a : K) * (b : K) * lam ^ (a - 1) * lam ^ (b - 1) +
              (lam ^ a - 1) * ((b : K) * ((b : K) - 1) * lam ^ (b - 2)))) * f0 := by
    linear_combination hd2_raw
  rw [hLHS, hQf2]
  set u1 : K := lam ^ (a - 1)
  set u2 : K := lam ^ (b - 1)
  set u3 : K := lam ^ (a * b - 1)
  set v1 : K := lam ^ (a - 2)
  set v2 : K := lam ^ (b - 2)
  set v3 : K := lam ^ (a * b - 2)
  set la : K := lam ^ a
  set lb : K := lam ^ b
  set lab : K := lam ^ (a * b)
  set ka : K := (a : K)
  set kb : K := (b : K)
  have hu1' : lam * u1 = la := hu1
  have hu2' : lam * u2 = lb := hu2
  have hu3' : lam * u3 = lab := hu3
  have hv1' : lam ^ 2 * (ka * (ka - 1) * v1) = ka * (ka - 1) * la := hv1
  have hv2' : lam ^ 2 * (kb * (kb - 1) * v2) = kb * (kb - 1) * lb := hv2
  have hv3' : lam ^ 2 * (ka * kb * (ka * kb - 1) * v3) = ka * kb * (ka * kb - 1) * lab := hv3
  set d : K := lam - 1
  set da : K := la - 1
  set db : K := lb - 1
  set dab : K := lab - 1
  have hd : lam - d = 1 := sub_sub_self lam 1
  have hda : la - da = 1 := sub_sub_self la 1
  have hdb : lb - db = 1 := sub_sub_self lb 1
  have hdab : lab - dab = 1 := sub_sub_self lab 1
  have hev0' : d * da * db * f0 = dab * d - da * db := by
    apply mul_left_cancel₀ hd_lam1
    linear_combination hev0
  trans
      lam * d * da ^ 2 * db ^ 2 *
        (lam ^ 2 * (ka * kb * (ka * kb - 1) * v3) * d ^ 2 +
          4 * ka * kb * lam * (lam * u3) * d +
          2 * lam ^ 2 * dab -
          ((lam ^ 2 * (ka * (ka - 1) * v1) * db +
              2 * ka * kb * (lam * u1) * (lam * u2) +
              da * (lam ^ 2 * (kb * (kb - 1) * v2))) * d +
            2 * lam * (ka * (lam * u1) * db + da * (kb * (lam * u2))))) -
      4 * lam ^ 2 * da * db *
        (lam * d ^ 2 * da ^ 2 * db ^ 2 * f1) -
      2 * lam * d *
        (ka * (lam * u1) * db + da * (kb * (lam * u2))) *
        (lam * d ^ 2 * da ^ 2 * db ^ 2 * f1) -
      lam * da * db *
        (2 * lam ^ 2 * da * db +
          4 * lam * d * (ka * (lam * u1) * db +
            da * (kb * (lam * u2))) +
          d ^ 2 * (lam ^ 2 * (ka * (ka - 1) * v1) * db +
            2 * ka * kb * (lam * u1) * (lam * u2) +
            da * (lam ^ 2 * (kb * (kb - 1) * v2)))) *
        (d * da * db * f0) +
      lam * d * da * db *
        (lam * d ^ 2 * da ^ 2 * db ^ 2 * f1)
  · clear_value d da db dab u1 u2 u3 v1 v2 v3 la lb lab ka kb X₁ X₂
    ring
  · rw [hev0', hf1_cleared]
    have hX₁ : X₁ = (ka + kb) * (la * lb) - ka * la - kb * lb := by
      change ((a : K) + (b : K)) * lam ^ (a + b) - (a : K) * lam ^ a - (b : K) * lam ^ b = _
      rw [hpow_add]
    have hX₂ : X₂ = (ka + kb) ^ 2 * (la * lb) - ka ^ 2 * la - kb ^ 2 * lb := by
      change ((a : K) + (b : K)) ^ 2 * lam ^ (a + b) -
        (a : K) ^ 2 * lam ^ a - (b : K) ^ 2 * lam ^ b = _
      rw [hpow_add]
    clear_value d da db dab u1 u2 u3 v1 v2 v3 la lb lab ka kb X₁ X₂
    rw [hu1', hu2', hu3', hv1', hv2', hv3', hX₁, hX₂]
    rw [show la = da + 1 by linear_combination hda, show lb = db + 1 by linear_combination hdb,
      show lam = d + 1 by linear_combination hd,
      show lab = dab + 1 by linear_combination hdab]
    ring

/-- Repaired explicit closed form for $f''(\lambda)$ (Section 3, lines 229–232, correcting
the final numerator factor $X_1$ to $X_1^2$ and the final denominator power $\lambda^3$ to
$\lambda^2$, and writing $\lambda^{a b - 2}$ in the third term as $\lambda^{a b} / \lambda^2$
so the identity holds uniformly for all coprime $a, b \ge 1$ including $a = b = 1$):
$$f''(\lambda) = -\frac{2}{(\lambda - 1)^3} +
\frac{a b (a b - 1) \lambda^{a b - 2}}{(\lambda^a - 1)(\lambda^b - 1)} -
\frac{2 a b \lambda^{a b} X_1}{\lambda^2 (\lambda^a - 1)^2 (\lambda^b - 1)^2} -
\frac{(\lambda^{a b} - 1)(X_2 - X_1)}{\lambda^2 (\lambda^a - 1)^2 (\lambda^b - 1)^2} +
\frac{2 (\lambda^{a b} - 1) X_1^2}{\lambda^2 (\lambda^a - 1)^3 (\lambda^b - 1)^3},$$
where $X_1 = (a + b)\lambda^{a + b} - a \lambda^a - b \lambda^b$ and
$X_2 = (a + b)^2 \lambda^{a + b} - a^2 \lambda^a - b^2 \lambda^b$. -/
theorem eval_iterate_two_derivative_sylvesterGapPoly {K : Type*} [Field K] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) {lam : K} (hlam0 : lam ≠ 0)
    (hlama : lam ^ a ≠ 1) (hlamb : lam ^ b ≠ 1) :
    let X₁ : K := ((a : K) + (b : K)) * lam ^ (a + b) - (a : K) * lam ^ a - (b : K) * lam ^ b
    let X₂ : K :=
      ((a : K) + (b : K)) ^ 2 * lam ^ (a + b) - (a : K) ^ 2 * lam ^ a - (b : K) ^ 2 * lam ^ b
    ((Polynomial.derivative^[2]) (sylvesterGapPoly a b K)).eval lam =
      -2 / (lam - 1) ^ 3 +
        (a : K) * (b : K) * ((a : K) * (b : K) - 1) * lam ^ (a * b - 2) /
          ((lam ^ a - 1) * (lam ^ b - 1)) -
        2 * (a : K) * (b : K) * lam ^ (a * b) * X₁ /
          (lam ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) -
        (lam ^ (a * b) - 1) * (X₂ - X₁) /
          (lam ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) +
        2 * (lam ^ (a * b) - 1) * X₁ ^ 2 /
          (lam ^ 2 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3) := by
  intro X₁ X₂
  have hlam1 : lam ≠ 1 := fun h ↦ hlama (by rw [h, one_pow])
  have hd_lam1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hd_lama : lam ^ a - 1 ≠ 0 := sub_ne_zero.mpr hlama
  have hd_lamb : lam ^ b - 1 ≠ 0 := sub_ne_zero.mpr hlamb
  have hpow2 :
      lam * ((a : K) * (b : K) * ((a : K) * (b : K) - 1) * lam ^ (a * b - 2)) =
        (a : K) * (b : K) * ((a : K) * (b : K) - 1) * lam ^ (a * b - 1) := by
    by_cases hab1 : a * b = 1
    · have hab_cast : (a : K) * (b : K) = 1 := by rw [← Nat.cast_mul, hab1, Nat.cast_one]
      simp [hab_cast]
    · have hab2 : 2 ≤ a * b := by
        have hab_pos : 0 < a * b := Nat.mul_pos ha hb
        omega
      have hp : lam * lam ^ (a * b - 2) = lam ^ (a * b - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      linear_combination (a : K) * (b : K) * ((a : K) * (b : K) - 1) * hp
  have hrel :
      lam * ((Polynomial.derivative^[2]) (sylvesterGapPoly a b K)).eval lam =
        sylvesterSum hcop lam 2 - sylvesterSum hcop lam 1 := by
    have h2 := sylvesterSum_two_eq_deriv ha hb hcop lam
    rw [← sylvesterSum_one_eq_deriv ha hb hcop lam] at h2
    linear_combination -h2
  apply mul_left_cancel₀ hlam0
  rw [hrel, sylvesterSum_two ha hb hcop hlam0 hlama hlamb,
    sylvesterSum_one ha hb hcop hlam0 hlama hlamb]
  field_simp [hlam0, hd_lam1, hd_lama, hd_lamb]
  linear_combination
    -(lam * (lam - 1) ^ 3 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) * hpow2

/-- Counterexample witnessing that the printed line 231 formula for $f''(\lambda)$
(which prints $2(\lambda^{a b} - 1) X_1 / (\lambda^3 (\lambda^a - 1)^3 (\lambda^b - 1)^3)$
instead of $2(\lambda^{a b} - 1) X_1^2 / (\lambda^2 (\lambda^a - 1)^3 (\lambda^b - 1)^3)$)
disagrees with $f''(2) = 0$ at $(a, b, \lambda) = (2, 3, 2)$ over $\mathbb{Q}$, where the printed
expression evaluates to $-2720 / 49$. -/
theorem printed_deriv_two_sylvesterGapPoly_counterexample :
    let a : ℕ := 2
    let b : ℕ := 3
    let lam : ℚ := 2
    let X₁ : ℚ := ((a : ℚ) + (b : ℚ)) * lam ^ (a + b) - (a : ℚ) * lam ^ a - (b : ℚ) * lam ^ b
    let X₂ : ℚ :=
      ((a : ℚ) + (b : ℚ)) ^ 2 * lam ^ (a + b) - (a : ℚ) ^ 2 * lam ^ a - (b : ℚ) ^ 2 * lam ^ b
    let printedRHS : ℚ :=
      -2 / (lam - 1) ^ 3 +
        (a : ℚ) * (b : ℚ) * ((a : ℚ) * (b : ℚ) - 1) * lam ^ (a * b - 2) /
          ((lam ^ a - 1) * (lam ^ b - 1)) -
        2 * (a : ℚ) * (b : ℚ) * lam ^ (a * b - 2) * X₁ /
          ((lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) -
        (lam ^ (a * b) - 1) * (X₂ - X₁) /
          (lam ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) +
        2 * (lam ^ (a * b) - 1) * X₁ /
          (lam ^ 3 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3)
    ((Polynomial.derivative^[2]) (sylvesterGapPoly a b ℚ)).eval lam = 0 ∧
      printedRHS = -2720 / 49 ∧
      ((Polynomial.derivative^[2]) (sylvesterGapPoly a b ℚ)).eval lam ≠ printedRHS := by
  intro a b lam X₁ X₂ printedRHS
  have hf2 : ((Polynomial.derivative^[2]) (sylvesterGapPoly a b ℚ)).eval lam = 0 := by
    dsimp only [a, b, lam]
    have h := eval_iterate_two_derivative_sylvesterGapPoly (K := ℚ) (a := 2) (b := 3) (lam := 2)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    rw [h]
    simp (config := { zetaHave := true }) only [Nat.cast_ofNat]
    norm_num
  have hpr : printedRHS = -2720 / 49 := by
    dsimp only [printedRHS, X₁, X₂, a, b, lam]
    simp only [Nat.cast_ofNat]
    norm_num
  refine ⟨hf2, hpr, ?_⟩
  rw [hf2, hpr]
  norm_num

/-- Counterexample witnessing that the printed line 236 formula for $S_2^{(\lambda)}(a, b)$
(which omits the square on $X_1$ in the final numerator) disagrees with $S_2^{(2)}(2, 3) = 1$:
for $(a, b, \lambda) = (2, 3, 2)$, $S_2^{(2)}(2, 3) = 1$, whereas the printed formula evaluates
to $-5391 / 49$. -/
theorem printed_sylvesterSum_two_counterexample :
    let a : ℕ := 2
    let b : ℕ := 3
    let lam : ℚ := 2
    let X₁ : ℚ := ((a : ℚ) + (b : ℚ)) * lam ^ (a + b) - (a : ℚ) * lam ^ a - (b : ℚ) * lam ^ b
    let X₂ : ℚ :=
      ((a : ℚ) + (b : ℚ)) ^ 2 * lam ^ (a + b) - (a : ℚ) ^ 2 * lam ^ a - (b : ℚ) ^ 2 * lam ^ b
    let printedRHS : ℚ :=
      -(lam + 1) / (lam - 1) ^ 2 +
        (a : ℚ) ^ 2 * (b : ℚ) ^ 2 * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1)) -
        (2 * (a : ℚ) * (b : ℚ) * lam ^ (a * b) * X₁ + (lam ^ (a * b) - 1) * X₂) /
          (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) +
        2 * (lam ^ (a * b) - 1) * X₁ / (lam ^ 2 * (lam ^ a - 1) ^ 3 * (lam ^ b - 1) ^ 3)
    sylvesterSum (by decide : Nat.Coprime 2 3) (2 : ℚ) 2 = 1 ∧
      printedRHS = -5391 / 49 ∧
      sylvesterSum (by decide : Nat.Coprime 2 3) (2 : ℚ) 2 ≠ printedRHS := by
  intro a b lam X₁ X₂ printedRHS
  have hs2 : sylvesterSum (by decide : Nat.Coprime 2 3) (2 : ℚ) 2 = 1 := by
    have h2 := sylvesterSum_two (K := ℚ) (a := 2) (b := 3) (lam := 2)
      (by decide) (by decide) (by decide)
      (by intro h; norm_num at h) (by intro h; norm_num at h) (by intro h; norm_num at h)
    rw [h2]
    simp (config := { zetaHave := true }) only [Nat.cast_ofNat]
    norm_num
  have hpr : printedRHS = -5391 / 49 := by
    dsimp only [printedRHS, X₁, X₂, a, b, lam]
    simp only [Nat.cast_ofNat]
    norm_num
  refine ⟨hs2, hpr, ?_⟩
  rw [hs2, hpr]
  norm_num

end SecondOrderFormulas

end Papers.arxiv_2105_08274
