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

public import Papers.arxiv_2105_08274.GapPolynomial
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Rational Formula for Weighted Sylvester Sums ($m = 1$)

This module formalizes the Section 2 explicit closed-form evaluations for $g'(\lambda)$ and
$S_1^{(\lambda)}(a, b)$ from Komatsu and Zhang (`arXiv:2105.08274v1`):
- the repaired formula for $g'(\lambda)$ (lines 160–163) together with a counterexample at
  $(a, b, \lambda) = (2, 3, 2)$ to the printed exponent $a + b + 1$;
- **Theorem 1** (``, lines 105–111 and 166–169): explicit formula for
  $S_1^{(\lambda)}(a, b)$ when $\lambda \neq 0$, $\lambda^a \neq 1$, and $\lambda^b \neq 1$;
- **Corollary 1** (lines 175–180): specialization to $\lambda = 2$, together with the explicit
  enumeration of $\mathrm{NR}(3, 17)$ (lines 184–186), the exact evaluation
  $S_1^{(2)}(3, 17) = 37515351605$, the repaired exact evaluations at $(a, b) = (3, 17)$ for
  $\lambda \in \{5, 1/2, -1, -5/3, \pm\sqrt{2}\}$, and a counterexample for the six printed values
  on lines 198–202.

## Main declarations

- `eval_derivative_brownShiueNumPoly`: repaired evaluated derivative formula for $g'(\lambda)$
- `printed_derivative_brownShiueNumPoly_counterexample`: counterexample at $(a, b, \lambda) =
  (2, 3, 2)$ to the printed line 161 formula for $g'(\lambda)$
- `sylvesterSum_one`: explicit closed form for $S_1^{(\lambda)}(a, b)$ (`Theorem \ref{th:1}`)
- `sylvesterSum_one_two`: specialization at $\lambda = 2$ (`Corollary 1`)
- `nonrepresentableFinset_three_seventeen`: explicit enumeration of $\mathrm{NR}(3, 17)$
- `sylvesterSum_three_seventeen_two`, `sylvesterSum_three_seventeen_five`,
  `sylvesterSum_three_seventeen_half`, `sylvesterSum_three_seventeen_neg_one`,
  `sylvesterSum_three_seventeen_neg_five_thirds`, `sylvesterSum_three_seventeen_sqrt_two`,
  `sylvesterSum_three_seventeen_neg_sqrt_two`: explicit evaluations at $(a, b) = (3, 17)$
- `printed_sylvesterSum_three_seventeen_counterexample`: counterexample to the six printed
  evaluations on lines 198–202

## Source correspondence

- `main.tex`, Section 1 (lines 105–111) and Section 2
  (lines 160–203):
  - Evaluated derivative $g'(\lambda)$ (lines 160–163): `eval_derivative_brownShiueNumPoly`,
    `printed_derivative_brownShiueNumPoly_counterexample`
  - `Theorem \ref{th:1}` (lines 105–111, 166–169): `sylvesterSum_one`
  - `Corollary 1` (lines 175–180): `sylvesterSum_one_two`
  - Explicit set $\mathrm{NR}(3, 17)$ and numerical examples at $(a, b) = (3, 17)$
    (lines 182–203): `nonrepresentableFinset_three_seventeen`, `sylvesterSum_three_seventeen_*`,
    `printed_sylvesterSum_three_seventeen_counterexample`

## Formalization Notes

- In `main.tex` (`arXiv:2105.08274v1`), Section 2, line 161, the
  displayed formula for $g'(\lambda)$ prints the term $-(a + b)\lambda^{a + b + 1}$ instead of
  $-(a + b)\lambda^{a + b - 1}$. At $(a, b, \lambda) = (2, 3, 2)$ over $\mathbb{Q}$, $g'(2) = 17$,
  whereas the printed expression evaluates to $-63$
  (`printed_derivative_brownShiueNumPoly_counterexample`; repaired in
  `eval_derivative_brownShiueNumPoly`).
- In `main.tex` (`arXiv:2105.08274v1`), Section 2, lines 198–202,
  the six printed values of $S_1^{(\lambda)}(3, 17)$ for $\lambda \in \{5, 1/2, -1, -5/3,
  \pm\sqrt{2}\}$ differ from the true sums (`printed_sylvesterSum_three_seventeen_counterexample`;
  repaired in `sylvesterSum_three_seventeen_*`).
-/

@[expose] public section

namespace Papers.arxiv_2105_08274

section ExplicitFormulas

/-- Repaired evaluated derivative of the Brown–Shiue numerator polynomial (Section 2,
lines 160–163, correcting the exponent $a + b + 1$ to $a + b - 1$):
$$g'(\lambda) = \frac{(a b + 1)\lambda^{a b} - a b \lambda^{a b - 1} -
  (a + b)\lambda^{a + b - 1} + a \lambda^{a - 1} + b \lambda^{b - 1} - 1}
  {(\lambda^a - 1)(\lambda - 1)^2} -
  \frac{a \lambda^{a - 1}}{\lambda^a - 1} g(\lambda) -
  \frac{2}{\lambda - 1} g(\lambda)$$
for $a \ge 1$, $b \in \mathbb{N}$, $\lambda \ne 1$, and $\lambda^a \ne 1$. -/
theorem eval_derivative_brownShiueNumPoly {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) (b : ℕ)
    {lam : K} (hlam : lam ≠ 1) (hlama : lam ^ a ≠ 1) :
    (brownShiueNumPoly a b K).derivative.eval lam =
      (((a : K) * (b : K) + 1) * lam ^ (a * b) - (a : K) * (b : K) * lam ^ (a * b - 1) -
          ((a : K) + (b : K)) * lam ^ (a + b - 1) + (a : K) * lam ^ (a - 1) +
          (b : K) * lam ^ (b - 1) - 1) /
        ((lam ^ a - 1) * (lam - 1) ^ 2) -
      (a : K) * lam ^ (a - 1) / (lam ^ a - 1) * (brownShiueNumPoly a b K).eval lam -
      2 / (lam - 1) * (brownShiueNumPoly a b K).eval lam := by
  rcases eq_or_ne b 0 with rfl | hb0
  · have hg0 : brownShiueNumPoly a 0 K = 0 := by simp [brownShiueNumPoly_def]
    rw [hg0, Polynomial.derivative_zero, Polynomial.eval_zero]
    simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, pow_zero, mul_one, zero_mul,
      sub_zero]
    ring
  · have hb : 0 < b := Nat.pos_of_ne_zero hb0
    have hab : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ha.ne' hb.ne')
    have hpow_ab : lam ^ (a * b - 1) * lam = lam ^ (a * b) := by
      rw [← pow_succ, Nat.sub_add_cancel hab]
    have hpow_ab1 : lam ^ (a - 1) * lam ^ b = lam ^ (a + b - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hpow_ab2 : lam ^ a * lam ^ (b - 1) = lam ^ (a + b - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hdiff := congr_arg (Polynomial.eval lam ∘ Polynomial.derivative)
      (mul_brownShiueNumPoly ha b K)
    dsimp only [Function.comp_apply] at hdiff
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, Nat.cast_ofNat, mul_one, sub_zero,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_mul] at hdiff
    norm_num only [Nat.reduceSub] at hdiff
    have hd_lam1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
    have hd_lama : lam ^ a - 1 ≠ 0 := sub_ne_zero.mpr hlama
    field_simp [hd_lam1, hd_lama]
    linear_combination
      hdiff + (a : K) * (b : K) * hpow_ab - (a : K) * hpow_ab1 - (b : K) * hpow_ab2

/-- Counterexample witnessing that the printed line 161 formula for $g'(\lambda)$
(which prints $(a + b)\lambda^{a + b + 1}$ instead of $(a + b)\lambda^{a + b - 1}$) disagrees with
$g'(2) = 17$ at $(a, b, \lambda) = (2, 3, 2)$ over $\mathbb{Q}$, where the printed expression
evaluates to $-63$. -/
theorem printed_derivative_brownShiueNumPoly_counterexample :
    let a : ℕ := 2
    let b : ℕ := 3
    let lam : ℚ := 2
    let printedRHS : ℚ :=
      (((a : ℚ) * (b : ℚ) + 1) * lam ^ (a * b) - (a : ℚ) * (b : ℚ) * lam ^ (a * b - 1) -
          ((a : ℚ) + (b : ℚ)) * lam ^ (a + b + 1) + (a : ℚ) * lam ^ (a - 1) +
          (b : ℚ) * lam ^ (b - 1) - 1) /
        ((lam ^ a - 1) * (lam - 1) ^ 2) -
      (a : ℚ) * lam ^ (a - 1) / (lam ^ a - 1) * (brownShiueNumPoly a b ℚ).eval lam -
      2 / (lam - 1) * (brownShiueNumPoly a b ℚ).eval lam
    (brownShiueNumPoly a b ℚ).derivative.eval lam = 17 ∧
      printedRHS = -63 ∧
      (brownShiueNumPoly a b ℚ).derivative.eval lam ≠ printedRHS := by
  intro a b lam printedRHS
  have hg2 : (brownShiueNumPoly 2 3 ℚ).eval 2 = 14 := by
    rw [eval_brownShiueNumPoly (K := ℚ) (a := 2) (by decide) 3 (lam := 2)
      (by norm_num) (by norm_num)]
    norm_num
  have hdg2 : (brownShiueNumPoly a b ℚ).derivative.eval lam = 17 := by
    dsimp only [a, b, lam]
    rw [eval_derivative_brownShiueNumPoly (K := ℚ) (a := 2) (by decide) 3 (lam := 2)
      (by norm_num) (by norm_num), hg2]
    norm_num
  have hpr : printedRHS = -63 := by
    dsimp only [printedRHS, a, b, lam]
    rw [hg2]
    norm_num
  refine ⟨hdg2, hpr, ?_⟩
  rw [hdg2, hpr]
  norm_num

/-- **Theorem 1** (`Theorem \ref{th:1}` of Komatsu and Zhang, `arXiv:2105.08274`):
For coprime positive integers $a, b$ and $\lambda \ne 0$ with $\lambda^a \ne 1$ and
$\lambda^b \ne 1$,
$$S_1^{(\lambda)}(a, b) = \frac{1}{(\lambda - 1)^2} +
\frac{a b \lambda^{a b - 1}}{(\lambda^a - 1)(\lambda^b - 1)} -
\frac{(\lambda^{a b} - 1)\bigl((a + b)\lambda^{a + b} - a \lambda^a - b \lambda^b\bigr)}
{\lambda(\lambda^a - 1)^2(\lambda^b - 1)^2}.$$ -/
theorem sylvesterSum_one {K : Type*} [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {lam : K} (hlam0 : lam ≠ 0) (hlama : lam ^ a ≠ 1) (hlamb : lam ^ b ≠ 1) :
    sylvesterSum hcop lam 1 =
      1 / (lam - 1) ^ 2 +
        (a : K) * (b : K) * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1)) -
        (lam ^ (a * b) - 1) *
          (((a : K) + (b : K)) * lam ^ (a + b) - (a : K) * lam ^ a - (b : K) * lam ^ b) /
          (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) := by
  have hlam1 : lam ≠ 1 := fun h ↦ hlama (by rw [h, one_pow])
  have hab : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ha.ne' hb.ne')
  have hpowa : lam * lam ^ (a - 1) = lam ^ a := by
    rw [← pow_succ', Nat.sub_add_cancel ha]
  have hpowb : lam * lam ^ (b - 1) = lam ^ b := by
    rw [← pow_succ', Nat.sub_add_cancel hb]
  have hpowab : lam * lam ^ (a * b - 1) = lam ^ (a * b) := by
    rw [← pow_succ', Nat.sub_add_cancel hab]
  have hpow_add : lam ^ (a + b) = lam ^ a * lam ^ b := pow_add lam a b
  have hpoly := cleared_sylvesterGapPoly_eq ha hb hcop K
  have hev0 := congr_arg (Polynomial.eval lam) hpoly
  have hd1 := congr_arg (Polynomial.eval lam ∘ Polynomial.derivative) hpoly
  dsimp only [Function.comp_apply] at hd1
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_X, Polynomial.derivative_one,
    Nat.cast_ofNat, mul_one, sub_zero,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    at hev0 hd1
  rw [sylvesterSum_one_eq_deriv ha hb hcop lam]
  have hd_lam1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hd_lama : lam ^ a - 1 ≠ 0 := sub_ne_zero.mpr hlama
  have hd_lamb : lam ^ b - 1 ≠ 0 := sub_ne_zero.mpr hlamb
  set f0 := (sylvesterGapPoly a b K).eval lam
  set f1 := (sylvesterGapPoly a b K).derivative.eval lam
  have hf0_eq :
      f0 = ((lam ^ (a * b) - 1) * (lam - 1) ^ 2 -
        (lam ^ a - 1) * (lam ^ b - 1) * (lam - 1)) /
        ((lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1)) := by
    apply eq_div_of_mul_eq
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd_lam1) hd_lama) hd_lamb
    · linear_combination hev0
  rw [hf0_eq] at hd1
  have hden_big :
      lam * (lam - 1) ^ 4 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hlam0 (pow_ne_zero 4 hd_lam1))
      (pow_ne_zero 2 hd_lama)) (pow_ne_zero 2 hd_lamb)
  have hd1_cleared :
      lam * (lam - 1) ^ 4 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 * f1 =
        lam * (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1) *
          (((a * b : ℕ) : K) * lam ^ (a * b - 1) * (lam - 1) ^ 2 +
            (lam ^ (a * b) - 1) * (2 * (lam - 1)) -
            (((a : K) * lam ^ (a - 1) * (lam ^ b - 1) +
              (lam ^ a - 1) * ((b : K) * lam ^ (b - 1))) * (lam - 1) +
              (lam ^ a - 1) * (lam ^ b - 1))) -
        lam * (2 * (lam - 1) * (lam ^ a - 1) * (lam ^ b - 1) +
          (lam - 1) ^ 2 * ((a : K) * lam ^ (a - 1) * (lam ^ b - 1) +
            (lam ^ a - 1) * ((b : K) * lam ^ (b - 1)))) *
          ((lam ^ (a * b) - 1) * (lam - 1) ^ 2 -
            (lam ^ a - 1) * (lam ^ b - 1) * (lam - 1)) := by
    have hd_q : (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd_lam1) hd_lama) hd_lamb
    have hmul :
        (((2 * (lam - 1) ^ (2 - 1) * (lam ^ a - 1) +
            (lam - 1) ^ 2 * ((a : K) * lam ^ (a - 1))) * (lam ^ b - 1) +
          (lam - 1) ^ 2 * (lam ^ a - 1) * ((b : K) * lam ^ (b - 1))) *
        (((lam ^ (a * b) - 1) * (lam - 1) ^ 2 -
            (lam ^ a - 1) * (lam ^ b - 1) * (lam - 1)) /
          ((lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1))) +
        (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1) * f1) *
          (lam * (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1)) =
        (((a * b : ℕ) : K) * lam ^ (a * b - 1) * (lam - 1) ^ 2 +
          (lam ^ (a * b) - 1) * (2 * (lam - 1) ^ (2 - 1)) -
          (((a : K) * lam ^ (a - 1) * (lam ^ b - 1) +
            (lam ^ a - 1) * ((b : K) * lam ^ (b - 1))) * (lam - 1) +
            (lam ^ a - 1) * (lam ^ b - 1))) *
          (lam * (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1)) :=
      congr_arg (· * (lam * (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1))) hd1
    have hq_cancel :
        (((lam ^ (a * b) - 1) * (lam - 1) ^ 2 -
            (lam ^ a - 1) * (lam ^ b - 1) * (lam - 1)) /
          ((lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1))) *
          (lam * (lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1)) =
        (((lam ^ (a * b) - 1) * (lam - 1) ^ 2 -
            (lam ^ a - 1) * (lam ^ b - 1) * (lam - 1)) /
          ((lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1)) *
          ((lam - 1) ^ 2 * (lam ^ a - 1) * (lam ^ b - 1))) * lam := by ring
    rw [add_mul, mul_assoc, hq_cancel, div_mul_cancel₀ _ hd_q] at hmul
    norm_num only [Nat.reduceSub] at hmul
    linear_combination hmul
  rw [Nat.cast_mul] at hd1_cleared
  apply mul_right_cancel₀ hden_big
  have hd_lam1_2 : (lam - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hd_lam1
  have hd_ab : (lam ^ a - 1) * (lam ^ b - 1) ≠ 0 := mul_ne_zero hd_lama hd_lamb
  have hd_denom : lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlam0 (pow_ne_zero 2 hd_lama)) (pow_ne_zero 2 hd_lamb)
  have hRHS :
      (1 / (lam - 1) ^ 2 +
        (a : K) * (b : K) * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1)) -
        (lam ^ (a * b) - 1) *
          (((a : K) + (b : K)) * lam ^ (a + b) - (a : K) * lam ^ a - (b : K) * lam ^ b) /
          (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2)) *
        (lam * (lam - 1) ^ 4 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) =
      lam * (lam - 1) ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 +
        (a : K) * (b : K) * lam ^ (a * b) * (lam - 1) ^ 4 * (lam ^ a - 1) * (lam ^ b - 1) -
        (lam ^ (a * b) - 1) *
          (((a : K) + (b : K)) * lam ^ (a + b) - (a : K) * lam ^ a - (b : K) * lam ^ b) *
          (lam - 1) ^ 4 := by
    have ht1 :
        (1 / (lam - 1) ^ 2) *
          (lam * (lam - 1) ^ 4 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) =
        lam * (lam - 1) ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 := by
      calc (1 / (lam - 1) ^ 2) *
            (lam * (lam - 1) ^ 4 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2)
          = (1 / (lam - 1) ^ 2 * (lam - 1) ^ 2) *
              (lam * (lam - 1) ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) := by ring
        _ = lam * (lam - 1) ^ 2 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2 := by
            rw [div_mul_cancel₀ _ hd_lam1_2]; ring
    have ht2 :
        ((a : K) * (b : K) * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1))) *
          (lam * (lam - 1) ^ 4 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) =
        (a : K) * (b : K) * lam ^ (a * b) * (lam - 1) ^ 4 * (lam ^ a - 1) * (lam ^ b - 1) := by
      calc ((a : K) * (b : K) * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1))) *
            (lam * (lam - 1) ^ 4 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2)
          = ((a : K) * (b : K) * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1)) *
              ((lam ^ a - 1) * (lam ^ b - 1))) *
              (lam * (lam - 1) ^ 4 * (lam ^ a - 1) * (lam ^ b - 1)) := by ring
        _ = (a : K) * (b : K) * (lam * lam ^ (a * b - 1)) *
              (lam - 1) ^ 4 * (lam ^ a - 1) * (lam ^ b - 1) := by
            rw [div_mul_cancel₀ _ hd_ab]; ring
        _ = (a : K) * (b : K) * lam ^ (a * b) *
              (lam - 1) ^ 4 * (lam ^ a - 1) * (lam ^ b - 1) := by rw [hpowab]
    have ht3 :
        ((lam ^ (a * b) - 1) *
            (((a : K) + (b : K)) * lam ^ (a + b) - (a : K) * lam ^ a - (b : K) * lam ^ b) /
          (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2)) *
          (lam * (lam - 1) ^ 4 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) =
        (lam ^ (a * b) - 1) *
          (((a : K) + (b : K)) * lam ^ (a + b) - (a : K) * lam ^ a - (b : K) * lam ^ b) *
          (lam - 1) ^ 4 := by
      calc ((lam ^ (a * b) - 1) *
              (((a : K) + (b : K)) * lam ^ (a + b) - (a : K) * lam ^ a - (b : K) * lam ^ b) /
            (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2)) *
            (lam * (lam - 1) ^ 4 * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2)
          = ((lam ^ (a * b) - 1) *
              (((a : K) + (b : K)) * lam ^ (a + b) - (a : K) * lam ^ a - (b : K) * lam ^ b) /
              (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) *
              (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2)) * (lam - 1) ^ 4 := by ring
        _ = (lam ^ (a * b) - 1) *
              (((a : K) + (b : K)) * lam ^ (a + b) - (a : K) * lam ^ a - (b : K) * lam ^ b) *
              (lam - 1) ^ 4 := by
            rw [div_mul_cancel₀ _ hd_denom]
    rw [sub_mul, add_mul, ht1, ht2, ht3]
  rw [hRHS]
  set la := lam ^ a
  set lb := lam ^ b
  set lab := lam ^ (a * b)
  set u1 := lam ^ (a - 1)
  set u2 := lam ^ (b - 1)
  set u3 := lam ^ (a * b - 1)
  set ka := (a : K)
  set kb := (b : K)
  have hpowa' : lam * u1 = la := hpowa
  have hpowb' : lam * u2 = lb := hpowb
  have hpowab' : lam * u3 = lab := hpowab
  rw [hpow_add]
  set d := lam - 1
  set da := la - 1
  set db := lb - 1
  set dab := lab - 1
  have hda : la - da = 1 := sub_sub_self la 1
  have hdb : lb - db = 1 := sub_sub_self lb 1
  clear_value d da db dab la lb lab u1 u2 u3 ka kb
  calc
    f1 * (lam * d ^ 4 * da ^ 2 * db ^ 2)
        = lam * d ^ 4 * da ^ 2 * db ^ 2 * f1 := by ring
    _ = lam * d ^ 2 * da * db *
          (ka * kb * u3 * d ^ 2 +
            dab * (2 * d) -
            ((ka * u1 * db +
              da * (kb * u2)) * d +
              da * db)) -
        lam * (2 * d * da * db +
          d ^ 2 * (ka * u1 * db +
            da * (kb * u2))) *
          (dab * d ^ 2 -
            da * db * d) := hd1_cleared
    _ = lam * d ^ 2 * da ^ 2 * db ^ 2 +
          ka * kb * lab * d ^ 4 * da * db -
          dab *
            ((ka + kb) * (la * lb) - ka * la - kb * lb) *
            d ^ 4 := by
        linear_combination
          -(ka * d ^ 4 * db * dab) * hpowa' -
          (kb * d ^ 4 * da * dab) * hpowb' +
          (ka * kb * d ^ 4 * da * db) * hpowab' +
          (ka * dab * d ^ 4 * la) * hdb +
          (kb * dab * d ^ 4 * lb) * hda

/-- **Corollary 1** (`Corollary 1` of Komatsu and Zhang, `arXiv:2105.08274`, lines 175–180):
For coprime positive integers $a, b$ over a characteristic-zero field $K$,
$$\sum_{n \in \mathrm{NR}(a, b)} 2^{n-1} n = 1 +
\frac{a b 2^{a b - 1}}{(2^a - 1)(2^b - 1)} -
\frac{(2^{a b} - 1)\bigl((a + b) 2^{a + b} - 2^a a - 2^b b\bigr)}
{2 (2^a - 1)^2 (2^b - 1)^2}.$$ -/
theorem sylvesterSum_one_two {K : Type*} [Field K] [CharZero K] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    sylvesterSum hcop (2 : K) 1 =
      1 + (a : K) * (b : K) * (2 : K) ^ (a * b - 1) / (((2 : K) ^ a - 1) * ((2 : K) ^ b - 1)) -
        ((2 : K) ^ (a * b) - 1) *
          (((a : K) + (b : K)) * (2 : K) ^ (a + b) - (2 : K) ^ a * (a : K) -
            (2 : K) ^ b * (b : K)) /
          (2 * ((2 : K) ^ a - 1) ^ 2 * ((2 : K) ^ b - 1) ^ 2) := by
  have h2a : (2 : K) ^ a ≠ 1 := by
    norm_cast
    exact (Nat.one_lt_two_pow ha.ne').ne'
  have h2b : (2 : K) ^ b ≠ 1 := by
    norm_cast
    exact (Nat.one_lt_two_pow hb.ne').ne'
  rw [sylvesterSum_one ha hb hcop (by norm_num) h2a h2b]
  norm_num [mul_comm]

/-- Explicit enumeration of $\mathrm{NR}(3, 17)$ (Section 2, lines 184–186):
$$\mathrm{NR}(3, 17) = \{1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 19, 22, 25, 28, 31\}.$$ -/
theorem nonrepresentableFinset_three_seventeen :
    nonrepresentableFinset (by decide : Nat.Coprime 3 17) =
      {1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 19, 22, 25, 28, 31} := by
  ext n
  rw [mem_nonrepresentableFinset_iff, mem_nonrepresentableSet_iff_not_exists]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hn
    have hlt : n < 32 := by
      by_contra hge
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · exact hn ⟨n / 3, 0, by omega⟩
      · exact hn ⟨(n - 34) / 3, 2, by omega⟩
      · exact hn ⟨(n - 17) / 3, 1, by omega⟩
    have hm0 : n % 3 ≠ 0 := fun h0 ↦ hn ⟨n / 3, 0, by omega⟩
    have hm2 : ¬ (17 ≤ n ∧ n % 3 = 2) := fun ⟨hle, h2⟩ ↦ hn ⟨(n - 17) / 3, 1, by omega⟩
    omega
  · intro hn ⟨x, y, hxy⟩
    omega

/-- Concrete evaluation at $(a, b) = (3, 17)$, $\lambda = 2$ (lines 182–194):
$S_1^{(2)}(3, 17) = 37515351605$. -/
theorem sylvesterSum_three_seventeen_two :
    sylvesterSum (by decide : Nat.Coprime 3 17) (2 : ℚ) 1 = 37515351605 := by
  rw [sylvesterSum_one_two (K := ℚ) (by decide) (by decide)]
  norm_num

/-- Repaired concrete evaluation at $(a, b) = (3, 17)$, $\lambda = 5$
(line 198, where the source prints $900879734470832437423896$):
$S_1^{(5)}(3, 17) = 29081116749318487066136$. -/
theorem sylvesterSum_three_seventeen_five :
    sylvesterSum (by decide : Nat.Coprime 3 17) (5 : ℚ) 1 = 29081116749318487066136 := by
  have h1 := sylvesterSum_one (K := ℚ) (a := 3) (b := 17) (lam := 5)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  rw [h1]
  simp only [Nat.cast_ofNat]
  norm_num

/-- Repaired concrete evaluation at $(a, b) = (3, 17)$, $\lambda = 1/2$
(line 199, where the source prints $8822132865 / 1073741824$):
$S_1^{(1/2)}(3, 17) = \frac{3242812223}{1073741824}$. -/
theorem sylvesterSum_three_seventeen_half :
    sylvesterSum (by decide : Nat.Coprime 3 17) (1 / 2 : ℚ) 1 = 3242812223 / 1073741824 := by
  have h1 := sylvesterSum_one (K := ℚ) (a := 3) (b := 17) (lam := 1 / 2)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  rw [h1]
  simp only [Nat.cast_ofNat]
  norm_num

/-- Repaired concrete evaluation at $(a, b) = (3, 17)$, $\lambda = -1$
(line 200, where the source prints $408$):
$S_1^{(-1)}(3, 17) = 8$. -/
theorem sylvesterSum_three_seventeen_neg_one :
    sylvesterSum (by decide : Nat.Coprime 3 17) (-1 : ℚ) 1 = 8 := by
  have h1 := sylvesterSum_one (K := ℚ) (a := 3) (b := 17) (lam := -1)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  rw [h1]
  simp only [Nat.cast_ofNat]
  norm_num

/-- Repaired concrete evaluation at $(a, b) = (3, 17)$, $\lambda = -5/3$
(line 201, where the source prints $760508529478902941119864 / 205891132094649$):
$S_1^{(-5/3)}(3, 17) = \frac{24148853362728398417944}{205891132094649}$. -/
theorem sylvesterSum_three_seventeen_neg_five_thirds :
    sylvesterSum (by decide : Nat.Coprime 3 17) (-5 / 3 : ℚ) 1 =
      24148853362728398417944 / 205891132094649 := by
  have h1 := sylvesterSum_one (K := ℚ) (a := 3) (b := 17) (lam := -5 / 3)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  rw [h1]
  simp only [Nat.cast_ofNat]
  norm_num

private lemma sylvesterSum_three_seventeen_of_sq_eq_two {s : ℝ} (hsq : s ^ 2 = 2)
    (hne3 : (2 * s) ≠ 1) (hne17 : (256 * s) ≠ 1) :
    sylvesterSum (by decide : Nat.Coprime 3 17) s 1 = 1129197 + 255082 * s := by
  have hne0 : s ≠ 0 := fun h ↦ by rw [h] at hsq; norm_num at hsq
  have h3 : s ^ 3 = 2 * s := by calc s ^ 3 = s ^ 2 * s := by ring
    _ = 2 * s := by rw [hsq]
  have hs4 : s ^ 4 = 4 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = 4 := by rw [hsq]; norm_num
  have hs5 : s ^ 5 = 4 * s := by calc s ^ 5 = s ^ 4 * s := by ring
    _ = 4 * s := by rw [hs4]
  have hs6 : s ^ 6 = 8 := by calc s ^ 6 = (s ^ 2) ^ 3 := by ring
    _ = 8 := by rw [hsq]; norm_num
  have hs7 : s ^ 7 = 8 * s := by calc s ^ 7 = s ^ 6 * s := by ring
    _ = 8 * s := by rw [hs6]
  have h17 : s ^ 17 = 256 * s := by calc s ^ 17 = (s ^ 2) ^ 8 * s := by ring
    _ = 256 * s := by rw [hsq]; norm_num
  have h20 : s ^ 20 = 1024 := by calc s ^ 20 = (s ^ 2) ^ 10 := by ring
    _ = 1024 := by rw [hsq]; norm_num
  have h50 : s ^ 50 = 33554432 := by calc s ^ 50 = (s ^ 2) ^ 25 := by ring
    _ = 33554432 := by rw [hsq]; norm_num
  have h51 : s ^ 51 = 33554432 * s := by calc s ^ 51 = s ^ 50 * s := by ring
    _ = 33554432 * s := by rw [h50]
  rw [sylvesterSum_one (by decide) (by decide) (by decide) hne0 (by rwa [h3]) (by rwa [h17])]
  norm_num only [Nat.cast_ofNat]
  rw [h3, h17, h20, h50, h51, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hinv0 : s⁻¹ = s / 2 := inv_eq_of_mul_eq_one_right (by linear_combination (1 / 2 : ℝ) * hsq)
  have hinv1 : (s - 1)⁻¹ = s + 1 := inv_eq_of_mul_eq_one_right (by linear_combination hsq)
  have hinv3 : (2 * s - 1)⁻¹ = (2 * s + 1) / 7 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (4 / 7 : ℝ) * hsq)
  have hinv17 : (256 * s - 1)⁻¹ = (256 * s + 1) / 131071 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (65536 / 131071 : ℝ) * hsq)
  simp only [mul_inv, ← inv_pow, hinv0, hinv1, hinv3, hinv17]
  ring_nf
  rw [hsq, h3, hs4, hs5, hs6, hs7]
  ring

/-- Repaired concrete evaluation at $(a, b) = (3, 17)$, $\lambda = \sqrt{2}$ in $\mathbb{R}$
(line 202, where the source prints $34250061 + 6965604\sqrt{2}$):
$S_1^{(\sqrt{2})}(3, 17) = 1129197 + 255082\sqrt{2}$. -/
theorem sylvesterSum_three_seventeen_sqrt_two :
    sylvesterSum (by decide : Nat.Coprime 3 17) (Real.sqrt 2) 1 =
      1129197 + 255082 * Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine sylvesterSum_three_seventeen_of_sq_eq_two hsq (fun h ↦ ?_) (fun h ↦ ?_)
  · have : (2 * Real.sqrt 2 - 1) * (2 * Real.sqrt 2 + 1) = 4 * Real.sqrt 2 ^ 2 - 1 := by ring
    rw [h, hsq] at this
    norm_num at this
  · have : (256 * Real.sqrt 2 - 1) * (256 * Real.sqrt 2 + 1) =
        65536 * Real.sqrt 2 ^ 2 - 1 := by ring
    rw [h, hsq] at this
    norm_num at this

/-- Repaired concrete evaluation at $(a, b) = (3, 17)$, $\lambda = -\sqrt{2}$ in $\mathbb{R}$
(line 202, where the source prints $34250061 - 6965604\sqrt{2}$):
$S_1^{(-\sqrt{2})}(3, 17) = 1129197 - 255082\sqrt{2}$. -/
theorem sylvesterSum_three_seventeen_neg_sqrt_two :
    sylvesterSum (by decide : Nat.Coprime 3 17) (-Real.sqrt 2) 1 =
      1129197 - 255082 * Real.sqrt 2 := by
  have hsq : (-Real.sqrt 2) ^ 2 = 2 := by
    rw [neg_sq]
    exact Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h := sylvesterSum_three_seventeen_of_sq_eq_two hsq (by linarith) (by linarith)
  linarith

/-- Counterexample witnessing that all six printed numerical evaluations on lines 198–202 for
$S_1^{(\lambda)}(3, 17)$ ($\lambda \in \{5, 1/2, -1, -5/3, \sqrt{2}, -\sqrt{2}\}$) differ from
their true values. -/
theorem printed_sylvesterSum_three_seventeen_counterexample :
    sylvesterSum (by decide : Nat.Coprime 3 17) (5 : ℚ) 1 ≠ 900879734470832437423896 ∧
      sylvesterSum (by decide : Nat.Coprime 3 17) (1 / 2 : ℚ) 1 ≠ 8822132865 / 1073741824 ∧
      sylvesterSum (by decide : Nat.Coprime 3 17) (-1 : ℚ) 1 ≠ 408 ∧
      sylvesterSum (by decide : Nat.Coprime 3 17) (-5 / 3 : ℚ) 1 ≠
        760508529478902941119864 / 205891132094649 ∧
      sylvesterSum (by decide : Nat.Coprime 3 17) (Real.sqrt 2) 1 ≠
        34250061 + 6965604 * Real.sqrt 2 ∧
      sylvesterSum (by decide : Nat.Coprime 3 17) (-Real.sqrt 2) 1 ≠
        34250061 - 6965604 * Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [sylvesterSum_three_seventeen_five, sylvesterSum_three_seventeen_half,
    sylvesterSum_three_seventeen_neg_one, sylvesterSum_three_seventeen_neg_five_thirds,
    sylvesterSum_three_seventeen_sqrt_two, sylvesterSum_three_seventeen_neg_sqrt_two]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hval : Real.sqrt 2 = -16560432 / 3355261 := by linarith
    rw [hval] at hsq
    norm_num at hsq
  · have hval : Real.sqrt 2 = 16560432 / 3355261 := by linarith
    rw [hval] at hsq
    norm_num at hsq

end ExplicitFormulas

end Papers.arxiv_2105_08274
