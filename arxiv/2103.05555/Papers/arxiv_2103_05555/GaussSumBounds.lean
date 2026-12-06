module

/- Source paper attribution (adapted work):
Title: $L^p$ maximal estimates for quadratic Weyl sums
Authors: Roger Baker
Source: arXiv:2103.05555 (v1), https://arxiv.org/abs/2103.05555
Copyright: Copyright (c) 2021 Roger Baker
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.NumberTheory.GaussSum.Basic
public import Papers.arxiv_2103_05555.Defs

import PaperLib.NumberTheory.GaussSum.ModulusNorm

/-!
# Bounds and Exact Evaluations for Complete Quadratic Modular Sums (`arXiv:2103.05555v1`)

This module establishes the general upper bound and odd-modulus exact evaluation for the complete
quadratic modular sum `Papers.arxiv_2103_05555.quadModSum q a₁ a₂` ($S(q, a_1, a_2) =
\sum_{y=1}^q e((y a_1 + y^2 a_2)/q)$):

- **General upper bound**: for $q \ge 1$ and $\gcd(q, a_1, a_2) = 1$,
  $|S(q, a_1, a_2)| \le \sqrt{2 q} = \sqrt{2}\, q^{1/2}$, obtained by bridging
  `Papers.arxiv_2103_05555.quadModSum` to `GaussSum.genQuadGaussSum` and splitting on
  $\gcd(|a_2|, q) \mid a_1$.
- **Exact odd-modulus evaluation at $a_2 = 1$**: for every odd $q \ge 1$ and $a_1 \in \mathbb{Z}$,
  completing the square modulo $q$ using the modular inverse of $4 \pmod q$ gives
  $S(q, a_1, 1) = e(-[4, q] a_1^2 / q) \sqrt{q}$ when $q \equiv 1 \pmod 4$ and
  $e(-[4, q] a_1^2 / q) i \sqrt{q}$ when $q \equiv 3 \pmod 4$, hence $|S(q, a_1, 1)| = \sqrt{q}$.
  Because $a_2 = 1$ makes the source coprimality assumption $(q, a_1) = 1$ mathematically
  unnecessary, these theorems omit that hypothesis and generalize the source statement.

## Main declarations

- `Papers.arxiv_2103_05555.quadModSum_eq_genQuadGaussSum`: bridge between
  `Papers.arxiv_2103_05555.quadModSum` and
  `GaussSum.genQuadGaussSum` for $q \ge 1$.
- `Papers.arxiv_2103_05555.norm_quadModSum_le_sqrt_two_mul`,
  `Papers.arxiv_2103_05555.norm_quadModSum_le`: uniform
  upper bound $|S(q, a_1, a_2)| \le \sqrt{2 q} = \sqrt{2}\, q^{1/2}$ for $q \ge 1$ and
  $\gcd(q, \gcd(|a_1|, |a_2|)) = 1$.
- `Papers.arxiv_2103_05555.quadModSum_one_of_odd_mod_four_eq_one`,
  `Papers.arxiv_2103_05555.quadModSum_one_of_odd_mod_four_eq_three`,
  `Papers.arxiv_2103_05555.quadModSum_one_of_odd`:
  exact evaluations of $S(q, a_1, 1)$ for odd $q$ (omitting the unused $\gcd(q, a_1) = 1$).
- `Papers.arxiv_2103_05555.norm_quadModSum_one_of_odd`,
  `Papers.arxiv_2103_05555.norm_quadModSum_one_of_odd_eq_rpow`:
  exact modulus $|S(q, a_1, 1)| = \sqrt{q} = q^{1/2}$ for odd $q$.

## Source correspondence

- `main.tex` (`arXiv:2103.05555v1`):
  - Lemma 3(i) (`main.tex:210-212`): `Papers.arxiv_2103_05555.quadModSum_eq_genQuadGaussSum`,
    `Papers.arxiv_2103_05555.norm_quadModSum_le_sqrt_two_mul`,
    `Papers.arxiv_2103_05555.norm_quadModSum_le`.
  - Lemma 3(ii) (`main.tex:214-222`, generalized by omitting the unused hypothesis
    $(q, a_1) = 1$): `Papers.arxiv_2103_05555.quadModSum_one_of_odd_mod_four_eq_one`,
    `Papers.arxiv_2103_05555.quadModSum_one_of_odd_mod_four_eq_three`,
    `Papers.arxiv_2103_05555.quadModSum_one_of_odd`,
    `Papers.arxiv_2103_05555.norm_quadModSum_one_of_odd`,
    `Papers.arxiv_2103_05555.norm_quadModSum_one_of_odd_eq_rpow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_05555

/-! ### Bridge to generalized quadratic Gauss sums and general upper bound -/

/-- Bridge between `Papers.arxiv_2103_05555.quadModSum q a₁ a₂` and
`GaussSum.genQuadGaussSum a₂ a₁ (q : ℤ)` for $q \ge 1$. -/
theorem quadModSum_eq_genQuadGaussSum {q : ℕ} (hq : 1 ≤ q) (a₁ a₂ : ℤ) :
    quadModSum q a₁ a₂ = GaussSum.genQuadGaussSum a₂ a₁ (q : ℤ) := by
  have : NeZero q := ⟨by omega⟩
  rw [quadModSum_eq_linQuadGaussSum, GaussSum.linQuadGaussSum_eq_sum_stdAddChar,
    GaussSum.genQuadGaussSum_natCast_eq_sum_zmod]
  exact Fintype.sum_congr _ _ fun x ↦ by rw [add_comm]

/-- Uniform bound $|S(q, a_1, a_2)| \le \sqrt{2 q}$ for $q \ge 1$ and
$\gcd(q, \gcd(|a_1|, |a_2|)) = 1$. -/
theorem norm_quadModSum_le_sqrt_two_mul {q : ℕ} (hq : 1 ≤ q) {a₁ a₂ : ℤ}
    (hcop : Nat.Coprime q (Nat.gcd a₁.natAbs a₂.natAbs)) :
    ‖quadModSum q a₁ a₂‖ ≤ Real.sqrt (2 * (q : ℝ)) := by
  rw [quadModSum_eq_genQuadGaussSum hq]
  by_cases hdvd : (Nat.gcd a₂.natAbs q : ℤ) ∣ a₁
  · have ha₁ : Nat.gcd a₂.natAbs q ∣ a₁.natAbs := Int.natCast_dvd.mp hdvd
    have hdiv_gcd : Nat.gcd a₂.natAbs q ∣ Nat.gcd a₁.natAbs a₂.natAbs :=
      Nat.dvd_gcd ha₁ (Nat.gcd_dvd_left _ _)
    have hdiv_one : Nat.gcd a₂.natAbs q ∣ 1 :=
      hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hdiv_gcd
    have ha₂_cop : Nat.Coprime a₂.natAbs q := Nat.eq_one_of_dvd_one hdiv_one
    exact GaussSum.norm_genQuadGaussSum_le a₁ ha₂_cop
  · have hq0 : (q : ℤ) ≠ 0 := by omega
    have hndvd : ¬ ((Nat.gcd a₂.natAbs (q : ℤ).natAbs : ℤ) ∣ a₁) := by
      simpa [Int.natAbs_natCast] using hdvd
    rw [GaussSum.genQuadGaussSum_eq_zero_of_not_dvd hq0 hndvd, norm_zero]
    exact Real.sqrt_nonneg _

/-- Uniform bound $|S(q, a_1, a_2)| \le \sqrt{2}\, q^{1/2}$ for $q \ge 1$ and
$\gcd(q, \gcd(|a_1|, |a_2|)) = 1$. -/
theorem norm_quadModSum_le {q : ℕ} (hq : 1 ≤ q) {a₁ a₂ : ℤ}
    (hcop : Nat.Coprime q (Nat.gcd a₁.natAbs a₂.natAbs)) :
    ‖quadModSum q a₁ a₂‖ ≤ Real.sqrt 2 * (q : ℝ) ^ (1 / 2 : ℝ) := by
  calc ‖quadModSum q a₁ a₂‖
      ≤ Real.sqrt (2 * (q : ℝ)) := norm_quadModSum_le_sqrt_two_mul hq hcop
    _ = Real.sqrt 2 * Real.sqrt (q : ℝ) := Real.sqrt_mul (by norm_num) (q : ℝ)
    _ = Real.sqrt 2 * (q : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow (q : ℝ)]

/-! ### Exact odd-modulus evaluation at quadratic coefficient `a₂ = 1` -/

private lemma quadModSum_one_of_odd_aux {q : ℕ} (hq : Odd q) (a₁ : ℤ) :
    quadModSum q a₁ 1 =
      CircleMethod.stdExp (-(((((4 : ZMod q)⁻¹).val : ℝ) * (a₁ : ℝ) ^ 2) / q)) *
        (Complex.I ^ ((q - 1) / 2 % 2) * (Real.sqrt (q : ℝ) : ℂ)) := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  rw [quadModSum_eq_linQuadGaussSum]
  obtain ⟨s, hs, hlin⟩ :=
    GaussSum.exists_linQuadGaussSum_eq_stdAddChar_mul_quadGaussSum (p₁ := (1 : ℤ)) a₁ hq
      (by simp)
  have h4_cop : Nat.Coprime 4 q := by
    simpa [show 2 ^ 2 = 4 from rfl] using (Nat.coprime_two_left.mpr hq).pow_left 2
  have h4_inv : (4 : ZMod q) * (4 : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 4 h4_cop
  have hs_sq : s ^ 2 = (4 : ZMod q)⁻¹ * (a₁ : ZMod q) ^ 2 := by
    have h4s : (4 : ZMod q) * s ^ 2 = (a₁ : ZMod q) ^ 2 := by
      have h2s : 2 * s = (a₁ : ZMod q) := by simpa using hs
      calc (4 : ZMod q) * s ^ 2
          = (2 * s) ^ 2 := by ring
        _ = (a₁ : ZMod q) ^ 2 := by rw [h2s]
    calc s ^ 2
        = ((4 : ZMod q) * (4 : ZMod q)⁻¹) * s ^ 2 := by rw [h4_inv, one_mul]
      _ = (4 : ZMod q)⁻¹ * ((4 : ZMod q) * s ^ 2) := by ring
      _ = (4 : ZMod q)⁻¹ * (a₁ : ZMod q) ^ 2 := by rw [h4s]
  have hchar :
      ZMod.stdAddChar (-(((1 : ℤ) : ZMod q) * s ^ 2)) =
        CircleMethod.stdExp (-(((((4 : ZMod q)⁻¹).val : ℝ) * (a₁ : ℝ) ^ 2) / q)) := by
    let m : ℤ := -((((4 : ZMod q)⁻¹).val : ℤ) * a₁ ^ 2)
    have hm_zmod : (m : ZMod q) = -(((1 : ℤ) : ZMod q) * s ^ 2) := by
      dsimp only [m]
      rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_pow,
        ← hs_sq, Int.cast_one, one_mul]
    have hm_real : (m : ℝ) / q = -(((((4 : ZMod q)⁻¹).val : ℝ) * (a₁ : ℝ) ^ 2) / q) := by
      dsimp only [m]
      push_cast
      ring
    rw [← hm_zmod, ← hm_real, CircleMethod.stdExp_div_eq_stdAddChar]
  rw [hlin, hchar, ZMod.quadGaussSum_one_of_odd_eq_I_pow hq]

/-- Exact evaluation of $S(q, a_1, 1)$ when $q$ is odd and $q \equiv 1 \pmod 4$:
$S(q, a_1, 1) = e(-[4, q] a_1^2 / q) \sqrt{q}$. -/
theorem quadModSum_one_of_odd_mod_four_eq_one {q : ℕ} (hq : Odd q) (hq4 : q % 4 = 1) (a₁ : ℤ) :
    quadModSum q a₁ 1 =
      CircleMethod.stdExp (-(((((4 : ZMod q)⁻¹).val : ℝ) * (a₁ : ℝ) ^ 2) / q)) *
        (Real.sqrt (q : ℝ) : ℂ) := by
  have hpow : (q - 1) / 2 % 2 = 0 := by omega
  rw [quadModSum_one_of_odd_aux hq a₁, hpow, pow_zero, one_mul]

/-- Exact evaluation of $S(q, a_1, 1)$ when $q$ is odd and $q \equiv 3 \pmod 4$:
$S(q, a_1, 1) = e(-[4, q] a_1^2 / q)\, i \sqrt{q}$. -/
theorem quadModSum_one_of_odd_mod_four_eq_three {q : ℕ} (hq : Odd q) (hq4 : q % 4 = 3) (a₁ : ℤ) :
    quadModSum q a₁ 1 =
      CircleMethod.stdExp (-(((((4 : ZMod q)⁻¹).val : ℝ) * (a₁ : ℝ) ^ 2) / q)) *
        (Complex.I * (Real.sqrt (q : ℝ) : ℂ)) := by
  have hpow : (q - 1) / 2 % 2 = 1 := by omega
  rw [quadModSum_one_of_odd_aux hq a₁, hpow, pow_one]

/-- Unified exact evaluation of $S(q, a_1, 1)$ for every odd modulus $q$ and integer $a_1$. -/
theorem quadModSum_one_of_odd {q : ℕ} (hq : Odd q) (a₁ : ℤ) :
    quadModSum q a₁ 1 =
      if q % 4 = 1 then
        CircleMethod.stdExp (-(((((4 : ZMod q)⁻¹).val : ℝ) * (a₁ : ℝ) ^ 2) / q)) *
          (Real.sqrt (q : ℝ) : ℂ)
      else
        CircleMethod.stdExp (-(((((4 : ZMod q)⁻¹).val : ℝ) * (a₁ : ℝ) ^ 2) / q)) *
          (Complex.I * (Real.sqrt (q : ℝ) : ℂ)) := by
  by_cases hq4 : q % 4 = 1
  · rw [ite_eq_left hq4]
    exact quadModSum_one_of_odd_mod_four_eq_one hq hq4 a₁
  · obtain ⟨k, rfl⟩ := hq
    have hq4' : (2 * k + 1) % 4 = 3 := by omega
    rw [ite_eq_right hq4]
    exact quadModSum_one_of_odd_mod_four_eq_three ⟨k, rfl⟩ hq4' a₁

/-- Exact modulus $|S(q, a_1, 1)| = \sqrt{q}$ for every odd modulus $q$ and integer $a_1$. -/
theorem norm_quadModSum_one_of_odd {q : ℕ} (hq : Odd q) (a₁ : ℤ) :
    ‖quadModSum q a₁ 1‖ = Real.sqrt (q : ℝ) := by
  rw [quadModSum_one_of_odd hq a₁]
  split_ifs <;>
    simp only [norm_mul, CircleMethod.norm_stdExp, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]

/-- Exact modulus $|S(q, a_1, 1)| = q^{1/2}$ for every odd modulus $q$ and integer $a_1$. -/
theorem norm_quadModSum_one_of_odd_eq_rpow {q : ℕ} (hq : Odd q) (a₁ : ℤ) :
    ‖quadModSum q a₁ 1‖ = (q : ℝ) ^ (1 / 2 : ℝ) := by
  rw [norm_quadModSum_one_of_odd hq a₁, Real.sqrt_eq_rpow]

end Papers.arxiv_2103_05555
