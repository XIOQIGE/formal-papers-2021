module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashi Chourasiya, Md Kashif Jamal,
   Bibekananda Maji, "A new Ramanujan-type identity for $L(2k+1,\chi_1)$", arXiv:2112.09322,
   https://arxiv.org/abs/2112.09322, DOI: https://doi.org/10.1007/s11139-022-00661-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09322.GrosswaldIdentity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Classical Zeta, Tan-Tanh, and Prime-Character Ramanujan Identities

This module formalizes under standard Lean axioms the classical identities of Section 1 and the
prime-character and $p = 2$ Malurkar-Berndt Ramanujan-type identities of Section 2 of Chourasiya,
Jamal, and Maji (`arXiv:2112.09322`), deduced from the upper-half-plane Grosswald transformation
formulas in `Papers.arxiv_2112_09322.GrosswaldIdentity` together with the Mittag-Leffler
partial-fraction expansion of tangent and hyperbolic tangent products.

Companion Section 2 hyperbolic-tangent evaluations and corollaries live in
`Papers.arxiv_2112_09322.RamanujanCorollaries`.

## Main declarations

In `namespace Papers.arxiv_2112_09322`:
* `euler_zeta_even`: Euler's even-zeta Bernoulli formula for $\zeta(2k)$.
* `ramanujan_odd_zeta_identity`, `lerch_zeta_four_mul_add_three`: Ramanujan's odd-zeta identity for
  $k \in \mathbb{Z} \setminus \{0\}$ and Lerch's formula for $\zeta(4k+3)$.
* `ramanujan_tan_mul_tanh`: Ramanujan's partial-fraction identity for
  $\frac{\pi}{4}\tan(\frac{\pi x}{2})\tanh(\frac{\pi y}{2})$ whenever $\mathrm{Re}(y/x) \ne 0$.
* `ramanujan_char_analogue_pos`, `ramanujan_char_analogue`: prime-character Ramanujan-type identity
  for $L(2k+1, \chi_1)$ across all $k \ge 1$ and $k \in \mathbb{Z} \setminus \{0\}$.
* `malurkar_berndt_ramanujan_identity`, `malurkar_berndt_ramanujan_identity_pos`: $p = 2$
  Malurkar-Berndt identities for $\zeta(2k+1)(1 - 2^{-(2k+1)})$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09322`):
* Section 1, Eq. (1.1): `euler_zeta_even`.
* Section 1, Eq. (1.2): `ramanujan_odd_zeta_identity`.
* Section 1, Eq. (1.3): `lerch_zeta_four_mul_add_three`.
* Section 1, Eq. (1.9): `ramanujan_tan_mul_tanh`.
* Section 2, Theorem 2.1 (`\label{thm_analogue_ramanujan}`, Eq. (2.1)
  `\label{eq_analogue_ramanujan}`) and Remark 1: `malurkar_berndt_ramanujan_identity`,
  `malurkar_berndt_ramanujan_identity_pos`.
* Section 2, Theorem 2.3 (`\label{thm_gen_rama_analogue}`, Eq. (2.5)
  `\label{eqn_gen_rama_analogue}`): `ramanujan_char_analogue_pos`, `ramanujan_char_analogue`.
-/

@[expose] public section

namespace Papers.arxiv_2112_09322

open Finset Filter
open scoped Topology

/-! ### Section 1: Imaginary-axis scaling helpers and classical zeta identities -/

private lemma sq_mul_alpha_mul_beta_eq_pi_sq {q α β : ℝ} (hq : 0 < q)
    (hαβ : α * β = Real.pi ^ 2 / q ^ 2) :
    (q : ℂ) ^ 2 * (α : ℂ) * (β : ℂ) = (Real.pi : ℂ) ^ 2 := by
  have hR : q ^ 2 * α * β = Real.pi ^ 2 := by
    have hqR : q ^ 2 ≠ 0 := pow_ne_zero 2 hq.ne'
    calc q ^ 2 * α * β = q ^ 2 * (α * β) := by ring
      _ = q ^ 2 * (Real.pi ^ 2 / q ^ 2) := by rw [hαβ]
      _ = Real.pi ^ 2 := mul_div_cancel₀ _ hqR
  exact_mod_cast hR

private lemma neg_one_div_sq_mul_imag {q α β : ℝ} (hq : 0 < q) (hα : 0 < α)
    (hαβ : α * β = Real.pi ^ 2 / q ^ 2) :
    -1 / ((q : ℂ) ^ 2 * (Complex.I * (α : ℂ) / Real.pi)) = Complex.I * (β : ℂ) / Real.pi := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrel := sq_mul_alpha_mul_beta_eq_pi_sq hq hαβ
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 hq0)
    (div_ne_zero (mul_ne_zero Complex.I_ne_zero hα0) hpi))]
  field_simp [hpi]
  calc -(Real.pi : ℂ) ^ 2 = -((q : ℂ) ^ 2 * (α : ℂ) * (β : ℂ)) := by rw [hrel]
    _ = Complex.I ^ 2 * (β : ℂ) * (q : ℂ) ^ 2 * (α : ℂ) := by rw [Complex.I_sq]; ring

private lemma imag_mul_eq_pi_I_div {q α β : ℝ} (hq : 0 < q) (hαβ : α * β = Real.pi ^ 2 / q ^ 2) :
    (Complex.I * (q : ℂ) * (α : ℂ) / Real.pi) * (β : ℂ) = (Real.pi : ℂ) * Complex.I / (q : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrel := sq_mul_alpha_mul_beta_eq_pi_sq hq hαβ
  field_simp [hq0, hpi]
  rw [hrel]

private lemma imag_mul_sq_eq {q α β : ℝ} (hq : 0 < q) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2 / q ^ 2) :
    ((Complex.I * (α : ℂ) / Real.pi) * (q : ℂ)) ^ 2 = -(α : ℂ) / (β : ℂ) := by
  have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrel := sq_mul_alpha_mul_beta_eq_pi_sq hq hαβ
  field_simp [hβ0, hpi]
  rw [Complex.I_sq]
  linear_combination -(α : ℂ) * hrel

private lemma four_mul_zpow_neg_mul_imag_pow {q α β : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2 / q ^ 2) (m : ℕ) :
    (4 * (α : ℂ)) ^ (-(m : ℤ)) * ((Complex.I * (α : ℂ) / Real.pi) * (q : ℂ)) ^ (2 * m) =
      (-4 * (β : ℂ)) ^ (-(m : ℤ)) := by
  have h4α : (4 * (α : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hα.ne')
  have h4β : (-4 * (β : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hβ.ne')
  have hquot : -(α : ℂ) / (β : ℂ) = (4 * (α : ℂ)) / (-4 * (β : ℂ)) := by
    field_simp [h4β]
  rw [pow_mul, imag_mul_sq_eq hq hβ hαβ, hquot, div_pow, zpow_neg, zpow_natCast,
    zpow_neg, zpow_natCast, inv_mul_eq_div, div_div_cancel_left₀ (pow_ne_zero m h4α), ← one_div]

private lemma four_mul_zpow_pos_mul_imag_zpow {q α β : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2 / q ^ 2) (m : ℕ) :
    (4 * (α : ℂ)) ^ ((m : ℤ) + 1) *
        ((Complex.I * (α : ℂ) / Real.pi) * (q : ℂ)) ^ (-(2 * (m : ℤ) + 2)) =
      (-4 * (β : ℂ)) ^ ((m : ℤ) + 1) := by
  have h4α : (4 * (α : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hα.ne')
  have h4β : (-4 * (β : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hβ.ne')
  have hquot : -(α : ℂ) / (β : ℂ) = (4 * (α : ℂ)) / (-4 * (β : ℂ)) := by
    field_simp [h4β]
  rw [show (-(2 * (m : ℤ) + 2)) = -((2 * (m + 1) : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
    pow_mul, imag_mul_sq_eq hq hβ hαβ, hquot, div_pow, inv_div,
    show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast,
    mul_div_cancel₀ _ (pow_ne_zero (m + 1) h4α)]

private lemma bernoulli_monomial_imag_scale {q α β : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2 / q ^ 2) {m j : ℕ} (hj : j ≤ m + 1) :
    (4 * (α : ℂ)) ^ (-(m : ℤ)) *
        ((2 * Real.pi * Complex.I) ^ (2 * m + 1) /
          (2 * (Complex.I * (α : ℂ) / Real.pi) * (q : ℂ) ^ (2 * m + 2))) *
        ((q : ℂ) * (Complex.I * (α : ℂ) / Real.pi)) ^ (2 * m + 2 - 2 * j) =
      (-1 : ℂ) ^ ((j : ℤ) - 1) * (α : ℂ) ^ ((m : ℤ) + 1 - (j : ℤ)) * (β : ℂ) ^ (j : ℤ) := by
  let z : ℂ := Complex.I * (α : ℂ) / Real.pi
  let u : ℂ := (q : ℂ) * z
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz0 : z ≠ 0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero hα0) hpi
  have hu0 : u ≠ 0 := mul_ne_zero hq0 hz0
  have huβ : u * (β : ℂ) = (Real.pi : ℂ) * Complex.I / (q : ℂ) := by
    dsimp [u, z]; rw [show (q : ℂ) * (Complex.I * (α : ℂ) / Real.pi) =
      Complex.I * (q : ℂ) * (α : ℂ) / Real.pi by ring]
    exact imag_mul_eq_pi_I_div hq hαβ
  have hu_sq : u ^ 2 = -(α : ℂ) / (β : ℂ) := by
    dsimp [u, z]; rw [mul_comm (q : ℂ)]; exact imag_mul_sq_eq hq hβ hαβ
  have hmid : ((2 * Real.pi * Complex.I) ^ (2 * m + 1) / (2 * z * (q : ℂ) ^ (2 * m + 2))) *
      u ^ (2 * m + 2 - 2 * j) =
      (2 : ℂ) ^ (2 * m) * (β : ℂ) ^ (2 * m + 1) * (u ^ 2) ^ (2 * m + 1 - j) := by
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * m + 1) / (2 * z * (q : ℂ) ^ (2 * m + 2)) =
        (2 : ℂ) ^ (2 * m) * (((Real.pi : ℂ) * Complex.I / (q : ℂ)) ^ (2 * m + 1) / u) := by
      dsimp [u]
      rw [show (2 * (Real.pi : ℂ) * Complex.I) = 2 * ((Real.pi : ℂ) * Complex.I) by ring,
        mul_pow, pow_succ (2 : ℂ) (2 * m), pow_succ (q : ℂ) (2 * m + 1), div_pow]
      field_simp [hq0, hz0]
    have h2 : ((2 : ℂ) ^ (2 * m) * (((u * (β : ℂ)) ^ (2 * m + 1)) / u)) =
        (2 : ℂ) ^ (2 * m) * (u ^ (2 * m) * (β : ℂ) ^ (2 * m + 1)) := by
      rw [mul_pow, pow_succ' u (2 * m)]
      field_simp [hu0]
    rw [h1, ← huβ, h2, mul_assoc, mul_comm (u ^ (2 * m)), mul_assoc, ← pow_add,
      show 2 * m + (2 * m + 2 - 2 * j) = 2 * (2 * m + 1 - j) by omega, pow_mul]
    ring
  change (4 * (α : ℂ)) ^ (-(m : ℤ)) *
      ((2 * Real.pi * Complex.I) ^ (2 * m + 1) / (2 * z * (q : ℂ) ^ (2 * m + 2))) *
      u ^ (2 * m + 2 - 2 * j) = _
  rw [mul_assoc, hmid, hu_sq, show -(α : ℂ) / (β : ℂ) = (-1 : ℂ) * (α : ℂ) / (β : ℂ) by ring,
    div_pow, mul_pow, zpow_neg, zpow_natCast, mul_pow,
    show (4 : ℂ) ^ m = (2 : ℂ) ^ (2 * m) by rw [pow_mul]; norm_num]
  have hsign : (-1 : ℂ) ^ (2 * m + 1 - j) = (-1 : ℂ) ^ ((j : ℤ) - 1) := by
    rw [← zpow_natCast (-1 : ℂ), show ((2 * m + 1 - j : ℕ) : ℤ) =
      ((j : ℤ) - 1) + 2 * ((m : ℤ) + 1 - (j : ℤ)) by omega,
      zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
      mul_one]
  have hα_pow : ((α : ℂ) ^ m)⁻¹ * (α : ℂ) ^ (2 * m + 1 - j) =
      (α : ℂ) ^ ((m : ℤ) + 1 - (j : ℤ)) := by
    rw [← zpow_natCast (α : ℂ) m, ← zpow_neg, ← zpow_natCast (α : ℂ) (2 * m + 1 - j),
      ← zpow_add₀ hα0]
    congr 1; omega
  have hβ_pow : (β : ℂ) ^ (2 * m + 1) / (β : ℂ) ^ (2 * m + 1 - j) = (β : ℂ) ^ (j : ℤ) := by
    rw [← zpow_natCast (β : ℂ) (2 * m + 1), ← zpow_natCast (β : ℂ) (2 * m + 1 - j),
      ← zpow_sub₀ hβ0]
    congr 1; omega
  calc ((2 : ℂ) ^ (2 * m) * (α : ℂ) ^ m)⁻¹ *
        ((2 : ℂ) ^ (2 * m) * (β : ℂ) ^ (2 * m + 1) *
          ((-1 : ℂ) ^ (2 * m + 1 - j) * (α : ℂ) ^ (2 * m + 1 - j) /
            (β : ℂ) ^ (2 * m + 1 - j)))
      = (-1 : ℂ) ^ (2 * m + 1 - j) * (((α : ℂ) ^ m)⁻¹ * (α : ℂ) ^ (2 * m + 1 - j)) *
          ((β : ℂ) ^ (2 * m + 1) / (β : ℂ) ^ (2 * m + 1 - j)) *
          (((2 : ℂ) ^ (2 * m))⁻¹ * (2 : ℂ) ^ (2 * m)) := by ring
    _ = (-1 : ℂ) ^ ((j : ℤ) - 1) * (α : ℂ) ^ ((m : ℤ) + 1 - (j : ℤ)) * (β : ℂ) ^ (j : ℤ) := by
        rw [hsign, hα_pow, hβ_pow, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]

/-- **Euler's formula for $\zeta(2k)$**: for every integer $k \ge 1$,
$$\zeta(2k) = (-1)^{k + 1}\,\frac{(2\pi)^{2k}\,B_{2k}}{2\,(2k)!}.$$ -/
theorem euler_zeta_even {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta (2 * (k : ℂ)) =
      (-1 : ℂ) ^ (k + 1) * ((2 * Real.pi : ℂ) ^ (2 * k) * (bernoulli (2 * k) : ℂ)) /
        (2 * (2 * k).factorial) := by
  have hk0 : k ≠ 0 := by omega
  rw [riemannZeta_two_mul_nat hk0, mul_pow,
    show (2 : ℂ) ^ (2 * k) = 2 * (2 : ℂ) ^ (2 * k - 1) by
      conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
      ring]
  have hfac : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac]

/-- **Ramanujan's identity for $\zeta(2k + 1)$**: for any positive real numbers $\alpha, \beta > 0$
satisfying $\alpha \beta = \pi^2$ and any nonzero integer $k \in \mathbb{Z} \setminus \{0\}$,
$$(4\alpha)^{-k}\!\left(\frac{1}{2}\,\zeta(2k + 1)
    + \sum_{n=1}^\infty \frac{n^{-(2k+1)}}{e^{2\alpha n} - 1}\right)
  - (-4\beta)^{-k}\!\left(\frac{1}{2}\,\zeta(2k + 1)
    + \sum_{n=1}^\infty \frac{n^{-(2k+1)}}{e^{2\beta n} - 1}\right)
  = \sum_{j=0}^{k+1} (-1)^{j-1}\,\frac{B_{2j}}{(2j)!}\,\frac{B_{2k+2-2j}}{(2k+2-2j)!}\,
      \alpha^{k+1-j}\beta^j.$$ -/
theorem ramanujan_odd_zeta_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {k : ℤ} (hk : k ≠ 0) :
    (4 * (α : ℂ)) ^ (-k) *
        ((1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) +
          ∑' n : ℕ+, ((n : ℂ) ^ (-(2 * k + 1))) / (Complex.exp (2 * (α : ℂ) * (n : ℂ)) - 1)) -
      (-4 * (β : ℂ)) ^ (-k) *
        ((1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) +
          ∑' n : ℕ+, ((n : ℂ) ^ (-(2 * k + 1))) / (Complex.exp (2 * (β : ℂ) * (n : ℂ)) - 1)) =
      ∑ j ∈ Finset.Icc (0 : ℤ) (k + 1),
        (-1 : ℂ) ^ (j - 1) *
          ((bernoulli (2 * j.toNat) : ℂ) / (2 * j.toNat).factorial) *
          ((bernoulli (2 * (k + 1 - j).toNat) : ℂ) / (2 * (k + 1 - j).toNat).factorial) *
          (α : ℂ) ^ (k + 1 - j) * (β : ℂ) ^ j := by
  have hαβ1 : α * β = Real.pi ^ 2 / (1 : ℝ) ^ 2 := by simpa using hαβ
  let z : ℂ := Complex.I * (α : ℂ) / Real.pi
  have hz : 0 < z.im := im_I_mul_ofReal_div_pi hα
  have hinv : -1 / z = Complex.I * (β : ℂ) / Real.pi := by
    simpa [z] using neg_one_div_sq_mul_imag zero_lt_one hα hαβ1
  have htsum : ∀ {x : ℝ}, 0 < x →
      (∑' n : ℕ+, ((n : ℂ) ^ (-(2 * k + 1))) / (Complex.exp (2 * (x : ℂ) * (n : ℂ)) - 1)) =
        divisorLambertF (2 * (k : ℂ) + 1) (Complex.I * (x : ℂ) / Real.pi) := by
    intro x hx
    rw [divisorLambertF_imag_eq_tsum_div_exp (2 * (k : ℂ) + 1) hx]
    refine tsum_congr fun n ↦ ?_
    rw [show -(2 * (k : ℂ) + 1) = ((-(2 * k + 1) : ℤ) : ℂ) by push_cast; ring,
      Complex.cpow_intCast, mul_right_comm (2 : ℂ) (x : ℂ) (n : ℂ)]
  rw [htsum hα, htsum hβ, ← hinv]
  change (4 * (α : ℂ)) ^ (-k) *
        ((1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) + divisorLambertF (2 * (k : ℂ) + 1) z) -
      (-4 * (β : ℂ)) ^ (-k) *
        ((1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) +
          divisorLambertF (2 * (k : ℂ) + 1) (-1 / z)) = _
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hk_neg) with rfl | hk_lt
    · -- Case `k = -1`
      have htr := divisorLambertF_neg_one_transform hz
      have hz_neg1 : riemannZeta (-1 : ℂ) = -(bernoulli 2 : ℂ) / 2 := by
        have h := riemannZeta_neg_nat_eq_bernoulli 1
        norm_num at h
        rw [h]
        norm_num [bernoulli]
      have hscale := four_mul_zpow_pos_mul_imag_zpow zero_lt_one hα hβ hαβ1 0
      simp only [CharP.cast_eq_zero, zero_add, mul_zero, Complex.ofReal_one, mul_one] at hscale
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      have hanom : (4 * (α : ℂ)) * (1 / (4 * Real.pi * Complex.I * z)) = -1 := by
        dsimp [z]
        field_simp [hpi, hα0, Complex.I_ne_zero]
        rw [Complex.I_sq]; ring
      have hneg1_eq : (-(-1 : ℤ)) = 1 := by decide
      have hrhs_eq : (∑ j ∈ Finset.Icc (0 : ℤ) (-1 + 1),
          (-1 : ℂ) ^ (j - 1) *
            ((bernoulli (2 * j.toNat) : ℂ) / (2 * j.toNat).factorial) *
            ((bernoulli (2 * (-1 + 1 - j).toNat) : ℂ) / (2 * (-1 + 1 - j).toNat).factorial) *
            (α : ℂ) ^ (-1 + 1 - j) * (β : ℂ) ^ j) = -1 := by
        rw [show (-1 : ℤ) + 1 = 0 by omega, Finset.Icc_self, Finset.sum_singleton]
        norm_num
      have h_z_arg : (2 : ℂ) * ((-1 : ℤ) : ℂ) + 1 = -1 := by norm_num
      change (4 * (α : ℂ)) ^ (-(-1 : ℤ)) *
            ((1 / 2 : ℂ) * riemannZeta (2 * ((-1 : ℤ) : ℂ) + 1) +
              divisorLambertF (2 * ((-1 : ℤ) : ℂ) + 1) z) -
          (-4 * (β : ℂ)) ^ (-(-1 : ℤ)) *
            ((1 / 2 : ℂ) * riemannZeta (2 * ((-1 : ℤ) : ℂ) + 1) +
              divisorLambertF (2 * ((-1 : ℤ) : ℂ) + 1) (-1 / z)) =
          ∑ j ∈ Finset.Icc (0 : ℤ) (-1 + 1),
            (-1 : ℂ) ^ (j - 1) *
              ((bernoulli (2 * j.toNat) : ℂ) / (2 * j.toNat).factorial) *
              ((bernoulli (2 * (-1 + 1 - j).toNat) : ℂ) / (2 * (-1 + 1 - j).toNat).factorial) *
              (α : ℂ) ^ (-1 + 1 - j) * (β : ℂ) ^ j
      rw [hrhs_eq, hneg1_eq, zpow_one, h_z_arg, hz_neg1, ← hscale, zpow_one]
      have hlin : (4 * (α : ℂ)) *
            ((1 / 2 : ℂ) * (-(bernoulli 2 : ℂ) / 2) + divisorLambertF (-1) z) -
          ((4 * (α : ℂ)) * z ^ (-2 : ℤ)) *
            ((1 / 2 : ℂ) * (-(bernoulli 2 : ℂ) / 2) + divisorLambertF (-1) (-1 / z)) =
          (4 * (α : ℂ)) * (1 / (4 * Real.pi * Complex.I * z)) := by
        linear_combination (4 * (α : ℂ)) * htr
      rw [hlin, hanom]
    · -- Case `k ≤ -2`: write `k = -(m + 1)` with `m ≥ 1`
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -((m : ℤ) + 1) :=
        ⟨(-k - 1).toNat, by omega⟩
      have hm : 1 ≤ m := by omega
      have hIcc : Finset.Icc (0 : ℤ) (-((m : ℤ) + 1) + 1) = ∅ :=
        Finset.Icc_eq_empty (by omega)
      have hw : (2 : ℂ) * ((-((m : ℤ) + 1) : ℤ) : ℂ) + 1 = -(2 * (m : ℂ) + 1) := by
        push_cast; ring
      have hzeta : riemannZeta (-(2 * (m : ℂ) + 1)) =
          -(bernoulli (2 * m + 2) : ℂ) / (2 * (m : ℂ) + 2) := by
        have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
        rw [show -(2 * (m : ℂ) + 1) = -((2 * m + 1 : ℕ) : ℂ) by push_cast; ring,
          riemannZeta_neg_nat_eq_bernoulli (2 * m + 1), hodd.neg_one_pow,
          show 2 * m + 1 + 1 = 2 * m + 2 by omega]
        push_cast; ring
      have htr := divisorLambertF_neg_odd_of_pos_transform hm hz
      have hscale := four_mul_zpow_pos_mul_imag_zpow zero_lt_one hα hβ hαβ1 m
      simp only [Complex.ofReal_one, mul_one] at hscale
      rw [hIcc, Finset.sum_empty, neg_neg, hw, hzeta, ← hscale]
      have h4m : (4 * (m : ℂ) + 4) = 2 * (2 * (m : ℂ) + 2) := by ring
      rw [h4m, div_mul_eq_div_div_swap] at htr
      linear_combination (4 * (α : ℂ)) ^ ((m : ℤ) + 1) * htr
  · exact absurd rfl hk
  · -- Case `k ≥ 1`: write `k = m` with `m ≥ 1`
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    have hm : 1 ≤ m := by omega
    have hgw := grosswald_identity_sum hm hz
    have hscale := four_mul_zpow_neg_mul_imag_pow zero_lt_one hα hβ hαβ1 m
    simp only [Complex.ofReal_one, mul_one] at hscale
    have hlhs : (4 * (α : ℂ)) ^ (-(m : ℤ)) *
          ((1 / 2 : ℂ) * riemannZeta (2 * ((m : ℤ) : ℂ) + 1) +
            divisorLambertF (2 * ((m : ℤ) : ℂ) + 1) z) -
        (-4 * (β : ℂ)) ^ (-(m : ℤ)) *
          ((1 / 2 : ℂ) * riemannZeta (2 * ((m : ℤ) : ℂ) + 1) +
            divisorLambertF (2 * ((m : ℤ) : ℂ) + 1) (-1 / z)) =
        (4 * (α : ℂ)) ^ (-(m : ℤ)) *
          ((2 * Real.pi * Complex.I) ^ (2 * m + 1) / (2 * z) *
            ∑ j ∈ Finset.range (m + 2),
              z ^ (2 * m + 2 - 2 * j) *
                ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
                ((bernoulli (2 * m + 2 - 2 * j) : ℂ) / (2 * m + 2 - 2 * j).factorial)) := by
      rw [Int.cast_natCast, ← hscale]
      linear_combination (4 * (α : ℂ)) ^ (-(m : ℤ)) * hgw
    rw [hlhs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun (j : ℕ) _ ↦ (j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ hij; exact Int.ofNat.inj hij
    · intro j hj
      obtain ⟨hj0, hjm⟩ := Finset.mem_Icc.mp hj
      exact ⟨j.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hj0⟩
    · intro j hj
      have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmon := bernoulli_monomial_imag_scale zero_lt_one hα hβ hαβ1 hjm
      simp only [Complex.ofReal_one, one_pow, mul_one, one_mul] at hmon
      have hto1 : (j : ℤ).toNat = j := Int.toNat_natCast j
      have hto2 : 2 * ((m : ℤ) + 1 - (j : ℤ)).toNat = 2 * m + 2 - 2 * j := by omega
      rw [hto1, hto2]
      calc (4 * (α : ℂ)) ^ (-(m : ℤ)) *
            ((2 * Real.pi * Complex.I) ^ (2 * m + 1) / (2 * z) *
              (z ^ (2 * m + 2 - 2 * j) *
                ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
                ((bernoulli (2 * m + 2 - 2 * j) : ℂ) / (2 * m + 2 - 2 * j).factorial)))
          = ((4 * (α : ℂ)) ^ (-(m : ℤ)) *
              ((2 * Real.pi * Complex.I) ^ (2 * m + 1) / (2 * z)) *
              z ^ (2 * m + 2 - 2 * j)) *
            (((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
              ((bernoulli (2 * m + 2 - 2 * j) : ℂ) / (2 * m + 2 - 2 * j).factorial)) := by ring
        _ = _ := by rw [hmon]; ring

/-- **Lerch's formula for $\zeta(4k + 3)$**: for every integer $k \ge 0$,
$$\zeta(4k + 3) = \pi^{4k+3}\,2^{4k+2} \sum_{j=0}^{2k+2}
    (-1)^{j+1}\,\frac{B_{2j}}{(2j)!}\,\frac{B_{4k+4-2j}}{(4k+4-2j)!}
  - 2 \sum_{n=1}^\infty \frac{1}{n^{4k+3}\,(e^{2\pi n} - 1)}.$$ -/
theorem lerch_zeta_four_mul_add_three (k : ℕ) :
    riemannZeta (4 * (k : ℂ) + 3) =
      (Real.pi : ℂ) ^ (4 * k + 3) * (2 : ℂ) ^ (4 * k + 2) *
        (∑ j ∈ Finset.Icc 0 (2 * k + 2),
          (-1 : ℂ) ^ (j + 1) * ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (4 * k + 4 - 2 * j) : ℂ) / (4 * k + 4 - 2 * j).factorial)) -
      2 * ∑' n : ℕ+,
        1 / ((n : ℂ) ^ (4 * k + 3) * (Complex.exp (2 * Real.pi * (n : ℂ)) - 1)) := by
  have hk_ne : (2 * (k : ℤ) + 1) ≠ 0 := by omega
  have hram := ramanujan_odd_zeta_identity Real.pi_pos Real.pi_pos (sq Real.pi).symm hk_ne
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h4pi0 : (4 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi0
  have hodd_neg : (-4 * (Real.pi : ℂ)) ^ (-(2 * (k : ℤ) + 1)) =
      -((4 * (Real.pi : ℂ)) ^ (-(2 * (k : ℤ) + 1))) := by
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [show (-(2 * (k : ℤ) + 1)) = -((2 * k + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
      show (-4 * (Real.pi : ℂ)) = (-1 : ℂ) * (4 * (Real.pi : ℂ)) by ring,
      mul_pow, hodd.neg_one_pow, neg_one_mul, inv_neg]
  have hz_arg : (2 : ℂ) * ((2 * (k : ℤ) + 1 : ℤ) : ℂ) + 1 = 4 * (k : ℂ) + 3 := by push_cast; ring
  have hser : (∑' n : ℕ+,
        ((n : ℂ) ^ (-(2 * (2 * (k : ℤ) + 1) + 1))) /
          (Complex.exp (2 * (Real.pi : ℂ) * (n : ℂ)) - 1)) =
      ∑' n : ℕ+,
        1 / ((n : ℂ) ^ (4 * k + 3) * (Complex.exp (2 * Real.pi * (n : ℂ)) - 1)) :=
    tsum_congr fun n ↦ by
      rw [show (-(2 * (2 * (k : ℤ) + 1) + 1)) = -((4 * k + 3 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, inv_eq_one_div, div_div]
  rw [hodd_neg, hz_arg, hser] at hram
  have htwo : ∀ A : ℂ, A - (-A) = 2 * A := fun A ↦ by ring
  rw [neg_mul, htwo] at hram
  have hmul := congrArg ((4 * (Real.pi : ℂ)) ^ (2 * k + 1) * ·) hram
  have hlhs : (4 * (Real.pi : ℂ)) ^ (2 * k + 1) *
      (2 * ((4 * (Real.pi : ℂ)) ^ (-(2 * (k : ℤ) + 1)) *
        ((1 / 2 : ℂ) * riemannZeta (4 * (k : ℂ) + 3) +
          ∑' n : ℕ+,
            1 / ((n : ℂ) ^ (4 * k + 3) * (Complex.exp (2 * Real.pi * (n : ℂ)) - 1))))) =
      riemannZeta (4 * (k : ℂ) + 3) +
        2 * ∑' n : ℕ+,
          1 / ((n : ℂ) ^ (4 * k + 3) * (Complex.exp (2 * Real.pi * (n : ℂ)) - 1)) := by
    rw [show (-(2 * (k : ℤ) + 1)) = -((2 * k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero (2 * k + 1) h4pi0]
  have hrhs : (4 * (Real.pi : ℂ)) ^ (2 * k + 1) *
      (∑ j ∈ Finset.Icc (0 : ℤ) (2 * (k : ℤ) + 1 + 1),
        (-1 : ℂ) ^ (j - 1) *
          ((bernoulli (2 * j.toNat) : ℂ) / (2 * j.toNat).factorial) *
          ((bernoulli (2 * (2 * (k : ℤ) + 1 + 1 - j).toNat) : ℂ) /
            (2 * (2 * (k : ℤ) + 1 + 1 - j).toNat).factorial) *
          (Real.pi : ℂ) ^ (2 * (k : ℤ) + 1 + 1 - j) * (Real.pi : ℂ) ^ j) =
      (Real.pi : ℂ) ^ (4 * k + 3) * (2 : ℂ) ^ (4 * k + 2) *
        ∑ j ∈ Finset.Icc 0 (2 * k + 2),
          (-1 : ℂ) ^ (j + 1) * ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (4 * k + 4 - 2 * j) : ℂ) / (4 * k + 4 - 2 * j).factorial) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun (j : ℤ) _ ↦ j.toNat) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj0, hjk⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi j hj hij
      have hi0 := (Finset.mem_Icc.mp hi).1
      have hj0 := (Finset.mem_Icc.mp hj).1
      omega
    · intro j hj
      have hjk := (Finset.mem_Icc.mp hj).2
      exact ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast j⟩
    · intro j hj
      obtain ⟨hj0, hjk⟩ := Finset.mem_Icc.mp hj
      have hpi_pow : (Real.pi : ℂ) ^ (2 * (k : ℤ) + 1 + 1 - j) * (Real.pi : ℂ) ^ j =
          (Real.pi : ℂ) ^ (2 * k + 2) := by
        rw [← zpow_add₀ hpi0, show 2 * (k : ℤ) + 1 + 1 - j + j = ((2 * k + 2 : ℕ) : ℤ) by omega,
          zpow_natCast]
      have h4pow : (4 * (Real.pi : ℂ)) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k + 2) =
          (Real.pi : ℂ) ^ (4 * k + 3) * (2 : ℂ) ^ (4 * k + 2) := by
        rw [mul_pow, show (4 : ℂ) ^ (2 * k + 1) = (2 : ℂ) ^ (4 * k + 2) by
            rw [show 4 * k + 2 = 2 * (2 * k + 1) by omega, pow_mul]; norm_num,
          mul_assoc, ← pow_add, show 2 * k + 1 + (2 * k + 2) = 4 * k + 3 by omega, mul_comm]
      have hsign : (-1 : ℂ) ^ (j - 1) = (-1 : ℂ) ^ (j.toNat + 1) := by
        rw [← zpow_natCast (-1 : ℂ), show j - 1 = ((j.toNat + 1 : ℕ) : ℤ) - 2 by omega,
          zpow_sub₀ (by norm_num), show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, div_one]
      have hsub_nat : 2 * (2 * (k : ℤ) + 1 + 1 - j).toNat = 4 * k + 4 - 2 * j.toNat := by omega
      rw [mul_assoc _ ((Real.pi : ℂ) ^ (2 * (k : ℤ) + 1 + 1 - j)) ((Real.pi : ℂ) ^ j), hpi_pow,
        hsign, hsub_nat]
      calc (4 * (Real.pi : ℂ)) ^ (2 * k + 1) *
            ((-1 : ℂ) ^ (j.toNat + 1) *
              ((bernoulli (2 * j.toNat) : ℂ) / (2 * j.toNat).factorial) *
              ((bernoulli (4 * k + 4 - 2 * j.toNat) : ℂ) /
                (4 * k + 4 - 2 * j.toNat).factorial) *
              (Real.pi : ℂ) ^ (2 * k + 2))
          = ((4 * (Real.pi : ℂ)) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k + 2)) *
              ((-1 : ℂ) ^ (j.toNat + 1) *
                ((bernoulli (2 * j.toNat) : ℂ) / (2 * j.toNat).factorial) *
                ((bernoulli (4 * k + 4 - 2 * j.toNat) : ℂ) /
                  (4 * k + 4 - 2 * j.toNat).factorial)) := by ring
        _ = _ := by rw [h4pow]
  rw [hlhs, hrhs] at hmul
  linear_combination hmul

/-! ### Section 2: Mittag-Leffler series for $\tan$/$\tanh$ and Ramanujan's product identity -/

private lemma odd_sq_sub_sq_ne_zero {w : ℂ} (hw : ∀ n : ℤ, w ≠ 2 * (n : ℂ) + 1) (n : ℕ) :
    (2 * (n : ℂ) + 1) ^ 2 - w ^ 2 ≠ 0 := by
  intro h
  have hfac : ((2 * (n : ℂ) + 1) - w) * ((2 * (n : ℂ) + 1) + w) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hw (n : ℤ) (by push_cast; linear_combination -h1)
  · exact hw (-(n : ℤ) - 1) (by push_cast; linear_combination h2)

private lemma exists_pos_forall_lt_le {N : ℕ} {f : ℕ → ℝ} (hf : ∀ n < N, 0 < f n) :
    ∃ c > 0, ∀ n < N, c ≤ f n := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, fun _ hn ↦ absurd hn (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨c, hc, hle⟩ := ih (fun n hn ↦ hf n (Nat.lt_succ_of_lt hn))
    refine ⟨min c (f N), lt_min hc (hf N (Nat.lt_succ_self N)), fun n hn ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact (min_le_left _ _).trans (hle n hlt)
    · exact min_le_right _ _

private lemma exists_pos_mul_odd_sq_le_norm {w : ℂ} (hw : ∀ n : ℤ, w ≠ 2 * (n : ℂ) + 1) :
    ∃ c > 0, ∀ n : ℕ, c * (2 * (n : ℝ) + 1) ^ 2 ≤ ‖(2 * (n : ℂ) + 1) ^ 2 - w ^ 2‖ := by
  let N : ℕ := Nat.ceil (2 * ‖w‖)
  obtain ⟨c₀, hc₀, hfin⟩ := exists_pos_forall_lt_le (N := N)
    (f := fun n ↦ ‖(2 * (n : ℂ) + 1) ^ 2 - w ^ 2‖ / (2 * (n : ℝ) + 1) ^ 2) fun n _ ↦
      div_pos (norm_pos_iff.mpr (odd_sq_sub_sq_ne_zero hw n)) (by positivity)
  refine ⟨min (1 / 2 : ℝ) c₀, lt_min (by norm_num) hc₀, fun n ↦ ?_⟩
  have hodd_pos : 0 < (2 * (n : ℝ) + 1) ^ 2 := by positivity
  by_cases hn : n < N
  · calc min (1 / 2 : ℝ) c₀ * (2 * (n : ℝ) + 1) ^ 2
        ≤ c₀ * (2 * (n : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hodd_pos.le
      _ ≤ (‖(2 * (n : ℂ) + 1) ^ 2 - w ^ 2‖ / (2 * (n : ℝ) + 1) ^ 2) * (2 * (n : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (hfin n hn) hodd_pos.le
      _ = ‖(2 * (n : ℂ) + 1) ^ 2 - w ^ 2‖ := div_mul_cancel₀ _ hodd_pos.ne'
  · have hN_le : 2 * ‖w‖ ≤ 2 * (n : ℝ) + 1 := by
      have h1 : 2 * ‖w‖ ≤ (N : ℝ) := Nat.le_ceil _
      have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hn)
      linarith
    have hnorm_odd : ‖(2 * (n : ℂ) + 1) ^ 2‖ = (2 * (n : ℝ) + 1) ^ 2 := by
      rw [show (2 * (n : ℂ) + 1) = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri := norm_sub_norm_le ((2 * (n : ℂ) + 1) ^ 2) (w ^ 2)
    rw [hnorm_odd, norm_pow] at htri
    have hsq_le : ‖w‖ ^ 2 ≤ (1 / 2 : ℝ) * (2 * (n : ℝ) + 1) ^ 2 := by nlinarith [norm_nonneg w]
    calc min (1 / 2 : ℝ) c₀ * (2 * (n : ℝ) + 1) ^ 2
        ≤ (1 / 2 : ℝ) * (2 * (n : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hodd_pos.le
      _ ≤ (2 * (n : ℝ) + 1) ^ 2 - ‖w‖ ^ 2 := by linarith
      _ ≤ ‖(2 * (n : ℂ) + 1) ^ 2 - w ^ 2‖ := htri

private lemma summable_inv_odd_sq : Summable fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1) ^ 2 := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_pow_inv.mpr one_lt_two)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
  have h1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hle : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  simpa only [one_div] using inv_anti₀ (by positivity) hle

private lemma summable_tan_mittagLeffler {w : ℂ} (hw : ∀ n : ℤ, w ≠ 2 * (n : ℂ) + 1) :
    Summable fun n : ℕ ↦ ‖w / ((2 * (n : ℂ) + 1) ^ 2 - w ^ 2)‖ := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_odd_sq_le_norm hw
  refine (summable_inv_odd_sq.mul_left (‖w‖ / c)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_div]
  calc ‖w‖ / ‖(2 * (n : ℂ) + 1) ^ 2 - w ^ 2‖
      ≤ ‖w‖ / (c * (2 * (n : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_left (norm_nonneg w) (by positivity) (hbound n)
    _ = (‖w‖ / c) * (1 / (2 * (n : ℝ) + 1) ^ 2) := by
        rw [div_mul_div_comm, mul_one]

private lemma pi_div_four_mul_tan_eq_tsum {w : ℂ} (hw : ∀ n : ℤ, w ≠ 2 * (n : ℂ) + 1) :
    ((Real.pi : ℂ) / 4) * Complex.tan ((Real.pi : ℂ) * w / 2) =
      ∑' n : ℕ, w / ((2 * (n : ℂ) + 1) ^ 2 - w ^ 2) := by
  let u : ℂ := (w - 1) / 2
  have hu : u ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    exact hw n (by dsimp [u] at hn; linear_combination -2 * hn)
  have hcot_tan : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * u) =
      -(Real.pi : ℂ) * Complex.tan ((Real.pi : ℂ) * w / 2) := by
    have harg : (Real.pi : ℂ) * u = (Real.pi : ℂ) * w / 2 - (Real.pi : ℂ) / 2 := by
      dsimp [u]; ring
    rw [harg, Complex.cot, Complex.cos_sub_pi_div_two, Complex.sin_sub_pi_div_two,
      div_neg, ← Complex.tan]
    ring
  have htend_cot : Tendsto (fun N : ℕ ↦
      1 / u + ∑ k ∈ Finset.range N, (1 / (u - ((k : ℂ) + 1)) + 1 / (u + ((k : ℂ) + 1))))
      atTop (𝓝 ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * u))) := by
    have h := (tendsto_const_nhds (x := 1 / u)).add (tendsto_logDeriv_euler_cot_sub hu)
    simpa [cotTerm, add_sub_cancel] using h
  have hpart : ∀ N : ℕ,
      1 / u + ∑ k ∈ Finset.range N, (1 / (u - ((k : ℂ) + 1)) + 1 / (u + ((k : ℂ) + 1))) =
        (∑ k ∈ Finset.range N, (-4 : ℂ) * (w / ((2 * (k : ℂ) + 1) ^ 2 - w ^ 2))) +
          2 / (w - (2 * (N : ℂ) + 1)) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, Nat.cast_zero,
        mul_zero]
      have hne0 : w - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hw 0)
      have hu0 : u ≠ 0 := fun h0 ↦ hne0 (by dsimp [u] at h0; linear_combination 2 * h0)
      dsimp [u]; field_simp [hne0, hu0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ]
      have h1 : 1 / (u - ((N : ℂ) + 1)) = 2 / (w - (2 * ((N + 1 : ℕ) : ℂ) + 1)) := by
        have hne : w - (2 * ((N + 1 : ℕ) : ℂ) + 1) ≠ 0 :=
          sub_ne_zero.mpr (by simpa using hw ((N : ℤ) + 1))
        have hne' : u - ((N : ℂ) + 1) ≠ 0 := fun h0 ↦ hne (by
          dsimp [u] at h0; push_cast; linear_combination 2 * h0)
        dsimp [u]; push_cast; field_simp [hne, hne']; ring
      have h2 : 1 / (u + ((N : ℂ) + 1)) = 2 / (w + (2 * (N : ℂ) + 1)) := by
        have hne : w + (2 * (N : ℂ) + 1) ≠ 0 := fun h0 ↦
          hw (-(N : ℤ) - 1) (by push_cast; linear_combination h0)
        have hne' : u + ((N : ℂ) + 1) ≠ 0 := fun h0 ↦ hne (by
          dsimp [u] at h0; linear_combination 2 * h0)
        dsimp [u]; field_simp [hne, hne']
        have heq : w + (2 * (N : ℂ) + 1) = w - 1 + 2 * ((N : ℂ) + 1) := by ring
        rw [heq, div_self (by rw [← heq]; exact hne)]
      have hpair : 2 / (w - (2 * (N : ℂ) + 1)) + 2 / (w + (2 * (N : ℂ) + 1)) =
          (-4 : ℂ) * (w / ((2 * (N : ℂ) + 1) ^ 2 - w ^ 2)) := by
        have hne1 : w - (2 * (N : ℂ) + 1) ≠ 0 := sub_ne_zero.mpr (by simpa using hw N)
        have hne2 : w + (2 * (N : ℂ) + 1) ≠ 0 := fun h0 ↦
          hw (-(N : ℤ) - 1) (by push_cast; linear_combination h0)
        have hne_sq : (2 * (N : ℂ) + 1) ^ 2 - w ^ 2 ≠ 0 := odd_sq_sub_sq_ne_zero hw N
        field_simp [hne1, hne2, hne_sq]; ring
      rw [h1, h2]
      linear_combination hpair
  have htend_tail : Tendsto (fun N : ℕ ↦ (2 : ℂ) / (w - (2 * (N : ℂ) + 1))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (‖w‖ + 2 / ε), fun N hN ↦ ?_⟩
    have hN_ge : ‖w‖ + 2 / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    have hodd_norm : ‖(2 * (N : ℂ) + 1)‖ = 2 * (N : ℝ) + 1 := by
      rw [show (2 * (N : ℂ) + 1) = ((2 * (N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri := norm_sub_norm_le (2 * (N : ℂ) + 1) w
    rw [norm_sub_rev, hodd_norm] at htri
    have hden_gt : 2 / ε < ‖w - (2 * (N : ℂ) + 1)‖ := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    rw [dist_zero_right, norm_div, Complex.norm_ofNat]
    have hpos_den : 0 < ‖w - (2 * (N : ℂ) + 1)‖ := lt_trans (by positivity) hden_gt
    rw [div_lt_iff₀ hpos_den]
    have := (div_lt_iff₀ hε).mp hden_gt
    linarith
  have htend_sum : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range N, w / ((2 * (k : ℂ) + 1) ^ 2 - w ^ 2))
      atTop (𝓝 (((Real.pi : ℂ) / 4) * Complex.tan ((Real.pi : ℂ) * w / 2))) := by
    have hsub := htend_cot.sub htend_tail
    simp only [hpart, add_sub_cancel_right, ← Finset.mul_sum, hcot_tan, sub_zero] at hsub
    have hmul := hsub.const_mul ((-1 / 4 : ℂ))
    have hlim_eq : (-1 / 4 : ℂ) * (-(Real.pi : ℂ) * Complex.tan ((Real.pi : ℂ) * w / 2)) =
        ((Real.pi : ℂ) / 4) * Complex.tan ((Real.pi : ℂ) * w / 2) := by ring
    rw [hlim_eq] at hmul
    exact hmul.congr fun N ↦ by ring
  exact ((Summable.hasSum_iff_tendsto_nat (summable_tan_mittagLeffler hw).of_norm).mpr
    htend_sum).tsum_eq.symm

private lemma summable_tanh_mittagLeffler {z : ℂ}
    (hz : ∀ n : ℤ, z ≠ Complex.I * (2 * (n : ℂ) + 1)) :
    Summable fun n : ℕ ↦ ‖z / ((2 * (n : ℂ) + 1) ^ 2 + z ^ 2)‖ := by
  have hw : ∀ n : ℤ, z * Complex.I ≠ 2 * (n : ℂ) + 1 := fun n h ↦
    hz (-n - 1) (by
      have h1 := congrArg (· * (-Complex.I)) h
      rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one] at h1
      push_cast; linear_combination h1)
  refine (summable_tan_mittagLeffler hw).congr fun n ↦ ?_
  rw [mul_pow, Complex.I_sq, mul_neg_one, sub_neg_eq_add, norm_div, norm_mul, Complex.norm_I,
    mul_one, norm_div]

private lemma pi_div_four_mul_tanh_eq_tsum {z : ℂ}
    (hz : ∀ n : ℤ, z ≠ Complex.I * (2 * (n : ℂ) + 1)) :
    ((Real.pi : ℂ) / 4) * Complex.tanh ((Real.pi : ℂ) * z / 2) =
      ∑' n : ℕ, z / ((2 * (n : ℂ) + 1) ^ 2 + z ^ 2) := by
  have hw : ∀ n : ℤ, z * Complex.I ≠ 2 * (n : ℂ) + 1 := fun n h ↦
    hz (-n - 1) (by
      have h1 := congrArg (· * (-Complex.I)) h
      rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one] at h1
      push_cast; linear_combination h1)
  have htan := pi_div_four_mul_tan_eq_tsum hw
  rw [show (Real.pi : ℂ) * (z * Complex.I) / 2 = ((Real.pi : ℂ) * z / 2) * Complex.I by ring,
    Complex.tan_mul_I, mul_pow, Complex.I_sq, mul_neg_one] at htan
  simp only [sub_neg_eq_add] at htan
  have htsum_I : (∑' n : ℕ, (z * Complex.I) / ((2 * (n : ℂ) + 1) ^ 2 + z ^ 2)) =
      (∑' n : ℕ, z / ((2 * (n : ℂ) + 1) ^ 2 + z ^ 2)) * Complex.I := by
    rw [← tsum_mul_right]
    exact tsum_congr fun n ↦ by ring
  rw [htsum_I, ← mul_assoc] at htan
  exact mul_right_cancel₀ Complex.I_ne_zero htan

private lemma exists_pos_mul_add_le_norm_sq {x y : ℂ} (hxy : (y / x).re ≠ 0) :
    ∃ δ > 0, ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      δ * (A + B) ≤ ‖(A : ℂ) * y ^ 2 + (B : ℂ) * x ^ 2‖ := by
  have hx0 : x ≠ 0 := fun h ↦ hxy (by simp [h])
  let u : ℂ := y / x
  have hy_eq : y = u * x := by dsimp [u]; exact (div_mul_cancel₀ y hx0).symm
  have hu0 : u ≠ 0 := by dsimp [u]; exact div_ne_zero (fun h ↦ hxy (by simp [h])) hx0
  have hx_sq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hu_sq_pos : 0 < ‖u ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 hu0)
  by_cases him : u.im = 0
  · have hu_re : u = (u.re : ℂ) := Complex.ext rfl (by simp [him])
    have ha_pos : 0 < u.re ^ 2 := sq_pos_of_ne_zero hxy
    let c : ℝ := min (u.re ^ 2) 1
    have hc_pos : 0 < c := lt_min ha_pos zero_lt_one
    refine ⟨‖x‖ ^ 2 * c, mul_pos hx_sq_pos hc_pos, fun A B hA hB ↦ ?_⟩
    have hrew : (A : ℂ) * y ^ 2 + (B : ℂ) * x ^ 2 = x ^ 2 * ((A * u.re ^ 2 + B : ℝ) : ℂ) := by
      rw [hy_eq]; nth_rw 1 [hu_re]; push_cast; ring
    rw [hrew, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hx_sq_pos.le
    have h1 : c * A ≤ A * u.re ^ 2 := by
      calc c * A ≤ u.re ^ 2 * A := mul_le_mul_of_nonneg_right (min_le_left _ _) hA
        _ = A * u.re ^ 2 := mul_comm _ _
    have h2 : c * B ≤ B := by
      calc c * B ≤ 1 * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB
        _ = B := one_mul B
    linarith
  · let s : ℝ := |(u ^ 2).im|
    have hs_pos : 0 < s := by
      dsimp [s]
      rw [abs_pos, sq, Complex.mul_im, show u.re * u.im + u.im * u.re = 2 * u.re * u.im by ring]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hxy) him
    let c₁ : ℝ := s / (1 + 2 * ‖u ^ 2‖)
    let c₂ : ℝ := 1 / (2 + 1 / ‖u ^ 2‖)
    let c : ℝ := min c₁ c₂
    have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
    refine ⟨‖x‖ ^ 2 * c, mul_pos hx_sq_pos hc_pos, fun A B hA hB ↦ ?_⟩
    have hrew : (A : ℂ) * y ^ 2 + (B : ℂ) * x ^ 2 = x ^ 2 * ((A : ℂ) * u ^ 2 + (B : ℂ)) := by
      rw [hy_eq]; ring
    rw [hrew, norm_mul, norm_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hx_sq_pos.le
    by_cases hcase : B ≤ 2 * ‖u ^ 2‖ * A
    · have him_eq : ‖(A : ℂ) * u ^ 2 + (B : ℂ)‖ ≥ A * s := by
        calc ‖(A : ℂ) * u ^ 2 + (B : ℂ)‖
            ≥ |((A : ℂ) * u ^ 2 + (B : ℂ)).im| := Complex.abs_im_le_norm _
          _ = |A * (u ^ 2).im| := by
              rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
          _ = A * s := by rw [abs_mul, abs_of_nonneg hA]
      have hc_le : c * (A + B) ≤ c₁ * (1 + 2 * ‖u ^ 2‖) * A := by
        calc c * (A + B) ≤ c₁ * (A + B) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (add_nonneg hA hB)
          _ ≤ c₁ * ((1 + 2 * ‖u ^ 2‖) * A) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = c₁ * (1 + 2 * ‖u ^ 2‖) * A := by ring
      have hc₁_eq : c₁ * (1 + 2 * ‖u ^ 2‖) * A = A * s := by
        dsimp [c₁]; field_simp [show (1 + 2 * ‖u ^ 2‖) ≠ 0 by positivity]
      linarith
    · push Not at hcase
      have htri := norm_sub_norm_le (B : ℂ) (-((A : ℂ) * u ^ 2))
      rw [sub_neg_eq_add, add_comm (B : ℂ), norm_neg, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hB, Real.norm_of_nonneg hA] at htri
      have hB_half : B / 2 ≤ ‖(A : ℂ) * u ^ 2 + (B : ℂ)‖ := by linarith
      have hA_lt : A ≤ (1 / (2 * ‖u ^ 2‖)) * B := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        linarith
      calc c * (A + B)
          ≤ c₂ * (A + B) := mul_le_mul_of_nonneg_right (min_le_right _ _) (add_nonneg hA hB)
        _ ≤ c₂ * ((1 / (2 * ‖u ^ 2‖)) * B + B) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = B / 2 := by
            dsimp [c₂]
            field_simp [hu_sq_pos.ne', show 2 * ‖u ^ 2‖ + 1 ≠ 0 by positivity]
            ring
        _ ≤ ‖(A : ℂ) * u ^ 2 + (B : ℂ)‖ := hB_half

/-- **Ramanujan's partial-fraction identity for $\tan(\frac{\pi x}{2})\tanh(\frac{\pi y}{2})$**:
for any complex numbers $x, y \in \mathbb{C}$ such that $y / x$ is not purely imaginary
($\mathrm{Re}(y / x) \ne 0$), $x$ is not an odd integer, and $y$ is not an odd imaginary integer,
$$\frac{\pi}{4}\,\tan\!\left(\frac{\pi x}{2}\right)\tanh\!\left(\frac{\pi y}{2}\right)
  = y^2 \sum_{n=0}^\infty
      \frac{\tanh\!\bigl((2n + 1)\frac{\pi x}{2 y}\bigr)}{(2n + 1)\bigl((2n + 1)^2 + y^2\bigr)}
    + x^2 \sum_{n=0}^\infty
      \frac{\tanh\!\bigl((2n + 1)\frac{\pi y}{2 x}\bigr)}{(2n + 1)\bigl((2n + 1)^2 - x^2\bigr)}.$$
-/
theorem ramanujan_tan_mul_tanh {x y : ℂ} (hxy : (y / x).re ≠ 0)
    (hx : ∀ n : ℤ, x ≠ 2 * (n : ℂ) + 1)
    (hy : ∀ n : ℤ, y ≠ Complex.I * (2 * (n : ℂ) + 1)) :
    ((Real.pi : ℂ) / 4) * Complex.tan ((Real.pi : ℂ) * x / 2) *
        Complex.tanh ((Real.pi : ℂ) * y / 2) =
      y ^ 2 * (∑' n : ℕ, Complex.tanh ((2 * (n : ℂ) + 1) * Real.pi * x / (2 * y)) /
        ((2 * (n : ℂ) + 1) * ((2 * (n : ℂ) + 1) ^ 2 + y ^ 2))) +
      x ^ 2 * (∑' n : ℕ, Complex.tanh ((2 * (n : ℂ) + 1) * Real.pi * y / (2 * x)) /
        ((2 * (n : ℂ) + 1) * ((2 * (n : ℂ) + 1) ^ 2 - x ^ 2))) := by
  have hx0 : x ≠ 0 := fun h ↦ hxy (by simp [h])
  have hy0 : y ≠ 0 := fun h ↦ hxy (by simp [h])
  have hyx : (x / y).re ≠ 0 := by
    have hinv : x / y = (y / x)⁻¹ := (inv_div y x).symm
    rw [hinv, Complex.inv_re]
    exact div_ne_zero hxy (Complex.normSq_pos.mpr (div_ne_zero hy0 hx0)).ne'
  have hpi4 : ((Real.pi : ℂ) / 4) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
  have hy_I : ∀ n : ℤ, y * Complex.I ≠ 2 * (n : ℂ) + 1 := fun n h ↦
    hy (-n - 1) (by
      have h1 := congrArg (· * (-Complex.I)) h
      rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one] at h1
      push_cast; linear_combination h1)
  obtain ⟨cx, hcx, hbx⟩ := exists_pos_mul_odd_sq_le_norm hx
  obtain ⟨cy, hcy, hby_raw⟩ := exists_pos_mul_odd_sq_le_norm hy_I
  have hby : ∀ m : ℕ, cy * (2 * (m : ℝ) + 1) ^ 2 ≤ ‖(2 * (m : ℂ) + 1) ^ 2 + y ^ 2‖ := fun m ↦ by
    simpa [mul_pow, Complex.I_sq, sub_neg_eq_add] using hby_raw m
  obtain ⟨δ, hδ, hbxy⟩ := exists_pos_mul_add_le_norm_sq hxy
  let T₁ : ℕ × ℕ → ℂ := fun p ↦
    (x * y ^ 3) /
      (((2 * (p.2 : ℂ) + 1) ^ 2 + y ^ 2) *
        ((2 * (p.1 : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (p.2 : ℂ) + 1) ^ 2 * x ^ 2))
  let T₂ : ℕ × ℕ → ℂ := fun p ↦
    (x ^ 3 * y) /
      (((2 * (p.1 : ℂ) + 1) ^ 2 - x ^ 2) *
        ((2 * (p.1 : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (p.2 : ℂ) + 1) ^ 2 * x ^ 2))
  have hdom_base : Summable fun p : ℕ × ℕ ↦
      (1 / (2 * (p.1 : ℝ) + 1) ^ 2) * (1 / (2 * (p.2 : ℝ) + 1) ^ 2) :=
    Summable.mul_of_nonneg summable_inv_odd_sq summable_inv_odd_sq
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hD_bound : ∀ n m : ℕ,
      δ * ((2 * (n : ℝ) + 1) ^ 2 + (2 * (m : ℝ) + 1) ^ 2) ≤
        ‖(2 * (n : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (m : ℂ) + 1) ^ 2 * x ^ 2‖ := fun n m ↦ by
    have hcast : ∀ k : ℕ, ((((2 * (k : ℝ) + 1) ^ 2 : ℝ)) : ℂ) = (2 * (k : ℂ) + 1) ^ 2 :=
      fun k ↦ by push_cast; ring
    have hraw := hbxy ((2 * (n : ℝ) + 1) ^ 2) ((2 * (m : ℝ) + 1) ^ 2)
      (by positivity) (by positivity)
    rwa [hcast n, hcast m] at hraw
  have hsT₁ : Summable T₁ := by
    refine Summable.of_norm <| (hdom_base.mul_left (‖x * y ^ 3‖ / (cy * δ))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hB_pos : 0 < (2 * (p.2 : ℝ) + 1) ^ 2 := by positivity
    have hD1 : δ * (2 * (p.1 : ℝ) + 1) ^ 2 ≤
        ‖(2 * (p.1 : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (p.2 : ℂ) + 1) ^ 2 * x ^ 2‖ :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB_pos.le) hδ.le).trans
        (hD_bound p.1 p.2)
    have hprod_le : (cy * (2 * (p.2 : ℝ) + 1) ^ 2) * (δ * (2 * (p.1 : ℝ) + 1) ^ 2) ≤
        ‖((2 * (p.2 : ℂ) + 1) ^ 2 + y ^ 2) *
          ((2 * (p.1 : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (p.2 : ℂ) + 1) ^ 2 * x ^ 2)‖ := by
      rw [norm_mul]
      exact mul_le_mul (hby p.2) hD1 (by positivity) (by positivity)
    dsimp [T₁]
    rw [norm_div]
    calc ‖x * y ^ 3‖ /
          ‖((2 * (p.2 : ℂ) + 1) ^ 2 + y ^ 2) *
            ((2 * (p.1 : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (p.2 : ℂ) + 1) ^ 2 * x ^ 2)‖
        ≤ ‖x * y ^ 3‖ / ((cy * (2 * (p.2 : ℝ) + 1) ^ 2) * (δ * (2 * (p.1 : ℝ) + 1) ^ 2)) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hprod_le
      _ = (‖x * y ^ 3‖ / (cy * δ)) *
            ((1 / (2 * (p.1 : ℝ) + 1) ^ 2) * (1 / (2 * (p.2 : ℝ) + 1) ^ 2)) := by
          have hc : cy ≠ 0 := hcy.ne'
          have hd : δ ≠ 0 := hδ.ne'
          have h1 : (2 * (p.1 : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          have h2 : (2 * (p.2 : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp [hc, hd, h1, h2]
  have hsT₂ : Summable T₂ := by
    refine Summable.of_norm <| (hdom_base.mul_left (‖x ^ 3 * y‖ / (cx * δ))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hA_pos : 0 < (2 * (p.1 : ℝ) + 1) ^ 2 := by positivity
    have hD2 : δ * (2 * (p.2 : ℝ) + 1) ^ 2 ≤
        ‖(2 * (p.1 : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (p.2 : ℂ) + 1) ^ 2 * x ^ 2‖ :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA_pos.le) hδ.le).trans
        (hD_bound p.1 p.2)
    have hprod_le : (cx * (2 * (p.1 : ℝ) + 1) ^ 2) * (δ * (2 * (p.2 : ℝ) + 1) ^ 2) ≤
        ‖((2 * (p.1 : ℂ) + 1) ^ 2 - x ^ 2) *
          ((2 * (p.1 : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (p.2 : ℂ) + 1) ^ 2 * x ^ 2)‖ := by
      rw [norm_mul]
      exact mul_le_mul (hbx p.1) hD2 (by positivity) (by positivity)
    dsimp [T₂]
    rw [norm_div]
    calc ‖x ^ 3 * y‖ /
          ‖((2 * (p.1 : ℂ) + 1) ^ 2 - x ^ 2) *
            ((2 * (p.1 : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (p.2 : ℂ) + 1) ^ 2 * x ^ 2)‖
        ≤ ‖x ^ 3 * y‖ / ((cx * (2 * (p.1 : ℝ) + 1) ^ 2) * (δ * (2 * (p.2 : ℝ) + 1) ^ 2)) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hprod_le
      _ = (‖x ^ 3 * y‖ / (cx * δ)) *
            ((1 / (2 * (p.1 : ℝ) + 1) ^ 2) * (1 / (2 * (p.2 : ℝ) + 1) ^ 2)) := by
          have hc : cx ≠ 0 := hcx.ne'
          have hd : δ ≠ 0 := hδ.ne'
          have h1 : (2 * (p.1 : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          have h2 : (2 * (p.2 : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp [hc, hd, h1, h2]
  have hsum_T₁ : ((Real.pi : ℂ) / 4) *
      (y ^ 2 * ∑' m : ℕ, Complex.tanh ((2 * (m : ℂ) + 1) * Real.pi * x / (2 * y)) /
        ((2 * (m : ℂ) + 1) * ((2 * (m : ℂ) + 1) ^ 2 + y ^ 2))) = ∑' p : ℕ × ℕ, T₁ p := by
    have hs_swap : Summable (fun p : ℕ × ℕ ↦ T₁ p.swap) :=
      hsT₁.comp_injective Prod.swap_injective
    have hdouble : (∑' p : ℕ × ℕ, T₁ p) = ∑' m : ℕ, ∑' n : ℕ, T₁ (n, m) := by
      rw [← (Equiv.prodComm ℕ ℕ).tsum_eq T₁]
      exact hs_swap.tsum_prod
    rw [hdouble, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hm0 : (2 * (m : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (show (2 * (m : ℝ) + 1) ≠ 0 by positivity)
    have hmy_ne : (2 * (m : ℂ) + 1) ^ 2 + y ^ 2 ≠ 0 :=
      norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) (hby m)).ne'
    have hpole1 : ∀ k : ℤ, (2 * (m : ℂ) + 1) * x / y ≠ Complex.I * (2 * (k : ℂ) + 1) := by
      intro k hk
      have hdiv : x / y = Complex.I * (((2 * (k : ℝ) + 1) / (2 * (m : ℝ) + 1) : ℝ) : ℂ) := by
        have h1 : (2 * (m : ℂ) + 1) * (x / y) = Complex.I * (2 * (k : ℂ) + 1) := by
          simpa [mul_div_assoc] using hk
        push_cast
        have h3 : x / y = (Complex.I * (2 * (k : ℂ) + 1)) / (2 * (m : ℂ) + 1) :=
          eq_div_of_mul_eq hm0 (by linear_combination h1)
        rw [h3, mul_div_assoc]
      have hre := congrArg Complex.re hdiv
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.ofReal_im,
        zero_sub, neg_zero] at hre
      exact hyx hre
    have htanh1 := pi_div_four_mul_tanh_eq_tsum hpole1
    rw [show (Real.pi : ℂ) * ((2 * (m : ℂ) + 1) * x / y) / 2 =
        (2 * (m : ℂ) + 1) * Real.pi * x / (2 * y) by ring] at htanh1
    calc ((Real.pi : ℂ) / 4 * y ^ 2) *
          (Complex.tanh ((2 * (m : ℂ) + 1) * Real.pi * x / (2 * y)) /
            ((2 * (m : ℂ) + 1) * ((2 * (m : ℂ) + 1) ^ 2 + y ^ 2)))
        = (y ^ 2 / ((2 * (m : ℂ) + 1) * ((2 * (m : ℂ) + 1) ^ 2 + y ^ 2))) *
            (((Real.pi : ℂ) / 4) *
              Complex.tanh ((2 * (m : ℂ) + 1) * Real.pi * x / (2 * y))) := by ring
      _ = (y ^ 2 / ((2 * (m : ℂ) + 1) * ((2 * (m : ℂ) + 1) ^ 2 + y ^ 2))) *
            ∑' n : ℕ, ((2 * (m : ℂ) + 1) * x / y) /
              ((2 * (n : ℂ) + 1) ^ 2 + ((2 * (m : ℂ) + 1) * x / y) ^ 2) := by rw [htanh1]
      _ = ∑' n : ℕ, T₁ (n, m) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          have hD0 : (2 * (n : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (m : ℂ) + 1) ^ 2 * x ^ 2 ≠ 0 :=
            norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) (hD_bound n m)).ne'
          dsimp [T₁]
          field_simp [hy0, hm0, hmy_ne, hD0]
  have hsum_T₂ : ((Real.pi : ℂ) / 4) *
      (x ^ 2 * ∑' n : ℕ, Complex.tanh ((2 * (n : ℂ) + 1) * Real.pi * y / (2 * x)) /
        ((2 * (n : ℂ) + 1) * ((2 * (n : ℂ) + 1) ^ 2 - x ^ 2))) = ∑' p : ℕ × ℕ, T₂ p := by
    rw [hsT₂.tsum_prod, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hn0 : (2 * (n : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (show (2 * (n : ℝ) + 1) ≠ 0 by positivity)
    have hnx_ne : (2 * (n : ℂ) + 1) ^ 2 - x ^ 2 ≠ 0 := odd_sq_sub_sq_ne_zero hx n
    have hpole2 : ∀ k : ℤ, (2 * (n : ℂ) + 1) * y / x ≠ Complex.I * (2 * (k : ℂ) + 1) := by
      intro k hk
      have hdiv : y / x = Complex.I * (((2 * (k : ℝ) + 1) / (2 * (n : ℝ) + 1) : ℝ) : ℂ) := by
        have h1 : (2 * (n : ℂ) + 1) * (y / x) = Complex.I * (2 * (k : ℂ) + 1) := by
          simpa [mul_div_assoc] using hk
        push_cast
        have h3 : y / x = (Complex.I * (2 * (k : ℂ) + 1)) / (2 * (n : ℂ) + 1) :=
          eq_div_of_mul_eq hn0 (by linear_combination h1)
        rw [h3, mul_div_assoc]
      have hre := congrArg Complex.re hdiv
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.ofReal_im,
        zero_sub, neg_zero] at hre
      exact hxy hre
    have htanh2 := pi_div_four_mul_tanh_eq_tsum hpole2
    rw [show (Real.pi : ℂ) * ((2 * (n : ℂ) + 1) * y / x) / 2 =
        (2 * (n : ℂ) + 1) * Real.pi * y / (2 * x) by ring] at htanh2
    calc ((Real.pi : ℂ) / 4 * x ^ 2) *
          (Complex.tanh ((2 * (n : ℂ) + 1) * Real.pi * y / (2 * x)) /
            ((2 * (n : ℂ) + 1) * ((2 * (n : ℂ) + 1) ^ 2 - x ^ 2)))
        = (x ^ 2 / ((2 * (n : ℂ) + 1) * ((2 * (n : ℂ) + 1) ^ 2 - x ^ 2))) *
            (((Real.pi : ℂ) / 4) *
              Complex.tanh ((2 * (n : ℂ) + 1) * Real.pi * y / (2 * x))) := by ring
      _ = (x ^ 2 / ((2 * (n : ℂ) + 1) * ((2 * (n : ℂ) + 1) ^ 2 - x ^ 2))) *
            ∑' m : ℕ, ((2 * (n : ℂ) + 1) * y / x) /
              ((2 * (m : ℂ) + 1) ^ 2 + ((2 * (n : ℂ) + 1) * y / x) ^ 2) := by rw [htanh2]
      _ = ∑' m : ℕ, T₂ (n, m) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun m ↦ ?_
          have hD0 : (2 * (n : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (m : ℂ) + 1) ^ 2 * x ^ 2 ≠ 0 :=
            norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) (hD_bound n m)).ne'
          dsimp [T₂]
          field_simp [hx0, hn0, hnx_ne, hD0]
          ring
  have hpoint : ∀ p : ℕ × ℕ, T₁ p + T₂ p =
      (x / ((2 * (p.1 : ℂ) + 1) ^ 2 - x ^ 2)) * (y / ((2 * (p.2 : ℂ) + 1) ^ 2 + y ^ 2)) := by
    intro p
    have hnx_ne : (2 * (p.1 : ℂ) + 1) ^ 2 - x ^ 2 ≠ 0 := odd_sq_sub_sq_ne_zero hx p.1
    have hmy_ne : (2 * (p.2 : ℂ) + 1) ^ 2 + y ^ 2 ≠ 0 :=
      norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) (hby p.2)).ne'
    have hD0 : (2 * (p.1 : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (p.2 : ℂ) + 1) ^ 2 * x ^ 2 ≠ 0 :=
      norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) (hD_bound p.1 p.2)).ne'
    dsimp [T₁, T₂]
    have hmul1 : ((2 * (p.2 : ℂ) + 1) ^ 2 + y ^ 2) *
        ((2 * (p.1 : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (p.2 : ℂ) + 1) ^ 2 * x ^ 2) ≠ 0 :=
      mul_ne_zero hmy_ne hD0
    have hmul2 : ((2 * (p.1 : ℂ) + 1) ^ 2 - x ^ 2) *
        ((2 * (p.1 : ℂ) + 1) ^ 2 * y ^ 2 + (2 * (p.2 : ℂ) + 1) ^ 2 * x ^ 2) ≠ 0 :=
      mul_ne_zero hnx_ne hD0
    rw [div_add_div _ _ hmul1 hmul2, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hmul1 hmul2)
      (mul_ne_zero hnx_ne hmy_ne)]
    ring
  apply mul_left_cancel₀ hpi4
  rw [mul_add, hsum_T₁, hsum_T₂, ← Summable.tsum_add hsT₁ hsT₂, funext hpoint,
    ← tsum_mul_tsum_of_summable_norm (summable_tan_mittagLeffler hx)
      (summable_tanh_mittagLeffler hy),
    ← pi_div_four_mul_tan_eq_tsum hx, ← pi_div_four_mul_tanh_eq_tsum hy]
  ring

/-! ### Section 3: Prime-character Ramanujan-type identities and $p = 2$ specializations -/

/-- **Prime-character Ramanujan-type identity for $k \ge 1$**: for any prime $p$, positive real
numbers $\alpha, \beta > 0$ satisfying $\alpha \beta = \pi^2 / p^2$, and integer $k \ge 1$,
$$(4\alpha)^{-k}\!\left(\frac{p - 1}{2}\,L(2k + 1, \chi_1)
    - \sum_{n=1}^\infty a_n \left(\sum_{d \mid n} \frac{\chi_1(d)}{d^{2k+1}}\right)
        e^{-2n\alpha}\right)
  - (-4\beta)^{-k}\!\left(\frac{p - 1}{2}\,L(2k + 1, \chi_1)
    - \sum_{n=1}^\infty a_n \left(\sum_{d \mid n} \frac{\chi_1(d)}{d^{2k+1}}\right)
        e^{-2n\beta}\right)
  = \sum_{j=1}^k (-1)^{j-1}(p^{2j} - 1)(p^{2k+2-2j} - 1)\,
      \frac{B_{2j}}{(2j)!}\,\frac{B_{2k+2-2j}}{(2k+2-2j)!}\,\alpha^{k+1-j}\beta^j.$$ -/
theorem ramanujan_char_analogue_pos {p : ℕ} [Fact p.Prime] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2 / (p : ℝ) ^ 2) {k : ℕ} (hk : 1 ≤ k) :
    (4 * (α : ℂ)) ^ (-(k : ℤ)) *
        (((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (2 * (k : ℂ) + 1) -
          ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
            (∑ d ∈ (n : ℕ).divisors,
              (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * k + 1)) *
            Complex.exp (-2 * (n : ℂ) * (α : ℂ))) -
      (-4 * (β : ℂ)) ^ (-(k : ℤ)) *
        (((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (2 * (k : ℂ) + 1) -
          ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
            (∑ d ∈ (n : ℕ).divisors,
              (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * k + 1)) *
            Complex.exp (-2 * (n : ℂ) * (β : ℂ))) =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℂ) ^ (j - 1) * ((p : ℂ) ^ (2 * j) - 1) * ((p : ℂ) ^ (2 * k + 2 - 2 * j) - 1) *
          ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
          ((bernoulli (2 * k + 2 - 2 * j) : ℂ) / (2 * k + 2 - 2 * j).factorial) *
          (α : ℂ) ^ (k + 1 - j) * (β : ℂ) ^ j := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  let z : ℂ := Complex.I * (α : ℂ) / Real.pi
  have hz : 0 < z.im := im_I_mul_ofReal_div_pi hα
  have hinv : -1 / ((p : ℂ) ^ 2 * z) = Complex.I * (β : ℂ) / Real.pi := by
    simpa [z] using neg_one_div_sq_mul_imag hp_pos hα hαβ
  have hser : ∀ x : ℝ,
      (∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * k + 1)) *
        Complex.exp (-2 * (n : ℂ) * (x : ℂ))) =
      grosswaldCharSeries p (2 * (k : ℂ) + 1) (Complex.I * (x : ℂ) / Real.pi) := by
    intro x
    have hg := (grosswaldCharSeries_imag_eq_tsum_exp p (k : ℤ) x).symm
    simp only [Int.cast_natCast] at hg
    rw [← hg]
    refine tsum_congr fun n ↦ ?_
    have hk_eq : (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) := by omega
    simp_rw [hk_eq, zpow_natCast]
  rw [hser α, hser β, ← hinv]
  change (4 * (α : ℂ)) ^ (-(k : ℤ)) *
        (((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (2 * (k : ℂ) + 1) -
          grosswaldCharSeries p (2 * (k : ℂ) + 1) z) -
      (-4 * (β : ℂ)) ^ (-(k : ℤ)) *
        (((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (2 * (k : ℂ) + 1) -
          grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z))) = _
  have hgw := grosswald_char_analogue_sum (p := p) hk hz
  have hscale := four_mul_zpow_neg_mul_imag_pow hp_pos hα hβ hαβ k
  simp only [Complex.ofReal_natCast] at hscale
  have hlhs : (4 * (α : ℂ)) ^ (-(k : ℤ)) *
        (((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (2 * (k : ℂ) + 1) -
          grosswaldCharSeries p (2 * (k : ℂ) + 1) z) -
      (-4 * (β : ℂ)) ^ (-(k : ℤ)) *
        (((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (2 * (k : ℂ) + 1) -
          grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z))) =
      (4 * (α : ℂ)) ^ (-(k : ℤ)) *
        ((2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * z * (p : ℂ) ^ (2 * k + 2)) *
          ∑ j ∈ Finset.Icc 1 k,
            ((p : ℂ) ^ (2 * j) - 1) * ((p : ℂ) ^ (2 * k + 2 - 2 * j) - 1) *
              ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
              ((bernoulli (2 * k + 2 - 2 * j) : ℂ) / (2 * k + 2 - 2 * j).factorial) *
              ((p : ℂ) * z) ^ (2 * k + 2 - 2 * j)) := by
    rw [← hscale]
    linear_combination (4 * (α : ℂ)) ^ (-(k : ℤ)) * hgw
  rw [hlhs, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  have hmon := bernoulli_monomial_imag_scale hp_pos hα hβ hαβ (m := k) (j := j) (by omega)
  simp only [Complex.ofReal_natCast] at hmon
  have hsign : (-1 : ℂ) ^ ((j : ℤ) - 1) = (-1 : ℂ) ^ (j - 1) := by
    rw [show ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have hαp : (α : ℂ) ^ ((k : ℤ) + 1 - (j : ℤ)) = (α : ℂ) ^ (k + 1 - j) := by
    rw [show ((k : ℤ) + 1 - (j : ℤ)) = ((k + 1 - j : ℕ) : ℤ) by omega, zpow_natCast]
  have hβp : (β : ℂ) ^ (j : ℤ) = (β : ℂ) ^ j := zpow_natCast _ _
  rw [hsign, hαp, hβp] at hmon
  calc (4 * (α : ℂ)) ^ (-(k : ℤ)) *
        ((2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * z * (p : ℂ) ^ (2 * k + 2)) *
          (((p : ℂ) ^ (2 * j) - 1) * ((p : ℂ) ^ (2 * k + 2 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (2 * k + 2 - 2 * j) : ℂ) / (2 * k + 2 - 2 * j).factorial) *
            ((p : ℂ) * z) ^ (2 * k + 2 - 2 * j)))
      = ((4 * (α : ℂ)) ^ (-(k : ℤ)) *
          ((2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * z * (p : ℂ) ^ (2 * k + 2))) *
          ((p : ℂ) * z) ^ (2 * k + 2 - 2 * j)) *
        (((p : ℂ) ^ (2 * j) - 1) * ((p : ℂ) ^ (2 * k + 2 - 2 * j) - 1) *
          ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
          ((bernoulli (2 * k + 2 - 2 * j) : ℂ) / (2 * k + 2 - 2 * j).factorial)) := by ring
    _ = _ := by rw [hmon]; ring

/-- **Prime-character Ramanujan-type identity for all nonzero integers**: for any prime $p$,
positive real numbers $\alpha, \beta > 0$ satisfying $\alpha \beta = \pi^2 / p^2$, and nonzero
integer $k \in \mathbb{Z} \setminus \{0\}$,
$$(4\alpha)^{-k}\!\left(\frac{p - 1}{2}\,L(2k + 1, \chi_1)
    - \sum_{n=1}^\infty a_n \left(\sum_{d \mid n} \frac{\chi_1(d)}{d^{2k+1}}\right)
        e^{-2n\alpha}\right)
  - (-4\beta)^{-k}\!\left(\frac{p - 1}{2}\,L(2k + 1, \chi_1)
    - \sum_{n=1}^\infty a_n \left(\sum_{d \mid n} \frac{\chi_1(d)}{d^{2k+1}}\right)
        e^{-2n\beta}\right)
  = \sum_{j=1}^k (-1)^{j-1}(p^{2j} - 1)(p^{2k+2-2j} - 1)\,
      \frac{B_{2j}}{(2j)!}\,\frac{B_{2k+2-2j}}{(2k+2-2j)!}\,\alpha^{k+1-j}\beta^j,$$
where the right-hand sum over $\mathrm{Icc}\,(1 : \mathbb{Z})\,k$ is empty for $k \le -1$. -/
theorem ramanujan_char_analogue {p : ℕ} [Fact p.Prime] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2 / (p : ℝ) ^ 2) {k : ℤ} (hk : k ≠ 0) :
    (4 * (α : ℂ)) ^ (-k) *
        (((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (2 * (k : ℂ) + 1) -
          ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
            (∑ d ∈ (n : ℕ).divisors,
              (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * k + 1)) *
            Complex.exp (-2 * (n : ℂ) * (α : ℂ))) -
      (-4 * (β : ℂ)) ^ (-k) *
        (((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (2 * (k : ℂ) + 1) -
          ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
            (∑ d ∈ (n : ℕ).divisors,
              (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * k + 1)) *
            Complex.exp (-2 * (n : ℂ) * (β : ℂ))) =
      ∑ j ∈ Finset.Icc (1 : ℤ) k,
        (-1 : ℂ) ^ (j - 1) * ((p : ℂ) ^ (2 * j.toNat) - 1) *
          ((p : ℂ) ^ (2 * (k + 1 - j).toNat) - 1) *
          ((bernoulli (2 * j.toNat) : ℂ) / (2 * j.toNat).factorial) *
          ((bernoulli (2 * (k + 1 - j).toNat) : ℂ) / (2 * (k + 1 - j).toNat).factorial) *
          (α : ℂ) ^ (k + 1 - j) * (β : ℂ) ^ j := by
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -((m : ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
    have hp : p.Prime := Fact.out
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hIcc : Finset.Icc (1 : ℤ) (-((m : ℤ) + 1)) = ∅ := Finset.Icc_eq_empty (by omega)
    let z : ℂ := Complex.I * (α : ℂ) / Real.pi
    have hz : 0 < z.im := im_I_mul_ofReal_div_pi hα
    have hinv : -1 / ((p : ℂ) ^ 2 * z) = Complex.I * (β : ℂ) / Real.pi := by
      simpa [z] using neg_one_div_sq_mul_imag hp_pos hα hαβ
    have hser : ∀ x : ℝ,
        (∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
          (∑ d ∈ (n : ℕ).divisors,
            (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * -((m : ℤ) + 1) + 1)) *
          Complex.exp (-2 * (n : ℂ) * (x : ℂ))) =
        grosswaldCharSeries p (-(2 * (m : ℂ) + 1)) (Complex.I * (x : ℂ) / Real.pi) := by
      intro x
      have hexp : (2 * ((-((m : ℤ) + 1) : ℤ) : ℂ) + 1) = -(2 * (m : ℂ) + 1) := by
        push_cast; ring
      rw [← hexp]
      exact (grosswaldCharSeries_imag_eq_tsum_exp p (-((m : ℤ) + 1)) x).symm
    have hgw := grosswald_char_analogue_neg (p := p) m hz
    have hscale := four_mul_zpow_pos_mul_imag_zpow hp_pos hα hβ hαβ m
    simp only [Complex.ofReal_natCast] at hscale
    have hw : (2 : ℂ) * ((-((m : ℤ) + 1) : ℤ) : ℂ) + 1 = -(2 * (m : ℂ) + 1) := by
      push_cast; ring
    rw [hIcc, Finset.sum_empty, hser α, hser β, ← hinv, neg_neg, hw, ← hscale]
    change (4 * (α : ℂ)) ^ ((m : ℤ) + 1) *
          (((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (-(2 * (m : ℂ) + 1)) -
            grosswaldCharSeries p (-(2 * (m : ℂ) + 1)) z) -
        ((4 * (α : ℂ)) ^ ((m : ℤ) + 1) * (z * (p : ℂ)) ^ (-(2 * (m : ℤ) + 2))) *
          (((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (-(2 * (m : ℂ) + 1)) -
            grosswaldCharSeries p (-(2 * (m : ℂ) + 1)) (-1 / ((p : ℂ) ^ 2 * z))) = 0
    linear_combination (4 * (α : ℂ)) ^ ((m : ℤ) + 1) * hgw
  · exact absurd rfl hk
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    have hm : 1 ≤ m := by omega
    have hpos := ramanujan_char_analogue_pos (p := p) hα hβ hαβ hm
    have hser : ∀ x : ℝ,
        (∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
          (∑ d ∈ (n : ℕ).divisors,
            (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * (m : ℤ) + 1)) *
          Complex.exp (-2 * (n : ℂ) * (x : ℂ))) =
        ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
          (∑ d ∈ (n : ℕ).divisors,
            (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * m + 1)) *
          Complex.exp (-2 * (n : ℂ) * (x : ℂ)) := fun x ↦ by
      refine tsum_congr fun n ↦ ?_
      have hm_eq : (2 * (m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) := by omega
      simp_rw [hm_eq, zpow_natCast]
    simp only [Int.cast_natCast]
    rw [hser α, hser β, hpos]
    refine Finset.sum_bij (fun (j : ℕ) _ ↦ (j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ hij; exact Int.ofNat.inj hij
    · intro j hj
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      exact ⟨j.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
    · intro j hj
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      rw [Int.toNat_natCast, show 2 * ((m : ℤ) + 1 - (j : ℤ)).toNat = 2 * m + 2 - 2 * j by omega,
        show ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) by omega, zpow_natCast,
        show ((m : ℤ) + 1 - (j : ℤ)) = ((m + 1 - j : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast]

/-- **Malurkar-Berndt Ramanujan-type identity for $\zeta(2k + 1)$ ($k \in \mathbb{Z} \setminus
\{0\}$)**: for any positive real numbers $\alpha, \beta > 0$ satisfying $\alpha \beta = \pi^2 / 4$
and any nonzero integer $k \in \mathbb{Z} \setminus \{0\}$,
$$(4\alpha)^{-k}\!\left(\frac{1}{2}\,\zeta(2k + 1)(1 - 2^{-(2k+1)})
    - \sum_{n=0}^\infty \frac{(2n + 1)^{-(2k+1)}}{e^{2(2n+1)\alpha} + 1}\right)
  - (-4\beta)^{-k}\!\left(\frac{1}{2}\,\zeta(2k + 1)(1 - 2^{-(2k+1)})
    - \sum_{n=0}^\infty \frac{(2n + 1)^{-(2k+1)}}{e^{2(2n+1)\beta} + 1}\right)
  = \sum_{j=1}^k (-1)^{j-1}(2^{2j} - 1)(2^{2k+2-2j} - 1)\,
      \frac{B_{2j}}{(2j)!}\,\frac{B_{2k+2-2j}}{(2k+2-2j)!}\,\alpha^{k+1-j}\beta^j.$$ -/
theorem malurkar_berndt_ramanujan_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2 / 4) {k : ℤ} (hk : k ≠ 0) :
    (4 * (α : ℂ)) ^ (-k) *
        ((1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) * (1 - (2 : ℂ) ^ (-(2 * k + 1))) -
          ∑' n : ℕ, ((2 * (n : ℂ) + 1) ^ (-(2 * k + 1))) /
            (Complex.exp (2 * (2 * (n : ℂ) + 1) * (α : ℂ)) + 1)) -
      (-4 * (β : ℂ)) ^ (-k) *
        ((1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) * (1 - (2 : ℂ) ^ (-(2 * k + 1))) -
          ∑' n : ℕ, ((2 * (n : ℂ) + 1) ^ (-(2 * k + 1))) /
            (Complex.exp (2 * (2 * (n : ℂ) + 1) * (β : ℂ)) + 1)) =
      ∑ j ∈ Finset.Icc (1 : ℤ) k,
        (-1 : ℂ) ^ (j - 1) * ((2 : ℂ) ^ (2 * j.toNat) - 1) *
          ((2 : ℂ) ^ (2 * (k + 1 - j).toNat) - 1) *
          ((bernoulli (2 * j.toNat) : ℂ) / (2 * j.toNat).factorial) *
          ((bernoulli (2 * (k + 1 - j).toNat) : ℂ) / (2 * (k + 1 - j).toNat).factorial) *
          (α : ℂ) ^ (k + 1 - j) * (β : ℂ) ^ j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hαβ2 : α * β = Real.pi ^ 2 / ((2 : ℕ) : ℝ) ^ 2 := by norm_num [hαβ]
  have hgen := ramanujan_char_analogue (p := 2) hα hβ hαβ2 hk
  have hs_ne : (2 * (k : ℂ) + 1) ≠ 1 := fun h ↦ hk (by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.intCast_re,
      Complex.im_ofNat, Complex.intCast_im, mul_zero, sub_zero, Complex.one_re] at hre
    exact_mod_cast (by linarith : (k : ℝ) = 0))
  have hL : (((2 : ℕ) : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ 2).LFunction (2 * (k : ℂ) + 1) =
      (1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) * (1 - (2 : ℂ) ^ (-(2 * k + 1))) := by
    rw [LFunction_trivChar_prime_eq hs_ne, Nat.cast_two,
      show -(2 * (k : ℂ) + 1) = ((-(2 * k + 1) : ℤ) : ℂ) by push_cast; ring,
      Complex.cpow_intCast]
    ring
  have hser : ∀ {x : ℝ}, 0 < x →
      (∑' n : ℕ+, (ramanujanCoeffA 2 n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ 2) d / (d : ℂ) ^ (2 * k + 1)) *
        Complex.exp (-2 * (n : ℂ) * (x : ℂ))) =
      ∑' n : ℕ, ((2 * (n : ℂ) + 1) ^ (-(2 * k + 1))) /
        (Complex.exp (2 * (2 * (n : ℂ) + 1) * (x : ℂ)) + 1) := by
    intro x hx
    rw [← grosswaldCharSeries_imag_eq_tsum_exp 2 k x,
      grosswaldCharSeries_two_imag_eq (2 * (k : ℂ) + 1) hx]
    refine tsum_congr fun n ↦ ?_
    rw [show -(2 * (k : ℂ) + 1) = ((-(2 * k + 1) : ℤ) : ℂ) by push_cast; ring,
      Complex.cpow_intCast]
  rw [hL, hser hα, hser hβ, Nat.cast_two] at hgen
  exact hgen

/-- **Malurkar-Berndt Ramanujan-type identity for $\zeta(2k + 1)$ ($k \ge 1$)**: positive-integer
form on $\mathrm{Icc}\,1\,k$ for $\alpha, \beta > 0$ with $\alpha \beta = \pi^2 / 4$. -/
theorem malurkar_berndt_ramanujan_identity_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2 / 4) {k : ℕ} (hk : 1 ≤ k) :
    (4 * (α : ℂ)) ^ (-(k : ℤ)) *
        ((1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) * (1 - (2 : ℂ) ^ (-(2 * (k : ℤ) + 1))) -
          ∑' n : ℕ, ((2 * (n : ℂ) + 1) ^ (-(2 * (k : ℤ) + 1))) /
            (Complex.exp (2 * (2 * (n : ℂ) + 1) * (α : ℂ)) + 1)) -
      (-4 * (β : ℂ)) ^ (-(k : ℤ)) *
        ((1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) * (1 - (2 : ℂ) ^ (-(2 * (k : ℤ) + 1))) -
          ∑' n : ℕ, ((2 * (n : ℂ) + 1) ^ (-(2 * (k : ℤ) + 1))) /
            (Complex.exp (2 * (2 * (n : ℂ) + 1) * (β : ℂ)) + 1)) =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℂ) ^ (j - 1) * ((2 : ℂ) ^ (2 * j) - 1) * ((2 : ℂ) ^ (2 * k + 2 - 2 * j) - 1) *
          ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
          ((bernoulli (2 * k + 2 - 2 * j) : ℂ) / (2 * k + 2 - 2 * j).factorial) *
          (α : ℂ) ^ (k + 1 - j) * (β : ℂ) ^ j := by
  have hk_ne : (k : ℤ) ≠ 0 := by omega
  have h := malurkar_berndt_ramanujan_identity hα hβ hαβ hk_ne
  simp only [Int.cast_natCast] at h
  rw [h]
  refine Finset.sum_bij (fun (j : ℤ) _ ↦ j.toNat) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj hij
    have := (Finset.mem_Icc.mp hi).1; have := (Finset.mem_Icc.mp hj).1; omega
  · intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    exact ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast j⟩
  · intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have hj_eq : ((j.toNat : ℤ)) = j := Int.toNat_of_nonneg (by omega)
    rw [show 2 * ((k : ℤ) + 1 - j).toNat = 2 * k + 2 - 2 * j.toNat by omega,
      show (j - 1) = ((j.toNat - 1 : ℕ) : ℤ) by omega, zpow_natCast,
      show ((k : ℤ) + 1 - j) = ((k + 1 - j.toNat : ℕ) : ℤ) by omega, zpow_natCast]
    congr 1
    rw [← hj_eq, zpow_natCast, Int.toNat_natCast]

end Papers.arxiv_2112_09322
