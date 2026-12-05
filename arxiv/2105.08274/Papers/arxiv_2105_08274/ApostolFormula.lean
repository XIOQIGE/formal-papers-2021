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

public import Papers.arxiv_2105_08274.ApostolGenFun
public import Papers.arxiv_2105_08274.SmallMFormula
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial

import TauCeti.RingTheory.PowerSeries.Exp
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Power Formulas via Apostol–Bernoulli Numbers (`arXiv:2105.08274v1`, Section 4)

This module formalizes Theorems 2 and 3, Corollary 2, the intervening remarks, and the concrete
$(a, b) = (4, 11)$ evaluations in Section 4 of Takao Komatsu and Yuan Zhang, *Weighted Sylvester
sums on the Frobenius set* (`arXiv:2105.08274v1`, lines 338–406).

## Main declarations

- `sylvesterSum_eq_apostolBernoulli` (**Theorem 2**, ``): explicit closed form for
  $S_m^{(\lambda)}(a, b)$ for arbitrary $m \ge 0$ when $\lambda \neq 0$, $\lambda^a \neq 1$, and
  $\lambda^b \neq 1$
- `sylvesterSum_eq_apostolBernoulli_one_eq_sylvesterSum_one`: reduction of Theorem 2 at $m = 1$
  to Theorem 1 (``)
- `eq_one_of_pow_eq_one_of_coprime`: coprimality remark that $\lambda^a = \lambda^b = 1$ implies
  $\lambda = 1$
- `sylvesterSum_eq_bernoulli_apostolBernoulli`,
  `sylvesterSum_eq_bernoulli_apostolBernoulli_right` (**Theorem 3**, `` and symmetric
  $\lambda^b = 1$ counterpart): explicit closed forms when $\lambda \neq 0$ and $\lambda^a = 1$
  (or $\lambda^b = 1$)
- `apostolBernoulliNumber_neg_one_pow_of_odd`: odd-power Euler polynomial identity
  $\mathcal{B}_n((-1)^a) = -\frac{n}{2} E_{n-1}(0)$
- `sylvesterSum_neg_one_one_of_even_odd`, `sylvesterSum_neg_one_two_of_even_odd` (**Corollary 2**,
  ``): closed forms for $S_1^{(-1)}(a, b)$ and $S_2^{(-1)}(a, b)$ when $a$ is even
  and $b$ is odd
- `sylvesterSum_one_one`, `sylvesterSum_two_one`: Brown–Shiue (1993) and Rødseth (1994) classical
  Sylvester sum formulas $S_1^{(1)}(a, b)$ and $S_2^{(1)}(a, b)$ deduced at $\lambda = 1$
- `nonrepresentableFinset_four_eleven`, `sylvesterSum_four_eleven_neg_one_one`,
  `sylvesterSum_four_eleven_neg_one_two`: explicit enumeration of $\mathrm{NR}(4, 11)$ and concrete
  evaluations $S_1^{(-1)}(4, 11) = 80$ and $S_2^{(-1)}(4, 11) = 1870$
- `sylvesterSum_two_three_two_apostolBernoulli_eq_one`,
  `sylvesterSum_two_three_one_bernoulli_apostolBernoulli_eq_one`: concrete numerical checks of
  Theorems 2 and 3 at $(a, b) = (2, 3)$

## Source correspondence

- `main.tex`, Section 1 (lines 88–95) and Section 4
  (`Apostol-Bernoulli numbers`, lines 338–406):
  - Classical $S_1^{(1)}(a, b)$ and $S_2^{(1)}(a, b)$ (lines 90, 94): `sylvesterSum_one_one`,
    `sylvesterSum_two_one`
  - `Theorem \ref{th:m}` (lines 338–346): `sylvesterSum_eq_apostolBernoulli`
  - Remark on $m = 1$ reduction (line 350):
    `sylvesterSum_eq_apostolBernoulli_one_eq_sylvesterSum_one`
  - Remark on $\lambda^a = \lambda^b = 1$ and $a \leftrightarrow b$ symmetry (line 354):
    `eq_one_of_pow_eq_one_of_coprime`, `sylvesterSum_eq_bernoulli_apostolBernoulli_right`
  - `Theorem \ref{th:m1}` (lines 364–371): `sylvesterSum_eq_bernoulli_apostolBernoulli`
  - Remark on Euler polynomials at $\lambda = -1$ (lines 375–378):
    `apostolBernoulliNumber_neg_one_pow_of_odd`
  - `Corollary \ref{cor:m1}` (lines 384–391): `sylvesterSum_neg_one_one_of_even_odd`,
    `sylvesterSum_neg_one_two_of_even_odd`
  - Explicit set $\mathrm{NR}(4, 11)$ and numerical examples at $(a, b) = (4, 11)$ (lines 393–405):
    `nonrepresentableFinset_four_eleven`, `sylvesterSum_four_eleven_neg_one_one`,
    `sylvesterSum_four_eleven_neg_one_two`

## Formalization Notes

None (the intermediate display slip on line 324 and the $n = 0$ index boundary in the line 375
remark do not affect the theorem statements; see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2105_08274

/-- Remark (line 354): for coprime integers $a, b$, if $\lambda^a = 1$ and $\lambda^b = 1$ in a
field $K$, then $\lambda = 1$. -/
theorem eq_one_of_pow_eq_one_of_coprime {K : Type*} [Field K] {a b : ℕ} (hcop : a.Coprime b)
    {lam : K} (hlama : lam ^ a = 1) (hlamb : lam ^ b = 1) : lam = 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb1 : b = 1 := by simpa using hcop
    simpa [hb1] using hlamb
  · have hlam0 : lam ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, zero_pow ha0] at hlama)
    have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
      have h := Nat.gcd_eq_gcd_ab a b
      rwa [hcop.gcd_eq_one, Nat.cast_one] at h
    calc
      lam = lam ^ (1 : ℤ) := (zpow_one lam).symm
      _ = lam ^ ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by rw [← hbez]
      _ = (lam ^ (a : ℤ)) ^ Nat.gcdA a b * (lam ^ (b : ℤ)) ^ Nat.gcdB a b := by
            rw [zpow_add₀ hlam0, zpow_mul, zpow_mul]
      _ = 1 := by simp [zpow_natCast, hlama, hlamb]

section MainTheorems

variable {K : Type*} [Field K] [CharZero K]

/-- **Theorem 2** (`Theorem \ref{th:m}` of Komatsu and Zhang, `arXiv:2105.08274`, lines 338–346):
For coprime positive integers $a, b$, $\lambda \neq 0$ with $\lambda^a \neq 1$ and
$\lambda^b \neq 1$, and any $m \ge 0$,
$$\begin{aligned}
S_m^{(\lambda)}(a, b) &= \lambda^{a b - 1} \sum_{\ell=0}^m \sum_{i=0}^{\ell+2}
  \binom{\ell+2}{i} \binom{m}{\ell} \frac{a^{m-\ell+i-1} b^{m-i+1}}{(\ell+1)(\ell+2)}
  \mathcal{B}_i(\lambda^a)\mathcal{B}_{\ell-i+2}(\lambda^b) \\
&\quad - \frac{1}{(m+1)(m+2)\lambda} \sum_{i=0}^{m+2}
  \binom{m+2}{i} a^{i-1} b^{m-i+1} \mathcal{B}_i(\lambda^a)\mathcal{B}_{m-i+2}(\lambda^b)
  - \frac{\mathcal{B}_{m+1}(\lambda)}{(m+1)\lambda}.
\end{aligned}$$ -/
theorem sylvesterSum_eq_apostolBernoulli {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {lam : K} (hlam0 : lam ≠ 0) (hlama : lam ^ a ≠ 1) (hlamb : lam ^ b ≠ 1)
    (m : ℕ) :
    sylvesterSum hcop lam m =
      lam ^ (a * b - 1) *
        ∑ l ∈ Finset.range (m + 1),
          ∑ i ∈ Finset.range (l + 3),
            ((l + 2).choose i : K) * (m.choose l : K) *
              ((a : K) ^ ((m : ℤ) - (l : ℤ) + (i : ℤ) - 1) *
                (b : K) ^ ((m : ℤ) - (i : ℤ) + 1) /
                (((l + 1 : K) * (l + 2 : K)))) *
              apostolBernoulliNumber i (lam ^ a) *
              apostolBernoulliNumber (l + 2 - i) (lam ^ b) -
      (1 / (((m + 1 : K) * (m + 2 : K)) * lam)) *
        ∑ i ∈ Finset.range (m + 3),
          ((m + 2).choose i : K) *
            ((a : K) ^ ((i : ℤ) - 1) * (b : K) ^ ((m : ℤ) - (i : ℤ) + 1)) *
            apostolBernoulliNumber i (lam ^ a) *
            apostolBernoulliNumber (m + 2 - i) (lam ^ b) -
      apostolBernoulliNumber (m + 1) lam / ((m + 1 : K) * lam) := by
  have ha_ne : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb_ne : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hab_pos : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ha.ne' hb.ne')
  let Aa : PowerSeries K := PowerSeries.rescale (a : K) (PowerSeries.apostolBernoulli (lam ^ a))
  let Ab : PowerSeries K := PowerSeries.rescale (b : K) (PowerSeries.apostolBernoulli (lam ^ b))
  have hAaAb_zero : PowerSeries.coeff 0 (Aa * Ab) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
    simp only [Aa, Ab, PowerSeries.constantCoeff_rescale, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_apostolBernoulli, apostolBernoulliNumber_zero, ite_eq_right hlama,
      ite_eq_right hlamb, mul_zero]
  have hAaAb_one : PowerSeries.coeff 1 (Aa * Ab) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [Aa, Ab, PowerSeries.coeff_rescale, PowerSeries.coeff_apostolBernoulli, hlama, hlamb]
  have hAaAb_coeff : ∀ l : ℕ,
      PowerSeries.coeff (l + 2) (Aa * Ab) =
        ((l + 2).factorial : K)⁻¹ *
          ∑ i ∈ Finset.range (l + 3),
            ((l + 2).choose i : K) * (a : K) ^ i * (b : K) ^ (l + 2 - i) *
              apostolBernoulliNumber i (lam ^ a) *
              apostolBernoulliNumber (l + 2 - i) (lam ^ b) := by
    intro l
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ l + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfac_l2 : ((l + 2).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (l + 2).factorial_ne_zero
    have hfac_i : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hfac_sub : ((l + 2 - i).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (l + 2 - i).factorial_ne_zero
    dsimp only
    simp only [Aa, Ab, PowerSeries.coeff_rescale, PowerSeries.coeff_apostolBernoulli]
    rw [Nat.cast_choose K hi_le]
    field_simp [hfac_l2, hfac_i, hfac_sub]
  have hcoeff := congr_arg (PowerSeries.coeff (m + 2))
    (apostol_sylvesterExpGenSeries_eq ha hcop hlam0)
  have hLHS_coeff :
      PowerSeries.coeff (m + 2)
        ((PowerSeries.C ((a : K) * (b : K)) * PowerSeries.X ^ 2) *
          sylvesterExpGenSeries hcop lam) =
        (a : K) * (b : K) * ((m.factorial : K)⁻¹ * sylvesterSum hcop lam m) := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, sq, mul_assoc PowerSeries.X,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_sylvesterExpGenSeries]
  have hRHS2_coeff :
      PowerSeries.coeff (m + 2)
        (PowerSeries.C (lam⁻¹ * (a : K) * (b : K)) * PowerSeries.X *
          PowerSeries.apostolBernoulli lam) =
        lam⁻¹ * (a : K) * (b : K) *
          (((m + 1).factorial : K)⁻¹ * apostolBernoulliNumber (m + 1) lam) := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_apostolBernoulli]
  have hRHS1a_coeff :
      PowerSeries.coeff (m + 2) (PowerSeries.C lam⁻¹ * (Aa * Ab)) =
        lam⁻¹ * PowerSeries.coeff (m + 2) (Aa * Ab) :=
    PowerSeries.coeff_C_mul (m + 2) _ _
  have hRHS1b_coeff :
      PowerSeries.coeff (m + 2)
        (PowerSeries.C lam⁻¹ *
          (PowerSeries.C (lam ^ (a * b)) *
            PowerSeries.rescale ((a * b : ℕ) : K) (PowerSeries.exp K)) *
          Aa * Ab) =
        lam ^ (a * b - 1) *
          ∑ l ∈ Finset.range (m + 1),
            ((m - l).factorial : K)⁻¹ * ((a : K) * (b : K)) ^ (m - l) *
              PowerSeries.coeff (l + 2) (Aa * Ab) := by
    have hrew :
        PowerSeries.C lam⁻¹ *
            (PowerSeries.C (lam ^ (a * b)) *
              PowerSeries.rescale ((a * b : ℕ) : K) (PowerSeries.exp K)) *
            Aa * Ab =
          PowerSeries.C (lam ^ (a * b - 1)) *
            (PowerSeries.rescale ((a * b : ℕ) : K) (PowerSeries.exp K) * (Aa * Ab)) := by
      have hlam_ab : lam⁻¹ * lam ^ (a * b) = lam ^ (a * b - 1) := by
        calc lam⁻¹ * lam ^ (a * b)
            = (lam⁻¹ * lam) * lam ^ (a * b - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hab_pos, pow_succ']
                ring
          _ = lam ^ (a * b - 1) := by rw [inv_mul_cancel₀ hlam0, one_mul]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, hlam_ab, mul_assoc]
    rw [hrew, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hsub_top : m + 2 - (m + 1) = 1 := by omega
    simp only [Nat.sub_self, hsub_top, hAaAb_zero, hAaAb_one, mul_zero, add_zero]
    refine congr_arg (lam ^ (a * b - 1) * ·) ?_
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr (M := K) rfl fun l hl ↦ ?_
    have hl_le : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsub1 : m + 1 - 1 - l = m - l := by omega
    have hsub2 : m + 2 - (m - l) = l + 2 := by omega
    rw [hsub1, hsub2, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Nat.cast_mul, mul_comm]
    simp only [one_div, map_inv₀, map_natCast]
    ring
  have hRHS1_split :
      PowerSeries.C lam⁻¹ *
          (PowerSeries.C (lam ^ (a * b)) *
            PowerSeries.rescale ((a * b : ℕ) : K) (PowerSeries.exp K) - 1) *
          Aa * Ab =
        PowerSeries.C lam⁻¹ *
          (PowerSeries.C (lam ^ (a * b)) *
            PowerSeries.rescale ((a * b : ℕ) : K) (PowerSeries.exp K)) *
          Aa * Ab -
        PowerSeries.C lam⁻¹ * (Aa * Ab) := by ring
  rw [hLHS_coeff, hRHS1_split, map_sub, map_sub, hRHS1b_coeff, hRHS1a_coeff, hRHS2_coeff] at hcoeff
  have hfac_m : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hscale :
      sylvesterSum hcop lam m =
        ((m.factorial : K) * ((a : K) * (b : K))⁻¹) *
          ((a : K) * (b : K) * ((m.factorial : K)⁻¹ * sylvesterSum hcop lam m)) := by
    field_simp [hfac_m, ha_ne, hb_ne]
  rw [hscale, hcoeff, mul_sub, mul_sub]
  congr 1
  · congr 1
    · rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_le : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [hAaAb_coeff l]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ l + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hfac_ml : ((m - l).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (m - l).factorial_ne_zero
      have hfac_l : (l.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
      have hchoose_ml :
          (m.choose l : K) * ((m - l).factorial : K) * (l.factorial : K) = (m.factorial : K) := by
        have hnat : m.choose l * (m - l).factorial * l.factorial = m.factorial := by
          have h0 := Nat.choose_mul_factorial_mul_factorial hl_le
          linarith
        exact_mod_cast hnat
      have hfac_l2 :
          ((l + 2).factorial : K) = (l.factorial : K) * ((l + 1 : K) * (l + 2 : K)) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have hl1 : (l + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
      have hl2 : (l + 2 : K) ≠ 0 := by exact_mod_cast (by omega : l + 2 ≠ 0)
      have hpowa :
          (a : K)⁻¹ * ((a : K) ^ (m - l) * (a : K) ^ i) =
            (a : K) ^ ((m : ℤ) - (l : ℤ) + (i : ℤ) - 1) := by
        calc
          (a : K)⁻¹ * ((a : K) ^ (m - l) * (a : K) ^ i)
              = (a : K) ^ (-1 : ℤ) * ((a : K) ^ (m - l + i : ℕ)) := by
                  rw [zpow_neg_one, pow_add]
          _ = (a : K) ^ (-1 + ((m - l + i : ℕ) : ℤ)) := by
                rw [zpow_add₀ ha_ne, zpow_natCast]
          _ = (a : K) ^ ((m : ℤ) - (l : ℤ) + (i : ℤ) - 1) := by
                congr 1
                zify [hl_le]
                ring
      have hpowb :
          (b : K)⁻¹ * ((b : K) ^ (m - l) * (b : K) ^ (l + 2 - i)) =
            (b : K) ^ ((m : ℤ) - (i : ℤ) + 1) := by
        calc
          (b : K)⁻¹ * ((b : K) ^ (m - l) * (b : K) ^ (l + 2 - i))
              = (b : K) ^ (-1 : ℤ) * ((b : K) ^ (m - l + (l + 2 - i) : ℕ)) := by
                  rw [zpow_neg_one, pow_add]
          _ = (b : K) ^ (-1 + ((m - l + (l + 2 - i) : ℕ) : ℤ)) := by
                rw [zpow_add₀ hb_ne, zpow_natCast]
          _ = (b : K) ^ ((m : ℤ) - (i : ℤ) + 1) := by
                congr 1
                zify [hl_le, hi_le]
                ring
      calc
        (m.factorial : K) * ((a : K) * (b : K))⁻¹ *
            lam ^ (a * b - 1) *
            (((m - l).factorial : K)⁻¹ * ((a : K) * (b : K)) ^ (m - l) *
              (((l + 2).factorial : K)⁻¹ *
                (((l + 2).choose i : K) * (a : K) ^ i * (b : K) ^ (l + 2 - i) *
                  apostolBernoulliNumber i (lam ^ a) *
                  apostolBernoulliNumber (l + 2 - i) (lam ^ b))))
            = lam ^ (a * b - 1) *
                (((l + 2).choose i : K) *
                  ((m.factorial : K) * ((m - l).factorial : K)⁻¹ * ((l + 2).factorial : K)⁻¹) *
                  (((a : K)⁻¹ * ((a : K) ^ (m - l) * (a : K) ^ i)) *
                    ((b : K)⁻¹ * ((b : K) ^ (m - l) * (b : K) ^ (l + 2 - i)))) *
                  apostolBernoulliNumber i (lam ^ a) *
                  apostolBernoulliNumber (l + 2 - i) (lam ^ b)) := by
                rw [mul_pow, mul_inv]
                ring
        _ = lam ^ (a * b - 1) *
              (((l + 2).choose i : K) * (m.choose l : K) *
                ((a : K) ^ ((m : ℤ) - (l : ℤ) + (i : ℤ) - 1) *
                  (b : K) ^ ((m : ℤ) - (i : ℤ) + 1) /
                  (((l + 1 : K) * (l + 2 : K)))) *
                apostolBernoulliNumber i (lam ^ a) *
                apostolBernoulliNumber (l + 2 - i) (lam ^ b)) := by
              rw [hpowa, hpowb, ← hchoose_ml, hfac_l2]
              field_simp [hfac_ml, hfac_l, hl1, hl2]
    · rw [hAaAb_coeff m]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ m + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hm1 : (m + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hm2 : (m + 2 : K) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
      have hfac_m2 :
          ((m + 2).factorial : K) = (m.factorial : K) * ((m + 1 : K) * (m + 2 : K)) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have hpowa : (a : K)⁻¹ * (a : K) ^ i = (a : K) ^ ((i : ℤ) - 1) := by
        calc
          (a : K)⁻¹ * (a : K) ^ i = (a : K) ^ (-1 : ℤ) * (a : K) ^ (i : ℤ) := by
              rw [zpow_neg_one, zpow_natCast]
          _ = (a : K) ^ ((i : ℤ) - 1) := by
              rw [← zpow_add₀ ha_ne]
              congr 1
      have hpowb : (b : K)⁻¹ * (b : K) ^ (m + 2 - i) = (b : K) ^ ((m : ℤ) - (i : ℤ) + 1) := by
        calc
          (b : K)⁻¹ * (b : K) ^ (m + 2 - i)
              = (b : K) ^ (-1 : ℤ) * ((b : K) ^ (m + 2 - i : ℕ)) := by
                  rw [zpow_neg_one]
          _ = (b : K) ^ (-1 + ((m + 2 - i : ℕ) : ℤ)) := by
                rw [zpow_add₀ hb_ne, zpow_natCast]
          _ = (b : K) ^ ((m : ℤ) - (i : ℤ) + 1) := by
                congr 1
                zify [hi_le]
                ring
      calc
        (m.factorial : K) * ((a : K) * (b : K))⁻¹ *
            (lam⁻¹ *
              (((m + 2).factorial : K)⁻¹ *
                (((m + 2).choose i : K) * (a : K) ^ i * (b : K) ^ (m + 2 - i) *
                  apostolBernoulliNumber i (lam ^ a) *
                  apostolBernoulliNumber (m + 2 - i) (lam ^ b))))
            = (1 / (((m + 1 : K) * (m + 2 : K)) * lam)) *
                (((m + 2).choose i : K) *
                  (((a : K)⁻¹ * (a : K) ^ i) * ((b : K)⁻¹ * (b : K) ^ (m + 2 - i))) *
                  apostolBernoulliNumber i (lam ^ a) *
                  apostolBernoulliNumber (m + 2 - i) (lam ^ b)) := by
                rw [hfac_m2, mul_inv]
                field_simp [hfac_m, hm1, hm2, hlam0]
        _ = (1 / (((m + 1 : K) * (m + 2 : K)) * lam)) *
              (((m + 2).choose i : K) *
                ((a : K) ^ ((i : ℤ) - 1) * (b : K) ^ ((m : ℤ) - (i : ℤ) + 1)) *
                apostolBernoulliNumber i (lam ^ a) *
                apostolBernoulliNumber (m + 2 - i) (lam ^ b)) := by
              rw [hpowa, hpowb]
  · have hm1 : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hfac_m, ha_ne, hb_ne, hm1, hlam0]
    push_cast
    ring

/-- Remark (line 350): specializing Theorem 2 (`sylvesterSum_eq_apostolBernoulli`) at $m = 1$
reduces directly to the closed-form formula of Theorem 1 (`sylvesterSum_one`). -/
theorem sylvesterSum_eq_apostolBernoulli_one_eq_sylvesterSum_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {lam : K} (hlam0 : lam ≠ 0) (hlama : lam ^ a ≠ 1) (hlamb : lam ^ b ≠ 1) :
    lam ^ (a * b - 1) *
        ∑ l ∈ Finset.range 2,
          ∑ i ∈ Finset.range (l + 3),
            ((l + 2).choose i : K) * ((1 : ℕ).choose l : K) *
              ((a : K) ^ ((1 : ℤ) - (l : ℤ) + (i : ℤ) - 1) *
                (b : K) ^ ((1 : ℤ) - (i : ℤ) + 1) /
                (((l + 1 : K) * (l + 2 : K)))) *
              apostolBernoulliNumber i (lam ^ a) *
              apostolBernoulliNumber (l + 2 - i) (lam ^ b) -
      (1 / (((1 + 1 : K) * (1 + 2 : K)) * lam)) *
        ∑ i ∈ Finset.range 4,
          ((3 : ℕ).choose i : K) *
            ((a : K) ^ ((i : ℤ) - 1) * (b : K) ^ ((1 : ℤ) - (i : ℤ) + 1)) *
            apostolBernoulliNumber i (lam ^ a) *
            apostolBernoulliNumber (3 - i) (lam ^ b) -
      apostolBernoulliNumber 2 lam / ((1 + 1 : K) * lam) =
      1 / (lam - 1) ^ 2 +
        (a : K) * (b : K) * lam ^ (a * b - 1) / ((lam ^ a - 1) * (lam ^ b - 1)) -
        (lam ^ (a * b) - 1) *
          (((a : K) + (b : K)) * lam ^ (a + b) - (a : K) * lam ^ a - (b : K) * lam ^ b) /
          (lam * (lam ^ a - 1) ^ 2 * (lam ^ b - 1) ^ 2) := by
  have h1 := sylvesterSum_eq_apostolBernoulli ha hb hcop hlam0 hlama hlamb 1
  norm_num only at h1 ⊢
  rw [← h1, sylvesterSum_one ha hb hcop hlam0 hlama hlamb]

/-- **Theorem 3** (`Theorem \ref{th:m1}` of Komatsu and Zhang, `arXiv:2105.08274`, lines 364–371):
For coprime positive integers $a, b$, $\lambda \neq 0$ with $\lambda^a = 1$ and $\lambda^b \neq 1$,
and any $m \ge 0$,
$$S_m^{(\lambda)}(a, b) =
  \sum_{\ell=0}^{m+1} \sum_{i=0}^\ell \binom{m+1}{\ell} \binom{\ell}{i}
    \frac{a^{m-\ell+i+1} b^{m-i+1}}{(m-\ell+2)(m+1)\lambda}
    B_i \mathcal{B}_{\ell-i}(\lambda^b) -
  \frac{\mathcal{B}_{m+1}(\lambda)}{(m+1)\lambda}.$$ -/
theorem sylvesterSum_eq_bernoulli_apostolBernoulli {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {lam : K} (hlam0 : lam ≠ 0) (hlama : lam ^ a = 1)
    (m : ℕ) :
    sylvesterSum hcop lam m =
      ∑ l ∈ Finset.range (m + 2),
        ∑ i ∈ Finset.range (l + 1),
          ((m + 1).choose l : K) * (l.choose i : K) *
            ((a : K) ^ ((m : ℤ) - (l : ℤ) + (i : ℤ) + 1) * (b : K) ^ ((m : ℤ) - (i : ℤ) + 1) /
              ((((m : K) - (l : K) + 2) * (m + 1 : K)) * lam)) *
            algebraMap ℚ K (bernoulli i) *
            apostolBernoulliNumber (l - i) (lam ^ b) -
      apostolBernoulliNumber (m + 1) lam / ((m + 1 : K) * lam) := by
  have ha_ne : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb_ne : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hlam_ab : lam ^ (a * b) = 1 := by rw [pow_mul, hlama, one_pow]
  let Gexp : PowerSeries K :=
    PowerSeries.mk fun k ↦
      ((k + 1).factorial : K)⁻¹ * ((a * b : ℕ) : K) ^ k
  have hGexp_mul :
      PowerSeries.C ((a * b : ℕ) : K) * PowerSeries.X * Gexp =
        PowerSeries.rescale ((a * b : ℕ) : K) (PowerSeries.exp K) - 1 := by
    ext n
    rcases n with _ | k
    · simp [Gexp]
    · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero, one_div,
        map_inv₀, map_natCast, pow_succ']
      ring
  let Aa : PowerSeries K := PowerSeries.rescale (a : K) (PowerSeries.apostolBernoulli (lam ^ a))
  let Ab : PowerSeries K := PowerSeries.rescale (b : K) (PowerSeries.apostolBernoulli (lam ^ b))
  have hAa_coeff : ∀ i : ℕ,
      PowerSeries.coeff i Aa =
        (i.factorial : K)⁻¹ * ((a : K) ^ i * algebraMap ℚ K (bernoulli i)) := by
    intro i
    simp only [Aa, hlama, PowerSeries.coeff_rescale, PowerSeries.coeff_apostolBernoulli,
      apostolBernoulliNumber_one_right]
    ring
  have hAb_coeff : ∀ j : ℕ,
      PowerSeries.coeff j Ab =
        (j.factorial : K)⁻¹ * ((b : K) ^ j * apostolBernoulliNumber j (lam ^ b)) := by
    intro j
    simp only [Ab, PowerSeries.coeff_rescale, PowerSeries.coeff_apostolBernoulli]
    ring
  have hmaster := apostol_sylvesterExpGenSeries_eq ha hcop hlam0
  rw [hlam_ab, map_one, one_mul, ← hGexp_mul] at hmaster
  have hX_eq :
      PowerSeries.C ((a : K) * (b : K)) * PowerSeries.X *
          (PowerSeries.X * sylvesterExpGenSeries hcop lam) =
        PowerSeries.C ((a : K) * (b : K)) * PowerSeries.X *
          (PowerSeries.C lam⁻¹ * (Gexp * (Aa * Ab)) -
            PowerSeries.C lam⁻¹ * PowerSeries.apostolBernoulli lam) := by
    calc
      PowerSeries.C ((a : K) * (b : K)) * PowerSeries.X *
          (PowerSeries.X * sylvesterExpGenSeries hcop lam)
          = (PowerSeries.C ((a : K) * (b : K)) * PowerSeries.X ^ 2) *
              sylvesterExpGenSeries hcop lam := by rw [sq]; ring
      _ = PowerSeries.C lam⁻¹ *
            (PowerSeries.C ((a * b : ℕ) : K) * PowerSeries.X * Gexp) * Aa * Ab -
          PowerSeries.C (lam⁻¹ * (a : K) * (b : K)) * PowerSeries.X *
            PowerSeries.apostolBernoulli lam := hmaster
      _ = PowerSeries.C ((a : K) * (b : K)) * PowerSeries.X *
            (PowerSeries.C lam⁻¹ * (Gexp * (Aa * Ab)) -
              PowerSeries.C lam⁻¹ * PowerSeries.apostolBernoulli lam) := by
            simp only [Nat.cast_mul, map_mul]
            ring
  have hseries_eq :
      PowerSeries.X * sylvesterExpGenSeries hcop lam =
        PowerSeries.C lam⁻¹ * (Gexp * (Aa * Ab)) -
          PowerSeries.C lam⁻¹ * PowerSeries.apostolBernoulli lam := by
    rw [← PowerSeries.X_mul_inj]
    have hcab :
        PowerSeries.C (((a : K) * (b : K))⁻¹) * PowerSeries.C ((a : K) * (b : K)) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero ha_ne hb_ne), map_one]
    calc
      PowerSeries.X * (PowerSeries.X * sylvesterExpGenSeries hcop lam)
          = (PowerSeries.C (((a : K) * (b : K))⁻¹) * PowerSeries.C ((a : K) * (b : K))) *
              (PowerSeries.X * (PowerSeries.X * sylvesterExpGenSeries hcop lam)) := by
              rw [hcab, one_mul]
      _ = PowerSeries.C (((a : K) * (b : K))⁻¹) *
            (PowerSeries.C ((a : K) * (b : K)) * PowerSeries.X *
              (PowerSeries.X * sylvesterExpGenSeries hcop lam)) := by ring
      _ = PowerSeries.C (((a : K) * (b : K))⁻¹) *
            (PowerSeries.C ((a : K) * (b : K)) * PowerSeries.X *
              (PowerSeries.C lam⁻¹ * (Gexp * (Aa * Ab)) -
                PowerSeries.C lam⁻¹ * PowerSeries.apostolBernoulli lam)) := by rw [hX_eq]
      _ = (PowerSeries.C (((a : K) * (b : K))⁻¹) * PowerSeries.C ((a : K) * (b : K))) *
            (PowerSeries.X *
              (PowerSeries.C lam⁻¹ * (Gexp * (Aa * Ab)) -
                PowerSeries.C lam⁻¹ * PowerSeries.apostolBernoulli lam)) := by ring
      _ = PowerSeries.X *
            (PowerSeries.C lam⁻¹ * (Gexp * (Aa * Ab)) -
              PowerSeries.C lam⁻¹ * PowerSeries.apostolBernoulli lam) := by
            rw [hcab, one_mul]
  have hcoeff := congr_arg (PowerSeries.coeff (m + 1)) hseries_eq
  rw [PowerSeries.coeff_succ_X_mul, coeff_sylvesterExpGenSeries, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_apostolBernoulli,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hfac_m : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hscale :
      sylvesterSum hcop lam m =
        (m.factorial : K) * ((m.factorial : K)⁻¹ * sylvesterSum hcop lam m) := by
    rw [mul_inv_cancel_left₀ hfac_m]
  rw [hscale, hcoeff, mul_sub]
  congr 1
  · simp only [Finset.mul_sum]
    rw [← Finset.sum_range_reflect (fun k ↦
      ↑m.factorial * (lam⁻¹ * (PowerSeries.coeff k Gexp * PowerSeries.coeff (m + 1 - k) (Aa * Ab))))
      (m + 2)]
    refine Finset.sum_congr (M := K) rfl fun l hl ↦ ?_
    have hl_le : l ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsub_l : m + 1 - (m + 2 - 1 - l) = l := by omega
    have hrefl_l : m + 2 - 1 - l = m + 1 - l := by omega
    rw [hsub_l, hrefl_l, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hAa_coeff i, hAb_coeff (l - i)]
    simp only [Gexp, PowerSeries.coeff_mk, Nat.cast_mul]
    have hfac_i : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hfac_li : ((l - i).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (l - i).factorial_ne_zero
    have hfac_ml : ((m + 1 - l).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (m + 1 - l).factorial_ne_zero
    have hchoose_l :
        (l.choose i : K) * (i.factorial : K) * ((l - i).factorial : K) = (l.factorial : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
    have hchoose_m1 :
        ((m + 1).choose l : K) * (l.factorial : K) * ((m + 1 - l).factorial : K) =
          ((m + 1).factorial : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl_le
    have hfac_m1_eq : ((m + 1).factorial : K) = (m.factorial : K) * (m + 1 : K) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac_k1_eq :
        ((m + 1 - l + 1).factorial : K) =
          ((m + 1 - l).factorial : K) * ((m : K) - (l : K) + 2) := by
      have hk_sub : m + 1 - l + 1 = (m + 1 - l) + 1 := rfl
      rw [hk_sub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, Nat.cast_sub hl_le]
      push_cast
      ring
    have hml2 : (m : K) - (l : K) + 2 ≠ 0 := by
      have heq : (m : K) - (l : K) + 2 = ((m + 1 - l : ℕ) : K) + 1 := by
        rw [Nat.cast_sub hl_le]
        push_cast
        ring
      rw [heq]
      exact Nat.cast_add_one_ne_zero (m + 1 - l)
    have hpowa :
        (a : K) ^ (m + 1 - l) * (a : K) ^ i =
          (a : K) ^ ((m : ℤ) - (l : ℤ) + (i : ℤ) + 1) := by
      rw [← pow_add, ← zpow_natCast]
      congr 1
      omega
    have hpowb :
        (b : K) ^ (m + 1 - l) * (b : K) ^ (l - i) =
          (b : K) ^ ((m : ℤ) - (i : ℤ) + 1) := by
      rw [← pow_add, ← zpow_natCast]
      congr 1
      omega
    have hchoose_prod :
        ((m + 1).choose l : K) * (l.choose i : K) *
          ((m + 1 - l).factorial : K) * (i.factorial : K) * ((l - i).factorial : K) =
        (m.factorial : K) * ((m : K) + 1) := by
      calc
        ((m + 1).choose l : K) * (l.choose i : K) *
            ((m + 1 - l).factorial : K) * (i.factorial : K) * ((l - i).factorial : K)
            = ((m + 1).choose l : K) *
                ((l.choose i : K) * (i.factorial : K) * ((l - i).factorial : K)) *
                ((m + 1 - l).factorial : K) := by ring
        _ = ((m + 1).choose l : K) * (l.factorial : K) * ((m + 1 - l).factorial : K) := by
              rw [hchoose_l]
        _ = ((m + 1).factorial : K) := hchoose_m1
        _ = (m.factorial : K) * ((m : K) + 1) := hfac_m1_eq
    calc
      (m.factorial : K) *
          (lam⁻¹ *
            (((m + 1 - l + 1).factorial : K)⁻¹ * ((a : K) * (b : K)) ^ (m + 1 - l) *
              (((i.factorial : K)⁻¹ * ((a : K) ^ i * algebraMap ℚ K (bernoulli i))) *
                (((l - i).factorial : K)⁻¹ *
                  ((b : K) ^ (l - i) * apostolBernoulliNumber (l - i) (lam ^ b))))))
          = ((m.factorial : K) * ((m + 1 - l + 1).factorial : K)⁻¹ *
                (i.factorial : K)⁻¹ * ((l - i).factorial : K)⁻¹ * lam⁻¹) *
              (((a : K) ^ (m + 1 - l) * (a : K) ^ i) *
                ((b : K) ^ (m + 1 - l) * (b : K) ^ (l - i))) *
              algebraMap ℚ K (bernoulli i) * apostolBernoulliNumber (l - i) (lam ^ b) := by
              rw [mul_pow]
              ring
      _ = ((m + 1).choose l : K) * (l.choose i : K) *
            ((a : K) ^ ((m : ℤ) - (l : ℤ) + (i : ℤ) + 1) * (b : K) ^ ((m : ℤ) - (i : ℤ) + 1) /
              ((((m : K) - (l : K) + 2) * (m + 1 : K)) * lam)) *
            algebraMap ℚ K (bernoulli i) *
            apostolBernoulliNumber (l - i) (lam ^ b) := by
            rw [hpowa, hpowb, hfac_k1_eq]
            field_simp [hfac_m, hfac_ml, hfac_i, hfac_li, hm1, hml2, hlam0]
            linear_combination
              (algebraMap ℚ K (bernoulli i) * apostolBernoulliNumber (l - i) (lam ^ b)) *
                hchoose_prod.symm
  · rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hfac_m, hm1, hlam0]
    push_cast
    ring

/-- Symmetric counterpart of Theorem 3 when $\lambda^b = 1$, obtained by swapping $a$ and $b$. -/
theorem sylvesterSum_eq_bernoulli_apostolBernoulli_right {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {lam : K} (hlam0 : lam ≠ 0) (hlamb : lam ^ b = 1) (m : ℕ) :
    sylvesterSum hcop lam m =
      ∑ l ∈ Finset.range (m + 2),
        ∑ i ∈ Finset.range (l + 1),
          ((m + 1).choose l : K) * (l.choose i : K) *
            ((b : K) ^ ((m : ℤ) - (l : ℤ) + (i : ℤ) + 1) * (a : K) ^ ((m : ℤ) - (i : ℤ) + 1) /
              ((((m : K) - (l : K) + 2) * (m + 1 : K)) * lam)) *
            algebraMap ℚ K (bernoulli i) *
            apostolBernoulliNumber (l - i) (lam ^ a) -
      apostolBernoulliNumber (m + 1) lam / ((m + 1 : K) * lam) := by
  rw [sylvesterSum_comm, sylvesterSum_eq_bernoulli_apostolBernoulli hb ha hcop.symm hlam0 hlamb]

/-- Remark (line 375): when $a$ is odd, $\mathcal{B}_n((-1)^a) = -\frac{n}{2} E_{n-1}(0)$ for all
$n \ge 1$ (and both sides vanish at $n = 0$). -/
theorem apostolBernoulliNumber_neg_one_pow_of_odd {a : ℕ} (ha : Odd a) (n : ℕ) :
    apostolBernoulliNumber n ((-1 : K) ^ a) =
      -(n : K) * algebraMap ℚ K ((Polynomial.euler (n - 1)).eval 0) / 2 := by
  rw [ha.neg_one_pow]
  rcases n with _ | m
  · simp [show (-1 : K) ≠ 1 by norm_num]
  have hseries :
      PowerSeries.apostolBernoulli (-1 : K) =
        -(bernoulliPowerSeries K - PowerSeries.rescale (2 : K) (bernoulliPowerSeries K)) := by
    symm
    apply PowerSeries.eq_apostolBernoulli_of_mul_exp_sub_one
    rw [← PowerSeries.X_mul_inj]
    have h1 := bernoulliPowerSeries_mul_exp_sub_one K
    have h2 := congr_arg (PowerSeries.rescale (2 : K)) (bernoulliPowerSeries_mul_exp_sub_one K)
    have hexp2 : PowerSeries.rescale (2 : K) (PowerSeries.exp K) =
        PowerSeries.exp K * PowerSeries.exp K := by
      have hsum : PowerSeries.rescale (1 : K) (PowerSeries.exp K) *
          PowerSeries.rescale (1 : K) (PowerSeries.exp K) =
          PowerSeries.rescale ((1 : K) + 1) (PowerSeries.exp K) :=
        PowerSeries.exp_mul_exp_eq_exp_add (1 : K) (1 : K)
      simp only [PowerSeries.rescale_one, one_add_one_eq_two] at hsum
      exact hsum.symm
    rw [map_mul, map_sub, PowerSeries.rescale_X, map_one, hexp2] at h2
    have h1' : (PowerSeries.exp K - 1) * bernoulliPowerSeries K = PowerSeries.X := by
      rw [mul_comm, h1]
    have hC2 : PowerSeries.C (2 : K) = 2 := map_ofNat PowerSeries.C 2
    calc
      PowerSeries.X *
          (-(bernoulliPowerSeries K - PowerSeries.rescale (2 : K) (bernoulliPowerSeries K)) *
            (PowerSeries.C (-1 : K) * PowerSeries.exp K - 1))
          = (-(bernoulliPowerSeries K - PowerSeries.rescale (2 : K) (bernoulliPowerSeries K)) *
              (PowerSeries.C (-1 : K) * PowerSeries.exp K - 1)) *
              ((PowerSeries.exp K - 1) * bernoulliPowerSeries K) := by
              rw [h1', mul_comm]
      _ = ((bernoulliPowerSeries K * (PowerSeries.exp K - 1)) * (PowerSeries.exp K + 1) -
            (PowerSeries.rescale (2 : K) (bernoulliPowerSeries K) *
              (PowerSeries.exp K * PowerSeries.exp K - 1))) *
            bernoulliPowerSeries K := by
            rw [map_neg, map_one]
            ring
      _ = (PowerSeries.X * (PowerSeries.exp K + 1) - PowerSeries.C (2 : K) * PowerSeries.X) *
            bernoulliPowerSeries K := by
            rw [h1, h2]
      _ = PowerSeries.X * ((PowerSeries.exp K - 1) * bernoulliPowerSeries K) := by
            rw [hC2]
            ring
      _ = PowerSeries.X * PowerSeries.X := by
            rw [h1']
  have hB_neg1 :
      apostolBernoulliNumber (m + 1) (-1 : K) =
        -((1 - (2 : K) ^ (m + 1)) * algebraMap ℚ K (bernoulli (m + 1))) := by
    rw [apostolBernoulliNumber_def, hseries, map_neg, map_sub, PowerSeries.coeff_rescale,
      ← PowerSeries.apostolBernoulli_one (K := K), PowerSeries.coeff_apostolBernoulli,
      apostolBernoulliNumber_one_right]
    have hfac_m1 : ((m + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
    field_simp [hfac_m1]
  rw [hB_neg1, Nat.add_sub_cancel, Polynomial.eval_euler, Polynomial.bernoulli_eval_zero,
    zero_div, Polynomial.bernoulli_eval_zero]
  simp only [map_mul, map_div₀, map_sub, map_pow, map_ofNat]
  have hm1 : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp [hm1]
  push_cast
  ring

/-- **Corollary 2 (part 1)** (`Corollary \ref{cor:m1}` of Komatsu and Zhang, `arXiv:2105.08274`,
lines 384–391): when $a$ is even and $b$ is odd,
$$S_1^{(-1)}(a, b) = \frac{b(a b - a - b) + 1}{4}.$$ -/
theorem sylvesterSum_neg_one_one_of_even_odd {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (ha_even : Even a) (hb_odd : Odd b) :
    sylvesterSum hcop (-1 : K) 1 =
      ((b : K) * ((a : K) * (b : K) - (a : K) - (b : K)) + 1) / 4 := by
  have hneg1 : (-1 : K) ≠ 1 := by norm_num
  have hb2 : bernoulli 2 = 1 / 6 := by norm_num [bernoulli_two]
  rw [sylvesterSum_eq_bernoulli_apostolBernoulli ha hb hcop (by norm_num)
    ha_even.neg_one_pow 1, hb_odd.neg_one_pow]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
    Nat.sub_zero, Nat.sub_self, bernoulli_zero, bernoulli_one, hb2,
    map_one, map_div₀, map_neg, map_ofNat, apostolBernoulliNumber_zero, hneg1, ↓reduceIte,
    apostolBernoulliNumber_one_of_ne_one hneg1, apostolBernoulliNumber_two_of_ne_one hneg1]
  norm_num
  ring

/-- **Corollary 2 (part 2)** (`Corollary \ref{cor:m1}` of Komatsu and Zhang, `arXiv:2105.08274`,
lines 384–391): when $a$ is even and $b$ is odd,
$$S_2^{(-1)}(a, b) = \frac{a b (b - 1)(2 a b - a - 3 b)}{12}.$$ -/
theorem sylvesterSum_neg_one_two_of_even_odd {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (ha_even : Even a) (hb_odd : Odd b) :
    sylvesterSum hcop (-1 : K) 2 =
      (a : K) * (b : K) * ((b : K) - 1) *
        (2 * (a : K) * (b : K) - (a : K) - 3 * (b : K)) / 12 := by
  have hneg1 : (-1 : K) ≠ 1 := by norm_num
  have hb2 : bernoulli 2 = 1 / 6 := by norm_num [bernoulli_two]
  have hb3 : bernoulli 3 = 0 := bernoulli_values_zero_to_six.2.2.2.1
  rw [sylvesterSum_eq_bernoulli_apostolBernoulli ha hb hcop (by norm_num)
    ha_even.neg_one_pow 2, hb_odd.neg_one_pow]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
    Nat.sub_zero, Nat.sub_self, bernoulli_zero, bernoulli_one, hb2, hb3,
    map_zero, map_one, map_div₀, map_neg, map_ofNat,
    apostolBernoulliNumber_zero, hneg1, ↓reduceIte,
    apostolBernoulliNumber_one_of_ne_one hneg1, apostolBernoulliNumber_two_of_ne_one hneg1,
    apostolBernoulliNumber_three_of_ne_one hneg1]
  norm_num
  ring

/-- Brown–Shiue formula (1993, Section 1, line 90): for coprime positive integers $a, b$,
$$S_1^{(1)}(a, b) = \frac{1}{12}(a - 1)(b - 1)(2 a b - a - b - 1).$$ -/
theorem sylvesterSum_one_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    sylvesterSum hcop (1 : K) 1 =
      ((a : K) - 1) * ((b : K) - 1) * (2 * (a : K) * (b : K) - (a : K) - (b : K) - 1) / 12 := by
  have hb2 : bernoulli 2 = 1 / 6 := bernoulli_values_zero_to_six.2.2.1
  rw [sylvesterSum_eq_bernoulli_apostolBernoulli ha hb hcop one_ne_zero (one_pow a) 1]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
    Nat.sub_zero, Nat.sub_self, one_pow, apostolBernoulliNumber_one_right,
    bernoulli_zero, bernoulli_one, hb2, map_one, map_div₀, map_neg, map_ofNat]
  norm_num
  ring

/-- Rødseth formula (1994, Section 1, line 94): for coprime positive integers $a, b$,
$$S_2^{(1)}(a, b) = \frac{1}{12}(a - 1)(b - 1) a b (a b - a - b).$$ -/
theorem sylvesterSum_two_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    sylvesterSum hcop (1 : K) 2 =
      ((a : K) - 1) * ((b : K) - 1) * (a : K) * (b : K) *
        ((a : K) * (b : K) - (a : K) - (b : K)) / 12 := by
  have hb2 : bernoulli 2 = 1 / 6 := bernoulli_values_zero_to_six.2.2.1
  have hb3 : bernoulli 3 = 0 := bernoulli_values_zero_to_six.2.2.2.1
  rw [sylvesterSum_eq_bernoulli_apostolBernoulli ha hb hcop one_ne_zero (one_pow a) 2]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
    Nat.sub_zero, Nat.sub_self, one_pow, apostolBernoulliNumber_one_right,
    bernoulli_zero, bernoulli_one, hb2, hb3, map_zero, map_one, map_div₀, map_neg, map_ofNat]
  norm_num
  ring

/-- Explicit enumeration of $\mathrm{NR}(4, 11)$ (Section 4, lines 396–399):
$$\mathrm{NR}(4, 11) = \{1, 2, 3, 5, 6, 7, 9, 10, 13, 14, 17, 18, 21, 25, 29\}.$$ -/
theorem nonrepresentableFinset_four_eleven :
    nonrepresentableFinset (by decide : Nat.Coprime 4 11) =
      {1, 2, 3, 5, 6, 7, 9, 10, 13, 14, 17, 18, 21, 25, 29} := by
  ext n
  rw [mem_nonrepresentableFinset_iff, mem_nonrepresentableSet_iff_not_exists]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hn
    have hlt : n < 30 := by
      by_contra hge
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · exact hn ⟨n / 4, 0, by omega⟩
      · exact hn ⟨(n - 33) / 4, 3, by omega⟩
      · exact hn ⟨(n - 22) / 4, 2, by omega⟩
      · exact hn ⟨(n - 11) / 4, 1, by omega⟩
    have hm0 : n % 4 ≠ 0 := fun h0 ↦ hn ⟨n / 4, 0, by omega⟩
    have hm3 : ¬ (11 ≤ n ∧ n % 4 = 3) := fun ⟨hle, h3⟩ ↦ hn ⟨(n - 11) / 4, 1, by omega⟩
    have hm2 : ¬ (22 ≤ n ∧ n % 4 = 2) := fun ⟨hle, h2⟩ ↦ hn ⟨(n - 22) / 4, 2, by omega⟩
    omega
  · intro hn ⟨x, y, hxy⟩
    omega

/-- Concrete evaluation at $(a, b) = (4, 11)$, $\lambda = -1$, $m = 1$ (lines 393–404):
$S_1^{(-1)}(4, 11) = 80$. -/
theorem sylvesterSum_four_eleven_neg_one_one :
    sylvesterSum (by decide : Nat.Coprime 4 11) (-1 : ℚ) 1 = 80 := by
  rw [sylvesterSum_neg_one_one_of_even_odd (K := ℚ) (by decide) (by decide)
    (by decide : Nat.Coprime 4 11) (by decide : Even 4) (by decide : Odd 11)]
  norm_num

/-- Concrete evaluation at $(a, b) = (4, 11)$, $\lambda = -1$, $m = 2$ (line 405):
$S_2^{(-1)}(4, 11) = 1870$. -/
theorem sylvesterSum_four_eleven_neg_one_two :
    sylvesterSum (by decide : Nat.Coprime 4 11) (-1 : ℚ) 2 = 1870 := by
  rw [sylvesterSum_neg_one_two_of_even_odd (K := ℚ) (by decide) (by decide)
    (by decide : Nat.Coprime 4 11) (by decide : Even 4) (by decide : Odd 11)]
  norm_num

/-- Concrete sanity check instantiating Theorem 2 (`sylvesterSum_eq_apostolBernoulli`) at
$(a, b, \lambda, m) = (2, 3, 2, 2)$ over $\mathbb{Q}$, verifying $S_2^{(2)}(2, 3) = 1$. -/
theorem sylvesterSum_two_three_two_apostolBernoulli_eq_one :
    sylvesterSum (by decide : Nat.Coprime 2 3) (2 : ℚ) 2 = 1 := by
  have h2 : (2 : ℚ) ≠ 1 := by norm_num
  have h4 : (2 : ℚ) ^ 2 ≠ 1 := by norm_num
  have h8 : (2 : ℚ) ^ 3 ≠ 1 := by norm_num
  rw [sylvesterSum_eq_apostolBernoulli (K := ℚ) (by decide) (by decide)
    (by decide : Nat.Coprime 2 3) (by norm_num) h4 h8 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul,
    apostolBernoulliNumber_zero_of_ne_one h4, apostolBernoulliNumber_zero_of_ne_one h8,
    apostolBernoulliNumber_one_of_ne_one_eq h4, apostolBernoulliNumber_one_of_ne_one_eq h8,
    apostolBernoulliNumber_two_of_ne_one h4, apostolBernoulliNumber_two_of_ne_one h8,
    apostolBernoulliNumber_three_of_ne_one h2, apostolBernoulliNumber_three_of_ne_one h4,
    apostolBernoulliNumber_three_of_ne_one h8, apostolBernoulliNumber_four_of_ne_one h4,
    apostolBernoulliNumber_four_of_ne_one h8]
  norm_num [Nat.choose]

/-- Concrete sanity check instantiating Theorem 3 (`sylvesterSum_eq_bernoulli_apostolBernoulli`) at
$(a, b, \lambda, m) = (2, 3, 1, 1)$ over $\mathbb{Q}$, verifying $S_1^{(1)}(2, 3) = 1$. -/
theorem sylvesterSum_two_three_one_bernoulli_apostolBernoulli_eq_one :
    sylvesterSum (by decide : Nat.Coprime 2 3) (1 : ℚ) 1 = 1 := by
  rw [sylvesterSum_eq_bernoulli_apostolBernoulli (K := ℚ) (by decide) (by decide)
    (by decide : Nat.Coprime 2 3) (by norm_num) (by norm_num) 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.reduceSub, Nat.reduceAdd, one_pow, apostolBernoulliNumber_one_right,
    bernoulli_values_zero_to_six, map_one, map_div₀, map_neg, map_ofNat]
  norm_num [Nat.choose]

end MainTheorems

end Papers.arxiv_2105_08274
