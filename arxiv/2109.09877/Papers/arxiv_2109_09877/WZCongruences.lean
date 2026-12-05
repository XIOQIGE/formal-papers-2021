module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Shuai Mao, Zhi-Wei Sun, "Proof of a
   conjectural supercongruence modulo $p^5$", arXiv:2109.09877,
   https://arxiv.org/abs/2109.09877. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09877.AlternatingLemmas
public import Papers.arxiv_2109_09877.WZPair

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wilf–Zeilberger Diagonal Congruence and Kernel Reduction Modulo $p^5$

This module formalizes the diagonal Wilf–Zeilberger congruence modulo $p^5$, the third-order
Pochhammer and half-binomial harmonic expansions modulo $p^3$, the modulo-$p^5$ kernel reduction
of $\sum_{k=1}^{(p-1)/2} G((p + 1)/2, k)$, and the $p = 5$ counterexample to the printed
exponent of $p$ on the Bernoulli term of Lemma 3.9 in Guo-Shuai Mao and Zhi-Wei Sun,
*Proof of a conjectural supercongruence modulo $p^5$* (`arXiv:2109.09877v1`), proved in Lean with
standard axioms:

1. **Diagonal WZ congruence modulo $p^5$ (`wzF_half_pred_diag_modEq`)**: combines the closed form
   `wzF_half_pred_diag` with Glaisher's congruence (`glaisher_choose_modEq`), Carlitz's
   congruence (`carlitz_central_choose_modEq`), and $(1 + p q_p(2))^{-3} \pmod{p^4}$ to evaluate
   $F((p - 1)/2, (p - 1)/2) \pmod{p^5}$ for primes $p > 3$.
2. **Pochhammer and half-binomial expansions modulo $p^3$ (`pochhammer_half_prime_ratio_eq_prod`,
   `prod_half_prime_ratio_modEq_cube`, `pochhammer_half_prime_ratio_modEq_cube`,
   `half_pred_choose_div_centralBinom_modEq_cube`)**: converts the Pochhammer quotient
   $(p/2 + 1)_k / (p/2 - k)_k$ into a ratio of prime-perturbed products and expands both it and
   $\binom{(p-1)/2}{k} (-4)^k / \binom{2k}{k}$ modulo $p^3$ in terms of $H_k$, $H_{2k}$,
   $H(2; k)$, and $H(2; 2k)$.
3. **Modulo-$p^5$ kernel reduction and prefactor simplification
   (`sum_wzG_half_succ_modEq_kernel_expansion`, `wzG_prefactor_mul_congr_modEq`,
   `wzG_prefactor_mul_modEq`)**: lifts the modulo-$p^3$ product expansion through the
   $p^2$-divisible central-binomial prefactor and $p$-integral rational kernels to reduce
   $\sum_{k=1}^{(p-1)/2} G((p+1)/2, k)$ modulo $p^5$, and simplifies the prefactor via Carlitz's
   congruence reduced modulo $p^3$.
4. **Counterexample at $p = 5$ to the printed Bernoulli exponent in Lemma 3.9
   (`not_sum_wzG_half_succ_modEq_printed_five`)**: verifies explicitly that the literal printed
   right-hand side with $p^3 B_{p-3}$ inside $(-1)^{(p-1)/2} p^2 (\cdots)$ fails modulo $5^5$.

## Main declarations

* `Papers.arxiv_2109_09877.wzF_half_pred_diag_modEq`
* `Papers.arxiv_2109_09877.pochhammer_half_prime_ratio_eq_prod`
* `Papers.arxiv_2109_09877.prod_half_prime_ratio_modEq_cube`
* `Papers.arxiv_2109_09877.pochhammer_half_prime_ratio_modEq_cube`
* `Papers.arxiv_2109_09877.half_pred_choose_div_centralBinom_modEq_cube`
* `Papers.arxiv_2109_09877.sum_wzG_half_succ_modEq_kernel_expansion`
* `Papers.arxiv_2109_09877.wzG_prefactor_mul_congr_modEq`
* `Papers.arxiv_2109_09877.wzG_prefactor_mul_modEq`
* `Papers.arxiv_2109_09877.not_sum_wzG_half_succ_modEq_printed_five`

## Source correspondence

* `main.tex`, Section 3, Lemma 3.1 (`\label{Fp12p12}`, lines
  268–284): `wzF_half_pred_diag_modEq`.
* `main.tex`, Section 3, proof of Lemma 3.9 (lines 510–519):
  `pochhammer_half_prime_ratio_eq_prod`, `prod_half_prime_ratio_modEq_cube`,
  `pochhammer_half_prime_ratio_modEq_cube`, `half_pred_choose_div_centralBinom_modEq_cube`.
* `main.tex`, Section 3, proof of Lemma 3.9 (lines 520–531):
  `sum_wzG_half_succ_modEq_kernel_expansion`, `wzG_prefactor_mul_congr_modEq`,
  `wzG_prefactor_mul_modEq`.
* `main.tex`, Section 3, Lemma 3.9 (`\label{G13}`, line 487):
  `not_sum_wzG_half_succ_modEq_printed_five`.

## Formalization Notes

* In `arXiv:2109.09877v1`, Section 3, Lemma 3.9 (`\label{G13}`, `main.tex` line 487), the
  printed right-hand side writes $(-1)^{(p-1)/2} p^2 (q_p(2) - p q_p(2)^2 + p^2 q_p(2)^3 +
  \frac{7}{8} p^3 B_{p-3})$ modulo $p^5$; here the last term carries an extra factor of $p$
  (matching $\frac{7}{8} p^2 B_{p-3}$ inside $p^2(\cdots)$, i.e. $\frac{7}{8} p^4 B_{p-3}$ overall,
  as obtained in line 530 and used in the proof of Theorem 1.1 on line 538). At $p = 5$,
  $\sum_{k=1}^2 G(3, k) = 2775 / 8192$ is not congruent modulo $5^5$ to the literal printed
  expression (`not_sum_wzG_half_succ_modEq_printed_five`).
-/

@[expose] public section

namespace Papers.arxiv_2109_09877

/-! ### Prime Integrality, Fermat Quotient, and Product Helpers -/

private lemma coprime_of_pos_lt_prime {p n : ℕ} (hp : p.Prime) (hn0 : 0 < n) (hnp : n < p) :
    n.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn0 hnp)).symm

private lemma coprime_two_three_pow {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (i j m : ℕ) :
    (2 ^ i * 3 ^ j).Coprime (p ^ m) := by
  have h2 : (2 : ℕ).Coprime p := coprime_of_pos_lt_prime hp (by decide) (by omega)
  have h3 : (3 : ℕ).Coprime p := coprime_of_pos_lt_prime hp (by decide) hp3
  exact ((h2.pow_left i).mul_left (h3.pow_left j)).pow_right m

private lemma isModIntegral_div_two_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (m : ℕ)
    (a : ℤ) (i j : ℕ) {q : ℚ}
    (hq : q = (a : ℚ) / ((2 ^ i * 3 ^ j : ℕ) : ℚ) := by norm_num) :
    Rat.IsModIntegral (p ^ m) q := by
  have hb0 : 2 ^ i * 3 ^ j ≠ 0 :=
    mul_ne_zero (pow_ne_zero i two_ne_zero) (pow_ne_zero j (by decide))
  exact ((Rat.isModIntegral_intCast (p ^ m) a).div_natCast hb0
    (coprime_two_three_pow hp hp3 i j m)).congr hq.symm

private lemma isModIntegral_frac_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a : ℤ) (i j : ℕ)
    {q : ℚ} (hq : q = (a : ℚ) / ((2 ^ i * 3 ^ j : ℕ) : ℚ) := by norm_num) :
    Rat.IsModIntegral p q := by
  simpa using isModIntegral_div_two_three hp hp3 1 a i j hq

private lemma two_pow_pred_eq_fermatQuotient {p : ℕ} (hp0 : p ≠ 0) :
    (2 : ℚ) ^ (p - 1) = 1 + (p : ℚ) * NumberTheory.fermatQuotientRat p 2 := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  rw [NumberTheory.fermatQuotientRat_def]
  push_cast
  field_simp [hpQ]
  ring

private lemma isModIntegral_fermatQuotientRat_two {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (M : ℕ) : Rat.IsModIntegral M (NumberTheory.fermatQuotientRat p 2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hZMod : ((2 : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (by
    intro h0
    have hDvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by omega) hDvd
    omega)
  have hFermat : (p : ℤ) ∣ (2 : ℤ) ^ (p - 1) - 1 := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    push_cast
    rw [hZMod, sub_self]
  obtain ⟨q, hq⟩ := hFermat
  have hEq : NumberTheory.fermatQuotientRat p 2 = (q : ℚ) := by
    rw [NumberTheory.fermatQuotientRat_def]
    have hQCast : (((2 : ℤ) : ℚ) ^ (p - 1) - 1) = (p : ℚ) * (q : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) hq
      push_cast at this ⊢
      exact this
    rw [hQCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  rw [hEq]
  exact Rat.isModIntegral_intCast M q

private lemma isModIntegral_bernoulli_sub_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.IsModIntegral p (bernoulli (p - 3)) :=
  isModIntegral_bernoulli_of_not_dvd hp (by omega)
    (Or.inr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))

private lemma ratPochhammer_add_one_eq_factorial_mul_prod (a : ℚ) (k : ℕ) :
    NumberTheory.ratPochhammer (a + 1) k =
      (k.factorial : ℚ) * ∏ j ∈ Finset.Icc 1 k, (1 + a / (j : ℚ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [NumberTheory.ratPochhammer_succ, ih, Nat.factorial_succ,
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 k)]
    push_cast
    field_simp
    ring

private lemma ratPochhammer_sub_natCast_eq_neg_one_pow_mul_factorial_mul_prod (a : ℚ) (k : ℕ) :
    NumberTheory.ratPochhammer (a - (k : ℚ)) k =
      (-1 : ℚ) ^ k * (k.factorial : ℚ) * ∏ j ∈ Finset.Icc 1 k, (1 - a / (j : ℚ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [NumberTheory.ratPochhammer_succ_left,
      show a - ((k + 1 : ℕ) : ℚ) + 1 = a - (k : ℚ) by push_cast; ring,
      ih, Nat.factorial_succ, pow_succ, Finset.prod_Icc_succ_top (Nat.le_add_left 1 k)]
    push_cast
    field_simp
    ring

/-! ### Lemma 3.1: Diagonal WZ Congruence Modulo $p^5$ -/

/-- Diagonal Wilf–Zeilberger congruence modulo $p^5$: for any prime $p > 3$,
$$F\left(\frac{p - 1}{2}, \frac{p - 1}{2}\right)
  \equiv (-1)^{(p - 1)/2} p \left(1 - p\, q_p(2) + p^2 q_p(2)^2 - p^3 q_p(2)^3
    - \frac{7}{12} p^3 B_{p - 3}\right) \pmod{p^5}.$$ -/
theorem wzF_half_pred_diag_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 5)
      (wzF ((p - 1) / 2) ((p - 1) / 2))
      ((-1 : ℚ) ^ ((p - 1) / 2) * (p : ℚ) *
        (1 - (p : ℚ) * NumberTheory.fermatQuotientRat p 2 +
          (p : ℚ) ^ 2 * NumberTheory.fermatQuotientRat p 2 ^ 2 -
          (p : ℚ) ^ 3 * NumberTheory.fermatQuotientRat p 2 ^ 3 -
          (7 / 12 : ℚ) * (p : ℚ) ^ 3 * bernoulli (p - 3))) := by
  have hOdd : Odd p := hp.odd_of_ne_two (by omega)
  set n : ℕ := (p - 1) / 2
  set q : ℚ := NumberTheory.fermatQuotientRat p 2
  set B : ℚ := bernoulli (p - 3)
  have hqIntP : Rat.IsModIntegral p q := isModIntegral_fermatQuotientRat_two hp (by omega) p
  have hBIntP : Rat.IsModIntegral p B := isModIntegral_bernoulli_sub_three hp hp3
  have hpIntP : Rat.IsModIntegral p (p : ℚ) := Rat.isModIntegral_natCast p p
  have hqInt4 : Rat.IsModIntegral (p ^ 4) q := hqIntP.pow_right 4
  have hBInt4 : Rat.IsModIntegral (p ^ 4) B := hBIntP.pow_right 4
  have hpInt4 : Rat.IsModIntegral (p ^ 4) (p : ℚ) := hpIntP.pow_right 4
  have hNeg1Int4 : Rat.IsModIntegral (p ^ 4) ((-1 : ℚ) ^ n) :=
    (Rat.isModIntegral_one (p ^ 4)).neg.pow n
  have h2Pow3 : (2 : ℚ) ^ (3 * p - 3) = (1 + (p : ℚ) * q) ^ 3 := by
    rw [show 3 * p - 3 = (p - 1) * 3 by omega, pow_mul,
      two_pow_pred_eq_fermatQuotient hp.ne_zero]
  have h4Pow : (4 : ℚ) ^ (p - 1) = (1 + (p : ℚ) * q) ^ 2 := by
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul,
      two_pow_pred_eq_fermatQuotient hp.ne_zero]
  set R3 : ℚ :=
    1 - 3 * (p : ℚ) * q + 6 * (p : ℚ) ^ 2 * q ^ 2 - 10 * (p : ℚ) ^ 3 * q ^ 3
  have hInv2Int : Rat.IsModIntegral (p ^ 4) (((2 : ℚ) ^ (3 * p - 3))⁻¹) :=
    (isModIntegral_div_two_three hp hp3 4 1 (3 * p - 3) 0
      (by push_cast; rw [mul_one, one_div])).congr rfl
  have hInv2Mod : Rat.QModEq (p ^ 4) (((2 : ℚ) ^ (3 * p - 3))⁻¹) R3 := by
    set remInv : ℚ := -15 * q ^ 4 - 24 * (p : ℚ) * q ^ 5 - 10 * (p : ℚ) ^ 2 * q ^ 6
    have hRemInvInt : Rat.IsModIntegral p remInv :=
      (((Rat.isModIntegral_intCast p (-15)).mul (hqIntP.pow 4)).sub
        (((Rat.isModIntegral_natCast p 24).mul hpIntP).mul (hqIntP.pow 5))).sub
        (((Rat.isModIntegral_natCast p 10).mul (hpIntP.pow 2)).mul (hqIntP.pow 6))
    have hProdEq : (2 : ℚ) ^ (3 * p - 3) * R3 = 1 + (p : ℚ) ^ 4 * remInv := by
      rw [h2Pow3]
      dsimp only [R3, remInv]
      ring
    have hProd1 : Rat.QModEq (p ^ 4) ((2 : ℚ) ^ (3 * p - 3) * R3) 1 :=
      ((Rat.QModEq.refl (p ^ 4) 1).add
        (Rat.qModEq_mul_prime_pow_zero hRemInvInt (le_refl 4))).congr hProdEq.symm (add_zero 1)
    have h2Ne : (2 : ℚ) ^ (3 * p - 3) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact ((hProd1.mul_left hInv2Int).congr
      (by rw [← mul_assoc, inv_mul_cancel₀ h2Ne, one_mul]) (mul_one _)).symm
  have hGlaisher : Rat.QModEq (p ^ 4) (((2 * p - 1).choose (p - 1) : ℕ) : ℚ)
      (1 - (2 / 3 : ℚ) * (p : ℚ) ^ 3 * B) :=
    glaisher_choose_modEq hp hp3
  have hCarlitz : Rat.QModEq (p ^ 4) (((p - 1).choose n : ℕ) : ℚ)
      ((-1 : ℚ) ^ n * ((1 + (p : ℚ) * q) ^ 2 + ((p : ℚ) ^ 3 / 12) * B)) := by
    have hNegSq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
      rw [← pow_add, show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow]
    exact ((carlitz_central_choose_modEq hp hOdd).mul_left hNeg1Int4).congr
      (by rw [← mul_assoc, hNegSq, one_mul]) (by rw [h4Pow])
  have hGlInt : Rat.IsModIntegral (p ^ 4) ((((2 * p - 1).choose (p - 1) : ℕ) : ℚ)) :=
    Rat.isModIntegral_natCast (p ^ 4) _
  have hCaRInt : Rat.IsModIntegral (p ^ 4)
      ((-1 : ℚ) ^ n * ((1 + (p : ℚ) * q) ^ 2 + ((p : ℚ) ^ 3 / 12) * B)) :=
    hNeg1Int4.mul ((((Rat.isModIntegral_one (p ^ 4)).add (hpInt4.mul hqInt4)).pow 2).add
      ((((hpInt4.pow 3).mul (isModIntegral_div_two_three hp hp3 4 1 2 1
        (q := 1 / 12))).mul hBInt4).congr (by ring)))
  have hR3Int : Rat.IsModIntegral (p ^ 4) R3 :=
    (((Rat.isModIntegral_one (p ^ 4)).sub
      (((Rat.isModIntegral_natCast (p ^ 4) 3).mul hpInt4).mul hqInt4)).add
      (((Rat.isModIntegral_natCast (p ^ 4) 6).mul (hpInt4.pow 2)).mul (hqInt4.pow 2))).sub
      (((Rat.isModIntegral_natCast (p ^ 4) 10).mul (hpInt4.pow 3)).mul (hqInt4.pow 3))
  have hProd3 : Rat.QModEq (p ^ 4)
      ((((2 * p - 1).choose (p - 1) : ℕ) : ℚ) * (((p - 1).choose n : ℕ) : ℚ) *
        ((2 : ℚ) ^ (3 * p - 3))⁻¹)
      ((-1 : ℚ) ^ n * ((1 - (2 / 3 : ℚ) * (p : ℚ) ^ 3 * B) *
        ((1 + (p : ℚ) * q) ^ 2 + ((p : ℚ) ^ 3 / 12) * B) * R3)) := by
    have h12 := Rat.QModEq.mul hGlInt hCaRInt hGlaisher hCarlitz
    have h12Int : Rat.IsModIntegral (p ^ 4)
        ((((2 * p - 1).choose (p - 1) : ℕ) : ℚ) * (((p - 1).choose n : ℕ) : ℚ)) :=
      hGlInt.mul (Rat.isModIntegral_natCast (p ^ 4) _)
    exact (Rat.QModEq.mul h12Int hR3Int h12 hInv2Mod).congr rfl (by ring)
  set A1 : ℚ := 1 + 2 * (p : ℚ) * q + (p : ℚ) ^ 2 * q ^ 2 - (7 / 12 : ℚ) * (p : ℚ) ^ 3 * B
  set T : ℚ := 1 - (p : ℚ) * q + (p : ℚ) ^ 2 * q ^ 2 - (p : ℚ) ^ 3 * q ^ 3 -
    (7 / 12 : ℚ) * (p : ℚ) ^ 3 * B
  set rem1 : ℚ := -(4 / 3 : ℚ) * q * B - (2 / 3 : ℚ) * (p : ℚ) * q ^ 2 * B -
    (1 / 18 : ℚ) * (p : ℚ) ^ 2 * B ^ 2
  set rem2 : ℚ := -14 * q ^ 4 - 10 * (p : ℚ) * q ^ 5 +
    (7 / 12 : ℚ) * B * (3 * q - 6 * (p : ℚ) * q ^ 2 + 10 * (p : ℚ) ^ 2 * q ^ 3)
  have hRem1Int : Rat.IsModIntegral p rem1 :=
    ((((isModIntegral_frac_p hp hp3 (-4) 0 1).mul hqIntP).mul hBIntP).sub
      ((((isModIntegral_frac_p hp hp3 2 0 1).mul hpIntP).mul (hqIntP.pow 2)).mul hBIntP)).sub
      (((isModIntegral_frac_p hp hp3 1 1 2).mul (hpIntP.pow 2)).mul (hBIntP.pow 2))
  have hRem2Int : Rat.IsModIntegral p rem2 :=
    ((((Rat.isModIntegral_intCast p (-14)).mul (hqIntP.pow 4)).sub
      (((Rat.isModIntegral_natCast p 10).mul hpIntP).mul (hqIntP.pow 5))).add
      (((isModIntegral_frac_p hp hp3 7 2 1).mul hBIntP).mul
        ((((Rat.isModIntegral_natCast p 3).mul hqIntP).sub
          (((Rat.isModIntegral_natCast p 6).mul hpIntP).mul (hqIntP.pow 2))).add
          (((Rat.isModIntegral_natCast p 10).mul (hpIntP.pow 2)).mul (hqIntP.pow 3)))))
  have hPoly1 : (1 - (2 / 3 : ℚ) * (p : ℚ) ^ 3 * B) *
      ((1 + (p : ℚ) * q) ^ 2 + ((p : ℚ) ^ 3 / 12) * B) = A1 + (p : ℚ) ^ 4 * rem1 := by
    dsimp only [A1, rem1]
    ring
  have hPoly2 : A1 * R3 = T + (p : ℚ) ^ 4 * rem2 := by
    dsimp only [A1, R3, T, rem2]
    ring
  have hStep1 : Rat.QModEq (p ^ 4)
      ((1 - (2 / 3 : ℚ) * (p : ℚ) ^ 3 * B) *
        ((1 + (p : ℚ) * q) ^ 2 + ((p : ℚ) ^ 3 / 12) * B)) A1 :=
    ((Rat.QModEq.refl (p ^ 4) A1).add
      (Rat.qModEq_mul_prime_pow_zero hRem1Int (le_refl 4))).congr
      (by rw [hPoly1]) (add_zero A1)
  have hStep2 : Rat.QModEq (p ^ 4) (A1 * R3) T :=
    ((Rat.QModEq.refl (p ^ 4) T).add
      (Rat.qModEq_mul_prime_pow_zero hRem2Int (le_refl 4))).congr
      (by rw [hPoly2]) (add_zero T)
  have hAll4 : Rat.QModEq (p ^ 4)
      ((((2 * p - 1).choose (p - 1) : ℕ) : ℚ) * (((p - 1).choose n : ℕ) : ℚ) *
        ((2 : ℚ) ^ (3 * p - 3))⁻¹)
      ((-1 : ℚ) ^ n * T) :=
    hProd3.trans (((hStep1.mul_right hR3Int).trans hStep2).mul_left hNeg1Int4)
  have hLift := hAll4.mul_prime_pow_modulus (p := p) (k := 1) (m := 4) (by omega)
  rw [show 1 + 4 = 5 by rfl, pow_one] at hLift
  exact hLift.congr
    (by rw [wzF_half_pred_diag hOdd (by omega)]; dsimp only [n]; ring)
    (by dsimp only [n, T, q, B]; ring)

/-! ### Pochhammer Ratio and Half-Binomial Expansions Modulo $p^3$ -/

/-- Exact product rewriting of the Pochhammer quotient $(p/2 + 1)_k / (p/2 - k)_k$ for any odd
integer $p$ and $k \in \mathbb{N}$:
$$\frac{(p/2 + 1)_k}{(p/2 - k)_k}
  = (-1)^k \frac{\prod_{j=1}^k \bigl(1 + \frac{p}{2j}\bigr)}
                 {\prod_{j=1}^k \bigl(1 - \frac{p}{2j}\bigr)}.$$ -/
theorem pochhammer_half_prime_ratio_eq_prod {p : ℕ} (hOdd : Odd p) (k : ℕ) :
    NumberTheory.ratPochhammer ((p : ℚ) / 2 + 1) k /
      NumberTheory.ratPochhammer ((p : ℚ) / 2 - (k : ℚ)) k =
      (-1 : ℚ) ^ k * (∏ j ∈ Finset.Icc 1 k, (1 + (p : ℚ) / (2 * (j : ℚ)))) /
        (∏ j ∈ Finset.Icc 1 k, (1 - (p : ℚ) / (2 * (j : ℚ)))) := by
  rw [ratPochhammer_add_one_eq_factorial_mul_prod ((p : ℚ) / 2) k,
    ratPochhammer_sub_natCast_eq_neg_one_pow_mul_factorial_mul_prod ((p : ℚ) / 2) k]
  have hProdTop : (∏ j ∈ Finset.Icc 1 k, (1 + ((p : ℚ) / 2) / (j : ℚ))) =
      ∏ j ∈ Finset.Icc 1 k, (1 + (p : ℚ) / (2 * (j : ℚ))) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  have hProdBot : (∏ j ∈ Finset.Icc 1 k, (1 - ((p : ℚ) / 2) / (j : ℚ))) =
      ∏ j ∈ Finset.Icc 1 k, (1 - (p : ℚ) / (2 * (j : ℚ))) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hProdTop, hProdBot]
  set P : ℚ := ∏ j ∈ Finset.Icc 1 k, (1 + (p : ℚ) / (2 * (j : ℚ)))
  set Q : ℚ := ∏ j ∈ Finset.Icc 1 k, (1 - (p : ℚ) / (2 * (j : ℚ)))
  have hBotNe : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hj1 : (1 : ℚ) ≤ (j : ℚ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
    intro h0
    have hEqQ : (p : ℚ) = 2 * (j : ℚ) := by
      have hDiv1 : (p : ℚ) / (2 * (j : ℚ)) = 1 := (sub_eq_zero.mp h0).symm
      exact (div_eq_one_iff_eq (by positivity)).mp hDiv1
    have hEqN : p = 2 * j := by exact_mod_cast hEqQ
    obtain ⟨m, hm⟩ := hOdd
    omega
  have hFacNe : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hNeg1Sq : ((-1 : ℚ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  change (k.factorial : ℚ) * P / ((-1 : ℚ) ^ k * (k.factorial : ℚ) * Q) = (-1 : ℚ) ^ k * P / Q
  field_simp [hBotNe, hFacNe]
  rw [hNeg1Sq, mul_one]

/-- Third-order modulo-$p^3$ expansion of the half-prime product ratio for prime $p > 3$ and
$k \le (p - 1)/2$:
$$\frac{\prod_{j=1}^k \bigl(1 + \frac{p}{2j}\bigr)}
       {\prod_{j=1}^k \bigl(1 - \frac{p}{2j}\bigr)}
  \equiv 1 + p H_k + \frac{p^2}{2} H_k^2 \pmod{p^3}.$$ -/
theorem prod_half_prime_ratio_modEq_cube {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hkm : k ≤ (p - 1) / 2) :
    Rat.QModEq (p ^ 3)
      ((∏ j ∈ Finset.Icc 1 k, (1 + (p : ℚ) / (2 * (j : ℚ)))) /
        (∏ j ∈ Finset.Icc 1 k, (1 - (p : ℚ) / (2 * (j : ℚ)))))
      (1 + (p : ℚ) * harmonic k + (1 / 2 : ℚ) * (p : ℚ) ^ 2 * harmonic k ^ 2) := by
  have hkLt : k < p := by have := hp.pos; omega
  set P : ℚ := ∏ j ∈ Finset.Icc 1 k, (1 + (p : ℚ) / (2 * (j : ℚ)))
  set Q : ℚ := ∏ j ∈ Finset.Icc 1 k, (1 - (p : ℚ) / (2 * (j : ℚ)))
  set H : ℚ := harmonic k
  set H11 : ℚ := altHarmonicSum [1, 1] k
  set R : ℚ := 1 + (p : ℚ) * H + (1 / 2 : ℚ) * (p : ℚ) ^ 2 * H ^ 2
  have hHalfIntP : Rat.IsModIntegral p (1 / 2 : ℚ) := isModIntegral_frac_p hp hp3 1 1 0
  have hNegHalfIntP : Rat.IsModIntegral p (-(1 / 2 : ℚ)) := hHalfIntP.neg
  have hPMod : Rat.QModEq (p ^ 3) P
      (1 + (1 / 2 : ℚ) * (p : ℚ) * H + (1 / 4 : ℚ) * (p : ℚ) ^ 2 * H11) := by
    have h := qModEq_prod_one_add_mul_prime_pow_three hp hkLt (1 / 2) hHalfIntP
    exact h.congr (Finset.prod_congr rfl fun j _ ↦ by ring)
      (by dsimp only [H, H11]; rw [altHarmonicSum_one_eq_harmonic]; ring)
  have hQMod : Rat.QModEq (p ^ 3) Q
      (1 - (1 / 2 : ℚ) * (p : ℚ) * H + (1 / 4 : ℚ) * (p : ℚ) ^ 2 * H11) := by
    have h := qModEq_prod_one_add_mul_prime_pow_three hp hkLt (-(1 / 2)) hNegHalfIntP
    exact h.congr (Finset.prod_congr rfl fun j _ ↦ by ring)
      (by dsimp only [H, H11]; rw [altHarmonicSum_one_eq_harmonic]; ring)
  have hQNe : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have hjQ : (2 : ℚ) * (j : ℚ) ≠ 0 := by positivity
    intro h0
    have hEqQ : (p : ℚ) = 2 * (j : ℚ) :=
      (div_eq_one_iff_eq hjQ).mp ((sub_eq_zero.mp h0).symm)
    have hEqN : p = 2 * j := by exact_mod_cast hEqQ
    omega
  have hQInvInt : Rat.IsModIntegral (p ^ 3) (Q⁻¹) := by
    dsimp only [Q]
    rw [← Finset.prod_inv_distrib]
    refine Rat.isModIntegral_prod _ _ fun j hj ↦ ?_
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have h2jLt : 2 * j < p := by omega
    have hCop : (p - 2 * j).Coprime (p ^ 3) :=
      (coprime_of_pos_lt_prime hp (by omega) (by omega)).pow_right 3
    have hEqInv : (1 - (p : ℚ) / (2 * (j : ℚ)))⁻¹ =
        ((-((2 * j : ℕ) : ℤ) : ℚ)) / ((p - 2 * j : ℕ) : ℚ) := by
      have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp2jQ : ((p - 2 * j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hSub : ((p - 2 * j : ℕ) : ℚ) = (p : ℚ) - 2 * (j : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hDenNe : (p : ℚ) - 2 * (j : ℚ) ≠ 0 := by rw [← hSub]; exact hp2jQ
      refine inv_eq_of_mul_eq_one_right ?_
      rw [hSub]
      push_cast
      field_simp [hjQ, hDenNe]
      ring
    exact ((Rat.isModIntegral_intCast (p ^ 3) (-((2 * j : ℕ) : ℤ))).div_natCast
      (by omega) hCop).congr hEqInv.symm
  have hHIntP : Rat.IsModIntegral p H := NumberTheory.isModIntegral_harmonic_of_lt hp hkLt
  have hH11IntP : Rat.IsModIntegral p H11 := isModIntegral_altHarmonicSum_of_lt hp hkLt [1, 1]
  have hRInt : Rat.IsModIntegral (p ^ 3) R :=
    (((Rat.isModIntegral_one (p ^ 3)).add
      ((Rat.isModIntegral_natCast (p ^ 3) p).mul (hHIntP.pow_right 3))).add
      (((isModIntegral_div_two_three hp hp3 3 1 1 0).mul
        ((Rat.isModIntegral_natCast (p ^ 3) p).pow 2)).mul ((hHIntP.pow 2).pow_right 3)))
  set rem : ℚ := -(1 / 4 : ℚ) * H ^ 3 + (1 / 4 : ℚ) * H * H11 +
    (1 / 8 : ℚ) * (p : ℚ) * H ^ 2 * H11
  have hRemInt : Rat.IsModIntegral p rem :=
    (((isModIntegral_frac_p hp hp3 (-1) 2 0).mul (hHIntP.pow 3)).add
      (((isModIntegral_frac_p hp hp3 1 2 0).mul hHIntP).mul hH11IntP)).add
      ((((isModIntegral_frac_p hp hp3 1 3 0).mul (Rat.isModIntegral_natCast p p)).mul
        (hHIntP.pow 2)).mul hH11IntP)
  have hPoly : (1 - (1 / 2 : ℚ) * (p : ℚ) * H + (1 / 4 : ℚ) * (p : ℚ) ^ 2 * H11) * R =
      (1 + (1 / 2 : ℚ) * (p : ℚ) * H + (1 / 4 : ℚ) * (p : ℚ) ^ 2 * H11) +
        (p : ℚ) ^ 3 * rem := by
    dsimp only [R, rem]
    ring
  have hQRMod : Rat.QModEq (p ^ 3) (Q * R) P := by
    refine ((hQMod.mul_right hRInt).trans ?_).trans hPMod.symm
    exact ((Rat.QModEq.refl (p ^ 3)
      (1 + (1 / 2 : ℚ) * (p : ℚ) * H + (1 / 4 : ℚ) * (p : ℚ) ^ 2 * H11)).add
      (Rat.qModEq_mul_prime_pow_zero hRemInt (le_refl 3))).congr
      (by rw [hPoly]) (add_zero _)
  exact ((hQRMod.mul_left hQInvInt).congr
    (by rw [← mul_assoc, inv_mul_cancel₀ hQNe, one_mul])
    (by rw [div_eq_mul_inv, mul_comm])).symm

/-- Third-order modulo-$p^3$ expansion of the Pochhammer quotient $(p/2 + 1)_k / (p/2 - k)_k$
for any prime $p > 3$ and $1 \le k \le (p - 1)/2$:
$$\frac{(p/2 + 1)_k}{(p/2 - k)_k}
  \equiv (-1)^k \left(1 + p H_k + \frac{p^2}{2} H_k^2\right) \pmod{p^3}.$$ -/
theorem pochhammer_half_prime_ratio_modEq_cube {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hk1 : 1 ≤ k) (hkm : k ≤ (p - 1) / 2) :
    Rat.QModEq (p ^ 3)
      (NumberTheory.ratPochhammer ((p : ℚ) / 2 + 1) k /
        NumberTheory.ratPochhammer ((p : ℚ) / 2 - (k : ℚ)) k)
      ((-1 : ℚ) ^ k * (1 + (p : ℚ) * harmonic k + (1 / 2 : ℚ) * (p : ℚ) ^ 2 * harmonic k ^ 2)) := by
  have hOdd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [pochhammer_half_prime_ratio_eq_prod hOdd (m + 1)]
  have hNeg1Int : Rat.IsModIntegral (p ^ 3) ((-1 : ℚ) ^ (m + 1)) :=
    (Rat.isModIntegral_one (p ^ 3)).neg.pow (m + 1)
  exact ((prod_half_prime_ratio_modEq_cube hp hp3 hkm).mul_left hNeg1Int).congr
    (by ring) rfl

/-- Third-order modulo-$p^3$ expansion of the half-binomial ratio
$\binom{(p-1)/2}{k} (-4)^k / \binom{2k}{k}$ for any prime $p > 3$ and $k \le (p - 1)/2$:
$$\frac{\binom{(p-1)/2}{k} (-4)^k}{\binom{2k}{k}}
  \equiv 1 - p \left(H_{2k} - \frac{1}{2} H_k\right)
    + \frac{p^2}{2} \left(\left(H_{2k} - \frac{1}{2} H_k\right)^2
      - H(2; 2k) + \frac{1}{4} H(2; k)\right) \pmod{p^3}.$$ -/
theorem half_pred_choose_div_centralBinom_modEq_cube {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hkm : k ≤ (p - 1) / 2) :
    Rat.QModEq (p ^ 3)
      (((((p - 1) / 2).choose k : ℕ) : ℚ) * (-4 : ℚ) ^ k / (((2 * k).choose k : ℕ) : ℚ))
      (1 - (p : ℚ) * (harmonic (2 * k) - (1 / 2 : ℚ) * harmonic k) +
        ((p : ℚ) ^ 2 / 2) *
          ((harmonic (2 * k) - (1 / 2 : ℚ) * harmonic k) ^ 2 -
            altHarmonicSum [2] (2 * k) + (1 / 4 : ℚ) * altHarmonicSum [2] k)) := by
  have hOdd : Odd p := hp.odd_of_ne_two (by omega)
  rw [half_pred_choose_mul_neg_four_pow_div_centralBinom hOdd (by omega) hkm]
  have hProdRewrite :
      (∏ j ∈ Finset.Icc 1 k, (1 - (p : ℚ) / (2 * (j : ℚ) - 1))) =
        ∏ j ∈ Finset.Icc 1 k, (1 + (p : ℚ) * (-((2 * (j : ℚ) - 1)⁻¹))) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hProdRewrite]
  have haInt : ∀ j ∈ Finset.Icc 1 k, Rat.IsModIntegral p (-((2 * (j : ℚ) - 1)⁻¹)) := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have h2j1Lt : 2 * j - 1 < p := by omega
    have hCop : (2 * j - 1).Coprime p := coprime_of_pos_lt_prime hp (by omega) h2j1Lt
    have hEq : -((2 * (j : ℚ) - 1)⁻¹) = (-1 : ℚ) / ((2 * j - 1 : ℕ) : ℚ) := by
      have hSub : ((2 * j - 1 : ℕ) : ℚ) = 2 * (j : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hSub, neg_div, one_div]
    exact ((Rat.isModIntegral_one p).neg.div_natCast (by omega) hCop).congr hEq.symm
  have h2Cop : (2 : ℕ).Coprime p := coprime_of_pos_lt_prime hp (by decide) (by omega)
  have hCube := Rat.qModEq_prod_one_add_mul_prime_cube h2Cop (Finset.Icc 1 k) _ haInt
  have hSum1 : (∑ j ∈ Finset.Icc 1 k, -((2 * (j : ℚ) - 1)⁻¹)) =
      -(harmonic (2 * k) - (1 / 2 : ℚ) * harmonic k) := by
    rw [Finset.sum_neg_distrib, ← sum_inv_two_mul_sub_one k]
    simp only [one_div]
  have hSum2 : (∑ j ∈ Finset.Icc 1 k, (-((2 * (j : ℚ) - 1)⁻¹)) ^ 2) =
      altHarmonicSum [2] (2 * k) - (1 / 4 : ℚ) * altHarmonicSum [2] k := by
    rw [← sum_inv_two_mul_sub_one_sq k]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [neg_sq, inv_pow, one_div]
  rw [hSum1, hSum2] at hCube
  exact hCube.congr rfl (by ring)

/-! ### Modulo-$p^5$ Kernel Expansion and Central-Binomial Prefactor Simplification -/

/-- Modulo-$p^5$ kernel expansion of $\sum_{k=1}^{(p-1)/2} G((p+1)/2, k)$ for any prime
$p > 3$:
$$\sum_{k=1}^{(p-1)/2} G\!\left(\frac{p+1}{2}, k\right)
  \equiv \frac{(p+1)^2 \binom{p+1}{(p+1)/2}^2 \binom{p-1}{(p-1)/2}}{2^{4p-1}}
    \sum_{k=1}^{(p-1)/2} \frac{p/2 - k}{(p + 1 - 2k)(p + 2k)} \Bigl(\cdots\Bigr) \pmod{p^5}.$$ -/
theorem sum_wzG_half_succ_modEq_kernel_expansion {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 5)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), wzG ((p + 1) / 2) k)
      ((((p + 1 : ℕ) : ℚ) ^ 2 * (((p + 1).choose ((p + 1) / 2) : ℕ) : ℚ) ^ 2 *
          (((p - 1).choose ((p - 1) / 2) : ℕ) : ℚ) / (2 : ℚ) ^ (4 * p - 1)) *
        ∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
          (((p : ℚ) / 2 - (k : ℚ)) / (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ))) *
            (1 + (3 * (p : ℚ) / 2) * harmonic k - (p : ℚ) * harmonic (2 * k) +
              (9 * (p : ℚ) ^ 2 / 8) * harmonic k ^ 2 -
              (3 * (p : ℚ) ^ 2 / 2) * harmonic k * harmonic (2 * k) +
              ((p : ℚ) ^ 2 / 2) * harmonic (2 * k) ^ 2 -
              ((p : ℚ) ^ 2 / 2) * (altHarmonicSum [2] (2 * k) - altHarmonicSum [2] k / 4))) := by
  have hOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hp3Le : 3 ≤ p := by omega
  set Pref0 : ℚ :=
    (2 * (((p - 1).choose ((p - 1) / 2) : ℕ) : ℚ) ^ 3) / (2 : ℚ) ^ (4 * p - 4)
  have hPref0Int : Rat.IsModIntegral (p ^ 3) Pref0 :=
    ((Rat.isModIntegral_natCast (p ^ 3) 2).mul
      ((Rat.isModIntegral_natCast (p ^ 3) ((p - 1).choose ((p - 1) / 2))).pow 3)).mul
      (isModIntegral_div_two_three hp hp3 3 1 (4 * p - 4) 0
        (by push_cast; rw [mul_one, one_div])) |>.congr (by dsimp only [Pref0]; ring)
  let Kern : ℕ → ℚ := fun k ↦
    ((p : ℚ) / 2 - (k : ℚ)) / (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ))
  let R1 : ℕ → ℚ := fun k ↦
    (∏ j ∈ Finset.Icc 1 k, (1 + (p : ℚ) / (2 * (j : ℚ)))) /
      (∏ j ∈ Finset.Icc 1 k, (1 - (p : ℚ) / (2 * (j : ℚ))))
  let R2 : ℕ → ℚ := fun k ↦
    ((((p - 1) / 2).choose k : ℕ) : ℚ) * (-4 : ℚ) ^ k / (((2 * k).choose k : ℕ) : ℚ)
  let Tk : ℕ → ℚ := fun k ↦
    1 + (3 * (p : ℚ) / 2) * harmonic k - (p : ℚ) * harmonic (2 * k) +
      (9 * (p : ℚ) ^ 2 / 8) * harmonic k ^ 2 -
      (3 * (p : ℚ) ^ 2 / 2) * harmonic k * harmonic (2 * k) +
      ((p : ℚ) ^ 2 / 2) * harmonic (2 * k) ^ 2 -
      ((p : ℚ) ^ 2 / 2) * (altHarmonicSum [2] (2 * k) - altHarmonicSum [2] k / 4)
  have hTermMod : ∀ k ∈ Finset.Icc 1 ((p - 1) / 2),
      Rat.QModEq (p ^ 3) (Kern k * (R1 k * R2 k)) (Kern k * Tk k) := by
    intro k hk
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    have hkLt : k < p := by omega
    have h2kLt : 2 * k < p := by omega
    have hKernInt : Rat.IsModIntegral (p ^ 3) (Kern k) := by
      have hCopSub : (p + 1 - 2 * k).Coprime p :=
        coprime_of_pos_lt_prime hp (by omega) (by omega)
      have hNotDvdAdd : ¬ p ∣ (p + 2 * k) := by
        intro hd
        rcases hp.dvd_mul.mp ((Nat.dvd_add_right (dvd_refl p)).mp hd) with h2 | hkDvd
        · have := Nat.le_of_dvd (by decide) h2; omega
        · exact Nat.not_dvd_of_pos_of_lt hk1 hkLt hkDvd
      have hCopAdd : (p + 2 * k).Coprime p := (hp.coprime_iff_not_dvd.mpr hNotDvdAdd).symm
      have hCopDen : (2 * (p + 1 - 2 * k) * (p + 2 * k)).Coprime (p ^ 3) :=
        (((coprime_of_pos_lt_prime hp (by decide) (by omega)).mul_left hCopSub).mul_left
          hCopAdd).pow_right 3
      have hDenNe : 2 * (p + 1 - 2 * k) * (p + 2 * k) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (by omega)) (by omega)
      have hEqK : Kern k = (((p : ℤ) - 2 * (k : ℤ) : ℤ) : ℚ) /
          ((2 * (p + 1 - 2 * k) * (p + 2 * k) : ℕ) : ℚ) := by
        have h1 : ((p + 1 - 2 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2 : ((p + 2 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [Kern]
        push_cast
        field_simp [h1, h2]
      exact ((Rat.isModIntegral_intCast (p ^ 3) ((p : ℤ) - 2 * (k : ℤ))).div_natCast
        hDenNe hCopDen).congr hEqK.symm
    have hR1Mod := prod_half_prime_ratio_modEq_cube hp hp3 hkm
    have hR2Mod := half_pred_choose_div_centralBinom_modEq_cube hp hp3 hkm
    set h1 : ℚ := harmonic k
    set h2 : ℚ := harmonic (2 * k)
    set q1 : ℚ := altHarmonicSum [2] k
    set q2 : ℚ := altHarmonicSum [2] (2 * k)
    have hh1P : Rat.IsModIntegral p h1 := NumberTheory.isModIntegral_harmonic_of_lt hp hkLt
    have hh2P : Rat.IsModIntegral p h2 := NumberTheory.isModIntegral_harmonic_of_lt hp h2kLt
    have hq1P : Rat.IsModIntegral p q1 := isModIntegral_altHarmonicSum_of_lt hp hkLt [2]
    have hq2P : Rat.IsModIntegral p q2 := isModIntegral_altHarmonicSum_of_lt hp h2kLt [2]
    have hpP : Rat.IsModIntegral p (p : ℚ) := Rat.isModIntegral_natCast p p
    set P1 : ℚ := 1 + (p : ℚ) * h1 + (1 / 2 : ℚ) * (p : ℚ) ^ 2 * h1 ^ 2
    set u : ℚ := h1
    set v : ℚ := h2 - (1 / 2 : ℚ) * h1
    set w : ℚ := (1 / 2 : ℚ) * (v ^ 2 - q2 + (1 / 4 : ℚ) * q1)
    set P2 : ℚ := 1 - (p : ℚ) * v + (p : ℚ) ^ 2 * w
    have hP2Eq : P2 = 1 - (p : ℚ) * (h2 - (1 / 2 : ℚ) * h1) +
        ((p : ℚ) ^ 2 / 2) * ((h2 - (1 / 2 : ℚ) * h1) ^ 2 - q2 + (1 / 4 : ℚ) * q1) := by
      dsimp only [P2, w, v]
      ring
    have huP : Rat.IsModIntegral p u := hh1P
    have hvP : Rat.IsModIntegral p v :=
      hh2P.sub ((isModIntegral_frac_p hp hp3 1 1 0).mul hh1P)
    have hwP : Rat.IsModIntegral p w :=
      (isModIntegral_frac_p hp hp3 1 1 0).mul
        (((hvP.pow 2).sub hq2P).add ((isModIntegral_frac_p hp hp3 1 2 0).mul hq1P))
    have hP2Int3 : Rat.IsModIntegral (p ^ 3) P2 :=
      (((Rat.isModIntegral_one p).sub (hpP.mul hvP)).add ((hpP.pow 2).mul hwP)).pow_right 3
    have hP1Int3 : Rat.IsModIntegral (p ^ 3) P1 :=
      (((Rat.isModIntegral_one p).add (hpP.mul hh1P)).add
        (((isModIntegral_frac_p hp hp3 1 1 0).mul (hpP.pow 2)).mul (hh1P.pow 2))).pow_right 3
    have hR1Int3 : Rat.IsModIntegral (p ^ 3) (R1 k) :=
      hR1Mod.isModIntegral_left hP1Int3
    have hProdMod : Rat.QModEq (p ^ 3) (R1 k * R2 k) (P1 * P2) :=
      Rat.QModEq.mul hR1Int3 hP2Int3 hR1Mod (hR2Mod.congr rfl hP2Eq.symm)
    set rem : ℚ := u * w - (1 / 2 : ℚ) * u ^ 2 * v + (1 / 2 : ℚ) * (p : ℚ) * u ^ 2 * w
    have hRemInt : Rat.IsModIntegral p rem :=
      ((huP.mul hwP).sub (((isModIntegral_frac_p hp hp3 1 1 0).mul (huP.pow 2)).mul hvP)).add
        ((((isModIntegral_frac_p hp hp3 1 1 0).mul hpP).mul (huP.pow 2)).mul hwP)
    have hPoly : P1 * P2 = Tk k + (p : ℚ) ^ 3 * rem := by
      dsimp only [P1, P2, Tk, rem, u, v, w, h1, h2, q1, q2]
      ring
    have hTkMod : Rat.QModEq (p ^ 3) (P1 * P2) (Tk k) :=
      ((Rat.QModEq.refl (p ^ 3) (Tk k)).add
        (Rat.qModEq_mul_prime_pow_zero hRemInt (le_refl 3))).congr
        (by rw [hPoly]) (add_zero _)
    exact (hProdMod.trans hTkMod).mul_left hKernInt
  have hSumMod : Rat.QModEq (p ^ 3)
      (Pref0 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), Kern k * (R1 k * R2 k))
      (Pref0 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), Kern k * Tk k) :=
    (Rat.QModEq.sum _ hTermMod).mul_left hPref0Int
  have hLift := hSumMod.mul_prime_pow_modulus (p := p) (k := 2) (m := 3) (by omega)
  rw [show 2 + 3 = 5 by rfl] at hLift
  refine hLift.congr ?_ ?_
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    rw [wzG_half_succ_eq_prod hOdd hp3Le hk1 hkm]
    dsimp only [Pref0, Kern, R1, R2]
    ring
  · rw [wzG_prefactor_eq hOdd hp3Le]
    dsimp only [Pref0, Kern, Tk]
    ring

/-- Left-multiplication congruence for the central-binomial prefactor of
$\sum_{k=1}^{(p-1)/2} G((p+1)/2, k)$: multiplying any modulo-$p^3$ congruence by the prefactor
lifts it to a congruence modulo $p^5$. -/
theorem wzG_prefactor_mul_congr_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {A B : ℚ}
    (hAB : Rat.QModEq (p ^ 3) A B) :
    Rat.QModEq (p ^ 5)
      ((((p + 1 : ℕ) : ℚ) ^ 2 * (((p + 1).choose ((p + 1) / 2) : ℕ) : ℚ) ^ 2 *
        (((p - 1).choose ((p - 1) / 2) : ℕ) : ℚ) / (2 : ℚ) ^ (4 * p - 1)) * A)
      ((((p + 1 : ℕ) : ℚ) ^ 2 * (((p + 1).choose ((p + 1) / 2) : ℕ) : ℚ) ^ 2 *
        (((p - 1).choose ((p - 1) / 2) : ℕ) : ℚ) / (2 : ℚ) ^ (4 * p - 1)) * B) := by
  have hOdd : Odd p := hp.odd_of_ne_two (by omega)
  set Pref0 : ℚ :=
    (2 * (((p - 1).choose ((p - 1) / 2) : ℕ) : ℚ) ^ 3) / (2 : ℚ) ^ (4 * p - 4)
  have hPref0Int : Rat.IsModIntegral (p ^ 3) Pref0 :=
    ((Rat.isModIntegral_natCast (p ^ 3) 2).mul
      ((Rat.isModIntegral_natCast (p ^ 3) ((p - 1).choose ((p - 1) / 2))).pow 3)).mul
      (isModIntegral_div_two_three hp hp3 3 1 (4 * p - 4) 0
        (by push_cast; rw [mul_one, one_div])) |>.congr (by dsimp only [Pref0]; ring)
  have hLift := (hAB.mul_left hPref0Int).mul_prime_pow_modulus (p := p) (k := 2) (m := 3) (by omega)
  rw [show 2 + 3 = 5 by rfl] at hLift
  refine hLift.congr ?_ ?_ <;>
    · rw [wzG_prefactor_eq hOdd (by omega)]
      dsimp only [Pref0]
      ring

/-- Central-binomial prefactor simplification modulo $p^5$: for any prime $p > 3$ and any
$p$-integral rational $S$,
$$\frac{(p+1)^2 \binom{p+1}{(p+1)/2}^2 \binom{p-1}{(p-1)/2}}{2^{4p-1}} S
  \equiv 2 (-1)^{(p-1)/2} p^2 4^{p-1} S \pmod{p^5}.$$ -/
theorem wzG_prefactor_mul_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {S : ℚ}
    (hS : Rat.IsModIntegral p S) :
    Rat.QModEq (p ^ 5)
      ((((p + 1 : ℕ) : ℚ) ^ 2 * (((p + 1).choose ((p + 1) / 2) : ℕ) : ℚ) ^ 2 *
        (((p - 1).choose ((p - 1) / 2) : ℕ) : ℚ) / (2 : ℚ) ^ (4 * p - 1)) * S)
      (2 * (-1 : ℚ) ^ ((p - 1) / 2) * (p : ℚ) ^ 2 * (4 : ℚ) ^ (p - 1) * S) := by
  have hOdd : Odd p := hp.odd_of_ne_two (by omega)
  set n : ℕ := (p - 1) / 2
  set C : ℚ := (((p - 1).choose n : ℕ) : ℚ)
  have hC4 := (carlitz_central_choose_modEq hp hOdd).of_dvd
    (Nat.pow_dvd_pow p (by decide : 3 ≤ 4))
  have hBInt : Rat.IsModIntegral p (bernoulli (p - 3)) :=
    isModIntegral_bernoulli_sub_three hp hp3
  have hTail0 : Rat.QModEq (p ^ 3) ((p : ℚ) ^ 3 * ((1 / 12 : ℚ) * bernoulli (p - 3))) 0 :=
    Rat.qModEq_mul_prime_pow_zero ((isModIntegral_frac_p hp hp3 1 2 1).mul hBInt) (le_refl 3)
  have hMorley : Rat.QModEq (p ^ 3) ((-1 : ℚ) ^ n * C) ((4 : ℚ) ^ (p - 1)) :=
    hC4.trans (((Rat.QModEq.refl (p ^ 3) ((4 : ℚ) ^ (p - 1))).add hTail0).congr
      (by ring) (by ring))
  have hNegCInt : Rat.IsModIntegral (p ^ 3) ((-1 : ℚ) ^ n * C) :=
    ((Rat.isModIntegral_one (p ^ 3)).neg.pow n).mul (Rat.isModIntegral_natCast (p ^ 3) _)
  have hCube := hMorley.pow hNegCInt 3
  have hNeg1Int : Rat.IsModIntegral (p ^ 3) ((-1 : ℚ) ^ n) :=
    (Rat.isModIntegral_one (p ^ 3)).neg.pow n
  have hNeg4 : (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n) ^ 3 = 1 := by
    rw [← pow_mul, ← pow_add, show n + n * 3 = 2 * (2 * n) by ring, pow_mul, neg_one_sq, one_pow]
  have hC3 : Rat.QModEq (p ^ 3) (C ^ 3) ((-1 : ℚ) ^ n * ((4 : ℚ) ^ (p - 1)) ^ 3) :=
    (hCube.mul_left hNeg1Int).congr
      (by rw [mul_pow, ← mul_assoc, hNeg4, one_mul]) rfl
  have hFactorInt : Rat.IsModIntegral (p ^ 3) (2 * ((2 : ℚ) ^ (4 * p - 4))⁻¹ * S) :=
    ((Rat.isModIntegral_natCast (p ^ 3) 2).mul
      (isModIntegral_div_two_three hp hp3 3 1 (4 * p - 4) 0
        (by push_cast; rw [mul_one, one_div]))).mul (hS.pow_right 3)
  have hPow2Eq : (2 : ℚ) ^ (4 * p - 4) = ((4 : ℚ) ^ (p - 1)) ^ 2 := by
    rw [show 4 * p - 4 = 2 * (p - 1) * 2 by omega, pow_mul, pow_mul,
      show (2 : ℚ) ^ 2 = 4 by norm_num]
  have h4Ne : (4 : ℚ) ^ (p - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hMul3 := hC3.mul_left hFactorInt
  have hLift := hMul3.mul_prime_pow_modulus (p := p) (k := 2) (m := 3) (by omega)
  rw [show 2 + 3 = 5 by rfl] at hLift
  refine hLift.congr ?_ ?_
  · rw [wzG_prefactor_eq hOdd (by omega)]
    dsimp only [n, C]
    ring
  · rw [hPow2Eq]
    dsimp only [n]
    field_simp [h4Ne]

/-! ### Concrete Counterexample at $p = 5$ to Printed Bernoulli Exponent -/

/-- Counterexample on the intended prime domain ($p = 5 > 3$) showing that the literal printed
formula with $p^3$ instead of $p^2$ on $\frac{7}{8} B_{p-3}$ inside
$(-1)^{(p-1)/2} p^2 (\cdots)$ fails modulo $5^5$: at $p = 5$,
$\sum_{k=1}^2 G(3, k) = 2775 / 8192$ whereas the printed expression equals
$15825 + 21875 / 48$, whose difference is not divisible by $5^5$. -/
theorem not_sum_wzG_half_succ_modEq_printed_five :
    Nat.Prime 5 ∧ 3 < 5 ∧
      ¬ Rat.QModEq (5 ^ 5)
        (∑ k ∈ Finset.Icc 1 ((5 - 1) / 2), wzG ((5 + 1) / 2) k)
        ((-1 : ℚ) ^ ((5 - 1) / 2) * (5 : ℚ) ^ 2 *
          (NumberTheory.fermatQuotientRat 5 2 -
            (5 : ℚ) * NumberTheory.fermatQuotientRat 5 2 ^ 2 +
            (5 : ℚ) ^ 2 * NumberTheory.fermatQuotientRat 5 2 ^ 3 +
            (7 / 8 : ℚ) * (5 : ℚ) ^ 3 * bernoulli (5 - 3))) := by
  refine ⟨by decide, by decide, ?_⟩
  have hSum : (∑ k ∈ Finset.Icc 1 ((5 - 1) / 2), wzG ((5 + 1) / 2) k) = wzG 3 1 + wzG 3 2 := by
    rw [show (5 - 1) / 2 = 2 by rfl, show (5 + 1) / 2 = 3 by rfl,
      show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hG31 : wzG 3 1 = 675 / 8192 := by
    rw [wzG_of_le (by decide) (by decide), show Nat.choose (2 * 3) 3 = 20 by decide,
      show Nat.choose (2 * 3 + 2 * 1) (3 + 1) = 70 by decide,
      show Nat.choose (2 * 3 - 2 * 1) (3 - 1) = 6 by decide,
      show Nat.choose (3 + 1) 3 = 4 by decide, show Nat.choose (2 * 1) 1 = 2 by decide]
    norm_num
  have hG32 : wzG 3 2 = 525 / 2048 := by
    rw [wzG_of_le (by decide) (by decide), show Nat.choose (2 * 3) 3 = 20 by decide,
      show Nat.choose (2 * 3 + 2 * 2) (3 + 2) = 252 by decide,
      show Nat.choose (2 * 3 - 2 * 2) (3 - 2) = 2 by decide,
      show Nat.choose (3 + 2) 3 = 10 by decide, show Nat.choose (2 * 2) 2 = 6 by decide]
    norm_num
  have hQ52 : NumberTheory.fermatQuotientRat 5 2 = 3 := by
    rw [NumberTheory.fermatQuotientRat_def]
    norm_num
  rw [hSum, hG31, hG32, hQ52, show 5 - 3 = 2 by rfl, bernoulli_two]
  norm_num [Rat.qModEq_iff]

end Papers.arxiv_2109_09877
