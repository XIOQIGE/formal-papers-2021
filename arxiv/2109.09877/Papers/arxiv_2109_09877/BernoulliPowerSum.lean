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

public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.NumberTheory.BernoulliPolynomial.SunDuality
import PaperLib.NumberTheory.MultipleZeta.FiniteBernoulli
import PaperLib.NumberTheory.Padics.KubotaLeopoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernoulli Valuation Guards, Kummer Congruence, and Reciprocal Power-Sum Congruences

This module establishes the $p$-integrality guards for Bernoulli numbers, the classical Kummer
congruence modulo $p$ in `Rat.QModEq`, and the full-interval, half-interval, and depth-two
reciprocal power-sum congruences modulo $p$, $p^2$, and $p^3$ used in Mao and Sun's proof of their
modulo-$p^5$ supercongruence (`arXiv:2109.09877`):

1. **Bernoulli $p$-integrality and Kummer congruence**: von Staudt--Clausen denominator bounds for
   $B_m$ and $p B_m$, together with $B_m / m \equiv B_{m'} / m' \pmod{p}$ when $m, m' \ge 2$,
   $(p - 1) \nmid m$, and $m \equiv m' \pmod{p - 1}$.
2. **Full-interval reciprocal power sums**: Euler's congruence modulo $p^3$, Faulhaber tail
   vanishing modulo $p^3$ for primes $p \ge 5$, and $\sum_{k=1}^{p-1} k^{-a}$ modulo $p^3$ (odd $a$)
   and modulo $p^2$ (even $a$) when $a + 2 < p$.
3. **Half-interval reciprocal power sums**: Appell--Bernoulli midpoint expansion at
   $\frac{1}{2} + \frac{p}{2}$ giving $\sum_{k=1}^{(p-1)/2} k^{-a}$ modulo $p$ for odd $a > 1$
   ($a + 1 < p$) and modulo $p^2$ for even $a \ge 1$ ($a + 2 < p$).
4. **Depth-two reciprocal power sum**: Faulhaber expansion and unit power-sum orthogonality over
   $\mathbb{Z}/p\mathbb{Z}$ giving $\sum_{1 \le k_1 < k_2 \le p - 1} k_1^{-a} k_2^{-b} \pmod{p}$ for
   $a, b \ge 1$ with $a + b + 1 < p$.

## Main declarations

* `Papers.arxiv_2109_09877.isModIntegral_bernoulli_of_not_dvd`,
  `Papers.arxiv_2109_09877.isModIntegral_bernoulli_of_lt`,
  `Papers.arxiv_2109_09877.isModIntegral_prime_mul_bernoulli`,
  `Papers.arxiv_2109_09877.qModEq_bernoulli_div_of_modEq`
* `Papers.arxiv_2109_09877.qModEq_pow_three_inv_pow`,
  `Papers.arxiv_2109_09877.qModEq_pow_three_faulhaber_tail_eq_zero`,
  `Papers.arxiv_2109_09877.sum_inv_pow_pred_prime_odd`,
  `Papers.arxiv_2109_09877.sum_inv_pow_pred_prime_even`,
  `Papers.arxiv_2109_09877.sum_inv_pow_half_prime_odd`,
  `Papers.arxiv_2109_09877.sum_inv_pow_half_prime_even`,
  `Papers.arxiv_2109_09877.sum_inv_pow_pair_pred_prime`

## Source correspondence

* `main.tex`, Section 2 (`\label{(i)}`, case $r = 1$):
  `isModIntegral_bernoulli_of_not_dvd`, `isModIntegral_bernoulli_of_lt`,
  `isModIntegral_prime_mul_bernoulli`, `qModEq_bernoulli_div_of_modEq`, `qModEq_pow_three_inv_pow`,
  `qModEq_pow_three_faulhaber_tail_eq_zero`, `sum_inv_pow_pred_prime_odd`,
  `sum_inv_pow_pred_prime_even`.
* `main.tex`, Section 2:
  `sum_inv_pow_half_prime_odd`, `sum_inv_pow_half_prime_even`, `sum_inv_pow_pair_pred_prime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_09877

/-! ### Bernoulli Valuation Guards and Kummer Congruence in `Rat.QModEq` -/

private lemma coprime_of_pos_of_lt_prime {p n : ℕ} (hp : p.Prime) (hn0 : 0 < n) (hnp : n < p) :
    n.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn0 hnp)).symm

private lemma five_le_prime_of_three_lt {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 5 ≤ p := by
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide : ¬ Nat.Prime 4)
  omega

private lemma isModIntegral_pow_modulus {p : ℕ} {x : ℚ} (hx : Rat.IsModIntegral p x) (k : ℕ) :
    Rat.IsModIntegral (p ^ k) x := hx.pow_right k

private lemma qModEq_mul_prime_lift {p M : ℕ} {x y : ℚ} (hx : Rat.IsModIntegral p x)
    (hy : Rat.IsModIntegral p y) (h : Rat.QModEq M x y) :
    Rat.QModEq (p * M) ((p : ℚ) * x) ((p : ℚ) * y) :=
  h.mul_natCast_modulus (hx.sub hy)

private lemma qModEq_pow_prime_pow_zero {p k d : ℕ} (hkd : k ≤ d) :
    Rat.QModEq (p ^ k) ((p : ℚ) ^ d) 0 := by
  have hpk0 : Rat.QModEq (p ^ k) ((p : ℚ) ^ k) 0 := by
    have hcast : ((p : ℚ) ^ k) = (((p ^ k : ℕ) : ℤ) : ℚ) := by push_cast; rfl
    rw [hcast, show (0 : ℚ) = ((0 : ℤ) : ℚ) by norm_num, Rat.qModEq_intCast_iff]
    exact Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  rw [show d = k + (d - k) by omega, pow_add]
  simpa using hpk0.mul_right ((Rat.isModIntegral_natCast (p ^ k) p).pow (d - k))

private lemma qModEq_prime_inv_natCast_sub {p b : ℕ} (hp : p.Prime) (hb0 : 0 < b) (hbp : b < p) :
    Rat.QModEq p (((p - b : ℕ) : ℚ)⁻¹) (-((b : ℚ)⁻¹)) := by
  set D : ℕ := (p - b) * b
  have hD0 : D ≠ 0 := mul_ne_zero (by omega) (by omega)
  have hDC : D.Coprime p := (coprime_of_pos_of_lt_prime hp (by omega) (by omega)).mul_left
    (coprime_of_pos_of_lt_prime hp hb0 hbp)
  have hDiff : (((p - b : ℕ) : ℚ)⁻¹) - (-((b : ℚ)⁻¹)) = ((p : ℤ) : ℚ) / (D : ℚ) := by
    have hpbQ : ((p - b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ((p - b : ℕ) : ℚ) + (b : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : b ≤ p)
    dsimp only [D]; push_cast; field_simp [hpbQ, hbQ]; linear_combination hsum
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div hD0 hDC hDiff
  exact ⟨hPair.1, hPair.2 (dvd_refl _)⟩

/-- For any odd prime $p$ and natural number $m$ satisfying $m = 0$ or $(p - 1) \nmid m$, the
Bernoulli number $B_m$ is $p$-integral. -/
theorem isModIntegral_bernoulli_of_not_dvd {p m : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hm : m = 0 ∨ ¬ (p - 1) ∣ m) :
    Rat.IsModIntegral p (bernoulli m) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [bernoulli_zero]; exact Rat.isModIntegral_one p
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [bernoulli_one, neg_div]
    exact ((Rat.isModIntegral_one p).div_natCast two_ne_zero
      (coprime_of_pos_of_lt_prime hp (by decide : 0 < 2) hp2)).neg
  rcases m.even_or_odd with ⟨k, hk⟩ | hOdd
  · have hm_two : m = 2 * k := by omega
    have hndvd : ¬ (p - 1) ∣ 2 * k := by
      rcases hm with rfl | hnd
      · exact absurd rfl hm0
      · rwa [← hm_two]
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    let S := (Finset.range (2 * k + 2)).filter fun q ↦ q.Prime ∧ (q - 1) ∣ 2 * k
    have hB : bernoulli (2 * k) = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / (q : ℚ) := by
      dsimp only [S]; linarith
    rw [hm_two, hB]
    refine (Rat.isModIntegral_intCast p z).sub (Rat.isModIntegral_sum S _ fun q hq ↦ ?_)
    obtain ⟨_, hq_prime, hq_dvd⟩ := Finset.mem_filter.mp hq
    exact (Rat.isModIntegral_one p).div_natCast hq_prime.ne_zero
      ((Nat.coprime_primes hq_prime hp).mpr fun hEq ↦ hndvd (hEq ▸ hq_dvd))
  · rw [bernoulli_eq_zero_of_odd hOdd (by omega)]; exact Rat.isModIntegral_zero p

/-- For any prime $p$ and natural number $m < p - 1$, the Bernoulli number $B_m$ is $p$-integral. -/
theorem isModIntegral_bernoulli_of_lt {p m : ℕ} (hp : p.Prime) (hm : m < p - 1) :
    Rat.IsModIntegral p (bernoulli m) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Rat.isModIntegral_iff]
  exact (hp.coprime_iff_not_dvd.mpr (MultipleZeta.not_dvd_den_bernoulli_of_lt hm)).symm

/-- Consequence of the von Staudt--Clausen theorem: for every prime $p$ and every
$m \in \mathbb{N}$, the product $p B_m$ is $p$-integral. -/
theorem isModIntegral_prime_mul_bernoulli {p : ℕ} (hp : p.Prime) (m : ℕ) :
    Rat.IsModIntegral p ((p : ℚ) * bernoulli m) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [bernoulli_zero, mul_one]; exact Rat.isModIntegral_natCast p p
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [bernoulli_one]
    rcases eq_or_ne p 2 with rfl | hp2
    · rw [show ((2 : ℕ) : ℚ) * (-1 / 2) = -1 by norm_num]; exact (Rat.isModIntegral_one 2).neg
    · have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      rw [neg_div]
      exact (Rat.isModIntegral_natCast p p).mul (((Rat.isModIntegral_one p).div_natCast
        two_ne_zero (coprime_of_pos_of_lt_prime hp (by decide : 0 < 2) hp_gt2)).neg)
  rcases m.even_or_odd with ⟨k, hk⟩ | hOdd
  · have hm_two : m = 2 * k := by omega
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    let S := (Finset.range (2 * k + 2)).filter fun q ↦ q.Prime ∧ (q - 1) ∣ 2 * k
    have hB : (p : ℚ) * bernoulli (2 * k) = (p : ℚ) * (z : ℚ) - ∑ q ∈ S, (p : ℚ) / (q : ℚ) := by
      have hz' : bernoulli (2 * k) = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / (q : ℚ) := by
        dsimp only [S]; linarith
      rw [hz', mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hm_two, hB]
    refine ((Rat.isModIntegral_natCast p p).mul (Rat.isModIntegral_intCast p z)).sub
      (Rat.isModIntegral_sum S _ fun q hq ↦ ?_)
    obtain ⟨_, hq_prime, _⟩ := Finset.mem_filter.mp hq
    by_cases hqp : q = p
    · rw [hqp, div_self (Nat.cast_ne_zero.mpr hp.ne_zero)]; exact Rat.isModIntegral_one p
    · exact (Rat.isModIntegral_natCast p p).div_natCast hq_prime.ne_zero
        ((Nat.coprime_primes hq_prime hp).mpr hqp)
  · rw [bernoulli_eq_zero_of_odd hOdd (by omega), mul_zero]; exact Rat.isModIntegral_zero p

private lemma qModEq_prime_pow_of_padic_norm_le {p n : ℕ} [hp_fact : Fact p.Prime] (hn : 1 ≤ n)
    {x y : ℚ} (h : ‖((x - y : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    Rat.QModEq (p ^ n) x y := by
  have hp : p.Prime := hp_fact.out
  rw [Rat.qModEq_prime_pow_iff_padicValRat hn]
  rcases eq_or_ne x y with hxy | hxy
  · exact Or.inl hxy
  · right
    have hne : ((x - y : ℚ) : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr (sub_ne_zero.mpr hxy)
    rw [Padic.norm_eq_zpow_neg_valuation hne, Padic.valuation_ratCast] at h
    have hle := (zpow_le_zpow_iff_right₀ (Nat.one_lt_cast.mpr hp.one_lt : (1 : ℝ) < p)).mp h
    omega

private lemma padic_norm_one_sub_prime_pow_eq_one {p k : ℕ} [hp_fact : Fact p.Prime] (hk : 1 ≤ k) :
    ‖(1 : ℚ_[p]) - (p : ℚ_[p]) ^ k‖ = 1 := by
  have hp : p.Prime := hp_fact.out
  have hsub : ‖((1 : ℚ_[p]) - (p : ℚ_[p]) ^ k) - (1 : ℚ_[p])‖ < ‖(1 : ℚ_[p])‖ := by
    rw [show ((1 : ℚ_[p]) - (p : ℚ_[p]) ^ k) - 1 = -(p : ℚ_[p]) ^ k by ring,
      norm_neg, norm_pow, norm_one, Padic.norm_p]
    exact pow_lt_one₀ (by positivity)
      (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt)) (by omega)
  rw [Padic.norm_eq_of_norm_sub_lt_right hsub, norm_one]

/-- Classical Kummer congruence in `Rat.QModEq`: for any prime $p$ and integers $m, m' \ge 2$ with
$(p - 1) \nmid m$ and $m \equiv m' \pmod{p - 1}$,
$\frac{B_m}{m} \equiv \frac{B_{m'}}{m'} \pmod{p}$. -/
theorem qModEq_bernoulli_div_of_modEq {p m m' : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hm' : 2 ≤ m')
    (hndvd : ¬ (p - 1) ∣ m) (hmod : m ≡ m' [MOD p - 1]) :
    Rat.QModEq p (bernoulli m / (m : ℚ)) (bernoulli m' / (m' : ℚ)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hmod_tot : m ≡ m' [MOD (p ^ 1).totient] := by rwa [pow_one, Nat.totient_prime hp]
  obtain ⟨hInt, hInt', hDiff⟩ := AbstractMeasure.norm_one_sub_p_pow_mul_bernoulli_div_sub_le
    (p := p) (n := 1) le_rfl (by omega) (by omega) hndvd hmod_tot
  have hm1 : 1 ≤ m - 1 := by omega
  have hm'1 : 1 ≤ m' - 1 := by omega
  have hBm_le : ‖(bernoulli m : ℚ_[p]) / (m : ℚ_[p])‖ ≤ 1 := by
    rwa [show (1 - (p : ℚ_[p]) ^ (m - 1)) * (bernoulli m : ℚ_[p]) / (m : ℚ_[p]) =
      (1 - (p : ℚ_[p]) ^ (m - 1)) * ((bernoulli m : ℚ_[p]) / (m : ℚ_[p])) by ring,
      norm_mul, padic_norm_one_sub_prime_pow_eq_one hm1, one_mul] at hInt
  have hBm'_le : ‖(bernoulli m' : ℚ_[p]) / (m' : ℚ_[p])‖ ≤ 1 := by
    rwa [show (1 - (p : ℚ_[p]) ^ (m' - 1)) * (bernoulli m' : ℚ_[p]) / (m' : ℚ_[p]) =
      (1 - (p : ℚ_[p]) ^ (m' - 1)) * ((bernoulli m' : ℚ_[p]) / (m' : ℚ_[p])) by ring,
      norm_mul, padic_norm_one_sub_prime_pow_eq_one hm'1, one_mul] at hInt'
  have hp_pow_le : ∀ k : ℕ, 1 ≤ k → ‖(p : ℚ_[p]) ^ k‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := fun k hk ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    rw [norm_pow, Padic.norm_p, zpow_neg_one, pow_succ']
    have hinv_le := pow_le_one₀ (n := r) (by positivity)
      (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hp.one_le : (1 : ℝ) ≤ p))
    nlinarith [show (0 : ℝ) ≤ (p : ℝ)⁻¹ by positivity]
  let u : ℚ_[p] := (bernoulli m : ℚ_[p]) / (m : ℚ_[p])
  let u' : ℚ_[p] := (bernoulli m' : ℚ_[p]) / (m' : ℚ_[p])
  let e : ℚ_[p] := (1 - (p : ℚ_[p]) ^ (m - 1)) * (bernoulli m : ℚ_[p]) / (m : ℚ_[p])
  let e' : ℚ_[p] := (1 - (p : ℚ_[p]) ^ (m' - 1)) * (bernoulli m' : ℚ_[p]) / (m' : ℚ_[p])
  have hu_e : ‖u - e‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
    rw [show u - e = (p : ℚ_[p]) ^ (m - 1) * u by dsimp only [u, e]; ring, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) hBm_le).trans (hp_pow_le (m - 1) hm1)
  have hu'_e' : ‖e' - u'‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
    rw [show e' - u' = -((p : ℚ_[p]) ^ (m' - 1) * u') by dsimp only [u', e']; ring,
      norm_neg, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) hBm'_le).trans (hp_pow_le (m' - 1) hm'1)
  have hTotal : ‖u - u'‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
    rw [show u - u' = (u - e) + (e - e') + (e' - u') by ring]
    exact (Padic.nonarchimedean _ _).trans
      (max_le ((Padic.nonarchimedean _ _).trans (max_le hu_e hDiff)) hu'_e')
  have hCast : ((bernoulli m / (m : ℚ) - bernoulli m' / (m' : ℚ) : ℚ) : ℚ_[p]) = u - u' := by
    dsimp only [u, u']; push_cast; rfl
  rw [← pow_one p]
  exact qModEq_prime_pow_of_padic_norm_le le_rfl (hCast ▸ hTotal)

/-! ### Full-Interval Reciprocal Power Sums Modulo $p^2$ and $p^3$ -/

private lemma four_mul_le_sq_mul_pred {p : ℕ} (hp5 : 5 ≤ p) : 4 * p ≤ p ^ 2 * (p - 1) := by
  have hp1 : 4 ≤ p - 1 := by omega
  have hp2 : p ≤ p ^ 2 := by nlinarith
  nlinarith

private lemma sq_mul_pred_decomp {p : ℕ} (hp1 : 1 ≤ p) :
    (p - 1) * (p ^ 2 - 1) + (p - 1) = p ^ 2 * (p - 1) := by
  rcases p with _ | n
  · omega
  · have hsq : (n + 1) ^ 2 - 1 = n * (n + 2) := by
      have : (n + 1) ^ 2 = n * (n + 2) + 1 := by ring
      omega
    rw [Nat.add_sub_cancel, hsq]; ring

/-- Euler's congruence modulo $p^3$: for any prime $p$, $1 \le k \le p - 1$, and
$a \le p^2 (p - 1)$, $k^{-a} \equiv k^{p^2 (p - 1) - a} \pmod{p^3}$. -/
theorem qModEq_pow_three_inv_pow {p k a : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1)
    (ha : a ≤ p ^ 2 * (p - 1)) :
    Rat.QModEq (p ^ 3) (((k : ℚ) ^ a)⁻¹) ((k : ℚ) ^ (p ^ 2 * (p - 1) - a)) := by
  have hk_cop : k.Coprime p := coprime_of_pos_of_lt_prime hp hk1 (by have := hp.pos; omega)
  have hka_cop : (k ^ a).Coprime (p ^ 3) := (hk_cop.pow_right 3).pow_left a
  have hka_ne : k ^ a ≠ 0 := pow_ne_zero a (by omega)
  have hEq : ((k : ℚ) ^ a)⁻¹ - (k : ℚ) ^ (p ^ 2 * (p - 1) - a) =
      ((1 - (k : ℤ) ^ (p ^ 2 * (p - 1)) : ℤ) : ℚ) / ((k ^ a : ℕ) : ℚ) := by
    have hkaQ : ((k : ℚ) ^ a) ≠ 0 := by exact_mod_cast hka_ne
    have hpow : (k : ℚ) ^ (p ^ 2 * (p - 1) - a) * (k : ℚ) ^ a =
        (k : ℚ) ^ (p ^ 2 * (p - 1)) := by rw [← pow_add, Nat.sub_add_cancel ha]
    push_cast; field_simp [hkaQ]; linear_combination -hpow
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div hka_ne hka_cop hEq
  refine ⟨hPair.1, hPair.2 ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let u : (ZMod (p ^ 3))ˣ := ZMod.unitOfCoprime k (hk_cop.pow_right 3)
  have htot : (p ^ 3).totient = p ^ 2 * (p - 1) := Nat.totient_prime_pow hp (by decide : 0 < 3)
  have hval : (k : ZMod (p ^ 3)) ^ (p ^ 2 * (p - 1)) = 1 := by
    simpa [u, htot] using congrArg (Units.val : (ZMod (p ^ 3))ˣ → ZMod (p ^ 3)) (ZMod.pow_totient u)
  push_cast; rw [hval, sub_self]

private lemma add_succ_four_le_prime_pow {p r : ℕ} (hp5 : 5 ≤ p) : r + 1 + 4 ≤ p ^ (r + 1) := by
  induction r with
  | zero => simpa using hp5
  | succ r ih =>
    have hp_pow_pos : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p (by omega)
    calc (r + 1 + 1) + 4 = (r + 1 + 4) + 1 := by omega
      _ ≤ p ^ (r + 1) + 1 := Nat.add_le_add_right ih 1
      _ ≤ p ^ (r + 1) * 5 := by nlinarith
      _ ≤ p ^ (r + 1) * p := Nat.mul_le_mul_left _ hp5
      _ = p ^ (r + 1 + 1) := (pow_succ p (r + 1)).symm

private lemma multiplicity_add_four_le {p d : ℕ} (hp5 : 5 ≤ p) (hd : 4 ≤ d) :
    multiplicity p d + 4 ≤ d := by
  set v := multiplicity p d
  rcases eq_or_ne v 0 with hv0 | hv0
  · omega
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero hv0
    rw [hr]
    exact (add_succ_four_le_prime_pow hp5).trans
      (Nat.le_of_dvd (by omega) (hr ▸ pow_multiplicity_dvd p d))

private lemma choose_succ_div_succ_eq {M j : ℕ} (hj : j ≤ M) :
    (((M + 1).choose j : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) =
      ((M.choose j : ℕ) : ℚ) / ((M + 1 - j : ℕ) : ℚ) := by
  have hM1 : ((M + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hdj : ((M + 1 - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ : ((M.choose j : ℕ) : ℚ) * ((M + 1 : ℕ) : ℚ) =
      (((M + 1).choose j : ℕ) : ℚ) * ((M + 1 - j : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_mul_succ_eq M j
  rw [div_eq_div_iff hM1 hdj]; linarith

private lemma qModEq_pow_three_prime_pow_div {p d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hd : 4 ≤ d) :
    Rat.QModEq (p ^ 3) ((p : ℚ) ^ (d - 1) / (d : ℚ)) 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Rat.qModEq_prime_pow_iff_padicValRat (by decide : 1 ≤ 3), sub_zero]; right
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [padicValRat.div (pow_ne_zero (d - 1) hpQ) hdQ, padicValRat.pow (p : ℚ),
    padicValRat.self hp.one_lt, mul_one, padicValRat.of_nat]
  have hv := multiplicity_add_four_le (p := p) hp5 hd
  omega

/-- Faulhaber tail vanishing modulo $p^3$: for any prime $p \ge 5$, integer $M \ge 3$, and
$j \le M - 3$, the $j$-th Faulhaber term $\frac{\binom{M+1}{j}}{M+1} p^{M+1-j} B_j$ is congruent
to $0$ modulo $p^3$. -/
theorem qModEq_pow_three_faulhaber_tail_eq_zero {p M j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hM : 3 ≤ M) (hj : j ≤ M - 3) :
    Rat.QModEq (p ^ 3)
      ((((M + 1).choose j : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) * (p : ℚ) ^ (M + 1 - j) * bernoulli j)
      0 := by
  set d := M + 1 - j
  have hd : 4 ≤ d := by omega
  have hrw : (((M + 1).choose j : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) * (p : ℚ) ^ d * bernoulli j =
      ((M.choose j : ℕ) : ℚ) * ((p : ℚ) ^ (d - 1) / (d : ℚ)) * ((p : ℚ) * bernoulli j) := by
    have hpow : (p : ℚ) ^ d = (p : ℚ) ^ (d - 1) * (p : ℚ) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    rw [choose_succ_div_succ_eq (by omega : j ≤ M), hpow]; ring
  rw [hrw]
  simpa using ((qModEq_pow_three_prime_pow_div hp hp5 hd).mul_left
    (Rat.isModIntegral_natCast (p ^ 3) (M.choose j))).mul_right
    (isModIntegral_pow_modulus (isModIntegral_prime_mul_bernoulli hp j) 3)

private lemma qModEq_pow_two_faulhaber_sub_two_eq_zero {p M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hM : 2 ≤ M) :
    Rat.QModEq (p ^ 2)
      ((((M + 1).choose (M - 2) : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) * (p : ℚ) ^ 3 *
        bernoulli (M - 2))
      0 := by
  have hrw : (((M + 1).choose (M - 2) : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) * (p : ℚ) ^ 3 *
        bernoulli (M - 2) =
      (((M.choose (M - 2) : ℕ) : ℚ) / 3 * ((p : ℚ) * bernoulli (M - 2))) * ((p : ℚ) ^ 2) := by
    rw [choose_succ_div_succ_eq (by omega : M - 2 ≤ M), show M + 1 - (M - 2) = 3 by omega]
    push_cast; ring
  rw [hrw]
  have hIntCho : Rat.IsModIntegral (p ^ 2) (((M.choose (M - 2) : ℕ) : ℚ) / 3) :=
    (Rat.isModIntegral_natCast (p ^ 2) _).div_natCast (by decide : (3 : ℕ) ≠ 0)
      ((coprime_of_pos_of_lt_prime hp (by decide : 0 < 3) (by omega)).pow_right 2)
  have hIntB := isModIntegral_pow_modulus (isModIntegral_prime_mul_bernoulli hp (M - 2)) 2
  simpa using (qModEq_pow_prime_pow_zero (p := p) (le_refl 2)).mul_left (hIntCho.mul hIntB)

private lemma sum_Icc_pred_pow_eq_faulhaber_top_three {p M : ℕ} (hp : p.Prime) (hM : 3 ≤ M) :
    (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ M) =
      (∑ j ∈ Finset.range (M - 2),
        (((M + 1).choose j : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) * (p : ℚ) ^ (M + 1 - j) * bernoulli j) +
      ((((M + 1).choose (M - 2) : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) * (p : ℚ) ^ 3 * bernoulli (M - 2)) +
      (((M : ℚ) / 2) * (p : ℚ) ^ 2 * bernoulli (M - 1)) + ((p : ℚ) * bernoulli M) := by
  have hIcc : (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ M) = ∑ k ∈ Finset.range p, (k : ℚ) ^ M := by
    have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; have := hp.pos; omega
    rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  let T : ℕ → ℚ := fun j ↦
    (((M + 1).choose j : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) * (p : ℚ) ^ (M + 1 - j) * bernoulli j
  have hFaul : (∑ k ∈ Finset.range p, (k : ℚ) ^ M) = ∑ j ∈ Finset.range (M + 1), T j := by
    rw [sum_range_pow p M]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [T]; push_cast; ring
  rw [hIcc, hFaul, congrArg Finset.range (show M + 1 = (M - 2) + 1 + 1 + 1 by omega),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    show M - 2 + 1 = M - 1 by omega, show M - 2 + 1 + 1 = M by omega]
  congr 3
  · dsimp only [T]; rw [show M + 1 - (M - 2) = 3 by omega]
  · dsimp only [T]
    have hcho2 : (((M + 1).choose (M - 1) : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) = (M : ℚ) / 2 := by
      rw [choose_succ_div_succ_eq (by omega : M - 1 ≤ M), show M + 1 - (M - 1) = 2 by omega,
        ← Nat.choose_symm (by omega : M - 1 ≤ M), show M - (M - 1) = 1 by omega,
        Nat.choose_one_right]; norm_num
    rw [hcho2, show M + 1 - (M - 1) = 2 by omega]
  · dsimp only [T]
    have hM1 : ((M + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Nat.choose_succ_self_right, show M + 1 - M = 1 by omega, pow_one, div_self hM1, one_mul]

private lemma qModEq_kummer_even_shift {c p : ℕ} (hc : 1 ≤ c) (hEven : Even c) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hp_gt : c + 1 < p) :
    Rat.QModEq p (bernoulli (p ^ 2 * (p - 1) - c))
      (((c : ℚ) / ((c + 1 : ℕ) : ℚ)) * bernoulli (p - c - 1)) := by
  obtain ⟨r, rfl⟩ := hEven
  obtain ⟨s, hs⟩ := hp.odd_of_ne_two (by omega)
  have h4p : 4 * p ≤ p ^ 2 * (p - 1) := four_mul_le_sq_mul_pred hp5
  set N := p ^ 2 * (p - 1) - (r + r)
  set m' := p - (r + r) - 1
  have hm'_lt : m' < p - 1 := by omega
  have hN_eq : N = m' + (p - 1) * (p ^ 2 - 1) := by have := sq_mul_pred_decomp hp.one_le; omega
  have hmod : N ≡ m' [MOD p - 1] := by rw [hN_eq]; simp
  have hndvd_m' : ¬ (p - 1) ∣ m' := Nat.not_dvd_of_pos_of_lt (by omega) hm'_lt
  have hndvd_N : ¬ (p - 1) ∣ N := fun h ↦ hndvd_m' ((Nat.ModEq.dvd_iff hmod dvd_rfl).mp h)
  have hKum := qModEq_bernoulli_div_of_modEq hp (by omega) (by omega) hndvd_N hmod
  have hBm' : Rat.IsModIntegral p (bernoulli m') := isModIntegral_bernoulli_of_lt hp hm'_lt
  have hIntm' : Rat.IsModIntegral p (bernoulli m' / (m' : ℚ)) :=
    hBm'.div_natCast (by omega) (coprime_of_pos_of_lt_prime hp (by omega) (by omega))
  have hN_mod : Rat.QModEq p (N : ℚ) (-((r + r : ℕ) : ℚ)) := by
    rw [show (N : ℚ) = ((N : ℤ) : ℚ) by norm_cast,
      show -((r + r : ℕ) : ℚ) = ((-((r + r : ℕ) : ℤ) : ℤ) : ℚ) by push_cast; rfl,
      Rat.qModEq_intCast_iff, Int.modEq_iff_dvd]
    refine ⟨-((p * (p - 1) : ℕ) : ℤ), ?_⟩
    have hle : r + r ≤ p ^ 2 * (p - 1) := by omega
    dsimp only [N]; zify [hle, hp.one_le]; ring
  have hMul := Rat.QModEq.mul (Rat.isModIntegral_natCast p N) hIntm' hN_mod hKum
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : N ≠ 0))] at hMul
  refine hMul.trans ?_
  have hInv := qModEq_prime_inv_natCast_sub hp (b := r + r + 1) (by omega) (by omega)
  rw [show p - (r + r + 1) = m' by omega] at hInv
  have hCoeff := (hInv.mul_left (Rat.isModIntegral_natCast p (r + r)).neg).mul_right hBm'
  convert hCoeff using 1 <;> ring

/-- Full-interval odd-weight reciprocal power sum modulo $p^3$: for any odd integer $a \ge 1$ and
prime $p > a + 2$,
$\sum_{k=1}^{p-1} \frac{1}{k^a} \equiv -\frac{a(a+1)}{2(a+2)} p^2 B_{p-a-2} \pmod{p^3}$. -/
theorem sum_inv_pow_pred_prime_odd {a p : ℕ} (ha : 1 ≤ a) (hOdd : Odd a) (hp : p.Prime)
    (hp_gt : a + 2 < p) :
    Rat.QModEq (p ^ 3) (∑ k ∈ Finset.Icc 1 (p - 1), ((k : ℚ) ^ a)⁻¹)
      (-(((a * (a + 1) : ℕ) : ℚ) / ((2 * (a + 2) : ℕ) : ℚ)) *
        (p : ℚ) ^ 2 * bernoulli (p - a - 2)) := by
  have hp5 : 5 ≤ p := five_le_prime_of_three_lt hp (by omega)
  have hp2 : 2 < p := by omega
  have h4p : 4 * p ≤ p ^ 2 * (p - 1) := four_mul_le_sq_mul_pred hp5
  set M := p ^ 2 * (p - 1) - a
  have ha_le : a ≤ p ^ 2 * (p - 1) := by omega
  have hM3 : 3 ≤ M := by omega
  have hEuler : Rat.QModEq (p ^ 3) (∑ k ∈ Finset.Icc 1 (p - 1), ((k : ℚ) ^ a)⁻¹)
      (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ M) :=
    Rat.QModEq.sum _ fun k hk ↦
      qModEq_pow_three_inv_pow hp (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 ha_le
  refine hEuler.trans ?_
  rw [sum_Icc_pred_pow_eq_faulhaber_top_three hp hM3]
  obtain ⟨r, hr⟩ := hOdd
  obtain ⟨s, hs⟩ := hp.odd_of_ne_two (by omega)
  have hM_odd : Odd M := by
    refine ⟨p ^ 2 * s - r - 1, ?_⟩
    have hps : p ^ 2 * (p - 1) = 2 * (p ^ 2 * s) := by simp only [hs, Nat.add_sub_cancel]; ring
    omega
  have hM2_odd : Odd (M - 2) := by obtain ⟨t, ht⟩ := hM_odd; exact ⟨t - 1, by omega⟩
  rw [bernoulli_eq_zero_of_odd hM_odd (by omega), bernoulli_eq_zero_of_odd hM2_odd (by omega),
    mul_zero, mul_zero, add_zero, add_zero]
  have hTail : Rat.QModEq (p ^ 3)
      (∑ j ∈ Finset.range (M - 2),
        (((M + 1).choose j : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) * (p : ℚ) ^ (M + 1 - j) * bernoulli j)
      0 := by
    simpa using Rat.QModEq.sum (Finset.range (M - 2)) (g := fun _ ↦ (0 : ℚ)) fun j hj ↦
      qModEq_pow_three_faulhaber_tail_eq_zero hp hp5 hM3 (by have := Finset.mem_range.mp hj; omega)
  have hAddZero := hTail.add (Rat.QModEq.refl (p ^ 3) (((M : ℚ) / 2) * (p : ℚ) ^ 2 *
    bernoulli (M - 1)))
  rw [zero_add] at hAddZero; refine hAddZero.trans ?_
  have hKumShift : Rat.QModEq p (bernoulli (M - 1))
      ((((a + 1 : ℕ) : ℚ) / ((a + 2 : ℕ) : ℚ)) * bernoulli (p - a - 2)) := by
    simpa only [show p ^ 2 * (p - 1) - (a + 1) = M - 1 by omega,
      show p - (a + 1) - 1 = p - a - 2 by omega] using
      qModEq_kummer_even_shift (c := a + 1) (by omega) ⟨r + 1, by omega⟩ hp hp5 (by omega)
  have hM_half : Rat.QModEq p ((M : ℚ) / 2) (-(a : ℚ) / 2) := by
    have hM_mod : Rat.QModEq p (M : ℚ) (-(a : ℚ)) := by
      rw [show (M : ℚ) = ((M : ℤ) : ℚ) by norm_cast,
        show -(a : ℚ) = ((-(a : ℤ) : ℤ) : ℚ) by push_cast; rfl,
        Rat.qModEq_intCast_iff, Int.modEq_iff_dvd]
      refine ⟨-((p * (p - 1) : ℕ) : ℤ), ?_⟩
      dsimp only [M]; zify [ha_le, hp.one_le]; ring
    have hHalf : Rat.IsModIntegral p ((2 : ℚ)⁻¹) := by
      rw [← one_div]
      exact (Rat.isModIntegral_one p).div_natCast two_ne_zero
        (coprime_of_pos_of_lt_prime hp (by decide : 0 < 2) hp2)
    simpa only [div_eq_mul_inv] using hM_mod.mul_right hHalf
  have hIntMHalf : Rat.IsModIntegral p ((M : ℚ) / 2) :=
    (Rat.isModIntegral_natCast p M).div_natCast two_ne_zero
      (coprime_of_pos_of_lt_prime hp (by decide : 0 < 2) hp2)
  have hIntKumR : Rat.IsModIntegral p
      ((((a + 1 : ℕ) : ℚ) / ((a + 2 : ℕ) : ℚ)) * bernoulli (p - a - 2)) :=
    ((Rat.isModIntegral_natCast p (a + 1)).div_natCast (by omega)
      (coprime_of_pos_of_lt_prime hp (by omega) (by omega))).mul
      (isModIntegral_bernoulli_of_lt hp (by omega))
  have hModP' := Rat.QModEq.mul hIntMHalf hIntKumR hM_half hKumShift
  have hRhsEq : (-(a : ℚ) / 2) *
      ((((a + 1 : ℕ) : ℚ) / ((a + 2 : ℕ) : ℚ)) * bernoulli (p - a - 2)) =
      -(((a * (a + 1) : ℕ) : ℚ) / ((2 * (a + 2) : ℕ) : ℚ)) * bernoulli (p - a - 2) := by
    have ha2Q : ((a + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2a2Q : ((2 * (a + 2) : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [ha2Q, h2a2Q]; push_cast; ring
  rw [hRhsEq] at hModP'
  have hIntL := hIntMHalf.mul (hKumShift.isModIntegral_left hIntKumR)
  have hIntR := hModP'.isModIntegral_right hIntL
  have hModP3 := qModEq_mul_prime_lift ((Rat.isModIntegral_natCast p p).mul hIntL)
    ((Rat.isModIntegral_natCast p p).mul hIntR) (qModEq_mul_prime_lift hIntL hIntR hModP')
  rw [show p * (p * p) = p ^ 3 by ring] at hModP3
  convert hModP3 using 1 <;> ring

/-- Full-interval even-weight reciprocal power sum modulo $p^2$: for any even integer $a \ge 1$ and
prime $p > a + 2$,
$\sum_{k=1}^{p-1} \frac{1}{k^a} \equiv \frac{a}{a+1} p B_{p-a-1} \pmod{p^2}$. -/
theorem sum_inv_pow_pred_prime_even {a p : ℕ} (ha : 1 ≤ a) (hEven : Even a) (hp : p.Prime)
    (hp_gt : a + 2 < p) :
    Rat.QModEq (p ^ 2) (∑ k ∈ Finset.Icc 1 (p - 1), ((k : ℚ) ^ a)⁻¹)
      (((a : ℚ) / ((a + 1 : ℕ) : ℚ)) * (p : ℚ) * bernoulli (p - a - 1)) := by
  obtain ⟨r, hr⟩ := hEven
  have hp5 : 5 ≤ p := five_le_prime_of_three_lt hp (by omega)
  have h4p : 4 * p ≤ p ^ 2 * (p - 1) := four_mul_le_sq_mul_pred hp5
  set M := p ^ 2 * (p - 1) - a
  have ha_le : a ≤ p ^ 2 * (p - 1) := by omega
  have hM3 : 3 ≤ M := by omega
  have hEuler : Rat.QModEq (p ^ 2) (∑ k ∈ Finset.Icc 1 (p - 1), ((k : ℚ) ^ a)⁻¹)
      (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ M) :=
    (Rat.QModEq.sum _ fun k hk ↦ qModEq_pow_three_inv_pow hp (Finset.mem_Icc.mp hk).1
      (Finset.mem_Icc.mp hk).2 ha_le).of_dvd (d := p ^ 2) ⟨p, by ring⟩
  refine hEuler.trans ?_
  rw [sum_Icc_pred_pow_eq_faulhaber_top_three hp hM3]
  obtain ⟨s, hs⟩ := hp.odd_of_ne_two (by omega)
  have hM1_odd : Odd (M - 1) := by
    refine ⟨p ^ 2 * s - r - 1, ?_⟩
    have hps : p ^ 2 * (p - 1) = 2 * (p ^ 2 * s) := by simp only [hs, Nat.add_sub_cancel]; ring
    omega
  rw [show ((M : ℚ) / 2) * (p : ℚ) ^ 2 * bernoulli (M - 1) = 0 by
    rw [bernoulli_eq_zero_of_odd hM1_odd (by omega), mul_zero], add_zero]
  have hTail3 : Rat.QModEq (p ^ 3)
      (∑ j ∈ Finset.range (M - 2),
        (((M + 1).choose j : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) * (p : ℚ) ^ (M + 1 - j) * bernoulli j)
      0 := by
    simpa using Rat.QModEq.sum (Finset.range (M - 2)) (g := fun _ ↦ (0 : ℚ)) fun j hj ↦
      qModEq_pow_three_faulhaber_tail_eq_zero hp hp5 hM3 (by have := Finset.mem_range.mp hj; omega)
  have hZero2 := (hTail3.of_dvd (d := p ^ 2) ⟨p, by ring⟩).add
    (qModEq_pow_two_faulhaber_sub_two_eq_zero hp hp5 (by omega : 2 ≤ M))
  rw [zero_add] at hZero2
  have hTopM : Rat.QModEq (p ^ 2) ((p : ℚ) * bernoulli M)
      (((a : ℚ) / ((a + 1 : ℕ) : ℚ)) * (p : ℚ) * bernoulli (p - a - 1)) := by
    have hKum := qModEq_kummer_even_shift ha ⟨r, hr⟩ hp hp5 (by omega)
    have hIntR : Rat.IsModIntegral p (((a : ℚ) / ((a + 1 : ℕ) : ℚ)) * bernoulli (p - a - 1)) :=
      ((Rat.isModIntegral_natCast p a).div_natCast (by omega)
        (coprime_of_pos_of_lt_prime hp (by omega) (by omega))).mul
        (isModIntegral_bernoulli_of_lt hp (by omega))
    have hLift := qModEq_mul_prime_lift (hKum.isModIntegral_left hIntR) hIntR hKum
    rw [show p * p = p ^ 2 by ring] at hLift; convert hLift using 1; ring
  have hFinal := hZero2.add hTopM; rwa [zero_add] at hFinal

/-! ### Half-Interval Reciprocal Power Sums Modulo $p$ and $p^2$ -/

private lemma qModEq_prime_inv_pow {p k a : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1)
    (ha : a ≤ p - 1) :
    Rat.QModEq p (((k : ℚ) ^ a)⁻¹) ((k : ℚ) ^ (p - 1 - a)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hk_cop : k.Coprime p := coprime_of_pos_of_lt_prime hp hk1 (by have := hp.pos; omega)
  have hka_cop : (k ^ a).Coprime p := hk_cop.pow_left a
  have hka_ne : k ^ a ≠ 0 := pow_ne_zero a (by omega)
  have hEq : ((k : ℚ) ^ a)⁻¹ - (k : ℚ) ^ (p - 1 - a) =
      ((1 - (k : ℤ) ^ (p - 1) : ℤ) : ℚ) / ((k ^ a : ℕ) : ℚ) := by
    have hkaQ : ((k : ℚ) ^ a) ≠ 0 := by exact_mod_cast hka_ne
    have hpow : (k : ℚ) ^ (p - 1 - a) * (k : ℚ) ^ a = (k : ℚ) ^ (p - 1) := by
      rw [← pow_add, Nat.sub_add_cancel ha]
    push_cast; field_simp [hkaQ]; linear_combination -hpow
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div hka_ne hka_cop hEq
  refine ⟨hPair.1, hPair.2 ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hkZ_ne : (k : ZMod p) ≠ 0 := fun h0 ↦
    Nat.not_dvd_of_pos_of_lt hk1 (by have := hp.pos; omega)
      ((ZMod.natCast_eq_zero_iff k p).mp h0)
  push_cast; rw [ZMod.pow_card_sub_one_eq_one hkZ_ne, sub_self]

private lemma sum_Icc_half_prime_pow_eq {p M : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hM : 1 ≤ M) :
    (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (k : ℚ) ^ M) =
      (∑ j ∈ Finset.range (M + 1),
        ((2 / (2 : ℚ) ^ j - 1) / (2 : ℚ) ^ (M + 1 - j)) *
          ((((M + 1).choose j : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) * (p : ℚ) ^ (M + 1 - j) *
            bernoulli j)) +
      ((2 / (2 : ℚ) ^ (M + 1) - 2) / ((M + 1 : ℕ) : ℚ)) * bernoulli (M + 1) := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hIcc : (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (k : ℚ) ^ M) =
      ∑ k ∈ Finset.range ((p + 1) / 2), (k : ℚ) ^ M := by
    rw [show (p - 1) / 2 = h by omega, show (p + 1) / 2 = h + 1 by omega]
    have hrange : Finset.range (h + 1) = insert 0 (Finset.Icc 1 h) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  have hn_cast : (((p + 1) / 2 : ℕ) : ℚ) = (1 / 2 : ℚ) + (p : ℚ) / 2 := by
    rw [show (p + 1) / 2 = h + 1 by omega, hh]; push_cast; ring
  have hM1_ne : ((M + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hSumEq : (∑ k ∈ Finset.range ((p + 1) / 2), (k : ℚ) ^ M) =
      ((Polynomial.bernoulli (M + 1)).eval (((p + 1) / 2 : ℕ) : ℚ) - bernoulli (M + 1)) /
        ((M + 1 : ℕ) : ℚ) := by
    have hB := Polynomial.sum_range_pow_eq_bernoulli_sub ((p + 1) / 2) M
    rw [eq_div_iff hM1_ne]; push_cast; linarith
  have hEval : (Polynomial.bernoulli (M + 1)).eval ((1 / 2 : ℚ) + (p : ℚ) / 2) =
      ∑ j ∈ Finset.range (M + 2), (((M + 1).choose j : ℕ) : ℚ) *
        ((2 / (2 : ℚ) ^ j - 1) * bernoulli j) * ((p : ℚ) / 2) ^ (M + 1 - j) := by
    have hAeval : ∀ (n : ℕ) (z : ℚ), Polynomial.aeval z (Polynomial.bernoulli n) =
        (Polynomial.bernoulli n).eval z := fun _ _ ↦ by simp
    have hAdd := Polynomial.aeval_bernoulli_add (R := ℚ) (M + 1) (1 / 2 : ℚ) ((p : ℚ) / 2)
    rw [hAeval] at hAdd; rw [hAdd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hHalf := Polynomial.aeval_bernoulli_half (R := ℚ) j
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hHalf; rw [hHalf]
  rw [hIcc, hSumEq, hn_cast, hEval, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
    Nat.cast_one, one_mul, mul_one, add_sub_assoc, add_div, Finset.sum_div]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [div_pow]; ring) (by ring)

private lemma isModIntegral_two_factor {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (j d k : ℕ) :
    Rat.IsModIntegral (p ^ k) ((2 / (2 : ℚ) ^ j - 1) / (2 : ℚ) ^ d) := by
  have h2 : Rat.IsModIntegral (p ^ k) (2 : ℚ) := Rat.isModIntegral_natCast (p ^ k) 2
  have h2_cop : (2 : ℕ).Coprime (p ^ k) :=
    (coprime_of_pos_of_lt_prime hp (by decide : 0 < 2) hp2).pow_right k
  rw [← show ((2 ^ j : ℕ) : ℚ) = (2 : ℚ) ^ j by push_cast; rfl,
    ← show ((2 ^ d : ℕ) : ℚ) = (2 : ℚ) ^ d by push_cast; rfl]
  exact ((h2.div_natCast (pow_ne_zero j two_ne_zero) (h2_cop.pow_left j)).sub
    (Rat.isModIntegral_one (p ^ k))).div_natCast (pow_ne_zero d two_ne_zero) (h2_cop.pow_left d)

/-- Half-interval odd-weight reciprocal power sum modulo $p$: for any odd integer $a > 1$ and prime
$p > a + 1$,
$\sum_{k=1}^{(p-1)/2} \frac{1}{k^a} \equiv -\frac{2^a - 2}{a} B_{p-a} \pmod{p}$. -/
theorem sum_inv_pow_half_prime_odd {a p : ℕ} (ha : 1 < a) (hOdd : Odd a) (hp : p.Prime)
    (hp_gt : a + 1 < p) :
    Rat.QModEq p (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k : ℚ) ^ a)⁻¹)
      (-(((2 : ℚ) ^ a - 2) / (a : ℚ)) * bernoulli (p - a)) := by
  obtain ⟨_, _⟩ := hOdd
  have hp2 : 2 < p := by omega
  set M := p - 1 - a
  have hFermat : Rat.QModEq p (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k : ℚ) ^ a)⁻¹)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (k : ℚ) ^ M) :=
    Rat.QModEq.sum _ fun k hk ↦ qModEq_prime_inv_pow hp (Finset.mem_Icc.mp hk).1
      (by have := (Finset.mem_Icc.mp hk).2; omega) (by omega)
  refine hFermat.trans ?_
  rw [sum_Icc_half_prime_pow_eq hp hp2 (by omega : 1 ≤ M)]
  have hSumZero : Rat.QModEq p
      (∑ j ∈ Finset.range (M + 1), ((2 / (2 : ℚ) ^ j - 1) / (2 : ℚ) ^ (M + 1 - j)) *
        ((((M + 1).choose j : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) * (p : ℚ) ^ (M + 1 - j) * bernoulli j))
      0 := by
    simpa using Rat.QModEq.sum (Finset.range (M + 1)) (g := fun _ ↦ (0 : ℚ)) fun j hj ↦ by
      have hj_lt : j < M + 1 := Finset.mem_range.mp hj
      have hTwo : Rat.IsModIntegral p ((2 / (2 : ℚ) ^ j - 1) / (2 : ℚ) ^ (M + 1 - j)) := by
        simpa using isModIntegral_two_factor hp hp2 j (M + 1 - j) 1
      have hCho : Rat.IsModIntegral p ((((M + 1).choose j : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ)) :=
        (Rat.isModIntegral_natCast p _).div_natCast (by omega)
          (coprime_of_pos_of_lt_prime hp (by omega) (by omega))
      have hpPow : Rat.QModEq p ((p : ℚ) ^ (M + 1 - j)) 0 := by
        simpa using qModEq_pow_prime_pow_zero (p := p) (k := 1) (d := M + 1 - j) (by omega)
      simpa using ((hpPow.mul_left hCho).mul_right
        (isModIntegral_bernoulli_of_lt hp (by omega))).mul_left hTwo
  have hDropSum := hSumZero.add
    (Rat.QModEq.refl p (((2 / (2 : ℚ) ^ (M + 1) - 2) / ((M + 1 : ℕ) : ℚ)) * bernoulli (M + 1)))
  rw [zero_add] at hDropSum
  refine hDropSum.trans ?_
  rw [show M + 1 = p - a by omega]
  refine Rat.QModEq.mul_right (isModIntegral_bernoulli_of_lt hp (by omega)) ?_
  have h2pow : Rat.QModEq p (((2 : ℚ) ^ (p - a))⁻¹) ((2 : ℚ) ^ (a - 1)) := by
    simpa [show p - 1 - (p - a) = a - 1 by omega] using
      qModEq_prime_inv_pow hp (k := 2) (a := p - a) (by decide) (by omega) (by omega)
  have h2num : Rat.QModEq p (2 / (2 : ℚ) ^ (p - a) - 2) ((2 : ℚ) ^ a - 2) := by
    have hMul2 := h2pow.mul_left (Rat.isModIntegral_natCast p 2)
    rw [show ((2 : ℕ) : ℚ) * (2 : ℚ) ^ (a - 1) = (2 : ℚ) ^ a by
      push_cast; conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ']] at hMul2
    have hMul2' : Rat.QModEq p (2 / (2 : ℚ) ^ (p - a)) ((2 : ℚ) ^ a) := by
      simpa [div_eq_mul_inv] using hMul2
    exact hMul2'.sub (Rat.QModEq.refl p 2)
  have hIntNumL : Rat.IsModIntegral p (2 / (2 : ℚ) ^ (p - a) - 2) := by
    have h2C : (2 : ℕ).Coprime p := coprime_of_pos_of_lt_prime hp (by decide : 0 < 2) hp2
    rw [← show ((2 ^ (p - a) : ℕ) : ℚ) = (2 : ℚ) ^ (p - a) by push_cast; rfl]
    exact ((Rat.isModIntegral_natCast p 2).div_natCast (pow_ne_zero _ two_ne_zero)
      (h2C.pow_left _)).sub (Rat.isModIntegral_natCast p 2)
  have hIntDenR : Rat.IsModIntegral p (-((a : ℚ)⁻¹)) := by
    rw [← one_div]
    exact ((Rat.isModIntegral_one p).div_natCast (by omega)
      (coprime_of_pos_of_lt_prime hp (by omega) (by omega))).neg
  have hComb := Rat.QModEq.mul hIntNumL hIntDenR h2num
    (qModEq_prime_inv_natCast_sub hp (b := a) (by omega) (by omega))
  convert hComb using 1 <;> ring

/-- Half-interval even-weight reciprocal power sum modulo $p^2$: for any even integer $a \ge 1$ and
prime $p > a + 2$,
$\sum_{k=1}^{(p-1)/2} \frac{1}{k^a} \equiv
\frac{a(2^{a+1} - 1)}{2(a+1)} p B_{p-a-1} \pmod{p^2}$. -/
theorem sum_inv_pow_half_prime_even {a p : ℕ} (ha : 1 ≤ a) (hEven : Even a) (hp : p.Prime)
    (hp_gt : a + 2 < p) :
    Rat.QModEq (p ^ 2) (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k : ℚ) ^ a)⁻¹)
      ((((a : ℚ) * ((2 : ℚ) ^ (a + 1) - 1)) / (2 * ((a + 1 : ℕ) : ℚ))) *
        (p : ℚ) * bernoulli (p - a - 1)) := by
  obtain ⟨r, hr⟩ := hEven
  have hp5 : 5 ≤ p := five_le_prime_of_three_lt hp (by omega)
  have hp2 : 2 < p := by omega
  have h4p : 4 * p ≤ p ^ 2 * (p - 1) := four_mul_le_sq_mul_pred hp5
  set M := p ^ 2 * (p - 1) - a
  have ha_le : a ≤ p ^ 2 * (p - 1) := by omega
  have hM3 : 3 ≤ M := by omega
  have hEuler : Rat.QModEq (p ^ 2) (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k : ℚ) ^ a)⁻¹)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (k : ℚ) ^ M) :=
    (Rat.QModEq.sum _ fun k hk ↦ qModEq_pow_three_inv_pow hp (Finset.mem_Icc.mp hk).1
      (by have := (Finset.mem_Icc.mp hk).2; omega) ha_le).of_dvd (d := p ^ 2) ⟨p, by ring⟩
  refine hEuler.trans ?_
  rw [sum_Icc_half_prime_pow_eq hp hp2 (by omega : 1 ≤ M)]
  obtain ⟨s, hs⟩ := hp.odd_of_ne_two (by omega)
  have hM_even : Even M := by
    refine ⟨p ^ 2 * s - r, ?_⟩
    have hps : p ^ 2 * (p - 1) = 2 * (p ^ 2 * s) := by simp only [hs, Nat.add_sub_cancel]; ring
    omega
  have hM_sub1_odd : Odd (M - 1) := by obtain ⟨t, ht⟩ := hM_even; exact ⟨t - 1, by omega⟩
  rw [bernoulli_eq_zero_of_odd hM_even.add_one (by omega), mul_zero, add_zero]
  let H : ℕ → ℚ := fun j ↦
    ((2 / (2 : ℚ) ^ j - 1) / (2 : ℚ) ^ (M + 1 - j)) *
      ((((M + 1).choose j : ℕ) : ℚ) / ((M + 1 : ℕ) : ℚ) * (p : ℚ) ^ (M + 1 - j) * bernoulli j)
  change Rat.QModEq (p ^ 2) (∑ j ∈ Finset.range (M + 1), H j) _
  rw [congrArg Finset.range (show M + 1 = (M - 2) + 1 + 1 + 1 by omega),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    show M - 2 + 1 = M - 1 by omega, show M - 2 + 1 + 1 = M by omega,
    show H (M - 1) = 0 by
      dsimp only [H]; rw [bernoulli_eq_zero_of_odd hM_sub1_odd (by omega), mul_zero, mul_zero],
    add_zero]
  have hTail3 : Rat.QModEq (p ^ 3) (∑ j ∈ Finset.range (M - 2), H j) 0 := by
    simpa only [Finset.sum_const_zero] using
      Rat.QModEq.sum (Finset.range (M - 2)) (g := fun _ ↦ (0 : ℚ)) fun j hj ↦ by
        have hj_le : j ≤ M - 3 := by have := Finset.mem_range.mp hj; omega
        dsimp only [H]; simpa only [mul_zero] using
          (qModEq_pow_three_faulhaber_tail_eq_zero hp hp5 hM3 hj_le).mul_left
            (isModIntegral_two_factor hp hp2 j (M + 1 - j) 3)
  have hSub2 : Rat.QModEq (p ^ 2) (H (M - 2)) 0 := by
    dsimp only [H]; rw [show M + 1 - (M - 2) = 3 by omega]
    simpa only [mul_zero] using (qModEq_pow_two_faulhaber_sub_two_eq_zero hp hp5
      (by omega : 2 ≤ M)).mul_left (isModIntegral_two_factor hp hp2 (M - 2) 3 2)
  have hZero2 := (hTail3.of_dvd (d := p ^ 2) ⟨p, by ring⟩).add hSub2
  rw [zero_add] at hZero2; refine (hZero2.add (Rat.QModEq.refl (p ^ 2) (H M))).trans ?_
  rw [zero_add, show H M = (p : ℚ) * (((2 / (2 : ℚ) ^ M - 1) / 2) * bernoulli M) by
    dsimp only [H]; have hM1_ne : ((M + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Nat.choose_succ_self_right, show M + 1 - M = 1 by omega, pow_one, pow_one,
      div_self hM1_ne, one_mul]; ring]
  have h2M : Rat.QModEq p (((2 : ℚ) ^ M)⁻¹) ((2 : ℚ) ^ a) := by
    simpa [M, Nat.sub_sub_self ha_le] using (qModEq_pow_three_inv_pow hp (k := 2) (a := M)
      (by decide) (by omega) (by omega)).of_dvd (d := p) ⟨p ^ 2, by ring⟩
  have hFactorP : Rat.QModEq p ((2 / (2 : ℚ) ^ M - 1) / 2) (((2 : ℚ) ^ (a + 1) - 1) / 2) := by
    have hMul2 := h2M.mul_left (Rat.isModIntegral_natCast p 2)
    rw [show ((2 : ℕ) : ℚ) * (2 : ℚ) ^ a = (2 : ℚ) ^ (a + 1) by push_cast; rw [pow_succ']] at hMul2
    have hMul2' : Rat.QModEq p (2 / (2 : ℚ) ^ M) ((2 : ℚ) ^ (a + 1)) := by
      simpa [div_eq_mul_inv] using hMul2
    have hHalf : Rat.IsModIntegral p ((2 : ℚ)⁻¹) := by
      rw [← one_div]; exact (Rat.isModIntegral_one p).div_natCast two_ne_zero
        (coprime_of_pos_of_lt_prime hp (by decide : 0 < 2) hp2)
    simpa [div_eq_mul_inv] using (hMul2'.sub (Rat.QModEq.refl p 1)).mul_right hHalf
  have hKum := qModEq_kummer_even_shift ha ⟨r, hr⟩ hp hp5 (by omega)
  have hIntFL : Rat.IsModIntegral p ((2 / (2 : ℚ) ^ M - 1) / 2) := by
    simpa [pow_one] using isModIntegral_two_factor hp hp2 M 1 1
  have hIntBR := ((Rat.isModIntegral_natCast p a).div_natCast (b := a + 1) (by omega)
    (coprime_of_pos_of_lt_prime hp (by omega) (by omega))).mul
    (isModIntegral_bernoulli_of_lt hp (by omega : p - a - 1 < p - 1))
  have hProdP := Rat.QModEq.mul hIntFL hIntBR hFactorP hKum
  have hIntProdR :=
    ((((Rat.isModIntegral_natCast p 2).pow (a + 1)).sub (Rat.isModIntegral_one p)).div_natCast
      two_ne_zero (coprime_of_pos_of_lt_prime hp (by decide : 0 < 2) hp2)).mul hIntBR
  have hLift := qModEq_mul_prime_lift (hProdP.isModIntegral_left hIntProdR) hIntProdR hProdP
  rw [show p * p = p ^ 2 by ring] at hLift; convert hLift using 1; ring

/-! ### Depth-Two Reciprocal Power Sum Modulo $p$ -/

private lemma qModEq_prime_sum_Icc_pow {p E : ℕ} (hp : p.Prime) :
    Rat.QModEq p (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ E)
      (if (p - 1) ∣ E then -1 else 0) := by
  let : Fact p.Prime := ⟨hp⟩
  let rZ : ℤ := if (p - 1) ∣ E then -1 else 0
  rw [show (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ E) =
      ((∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ) ^ E : ℤ) : ℚ) by push_cast; rfl,
    show (if (p - 1) ∣ E then (-1 : ℚ) else 0) = (rZ : ℚ) by
      dsimp only [rZ]; split_ifs <;> norm_num,
    Rat.qModEq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
  have hbij : (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod p) ^ E) = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ E :=
    Finset.sum_bij'
      (fun k hk ↦ Units.mk0 (k : ZMod p) (fun h0 ↦
        (Nat.not_dvd_of_pos_of_lt (Finset.mem_Icc.mp hk).1
          (by have := (Finset.mem_Icc.mp hk).2; have := hp.pos; omega))
          ((ZMod.natCast_eq_zero_iff k p).mp h0)))
      (fun u _ ↦ (u : ZMod p).val) (fun _ _ ↦ Finset.mem_univ _)
      (fun u _ ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr u.ne_zero),
        Nat.le_pred_of_lt (ZMod.val_lt _)⟩)
      (fun k hk ↦ ZMod.val_natCast_of_lt (by
        have := (Finset.mem_Icc.mp hk).2; have := hp.pos; omega))
      (fun u _ ↦ Units.ext (ZMod.natCast_zmod_val _)) (fun _ _ ↦ rfl)
  push_cast; rw [hbij, FiniteField.sum_pow_units, ZMod.card]; dsimp only [rZ]; split_ifs <;> simp

private lemma choose_sub_prime_cast_zmod {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hab : a + b < p) :
    (((p - a).choose b : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ b * (((a + b - 1).choose b : ℕ) : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  induction b with
  | zero => simp
  | succ m ih =>
    apply mul_right_cancel₀ (b := ((m + 1 : ℕ) : ZMod p)) fun h0 ↦
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) (by omega))
        ((ZMod.natCast_eq_zero_iff (m + 1) p).mp h0)
    have hL_cast : (((p - a).choose (m + 1) : ℕ) : ZMod p) * ((m + 1 : ℕ) : ZMod p) =
        (((p - a).choose m : ℕ) : ZMod p) * ((p - a - m : ℕ) : ZMod p) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq (p - a) m)
    have hSubZ : ((p - a - m : ℕ) : ZMod p) = -((a + m : ℕ) : ZMod p) :=
      eq_neg_of_add_eq_zero_left (by
        rw [← Nat.cast_add, show (p - a - m) + (a + m) = p by omega, CharP.cast_eq_zero])
    have hR_nat : (a + m) * (a + m - 1).choose m = (a + m).choose (m + 1) * (m + 1) := by
      simpa [show a + m - 1 + 1 = a + m by omega] using Nat.add_one_mul_choose_eq (a + m - 1) m
    have hR_cast : ((a + m : ℕ) : ZMod p) * (((a + m - 1).choose m : ℕ) : ZMod p) =
        (((a + m).choose (m + 1) : ℕ) : ZMod p) * ((m + 1 : ℕ) : ZMod p) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hR_nat
    rw [hL_cast, ih (by omega), hSubZ, show a + (m + 1) - 1 = a + m by omega]
    calc (-1 : ZMod p) ^ m * (((a + m - 1).choose m : ℕ) : ZMod p) * -((a + m : ℕ) : ZMod p)
        = (-1 : ZMod p) ^ (m + 1) *
            (((a + m : ℕ) : ZMod p) * (((a + m - 1).choose m : ℕ) : ZMod p)) := by
          rw [pow_succ]; ring
      _ = (-1 : ZMod p) ^ (m + 1) * (((a + m).choose (m + 1) : ℕ) : ZMod p) *
            ((m + 1 : ℕ) : ZMod p) := by rw [hR_cast]; ring

private lemma qModEq_prime_choose_sub_div {a b p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : p.Prime)
    (hp_gt : a + b + 1 < p) :
    Rat.QModEq p (-((((p - a).choose b : ℕ) : ℚ) / ((p - a : ℕ) : ℚ)))
      (((-1 : ℚ) ^ b / ((a + b : ℕ) : ℚ)) * (((a + b).choose a : ℕ) : ℚ)) := by
  let : Fact p.Prime := ⟨hp⟩
  set D : ℕ := (p - a) * (a + b)
  have hDC : D.Coprime p := (coprime_of_pos_of_lt_prime hp (by omega) (by omega)).mul_left
    (coprime_of_pos_of_lt_prime hp (by omega) (by omega))
  set N : ℤ := -((((p - a).choose b : ℕ) : ℤ) * ((a + b : ℕ) : ℤ)) -
    (-1 : ℤ) ^ b * (((a + b).choose a : ℕ) : ℤ) * ((p - a : ℕ) : ℤ)
  have hDiff : -((((p - a).choose b : ℕ) : ℚ) / ((p - a : ℕ) : ℚ)) -
      (((-1 : ℚ) ^ b / ((a + b : ℕ) : ℚ)) * (((a + b).choose a : ℕ) : ℚ)) =
      (N : ℚ) / (D : ℚ) := by
    have hpaQ : ((p - a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have habQ : ((a + b : ℕ) : ℚ) ≠ 0 := by positivity
    dsimp only [N, D]; push_cast; field_simp [hpaQ, habQ]
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div (mul_ne_zero (by omega) (by omega)) hDC
    hDiff
  refine ⟨hPair.1, hPair.2 ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hab_cho : (a + b) * (a + b - 1).choose b = (a + b).choose a * a := by
    rw [← Nat.choose_symm (by omega : b ≤ a + b - 1), show a + b - 1 - b = a - 1 by omega]
    simpa [show a + b - 1 + 1 = a + b by omega, show a - 1 + 1 = a by omega] using
      Nat.add_one_mul_choose_eq (a + b - 1) (a - 1)
  have hab_choZ : ((a : ZMod p) + (b : ZMod p)) * (((a + b - 1).choose b : ℕ) : ZMod p) =
      (((a + b).choose a : ℕ) : ZMod p) * (a : ZMod p) := by
    simpa only [Nat.cast_mul, Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod p) hab_cho
  have hpaZ : ((p - a : ℕ) : ZMod p) = -(a : ZMod p) := eq_neg_of_add_eq_zero_left (by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : a ≤ p), CharP.cast_eq_zero])
  dsimp only [N]; push_cast; rw [choose_sub_prime_cast_zmod hp ha (by omega), hpaZ]
  calc -((-1 : ZMod p) ^ b * (((a + b - 1).choose b : ℕ) : ZMod p) *
          ((a : ZMod p) + (b : ZMod p))) -
        (-1 : ZMod p) ^ b * (((a + b).choose a : ℕ) : ZMod p) * -(a : ZMod p)
      = -((-1 : ZMod p) ^ b *
          (((a : ZMod p) + (b : ZMod p)) * (((a + b - 1).choose b : ℕ) : ZMod p))) +
          (-1 : ZMod p) ^ b * (((a + b).choose a : ℕ) : ZMod p) * (a : ZMod p) := by ring
    _ = 0 := by rw [hab_choZ]; ring

/-- Depth-two reciprocal power sum modulo $p$: for any positive integers $a, b \ge 1$ and prime
$p > a + b + 1$,
$\sum_{k_2=1}^{p-1} \Bigl(\sum_{k_1=1}^{k_2-1} \frac{1}{k_1^a}\Bigr) \frac{1}{k_2^b} \equiv
\frac{(-1)^b}{a+b} \binom{a+b}{a} B_{p-a-b} \pmod{p}$. -/
theorem sum_inv_pow_pair_pred_prime {a b p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : p.Prime)
    (hp_gt : a + b + 1 < p) :
    Rat.QModEq p
      (∑ k₂ ∈ Finset.Icc 1 (p - 1),
        (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), ((k₁ : ℚ) ^ a)⁻¹) * ((k₂ : ℚ) ^ b)⁻¹)
      (((-1 : ℚ) ^ b / ((a + b : ℕ) : ℚ)) * (((a + b).choose a : ℕ) : ℚ) *
        bernoulli (p - a - b)) := by
  set A := p - 1 - a
  set B := p - 1 - b
  have hFermat : Rat.QModEq p
      (∑ k₂ ∈ Finset.Icc 1 (p - 1),
        (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), ((k₁ : ℚ) ^ a)⁻¹) * ((k₂ : ℚ) ^ b)⁻¹)
      (∑ k₂ ∈ Finset.Icc 1 (p - 1),
        (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), (k₁ : ℚ) ^ A) * (k₂ : ℚ) ^ B) := by
    refine Rat.QModEq.sum _ fun k₂ hk₂ ↦ ?_
    have hk₂I := Finset.mem_Icc.mp hk₂
    have hInner : Rat.QModEq p (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), ((k₁ : ℚ) ^ a)⁻¹)
        (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), (k₁ : ℚ) ^ A) :=
      Rat.QModEq.sum _ fun k₁ hk₁ ↦ qModEq_prime_inv_pow hp (Finset.mem_Icc.mp hk₁).1
        (by have := (Finset.mem_Icc.mp hk₁).2; omega) (by omega)
    have hIntInnerR : Rat.IsModIntegral p (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), (k₁ : ℚ) ^ A) :=
      Rat.isModIntegral_sum _ _ fun k₁ _ ↦ (Rat.isModIntegral_natCast p k₁).pow A
    exact Rat.QModEq.mul (hInner.isModIntegral_left hIntInnerR)
      ((Rat.isModIntegral_natCast p k₂).pow B) hInner
      (qModEq_prime_inv_pow hp hk₂I.1 hk₂I.2 (a := b) (by omega))
  refine hFermat.trans ?_
  have hSwap : (∑ k₂ ∈ Finset.Icc 1 (p - 1),
        (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), (k₁ : ℚ) ^ A) * (k₂ : ℚ) ^ B) =
      ∑ j ∈ Finset.range (A + 1),
        (bernoulli j * (((A + 1).choose j : ℕ) : ℚ) / ((A + 1 : ℕ) : ℚ)) *
          (∑ k₂ ∈ Finset.Icc 1 (p - 1), (k₂ : ℚ) ^ (A + 1 - j + B)) := by
    have hInnerFaul : ∀ k₂ ∈ Finset.Icc 1 (p - 1),
        (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), (k₁ : ℚ) ^ A) * (k₂ : ℚ) ^ B =
          ∑ j ∈ Finset.range (A + 1),
            (bernoulli j * (((A + 1).choose j : ℕ) : ℚ) / ((A + 1 : ℕ) : ℚ)) *
              (k₂ : ℚ) ^ (A + 1 - j + B) := fun k₂ hk₂ ↦ by
      have hk₂1 : 1 ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
      have hrange : Finset.range k₂ = insert 0 (Finset.Icc 1 (k₂ - 1)) := by
        ext k₁; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [show (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), (k₁ : ℚ) ^ A) = ∑ k₁ ∈ Finset.range k₂, (k₁ : ℚ) ^ A
        by rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add],
        sum_range_pow k₂ A, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; push_cast; ring
    rw [Finset.sum_congr rfl hInnerFaul, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hSwap]
  set j₀ := p - a - b
  have hj₀_mem : j₀ ∈ Finset.range (A + 1) := Finset.mem_range.mpr (by omega)
  have hCollapse : Rat.QModEq p
      (∑ j ∈ Finset.range (A + 1),
        (bernoulli j * (((A + 1).choose j : ℕ) : ℚ) / ((A + 1 : ℕ) : ℚ)) *
          (∑ k₂ ∈ Finset.Icc 1 (p - 1), (k₂ : ℚ) ^ (A + 1 - j + B)))
      (∑ j ∈ Finset.range (A + 1),
        if j = j₀ then -(bernoulli j * (((A + 1).choose j : ℕ) : ℚ) / ((A + 1 : ℕ) : ℚ))
        else 0) := by
    refine Rat.QModEq.sum _ fun j hj ↦ ?_
    have hj_lt : j < A + 1 := Finset.mem_range.mp hj
    have hCoeffInt := ((isModIntegral_bernoulli_of_lt hp (by omega : j < p - 1)).mul
      (Rat.isModIntegral_natCast p ((A + 1).choose j))).div_natCast (b := A + 1) (by omega)
      (coprime_of_pos_of_lt_prime hp (by omega) (by omega))
    have hPowSum := qModEq_prime_sum_Icc_pow hp (E := A + 1 - j + B)
    have hDvdIff : ((p - 1) ∣ (A + 1 - j + B)) ↔ j = j₀ := by
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hEq ↦ ⟨1, by omega⟩⟩
      have hq1 : q = 1 := by
        nlinarith [show 0 < A + 1 - j + B by omega, show A + 1 - j + B < 2 * (p - 1) by omega]
      subst hq1; omega
    have hMul := hPowSum.mul_left hCoeffInt
    split_ifs with hjj₀
    · simpa [hDvdIff.mpr hjj₀] using hMul
    · simpa [show ¬ (p - 1) ∣ (A + 1 - j + B) from fun hd ↦ hjj₀ (hDvdIff.mp hd)] using hMul
  rw [Finset.sum_ite_eq' _ _ _, ite_eq_left hj₀_mem] at hCollapse
  refine hCollapse.trans ?_
  rw [show A + 1 = p - a by omega,
    show (p - a).choose j₀ = (p - a).choose b by
      rw [← Nat.choose_symm (by omega : j₀ ≤ p - a), show p - a - j₀ = b by omega],
    show -(bernoulli j₀ * (((p - a).choose b : ℕ) : ℚ) / ((p - a : ℕ) : ℚ)) =
      (-((((p - a).choose b : ℕ) : ℚ) / ((p - a : ℕ) : ℚ))) * bernoulli j₀ by ring]
  exact (qModEq_prime_choose_sub_div ha hb hp hp_gt).mul_right
    (isModIntegral_bernoulli_of_lt hp (by omega))

end Papers.arxiv_2109_09877
