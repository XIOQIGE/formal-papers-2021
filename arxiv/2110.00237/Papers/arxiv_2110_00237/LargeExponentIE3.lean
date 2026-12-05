module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prapanpong Pongsriiam,
   "Sums of divisors on arithmetic progressions", arXiv:2110.00237v1 (main.tex, 2021-10-01),
   https://arxiv.org/abs/2110.00237v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   or copyright holders is implied. See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.SigmaReal

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Large-Exponent Infinitely Many Sign Changes (IE3) for Divisor Power Sums

This module formalizes Section 2.5 (`|s| > 1`, third case IE3) of Prapanpong Pongsriiam,
*"Sums of divisors on arithmetic progressions"*, `arXiv:2110.00237v1` (`main.tex`, 2021-10-01,
lines 508–560), establishing infinitely many sign changes for $\sigma_s(n) - \sigma_s(n + 1)$
and for $\sigma_s(a n + b) - \sigma_s(a n + d)$ with equal step $a \ge 1$, distinct
$b, d \in \mathbb{N}$, and $\gcd(a, b) = \gcd(a, d) = 1$, for every real exponent $s > 0$.

## Main declarations

* `Papers.arxiv_2110_00237.sigmaReal_prime_pred_gt`: explicit prime threshold
  `1 + Nat.ceil s * 2 ^ (Nat.ceil s + 1) < p` ensuring `sigmaReal s (p - 1) > sigmaReal s p`.
* `Papers.arxiv_2110_00237.sigmaReal_prime_lt_succ`: `sigmaReal s p < sigmaReal s (p + 1)` for
  every prime `p` and `s > 0`.
* `Papers.arxiv_2110_00237.sigmaReal_prime_pred_gt_and_lt_succ`: combined explicit prime
  threshold `sigmaReal s (p - 1) > sigmaReal s p ∧ sigmaReal s p < sigmaReal s (p + 1)`.
* `Papers.arxiv_2110_00237.infinite_sigmaReal_consecutive_sign_changes`: infinitely many sign
  changes between `sigmaReal s n` and `sigmaReal s (n + 1)` for every `s > 0`.
* `Papers.arxiv_2110_00237.infinite_sigmaReal_r_subscript_remark`: companion note verifying that
  the literal subscript variant `sigmaReal s r < sigmaReal (r : ℝ) (r + 1)` also holds for
  infinitely many `r ≥ 1`.
* `Papers.arxiv_2110_00237.infinite_sigmaReal_ap_sign_changes_same_step`: infinitely many sign
  changes between `sigmaReal s (a * n + b)` and `sigmaReal s (a * n + d)` for `s > 0`, `1 ≤ a`,
  `b ≠ d`, and `Nat.Coprime a b`, `Nat.Coprime a d`.

## Source correspondence

Section 2.5 (`|s| > 1`, IE3) of `main.tex` (`arXiv:2110.00237v1`, 2021-10-01, lines 508–560):
* Theorem 2.19: `Papers.arxiv_2110_00237.sigmaReal_prime_pred_gt`,
  `Papers.arxiv_2110_00237.sigmaReal_prime_lt_succ`,
  `Papers.arxiv_2110_00237.sigmaReal_prime_pred_gt_and_lt_succ`,
  `Papers.arxiv_2110_00237.infinite_sigmaReal_consecutive_sign_changes` (together with the
  companion note `Papers.arxiv_2110_00237.infinite_sigmaReal_r_subscript_remark`).
* Theorem 2.20:
  `Papers.arxiv_2110_00237.infinite_sigmaReal_ap_sign_changes_same_step`.

## Formalization notes

In the displayed conclusion of Theorem 2.19 (`main.tex`, line 511), the subscript reads
$\sigma_r(r + 1)$ instead of $\sigma_s(r + 1)$, whereas line 509 and line 525 prove
$\sigma_s(p) < \sigma_s(p + 1)$. Both forms are proved in this module.
-/

public section

namespace Papers.arxiv_2110_00237

open ArithmeticFunction

section Helpers

private lemma one_add_rpow_lt_one_add_rpow_neg {s x : ℝ} (hs : 0 < s) (hx0 : 0 ≤ x)
    {q : ℕ} (hq : 2 ≤ q)
    (hx : (Nat.ceil s : ℝ) * x < ((q : ℝ) ^ (Nat.ceil s + 1))⁻¹) :
    (1 + x) ^ s < 1 + (q : ℝ) ^ (-s) := by
  set k : ℕ := Nat.ceil s
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr hs
  have hs_le : s ≤ (k : ℝ) := Nat.le_ceil s
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq_one_lt : (1 : ℝ) < (q : ℝ) := by linarith
  set r : ℝ := ((q : ℝ) ^ (k + 1))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (pow_pos hq_pos _)
  have hr_lt_one : r < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq_one_lt (by omega))
  have hpow_le : (1 + x) ^ s ≤ (1 + x) ^ k := by
    calc (1 + x) ^ s
        ≤ (1 + x) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs_le
      _ = (1 + x) ^ k := Real.rpow_natCast (1 + x) k
  have hbinom : (1 + x) ^ k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * x ^ j := by
    rw [add_comm 1 x, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_comm]
  have hchoose_le : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * x ^ j ≤
      ∑ j ∈ Finset.range (k + 1), ((k : ℝ) * x) ^ j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_pow k j) (pow_nonneg hx0 j)
  have hsum_lt : ∑ j ∈ Finset.range (k + 1), ((k : ℝ) * x) ^ j <
      ∑ j ∈ Finset.range (k + 1), r ^ j := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    · exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) hx0) hx.le j
    · simpa using hx
  have hgeom_lt : ∑ j ∈ Finset.range (k + 1), r ^ j < (1 - r)⁻¹ := by
    rw [geom_sum_eq hr_lt_one.ne]
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt_one
    have hrk : 0 < r ^ (k + 1) := pow_pos hr_pos _
    calc (r ^ (k + 1) - 1) / (r - 1)
        = (1 - r ^ (k + 1)) / (1 - r) := by rw [← neg_div_neg_eq]; ring_nf
      _ < 1 / (1 - r) := div_lt_div_of_pos_right (by linarith) h1r
      _ = (1 - r)⁻¹ := one_div (1 - r)
  have hq_pow_gt_one : 1 < (q : ℝ) ^ (k + 1) := one_lt_pow₀ hq_one_lt (by omega)
  have hinv_eq : (1 - r)⁻¹ = 1 + 1 / ((q : ℝ) ^ (k + 1) - 1) := by
    have hq_ne : (q : ℝ) ^ (k + 1) ≠ 0 := (pow_pos hq_pos _).ne'
    have hsub_ne : (q : ℝ) ^ (k + 1) - 1 ≠ 0 := sub_ne_zero.mpr hq_pow_gt_one.ne'
    have h1r_ne : 1 - r ≠ 0 := (sub_pos.mpr hr_lt_one).ne'
    dsimp [r]
    field_simp
    ring
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hq_pos k
  have hqk_le : (q : ℝ) ^ k ≤ (q : ℝ) ^ (k + 1) - 1 := by
    have hqk_ge_two : (2 : ℝ) ≤ (q : ℝ) ^ k := by
      calc (2 : ℝ) ≤ (q : ℝ) := hq_real
        _ = (q : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℝ) ^ k := pow_le_pow_right₀ hq_one_lt.le hk_pos
    have hq_sub : (1 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    have hmul : (q : ℝ) ^ k * 1 ≤ (q : ℝ) ^ k * ((q : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hq_sub hqk_pos.le
    rw [pow_succ]
    linarith
  have hdiv_le_qk : 1 + 1 / ((q : ℝ) ^ (k + 1) - 1) ≤ 1 + 1 / (q : ℝ) ^ k := by
    gcongr
  have hqk_le_neg : 1 + 1 / (q : ℝ) ^ k ≤ 1 + (q : ℝ) ^ (-s) := by
    have hpow_qs : (q : ℝ) ^ s ≤ (q : ℝ) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq_one_lt.le hs_le
    have hqs_pos : 0 < (q : ℝ) ^ s := Real.rpow_pos_of_pos hq_pos s
    rw [Real.rpow_neg hq_pos.le, ← one_div]
    gcongr
  linarith

private lemma sigmaReal_prime_lt_sub_of_dvd {s : ℝ} (hs : 0 < s) {p ℓ q : ℕ}
    (hp : p.Prime) (hℓ : 1 ≤ ℓ) (hq : 2 ≤ q) (hdvd : q ∣ p - ℓ)
    (hp_gt : ℓ + ℓ * Nat.ceil s * q ^ (Nat.ceil s + 1) < p) :
    sigmaReal s p < sigmaReal s (p - ℓ) := by
  set k : ℕ := Nat.ceil s
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr hs
  have hq2_le : q ^ 2 ≤ q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2q_le : 2 * q ≤ q ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right q hq
  have hk_mul_ge : 1 ≤ ℓ * k := Nat.mul_pos hℓ hk_pos
  have h2q_lt_sub : 2 * q < p - ℓ := by
    have h1 : 2 * q ≤ ℓ * k * q ^ (k + 1) := by
      calc 2 * q ≤ q ^ 2 := h2q_le
        _ ≤ q ^ (k + 1) := hq2_le
        _ = 1 * q ^ (k + 1) := (one_mul _).symm
        _ ≤ ℓ * k * q ^ (k + 1) := Nat.mul_le_mul_right _ hk_mul_ge
    omega
  have hℓ_lt_p : ℓ < p := by omega
  have hsub_pos : 0 < p - ℓ := by omega
  set m : ℕ := (p - ℓ) / q
  have hqm : q * m = p - ℓ := Nat.mul_div_cancel' hdvd
  have hm_gt_two : 2 < m := by
    by_contra! hm2
    have hqm_le : q * m ≤ q * 2 := Nat.mul_le_mul_left q hm2
    omega
  have hm_lt_sub : m < p - ℓ := by
    rw [← hqm]
    exact lt_mul_of_one_lt_left (by omega) (by omega : 1 < q)
  have hsub_mem : ({1, m, p - ℓ} : Finset ℕ) ⊆ (p - ℓ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr hsub_pos.ne'
    · exact Nat.mem_divisors.mpr ⟨⟨q, by rw [← hqm, mul_comm]⟩, hsub_pos.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hsub_pos.ne'⟩
  have hsum_three : 1 + (m : ℝ) ^ s + ((p - ℓ : ℕ) : ℝ) ^ s ≤ sigmaReal s (p - ℓ) := by
    have h1_not : (1 : ℕ) ∉ ({m, p - ℓ} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hm_not : m ∉ ({p - ℓ} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    rw [sigmaReal_def]
    calc (1 : ℝ) + (m : ℝ) ^ s + ((p - ℓ : ℕ) : ℝ) ^ s
        = ∑ d ∈ ({1, m, p - ℓ} : Finset ℕ), (d : ℝ) ^ s := by
          rw [Finset.sum_insert h1_not, Finset.sum_insert hm_not, Finset.sum_singleton]
          simp [add_assoc]
      _ ≤ ∑ d ∈ (p - ℓ).divisors, (d : ℝ) ^ s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_mem fun _ _ _ ↦ by positivity
  have hsub_real_pos : (0 : ℝ) < ((p - ℓ : ℕ) : ℝ) := by exact_mod_cast hsub_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hx_lt : (k : ℝ) * ((ℓ : ℝ) / ((p - ℓ : ℕ) : ℝ)) < ((q : ℝ) ^ (k + 1))⁻¹ := by
    have hnat : k * ℓ * q ^ (k + 1) < p - ℓ := by
      have hmul : k * ℓ = ℓ * k := mul_comm k ℓ
      rw [hmul]
      omega
    have hreal : (k : ℝ) * (ℓ : ℝ) * (q : ℝ) ^ (k + 1) < ((p - ℓ : ℕ) : ℝ) := by
      have hcast := (Nat.cast_lt (α := ℝ)).mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ (k + 1) := pow_pos hq_pos _
    rw [← mul_div_assoc, div_lt_iff₀ hsub_real_pos]
    calc (k : ℝ) * (ℓ : ℝ)
        < ((p - ℓ : ℕ) : ℝ) / (q : ℝ) ^ (k + 1) := (lt_div_iff₀ hqpow_pos).mpr hreal
      _ = ((q : ℝ) ^ (k + 1))⁻¹ * ((p - ℓ : ℕ) : ℝ) := by rw [div_eq_inv_mul]
  have hrpow_lt : (1 + (ℓ : ℝ) / ((p - ℓ : ℕ) : ℝ)) ^ s < 1 + (q : ℝ) ^ (-s) :=
    one_add_rpow_lt_one_add_rpow_neg hs (by positivity) hq hx_lt
  have hfrac_eq : 1 + (ℓ : ℝ) / ((p - ℓ : ℕ) : ℝ) = (p : ℝ) / ((p - ℓ : ℕ) : ℝ) := by
    have hadd : ((p - ℓ : ℕ) : ℝ) + (ℓ : ℝ) = (p : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hℓ_lt_p.le
    rw [one_add_div hsub_real_pos.ne', hadd]
  rw [hfrac_eq, Real.div_rpow (Nat.cast_nonneg p) hsub_real_pos.le] at hrpow_lt
  have hsub_rpow_pos : 0 < ((p - ℓ : ℕ) : ℝ) ^ s := Real.rpow_pos_of_pos hsub_real_pos s
  have hp_rpow_lt : (p : ℝ) ^ s < ((p - ℓ : ℕ) : ℝ) ^ s * (1 + (q : ℝ) ^ (-s)) := by
    have hmul := mul_lt_mul_of_pos_left hrpow_lt hsub_rpow_pos
    rwa [mul_div_cancel₀ _ hsub_rpow_pos.ne'] at hmul
  have hm_rpow_eq : ((p - ℓ : ℕ) : ℝ) ^ s * (q : ℝ) ^ (-s) = (m : ℝ) ^ s := by
    have hqm_real : ((p - ℓ : ℕ) : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hqm.symm
    rw [Real.rpow_neg hq_pos.le, ← div_eq_mul_inv,
      ← Real.div_rpow hsub_real_pos.le hq_pos.le, hqm_real,
      mul_div_cancel_left₀ _ hq_pos.ne']
  rw [mul_add, mul_one, hm_rpow_eq] at hp_rpow_lt
  rw [sigmaReal_prime s hp]
  linarith

private lemma sigmaReal_prime_lt_of_lt {s : ℝ} (hs : 0 < s) {p n : ℕ}
    (hp : p.Prime) (hpn : p < n) :
    sigmaReal s p < sigmaReal s n := by
  have hn1 : 1 < n := hp.one_lt.trans hpn
  have hn0 : n ≠ 0 := by omega
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr hn0
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
  have hsum : 1 + (n : ℝ) ^ s ≤ sigmaReal s n := by
    rw [sigmaReal_def]
    calc (1 : ℝ) + (n : ℝ) ^ s
        = ∑ d ∈ ({1, n} : Finset ℕ), (d : ℝ) ^ s := by
          rw [Finset.sum_pair hn1.ne]
          simp
      _ ≤ ∑ d ∈ n.divisors, (d : ℝ) ^ s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hrpow : (p : ℝ) ^ s < (n : ℝ) ^ s :=
    Real.rpow_lt_rpow (Nat.cast_nonneg p) (Nat.cast_lt.mpr hpn) hs
  rw [sigmaReal_prime s hp]
  linarith

end Helpers

/-! ### Consecutive Sign Changes Beyond a Prime Threshold -/

section Consecutive

/-- For any `s > 0` and prime `p > 1 + ⌈s⌉ * 2 ^ (⌈s⌉ + 1)`,
`sigmaReal s (p - 1) > sigmaReal s p`. -/
theorem sigmaReal_prime_pred_gt {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime)
    (hp_gt : 1 + Nat.ceil s * 2 ^ (Nat.ceil s + 1) < p) :
    sigmaReal s (p - 1) > sigmaReal s p := by
  have hk_pos : 1 ≤ Nat.ceil s := Nat.ceil_pos.mpr hs
  have hfour_le : 4 ≤ 2 ^ (Nat.ceil s + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (Nat.ceil s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp_gt_five : 5 < p := by
    have hmul : 4 ≤ Nat.ceil s * 2 ^ (Nat.ceil s + 1) :=
      le_trans hfour_le (Nat.le_mul_of_pos_left _ hk_pos)
    omega
  have hp_ne_two : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd.resolve_left hp_ne_two)
  have hdvd : 2 ∣ p - 1 := by omega
  have hp_gt' : 1 + 1 * Nat.ceil s * 2 ^ (Nat.ceil s + 1) < p := by
    simpa only [one_mul] using hp_gt
  exact sigmaReal_prime_lt_sub_of_dvd hs hp le_rfl (by omega) hdvd hp_gt'

/-- For every `s > 0` and every prime `p`, `sigmaReal s p < sigmaReal s (p + 1)`. -/
theorem sigmaReal_prime_lt_succ {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    sigmaReal s p < sigmaReal s (p + 1) :=
  sigmaReal_prime_lt_of_lt hs hp (Nat.lt_succ_self p)

/-- Combined explicit prime threshold: for any `s > 0` and prime
`p > 1 + ⌈s⌉ * 2 ^ (⌈s⌉ + 1)`, both `sigmaReal s (p - 1) > sigmaReal s p` and
`sigmaReal s p < sigmaReal s (p + 1)` hold. -/
theorem sigmaReal_prime_pred_gt_and_lt_succ {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime)
    (hp_gt : 1 + Nat.ceil s * 2 ^ (Nat.ceil s + 1) < p) :
    sigmaReal s (p - 1) > sigmaReal s p ∧ sigmaReal s p < sigmaReal s (p + 1) :=
  ⟨sigmaReal_prime_pred_gt hs hp hp_gt, sigmaReal_prime_lt_succ hs hp⟩

/-- For every `s > 0`, there exist infinitely many `m ≥ 1` with
`sigmaReal s m > sigmaReal s (m + 1)` and infinitely many `r ≥ 1` with
`sigmaReal s r < sigmaReal s (r + 1)`. (Note: the source text writes `\sigma_r(r+1)` in
place of `\sigma_s(r+1)` in the displayed conclusion; the intended exponent `s` is
formalized here.) -/
theorem infinite_sigmaReal_consecutive_sign_changes {s : ℝ} (hs : 0 < s) :
    {m : ℕ | 1 ≤ m ∧ sigmaReal s m > sigmaReal s (m + 1)}.Infinite ∧
      {r : ℕ | 1 ≤ r ∧ sigmaReal s r < sigmaReal s (r + 1)}.Infinite := by
  refine ⟨?_, ?_⟩
  · rw [Set.infinite_iff_exists_gt]
    intro N
    set B : ℕ := max (N + 1) (1 + Nat.ceil s * 2 ^ (Nat.ceil s + 1))
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (B + 1)
    have hp_gt_N : N + 1 < p := (le_max_left _ _).trans_lt hp_ge
    have hp_gt : 1 + Nat.ceil s * 2 ^ (Nat.ceil s + 1) < p :=
      (le_max_right _ _).trans_lt hp_ge
    have hpred_gt : sigmaReal s (p - 1) > sigmaReal s p :=
      sigmaReal_prime_pred_gt hs hp hp_gt
    have hp_sub_add : p - 1 + 1 = p := by omega
    refine ⟨p - 1, ⟨by omega, ?_⟩, by omega⟩
    simpa only [hp_sub_add] using hpred_gt
  · rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨r, hr_ge, hr⟩ := Nat.exists_infinite_primes (N + 1)
    exact ⟨r, ⟨hr.one_lt.le, sigmaReal_prime_lt_succ hs hr⟩, by omega⟩

/-- Companion note on the literal subscript `\sigma_r(r+1)` occurring in the displayed
conclusion of the consecutive sign-change theorem: for every `s : ℝ`, there also exist
infinitely many `r ≥ 1` with `sigmaReal s r < sigmaReal (r : ℝ) (r + 1)`. -/
theorem infinite_sigmaReal_r_subscript_remark (s : ℝ) :
    {r : ℕ | 1 ≤ r ∧ sigmaReal s r < sigmaReal (r : ℝ) (r + 1)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨r, hr_ge, hr⟩ := Nat.exists_infinite_primes (max N (Nat.ceil s) + 1)
  have hr_gt_N : N < r := (le_max_left N (Nat.ceil s)).trans_lt hr_ge
  have hr_ge_ceil : Nat.ceil s ≤ r := ((le_max_right N (Nat.ceil s)).trans_lt hr_ge).le
  have hs_le_r : s ≤ (r : ℝ) := (Nat.le_ceil s).trans (by exact_mod_cast hr_ge_ceil)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hmono : sigmaReal s r ≤ sigmaReal (r : ℝ) r := sigmaReal_mono_left hs_le_r r
  have hlt : sigmaReal (r : ℝ) r < sigmaReal (r : ℝ) (r + 1) :=
    sigmaReal_prime_lt_succ hr_pos hr
  exact ⟨r, ⟨hr.one_lt.le, hmono.trans_lt hlt⟩, hr_gt_N⟩

end Consecutive

/-! ### Infinitely Many Sign Changes on Equal-Step Arithmetic Progressions -/

section EqualStepAP

private lemma infinite_sigmaReal_ap_sign_changes_of_lt {s : ℝ} (hs : 0 < s)
    {a b d : ℕ} (ha : 1 ≤ a) (hbd : b < d) (hab : Nat.Coprime a b)
    (had : Nat.Coprime a d) :
    {m : ℕ | 1 ≤ m ∧ sigmaReal s (a * m + b) < sigmaReal s (a * m + d)}.Infinite ∧
      {n : ℕ | 1 ≤ n ∧ sigmaReal s (a * n + b) > sigmaReal s (a * n + d)}.Infinite := by
  refine ⟨?_, ?_⟩
  · rw [Set.infinite_iff_exists_gt]
    intro N
    have ha0 : a ≠ 0 := by omega
    obtain ⟨p, hp_gt, hp, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (a * N + b) ha0 hab.symm
    have hbp : b ≤ p := by omega
    have hdvd : a ∣ p - b := (Nat.modEq_iff_dvd' hbp).mp hp_mod.symm
    set m : ℕ := (p - b) / a
    have ham : a * m = p - b := Nat.mul_div_cancel' hdvd
    have hamb : a * m + b = p := by omega
    have hm_gt : N < m := by
      have hm_mul : a * N < a * m := by omega
      exact Nat.lt_of_mul_lt_mul_left hm_mul
    have hp_lt_d : p < a * m + d := by omega
    refine ⟨m, ⟨by omega, ?_⟩, hm_gt⟩
    rw [hamb]
    exact sigmaReal_prime_lt_of_lt hs hp hp_lt_d
  · rw [Set.infinite_iff_exists_gt]
    intro N
    set ℓ : ℕ := d - b
    have hℓ : 1 ≤ ℓ := by omega
    set k : ℕ := Nat.ceil s
    obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (a * ℓ + 1)
    have ha_lt_q : a < q := by
      have ha_le : a ≤ a * ℓ := Nat.le_mul_of_pos_right a hℓ
      omega
    have hℓ_lt_q : ℓ < q := by
      have hℓ_le : ℓ ≤ a * ℓ := Nat.le_mul_of_pos_left ℓ ha
      omega
    have hqa : q.Coprime a := by
      refine hq.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hle : q ≤ a := Nat.le_of_dvd ha hdvd
      omega
    have hqℓ : q.Coprime ℓ := by
      refine hq.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hle : q ≤ ℓ := Nat.le_of_dvd hℓ hdvd
      omega
    have hu : IsUnit (ℓ : ZMod q) := (ZMod.isUnit_iff_coprime ℓ q).mpr hqℓ.symm
    have hv : IsUnit (d : ZMod a) := (ZMod.isUnit_iff_coprime d a).mpr had.symm
    let e := ZMod.chineseRemainder hqa
    let x₀ : ZMod (q * a) := e.symm ((ℓ : ZMod q), (d : ZMod a))
    have hx₀ : IsUnit x₀ := by
      obtain ⟨u', hu'⟩ := hu
      obtain ⟨v', hv'⟩ := hv
      have huv : IsUnit ((ℓ : ZMod q), (d : ZMod a)) := by
        refine ⟨⟨((u' : ZMod q), (v' : ZMod a)),
          (((u'⁻¹ : (ZMod q)ˣ) : ZMod q), ((v'⁻¹ : (ZMod a)ˣ) : ZMod a)),
          by simp, by simp⟩, ?_⟩
        ext <;> simp [hu', hv']
      exact huv.map e.symm.toRingHom
    have hqa_ne : NeZero (q * a) := ⟨Nat.mul_ne_zero hq.ne_zero (by omega)⟩
    obtain ⟨p, hp_gt, hp, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_eq_mod hx₀ (max (a * N + d) (ℓ + ℓ * k * q ^ (k + 1)))
    have he_p : e (p : ZMod (q * a)) = ((ℓ : ZMod q), (d : ZMod a)) := by
      dsimp [x₀] at hp_mod
      rw [hp_mod, e.apply_symm_apply]
    have hp_q : p ≡ ℓ [MOD q] := by
      have hfst : (p : ZMod q) = (ℓ : ZMod q) := by
        have h := congrArg Prod.fst he_p
        simpa [map_natCast] using h
      exact (ZMod.natCast_eq_natCast_iff p ℓ q).mp hfst
    have hp_a : p ≡ d [MOD a] := by
      have hsnd : (p : ZMod a) = (d : ZMod a) := by
        have h := congrArg Prod.snd he_p
        simpa [map_natCast] using h
      exact (ZMod.natCast_eq_natCast_iff p d a).mp hsnd
    have hp_gt_d : a * N + d < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
    have hp_gt_ℓ : ℓ + ℓ * k * q ^ (k + 1) < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
    have hdvd_a : a ∣ p - d := (Nat.modEq_iff_dvd' (by omega : d ≤ p)).mp hp_a.symm
    have hdvd_q : q ∣ p - ℓ := (Nat.modEq_iff_dvd' (by omega : ℓ ≤ p)).mp hp_q.symm
    set n : ℕ := (p - d) / a
    have han : a * n = p - d := Nat.mul_div_cancel' hdvd_a
    have hand : a * n + d = p := by omega
    have hanb : a * n + b = p - ℓ := by omega
    have hn_gt : N < n := by
      have hn_mul : a * N < a * n := by omega
      exact Nat.lt_of_mul_lt_mul_left hn_mul
    refine ⟨n, ⟨by omega, ?_⟩, hn_gt⟩
    rw [hanb, hand]
    exact sigmaReal_prime_lt_sub_of_dvd hs hp hℓ hq.two_le hdvd_q hp_gt_ℓ

/-- For every `s > 0`, integer step `a ≥ 1`, and distinct nonnegative integers `b ≠ d` with
`Nat.Coprime a b` and `Nat.Coprime a d`, both `{m | 1 ≤ m ∧ sigmaReal s (a * m + b) <
sigmaReal s (a * m + d)}` and `{n | 1 ≤ n ∧ sigmaReal s (a * n + b) > sigmaReal s (a * n + d)}`
are infinite. -/
theorem infinite_sigmaReal_ap_sign_changes_same_step {s : ℝ} (hs : 0 < s)
    {a b d : ℕ} (ha : 1 ≤ a) (hbd : b ≠ d) (hab : Nat.Coprime a b)
    (had : Nat.Coprime a d) :
    {m : ℕ | 1 ≤ m ∧ sigmaReal s (a * m + b) < sigmaReal s (a * m + d)}.Infinite ∧
      {n : ℕ | 1 ≤ n ∧ sigmaReal s (a * n + b) > sigmaReal s (a * n + d)}.Infinite := by
  rcases lt_or_gt_of_ne hbd with hlt | hgt
  · exact infinite_sigmaReal_ap_sign_changes_of_lt hs ha hlt hab had
  · exact (infinite_sigmaReal_ap_sign_changes_of_lt hs ha hgt had hab).symm

end EqualStepAP

end Papers.arxiv_2110_00237
