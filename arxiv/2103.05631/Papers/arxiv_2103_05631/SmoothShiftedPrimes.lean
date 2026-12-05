module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2103_05631.SelbergShiftedSieve

/-!
# Smooth Shifted Primes and Balanced Dyadic Prime Products

This module combines Chebyshev's $\theta$-estimates with the two-dimensional Selberg upper-bound
sieve (`Papers.«arxiv-2103.05631».SelbergShiftedSieve`) to prove unconditionally under standard
Lean axioms that for all sufficiently large $d$, at least $\frac{1}{10} d / \log d$ primes
$q \in (d/4, d]$ have $q - 1$ being $d^{1 - 10^{-7}}$-smooth. It then extracts a single dyadic
bucket of balanced 2-factorizations $q_i - 1 = a_i b_i$ whose product $M = \prod_i q_i$ lies in
$[2N, 2 d N]$.

## Main results

* `card_primes_Ioc_quarter_ge`: Chebyshev lower bound on primes in $(d/4, d]$.
* `card_smooth_shifted_primes_ge`: lower bound on $d^{1 - 10^{-7}}$-smooth shifted primes in
  $(d/4, d]$.
* `exists_balanced_smooth_shifted_prime_product`: dyadic bucket of distinct primes
  $q_0, \dots, q_{k-1} \in (d/4, d]$ with balanced factorizations $q_i - 1 = a_i b_i$ and product
  $M \in [2N, 2 d N]$.
-/

public section

namespace Papers.arxiv_2103_05631

open Finset Nat
open scoped BigOperators

section ChebyshevQuarter

/-- For every `d ≥ 10 ^ 8`, the interval `(d / 4, d]` contains at least
`(1 / 6) * d / log d` prime numbers. -/
theorem card_primes_Ioc_quarter_ge {d : ℕ} (hd : 10 ^ 8 ≤ d) :
    (d : ℝ) / (6 * Real.log (d : ℝ)) ≤
      (((Ioc (d / 4) d).filter Nat.Prime).card : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hdisj : Disjoint (Nat.primesLE (d / 4)) ((Ioc (d / 4) d).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hle : p ≤ d / 4 := (Nat.mem_primesLE.mp hp1).1
    have hgt : d / 4 < p := (mem_Ioc.mp (mem_filter.mp hp2).1).1
    omega
  have hunion : Nat.primesLE d = Nat.primesLE (d / 4) ∪ (Ioc (d / 4) d).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, mem_union, mem_filter, mem_Ioc]
    by_cases hp : p.Prime
    · simp [hp]; omega
    · simp [hp]
  have hdiff : Chebyshev.theta (d : ℝ) - Chebyshev.theta ((d / 4 : ℕ) : ℝ) =
      ∑ p ∈ (Ioc (d / 4) d).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log d, Chebyshev.theta_eq_sum_primesLE_log (d / 4),
      hunion, sum_union hdisj]
    ring
  have hsum_le : ∑ p ∈ (Ioc (d / 4) d).filter Nat.Prime, Real.log (p : ℝ) ≤
      (((Ioc (d / 4) d).filter Nat.Prime).card : ℝ) * Real.log (d : ℝ) := by
    calc ∑ p ∈ (Ioc (d / 4) d).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Ioc (d / 4) d).filter Nat.Prime, Real.log (d : ℝ) := by
          refine sum_le_sum fun p hp ↦ Real.log_le_log ?_ ?_
          · exact_mod_cast (mem_filter.mp hp).2.pos
          · exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
      _ = (((Ioc (d / 4) d).filter Nat.Prime).card : ℝ) * Real.log (d : ℝ) := by
          simp
  have hth_hi : Chebyshev.theta ((d / 4 : ℕ) : ℝ) ≤ (Real.log 2 / 2) * (d : ℝ) := by
    have h1 := Chebyshev.theta_le_log4_mul_x (x := ((d / 4 : ℕ) : ℝ)) (by positivity)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hq : ((d / 4 : ℕ) : ℝ) ≤ (d : ℝ) / 4 := by
      have : 4 * (d / 4) ≤ d := Nat.mul_div_le d 4
      have hcast : (4 : ℝ) * ((d / 4 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
      linarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [h4] at h1
    nlinarith
  have hth_lo : (d : ℝ) * Real.log 2 - Real.log ((d : ℝ) + 1) -
      2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) ≤ Chebyshev.theta (d : ℝ) :=
    Chebyshev.theta_ge d
  have herr_le : Real.log ((d : ℝ) + 1) + 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) ≤
      (d : ℝ) / 6 := by
    have hlog_d1 : Real.log ((d : ℝ) + 1) ≤ 2 * Real.log (d : ℝ) := by
      have h1 : (d : ℝ) + 1 ≤ (d : ℝ) ^ 2 := by nlinarith
      calc Real.log ((d : ℝ) + 1) ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log (by positivity) h1
        _ = 2 * Real.log (d : ℝ) := by rw [Real.log_pow]; norm_num
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have hlog_rpow : Real.log (d : ℝ) ≤ 4 * (d : ℝ) ^ (1 / 4 : ℝ) := by
      have h := log_le_rpow_div' hd_pos (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hd14_ge100 : (100 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : ((100 : ℝ) ^ (4 : ℕ)) ≤ (d : ℝ) := by
        norm_num
        exact_mod_cast hd
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (100 : ℝ) 4, ← Real.rpow_mul (by positivity)] at h2
      norm_num at h2
      exact h2
    have hprod_pow : Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) =
      (d : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
      norm_num
    have hterm : 3 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) ≤ (d : ℝ) / 6 := by
      have h1 : 3 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) ≤
          12 * (Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) := by
        nlinarith [Real.sqrt_nonneg (d : ℝ)]
      have h2 : 12 * (Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) * 100 ≤
          12 * (Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) * (d : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hd14_ge100 (by positivity)
      have h3 : 12 * (Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) * (d : ℝ) ^ (1 / 4 : ℝ) =
          12 * (d : ℝ) := by
        calc 12 * (Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) * (d : ℝ) ^ (1 / 4 : ℝ)
            = 12 * (Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = 12 * (d : ℝ) := by rw [hprod_pow]
      linarith
    nlinarith
  have hlb : (d : ℝ) / 6 ≤
      (((Ioc (d / 4) d).filter Nat.Prime).card : ℝ) * Real.log (d : ℝ) := by
    have hlog2 := log_two_gt_two_thirds
    have hdl : (d : ℝ) / 3 ≤ (d : ℝ) * Real.log 2 / 2 := by nlinarith
    linarith [hdiff, hsum_le, hth_hi, hth_lo, herr_le]
  rw [div_le_iff₀ (by positivity : 0 < 6 * Real.log (d : ℝ))]
  linarith

end ChebyshevQuarter

/-! ### 3. Two-dimensional Selberg upper-bound sieve for `n (m n + 1)` -/


section SmoothShiftedPrimesCount

/-- Elementary bound `∑_{m=1}^Y (1 / m) * (m / φ(m))^2 ≤ 405 * (log Y + 1)`. -/
private lemma sum_inv_mul_div_totient_sq_le {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ m ∈ Icc 1 Y, (1 / (m : ℝ)) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 ≤
      405 * (Real.log (Y : ℝ) + 1) := by
  have hterm : ∀ m ∈ Icc 1 Y,
      ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 ≤
        ∑ e ∈ m.divisors.filter Squarefree,
          ((6 : ℝ) ^ e.primeFactors.card) / (e : ℝ) := by
    intro m hm
    have hm_pos : 0 < m := (mem_Icc.mp hm).1
    have htot_pos : 0 < Nat.totient m := Nat.totient_pos.mpr hm_pos
    have heuler : (m : ℝ) / (Nat.totient m : ℝ) =
        ∏ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      have h1 := Nat.totient_mul_prod_primeFactors m
      have h1r : (Nat.totient m : ℝ) * ∏ p ∈ m.primeFactors, (p : ℝ) =
          (m : ℝ) * ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
        have hcast : ((Nat.totient m * ∏ p ∈ m.primeFactors, p : ℕ) : ℝ) =
            ((m * ∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at hcast
        convert hcast using 2
        refine prod_congr rfl fun p hp ↦ ?_
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
      have hden1 : (∏ p ∈ m.primeFactors, ((p : ℝ) - 1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
          have := (Nat.prime_of_mem_primeFactors hp).two_le
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
          linarith
      rw [Finset.prod_div_distrib, div_eq_div_iff (by exact_mod_cast htot_pos.ne') hden1]
      linarith
    rw [heuler, ← Finset.prod_pow]
    have hprod_le : ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤
        ∏ p ∈ m.primeFactors, (1 + 6 / (p : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      rw [div_pow, show (1 : ℝ) + 6 / (p : ℝ) = ((p : ℝ) + 6) / (p : ℝ) by
        field_simp [(by linarith : (p : ℝ) ≠ 0)]]
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
      nlinarith
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_one_add]
    refine Finset.sum_bij (fun S _ ↦ ∏ p ∈ S, p) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_powerset] at hS
      have hpr : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hS hp)
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hm_pos.ne'⟩, ?_⟩
      · calc ∏ p ∈ S, p ∣ ∏ p ∈ m.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hS
          _ ∣ m := Nat.prod_primeFactors_dvd m
      · exact Finset.squarefree_prod_of_pairwise_isCoprime
          (fun p hp q hq hpq e hep heq ↦
            Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one
              (((Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hpq) ▸ Nat.dvd_gcd hep heq)))
          fun p hp ↦ (hpr p hp).squarefree
    · intro S₁ hS₁ S₂ hS₂ heq
      have hpr1 : ∀ p ∈ S₁, p.Prime := fun p hp ↦
        Nat.prime_of_mem_primeFactors (mem_powerset.mp hS₁ hp)
      have hpr2 : ∀ p ∈ S₂, p.Prime := fun p hp ↦
        Nat.prime_of_mem_primeFactors (mem_powerset.mp hS₂ hp)
      rw [← Nat.primeFactors_prod hpr1, heq, Nat.primeFactors_prod hpr2]
    · intro e he
      simp only [mem_filter, Nat.mem_divisors] at he
      refine ⟨e.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono he.1.1 hm_pos.ne'),
        Nat.prod_primeFactors_of_squarefree he.2⟩
    · intro S hS
      have hpr : ∀ p ∈ S, p.Prime := fun p hp ↦
        Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hp)
      rw [Nat.primeFactors_prod hpr, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  have hstep1 : ∑ m ∈ Icc 1 Y, (1 / (m : ℝ)) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 ≤
      ∑ m ∈ Icc 1 Y, ∑ e ∈ (Icc 1 Y).filter Squarefree,
        if e ∣ m then ((6 : ℝ) ^ e.primeFactors.card) / ((m : ℝ) * (e : ℝ)) else 0 := by
    refine sum_le_sum fun m hm ↦ ?_
    refine (mul_le_mul_of_nonneg_left (hterm m hm) (by positivity)).trans_eq ?_
    rw [mul_sum, ← sum_filter]
    have hset : m.divisors.filter Squarefree =
        ((Icc 1 Y).filter Squarefree).filter (fun e ↦ e ∣ m) := by
      ext e
      simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      have hm1 := (mem_Icc.mp hm).1
      have hmY := (mem_Icc.mp hm).2
      constructor
      · rintro ⟨⟨hem, _⟩, hesq⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hem (by omega),
          (Nat.le_of_dvd (by omega) hem).trans hmY⟩, hesq⟩, hem⟩
      · rintro ⟨⟨_, hesq⟩, hem⟩
        exact ⟨⟨hem, by omega⟩, hesq⟩
    rw [hset]
    refine sum_congr rfl fun e _ ↦ by ring
  refine hstep1.trans ?_
  rw [sum_comm]
  have hinner : ∀ e ∈ (Icc 1 Y).filter Squarefree,
      (∑ m ∈ Icc 1 Y,
        if e ∣ m then ((6 : ℝ) ^ e.primeFactors.card) / ((m : ℝ) * (e : ℝ)) else 0) ≤
      ((6 : ℝ) ^ e.primeFactors.card / ((e : ℝ) ^ 2)) * (Real.log (Y : ℝ) + 1) := by
    intro e he
    have he_pos : 0 < e := (mem_Icc.mp (mem_filter.mp he).1).1
    have he_le : e ≤ Y := (mem_Icc.mp (mem_filter.mp he).1).2
    rw [← sum_filter]
    have hbij : ∑ m ∈ (Icc 1 Y).filter (fun m ↦ e ∣ m),
          ((6 : ℝ) ^ e.primeFactors.card) / ((m : ℝ) * (e : ℝ)) =
        ((6 : ℝ) ^ e.primeFactors.card / ((e : ℝ) ^ 2)) *
          ∑ k ∈ Icc 1 (Y / e), (1 : ℝ) / (k : ℝ) := by
      rw [mul_sum]
      refine Finset.sum_bij (fun m _ ↦ m / e) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [mem_filter, mem_Icc] at hm ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm.2) he_pos, Nat.div_le_div_right hm.1.2⟩
      · intro m₁ hm₁ m₂ hm₂ h
        have h1 : e * (m₁ / e) = m₁ := Nat.mul_div_cancel' (mem_filter.mp hm₁).2
        have h2 : e * (m₂ / e) = m₂ := Nat.mul_div_cancel' (mem_filter.mp hm₂).2
        rw [← h1, ← h2, h]
      · intro k hk
        simp only [mem_Icc] at hk
        refine ⟨k * e, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith,
          (Nat.mul_le_mul_right e hk.2).trans (Nat.div_mul_le_self Y e)⟩,
          dvd_mul_left e k⟩, Nat.mul_div_cancel k he_pos⟩
      · intro m hm
        have hme : e * (m / e) = m := Nat.mul_div_cancel' (mem_filter.mp hm).2
        have hmcast : (m : ℝ) = (e : ℝ) * ((m / e : ℕ) : ℝ) := by exact_mod_cast hme.symm
        rw [hmcast]; ring
    rw [hbij]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := sum_inv_Icc_le_log_add_one (Y / e)
    have hYe_pos : 1 ≤ Y / e := Nat.div_pos he_le he_pos
    rw [max_eq_left (by exact_mod_cast hYe_pos)] at h1
    have hlog_le : Real.log ((Y / e : ℕ) : ℝ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by exact_mod_cast hYe_pos) (by exact_mod_cast Nat.div_le_self Y e)
    linarith
  refine (sum_le_sum hinner).trans ?_
  rw [← Finset.sum_mul]
  have hlog_nn : 0 ≤ Real.log (Y : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast hY : (1 : ℝ) ≤ (Y : ℝ))]
  refine mul_le_mul_of_nonneg_right ?_ hlog_nn
  -- Bound `∑_{e ≤ Y, sqfree} 6^{ω(e)} / e^2 ≤ ∏_{p ≤ Y} (1 + 6 / p^2) ≤ exp(6) ≤ 405`
  have hsq_le : ∑ e ∈ (Icc 1 Y).filter Squarefree, ((6 : ℝ) ^ e.primeFactors.card) / ((e : ℝ) ^ 2) ≤
      ∏ p ∈ Nat.primesLE Y, (1 + 6 / ((p : ℝ) ^ 2)) := by
    rw [Finset.prod_one_add]
    have hmaps : ∀ e ∈ (Icc 1 Y).filter Squarefree, e.primeFactors ∈ (Nat.primesLE Y).powerset := by
      intro e he
      rw [mem_powerset]
      intro p hp
      rw [Nat.mem_primesLE]
      exact ⟨(Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp he).1).1
          (Nat.dvd_of_mem_primeFactors hp)).trans
        (mem_Icc.mp (mem_filter.mp he).1).2, Nat.prime_of_mem_primeFactors hp⟩
    have hinj : Set.InjOn Nat.primeFactors (((Icc 1 Y).filter Squarefree) : Set ℕ) := by
      intro e₁ he₁ e₂ he₂ h
      rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp he₁).2, h,
        Nat.prod_primeFactors_of_squarefree (mem_filter.mp he₂).2]
    calc ∑ e ∈ (Icc 1 Y).filter Squarefree, ((6 : ℝ) ^ e.primeFactors.card) / ((e : ℝ) ^ 2)
        = ∑ e ∈ (Icc 1 Y).filter Squarefree, ∏ p ∈ e.primeFactors, (6 : ℝ) / ((p : ℝ) ^ 2) := by
          refine sum_congr rfl fun e he ↦ ?_
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow, ← Nat.cast_prod,
            Nat.prod_primeFactors_of_squarefree (mem_filter.mp he).2]
      _ = ∑ S ∈ ((Icc 1 Y).filter Squarefree).image Nat.primeFactors,
            ∏ p ∈ S, (6 : ℝ) / ((p : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun S : Finset ℕ ↦ ∏ p ∈ S, (6 : ℝ) / ((p : ℝ) ^ 2)) hinj).symm
      _ ≤ ∑ S ∈ (Nat.primesLE Y).powerset, ∏ p ∈ S, (6 : ℝ) / ((p : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  refine hsq_le.trans ?_
  have hprod_exp : ∏ p ∈ Nat.primesLE Y, (1 + 6 / ((p : ℝ) ^ 2)) ≤
      Real.exp (6 * ∑ p ∈ Nat.primesLE Y, (1 : ℝ) / ((p : ℝ) ^ 2)) := by
    calc ∏ p ∈ Nat.primesLE Y, (1 + 6 / ((p : ℝ) ^ 2))
        ≤ ∏ p ∈ Nat.primesLE Y, Real.exp (6 / ((p : ℝ) ^ 2)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ ?_
          linarith [Real.add_one_le_exp (6 / ((p : ℝ) ^ 2))]
      _ = Real.exp (∑ p ∈ Nat.primesLE Y, 6 / ((p : ℝ) ^ 2)) := (Real.exp_sum _ _).symm
      _ = Real.exp (6 * ∑ p ∈ Nat.primesLE Y, (1 : ℝ) / ((p : ℝ) ^ 2)) := by
          congr 1; rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
  have hsum_p_le : ∑ p ∈ Nat.primesLE Y, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
    have hsub : Nat.primesLE Y ⊆ Icc 2 Y := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      exact mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_inv_sq_Icc_two_le_one Y)
  have hexp6 : Real.exp 6 ≤ 405 := by
    have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    calc (Real.exp 1) ^ 6 ≤ (272 / 100 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 6
      _ ≤ 405 := by norm_num
  exact hprod_exp.trans ((Real.exp_le_exp.mpr (by linarith)).trans hexp6)

/-- Main smooth shifted-primes lower bound: with `δ = 1 / 10 ^ 7`, for every
`d ≥ ⌈exp (2 * 10 ^ 7)⌉`, at least `(1 / 10) * d / log d` primes `q ∈ (d / 4, d]` have every prime
factor of `q - 1` bounded by `d ^ (1 - δ)`. -/
theorem card_smooth_shifted_primes_ge {d : ℕ}
    (hd : Real.exp (2 * 10 ^ 7 : ℝ) ≤ (d : ℝ)) :
    (d : ℝ) / (10 * Real.log (d : ℝ)) ≤
      (((Ioc (d / 4) d).filter fun q ↦
          q.Prime ∧ ∀ r : ℕ, r ∈ (q - 1).primeFactors →
            (r : ℝ) ≤ (d : ℝ) ^ (1 - (1 : ℝ) / 10 ^ 7)).card :
        ℝ) := by
  set δ : ℝ := (1 : ℝ) / 10 ^ 7
  have hd_ge_1e8 : 10 ^ 8 ≤ d := by
    have h1 : (10 ^ 8 : ℝ) ≤ Real.exp (2 * 10 ^ 7 : ℝ) := by
      have h2 : (10 ^ 8 : ℝ) ≤ (2 : ℝ) ^ 27 := by norm_num
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h27 : (2 : ℝ) ^ 27 ≤ Real.exp 27 := by
        rw [show (27 : ℝ) = (27 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) he 27
      exact h2.trans (h27.trans (Real.exp_le_exp.mpr (by norm_num)))
    exact_mod_cast h1.trans hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlogd_ge : (2 * 10 ^ 7 : ℝ) ≤ Real.log (d : ℝ) := by
    rw [← Real.log_exp (2 * 10 ^ 7 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hd
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith
  have htotal := card_primes_Ioc_quarter_ge hd_ge_1e8
  set P_all := (Ioc (d / 4) d).filter Nat.Prime
  set P_good := (Ioc (d / 4) d).filter fun q ↦
    q.Prime ∧ ∀ r : ℕ, r ∈ (q - 1).primeFactors → (r : ℝ) ≤ (d : ℝ) ^ (1 - δ)
  set P_bad := P_all.filter fun q ↦
    ∃ r : ℕ, r ∈ (q - 1).primeFactors ∧ (d : ℝ) ^ (1 - δ) < (r : ℝ)
  have hP_card : P_all.card = P_good.card + P_bad.card := by
    have hdisj : Disjoint P_good P_bad := by
      rw [Finset.disjoint_left]
      intro q hqg hqb
      obtain ⟨r, hr, hgt⟩ := (mem_filter.mp hqb).2
      exact not_lt.mpr ((mem_filter.mp hqg).2.2 r hr) hgt
    have hun : P_all = P_good ∪ P_bad := by
      ext q
      simp only [P_all, P_good, P_bad, mem_union, mem_filter]
      by_cases hq : q ∈ Ioc (d / 4) d ∧ q.Prime
      · simp only [hq, true_and, and_true, true_iff]
        by_cases hall : ∀ r : ℕ, r ∈ (q - 1).primeFactors → (r : ℝ) ≤ (d : ℝ) ^ (1 - δ)
        · exact Or.inl hall
        · push Not at hall; exact Or.inr hall
      · tauto
    rw [hun, card_union_of_disjoint hdisj]
  -- Every bad prime q = m * r + 1 with even m in Icc 1 Y and r ≤ d / m
  set Y : ℕ := ⌊(d : ℝ) ^ δ⌋₊
  have hdδ_ge : (2 : ℝ) ≤ (d : ℝ) ^ δ := by
    have h1 : Real.exp 2 ≤ (d : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos hd_pos]
      exact Real.exp_le_exp.mpr (by dsimp only [δ]; linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 2 := by
      linarith [Real.add_one_le_exp (2 : ℝ)]
    linarith
  have hY1 : 1 ≤ Y := Nat.floor_pos.mpr (by linarith)
  have hY_le : (Y : ℝ) ≤ (d : ℝ) ^ δ := Nat.floor_le (by positivity)
  have hbad_sub : P_bad ⊆
      ((Icc 1 Y).filter fun m ↦ 2 ∣ m).biUnion fun m ↦
        ((Icc 1 (d / m)).filter fun r ↦ r.Prime ∧ (m * r + 1).Prime).image fun r ↦ m * r + 1 := by
    intro q hq
    simp only [P_bad, P_all, mem_filter, mem_Ioc] at hq
    obtain ⟨⟨⟨hq_lo, hq_hi⟩, hq_prime⟩, r, hr_mem, hr_gt⟩ := hq
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd : r ∣ q - 1 := Nat.dvd_of_mem_primeFactors hr_mem
    obtain ⟨m, hm_eq⟩ := hr_dvd
    have hqm : q = m * r + 1 := by
      have : 1 ≤ q := hq_prime.one_le
      rw [mul_comm] at hm_eq
      omega
    have hm_pos : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      subst this; simp only [zero_mul, zero_add] at hqm; exact hq_prime.ne_one hqm
    have hq_odd : Odd q := by
      have hne2 : q ≠ 2 := by omega
      exact hq_prime.odd_of_ne_two hne2
    have hr_odd : Odd r := by
      have hne2 : r ≠ 2 := by
        intro h2; subst h2
        have h2lt : (2 : ℝ) < (d : ℝ) ^ (1 - δ) := by
          have : Real.exp 2 ≤ (d : ℝ) ^ (1 - δ) := by
            rw [Real.rpow_def_of_pos hd_pos]
            exact Real.exp_le_exp.mpr (by dsimp only [δ]; linarith)
          linarith [Real.add_one_le_exp (2 : ℝ)]
        have hr_gt' : (d : ℝ) ^ (1 - δ) < (2 : ℝ) := by simpa using hr_gt
        linarith only [h2lt, hr_gt']
      exact hr_prime.odd_of_ne_two hne2
    have hm_even : 2 ∣ m := by
      rw [← even_iff_two_dvd]
      have hmul_even : Even (m * r) := by
        have : Even (q - 1) := Nat.Odd.sub_odd hq_odd odd_one
        rwa [hqm, Nat.add_sub_cancel] at this
      rcases Nat.even_mul.mp hmul_even with hm_ev | hr_ev
      · exact hm_ev
      · exact absurd hr_ev (Nat.not_even_iff_odd.mpr hr_odd)
    have hm_le_Y : m ≤ Y := by
      refine Nat.le_floor ?_
      have hmr_le : (m : ℝ) * (r : ℝ) ≤ (d : ℝ) := by
        have : m * r ≤ d := by omega
        exact_mod_cast this
      have h1 : (m : ℝ) * (d : ℝ) ^ (1 - δ) ≤ (d : ℝ) :=
        (mul_le_mul_of_nonneg_left hr_gt.le (by positivity)).trans hmr_le
      have hd_split : (d : ℝ) = (d : ℝ) ^ δ * (d : ℝ) ^ (1 - δ) := by
        rw [← Real.rpow_add hd_pos]; norm_num
      exact le_of_mul_le_mul_right (h1.trans_eq hd_split) (Real.rpow_pos_of_pos hd_pos _)
    have hr_le : r ≤ d / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    exact Finset.mem_biUnion.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm_pos, hm_le_Y⟩, hm_even⟩,
      Finset.mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_Icc.mpr ⟨hr_prime.one_le, hr_le⟩,
        hr_prime, hqm ▸ hq_prime⟩, hqm.symm⟩⟩
  have hbad_le_sum : (P_bad.card : ℝ) ≤
      ∑ m ∈ (Icc 1 Y).filter (fun m ↦ 2 ∣ m),
        (((Icc 1 (d / m)).filter fun r ↦ r.Prime ∧ (m * r + 1).Prime).card : ℝ) := by
    have h1 := (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    have h2 : (∑ m ∈ (Icc 1 Y).filter (fun m ↦ 2 ∣ m),
        (((Icc 1 (d / m)).filter fun r ↦ r.Prime ∧
          (m * r + 1).Prime).image fun r ↦ m * r + 1).card) ≤
        ∑ m ∈ (Icc 1 Y).filter (fun m ↦ 2 ∣ m),
          ((Icc 1 (d / m)).filter fun r ↦ r.Prime ∧ (m * r + 1).Prime).card :=
      sum_le_sum fun _ _ ↦ Finset.card_image_le
    exact_mod_cast h1.trans h2
  -- Bound each summand by 400 * (d / (m * (log d)^2)) * (m / φ(m))^2 + d^(1/2) * (log d + 2)^2
  have hper_m : ∀ m ∈ (Icc 1 Y).filter (fun m ↦ 2 ∣ m),
      (((Icc 1 (d / m)).filter fun r ↦ r.Prime ∧ (m * r + 1).Prime).card : ℝ) ≤
        400 * ((d : ℝ) / (Real.log (d : ℝ)) ^ 2) *
          ((1 / (m : ℝ)) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2) +
        (d : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d : ℝ) + 2) ^ 2 := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
    have hmY : m ≤ Y := (mem_Icc.mp (mem_filter.mp hm).1).2
    have hm_even : 2 ∣ m := (mem_filter.mp hm).2
    have hm_le_dδ : (m : ℝ) ≤ (d : ℝ) ^ δ := (Nat.cast_le.mpr hmY).trans hY_le
    set X := d / m
    have hX_le : (X : ℝ) ≤ (d : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hm1)]
      exact_mod_cast Nat.div_mul_le_self d m
    have hX_ge : (d : ℝ) ^ (1 - δ) / 2 ≤ (X : ℝ) := by
      have hdiv_ge : (d : ℝ) ^ (1 - δ) ≤ (d : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hm1)]
        calc (d : ℝ) ^ (1 - δ) * (m : ℝ) ≤ (d : ℝ) ^ (1 - δ) * (d : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_left hm_le_dδ (by positivity)
          _ = (d : ℝ) := by rw [← Real.rpow_add hd_pos]; norm_num
      have hdm_ge2 : (2 : ℝ) ≤ (d : ℝ) ^ (1 - δ) := by
        have h1 : Real.exp 2 ≤ (d : ℝ) ^ (1 - δ) := by
          rw [Real.rpow_def_of_pos hd_pos]
          exact Real.exp_le_exp.mpr (by dsimp only [δ]; linarith)
        linarith [Real.add_one_le_exp (2 : ℝ)]
      have hX_gt : (d : ℝ) / (m : ℝ) - 1 < (X : ℝ) := by
        have hlt : d < (X + 1) * m := by
          have h1 : m * X + d % m = d := Nat.div_add_mod d m
          have h2 : d % m < m := Nat.mod_lt d (by omega : 0 < m)
          nlinarith only [h1, h2]
        have hlt_r : (d : ℝ) < ((X : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hlt
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by exact_mod_cast hm1)]
        nlinarith only [hlt_r]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have hsub : (d : ℝ) ^ (1 - δ) - 1 ≤ (X : ℝ) := (sub_le_sub_right hdiv_ge 1).trans hX_gt.le
      calc (d : ℝ) ^ (1 - δ) ≤ 2 * ((d : ℝ) ^ (1 - δ) - 1) := by linarith only [hdm_ge2]
        _ ≤ 2 * (X : ℝ) := mul_le_mul_of_nonneg_left hsub (by norm_num)
        _ = (X : ℝ) * 2 := mul_comm _ _
    set z : ℝ := (X : ℝ) ^ (1 / 4 : ℝ)
    have hX_ge_e1e6 : Real.exp (10 ^ 6 : ℝ) ≤ (X : ℝ) := by
      have h1 : 2 * Real.exp (10 ^ 6 : ℝ) ≤ (d : ℝ) ^ (1 - δ) := by
        have h2 : 2 * Real.exp (10 ^ 6 : ℝ) ≤ Real.exp (10 ^ 6 + 1 : ℝ) := by
          rw [Real.exp_add]
          nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (10 ^ 6 : ℝ)]
        refine h2.trans ?_
        rw [Real.rpow_def_of_pos hd_pos]
        exact Real.exp_le_exp.mpr (by dsimp only [δ]; linarith)
      have hX_ge2 : (d : ℝ) ^ (1 - δ) ≤ (X : ℝ) * 2 := by
        rwa [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hX_ge
      linarith only [h1, hX_ge2]
    have hX_pos : 0 < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_ge_e1e6
    have hz_ge : Real.exp (250000 : ℝ) ≤ z := by
      have h1 := Real.rpow_le_rpow (Real.exp_pos _).le hX_ge_e1e6 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.exp_mul] at h1
      norm_num at h1; exact h1
    have hz1 : 1 ≤ z := (Real.one_le_exp (by norm_num)).trans hz_ge
    have hsqrtz_ge : (d : ℝ) ^ (1 / 10 : ℝ) * (m : ℝ) + 1 ≤ Real.sqrt z := by
      have hsz : Real.sqrt z = (X : ℝ) ^ (1 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; norm_num
      rw [hsz]
      have hX_lb : (d : ℝ) ^ (1 / 8 - δ / 8 : ℝ) / 2 ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hX_ge (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hd_pos.le] at h1
        have h28 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 / 8 : ℝ) ≤ 1)
        have hdiv : (d : ℝ) ^ ((1 - δ) * (1 / 8)) / 2 ≤
            (d : ℝ) ^ ((1 - δ) * (1 / 8)) / (2 : ℝ) ^ (1 / 8 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h28
        have hexp : (1 - δ) * (1 / 8 : ℝ) = 1 / 8 - δ / 8 := by ring
        rw [← hexp]; exact hdiv.trans h1
      have hgap : 4 * (d : ℝ) ^ (1 / 10 + δ : ℝ) ≤ (d : ℝ) ^ (1 / 8 - δ / 8 : ℝ) := by
        have hpow_le : (4 : ℝ) ≤ (d : ℝ) ^ ((1 / 8 - δ / 8) - (1 / 10 + δ) : ℝ) := by
          have h1 : Real.exp 2 ≤ (d : ℝ) ^ ((1 / 8 - δ / 8) - (1 / 10 + δ) : ℝ) := by
            rw [Real.rpow_def_of_pos hd_pos]
            exact Real.exp_le_exp.mpr (by dsimp only [δ]; linarith)
          have h4 : (4 : ℝ) ≤ Real.exp 2 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            nlinarith
          linarith
        calc 4 * (d : ℝ) ^ (1 / 10 + δ : ℝ)
            ≤ (d : ℝ) ^ ((1 / 8 - δ / 8) - (1 / 10 + δ) : ℝ) * (d : ℝ) ^ (1 / 10 + δ : ℝ) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = (d : ℝ) ^ (1 / 8 - δ / 8 : ℝ) := by
              rw [← Real.rpow_add hd_pos]; congr 1; ring
      have hdm_le : (d : ℝ) ^ (1 / 10 : ℝ) * (m : ℝ) ≤ (d : ℝ) ^ (1 / 10 + δ : ℝ) := by
        rw [Real.rpow_add hd_pos]
        exact mul_le_mul_of_nonneg_left hm_le_dδ (by positivity)
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      have h1le : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 10 + δ : ℝ) :=
        Real.one_le_rpow hd1 (by dsimp only [δ]; positivity)
      linarith only [hX_lb, hgap, hdm_le, h1le]
    have hU_ge_dm : (d : ℝ) ^ (1 / 10 : ℝ) * (m : ℝ) ≤ (⌊Real.sqrt z⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.sqrt z)
      linarith
    have hd110_ge2 : (2 : ℝ) ≤ (d : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 : Real.exp 2 ≤ (d : ℝ) ^ (1 / 10 : ℝ) := by
        rw [Real.rpow_def_of_pos hd_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith [Real.add_one_le_exp (2 : ℝ)]
    have hUm : 2 * m ≤ ⌊Real.sqrt z⌋₊ := by
      have : (2 : ℝ) * (m : ℝ) ≤ (⌊Real.sqrt z⌋₊ : ℝ) := by nlinarith
      exact_mod_cast this
    have hsieve := card_bad_primes_for_m_le (X := X) hm_even hm1 hz1 hUm
    have hlogUm_ge : Real.log (d : ℝ) / 10 ≤ Real.log ((⌊Real.sqrt z⌋₊ : ℝ) / (m : ℝ)) := by
      have hdiv : (d : ℝ) ^ (1 / 10 : ℝ) ≤ (⌊Real.sqrt z⌋₊ : ℝ) / (m : ℝ) :=
        (le_div_iff₀ (by exact_mod_cast hm1)).mpr hU_ge_dm
      have h1 := Real.log_le_log (by positivity) hdiv
      rw [Real.log_rpow hd_pos] at h1
      linarith
    have htot_pos : 0 < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm1
    have hmain_le : (X : ℝ) / ((Nat.totient m : ℝ) / (2 * (m : ℝ)) *
          Real.log ((⌊Real.sqrt z⌋₊ : ℝ) / (m : ℝ))) ^ 2 ≤
        400 * ((d : ℝ) / (Real.log (d : ℝ)) ^ 2) *
          ((1 / (m : ℝ)) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2) := by
      have hden_ge : ((Nat.totient m : ℝ) / (2 * (m : ℝ)) * (Real.log (d : ℝ) / 10)) ^ 2 ≤
          ((Nat.totient m : ℝ) / (2 * (m : ℝ)) * Real.log ((⌊Real.sqrt z⌋₊ : ℝ) / (m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlogUm_ge (by positivity)) 2
      have h1 : (X : ℝ) / ((Nat.totient m : ℝ) / (2 * (m : ℝ)) *
            Real.log ((⌊Real.sqrt z⌋₊ : ℝ) / (m : ℝ))) ^ 2 ≤
          ((d : ℝ) / (m : ℝ)) /
            ((Nat.totient m : ℝ) / (2 * (m : ℝ)) * (Real.log (d : ℝ) / 10)) ^ 2 :=
        div_le_div₀ (by positivity) hX_le (by positivity) hden_ge
      refine h1.trans_eq ?_
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp [hm_ne, htot_pos.ne', hlogd_pos.ne']
      ring
    have herr_le : z + (z * (Real.log z + 1)) ^ 2 ≤
        (d : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d : ℝ) + 2) ^ 2 := by
      have hz_le_d14 : z ≤ (d : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hX_pos.le (by exact_mod_cast Nat.div_le_self d m) (by norm_num)
      have hz2_le : z ^ 2 ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
        calc z ^ 2 ≤ ((d : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) hz_le_d14 2
          _ = (d : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      have hlogz_le : Real.log z ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by linarith only [hz1]) (hz_le_d14.trans
          (by simpa using Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1 / 4 : ℝ) ≤ 1)))
      have hz_le_z2 : z ≤ z ^ 2 := by nlinarith only [hz1]
      have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg hz1
      have hsq_z : 1 + (Real.log z + 1) ^ 2 ≤ (Real.log z + 2) ^ 2 := by nlinarith only [hlogz_nn]
      calc z + (z * (Real.log z + 1)) ^ 2
          = z + z ^ 2 * (Real.log z + 1) ^ 2 := by ring
        _ ≤ z ^ 2 * 1 + z ^ 2 * (Real.log z + 1) ^ 2 := by linarith only [hz_le_z2]
        _ = z ^ 2 * (1 + (Real.log z + 1) ^ 2) := by ring
        _ ≤ z ^ 2 * (Real.log z + 2) ^ 2 := mul_le_mul_of_nonneg_left hsq_z (sq_nonneg z)
        _ ≤ (d : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d : ℝ) + 2) ^ 2 :=
            mul_le_mul hz2_le
              (pow_le_pow_left₀ (by linarith only [hlogz_nn]) (by linarith only [hlogz_le]) 2)
              (sq_nonneg _) (by positivity)
    linarith only [hsieve, hmain_le, herr_le]
  have hbad_bound : (P_bad.card : ℝ) ≤
      400 * 405 * ((d : ℝ) / (Real.log (d : ℝ)) ^ 2) * (Real.log (Y : ℝ) + 1) +
        (Y : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d : ℝ) + 2) ^ 2 := by
    refine hbad_le_sum.trans ((sum_le_sum hper_m).trans ?_)
    rw [Finset.sum_add_distrib]
    have hsub : (Icc 1 Y).filter (fun m ↦ 2 ∣ m) ⊆ Icc 1 Y := Finset.filter_subset _ _
    have h1 : (∑ m ∈ (Icc 1 Y).filter (fun m ↦ 2 ∣ m),
          400 * ((d : ℝ) / (Real.log (d : ℝ)) ^ 2) *
            ((1 / (m : ℝ)) * ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2)) ≤
        400 * 405 * ((d : ℝ) / (Real.log (d : ℝ)) ^ 2) * (Real.log (Y : ℝ) + 1) := by
      rw [← Finset.mul_sum]
      have hsum := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (sum_inv_mul_div_totient_sq_le hY1)
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity :
        0 ≤ 400 * ((d : ℝ) / (Real.log (d : ℝ)) ^ 2))
      linarith
    have h2 : (∑ _m ∈ (Icc 1 Y).filter (fun m ↦ 2 ∣ m),
          (d : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d : ℝ) + 2) ^ 2) ≤
        (Y : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d : ℝ) + 2) ^ 2 := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hc : ((Icc 1 Y).filter (fun m ↦ 2 ∣ m)).card ≤ Y :=
        (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast hc
    linarith
  have hlogY_le : Real.log (Y : ℝ) ≤ δ * Real.log (d : ℝ) := by
    calc Real.log (Y : ℝ) ≤ Real.log ((d : ℝ) ^ δ) :=
          Real.log_le_log (by exact_mod_cast hY1) hY_le
      _ = δ * Real.log (d : ℝ) := Real.log_rpow hd_pos δ
  have hterm1_le : 400 * 405 * ((d : ℝ) / (Real.log (d : ℝ)) ^ 2) * (Real.log (Y : ℝ) + 1) ≤
      (1 / 20 : ℝ) * ((d : ℝ) / Real.log (d : ℝ)) := by
    have h1 : Real.log (Y : ℝ) + 1 ≤ (δ + 1 / (2 * 10 ^ 7)) * Real.log (d : ℝ) := by
      have h1a : (1 : ℝ) ≤ (1 / (2 * 10 ^ 7)) * Real.log (d : ℝ) := by linarith only [hlogd_ge]
      rw [add_mul]
      exact add_le_add hlogY_le h1a
    calc 400 * 405 * ((d : ℝ) / (Real.log (d : ℝ)) ^ 2) * (Real.log (Y : ℝ) + 1)
        ≤ 400 * 405 * ((d : ℝ) / (Real.log (d : ℝ)) ^ 2) *
            ((δ + 1 / (2 * 10 ^ 7)) * Real.log (d : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (400 * 405 * (δ + 1 / (2 * 10 ^ 7))) * ((d : ℝ) / Real.log (d : ℝ)) := by
          field_simp [hlogd_pos.ne']
      _ ≤ (1 / 20 : ℝ) * ((d : ℝ) / Real.log (d : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [δ]; norm_num
  have hterm2_le : (Y : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d : ℝ) + 2) ^ 2 ≤
      (1 / 100 : ℝ) * ((d : ℝ) / Real.log (d : ℝ)) := by
    have hlog3 : (Real.log (d : ℝ) + 2) ^ 2 * Real.log (d : ℝ) ≤ (2 * Real.log (d : ℝ)) ^ 3 := by
      nlinarith
    have hlog_rpow : 2 * Real.log (d : ℝ) ≤ 20 * (d : ℝ) ^ (1 / 10 : ℝ) := by
      have h := log_le_rpow_div' hd_pos (by norm_num : (0 : ℝ) < 1 / 10)
      linarith
    have hcube : (2 * Real.log (d : ℝ)) ^ 3 ≤ 8000 * (d : ℝ) ^ (3 / 10 : ℝ) := by
      calc (2 * Real.log (d : ℝ)) ^ 3 ≤ (20 * (d : ℝ) ^ (1 / 10 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by linarith) hlog_rpow 3
        _ = 8000 * ((d : ℝ) ^ (1 / 10 : ℝ)) ^ (3 : ℕ) := by ring
        _ = 8000 * (d : ℝ) ^ (3 / 10 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
    have hgap : 800000 * (d : ℝ) ^ (δ + 1 / 2 + 3 / 10 : ℝ) ≤ (d : ℝ) := by
      have hpow : (800000 : ℝ) ≤ (d : ℝ) ^ (1 - (δ + 1 / 2 + 3 / 10) : ℝ) := by
        have h1 : Real.exp 20 ≤ (d : ℝ) ^ (1 - (δ + 1 / 2 + 3 / 10) : ℝ) := by
          rw [Real.rpow_def_of_pos hd_pos]
          exact Real.exp_le_exp.mpr (by dsimp only [δ]; linarith)
        have h2 : (800000 : ℝ) ≤ Real.exp 20 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h20 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
            rw [show (20 : ℝ) = (20 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) he 20
          have : (800000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
          linarith
        linarith
      calc 800000 * (d : ℝ) ^ (δ + 1 / 2 + 3 / 10 : ℝ)
          ≤ (d : ℝ) ^ (1 - (δ + 1 / 2 + 3 / 10) : ℝ) * (d : ℝ) ^ (δ + 1 / 2 + 3 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (d : ℝ) := by rw [← Real.rpow_add hd_pos]; norm_num
    rw [show (1 / 100 : ℝ) * ((d : ℝ) / Real.log (d : ℝ)) =
      (d : ℝ) / (100 * Real.log (d : ℝ)) by ring,
      le_div_iff₀ (by positivity)]
    calc (Y : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d : ℝ) + 2) ^ 2 * (100 * Real.log (d : ℝ))
        = 100 * ((Y : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ)) *
            ((Real.log (d : ℝ) + 2) ^ 2 * Real.log (d : ℝ)) := by ring
      _ ≤ 100 * ((d : ℝ) ^ δ * (d : ℝ) ^ (1 / 2 : ℝ)) * (8000 * (d : ℝ) ^ (3 / 10 : ℝ)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY_le (by positivity))
              (by norm_num))
            (hlog3.trans hcube) (by positivity) (by positivity)
      _ = 800000 * (d : ℝ) ^ (δ + 1 / 2 + 3 / 10 : ℝ) := by
          rw [Real.rpow_add hd_pos, Real.rpow_add hd_pos]; ring
      _ ≤ (d : ℝ) := hgap
  have hcast : (P_all.card : ℝ) = (P_good.card : ℝ) + (P_bad.card : ℝ) := by exact_mod_cast hP_card
  have hdiv6 : (d : ℝ) / (6 * Real.log (d : ℝ)) = (1 / 6 : ℝ) * ((d : ℝ) / Real.log (d : ℝ)) := by
    ring
  have hdiv10 : (d : ℝ) / (10 * Real.log (d : ℝ)) =
    (1 / 10 : ℝ) * ((d : ℝ) / Real.log (d : ℝ)) := by ring
  rw [hdiv10]
  rw [hdiv6] at htotal
  linarith

end SmoothShiftedPrimesCount

/-! ### 5. Balanced 2-factorization, dyadic bucketing, and greedy product -/

section BalancedProduct

/-- Balanced 2-factorization of any `B`-smooth integer `n ≤ B * C` when `C ^ 2 ≤ B`. -/
private lemma exists_balanced_two_factor {n : ℕ} {B C : ℝ} (hn : 1 ≤ n)
    (hB : 1 < B) (hC : 1 < C) (hnBC : (n : ℝ) ≤ B * C) (hC2B : C ^ 2 ≤ B)
    (hsmooth : ∀ p : ℕ, p ∈ n.primeFactors → (p : ℝ) ≤ B) :
    ∃ a b : ℕ, n = a * b ∧ (a : ℝ) ≤ B ∧ (b : ℝ) ≤ B := by
  by_cases hnB : (n : ℝ) ≤ B
  · exact ⟨n, 1, (mul_one n).symm, hnB, by norm_num; linarith⟩
  · push Not at hnB
    by_cases hbig : ∃ p : ℕ, p ∈ n.primeFactors ∧ C ≤ (p : ℝ)
    · obtain ⟨p, hp, hpC⟩ := hbig
      have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨b, rfl⟩ := hpdvd
      refine ⟨p, b, rfl, hsmooth p hp, ?_⟩
      have h1 : (p : ℝ) * (b : ℝ) ≤ B * C := by simpa using hnBC
      have h2 : C * (b : ℝ) ≤ B * C :=
        (mul_le_mul_of_nonneg_right hpC (by positivity)).trans h1
      nlinarith
    · push Not at hbig
      set S : Finset ℕ := n.divisors.filter fun a : ℕ ↦ (a : ℝ) ≤ B
      have hS_ne : S.Nonempty :=
        ⟨1, mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega), by rw [Nat.cast_one]; linarith⟩⟩
      set a := S.max' hS_ne
      have ha_mem : a ∈ S := Finset.max'_mem S hS_ne
      have ha_dvd : a ∣ n := dvd_of_mem_divisors (mem_filter.mp ha_mem).1
      have ha_leB : (a : ℝ) ≤ B := (mem_filter.mp ha_mem).2
      obtain ⟨b, hb_eq⟩ := ha_dvd
      have hb_ne1 : b ≠ 1 := by
        intro hb1; subst hb1; simp only [mul_one] at hb_eq
        have ha_eq_n : (a : ℝ) = (n : ℝ) := by exact_mod_cast hb_eq.symm
        linarith only [ha_leB, hnB, ha_eq_n]
      have hb_pos : 0 < b := by
        by_contra hb0; have : b = 0 := by omega
        subst this; simp only [mul_zero] at hb_eq; omega
      have ha_pos : 0 < a := by
        by_contra ha0
        have ha_eq0 : a = 0 := by omega
        rw [ha_eq0, zero_mul] at hb_eq; omega
      set p := b.minFac
      have hp_prime : p.Prime := Nat.minFac_prime hb_ne1
      have hp_dvd_b : p ∣ b := Nat.minFac_dvd b
      have hp_mem : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_b.trans ⟨a, by rw [hb_eq, mul_comm]⟩, by omega⟩
      have hp_ltC : (p : ℝ) < C := hbig p hp_mem
      have hap_gtB : B < ((a * p : ℕ) : ℝ) := by
        by_contra hle
        push Not at hle
        have hap_mem : a * p ∈ S := by
          refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, hle⟩
          obtain ⟨c, hc⟩ := hp_dvd_b
          exact ⟨c, by rw [hb_eq, hc]; ring⟩
        have hle_max : a * p ≤ a := Finset.le_max' S (a * p) hap_mem
        have : a < a * p := lt_mul_of_one_lt_right ha_pos hp_prime.one_lt
        omega
      have ha_gt : B / C < (a : ℝ) := by
        rw [div_lt_iff₀ (by linarith)]
        have : (a : ℝ) * (p : ℝ) < (a : ℝ) * C :=
          mul_lt_mul_of_pos_left hp_ltC (by exact_mod_cast ha_pos)
        push_cast at hap_gtB
        linarith
      refine ⟨a, b, hb_eq, ha_leB, ?_⟩
      have hab_le : (a : ℝ) * (b : ℝ) ≤ B * C := by
        have : ((a * b : ℕ) : ℝ) ≤ B * C := by rwa [← hb_eq]
        simpa using this
      have hb_ltC2 : (b : ℝ) ≤ C ^ 2 := by
        have h1 : (B / C) * (b : ℝ) ≤ (a : ℝ) * (b : ℝ) :=
          mul_le_mul_of_nonneg_right ha_gt.le (by positivity)
        have h2 : (B / C) * (b : ℝ) ≤ B * C := h1.trans hab_le
        have h3 : B * (b : ℝ) ≤ B * C ^ 2 := by
          have h2c := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ C)
          have hl : C * (B / C * (b : ℝ)) = B * (b : ℝ) := by field_simp [(by linarith : C ≠ 0)]
          have hr : C * (B * C) = B * C ^ 2 := by ring
          linarith only [h2c, hl, hr]
        exact le_of_mul_le_mul_left h3 (by linarith)
      exact hb_ltC2.trans hC2B

/-- Greedy shortest prefix of a list of integers `≥ 2` whose product reaches `target`. -/
private lemma exists_prefix_prod_ge (L : List ℕ) {target : ℕ} (_htarget : 1 ≤ target)
    (hge : target ≤ L.prod) :
    ∃ k ≤ L.length, target ≤ (L.take k).prod ∧
      ∀ k' < k, (L.take k').prod < target := by
  classical
  have hex : ∃ k : ℕ, k ≤ L.length ∧ target ≤ (L.take k).prod :=
    ⟨L.length, le_rfl, by simpa using hge⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  refine ⟨k, hk.1, hk.2, fun k' hk' ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  exact Nat.find_min hex hk' ⟨(hk'.le).trans hk.1, hnot⟩

/-- Given an already-chosen scale `d` satisfying the analytic bounds for `N`, extract a single
dyadic bucket of balanced smooth shifted primes in `(d / 4, d]` whose product lies in
`[2 * N, 2 * d * N]`. -/
private lemma exists_balanced_bucket_of_scale {N d : ℕ}
    (hN16 : 16 ≤ N)
    (hN_pos : (0 : ℝ) < (N : ℝ))
    (hlogN_pos : 0 < Real.log (N : ℝ))
    (hlog2N_pos : 0 < Real.log (2 * (N : ℝ)))
    (hd_ge_exact :
      160 * Real.log (2 * (N : ℝ)) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 ≤ (d : ℝ))
    (hd_exp : Real.exp (2 * 10 ^ 7 : ℝ) ≤ (d : ℝ))
    (hlogd_le : Real.log (d : ℝ) ≤ 2 * Real.log (Real.log (2 * (N : ℝ)))) :
    ∃ (k A B : ℕ) (q a b : Fin k → ℕ),
      Function.Injective q ∧
      (∀ i : Fin k, (q i).Prime ∧ d / 4 < q i ∧ q i ≤ d) ∧
      (∀ i : Fin k, q i - 1 = a i * b i) ∧
      2 ≤ A ∧ (A : ℝ) ≤ (d : ℝ) ^ (1 - (1 : ℝ) / 10 ^ 7) ∧
      2 ≤ B ∧ (B : ℝ) ≤ (d : ℝ) ^ (1 - (1 : ℝ) / 10 ^ 7) ∧
      (∀ i : Fin k, (A : ℝ) / 10 ≤ (a i : ℝ) ∧ a i ≤ A ∧
        (B : ℝ) / 10 ≤ (b i : ℝ) ∧ b i ≤ B) ∧
      (∀ i : Fin k, (d : ℝ) ^ ((1 : ℝ) / 10 ^ 7) / 5 ≤ (a i : ℝ) ∧
        (d : ℝ) ^ ((1 : ℝ) / 10 ^ 7) / 5 ≤ (b i : ℝ)) ∧
      2 * N ≤ (∏ i : Fin k, q i) ∧ (∏ i : Fin k, q i) ≤ 2 * d * N ∧
      (k : ℝ) ≤ 3 * Real.log (2 * (N : ℝ)) / Real.log (d : ℝ) ∧
      (1 : ℝ) / 2 * (Real.log (N : ℝ) / Real.log (d : ℝ)) ≤ (k : ℝ) := by
  set δ : ℝ := (1 : ℝ) / 10 ^ 7
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hd_exp
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := (Real.one_le_exp (by norm_num)).trans hd_exp
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := lt_of_lt_of_le
    (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2 * 10 ^ 7)) hd_exp
  have hlogd_ge : (2 * 10 ^ 7 : ℝ) ≤ Real.log (d : ℝ) := by
    rw [← Real.log_exp (2 * 10 ^ 7 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hd_exp
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith only [hlogd_ge]
  -- Good primes in (d / 4, d]
  set P_good := (Ioc (d / 4) d).filter fun q ↦
    q.Prime ∧ ∀ r : ℕ, r ∈ (q - 1).primeFactors → (r : ℝ) ≤ (d : ℝ) ^ (1 - δ)
  have hgood_card := card_smooth_shifted_primes_ge hd_exp
  -- Factor every good prime q - 1 = a_q * b_q with a_q, b_q ≤ d^(1 - δ)
  have hfac_ex : ∀ q ∈ P_good, ∃ a b : ℕ,
      q - 1 = a * b ∧ (a : ℝ) ≤ (d : ℝ) ^ (1 - δ) ∧ (b : ℝ) ≤ (d : ℝ) ^ (1 - δ) := by
    intro q hq
    simp only [P_good, mem_filter, mem_Ioc] at hq
    have hq1_pos : 1 ≤ q - 1 := by
      have : 2 ≤ q := hq.2.1.two_le; omega
    have hB : 1 < (d : ℝ) ^ (1 - δ) :=
      Real.one_lt_rpow hd_gt1 (by dsimp only [δ]; norm_num)
    have hC : 1 < (d : ℝ) ^ δ :=
      Real.one_lt_rpow hd_gt1 (by dsimp only [δ]; norm_num)
    have hBC : ((q - 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ (1 - δ) * (d : ℝ) ^ δ := by
      rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
      exact Nat.cast_le.mpr (by omega : q - 1 ≤ d)
    have hC2B : ((d : ℝ) ^ δ) ^ 2 ≤ (d : ℝ) ^ (1 - δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by dsimp only [δ]; norm_num)
    exact exists_balanced_two_factor hq1_pos hB hC hBC hC2B hq.2.2
  classical
  let aOf : ℕ → ℕ := fun q ↦ if h : q ∈ P_good then Classical.choose (hfac_ex q h) else 1
  let bOf : ℕ → ℕ :=
    fun q ↦ if h : q ∈ P_good then Classical.choose (Classical.choose_spec (hfac_ex q h)) else 1
  have hab_spec : ∀ q ∈ P_good,
      q - 1 = aOf q * bOf q ∧ (aOf q : ℝ) ≤ (d : ℝ) ^ (1 - δ) ∧
        (bOf q : ℝ) ≤ (d : ℝ) ^ (1 - δ) := by
    intro q hq
    simp only [aOf, bOf, dite_eq_left hq]
    exact Classical.choose_spec (Classical.choose_spec (hfac_ex q hq))
  have hd_ge_100 : 100 ≤ d := by
    have h100 : (100 : ℝ) ≤ Real.exp (2 * 10 ^ 7 : ℝ) := by
      linarith [Real.add_one_le_exp (2 * 10 ^ 7 : ℝ)]
    exact_mod_cast h100.trans hd_exp
  have hab_lb : ∀ q ∈ P_good,
      (d : ℝ) ^ δ / 5 ≤ (aOf q : ℝ) ∧ (d : ℝ) ^ δ / 5 ≤ (bOf q : ℝ) := by
    intro q hq
    obtain ⟨heq, ha_le, hb_le⟩ := hab_spec q hq
    have hq_lo : d / 4 < q := (mem_Ioc.mp (mem_filter.mp hq).1).1
    have hq1_ge : (d : ℝ) / 5 ≤ ((q - 1 : ℕ) : ℝ) := by
      have : d ≤ 5 * (q - 1) := by omega
      have hcast : (d : ℝ) ≤ 5 * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith only [hcast]
    have hprod_ge : (d : ℝ) / 5 ≤ (aOf q : ℝ) * (bOf q : ℝ) := by
      have : ((q - 1 : ℕ) : ℝ) = (aOf q : ℝ) * (bOf q : ℝ) := by exact_mod_cast heq
      linarith only [hq1_ge, this]
    have hd_split : (d : ℝ) = (d : ℝ) ^ δ * (d : ℝ) ^ (1 - δ) := by
      rw [← Real.rpow_add hd_pos]; norm_num
    constructor
    · have h1 : (d : ℝ) / 5 ≤ (aOf q : ℝ) * (d : ℝ) ^ (1 - δ) :=
        hprod_ge.trans (mul_le_mul_of_nonneg_left hb_le (by positivity))
      have h2 : (d : ℝ) ^ δ / 5 * (d : ℝ) ^ (1 - δ) ≤ (aOf q : ℝ) * (d : ℝ) ^ (1 - δ) := by
        rw [← mul_div_right_comm, ← hd_split]; exact h1
      exact le_of_mul_le_mul_right h2 (Real.rpow_pos_of_pos hd_pos _)
    · have h1 : (d : ℝ) / 5 ≤ (d : ℝ) ^ (1 - δ) * (bOf q : ℝ) :=
        hprod_ge.trans (mul_le_mul_of_nonneg_right ha_le (by positivity))
      have h2 : (d : ℝ) ^ (1 - δ) * ((d : ℝ) ^ δ / 5) ≤ (d : ℝ) ^ (1 - δ) * (bOf q : ℝ) := by
        have hrew : (d : ℝ) ^ (1 - δ) * ((d : ℝ) ^ δ / 5) = (d : ℝ) / 5 := by
          rw [mul_div_assoc', mul_comm ((d : ℝ) ^ (1 - δ)), ← hd_split]
        rw [hrew]; exact h1
      exact le_of_mul_le_mul_left h2 (Real.rpow_pos_of_pos hd_pos _)
  -- Bucket P_good by j = Nat.log 2 (aOf q) ∈ range (Nat.log 2 d + 1)
  set J := Nat.log 2 d + 1
  have hmaps_J : ∀ q ∈ P_good, Nat.log 2 (aOf q) ∈ range J := by
    intro q hq
    rw [mem_range]
    have ha_le_d : aOf q ≤ d := by
      have h1 := (hab_spec q hq).2.1
      have h2 : (d : ℝ) ^ (1 - δ) ≤ (d : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hd_ge1 (by dsimp only [δ]; norm_num : 1 - δ ≤
          1)
      exact_mod_cast h1.trans h2
    exact Nat.lt_succ_of_le (Nat.log_mono_right ha_le_d)
  have hJ_le : (J : ℝ) ≤ 2 * Real.log (d : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 d) ≤ (d : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : d ≠ 0)
    have hlog_pow : (Nat.log 2 d : ℝ) * Real.log 2 ≤ Real.log (d : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at h1
    have hlog2 := log_two_gt_two_thirds
    have hnatlog : (Nat.log 2 d : ℝ) ≤ (3 / 2 : ℝ) * Real.log (d : ℝ) := by
      nlinarith only [hlog_pow, hlog2]
    push_cast [J]
    linarith only [hnatlog, hlogd_ge]
  have hJ_pos : 0 < J := Nat.succ_pos _
  -- Pigeonhole: some bucket I has |I| ≥ |P_good| / J
  have hex_j : ∃ j ∈ range J,
      (P_good.card : ℝ) / (J : ℝ) ≤ ((P_good.filter fun q ↦ Nat.log 2 (aOf q) = j).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_lt : (∑ j ∈ range J, ((P_good.filter fun q ↦ Nat.log 2 (aOf q) = j).card : ℝ)) <
        ∑ _j ∈ range J, (P_good.card : ℝ) / (J : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hJ_pos⟩ hall
    have hpart : (∑ j ∈ range J, (P_good.filter fun q ↦ Nat.log 2 (aOf q) = j).card) =
      P_good.card :=
      (Finset.card_eq_sum_card_fiberwise hmaps_J).symm
    rw [← Nat.cast_sum, hpart, sum_const, card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hJ_pos.ne')] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨j₀, _, hj₀_card⟩ := hex_j
  set I := P_good.filter fun q ↦ Nat.log 2 (aOf q) = j₀
  have hI_card_ge : (d : ℝ) / (20 * (Real.log (d : ℝ)) ^ 2) ≤ (I.card : ℝ) := by
    calc (d : ℝ) / (20 * (Real.log (d : ℝ)) ^ 2)
        = ((d : ℝ) / (10 * Real.log (d : ℝ))) / (2 * Real.log (d : ℝ)) := by ring
      _ ≤ (P_good.card : ℝ) / (J : ℝ) :=
          div_le_div₀ (by positivity) hgood_card (by exact_mod_cast hJ_pos) hJ_le
      _ ≤ (I.card : ℝ) := hj₀_card
  have hI_card_ge_log : Real.log (2 * (N : ℝ)) ≤ (I.card : ℝ) := by
    have hden_le : 20 * (Real.log (d : ℝ)) ^ 2 ≤
        80 * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 := by
      have hsq := pow_le_pow_left₀ hlogd_pos.le hlogd_le 2
      linarith only [hsq]
    have h1 : 2 * Real.log (2 * (N : ℝ)) ≤ (d : ℝ) / (20 * (Real.log (d : ℝ)) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * Real.log (2 * (N : ℝ)) * (20 * (Real.log (d : ℝ)) ^ 2)
          ≤ 2 * Real.log (2 * (N : ℝ)) * (80 * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = 160 * Real.log (2 * (N : ℝ)) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 := by ring
        _ ≤ (d : ℝ) := hd_ge_exact
    linarith only [h1, hI_card_ge, hlog2N_pos]
  have hI_ne : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : Real.log (2 * (N : ℝ)) ≤ 0 := by simpa [hemp] using hI_card_ge_log
    linarith only [h0, hlog2N_pos]
  -- Product of all primes in I is ≥ 2 * N
  have hprod_ge : 2 * N ≤ (I.toList).prod := by
    have hge_exp : ∀ q ∈ I, Real.exp 1 ≤ (q : ℝ) := by
      intro q hq
      have hqlo : d / 4 < q := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
      have h1 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 4 ≤ q)
      linarith only [h1, Real.exp_one_lt_d9]
    have hprod_r : (2 * (N : ℝ)) ≤ ((I.toList).prod : ℝ) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
      calc Real.exp (Real.log (2 * (N : ℝ)))
          ≤ Real.exp (I.card : ℝ) := Real.exp_le_exp.mpr hI_card_ge_log
        _ = ∏ _q ∈ I, Real.exp 1 := by
            rw [Finset.prod_const, ← Real.exp_nat_mul, mul_one]
        _ ≤ ∏ q ∈ I, (q : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos 1).le) hge_exp
        _ = ((I.toList).prod : ℝ) := by
            rw [← Nat.cast_prod, ← Finset.prod_toList]
    exact_mod_cast hprod_r
  -- Take shortest prefix of I.toList with product ≥ 2 * N
  obtain ⟨k, hk_le, hk_prod_ge, hk_min⟩ :=
    exists_prefix_prod_ge I.toList (by omega : 1 ≤ 2 * N) hprod_ge
  let L := I.toList.take k
  have hL_len : L.length = k := List.length_take_of_le hk_le
  have hL_nodup : L.Nodup := (Finset.nodup_toList I).take
  let q : Fin k → ℕ := fun i ↦ L.get (Fin.cast hL_len.symm i)
  have hq_inj : Function.Injective q := by
    intro i j h
    have hij := (List.Nodup.get_inj_iff hL_nodup).mp h
    exact Fin.ext (by simpa using congrArg Fin.val hij)
  have hq_mem : ∀ i : Fin k, q i ∈ I := fun i ↦
    Finset.mem_toList.mp (List.mem_of_mem_take (List.get_mem L _))
  have hprod_eq : (∏ i : Fin k, q i) = L.prod := by
    rw [← List.prod_ofFn]
    congr 1
    exact List.ext_get (by simp [hL_len]) (fun i h1 h2 ↦ by simp [q])
  -- Upper bound M ≤ 2 * d * N
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this; simp at hk_prod_ge; omega
  have hprod_le : (∏ i : Fin k, q i) ≤ 2 * d * N := by
    rw [hprod_eq]
    have hlt := hk_min (k - 1) (by omega)
    have hk1 : k - 1 < I.toList.length := by omega
    have hsplit : L = I.toList.take (k - 1) ++ [I.toList[k - 1]'hk1] := by
      calc L = I.toList.take ((k - 1) + 1) := by dsimp only [L]; congr 1; omega
        _ = I.toList.take (k - 1) ++ [I.toList[k - 1]'hk1] :=
            List.take_succ_eq_append_getElem hk1
    rw [hsplit, List.prod_append, List.prod_singleton]
    have hlast_mem : I.toList[k - 1]'hk1 ∈ I :=
      Finset.mem_toList.mp (List.getElem_mem hk1)
    have hlast_le : I.toList[k - 1]'hk1 ≤ d :=
      (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hlast_mem).1).1).2
    nlinarith only [hlt, hlast_le]
  -- Uniform bucket bounds A = max_{q ∈ I} aOf q, B = max_{q ∈ I} bOf q
  set A := (I.image aOf).max' (hI_ne.image aOf)
  set B := (I.image bOf).max' (hI_ne.image bOf)
  have hA_mem : A ∈ I.image aOf := Finset.max'_mem _ _
  have hB_mem : B ∈ I.image bOf := Finset.max'_mem _ _
  obtain ⟨qA, hqA_mem, hqA_eq⟩ := Finset.mem_image.mp hA_mem
  obtain ⟨qB, hqB_mem, hqB_eq⟩ := Finset.mem_image.mp hB_mem
  have hdδ_ge7 : (7 : ℝ) ≤ (d : ℝ) ^ δ := by
    have h1 : Real.exp 2 ≤ (d : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos hd_pos]
      exact Real.exp_le_exp.mpr (by dsimp only [δ]; linarith only [hlogd_ge])
    have h2 : (7 : ℝ) ≤ Real.exp 2 := by
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (7 : ℝ) ≤ (27 / 10 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
    linarith only [h1, h2]
  have h5_lt : (1 : ℝ) < (d : ℝ) ^ δ / 5 := by
    rw [one_lt_div (by norm_num : (0 : ℝ) < 5)]; linarith only [hdδ_ge7]
  have hA_ge2 : 2 ≤ A := by
    have h1 := (hab_lb qA (mem_filter.mp hqA_mem).1).1
    rw [hqA_eq] at h1
    have h1lt : (1 : ℝ) < (A : ℝ) := lt_of_lt_of_le h5_lt h1
    have h1nat : 1 < A := by exact_mod_cast h1lt
    omega
  have hB_ge2 : 2 ≤ B := by
    have h1 := (hab_lb qB (mem_filter.mp hqB_mem).1).2
    rw [hqB_eq] at h1
    have h1lt : (1 : ℝ) < (B : ℝ) := lt_of_lt_of_le h5_lt h1
    have h1nat : 1 < B := by exact_mod_cast h1lt
    omega
  have hA_le : (A : ℝ) ≤ (d : ℝ) ^ (1 - δ) := hqA_eq ▸ (hab_spec qA (mem_filter.mp hqA_mem).1).2.1
  have hB_le : (B : ℝ) ≤ (d : ℝ) ^ (1 - δ) := hqB_eq ▸ (hab_spec qB (mem_filter.mp hqB_mem).1).2.2
  -- Bucket ratio bounds: for all r ∈ I, 2^j₀ ≤ aOf r < 2^(j₀+1)
  have ha_bucket : ∀ r ∈ I, (2 ^ j₀ : ℝ) ≤ (aOf r : ℝ) ∧ (aOf r : ℝ) < (2 ^ (j₀ + 1) : ℝ) := by
    intro r hr
    have hlog_eq : Nat.log 2 (aOf r) = j₀ := (mem_filter.mp hr).2
    have ha_pos : aOf r ≠ 0 := by
      have h1 := (hab_lb r (mem_filter.mp hr).1).1
      intro h0; rw [h0, Nat.cast_zero] at h1; linarith only [h1, h5_lt]
    have hlo : 2 ^ j₀ ≤ aOf r := hlog_eq ▸ Nat.pow_log_le_self 2 ha_pos
    have hhi : aOf r < 2 ^ (j₀ + 1) := hlog_eq ▸ Nat.lt_pow_succ_log_self (by norm_num) (aOf r)
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hA_lt_pow : (A : ℝ) < (2 ^ (j₀ + 1) : ℝ) := hqA_eq ▸ (ha_bucket qA hqA_mem).2
  have hB_le_div : (B : ℝ) ≤ (d : ℝ) / (2 ^ j₀ : ℝ) := by
    have heq := (hab_spec qB (mem_filter.mp hqB_mem).1).1
    have hqB_le : qB - 1 ≤ d := by
      have := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hqB_mem).1).1).2; omega
    have haB_ge := (ha_bucket qB hqB_mem).1
    rw [le_div_iff₀ (by positivity)]
    have hprod : (aOf qB : ℝ) * (B : ℝ) ≤ (d : ℝ) := by
      rw [← hqB_eq]; exact_mod_cast (heq ▸ hqB_le)
    have hB_nn : (0 : ℝ) ≤ (B : ℝ) := by positivity
    nlinarith only [haB_ge, hprod, hB_nn]
  have hk_bounds : (k : ℝ) ≤ 3 * Real.log (2 * (N : ℝ)) / Real.log (d : ℝ) ∧
      (1 : ℝ) / 2 * (Real.log (N : ℝ) / Real.log (d : ℝ)) ≤ (k : ℝ) := by
    constructor
    · -- Every q_i ≥ d / 4 ≥ d^(1/2), and (I.toList.take (k - 1)).prod < 2 * N
      have hlt := hk_min (k - 1) (by omega)
      have hsqrt_le : ∀ i : Fin (k - 1), Real.sqrt (d : ℝ) ≤
          ((I.toList.take (k - 1)).get
            (Fin.cast (List.length_take_of_le (by omega)).symm i) : ℝ) := by
        intro i
        have hmem : (I.toList.take (k - 1)).get
            (Fin.cast (List.length_take_of_le (by omega)).symm i) ∈ I :=
          Finset.mem_toList.mp (List.mem_of_mem_take (List.get_mem _ _))
        have hlo : d / 4 < (I.toList.take (k - 1)).get
            (Fin.cast (List.length_take_of_le (by omega)).symm i) :=
          (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hmem).1).1).1
        have h4 : (d : ℝ) / 4 ≤ ((I.toList.take (k - 1)).get
            (Fin.cast (List.length_take_of_le (by omega)).symm i) : ℝ) := by
          have : d ≤ 4 * ((I.toList.take (k - 1)).get
              (Fin.cast (List.length_take_of_le (by omega)).symm i)) := by omega
          have hcast : (d : ℝ) ≤ 4 * ((I.toList.take (k - 1)).get
              (Fin.cast (List.length_take_of_le (by omega)).symm i) : ℝ) := by exact_mod_cast this
          linarith only [hcast]
        have hsqrt4 : Real.sqrt (d : ℝ) ≤ (d : ℝ) / 4 := by
          have hsq := Real.mul_self_sqrt hd_pos.le
          have h16 : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 16 ≤ d)
          have h4_le : (4 : ℝ) ≤ Real.sqrt (d : ℝ) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
            exact Real.sqrt_le_sqrt (by linarith only [h16])
          have hnn := Real.sqrt_nonneg (d : ℝ)
          nlinarith only [hsq, h4_le, hnn]
        linarith only [h4, hsqrt4]
      have hprod_lb : (Real.sqrt (d : ℝ)) ^ (k - 1) ≤ ((I.toList.take (k - 1)).prod : ℝ) := by
        have hlist_prod : ((I.toList.take (k - 1)).prod : ℝ) =
            ∏ i : Fin (k - 1),
              ((I.toList.take (k - 1)).get
                (Fin.cast (List.length_take_of_le (by omega)).symm i) : ℝ) := by
          rw [← Nat.cast_prod, ← List.prod_ofFn]
          congr 1; congr 1
          exact List.ext_get (by simp [List.length_take_of_le (by omega : k - 1 ≤ I.toList.length)])
            (fun _ _ _ ↦ by simp)
        rw [hlist_prod]
        calc (Real.sqrt (d : ℝ)) ^ (k - 1)
            = ∏ _i : Fin (k - 1), Real.sqrt (d : ℝ) := by simp
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun i _ ↦ hsqrt_le i
      have hlt_r : ((I.toList.take (k - 1)).prod : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hlt
      have hpow_lt : (Real.sqrt (d : ℝ)) ^ (k - 1) < 2 * (N : ℝ) := lt_of_le_of_lt hprod_lb hlt_r
      have hlog_lt := Real.log_lt_log (pow_pos (Real.sqrt_pos.mpr hd_pos) _) hpow_lt
      rw [Real.log_pow, Real.log_sqrt hd_pos.le] at hlog_lt
      have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) / Real.log (d : ℝ) := by
        rw [le_div_iff₀ hlogd_pos]; linarith only [hlog_lt]
      have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring
      have h1_le : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) / Real.log (d : ℝ) := by
        rw [one_le_div hlogd_pos]
        exact hlogd_le.trans (by
          have hsub := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log (2 * (N : ℝ)) / 2)
          rw [Real.log_div hlog2N_pos.ne' (by norm_num)] at hsub
          have hlog2 : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith only [hsub, hlog2])
      rw [hk_cast, show 3 * Real.log (2 * (N : ℝ)) / Real.log (d : ℝ) =
        2 * Real.log (2 * (N : ℝ)) / Real.log (d : ℝ) +
          Real.log (2 * (N : ℝ)) / Real.log (d : ℝ) by ring]
      linarith only [hk1_le, h1_le]
    · -- Lower bound: N ≤ 2 * N ≤ M = ∏ q_i ≤ d^k
      have hprod_le_dk : (∏ i : Fin k, q i) ≤ d ^ k := by
        calc ∏ i : Fin k, q i ≤ ∏ _i : Fin k, d :=
              Finset.prod_le_prod fun i _ ↦
                (mem_Ioc.mp (mem_filter.mp (mem_filter.mp (hq_mem i)).1).1).2
          _ = d ^ k := by simp
      have hN_le_dk : (N : ℝ) ≤ (d : ℝ) ^ k := by
        have : N ≤ d ^ k := (by omega : N ≤ 2 * N).trans (hk_prod_ge.trans (hprod_eq ▸ hprod_le_dk))
        exact_mod_cast this
      have hlog_le := Real.log_le_log hN_pos hN_le_dk
      rw [Real.log_pow] at hlog_le
      have hk_ge : Real.log (N : ℝ) / Real.log (d : ℝ) ≤ (k : ℝ) :=
        (div_le_iff₀ hlogd_pos).mpr hlog_le
      have hnn : 0 ≤ Real.log (N : ℝ) / Real.log (d : ℝ) := by positivity
      linarith only [hk_ge, hnn]
  refine ⟨k, A, B, q, fun i ↦ aOf (q i), fun i ↦ bOf (q i), hq_inj,
    fun i ↦ ?_, fun i ↦ (hab_spec (q i) (mem_filter.mp (hq_mem i)).1).1,
    hA_ge2, hA_le, hB_ge2, hB_le, fun i ↦ ?_, fun i ↦ hab_lb (q i) (mem_filter.mp (hq_mem i)).1,
    hprod_eq.symm ▸ hk_prod_ge, hprod_le, hk_bounds.1, hk_bounds.2⟩
  · have hmem := mem_filter.mp (mem_filter.mp (hq_mem i)).1
    exact ⟨hmem.2.1, (mem_Ioc.mp hmem.1).1, (mem_Ioc.mp hmem.1).2⟩
  · have hmem := hq_mem i
    have hgood := (mem_filter.mp hmem).1
    have ha_leA : aOf (q i) ≤ A := Finset.le_max' _ _ (Finset.mem_image_of_mem aOf hmem)
    have hb_leB : bOf (q i) ≤ B := Finset.le_max' _ _ (Finset.mem_image_of_mem bOf hmem)
    have ha_lo := (ha_bucket (q i) hmem).1
    have ha_hi := (ha_bucket (q i) hmem).2
    have hA_ten : (A : ℝ) / 10 ≤ (aOf (q i) : ℝ) := by
      have h2j : (2 ^ (j₀ + 1) : ℝ) = 2 * (2 ^ j₀ : ℝ) := by ring
      linarith only [hA_lt_pow, ha_lo, h2j]
    have hB_ten : (B : ℝ) / 10 ≤ (bOf (q i) : ℝ) := by
      have heq := (hab_spec (q i) hgood).1
      have hqlo : d / 4 < q i := (mem_Ioc.mp (mem_filter.mp hgood).1).1
      have hq1_ge : (d : ℝ) / 5 ≤ ((q i - 1 : ℕ) : ℝ) := by
        have : d ≤ 5 * (q i - 1) := by omega
        have hcast : (d : ℝ) ≤ 5 * ((q i - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith only [hcast]
      have hprod_ge' : (d : ℝ) / 5 ≤ (2 ^ (j₀ + 1) : ℝ) * (bOf (q i) : ℝ) := by
        have h1 : (aOf (q i) : ℝ) * (bOf (q i) : ℝ) ≤ (2 ^ (j₀ + 1) : ℝ) * (bOf (q i) : ℝ) :=
          mul_le_mul_of_nonneg_right ha_hi.le (by positivity)
        have hcast : ((q i - 1 : ℕ) : ℝ) = (aOf (q i) : ℝ) * (bOf (q i) : ℝ) := by
          exact_mod_cast heq
        linarith only [hq1_ge, h1, hcast]
      have hpow2 : (2 ^ (j₀ + 1) : ℝ) = 2 * (2 ^ j₀ : ℝ) := by ring
      rw [hpow2] at hprod_ge'
      have hdiv_le : (d : ℝ) / (10 * (2 ^ j₀ : ℝ)) ≤ (bOf (q i) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; linarith only [hprod_ge']
      have hB10 : (B : ℝ) / 10 ≤ (d : ℝ) / (10 * (2 ^ j₀ : ℝ)) := by
        rw [show (d : ℝ) / (10 * (2 ^ j₀ : ℝ)) = ((d : ℝ) / (2 ^ j₀ : ℝ)) / 10 by ring]
        linarith only [hB_le_div]
      exact hB10.trans hdiv_le
    exact ⟨hA_ten, ha_leA, hB_ten, hb_leB⟩

/-- **Main smooth shifted-prime product theorem**: with explicit exponent `δ = 1 / 10 ^ 7`,
for all sufficiently large `N` (`N ≥ N₀`), there exist a scale `d`, uniform bounds `A, B ≤ d^(1-δ)`,
and `k` distinct primes `q_0, ..., q_{k-1} ∈ (d / 4, d]` with balanced 2-factorizations
`q_i - 1 = a_i * b_i` in a single dyadic bucket (`A / 10 ≤ a_i ≤ A`, `B / 10 ≤ b_i ≤ B`)
whose product `M = ∏_i q_i` satisfies `2 * N ≤ M ≤ 2 * d * N`. -/
theorem exists_balanced_smooth_shifted_prime_product :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N →
        ∃ (d k A B : ℕ) (q a b : Fin k → ℕ),
          Function.Injective q ∧
          (∀ i : Fin k, (q i).Prime ∧ d / 4 < q i ∧ q i ≤ d) ∧
          (∀ i : Fin k, q i - 1 = a i * b i) ∧
          2 ≤ A ∧ (A : ℝ) ≤ (d : ℝ) ^ (1 - (1 : ℝ) / 10 ^ 7) ∧
          2 ≤ B ∧ (B : ℝ) ≤ (d : ℝ) ^ (1 - (1 : ℝ) / 10 ^ 7) ∧
          (∀ i : Fin k, (A : ℝ) / 10 ≤ (a i : ℝ) ∧ a i ≤ A ∧
            (B : ℝ) / 10 ≤ (b i : ℝ) ∧ b i ≤ B) ∧
          (∀ i : Fin k, (d : ℝ) ^ ((1 : ℝ) / 10 ^ 7) / 5 ≤ (a i : ℝ) ∧
            (d : ℝ) ^ ((1 : ℝ) / 10 ^ 7) / 5 ≤ (b i : ℝ)) ∧
          2 * N ≤ (∏ i : Fin k, q i) ∧ (∏ i : Fin k, q i) ≤ 2 * d * N ∧
          Real.log (N : ℝ) ≤ (d : ℝ) ∧
          (d : ℝ) ≤ 200 * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 ∧
          (k : ℝ) ≤ 3 * Real.log (2 * (N : ℝ)) / Real.log (d : ℝ) ∧
          (1 : ℝ) / 2 * (Real.log (N : ℝ) / Real.log (d : ℝ)) ≤ (k : ℝ) := by
  set N₀ : ℕ := max 16 (Nat.ceil (Real.exp (Real.exp (2 * 10 ^ 7 : ℝ))))
  refine ⟨N₀, le_max_left _ _, fun {N} hN ↦ ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hN_exp : Real.exp (Real.exp (2 * 10 ^ 7 : ℝ)) ≤ (N : ℝ) := by
    have h1 : (Nat.ceil (Real.exp (Real.exp (2 * 10 ^ 7 : ℝ))) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hN
    exact (Nat.le_ceil _).trans h1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : Real.exp (2 * 10 ^ 7 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp (Real.exp (2 * 10 ^ 7 : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) hN_exp
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogN_ge
  have hloglogN_ge : (2 * 10 ^ 7 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
    rw [← Real.log_exp (2 * 10 ^ 7 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hlogN_ge
  have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith only [hloglogN_ge]
  have hlog2N_le : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) hN_pos.ne']
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 7), hlogN_ge]
  have hlog2N_ge_logN : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log hN_pos (by linarith only [hN_pos])
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := lt_of_lt_of_le hlogN_pos hlog2N_ge_logN
  have hloglog2N_le : Real.log (Real.log (2 * (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)) + 1 := by
    have h1 := Real.log_le_log hlog2N_pos hlog2N_le
    rw [Real.log_mul (by norm_num) hlogN_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, hlog2]
  set d : ℕ := Nat.ceil (160 * Real.log (2 * (N : ℝ)) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2)
  have hd_ge_exact :
      160 * Real.log (2 * (N : ℝ)) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 ≤ (d : ℝ) :=
    Nat.le_ceil _
  have hloglog2N_ge : (2 * 10 ^ 7 : ℝ) ≤ Real.log (Real.log (2 * (N : ℝ))) :=
    hloglogN_ge.trans (Real.log_le_log hlogN_pos hlog2N_ge_logN)
  have hd_ge_logN : Real.log (N : ℝ) ≤ (d : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤
        160 * Real.log (2 * (N : ℝ)) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 := by
      have hsq : (1 : ℝ) ≤ (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 := by
        nlinarith only [hloglog2N_ge]
      nlinarith only [hsq, hlog2N_ge_logN, hlogN_pos]
    exact h1.trans hd_ge_exact
  have hd_exp : Real.exp (2 * 10 ^ 7 : ℝ) ≤ (d : ℝ) := hlogN_ge.trans hd_ge_logN
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hd_exp
  have hd_le_200 : (d : ℝ) ≤ 200 * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) hlog2N_pos.le)
      (sq_nonneg _) : 0 ≤ 160 * Real.log (2 * (N : ℝ)) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2)
    have hlog2N_tight : Real.log (2 * (N : ℝ)) ≤ (101 / 100 : ℝ) * Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) hN_pos.ne']
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h100 : (100 : ℝ) ≤ Real.log (N : ℝ) := by
        have h100e : (100 : ℝ) ≤ Real.exp (2 * 10 ^ 7 : ℝ) := by
          linarith [Real.add_one_le_exp (2 * 10 ^ 7 : ℝ)]
        linarith only [h100e, hlogN_ge]
      linarith only [hlog2, h100]
    have hsq_tight : (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 ≤
        (101 / 100 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 := by
      have h1 : Real.log (Real.log (2 * (N : ℝ))) ≤
          (1001 / 1000 : ℝ) * Real.log (Real.log (N : ℝ)) := by
        linarith only [hloglog2N_le, hloglogN_ge]
      calc (Real.log (Real.log (2 * (N : ℝ)))) ^ 2
          ≤ ((1001 / 1000 : ℝ) * Real.log (Real.log (N : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hloglog2N_ge]) h1 2
        _ ≤ (101 / 100 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 := by
            nlinarith only [hloglogN_pos]
    have h1_le : (1 : ℝ) ≤ Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 := by
      have hln1 : (1 : ℝ) ≤ Real.log (N : ℝ) :=
        (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 7)).trans hlogN_ge
      have hlln1 : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 2 := by
        nlinarith only [hloglogN_ge]
      nlinarith only [hln1, hlln1]
    have hprod : 160 * Real.log (2 * (N : ℝ)) * (Real.log (Real.log (2 * (N : ℝ)))) ^ 2 ≤
        160 * ((101 / 100 : ℝ) * Real.log (N : ℝ)) *
          ((101 / 100 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog2N_tight (by norm_num)) hsq_tight
        (by positivity) (by positivity)
    linarith only [hlt, hprod, h1_le]
  have hlogd_le : Real.log (d : ℝ) ≤ 2 * Real.log (Real.log (2 * (N : ℝ))) := by
    have h1 : (d : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 2 := by
      have h200_le : 200 * (Real.log (Real.log (N : ℝ))) ^ 2 ≤ Real.log (N : ℝ) := by
        have hl : Real.log (Real.log (N : ℝ)) ≤ 4 * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
          have := log_le_rpow_div' hlogN_pos (by norm_num : (0 : ℝ) < 1 / 4)
          linarith only [this]
        have hsq : (Real.log (Real.log (N : ℝ))) ^ 2 ≤ 16 * Real.sqrt (Real.log (N : ℝ)) := by
          calc (Real.log (Real.log (N : ℝ))) ^ 2
              ≤ (4 * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ hloglogN_pos.le hl 2
            _ = 16 * ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
            _ = 16 * Real.sqrt (Real.log (N : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hlogN_pos.le, Real.sqrt_eq_rpow]
                norm_num
        have hsqrt_ge : (3200 : ℝ) ≤ Real.sqrt (Real.log (N : ℝ)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3200)]
          refine Real.sqrt_le_sqrt ?_
          have h107 : (3200 : ℝ) ^ 2 ≤ Real.exp (2 * 10 ^ 7 : ℝ) := by
            have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have h30 : (2 : ℝ) ^ 30 ≤ Real.exp 30 := by
              rw [show (30 : ℝ) = (30 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
              exact pow_le_pow_left₀ (by norm_num) he 30
            exact (by norm_num : (3200 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 30).trans
              (h30.trans (Real.exp_le_exp.mpr (by norm_num)))
          linarith only [h107, hlogN_ge]
        have hsq2 : Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ)) =
          Real.log (N : ℝ) :=
          Real.mul_self_sqrt hlogN_pos.le
        have hnn := Real.sqrt_nonneg (Real.log (N : ℝ))
        nlinarith only [hsq, hsqrt_ge, hsq2, hnn]
      calc (d : ℝ) ≤ 200 * Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 := hd_le_200
        _ = Real.log (N : ℝ) * (200 * (Real.log (Real.log (N : ℝ))) ^ 2) := by ring
        _ ≤ Real.log (N : ℝ) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left h200_le hlogN_pos.le
        _ ≤ Real.log (2 * (N : ℝ)) * Real.log (2 * (N : ℝ)) :=
            mul_le_mul hlog2N_ge_logN hlog2N_ge_logN hlogN_pos.le hlog2N_pos.le
        _ = (Real.log (2 * (N : ℝ))) ^ 2 := by ring
    calc Real.log (d : ℝ) ≤ Real.log ((Real.log (2 * (N : ℝ))) ^ 2) := Real.log_le_log hd_pos h1
      _ = 2 * Real.log (Real.log (2 * (N : ℝ))) := by rw [Real.log_pow]; norm_num
  obtain ⟨k, A, B, q, a, b, hq_inj, hq_b, hq_fac, hA2, hA_le, hB2, hB_le, hab_b, hab_lb,
    hM_lo, hM_hi, hk_hi, hk_lo⟩ :=
    exists_balanced_bucket_of_scale hN16 hN_pos hlogN_pos hlog2N_pos hd_ge_exact hd_exp hlogd_le
  exact ⟨d, k, A, B, q, a, b, hq_inj, hq_b, hq_fac, hA2, hA_le, hB2, hB_le, hab_b, hab_lb,
    hM_lo, hM_hi, hd_ge_logN, hd_le_200, hk_hi, hk_lo⟩

end BalancedProduct

end Papers.arxiv_2103_05631
