module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Niu, Rong Ma, Haodong Wang, "On the
   difference between a D. H. Lehmer number and its inverse over short interval",
   arXiv:2104.00216, https://arxiv.org/abs/2104.00216. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00216.Defs

import Papers.arxiv_2104_00216.TrigLemmas
import Papers.arxiv_2104_00216.KloostermanLemmas
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius


/-!
# Finite Fourier Expansions and Divisor-Harmonic Bounds for Inverse Power Moments

This module establishes the finite Fourier decompositions and divisor-harmonic bounds
underlying Lemmas 7 and 8 of Yana Niu, Rong Ma, and Haodong Wang (`arXiv:2104.00216v1`).

## Main declarations

- `Papers.arxiv_2104_00216.sum_divisors_moebius_div_eq_totient_div`,
  `Papers.arxiv_2104_00216.abs_sum_Icc_coprime_natCast_pow_sub_le`: Möbius-totient divisor
  identity and asymptotic evaluation of `∑_{b ≤ xq, (b, q) = 1} b^s`.
- `Papers.arxiv_2104_00216.sum_Icc_sqrt_gcd_div_min_le`,
  `Papers.arxiv_2104_00216.sum_Icc_sqrt_gcd_div_abs_sub_le`: divisor-weighted reciprocal sine
  and cosine harmonic bounds.
- `Papers.arxiv_2104_00216.inversePowerMoment_eq_sum_incompleteKloostermanSum`,
  `Papers.arxiv_2104_00216.altInversePowerMoment_eq_sum_incompleteKloostermanSum`: finite
  Fourier decompositions of `inversePowerMoment` and `altInversePowerMoment` into incomplete
  Kloosterman sums and weighted exponential sums.

## Source correspondence

Anchored to `main.tex` (`arXiv:2104.00216v1`):

- Section 2 Lemma 7 setup (lines 306–340): `sum_divisors_moebius_div_eq_totient_div`,
  `abs_sum_Icc_coprime_natCast_pow_sub_le`, `sum_Icc_sqrt_gcd_div_min_le`,
  `inversePowerMoment_eq_sum_incompleteKloostermanSum`.
- Section 2 Lemma 8 setup (lines 396–415): `sum_Icc_sqrt_gcd_div_abs_sub_le`,
  `altInversePowerMoment_eq_sum_incompleteKloostermanSum`.
-/

@[expose] public section

namespace Papers.arxiv_2104_00216

open Finset ArithmeticFunction
open scoped Moebius

/-! ### Möbius-totient identity and coprime short-interval power sums -/

/-- Euler-Möbius divisor identity `∑_{d ∣ q} μ(d) / d = φ(q) / q` for `q ≥ 1`. -/
theorem sum_divisors_moebius_div_eq_totient_div {q : ℕ} (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors, (μ d : ℝ) / (d : ℝ) = (q.totient : ℝ) / (q : ℝ) := by
  have hinv : ∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℤ) * (x.2 : ℤ) = (n.totient : ℤ) :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq).mp
      (fun n _ ↦ by exact_mod_cast Nat.sum_totient n)
  have hqZ := hinv q hq
  rw [Nat.sum_divisorsAntidiagonal (fun d e ↦ (μ d : ℤ) * (e : ℤ))] at hqZ
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hcast : ∑ d ∈ q.divisors, (μ d : ℝ) * ((q / d : ℕ) : ℝ) = (q.totient : ℝ) := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast (R := ℝ)) hqZ
  calc ∑ d ∈ q.divisors, (μ d : ℝ) / (d : ℝ)
      = ∑ d ∈ q.divisors, ((μ d : ℝ) * ((q / d : ℕ) : ℝ)) / (q : ℝ) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
          have hdR : (d : ℝ) ≠ 0 := by positivity
          have hmul : ((q / d : ℕ) : ℝ) * (d : ℝ) = (q : ℝ) := by
            exact_mod_cast Nat.div_mul_cancel hd_dvd
          rw [div_eq_div_iff hdR hqR]
          calc (μ d : ℝ) * (q : ℝ) = (μ d : ℝ) * (((q / d : ℕ) : ℝ) * (d : ℝ)) := by rw [hmul]
            _ = (μ d : ℝ) * ((q / d : ℕ) : ℝ) * (d : ℝ) := by ring
    _ = (∑ d ∈ q.divisors, (μ d : ℝ) * ((q / d : ℕ) : ℝ)) / (q : ℝ) := by
          rw [← Finset.sum_div]
    _ = (q.totient : ℝ) / (q : ℝ) := by rw [hcast]

private lemma abs_moebius_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
      Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
    norm_num

/-- Asymptotic evaluation of `∑_{1 ≤ b ≤ xq, gcd(b, q) = 1} b^s` for `0 ≤ x ≤ 1` and `q ≥ 1`. -/
theorem abs_sum_Icc_coprime_natCast_pow_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) (s : ℕ) :
    |∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊, (if b.Coprime q then (b : ℝ) ^ s else 0) -
      x ^ (s + 1) * (q.totient : ℝ) * (q : ℝ) ^ s / ((s : ℝ) + 1)| ≤
      2 * (q.divisors.card : ℝ) * (q : ℝ) ^ s := by
  have hq0 : q ≠ 0 := by omega
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hmob : ∀ b : ℕ, (if b.Coprime q then (1 : ℝ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ b then (μ d : ℝ) else 0 := by
    intro b
    have hdiv : q.divisors.filter (· ∣ b) = (b.gcd q).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hq0, ne_eq,
        not_false_eq_true, and_true, Nat.gcd_eq_zero_iff]
      tauto
    rw [← Finset.sum_filter, hdiv]
    have hm : (μ * ArithmeticFunction.zeta : ArithmeticFunction ℤ) (b.gcd q) =
        (1 : ArithmeticFunction ℤ) (b.gcd q) := by
      rw [moebius_mul_coe_zeta]
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
    have hcast := congrArg (Int.cast (R := ℝ)) hm
    rw [Int.cast_sum] at hcast
    rw [hcast]
    by_cases hbc : b.Coprime q
    · rw [Nat.Coprime] at hbc; simp [hbc]
    · rw [Nat.Coprime] at hbc; simp [hbc]
  have hreidx : ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊, (if b.Coprime q then (b : ℝ) ^ s else 0) =
      ∑ d ∈ q.divisors, (μ d : ℝ) * (d : ℝ) ^ s *
        ∑ j ∈ Finset.Icc 1 (⌊x * q⌋₊ / d), (j : ℝ) ^ s := by
    have hstep : ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊, (if b.Coprime q then (b : ℝ) ^ s else 0) =
        ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊, ∑ d ∈ q.divisors,
          if d ∣ b then (μ d : ℝ) * (b : ℝ) ^ s else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have h1 : (if b.Coprime q then (b : ℝ) ^ s else 0) =
          (if b.Coprime q then (1 : ℝ) else 0) * (b : ℝ) ^ s := by split_ifs <;> ring
      rw [h1, hmob b, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> ring
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun j _ ↦ d * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hj.1, ?_⟩,
        dvd_mul_right d j⟩
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hd_pos).mp hj.2
    · intro _ _ _ _ h
      exact Nat.eq_of_mul_eq_mul_left hd_pos h
    · rintro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      rcases hb.2 with ⟨j, rfl⟩
      refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · rcases eq_or_ne j 0 with rfl | hj0
        · simp at hb
        · exact Nat.pos_of_ne_zero hj0
      · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hb.1.2)
    · intro j _
      push_cast
      ring
  have hmain : x ^ (s + 1) * (q.totient : ℝ) * (q : ℝ) ^ s / ((s : ℝ) + 1) =
      ∑ d ∈ q.divisors, (μ d : ℝ) * (d : ℝ) ^ s *
        ((x * (q : ℝ) / (d : ℝ)) ^ (s + 1) / ((s : ℝ) + 1)) := by
    have h1 : x ^ (s + 1) * (q.totient : ℝ) * (q : ℝ) ^ s / ((s : ℝ) + 1) =
        (x ^ (s + 1) * (q : ℝ) ^ (s + 1) / ((s : ℝ) + 1)) *
          ((q.totient : ℝ) / (q : ℝ)) := by
      rw [pow_succ' (q : ℝ) s]
      field_simp [hqR, hs_pos.ne']
    rw [h1, ← sum_divisors_moebius_div_eq_totient_div hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdR : (d : ℝ) ≠ 0 := by positivity
    rw [div_pow, mul_pow, pow_succ' (d : ℝ) s]
    field_simp [hdR, hs_pos.ne']
  rw [hreidx, hmain, ← Finset.sum_sub_distrib]
  calc |∑ d ∈ q.divisors, ((μ d : ℝ) * (d : ℝ) ^ s *
          ∑ j ∈ Finset.Icc 1 (⌊x * q⌋₊ / d), (j : ℝ) ^ s -
        (μ d : ℝ) * (d : ℝ) ^ s *
          ((x * (q : ℝ) / (d : ℝ)) ^ (s + 1) / ((s : ℝ) + 1)))|
      ≤ ∑ d ∈ q.divisors, |(μ d : ℝ) * (d : ℝ) ^ s *
          (∑ j ∈ Finset.Icc 1 (⌊x * q⌋₊ / d), (j : ℝ) ^ s -
            (x * (q : ℝ) / (d : ℝ)) ^ (s + 1) / ((s : ℝ) + 1))| := by
        simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ q.divisors, 2 * (q : ℝ) ^ s := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hdR : (d : ℝ) ≠ 0 := by positivity
        set M := ⌊x * q⌋₊ / d
        have hMd_le : (M : ℝ) ≤ x * (q : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          calc (M : ℝ) * (d : ℝ) = ((M * d : ℕ) : ℝ) := by push_cast; rfl
            _ ≤ (⌊x * q⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x * q⌋₊ d
            _ ≤ x * (q : ℝ) := Nat.floor_le (by positivity)
        have hxq_le_Md : x * (q : ℝ) / (d : ℝ) - (M : ℝ) ≤ 1 := by
          have hlt1 : x * (q : ℝ) < (⌊x * q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x * q)
          have hlt2 : ⌊x * q⌋₊ < (M + 1) * d :=
            (Nat.div_lt_iff_lt_mul hd_pos).mp (Nat.lt_succ_self M)
          have hlt3 : x * (q : ℝ) ≤ ((M : ℝ) + 1) * (d : ℝ) := by
            have hnat : (⌊x * q⌋₊ : ℝ) + 1 ≤ ((M + 1) * d : ℕ) := by
              exact_mod_cast (Nat.succ_le_of_lt hlt2)
            push_cast at hnat
            linarith
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
          linarith
        have hxq_le_qd : x * (q : ℝ) / (d : ℝ) ≤ (q : ℝ) / (d : ℝ) := by
          gcongr
          nlinarith
        have hM_le_qd : (M : ℝ) ≤ (q : ℝ) / (d : ℝ) := hMd_le.trans hxq_le_qd
        have hpow_M : (M : ℝ) ^ s ≤ ((q : ℝ) / (d : ℝ)) ^ s :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_qd s
        have hpow_xq : (x * (q : ℝ) / (d : ℝ)) ^ s ≤ ((q : ℝ) / (d : ℝ)) ^ s :=
          pow_le_pow_left₀ (by positivity) hxq_le_qd s
        have hsum_bds := sum_Icc_natCast_pow_bounds M s
        have hdiff_pow : (x * (q : ℝ) / (d : ℝ)) ^ (s + 1) - (M : ℝ) ^ (s + 1) ≤
            ((s : ℝ) + 1) * ((q : ℝ) / (d : ℝ)) ^ s := by
          have h1 := pow_sub_pow_le (Nat.cast_nonneg M) hMd_le s
          have h2 : ((s : ℝ) + 1) * (x * (q : ℝ) / (d : ℝ) - (M : ℝ)) *
              (x * (q : ℝ) / (d : ℝ)) ^ s ≤ ((s : ℝ) + 1) * 1 * ((q : ℝ) / (d : ℝ)) ^ s := by
            gcongr
          linarith
        have hdiff_div : (x * (q : ℝ) / (d : ℝ)) ^ (s + 1) / ((s : ℝ) + 1) -
            (M : ℝ) ^ (s + 1) / ((s : ℝ) + 1) ≤ ((q : ℝ) / (d : ℝ)) ^ s := by
          rw [← sub_div, div_le_iff₀ hs_pos]
          linarith
        have hM_le_xq_div : (M : ℝ) ^ (s + 1) / ((s : ℝ) + 1) ≤
            (x * (q : ℝ) / (d : ℝ)) ^ (s + 1) / ((s : ℝ) + 1) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg M) hMd_le (s + 1)) hs_pos.le
        have hinner : |∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ s -
            (x * (q : ℝ) / (d : ℝ)) ^ (s + 1) / ((s : ℝ) + 1)| ≤
            2 * ((q : ℝ) / (d : ℝ)) ^ s := by
          rw [abs_le]
          have hnn : (0 : ℝ) ≤ ((q : ℝ) / (d : ℝ)) ^ s := by positivity
          exact ⟨by linarith [hsum_bds.1], by linarith [hsum_bds.2]⟩
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ s)]
        calc |(μ d : ℝ)| * (d : ℝ) ^ s * |∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ s -
              (x * (q : ℝ) / (d : ℝ)) ^ (s + 1) / ((s : ℝ) + 1)|
            ≤ 1 * (d : ℝ) ^ s * (2 * ((q : ℝ) / (d : ℝ)) ^ s) := by
              gcongr
              exact abs_moebius_le_one d
          _ = 2 * (q : ℝ) ^ s := by
              rw [div_pow]
              field_simp [hdR]
    _ = 2 * (q.divisors.card : ℝ) * (q : ℝ) ^ s := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ### Divisor-weighted reciprocal sine and cosine sums -/

private lemma sum_Icc_sqrt_gcd_div_le {q M : ℕ} (hq : 1 ≤ q) (hMq : M ≤ q) :
    ∑ k ∈ Finset.Icc 1 M, Real.sqrt (Nat.gcd k q) / (k : ℝ) ≤
      (q.divisors.card : ℝ) * (Real.log q + 1) := by
  have hq0 : q ≠ 0 := by omega
  have hsplit : ∑ k ∈ Finset.Icc 1 M, Real.sqrt (Nat.gcd k q) / (k : ℝ) =
      ∑ d ∈ q.divisors, ∑ k ∈ Finset.Icc 1 M,
        if d = Nat.gcd k q then Real.sqrt d / (k : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmem : Nat.gcd k q ∈ q.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k q, hq0⟩
    rw [Finset.sum_ite_eq' q.divisors (Nat.gcd k q), ite_eq_left hmem]
  rw [hsplit]
  have hdiv_le : ∀ d ∈ q.divisors,
      (∑ k ∈ Finset.Icc 1 M, if d = Nat.gcd k q then Real.sqrt d / (k : ℝ) else 0) ≤
        Real.log q + 1 := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdR : (d : ℝ) ≠ 0 := by positivity
    rw [← Finset.sum_filter]
    have hle_div : ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ d = Nat.gcd k q),
        Real.sqrt d / (k : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 (M / d), Real.sqrt d / ((d * j : ℕ) : ℝ) := by
      have hinj : Set.InjOn (fun k ↦ k / d)
          (↑((Finset.Icc 1 M).filter (fun k ↦ d = Nat.gcd k q)) : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
        dsimp only at h
        have hd1 : d ∣ k₁ := hk₁.2 ▸ Nat.gcd_dvd_left k₁ q
        have hd2 : d ∣ k₂ := hk₂.2 ▸ Nat.gcd_dvd_left k₂ q
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, h]
      have himg : ∑ j ∈ ((Finset.Icc 1 M).filter (fun k ↦ d = Nat.gcd k q)).image (fun k ↦ k / d),
            Real.sqrt d / ((d * j : ℕ) : ℝ) =
          ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ d = Nat.gcd k q),
            Real.sqrt d / ((d * (k / d) : ℕ) : ℝ) := Finset.sum_image hinj
      calc ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ d = Nat.gcd k q),
            Real.sqrt d / (k : ℝ)
          = ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ d = Nat.gcd k q),
              Real.sqrt d / ((d * (k / d) : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp only [Finset.mem_filter] at hk
            have hd_dvd : d ∣ k := hk.2 ▸ Nat.gcd_dvd_left k q
            rw [Nat.mul_div_cancel' hd_dvd]
        _ = ∑ j ∈ ((Finset.Icc 1 M).filter (fun k ↦ d = Nat.gcd k q)).image (fun k ↦ k / d),
              Real.sqrt d / ((d * j : ℕ) : ℝ) := himg.symm
        _ ≤ ∑ j ∈ Finset.Icc 1 (M / d), Real.sqrt d / ((d * j : ℕ) : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
            have hd_dvd : d ∣ k := hk.2 ▸ Nat.gcd_dvd_left k q
            exact ⟨Nat.div_pos (Nat.le_of_dvd hk.1.1 hd_dvd) hd_pos, Nat.div_le_div_right hk.1.2⟩
    have hsqrt_le : Real.sqrt d ≤ (d : ℝ) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
      calc Real.sqrt d ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (d : ℝ) := Real.sqrt_sq (by positivity)
    have hterm : ∑ j ∈ Finset.Icc 1 (M / d), Real.sqrt d / ((d * j : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 q, (j : ℝ)⁻¹ := by
      have h1 : ∑ j ∈ Finset.Icc 1 (M / d), Real.sqrt d / ((d * j : ℕ) : ℝ) ≤
          ∑ j ∈ Finset.Icc 1 (M / d), (j : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
        push_cast
        rw [div_le_iff₀ (by positivity)]
        calc Real.sqrt d ≤ (d : ℝ) := hsqrt_le
          _ = (j : ℝ)⁻¹ * ((d : ℝ) * (j : ℝ)) := by field_simp [hj_pos.ne']
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right ((Nat.div_le_self M d).trans hMq)) fun _ _ _ ↦ by positivity)
    exact (hle_div.trans hterm).trans (Nat.sum_Icc_inv_le_log_add_one hq)
  exact (Finset.sum_le_sum hdiv_le).trans (by simp [nsmul_eq_mul, mul_add])

private lemma gcd_sub_right_eq {q m : ℕ} (hmq : m ≤ q) :
    Nat.gcd (q - m) q = Nat.gcd m q := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have : m = q - (q - m) := (Nat.sub_sub_self hmq).symm
    nth_rw 2 [this]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  · exact Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _)

/-- Divisor-weighted reciprocal sine sum bound for `q ≥ 1`:
`∑_{m=1}^{q-1} sqrt(gcd(m, q)) / (2 * min(m, q - m)) ≤ τ(q) * (log q + 1)`. -/
theorem sum_Icc_sqrt_gcd_div_min_le {q : ℕ} (hq : 1 ≤ q) :
    ∑ m ∈ Finset.Icc 1 (q - 1),
      Real.sqrt (Nat.gcd m q) / (2 * ((min m (q - m) : ℕ) : ℝ)) ≤
      (q.divisors.card : ℝ) * (Real.log q + 1) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp
  have hsplit : Finset.Icc 1 (q - 1) =
      Finset.Icc 1 (q / 2) ∪ Finset.Icc (q / 2 + 1) (q - 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (q / 2)) (Finset.Icc (q / 2 + 1) (q - 1)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∑ m ∈ Finset.Icc 1 (q / 2),
      Real.sqrt (Nat.gcd m q) / (2 * ((min m (q - m) : ℕ) : ℝ)) =
      ∑ m ∈ Finset.Icc 1 (q / 2), Real.sqrt (Nat.gcd m q) / (2 * (m : ℝ)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [min_eq_left (by omega)]
  have hright : ∑ m ∈ Finset.Icc (q / 2 + 1) (q - 1),
      Real.sqrt (Nat.gcd m q) / (2 * ((min m (q - m) : ℕ) : ℝ)) ≤
      ∑ u ∈ Finset.Icc 1 (q / 2), Real.sqrt (Nat.gcd u q) / (2 * (u : ℝ)) := by
    have hinj : ∑ m ∈ Finset.Icc (q / 2 + 1) (q - 1),
        Real.sqrt (Nat.gcd m q) / (2 * ((min m (q - m) : ℕ) : ℝ)) =
        ∑ u ∈ Finset.Icc 1 (q - (q / 2 + 1)),
          Real.sqrt (Nat.gcd u q) / (2 * (u : ℝ)) := by
      refine Finset.sum_bij (fun m _ ↦ q - m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro u hu; rw [Finset.mem_Icc] at hu
        exact ⟨q - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Icc] at hm
        rw [min_eq_right (by omega), gcd_sub_right_eq (by omega)]
    rw [hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      fun _ _ _ ↦ by positivity
  have htwo : ∑ m ∈ Finset.Icc 1 (q / 2), Real.sqrt (Nat.gcd m q) / (2 * (m : ℝ)) +
      ∑ u ∈ Finset.Icc 1 (q / 2), Real.sqrt (Nat.gcd u q) / (2 * (u : ℝ)) =
      ∑ m ∈ Finset.Icc 1 (q / 2), Real.sqrt (Nat.gcd m q) / (m : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  linarith [add_le_add_left hright
      (∑ m ∈ Finset.Icc 1 (q / 2), Real.sqrt (Nat.gcd m q) / (2 * (m : ℝ))),
    sum_Icc_sqrt_gcd_div_le hq (Nat.div_le_self q 2)]

private lemma gcd_natAbs_sub_two_mul_eq {q : ℕ} (hodd : Odd q) (m : ℕ) :
    Nat.gcd (Int.natAbs ((q : ℤ) - 2 * m)) q = Nat.gcd m q := by
  have hcop2 : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro hd
    rcases hodd with ⟨k, rfl⟩
    omega)
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    set g := Nat.gcd (Int.natAbs ((q : ℤ) - 2 * m)) q
    have hgq : g ∣ q := Nat.gcd_dvd_right _ _
    have hga : (g : ℤ) ∣ (q : ℤ) - 2 * (m : ℤ) :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hg2m : g ∣ 2 * m := by
      have hdvdZ : ((2 * m : ℕ) : ℤ) = (q : ℤ) - ((q : ℤ) - 2 * (m : ℤ)) := by
        push_cast; ring
      have hdvdG : ((g : ℕ) : ℤ) ∣ ((2 * m : ℕ) : ℤ) := by
        rw [hdvdZ]
        exact dvd_sub (Int.natCast_dvd.mpr hgq) hga
      exact Int.ofNat_dvd.mp hdvdG
    exact (Nat.Coprime.symm (hcop2.coprime_dvd_right hgq)).dvd_of_dvd_mul_left hg2m
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    refine Int.natCast_dvd.mp ?_
    exact dvd_sub (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
      (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) 2)

/-- Divisor-weighted reciprocal cosine sum bound for odd `q ≥ 1`:
`∑_{m=1}^q sqrt(gcd(m, q)) / |q - 2m| ≤ 2 * τ(q) * (log q + 1)`. -/
theorem sum_Icc_sqrt_gcd_div_abs_sub_le {q : ℕ} (hodd : Odd q) :
    ∑ m ∈ Finset.Icc 1 q, Real.sqrt (Nat.gcd m q) / |(q : ℝ) - 2 * m| ≤
      2 * (q.divisors.card : ℝ) * (Real.log q + 1) := by
  have hq : 1 ≤ q := hodd.pos
  have hsplit : Finset.Icc 1 q =
      Finset.Icc 1 (q / 2) ∪ Finset.Icc (q / 2 + 1) q := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (q / 2)) (Finset.Icc (q / 2 + 1) q) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∑ m ∈ Finset.Icc 1 (q / 2), Real.sqrt (Nat.gcd m q) / |(q : ℝ) - 2 * m| ≤
      ∑ k ∈ Finset.Icc 1 q, Real.sqrt (Nat.gcd k q) / (k : ℝ) := by
    have hinj : Set.InjOn (fun m ↦ q - 2 * m) (↑(Finset.Icc 1 (q / 2)) : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
      dsimp only at h
      rcases hodd with ⟨k, rfl⟩
      omega
    have himg : ∑ k ∈ (Finset.Icc 1 (q / 2)).image (fun m ↦ q - 2 * m),
          Real.sqrt (Nat.gcd k q) / (k : ℝ) =
        ∑ m ∈ Finset.Icc 1 (q / 2),
          Real.sqrt (Nat.gcd (q - 2 * m) q) / ((q - 2 * m : ℕ) : ℝ) := Finset.sum_image hinj
    calc ∑ m ∈ Finset.Icc 1 (q / 2), Real.sqrt (Nat.gcd m q) / |(q : ℝ) - 2 * m|
        = ∑ m ∈ Finset.Icc 1 (q / 2),
            Real.sqrt (Nat.gcd (q - 2 * m) q) / ((q - 2 * m : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp only [Finset.mem_Icc] at hm
          have hnonneg : (0 : ℝ) ≤ (q : ℝ) - 2 * m := by
            have : 2 * m ≤ q := by omega
            exact sub_nonneg.mpr (by exact_mod_cast this)
          have habs : |(q : ℝ) - 2 * m| = ((q - 2 * m : ℕ) : ℝ) := by
            rw [abs_of_nonneg hnonneg, Nat.cast_sub (by omega)]
            push_cast
            ring
          have hgcd : Nat.gcd (q - 2 * m) q = Nat.gcd m q := by
            have h1 := gcd_natAbs_sub_two_mul_eq hodd m
            have h2 : Int.natAbs ((q : ℤ) - 2 * m) = q - 2 * m := by
              have : (q : ℤ) - 2 * m = ((q - 2 * m : ℕ) : ℤ) := by omega
              rw [this, Int.natAbs_natCast]
            rwa [h2] at h1
          rw [habs, hgcd]
      _ = ∑ k ∈ (Finset.Icc 1 (q / 2)).image (fun m ↦ q - 2 * m),
            Real.sqrt (Nat.gcd k q) / (k : ℝ) := himg.symm
      _ ≤ ∑ k ∈ Finset.Icc 1 q, Real.sqrt (Nat.gcd k q) / (k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
          simp only [Finset.mem_Icc] at hm ⊢
          rcases hodd with ⟨k, rfl⟩
          omega
  have hright : ∑ m ∈ Finset.Icc (q / 2 + 1) q, Real.sqrt (Nat.gcd m q) / |(q : ℝ) - 2 * m| ≤
      ∑ k ∈ Finset.Icc 1 q, Real.sqrt (Nat.gcd k q) / (k : ℝ) := by
    have hinj : Set.InjOn (fun m ↦ 2 * m - q) (↑(Finset.Icc (q / 2 + 1) q) : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
      dsimp only at h
      rcases hodd with ⟨k, rfl⟩
      omega
    have himg : ∑ k ∈ (Finset.Icc (q / 2 + 1) q).image (fun m ↦ 2 * m - q),
          Real.sqrt (Nat.gcd k q) / (k : ℝ) =
        ∑ m ∈ Finset.Icc (q / 2 + 1) q,
          Real.sqrt (Nat.gcd (2 * m - q) q) / ((2 * m - q : ℕ) : ℝ) := Finset.sum_image hinj
    calc ∑ m ∈ Finset.Icc (q / 2 + 1) q, Real.sqrt (Nat.gcd m q) / |(q : ℝ) - 2 * m|
        = ∑ m ∈ Finset.Icc (q / 2 + 1) q,
            Real.sqrt (Nat.gcd (2 * m - q) q) / ((2 * m - q : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp only [Finset.mem_Icc] at hm
          have hnonneg : (0 : ℝ) ≤ 2 * (m : ℝ) - (q : ℝ) := by
            have : q ≤ 2 * m := by omega
            exact sub_nonneg.mpr (by exact_mod_cast this)
          have habs : |(q : ℝ) - 2 * m| = ((2 * m - q : ℕ) : ℝ) := by
            rw [abs_sub_comm, abs_of_nonneg hnonneg, Nat.cast_sub (by omega)]
            push_cast
            ring
          have hgcd : Nat.gcd (2 * m - q) q = Nat.gcd m q := by
            have h1 := gcd_natAbs_sub_two_mul_eq hodd m
            have h2 : Int.natAbs ((q : ℤ) - 2 * m) = 2 * m - q := by
              have : (q : ℤ) - 2 * m = -((2 * m - q : ℕ) : ℤ) := by omega
              rw [this, Int.natAbs_neg, Int.natAbs_natCast]
            rwa [h2] at h1
          rw [habs, hgcd]
      _ = ∑ k ∈ (Finset.Icc (q / 2 + 1) q).image (fun m ↦ 2 * m - q),
            Real.sqrt (Nat.gcd k q) / (k : ℝ) := himg.symm
      _ ≤ ∑ k ∈ Finset.Icc 1 q, Real.sqrt (Nat.gcd k q) / (k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
          simp only [Finset.mem_Icc] at hm ⊢
          rcases hodd with ⟨k, rfl⟩
          omega
  linarith [sum_Icc_sqrt_gcd_div_le hq le_rfl]

/-! ### Finite Fourier expansions of mixed and alternating inverse power moments -/

private lemma fourier_expansion_short_interval {x : ℝ} (hx1 : x ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) (u v : ℕ → ℂ) :
    (q : ℂ)⁻¹ ^ 2 * ∑ m ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q,
      incompleteKloostermanSum x m n q *
        (∑ c ∈ Finset.Icc 1 q, u c * CircleMethod.stdExp (-((m : ℝ) * c / q))) *
        (∑ d ∈ Finset.Icc 1 q, v d * CircleMethod.stdExp (-((n : ℝ) * d / q))) =
      ∑ a ∈ Finset.Icc 1 q, ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
        if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then u a * v b else 0 := by
  classical
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfl_le : ⌊x * q⌋₊ ≤ q := Nat.floor_le_of_le (by nlinarith)
  have hexpand : ∑ m ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q,
        incompleteKloostermanSum x m n q *
          (∑ c ∈ Finset.Icc 1 q, u c * CircleMethod.stdExp (-((m : ℝ) * c / q))) *
          (∑ d ∈ Finset.Icc 1 q, v d * CircleMethod.stdExp (-((n : ℝ) * d / q))) =
      ∑ a ∈ Finset.Icc 1 q, ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
        ∑ c ∈ Finset.Icc 1 q, ∑ d ∈ Finset.Icc 1 q,
          (if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then u c * v d else 0) *
            (∑ m ∈ Finset.Icc 1 q, CircleMethod.stdExp ((m : ℝ) * ((a : ℤ) - c) / q)) *
            (∑ n ∈ Finset.Icc 1 q, CircleMethod.stdExp ((n : ℝ) * ((b : ℤ) - d) / q)) := by
    simp_rw [incompleteKloostermanSum_def, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    conv_lhs =>
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hcond : a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q]
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      have hexp : CircleMethod.stdExp (((a : ℝ) * m + (b : ℝ) * n) / q) *
          CircleMethod.stdExp (-((m : ℝ) * c / q)) *
          CircleMethod.stdExp (-((n : ℝ) * d / q)) =
          CircleMethod.stdExp ((m : ℝ) * ((a : ℤ) - c) / q) *
          CircleMethod.stdExp ((n : ℝ) * ((b : ℤ) - d) / q) := by
        rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
        congr 1
        push_cast
        ring
      calc CircleMethod.stdExp (((a : ℝ) * m + (b : ℝ) * n) / q) *
            (u c * CircleMethod.stdExp (-((m : ℝ) * c / q))) *
            (v d * CircleMethod.stdExp (-((n : ℝ) * d / q)))
          = (u c * v d) * (CircleMethod.stdExp (((a : ℝ) * m + (b : ℝ) * n) / q) *
              CircleMethod.stdExp (-((m : ℝ) * c / q)) *
              CircleMethod.stdExp (-((n : ℝ) * d / q))) := by ring
        _ = u c * v d * CircleMethod.stdExp ((m : ℝ) * ((a : ℤ) - c) / q) *
              CircleMethod.stdExp ((n : ℝ) * ((b : ℤ) - d) / q) := by rw [hexp]; ring
    · rw [ite_eq_right hcond, ite_eq_right hcond]
      ring
  rw [hexpand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb_q : b ∈ Finset.Icc 1 q := Finset.Icc_subset_Icc_right hfl_le hb
  have hinner : ∑ c ∈ Finset.Icc 1 q, ∑ d ∈ Finset.Icc 1 q,
        (if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then u c * v d else 0) *
          (∑ m ∈ Finset.Icc 1 q, CircleMethod.stdExp ((m : ℝ) * ((a : ℤ) - c) / q)) *
          (∑ n ∈ Finset.Icc 1 q, CircleMethod.stdExp ((n : ℝ) * ((b : ℤ) - d) / q)) =
      (q : ℂ) ^ 2 *
        (if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then u a * v b else 0) := by
    have hcd : ∑ c ∈ Finset.Icc 1 q, ∑ d ∈ Finset.Icc 1 q,
          (if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then u c * v d else 0) *
            (∑ m ∈ Finset.Icc 1 q, CircleMethod.stdExp ((m : ℝ) * ((a : ℤ) - c) / q)) *
            (∑ n ∈ Finset.Icc 1 q, CircleMethod.stdExp ((n : ℝ) * ((b : ℤ) - d) / q)) =
        ∑ c ∈ Finset.Icc 1 q, if c = a then
          ∑ d ∈ Finset.Icc 1 q, if d = b then
            (q : ℂ) ^ 2 *
              (if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then u a * v b else 0)
          else 0
        else 0 := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [sum_Icc_stdExp_sub_div_eq hq ha hc]
      by_cases hca : a = c
      · subst hca
        rw [ite_eq_left rfl, ite_eq_left rfl]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [sum_Icc_stdExp_sub_div_eq hq hb_q hd]
        by_cases hdb : b = d
        · subst hdb
          rw [ite_eq_left rfl, ite_eq_left rfl]
          ring
        · rw [ite_eq_right hdb, ite_eq_right (Ne.symm hdb)]
          ring
      · rw [ite_eq_right hca, ite_eq_right (Ne.symm hca)]
        refine Finset.sum_eq_zero fun d _ ↦ by ring
    rw [hcd, Finset.sum_ite_eq' (Finset.Icc 1 q) a, ite_eq_left ha,
      Finset.sum_ite_eq' (Finset.Icc 1 q) b, ite_eq_left hb_q]
  rw [hinner, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hq0), one_mul]

/-- Exact finite Fourier identity for `inversePowerMoment` when `x ≤ 1` and `q ≥ 1`. -/
theorem inversePowerMoment_eq_sum_incompleteKloostermanSum {x : ℝ} (hx1 : x ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) (r s : ℕ) :
    ((inversePowerMoment x q r s : ℝ) : ℂ) =
      (q : ℂ)⁻¹ ^ 2 * ∑ m ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q,
        incompleteKloostermanSum x m n q *
          powerExpSum q (-m) r * powerExpSum q (-n) s := by
  classical
  have h1 := fourier_expansion_short_interval hx1 hq
    (fun c : ℕ ↦ (c : ℂ) ^ r) (fun d : ℕ ↦ (d : ℂ) ^ s)
  have hK : ∀ (m : ℕ) (t : ℕ), powerExpSum q (-(m : ℤ)) t =
      ∑ c ∈ Finset.Icc 1 q, (c : ℂ) ^ t * CircleMethod.stdExp (-((m : ℝ) * c / q)) := by
    intro m t
    rw [powerExpSum_def]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 2
    push_cast
    ring
  simp_rw [powerExpSum_def]
  have hK' : ∀ (m : ℕ) (t : ℕ),
      ∑ c ∈ Finset.Icc 1 q, (c : ℂ) ^ t * CircleMethod.stdExp ((c : ℝ) * (-(m : ℤ) : ℤ) / q) =
      ∑ c ∈ Finset.Icc 1 q, (c : ℂ) ^ t * CircleMethod.stdExp (-((m : ℝ) * c / q)) := by
    intro m t
    rw [← powerExpSum_def, hK]
  simp_rw [hK']
  rw [h1, inversePowerMoment_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hcond : a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q]
  · rw [ite_eq_left hcond, ite_eq_left hcond]
    push_cast
    rfl
  · rw [ite_eq_right hcond, ite_eq_right hcond, Complex.ofReal_zero]

/-- Exact finite Fourier identity for `altInversePowerMoment` when `x ≤ 1` and `q ≥ 1`. -/
theorem altInversePowerMoment_eq_sum_incompleteKloostermanSum {x : ℝ} (hx1 : x ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) (r s : ℕ) :
    ((altInversePowerMoment x q r s : ℝ) : ℂ) =
      (q : ℂ)⁻¹ ^ 2 * ∑ m ∈ Finset.Icc 1 q, ∑ n ∈ Finset.Icc 1 q,
        incompleteKloostermanSum x m n q *
          altPowerExpSum q (-m) r * altPowerExpSum q (-n) s := by
  classical
  have h1 := fourier_expansion_short_interval hx1 hq
    (fun c : ℕ ↦ (-1 : ℂ) ^ c * (c : ℂ) ^ r) (fun d : ℕ ↦ (-1 : ℂ) ^ d * (d : ℂ) ^ s)
  have hH : ∀ (m : ℕ) (t : ℕ), altPowerExpSum q (-(m : ℤ)) t =
      ∑ c ∈ Finset.Icc 1 q,
        (-1 : ℂ) ^ c * (c : ℂ) ^ t * CircleMethod.stdExp (-((m : ℝ) * c / q)) := by
    intro m t
    rw [altPowerExpSum_def]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 2
    push_cast
    ring
  simp_rw [altPowerExpSum_def]
  have hH' : ∀ (m : ℕ) (t : ℕ),
      ∑ c ∈ Finset.Icc 1 q,
        (-1 : ℂ) ^ c * (c : ℂ) ^ t * CircleMethod.stdExp ((c : ℝ) * (-(m : ℤ) : ℤ) / q) =
      ∑ c ∈ Finset.Icc 1 q,
        (-1 : ℂ) ^ c * (c : ℂ) ^ t * CircleMethod.stdExp (-((m : ℝ) * c / q)) := by
    intro m t
    rw [← altPowerExpSum_def, hH]
  simp_rw [hH']
  rw [h1, altInversePowerMoment_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hcond : a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q]
  · rw [ite_eq_left hcond, ite_eq_left hcond]
    push_cast
    rw [pow_add]
    ring
  · rw [ite_eq_right hcond, ite_eq_right hcond, Complex.ofReal_zero]


end Papers.arxiv_2104_00216
