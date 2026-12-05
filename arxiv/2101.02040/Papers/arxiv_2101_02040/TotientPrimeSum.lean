module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "Some remarks on sum of
   Euler's totient function", arXiv:2101.02040v1 (submitted 2020-12-28; announced 2021),
   https://arxiv.org/abs/2101.02040. Original paper copyright (c) 2020 Es-said En-naoui, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2101_02040.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Totient Sums over Prime Multiples

This module formalizes the prime-multiple totient partial sum identities of Section 2 of
Es-said En-naoui, *"Some remarks on sum of Euler's totient function"*, `arXiv:2101.02040v1`
(`arxiv_five.tex`), under standard Lean axioms.

## Main declarations

- `totientCoprimePartialSum`: the coprime totient partial sum
  `∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · p), k.totient`, with `_def`, `_zero_left`,
  `_one_left`, and `_succ` API.
- `totientDvdPartialSum`: the prime-multiple totient partial sum
  `∑ k ∈ (Finset.Icc 1 n).filter (p ∣ ·), k.totient`, with `_def`, `_zero_left`, `_zero_right`,
  `_succ`, `_eq_zero_of_lt`, `_one_left`, `_pos_iff`, and `_eq_totientMulPartialSum` API.
- `totientPartialSum_eq_coprime_add_dvd` and `totientPartialSum_eq_coprime_add_dvd_all`:
  partition identity `Nat.totientPartialSum n = totientCoprimePartialSum n p +
  totientDvdPartialSum n p` for prime `p`.
- `totientDvdPartialSum_rec` and `totientDvdPartialSum_rec_floor`: one-step recursion
  `totientDvdPartialSum n p = (p - 1) * Nat.totientPartialSum (n / p) +
  totientDvdPartialSum (n / p) p`.
- `totientDvdPartialSum_eq_sum_add_rem`: `k`-step iterated expansion with remainder.
- `totientDvdPartialSum_eq_sum_floor_logb` and `totientDvdPartialSum_eq_sum_natLog`: closed-form
  logarithmic expansion of `totientDvdPartialSum n p` for `2 ≤ n` and prime `p`.
- `totientDvdPartialSum_prime_mul`, `cast_totientDvdPartialSum_prime_mul_div_rat`,
  `cast_totientDvdPartialSum_prime_mul_div_real`, `totientDvdPartialSum_two_mul`,
  `totientDvdPartialSum_prime_mul_div_eq_iff`, `totientDvdPartialSum_prime_mul_div_ne_of_gt_two`,
  `not_totientDvdPartialSum_prime_mul_div_eq_rat`,
  `not_totientDvdPartialSum_prime_mul_div_eq_real`,
  `not_totientDvdPartialSum_prime_mul_div_eq_nat`,
  `not_forall_totientDvdPartialSum_prime_mul_div_eq_rat`, and
  `not_forall_totientDvdPartialSum_prime_mul_div_eq_real`: exact evaluation at `p * n`,
  specialization at `p = 2`, characterization of when the unscaled right-hand side holds,
  concrete counterexamples at `p = 3`, `n = 3`, and universal disproofs of the unscaled remark.

## Source correspondence

All references are to `arxiv_five.tex` (`arXiv:2101.02040v1`):

- Section 2, Equation `(2)` (`\label{equa1}`): `totientPartialSum_eq_coprime_add_dvd` (and
  unconstrained `totientPartialSum_eq_coprime_add_dvd_all`).
- Section 2, Equation `(4)` (`\label{equa4}`): `totientDvdPartialSum_rec` and
  `totientDvdPartialSum_rec_floor`.
- Section 2, Theorem 5 (`\label{thm3a}`, Equation `(3)`): `totientDvdPartialSum_eq_sum_floor_logb`
  and `totientDvdPartialSum_eq_sum_natLog` (via `totientDvdPartialSum_eq_sum_add_rem`).
- Section 2, Remark 6 following Theorem 5 (lines 213–219):
  `totientDvdPartialSum_prime_mul`, `cast_totientDvdPartialSum_prime_mul_div_rat`,
  `cast_totientDvdPartialSum_prime_mul_div_real`, `totientDvdPartialSum_two_mul`,
  `totientDvdPartialSum_prime_mul_div_eq_iff`, `totientDvdPartialSum_prime_mul_div_ne_of_gt_two`,
  the counterexamples `not_totientDvdPartialSum_prime_mul_div_eq_rat`,
  `not_totientDvdPartialSum_prime_mul_div_eq_real`,
  `not_totientDvdPartialSum_prime_mul_div_eq_nat`, and the universal disproofs
  `not_forall_totientDvdPartialSum_prime_mul_div_eq_rat`,
  `not_forall_totientDvdPartialSum_prime_mul_div_eq_real`.

## Formalization notes

In `arxiv_five.tex` (`arXiv:2101.02040v1`), Section 2, Remark 6
immediately following Theorem 5 (lines 213–219), the first displayed identity states
`Δ(p * n, p) / (p - 1) = Ψ(n) + Δ(n, p)` for every prime `p`. From Equation `(4)`
(`\label{equa4}`) applied at `p * n`, we have `Δ(p * n, p) = (p - 1) * Ψ(n) + Δ(n, p)`, so
dividing by `p - 1` yields `Δ(p * n, p) / (p - 1) = Ψ(n) + Δ(n, p) / (p - 1)`
(`cast_totientDvdPartialSum_prime_mul_div_rat`, `cast_totientDvdPartialSum_prime_mul_div_real`);
the factor `1 / (p - 1)` on `Δ(n, p)` was omitted in the source display. The source equality holds
if and only if `p = 2` or `n < p` (`totientDvdPartialSum_prime_mul_div_eq_iff`), so the
specialization at `p = 2` (`totientDvdPartialSum_two_mul`) is unaffected, whereas for every
prime `p > 2` and `n ≥ p` (`totientDvdPartialSum_prime_mul_div_ne_of_gt_two`), in particular at
`p = 3` and `n = 3` where `Δ(9, 3) / 2 = 5 ≠ 6 = Ψ(3) + Δ(3, 3)`, the unscaled equality fails.
-/

public section

namespace Papers.arxiv_2101_02040

section PartialSums

/-- Partial sum of Euler's totient over positive integers up to `n` that are coprime to `p`. -/
@[expose] def totientCoprimePartialSum (n p : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · p), k.totient

/-- Definitional unfolding of `totientCoprimePartialSum`. -/
theorem totientCoprimePartialSum_def (n p : ℕ) :
    totientCoprimePartialSum n p =
      ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · p), k.totient :=
  rfl

/-- At `n = 0`, `totientCoprimePartialSum 0 p = 0`. -/
@[simp, grind =]
theorem totientCoprimePartialSum_zero_left (p : ℕ) : totientCoprimePartialSum 0 p = 0 := by
  simp [totientCoprimePartialSum_def]

/-- At `n = 1`, `totientCoprimePartialSum 1 p = 1`. -/
@[simp, grind =]
theorem totientCoprimePartialSum_one_left (p : ℕ) : totientCoprimePartialSum 1 p = 1 := by
  simp [totientCoprimePartialSum_def, Finset.filter_singleton]

/-- Step recurrence for `totientCoprimePartialSum`. -/
theorem totientCoprimePartialSum_succ (n p : ℕ) :
    totientCoprimePartialSum (n + 1) p =
      totientCoprimePartialSum n p + if Nat.Coprime (n + 1) p then (n + 1).totient else 0 := by
  rw [totientCoprimePartialSum_def, totientCoprimePartialSum_def,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_Icc_succ_top (by omega)]

/-- Partial sum of Euler's totient over positive multiples of `p` up to `n`. -/
@[expose] def totientDvdPartialSum (n p : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (p ∣ ·), k.totient

/-- Definitional unfolding of `totientDvdPartialSum`. -/
theorem totientDvdPartialSum_def (n p : ℕ) :
    totientDvdPartialSum n p = ∑ k ∈ (Finset.Icc 1 n).filter (p ∣ ·), k.totient :=
  rfl

/-- At `n = 0`, `totientDvdPartialSum 0 p = 0`. -/
@[simp, grind =]
theorem totientDvdPartialSum_zero_left (p : ℕ) : totientDvdPartialSum 0 p = 0 := by
  simp [totientDvdPartialSum_def]

/-- At `p = 0`, `totientDvdPartialSum n 0 = 0`. -/
@[simp, grind =]
theorem totientDvdPartialSum_zero_right (n : ℕ) : totientDvdPartialSum n 0 = 0 := by
  rw [totientDvdPartialSum_def, Finset.filter_false_of_mem]
  · simp
  · intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    omega

/-- Step recurrence for `totientDvdPartialSum`. -/
theorem totientDvdPartialSum_succ (n p : ℕ) :
    totientDvdPartialSum (n + 1) p =
      totientDvdPartialSum n p + if p ∣ n + 1 then (n + 1).totient else 0 := by
  rw [totientDvdPartialSum_def, totientDvdPartialSum_def,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_Icc_succ_top (by omega)]

/-- When `n < p`, no integer in `[1, n]` is divisible by `p`, so `totientDvdPartialSum n p = 0`. -/
theorem totientDvdPartialSum_eq_zero_of_lt {n p : ℕ} (hnp : n < p) :
    totientDvdPartialSum n p = 0 := by
  rw [totientDvdPartialSum_def, Finset.filter_false_of_mem]
  · simp
  · intro k hk hdvd
    have hk_mem := Finset.mem_Icc.mp hk
    have hpk : p ≤ k := Nat.le_of_dvd hk_mem.1 hdvd
    omega

/-- At `n = 1` with `1 < p`, `totientDvdPartialSum 1 p = 0`. -/
@[simp, grind =]
theorem totientDvdPartialSum_one_left {p : ℕ} (hp : 1 < p) : totientDvdPartialSum 1 p = 0 :=
  totientDvdPartialSum_eq_zero_of_lt hp

/-- `totientDvdPartialSum n p` is positive if and only if `0 < p` and `p ≤ n`. -/
theorem totientDvdPartialSum_pos_iff {n p : ℕ} :
    0 < totientDvdPartialSum n p ↔ 0 < p ∧ p ≤ n := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra! hp0
      have hp_eq : p = 0 := Nat.le_zero.mp hp0
      subst hp_eq
      simp at h
    · by_contra! hnp
      rw [totientDvdPartialSum_eq_zero_of_lt hnp] at h
      exact lt_irrefl 0 h
  · rintro ⟨hp, hpn⟩
    rw [totientDvdPartialSum_def]
    have hmem : p ∈ (Finset.Icc 1 n).filter (p ∣ ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp, hpn⟩, dvd_refl p⟩
    have hle : p.totient ≤ ∑ k ∈ (Finset.Icc 1 n).filter (p ∣ ·), k.totient :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    exact lt_of_lt_of_le (Nat.totient_pos.mpr hp) hle

/-- For positive `p`, `totientDvdPartialSum n p` equals `Nat.totientMulPartialSum p (n / p)`. -/
theorem totientDvdPartialSum_eq_totientMulPartialSum (n : ℕ) {p : ℕ} (hp : 0 < p) :
    totientDvdPartialSum n p = Nat.totientMulPartialSum p (n / p) := by
  rw [totientDvdPartialSum_def, Nat.totientMulPartialSum_def]
  symm
  refine Finset.sum_bij (fun j _ ↦ p * j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj_mem := Finset.mem_Icc.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp hj_mem.1, ?_⟩,
      dvd_mul_right p j⟩
    calc p * j ≤ p * (n / p) := Nat.mul_le_mul_left p hj_mem.2
      _ ≤ n := Nat.mul_div_le n p
  · intro j₁ _ j₂ _ h
    exact Nat.mul_left_cancel hp h
  · intro k hk
    have hk_filt := Finset.mem_filter.mp hk
    have hk_mem := Finset.mem_Icc.mp hk_filt.1
    obtain ⟨j, rfl⟩ := hk_filt.2
    have hj_pos : 0 < j := by
      by_contra! hj0
      have hj_eq : j = 0 := Nat.le_zero.mp hj0
      subst hj_eq
      simp at hk_mem
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj_pos, ?_⟩, rfl⟩
    rw [Nat.le_div_iff_mul_le hp, mul_comm]
    exact hk_mem.2
  · intro _ _
    rfl

end PartialSums

section MainIdentities

/-- Decomposition of the totient partial sum over positive `n` into terms coprime to a prime `p`
and terms divisible by `p`. -/
theorem totientPartialSum_eq_coprime_add_dvd {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    Nat.totientPartialSum n = totientCoprimePartialSum n p + totientDvdPartialSum n p := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [hp.one_lt]
  | succ k _ ih =>
    rw [Nat.totientPartialSum_succ, totientCoprimePartialSum_succ, totientDvdPartialSum_succ, ih]
    have hiff : Nat.Coprime (k + 1) p ↔ ¬ (p ∣ k + 1) :=
      Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    split_ifs <;> omega

/-- Unconstrained decomposition of the totient partial sum into terms coprime to a prime `p` and
terms divisible by `p`, valid for all `n : ℕ`. -/
theorem totientPartialSum_eq_coprime_add_dvd_all (n : ℕ) {p : ℕ} (hp : p.Prime) :
    Nat.totientPartialSum n = totientCoprimePartialSum n p + totientDvdPartialSum n p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact totientPartialSum_eq_coprime_add_dvd hn hp

/-- One-step recursion for `totientDvdPartialSum` with respect to a prime `p`. -/
theorem totientDvdPartialSum_rec (n : ℕ) {p : ℕ} (hp : p.Prime) :
    totientDvdPartialSum n p =
      (p - 1) * Nat.totientPartialSum (n / p) + totientDvdPartialSum (n / p) p := by
  rw [totientDvdPartialSum_eq_totientMulPartialSum n hp.pos, Nat.totientMulPartialSum_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n / p))
    (Nat.Coprime p) (fun j ↦ (p * j).totient)
  have hcop_sum :
      (∑ j ∈ (Finset.Icc 1 (n / p)).filter (Nat.Coprime p), (p * j).totient) =
        (p - 1) * totientCoprimePartialSum (n / p) p := by
    rw [totientCoprimePartialSum_def, Finset.mul_sum]
    have hfilt : (Finset.Icc 1 (n / p)).filter (Nat.Coprime p) =
        (Finset.Icc 1 (n / p)).filter (Nat.Coprime · p) := by
      ext j
      simp only [Finset.mem_filter, Nat.coprime_comm]
    rw [hfilt]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_filt := Finset.mem_filter.mp hj
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj_filt.1).1
    exact totient_prime_mul_of_coprime hp hj_pos rfl (Nat.coprime_comm.mp hj_filt.2)
  have hdvd_sum :
      (∑ j ∈ (Finset.Icc 1 (n / p)).filter (fun j ↦ ¬ Nat.Coprime p j), (p * j).totient) =
        p * totientDvdPartialSum (n / p) p := by
    rw [totientDvdPartialSum_def, Finset.mul_sum]
    have hfilt : (Finset.Icc 1 (n / p)).filter (fun j ↦ ¬ Nat.Coprime p j) =
        (Finset.Icc 1 (n / p)).filter (p ∣ ·) := by
      ext j
      simp only [Finset.mem_filter, hp.coprime_iff_not_dvd, not_not]
    rw [hfilt]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_filt := Finset.mem_filter.mp hj
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj_filt.1).1
    have hncop : ¬ Nat.Coprime p j := hp.coprime_iff_not_dvd.not_left.mpr hj_filt.2
    exact totient_prime_mul_of_not_coprime hp hj_pos rfl hncop
  rw [← hsplit, hcop_sum, hdvd_sum]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have hsum : Nat.totientPartialSum (n / p) =
      totientCoprimePartialSum (n / p) p + totientDvdPartialSum (n / p) p :=
    totientPartialSum_eq_coprime_add_dvd_all (n / p) hp
  calc (p - 1) * totientCoprimePartialSum (n / p) p + p * totientDvdPartialSum (n / p) p
      = (p - 1) * totientCoprimePartialSum (n / p) p +
          (p - 1 + 1) * totientDvdPartialSum (n / p) p := by rw [hp1]
    _ = (p - 1) * (totientCoprimePartialSum (n / p) p + totientDvdPartialSum (n / p) p) +
          totientDvdPartialSum (n / p) p := by ring
    _ = (p - 1) * Nat.totientPartialSum (n / p) + totientDvdPartialSum (n / p) p := by rw [← hsum]

/-- Floor-division formulation of the one-step recursion for `totientDvdPartialSum`. -/
theorem totientDvdPartialSum_rec_floor (n : ℕ) {p : ℕ} (hp : p.Prime) :
    totientDvdPartialSum n p =
      (p - 1) * Nat.totientPartialSum ⌊(n : ℝ) / p⌋₊ + totientDvdPartialSum ⌊(n : ℝ) / p⌋₊ p := by
  rw [← floorDivPrime_def, floorDivPrime_eq_div]
  exact totientDvdPartialSum_rec n hp

/-- Iterated `k`-step expansion of `totientDvdPartialSum n p` with remainder
`totientDvdPartialSum (n / p ^ k) p`. -/
theorem totientDvdPartialSum_eq_sum_add_rem (k n : ℕ) {p : ℕ} (hp : p.Prime) :
    totientDvdPartialSum n p =
      (p - 1) * ∑ α ∈ Finset.Icc 1 k, Nat.totientPartialSum (n / p ^ α) +
        totientDvdPartialSum (n / p ^ k) p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, totientDvdPartialSum_rec (n / p ^ k) hp,
      Nat.div_div_eq_div_mul, ← pow_succ, Finset.sum_Icc_succ_top (by omega)]
    ring

/-- Closed-form natural-logarithm expansion of `totientDvdPartialSum n p` for `2 ≤ n` and prime
`p`. -/
theorem totientDvdPartialSum_eq_sum_natLog {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) :
    totientDvdPartialSum n p =
      (p - 1) * ∑ α ∈ Finset.Icc 1 (Nat.log p n), Nat.totientPartialSum (n / p ^ α) := by
  have hn0 : n ≠ 0 := (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn).ne'
  have hlt_pow : n < p ^ (Nat.log p n + 1) :=
    (Nat.log_lt_iff_lt_pow hp.one_lt hn0).mp (Nat.lt_succ_self _)
  have hdiv_lt : n / p ^ Nat.log p n < p := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_succ']
    exact hlt_pow
  have hrem : totientDvdPartialSum (n / p ^ Nat.log p n) p = 0 :=
    totientDvdPartialSum_eq_zero_of_lt hdiv_lt
  rw [totientDvdPartialSum_eq_sum_add_rem (Nat.log p n) n hp, hrem, add_zero]

/-- Closed-form real-logarithm floor expansion of `totientDvdPartialSum n p` for `2 ≤ n` and
prime `p`. -/
theorem totientDvdPartialSum_eq_sum_floor_logb {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) :
    totientDvdPartialSum n p =
      (p - 1) * ∑ α ∈ Finset.Icc 1 ⌊Real.logb p n⌋₊,
        Nat.totientPartialSum ⌊(n : ℝ) / (p ^ α : ℕ)⌋₊ := by
  rw [totientDvdPartialSum_eq_sum_natLog hn hp, Real.natFloor_logb_natCast p n]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← floorDivPrime_def (p ^ α) n, floorDivPrime_eq_div]

end MainIdentities

section PrimeMulRemark

/-- Evaluation of `totientDvdPartialSum (p * n) p` for prime `p`. -/
theorem totientDvdPartialSum_prime_mul (n : ℕ) {p : ℕ} (hp : p.Prime) :
    totientDvdPartialSum (p * n) p =
      (p - 1) * Nat.totientPartialSum n + totientDvdPartialSum n p := by
  rw [totientDvdPartialSum_rec (p * n) hp, Nat.mul_div_cancel_left n hp.pos]

/-- Rational-valued division identity for `totientDvdPartialSum (p * n) p / (p - 1)`. -/
theorem cast_totientDvdPartialSum_prime_mul_div_rat (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (totientDvdPartialSum (p * n) p : ℚ) / (p - 1 : ℚ) =
      (Nat.totientPartialSum n : ℚ) + (totientDvdPartialSum n p : ℚ) / (p - 1 : ℚ) := by
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have hnat := congrArg (Nat.cast : ℕ → ℚ) (totientDvdPartialSum_prime_mul n hp)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hnat
  rw [hnat, add_div, mul_div_cancel_left₀ _ hp_ne]

/-- Real-valued division identity for `totientDvdPartialSum (p * n) p / (p - 1)`. -/
theorem cast_totientDvdPartialSum_prime_mul_div_real (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (totientDvdPartialSum (p * n) p : ℝ) / (p - 1 : ℝ) =
      (Nat.totientPartialSum n : ℝ) + (totientDvdPartialSum n p : ℝ) / (p - 1 : ℝ) := by
  exact_mod_cast cast_totientDvdPartialSum_prime_mul_div_rat n hp

/-- Specialization at `p = 2`: `totientDvdPartialSum (2 * n) 2 = Nat.totientPartialSum n +
totientDvdPartialSum n 2`. -/
theorem totientDvdPartialSum_two_mul (n : ℕ) :
    totientDvdPartialSum (2 * n) 2 = Nat.totientPartialSum n + totientDvdPartialSum n 2 := by
  simpa using totientDvdPartialSum_prime_mul n Nat.prime_two

/-- For prime `p`, the unscaled identity `(totientDvdPartialSum (p * n) p : ℚ) / (p - 1) =
Nat.totientPartialSum n + totientDvdPartialSum n p` holds if and only if `p = 2` or `n < p`. -/
theorem totientDvdPartialSum_prime_mul_div_eq_iff (n : ℕ) {p : ℕ} (hp : p.Prime) :
    ((totientDvdPartialSum (p * n) p : ℚ) / (p - 1 : ℚ) =
        (Nat.totientPartialSum n : ℚ) + (totientDvdPartialSum n p : ℚ)) ↔
      p = 2 ∨ n < p := by
  rw [cast_totientDvdPartialSum_prime_mul_div_rat n hp, add_left_cancel_iff]
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp_sub_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  rw [div_eq_iff hp_sub_ne]
  have hmul : (totientDvdPartialSum n p : ℚ) = (totientDvdPartialSum n p : ℚ) * ((p : ℚ) - 1) ↔
      (totientDvdPartialSum n p : ℚ) * ((p : ℚ) - 2) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hmul, mul_eq_zero]
  have hleft : (totientDvdPartialSum n p : ℚ) = 0 ↔ n < p := by
    rw [Nat.cast_eq_zero]
    constructor
    · intro h0
      by_contra! hpn
      have hpos : 0 < totientDvdPartialSum n p :=
        totientDvdPartialSum_pos_iff.mpr ⟨hp.pos, hpn⟩
      omega
    · exact totientDvdPartialSum_eq_zero_of_lt
  have hright : (p : ℚ) - 2 = 0 ↔ p = 2 := by
    constructor
    · intro h
      have hp_eq : (p : ℚ) = ((2 : ℕ) : ℚ) := by
        norm_num
        linarith
      exact Nat.cast_injective hp_eq
    · rintro rfl
      norm_num
  rw [hleft, hright, or_comm]

/-- For every odd prime `p > 2` and `p ≤ n`, the unscaled division identity fails over `ℚ`. -/
theorem totientDvdPartialSum_prime_mul_div_ne_of_gt_two {n p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hpn : p ≤ n) :
    (totientDvdPartialSum (p * n) p : ℚ) / (p - 1 : ℚ) ≠
      (Nat.totientPartialSum n : ℚ) + (totientDvdPartialSum n p : ℚ) := by
  rw [ne_eq, totientDvdPartialSum_prime_mul_div_eq_iff n hp]
  omega

/-- Counterexample over `ℚ` at `p = 3`, `n = 3` (`5 ≠ 6`). -/
theorem not_totientDvdPartialSum_prime_mul_div_eq_rat :
    (totientDvdPartialSum (3 * 3) 3 : ℚ) / (3 - 1 : ℚ) ≠
      (Nat.totientPartialSum 3 : ℚ) + (totientDvdPartialSum 3 3 : ℚ) :=
  totientDvdPartialSum_prime_mul_div_ne_of_gt_two Nat.prime_three (by decide) (by decide)

/-- Counterexample over `ℝ` at `p = 3`, `n = 3` (`5 ≠ 6`). -/
theorem not_totientDvdPartialSum_prime_mul_div_eq_real :
    (totientDvdPartialSum (3 * 3) 3 : ℝ) / (3 - 1 : ℝ) ≠
      (Nat.totientPartialSum 3 : ℝ) + (totientDvdPartialSum 3 3 : ℝ) := by
  exact_mod_cast not_totientDvdPartialSum_prime_mul_div_eq_rat

/-- Counterexample over `ℕ` at `p = 3`, `n = 3` (`5 ≠ 6`). -/
theorem not_totientDvdPartialSum_prime_mul_div_eq_nat :
    totientDvdPartialSum (3 * 3) 3 / (3 - 1) ≠
      Nat.totientPartialSum 3 + totientDvdPartialSum 3 3 := by
  decide

/-- Universal disproof over `ℚ` of the unscaled Remark 6 identity under all standing hypotheses
(`p.Prime` and `2 ≤ n`). -/
theorem not_forall_totientDvdPartialSum_prime_mul_div_eq_rat :
    ¬ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 2 ≤ n →
        (totientDvdPartialSum (p * n) p : ℚ) / (p - 1 : ℚ) =
          (Nat.totientPartialSum n : ℚ) + (totientDvdPartialSum n p : ℚ) := fun h ↦
  not_totientDvdPartialSum_prime_mul_div_eq_rat (h 3 Nat.prime_three 3 (by decide))

/-- Universal disproof over `ℝ` of the unscaled Remark 6 identity under all standing hypotheses
(`p.Prime` and `2 ≤ n`). -/
theorem not_forall_totientDvdPartialSum_prime_mul_div_eq_real :
    ¬ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 2 ≤ n →
        (totientDvdPartialSum (p * n) p : ℝ) / (p - 1 : ℝ) =
          (Nat.totientPartialSum n : ℝ) + (totientDvdPartialSum n p : ℝ) := fun h ↦
  not_totientDvdPartialSum_prime_mul_div_eq_real (h 3 Nat.prime_three 3 (by decide))

end PrimeMulRemark

section Witnesses

/-- Concrete evaluation `totientDvdPartialSum 6 2 = 5`. -/
theorem totientDvdPartialSum_six_two : totientDvdPartialSum 6 2 = 5 := by
  decide

/-- Concrete evaluation `totientCoprimePartialSum 6 2 = 7`. -/
theorem totientCoprimePartialSum_six_two : totientCoprimePartialSum 6 2 = 7 := by
  decide

/-- Concrete evaluation `totientDvdPartialSum 9 3 = 10`. -/
theorem totientDvdPartialSum_nine_three : totientDvdPartialSum 9 3 = 10 := by
  decide

/-- Concrete evaluation `totientDvdPartialSum 2 3 = 0`. -/
theorem totientDvdPartialSum_two_three : totientDvdPartialSum 2 3 = 0 := by
  decide

end Witnesses

end Papers.arxiv_2101_02040
