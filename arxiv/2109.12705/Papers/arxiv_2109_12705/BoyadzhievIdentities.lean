module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Sprittulla, "The ordered Bell numbers
   as weighted sums of odd or even Stirling numbers of the second kind", arXiv:2109.12705,
   https://arxiv.org/abs/2109.12705. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
public import Papers.arxiv_2109_12705.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boyadzhiev's Alternating Stirling Identities and Parity Splitting

This module formalizes Boyadzhiev's two alternating Stirling-number identities `\eqref{eq:sum2}`
and `\eqref{eq:sum3}` cited in `arXiv:2109.12705` (Section 2, `main.tex:113-159`), derives the
even/odd Bell-Stirling parity formulas `\eqref{eq:sumk0}` of Theorem 1, and reduces the
even/odd harmonic Stirling sums of `\eqref{eq:sum5}` and `\eqref{eq:sumk1}` to `Theorem 2`
(`H(n) = 2 B(n - 1)` for `n ≥ 2`).

## Main declarations

- `Papers.arxiv_2109_12705.sum_neg_one_pow_factorial_mul_stirlingSecond`: Boyadzhiev's first
  identity `\eqref{eq:sum2}`, $\sum_{k=0}^n (-1)^k k!\, S(n, k) = (-1)^n$.
- `Papers.arxiv_2109_12705.fubiniPoly_neg_one`: evaluation of the classical Fubini polynomial
  at `-1` in any commutative ring $A$, $F_n(-1) = (-1)^n$.
- `Papers.arxiv_2109_12705.powerSeries_fubini_neg_one_eq_evalNegHom_exp`: formal exponential
  generating function connection for `\eqref{eq:sum2}` via `PowerSeries.one_sub_exp_mul_fubini`.
- `Papers.arxiv_2109_12705.sum_neg_one_pow_factorial_pred_mul_stirlingSecond`: Boyadzhiev's
  second identity `\eqref{eq:sum3}`, $\sum_{k=1}^n (-1)^k (k - 1)!\, S(n, k)$.
- `Papers.arxiv_2109_12705.orderedBell_eq_evenBellStirlingSum`,
  `Papers.arxiv_2109_12705.orderedBell_eq_oddBellStirlingSum`: the two parity identities
  `\eqref{eq:sumk0}` of Theorem 1 (``).
- `Papers.arxiv_2109_12705.evenHarmonicStirlingSum_eq_oddHarmonicStirlingSum`,
  `Papers.arxiv_2109_12705.evenHarmonicStirlingSum_eq_of_harmonic_eq`,
  `Papers.arxiv_2109_12705.oddHarmonicStirlingSum_eq_of_harmonic_eq`,
  `Papers.arxiv_2109_12705.succ_evenHarmonic_and_oddHarmonic_eq_of_harmonic_eq`: parity equality
  $H_e(n) = H_o(n)$ for $n \ge 2$ and reduction of `\eqref{eq:sum5}` / `\eqref{eq:sumk1}` to
  $H(n) = 2 B(n - 1)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2109.12705`):

- `` (`main.tex:115-116`): `sum_neg_one_pow_factorial_mul_stirlingSecond`,
  `fubiniPoly_neg_one`, `powerSeries_fubini_neg_one_eq_evalNegHom_exp`.
- `` (`main.tex:117-123`):
  `sum_neg_one_pow_factorial_pred_mul_stirlingSecond`,
  `sum_neg_one_pow_factorial_pred_mul_stirlingSecond_one`,
  `sum_neg_one_pow_factorial_pred_mul_stirlingSecond_of_two_le`.
- `main.tex:125-133` and `` (`main.tex:89-92`):
  `evenBellStirlingSum_sub_oddBellStirlingSum`, `two_mul_evenBellStirlingSum`,
  `two_mul_oddBellStirlingSum`, `evenBellStirlingSum_eq_half_rat`,
  `oddBellStirlingSum_eq_half_rat`, `orderedBell_eq_evenBellStirlingSum`,
  `orderedBell_eq_oddBellStirlingSum`.
- `main.tex:150-159` and `` (`main.tex:93-95`):
  `evenHarmonicStirlingSum_sub_oddHarmonicStirlingSum`,
  `evenHarmonicStirlingSum_eq_oddHarmonicStirlingSum`,
  `evenHarmonicStirlingSum_eq_of_harmonic_eq`,
  `oddHarmonicStirlingSum_eq_of_harmonic_eq`,
  `succ_evenHarmonic_and_oddHarmonic_eq_of_harmonic_eq`.

## Formalization Notes

None in this module; discrepancies in the generating-function differentiation (`main.tex:180`),
Remark 1 (`main.tex:190-197`), and Remark 2 (`main.tex:203-208`) are documented and verified in
`Papers/arxiv_2109_12705/Errata.lean` and `README.md#formalization-notes`.
-/

public section

open Finset

namespace Papers.arxiv_2109_12705

/-! ### Boyadzhiev's first alternating identity and Fubini evaluation at `-1` -/

/-- Boyadzhiev's first alternating Stirling identity:
$\sum_{k=0}^n (-1)^k k!\, S(n, k) = (-1)^n$ for all $n \in \mathbb{N}$. -/
theorem sum_neg_one_pow_factorial_mul_stirlingSecond (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (k.factorial : ℤ) * (n.stirlingSecond k : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h0 : (-1 : ℤ) ^ 0 * ((0 : ℕ).factorial : ℤ) *
        ((n + 1).stirlingSecond 0 : ℤ) = 0 := by
      simp
    rw [h0, add_zero]
    let t : ℕ → ℤ := fun k ↦ (-1 : ℤ) ^ k * (k.factorial : ℤ) * (n.stirlingSecond k : ℤ)
    have hterm :
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (k + 1) * ((k + 1).factorial : ℤ) *
            ((n + 1).stirlingSecond (k + 1) : ℤ) =
          ∑ k ∈ Finset.range (n + 1),
            ((((k + 1 : ℕ) : ℤ) * t (k + 1) - (k : ℤ) * t k) - t k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [t, Nat.stirlingSecond_succ_succ, Nat.factorial_succ, Nat.cast_add,
        Nat.cast_mul, Nat.cast_succ, pow_succ]
      ring
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ (k : ℤ) * t k) (n + 1)]
    have htop : ((n + 1 : ℕ) : ℤ) * t (n + 1) = 0 := by
      simp [t, Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self]
    rw [htop, Nat.cast_zero, zero_mul, sub_zero, zero_sub]
    have hsum_t : ∑ k ∈ Finset.range (n + 1), t k = (-1 : ℤ) ^ n := ih
    rw [hsum_t, pow_succ]
    ring

/-- Bridge identifying the alternating factorial Stirling sum with `fubiniPoly (-1 : ℤ) n`. -/
theorem sum_neg_one_pow_factorial_mul_stirlingSecond_eq_fubiniPoly (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (k.factorial : ℤ) * (n.stirlingSecond k : ℤ) =
      fubiniPoly (-1 : ℤ) n := by
  rw [fubiniPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Formal EGF specialization of `PowerSeries.one_sub_exp_mul_fubini` at `x = -1`:
$\sum_{n=0}^{\infty} \frac{F_n(-1)}{n!} X^n = e^{-X}$. -/
theorem powerSeries_fubini_neg_one_eq_evalNegHom_exp (R : Type*) [CommRing R] [Algebra ℚ R] :
    (PowerSeries.mk fun n ↦
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * fubiniPoly (-1 : R) n) =
      PowerSeries.evalNegHom (PowerSeries.exp R) := by
  have h := PowerSeries.one_sub_exp_mul_fubini (-1 : R)
  have h1 : (1 - PowerSeries.C (-1 : R) * (PowerSeries.exp R - 1)) = PowerSeries.exp R := by
    rw [map_neg, map_one]
    ring
  rw [h1] at h
  have hmul := congrArg (PowerSeries.evalNegHom (PowerSeries.exp R) * ·) h
  rw [← mul_assoc, mul_comm (PowerSeries.evalNegHom (PowerSeries.exp R)) (PowerSeries.exp R),
    PowerSeries.exp_mul_exp_neg_eq_one, one_mul, mul_one] at hmul
  exact hmul

/-- Evaluation of the classical Fubini polynomial at `-1` in any commutative ring $A$:
$F_n(-1) = (-1)^n$. -/
theorem fubiniPoly_neg_one {A : Type*} [CommRing A] (n : ℕ) :
    fubiniPoly (-1 : A) n = (-1 : A) ^ n := by
  have hz : fubiniPoly (-1 : ℤ) n = (-1 : ℤ) ^ n := by
    rw [← sum_neg_one_pow_factorial_mul_stirlingSecond_eq_fubiniPoly,
      sum_neg_one_pow_factorial_mul_stirlingSecond]
  have hmap := congrArg (Int.castRingHom A) hz
  rw [RingHom.map_fubiniPoly] at hmap
  simpa using hmap

/-! ### Boyadzhiev's second alternating identity -/

/-- Boyadzhiev's second alternating Stirling identity:
$\sum_{k=1}^n (-1)^k (k - 1)!\, S(n, k)$ equals `-1` at `n = 1` and `0` otherwise. -/
theorem sum_neg_one_pow_factorial_pred_mul_stirlingSecond (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℤ) ^ k * ((k - 1).factorial : ℤ) * (n.stirlingSecond k : ℤ) =
      if n = 0 then 0 else if n = 1 then -1 else 0 := by
  have hrange :
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ k * ((k - 1).factorial : ℤ) * (n.stirlingSecond k : ℤ) =
      ∑ k ∈ Finset.range n,
        (-1 : ℤ) ^ (k + 1) * (k.factorial : ℤ) * (n.stirlingSecond (k + 1) : ℤ) := by
    refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      omega
    · intro k _
      omega
    · intro k hk
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      have hksub : k - 1 + 1 = k := by omega
      rw [hksub]
  rw [hrange]
  cases n with
  | zero => simp
  | succ m =>
    let g : ℕ → ℤ := fun k ↦ (-1 : ℤ) ^ k * (k.factorial : ℤ) * (m.stirlingSecond k : ℤ)
    have hdiff :
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ (k + 1) * (k.factorial : ℤ) * ((m + 1).stirlingSecond (k + 1) : ℤ) =
          ∑ k ∈ Finset.range (m + 1), (g (k + 1) - g k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [g, Nat.stirlingSecond_succ_succ, Nat.factorial_succ, Nat.cast_add,
        Nat.cast_mul, Nat.cast_succ, pow_succ]
      ring
    rw [hdiff, Finset.sum_range_sub g (m + 1)]
    have htop : g (m + 1) = 0 := by
      simp [g, Nat.stirlingSecond_eq_zero_of_lt m.lt_succ_self]
    rw [htop, zero_sub]
    cases m with
    | zero => simp [g]
    | succ m' => simp [g]

/-- Base value of Boyadzhiev's second alternating Stirling sum at `n = 1`. -/
theorem sum_neg_one_pow_factorial_pred_mul_stirlingSecond_one :
    ∑ k ∈ Finset.Icc 1 1,
      (-1 : ℤ) ^ k * ((k - 1).factorial : ℤ) * (Nat.stirlingSecond 1 k : ℤ) = -1 := by
  simpa using sum_neg_one_pow_factorial_pred_mul_stirlingSecond 1

/-- Vanishing of Boyadzhiev's second alternating Stirling sum for all `n ≥ 2`. -/
theorem sum_neg_one_pow_factorial_pred_mul_stirlingSecond_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℤ) ^ k * ((k - 1).factorial : ℤ) * (n.stirlingSecond k : ℤ) = 0 := by
  have hne0 : n ≠ 0 := by omega
  have hne1 : n ≠ 1 := by omega
  simpa [hne0, hne1] using sum_neg_one_pow_factorial_pred_mul_stirlingSecond n

/-! ### Even and odd Bell-Stirling parity identities -/

/-- Signed parity difference `evenBellStirlingSum n - oddBellStirlingSum n = (-1)^n`. -/
theorem evenBellStirlingSum_sub_oddBellStirlingSum (n : ℕ) :
    (evenBellStirlingSum n : ℤ) - (oddBellStirlingSum n : ℤ) = (-1 : ℤ) ^ n := by
  let f : ℕ → ℤ := fun k ↦ (-1 : ℤ) ^ k * (k.factorial : ℤ) * (n.stirlingSecond k : ℤ)
  have hf_top : f (n + 1) = 0 := by
    simp [f, Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self]
  have hf_even :
      ∑ k ∈ Finset.range (n / 2 + 1), f (2 * k) = (evenBellStirlingSum n : ℤ) := by
    rw [evenBellStirlingSum_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : (-1 : ℤ) ^ (2 * k) = 1 := by simp [pow_mul]
    simp [f, hneg]
  have hf_odd :
      ∑ k ∈ Finset.range (n / 2 + 1), f (2 * k + 1) = -(oddBellStirlingSum n : ℤ) := by
    rw [oddBellStirlingSum_def, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : (-1 : ℤ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
    simp [f, hneg]
  have hsplit := sum_range_succ_eq_sum_even_add_sum_odd n hf_top
  rw [hf_even, hf_odd, ← sub_eq_add_neg] at hsplit
  rw [← hsplit]
  exact sum_neg_one_pow_factorial_mul_stirlingSecond n

/-- Doubled even Bell-Stirling identity $2 \sum_{k=0}^{\lfloor n/2 \rfloor} (2k)!\, S(n, 2k) =
B(n) + (-1)^n$. -/
theorem two_mul_evenBellStirlingSum (n : ℕ) :
    (2 : ℤ) * (evenBellStirlingSum n : ℤ) = (Nat.orderedBell n : ℤ) + (-1 : ℤ) ^ n := by
  have hadd : (evenBellStirlingSum n : ℤ) + (oddBellStirlingSum n : ℤ) =
      (Nat.orderedBell n : ℤ) := by
    exact_mod_cast evenBellStirlingSum_add_oddBellStirlingSum n
  have hsub := evenBellStirlingSum_sub_oddBellStirlingSum n
  linarith

/-- Doubled odd Bell-Stirling identity $2 \sum_{k=0}^{\lfloor n/2 \rfloor} (2k+1)!\, S(n, 2k+1) =
B(n) - (-1)^n$. -/
theorem two_mul_oddBellStirlingSum (n : ℕ) :
    (2 : ℤ) * (oddBellStirlingSum n : ℤ) = (Nat.orderedBell n : ℤ) - (-1 : ℤ) ^ n := by
  have hadd : (evenBellStirlingSum n : ℤ) + (oddBellStirlingSum n : ℤ) =
      (Nat.orderedBell n : ℤ) := by
    exact_mod_cast evenBellStirlingSum_add_oddBellStirlingSum n
  have hsub := evenBellStirlingSum_sub_oddBellStirlingSum n
  linarith

/-- Rational half-form for the even factorial Stirling sum:
$\sum_{k=0}^{\lfloor n/2 \rfloor} (2k)!\, S(n, 2k) = \frac{1}{2}(B(n) + (-1)^n)$. -/
theorem evenBellStirlingSum_eq_half_rat (n : ℕ) :
    (evenBellStirlingSum n : ℚ) =
      (1 / 2 : ℚ) * ((Nat.orderedBell n : ℚ) + (-1 : ℚ) ^ n) := by
  have h : (2 : ℚ) * (evenBellStirlingSum n : ℚ) = (Nat.orderedBell n : ℚ) + (-1 : ℚ) ^ n := by
    exact_mod_cast two_mul_evenBellStirlingSum n
  linarith

/-- Rational half-form for the odd factorial Stirling sum:
$\sum_{k=0}^{\lfloor n/2 \rfloor} (2k+1)!\, S(n, 2k+1) = \frac{1}{2}(B(n) - (-1)^n)$. -/
theorem oddBellStirlingSum_eq_half_rat (n : ℕ) :
    (oddBellStirlingSum n : ℚ) =
      (1 / 2 : ℚ) * ((Nat.orderedBell n : ℚ) - (-1 : ℚ) ^ n) := by
  have h : (2 : ℚ) * (oddBellStirlingSum n : ℚ) = (Nat.orderedBell n : ℚ) - (-1 : ℚ) ^ n := by
    exact_mod_cast two_mul_oddBellStirlingSum n
  linarith

/-- Even-index weighted Stirling representation of the ordered Bell numbers:
$B(n) = (-1)^{n+1} + 2 \sum_{k=0}^{\lfloor n/2 \rfloor} (2k)!\, S(n, 2k)$. -/
theorem orderedBell_eq_evenBellStirlingSum (n : ℕ) :
    (Nat.orderedBell n : ℤ) = (-1 : ℤ) ^ (n + 1) +
      2 * ∑ k ∈ Finset.range (n / 2 + 1), ((2 * k).factorial * n.stirlingSecond (2 * k) : ℤ) := by
  have h := two_mul_evenBellStirlingSum n
  have he : (evenBellStirlingSum n : ℤ) =
      ∑ k ∈ Finset.range (n / 2 + 1), ((2 * k).factorial * n.stirlingSecond (2 * k) : ℤ) := by
    rw [evenBellStirlingSum_def, Nat.cast_sum]
    simp only [Nat.cast_mul]
  rw [he] at h
  have hpow : (-1 : ℤ) ^ (n + 1) = -(-1 : ℤ) ^ n := by rw [pow_succ]; ring
  linarith

/-- Odd-index weighted Stirling representation of the ordered Bell numbers:
$B(n) = (-1)^n + 2 \sum_{k=0}^{\lfloor n/2 \rfloor} (2k+1)!\, S(n, 2k+1)$. -/
theorem orderedBell_eq_oddBellStirlingSum (n : ℕ) :
    (Nat.orderedBell n : ℤ) = (-1 : ℤ) ^ n +
      2 * ∑ k ∈ Finset.range (n / 2 + 1),
        ((2 * k + 1).factorial * n.stirlingSecond (2 * k + 1) : ℤ) := by
  have h := two_mul_oddBellStirlingSum n
  have ho : (oddBellStirlingSum n : ℤ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ((2 * k + 1).factorial * n.stirlingSecond (2 * k + 1) : ℤ) := by
    rw [oddBellStirlingSum_def, Nat.cast_sum]
    simp only [Nat.cast_mul]
  rw [ho] at h
  linarith

/-! ### Harmonic parity and reduction to `H(n) = 2 B(n - 1)` -/

/-- Signed harmonic parity difference `H_e(n) - H_o(n)` expressed via the alternating harmonic
Stirling identity. -/
theorem evenHarmonicStirlingSum_sub_oddHarmonicStirlingSum (n : ℕ) :
    (evenHarmonicStirlingSum n : ℤ) - (oddHarmonicStirlingSum n : ℤ) =
      if n = 0 then 0 else if n = 1 then -1 else 0 := by
  let f : ℕ → ℤ := fun k ↦
    if k = 0 then 0 else (-1 : ℤ) ^ k * ((k - 1).factorial : ℤ) * (n.stirlingSecond k : ℤ)
  have hf_top : f (n + 1) = 0 := by
    simp [f, Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self]
  have hf_even :
      ∑ k ∈ Finset.range (n / 2 + 1), f (2 * k) = (evenHarmonicStirlingSum n : ℤ) := by
    rw [Finset.sum_range_succ']
    have h0 : f (2 * 0) = 0 := by simp [f]
    rw [h0, add_zero, evenHarmonicStirlingSum_eq_sum_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : 2 * (k + 1) = 2 * k + 2 := by omega
    have hneg : (-1 : ℤ) ^ (2 * k + 2) = 1 := by
      rw [← mul_add_one 2 k, pow_mul]
      norm_num
    simp [f, hmul, hneg]
  have hf_odd :
      ∑ k ∈ Finset.range (n / 2 + 1), f (2 * k + 1) = -(oddHarmonicStirlingSum n : ℤ) := by
    rw [oddHarmonicStirlingSum_def, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : (-1 : ℤ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
    simp [f, hneg]
  have hf_all :
      ∑ j ∈ Finset.range (n + 1), f j =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℤ) ^ k * ((k - 1).factorial : ℤ) * (n.stirlingSecond k : ℤ) := by
    rw [Finset.sum_range_succ']
    have h0 : f 0 = 0 := by simp [f]
    rw [h0, add_zero]
    refine Finset.sum_nbij' (fun j ↦ j + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro j _
      omega
    · intro k hk
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      omega
    · intro j _
      simp [f]
  have hsplit := sum_range_succ_eq_sum_even_add_sum_odd n hf_top
  rw [hf_all, sum_neg_one_pow_factorial_pred_mul_stirlingSecond, hf_even, hf_odd,
    ← sub_eq_add_neg] at hsplit
  exact hsplit.symm

/-- Equality of the even and odd harmonic Stirling sums $H_e(n) = H_o(n)$ for all `n ≥ 2`. -/
theorem evenHarmonicStirlingSum_eq_oddHarmonicStirlingSum {n : ℕ} (hn : 2 ≤ n) :
    evenHarmonicStirlingSum n = oddHarmonicStirlingSum n := by
  have hsub := evenHarmonicStirlingSum_sub_oddHarmonicStirlingSum n
  have hne0 : n ≠ 0 := by omega
  have hne1 : n ≠ 1 := by omega
  simp only [hne0, hne1, ↓reduceIte] at hsub
  omega

/-- Reduction of the even harmonic Stirling sum: for `n ≥ 2`, `H(n) = 2 B(n - 1)` implies
`H_e(n) = B(n - 1)`. -/
theorem evenHarmonicStirlingSum_eq_of_harmonic_eq {n : ℕ} (hn : 2 ≤ n)
    (hH : harmonicStirlingSum n = 2 * Nat.orderedBell (n - 1)) :
    evenHarmonicStirlingSum n = Nat.orderedBell (n - 1) := by
  have hadd := evenHarmonicStirlingSum_add_oddHarmonicStirlingSum n
  have heq := evenHarmonicStirlingSum_eq_oddHarmonicStirlingSum hn
  omega

/-- Reduction of the odd harmonic Stirling sum: for `n ≥ 2`, `H(n) = 2 B(n - 1)` implies
`H_o(n) = B(n - 1)`. -/
theorem oddHarmonicStirlingSum_eq_of_harmonic_eq {n : ℕ} (hn : 2 ≤ n)
    (hH : harmonicStirlingSum n = 2 * Nat.orderedBell (n - 1)) :
    oddHarmonicStirlingSum n = Nat.orderedBell (n - 1) := by
  have hadd := evenHarmonicStirlingSum_add_oddHarmonicStirlingSum n
  have heq := evenHarmonicStirlingSum_eq_oddHarmonicStirlingSum hn
  omega

/-- Shifted reduction at `n + 1` for `n ≥ 1`: `H(n + 1) = 2 B(n)` implies both
`H_e(n + 1) = B(n)` and `H_o(n + 1) = B(n)`, where the upper summation limits are `(n + 1) / 2`. -/
theorem succ_evenHarmonic_and_oddHarmonic_eq_of_harmonic_eq {n : ℕ} (hn : 1 ≤ n)
    (hH : harmonicStirlingSum (n + 1) = 2 * Nat.orderedBell n) :
    evenHarmonicStirlingSum (n + 1) = Nat.orderedBell n ∧
      oddHarmonicStirlingSum (n + 1) = Nat.orderedBell n := by
  have hn2 : 2 ≤ n + 1 := by omega
  have hH' : harmonicStirlingSum (n + 1) = 2 * Nat.orderedBell ((n + 1) - 1) := by
    simpa using hH
  exact ⟨by simpa using evenHarmonicStirlingSum_eq_of_harmonic_eq hn2 hH',
    by simpa using oddHarmonicStirlingSum_eq_of_harmonic_eq hn2 hH'⟩

end Papers.arxiv_2109_12705
