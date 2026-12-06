module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Diab, "Development of sieve of
   Eratosthenes and sieve of Sundaram's proof", arXiv:2102.06653,
   https://arxiv.org/abs/2102.06653. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06653.SecondSieveFormulas
public import Papers.arxiv_2102_06653.SundaramSieve

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Second Development of the Sieve of Eratosthenes (D2SOE)

This module formalizes the complete `D2SOE` prime-generation algorithm of Section 4: the
second-sequence starting offsets `d2AltStart` (prose `g + f₂` / `g + f₃`) and `d2CppAltStart`
(C++ listing `g - f₃` / `g + f₃`), the decomposition of composite wheel-6 integers into the two
arithmetic progressions of step `2 * p`, the set-theoretic sieve `d2SetPrimes`, the executable
boolean-array sieves `d2soeArray` and `d2soeCppArray` proving `= Nat.primesLE N`, and search-space
comparisons across `SOE`, `D1SOE`, `DSOS`, and `D2SOE`.

## Main declarations

- `d2AltStart`, `d2AltStart_even`, `d2AltStart_odd`, `d2CppAltStart`,
  `d2CppAltStart_even_succ`, `d2CppAltStart_odd`:
  the starting wheel-6 indices for the complementary residue progression of `p = d2Val b`.
- `not_prime_d2Val_d2Start_add_mul`, `not_prime_d2Val_d2AltStart_add_mul`,
  `not_prime_d2Val_d2CppAltStart_add_mul`, `exists_d2AltStart_progression_of_dvd_d2Val`,
  `exists_d2CppAltStart_progression_of_dvd_d2Val`:
  compositeness of all marked indices and completeness of both progression pairs for wheel-6
  multiples of `d2Val b`.
- `d2Eliminated`, `d2Eliminated_iff_not_prime`, `d2SetPrimes`, `d2SetPrimes_eq_primesLE`:
  set-theoretic `D2SOE` elimination and exactness against `Nat.primesLE N`.
- `d2soeArray`, `d2soePrimes`, `d2soePrimes_eq_primesLE`, `d2soeCppArray`, `d2soeCppPrimes`,
  `d2soeCppPrimes_eq_primesLE`, `d2Eliminated_cutoffReal_iff`, `d2Eliminated_cutoff_iff`,
  `d2soeArray_eq_tight_cutoff`, `d2soeCppArray_eq_tight_cutoff`:
  executable boolean-array `D2SOE` sieves (both forward `g + f₂` and C++ `g - f₃` variants)
  using Eq. (4.9)'s `d2CutoffPaper` (`= d2CutoffReal`), proved equal to `Nat.primesLE N` and
  identical to the tighter floor-quotient `d2Cutoff` (`⌊√(d2Val e) / 3⌋`) variants.
- `d2MaxIdx_le_d1Limit`, `three_mul_d2MaxIdx_le`, `d2Cutoff_d2MaxIdx_le_d1Cutoff_d1Limit`,
  `d2CutoffPaper_d2MaxIdx_five`, `d2CutoffPaper_d2MaxIdx_le_d1Cutoff_d1Limit_of_nine_le`,
  `d1Cutoff_d1Limit_le_soeLastBound`, `all_sieves_eq_primesLE`:
  search-space and loop-cutoff inequalities across `SOE`, `D1SOE`/`DSOS`, and `D2SOE`, together
  with joint correctness of all formalized sieves.

## Source correspondence

- Section 4 (`Second development of SOE algorithm (D2SOE)`, lines 363–422):
  - Sequence switching (`g + f_3` vs `g + f_2` or `g - f_3`): `d2AltStart`, `d2CppAltStart`,
    `d2AltStart_even`, `d2AltStart_odd`, `d2CppAltStart_even_succ`, `d2CppAltStart_odd`.
  - Set-theoretic and C++ `D2SOE` algorithm: `d2Eliminated`, `d2Eliminated_iff_not_prime`,
    `d2SetPrimes`, `d2SetPrimes_eq_primesLE`, `d2soeArray`, `d2soePrimes`,
    `d2soePrimes_eq_primesLE`, `d2soeCppArray`, `d2soeCppPrimes`, `d2soeCppPrimes_eq_primesLE`,
    `d2Eliminated_cutoffReal_iff`, `d2Eliminated_cutoff_iff`, `d2soeArray_eq_tight_cutoff`,
    `d2soeCppArray_eq_tight_cutoff`.
- Section 5 (`Implementation results`):
  - Search-space and outer-loop cutoff bounds: `d2MaxIdx_le_d1Limit`, `three_mul_d2MaxIdx_le`,
    `d2Cutoff_d2MaxIdx_le_d1Cutoff_d1Limit`, `d2CutoffPaper_d2MaxIdx_five`,
    `d2CutoffPaper_d2MaxIdx_le_d1Cutoff_d1Limit_of_nine_le`, `d1Cutoff_d1Limit_le_soeLastBound`.

## Formalization Notes

Uses the repaired upper index `d2MaxIdx N` and `b`-parity sequence test from
`SecondSieveFormulas`, together with Eq. (4.9)'s ceiling cutoff `d2CutoffPaper` (`= d2CutoffReal`)
proved equivalent to the tighter floor-quotient cutoff `d2Cutoff` (`⌊√(d2Val e) / 3⌋`) for
`d2Eliminated`, `d2soeArray`, and `d2soeCppArray`.
-/

public section

namespace Papers.arxiv_2102_06653

/-! ### Complementary Sequence Starting Indices and Progression Completeness -/

/-- Forward starting wheel-6 index for the complementary progression of `d2Val b`:
`d2Start b + d2Step₃Nat (d2Val b)` when `b` is odd (`d2Val b ≡ 5 (mod 6)`), and
`d2Start b + d2Step₂Nat (d2Val b)` when `b` is even (`d2Val b ≡ 1 (mod 6)`). -/
@[expose]
def d2AltStart (b : ℕ) : ℕ :=
  d2Start b + if Odd b then d2Step₃Nat (d2Val b) else d2Step₂Nat (d2Val b)

lemma d2AltStart_def (b : ℕ) :
    d2AltStart b = d2Start b + if Odd b then d2Step₃Nat (d2Val b) else d2Step₂Nat (d2Val b) :=
  rfl

/-- At even `b = 2 * k`, `d2AltStart (2 * k)` equals `d2Seq2 (d2Val (2 * k)) k`. -/
theorem d2AltStart_even (k : ℕ) : d2AltStart (2 * k) = d2Seq2 (d2Val (2 * k)) k := by
  have hnot : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr (even_two_mul k)
  simp only [d2AltStart_def, hnot, ↓reduceIte, d2Start_even_add_d2Step₂]

/-- At odd `b = 2 * k + 1`, `d2AltStart (2 * k + 1)` equals `d2Seq1 (d2Val (2 * k + 1)) (k + 1)`. -/
theorem d2AltStart_odd (k : ℕ) :
    d2AltStart (2 * k + 1) = d2Seq1 (d2Val (2 * k + 1)) (k + 1) := by
  have hodd : Odd (2 * k + 1) := odd_two_mul_add_one k
  simp only [d2AltStart_def, hodd, ↓reduceIte, d2Start_odd_add_d2Step₃]

/-- `d2Start b` is strictly smaller than `d2AltStart b` for every `b : ℕ`. -/
theorem d2Start_lt_d2AltStart (b : ℕ) : d2Start b < d2AltStart b := by
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hnot : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr (even_two_mul k)
    rw [← two_mul]
    simp only [d2AltStart_def, hnot, ↓reduceIte, d2Val_even, d2Step₂Nat_mod_one]
    omega
  · have hodd : Odd (2 * k + 1) := odd_two_mul_add_one k
    simp only [d2AltStart_def, hodd, ↓reduceIte, d2Val_odd, d2Step₃Nat_mod_five]
    omega

/-- C++ listing starting wheel-6 index for the complementary progression of `d2Val b`:
`d2Start b + d2Step₃Nat (d2Val b)` when `b` is odd and `d2Start b - d2Step₃Nat (d2Val b)` when
`b` is even. -/
@[expose]
def d2CppAltStart (b : ℕ) : ℕ :=
  if Odd b then d2Start b + d2Step₃Nat (d2Val b) else d2Start b - d2Step₃Nat (d2Val b)

lemma d2CppAltStart_def (b : ℕ) :
    d2CppAltStart b =
      if Odd b then d2Start b + d2Step₃Nat (d2Val b) else d2Start b - d2Step₃Nat (d2Val b) :=
  rfl

/-- At even `b = 2 * (k + 1)`, `d2CppAltStart (2 * (k + 1))` equals
`d2Seq2 (d2Val (2 * (k + 1))) k`. -/
theorem d2CppAltStart_even_succ (k : ℕ) :
    d2CppAltStart (2 * (k + 1)) = d2Seq2 (d2Val (2 * (k + 1))) k := by
  have hnot : ¬ Odd (2 * (k + 1)) := Nat.not_odd_iff_even.mpr (even_two_mul _)
  have hk : 1 ≤ k + 1 := by omega
  simp only [d2CppAltStart_def, hnot, ↓reduceIte]
  rw [d2Start_even_sub_d2Step₃ hk, Nat.add_sub_cancel]

/-- At odd `b = 2 * k + 1`, `d2CppAltStart (2 * k + 1)` equals
`d2Seq1 (d2Val (2 * k + 1)) (k + 1)`. -/
theorem d2CppAltStart_odd (k : ℕ) :
    d2CppAltStart (2 * k + 1) = d2Seq1 (d2Val (2 * k + 1)) (k + 1) := by
  have hodd : Odd (2 * k + 1) := odd_two_mul_add_one k
  simp only [d2CppAltStart_def, hodd, ↓reduceIte, d2Start_odd_add_d2Step₃]

/-- For `1 ≤ b`, every primary-progression index `d2Start b + t * d2Step₁Nat (d2Val b)` has
composite `d2Val`. -/
theorem not_prime_d2Val_d2Start_add_mul {b : ℕ} (hb : 1 ≤ b) (t : ℕ) :
    ¬ (d2Val (d2Start b + t * d2Step₁Nat (d2Val b))).Prime := by
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    rw [← two_mul, d2Start_even_eq_d2Seq1, ← d2Seq1_add, d2Val_d2Seq1 (d2Val_coprime_six _),
      d2Val_even]
    exact Nat.not_prime_mul (by omega) (by omega)
  · rw [d2Start_odd_eq_d2Seq2, ← d2Seq2_add, d2Val_d2Seq2 (d2Val_coprime_six _), d2Val_odd]
    exact Nat.not_prime_mul (by omega) (by omega)

/-- For `1 ≤ b`, every forward complementary-progression index
`d2AltStart b + t * d2Step₁Nat (d2Val b)` has composite `d2Val`. -/
theorem not_prime_d2Val_d2AltStart_add_mul {b : ℕ} (hb : 1 ≤ b) (t : ℕ) :
    ¬ (d2Val (d2AltStart b + t * d2Step₁Nat (d2Val b))).Prime := by
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    rw [← two_mul, d2AltStart_even, ← d2Seq2_add, d2Val_d2Seq2 (d2Val_coprime_six _), d2Val_even]
    exact Nat.not_prime_mul (by omega) (by omega)
  · rw [d2AltStart_odd, ← d2Seq1_add, d2Val_d2Seq1 (d2Val_coprime_six _), d2Val_odd]
    exact Nat.not_prime_mul (by omega) (by omega)

/-- For `1 ≤ b`, every C++ complementary-progression index
`d2CppAltStart b + t * d2Step₁Nat (d2Val b)` has composite `d2Val`. -/
theorem not_prime_d2Val_d2CppAltStart_add_mul {b : ℕ} (hb : 1 ≤ b) (t : ℕ) :
    ¬ (d2Val (d2CppAltStart b + t * d2Step₁Nat (d2Val b))).Prime := by
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [← two_mul, d2CppAltStart_even_succ, ← d2Seq2_add, d2Val_d2Seq2 (d2Val_coprime_six _),
      d2Val_even]
    exact Nat.not_prime_mul (by omega) (by omega)
  · rw [d2CppAltStart_odd, ← d2Seq1_add, d2Val_d2Seq1 (d2Val_coprime_six _), d2Val_odd]
    exact Nat.not_prime_mul (by omega) (by omega)

private lemma coprime_six_factor_cases {p n : ℕ} (hp : 0 < p) (hdvd : p ∣ d2Val n)
    (hsq : p ^ 2 ≤ d2Val n) :
    ∃ q, d2Val n = p * q ∧ p ≤ q ∧ ((∃ m, q = 6 * m + 1) ∨ (∃ m, q = 6 * m + 5)) := by
  obtain ⟨q, hq_eq⟩ := hdvd
  have hpq : p ≤ q := by
    rw [hq_eq, sq] at hsq
    exact Nat.le_of_mul_le_mul_left hsq hp
  have hq2 : ¬ 2 ∣ q := fun h ↦ d2Val_not_dvd_two n (hq_eq ▸ dvd_mul_of_dvd_right h p)
  have hq3 : ¬ 3 ∣ q := fun h ↦ d2Val_not_dvd_three n (hq_eq ▸ dvd_mul_of_dvd_right h p)
  refine ⟨q, hq_eq, hpq, ?_⟩
  by_cases hmod1 : q % 6 = 1
  · exact Or.inl ⟨q / 6, by omega⟩
  · exact Or.inr ⟨q / 6, by omega⟩

/-- Every wheel-6 multiple `d2Val n ≥ (d2Val b) ^ 2` (`1 ≤ b`) lies in one of the two forward
progressions starting at `d2Start b` or `d2AltStart b`. -/
theorem exists_d2AltStart_progression_of_dvd_d2Val {b n : ℕ} (hb : 1 ≤ b)
    (hdvd : d2Val b ∣ d2Val n) (hsq : (d2Val b) ^ 2 ≤ d2Val n) :
    ∃ t, n = d2Start b + t * d2Step₁Nat (d2Val b) ∨
      n = d2AltStart b + t * d2Step₁Nat (d2Val b) := by
  obtain ⟨q, hq_eq, hpq, hq_cases⟩ :=
    coprime_six_factor_cases (by have := d2Val_ge_five_of_pos hb; omega) hdvd hsq
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul] at hq_eq hpq ⊢
    have hp_val : d2Val (2 * k) = 6 * k + 1 := d2Val_even k
    rcases hq_cases with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hkm : k ≤ m := by rw [hp_val] at hpq; omega
      obtain ⟨t, rfl⟩ : ∃ t, m = k + t := ⟨m - k, by omega⟩
      refine ⟨t, Or.inl (d2Val_injective ?_)⟩
      rw [d2Start_even_eq_d2Seq1, ← d2Seq1_add, d2Val_d2Seq1 (d2Val_coprime_six _), hq_eq, mul_comm]
    · have hkm : k ≤ m := by rw [hp_val] at hpq; omega
      obtain ⟨t, rfl⟩ : ∃ t, m = k + t := ⟨m - k, by omega⟩
      refine ⟨t, Or.inr (d2Val_injective ?_)⟩
      rw [d2AltStart_even, ← d2Seq2_add, d2Val_d2Seq2 (d2Val_coprime_six _), hq_eq, mul_comm]
  · have hp_val : d2Val (2 * k + 1) = 6 * k + 5 := d2Val_odd k
    rcases hq_cases with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hkm : k + 1 ≤ m := by rw [hp_val] at hpq; omega
      obtain ⟨t, rfl⟩ : ∃ t, m = k + 1 + t := ⟨m - (k + 1), by omega⟩
      refine ⟨t, Or.inr (d2Val_injective ?_)⟩
      rw [d2AltStart_odd, ← d2Seq1_add, d2Val_d2Seq1 (d2Val_coprime_six _), hq_eq, mul_comm]
    · have hkm : k ≤ m := by rw [hp_val] at hpq; omega
      obtain ⟨t, rfl⟩ : ∃ t, m = k + t := ⟨m - k, by omega⟩
      refine ⟨t, Or.inl (d2Val_injective ?_)⟩
      rw [d2Start_odd_eq_d2Seq2, ← d2Seq2_add, d2Val_d2Seq2 (d2Val_coprime_six _), hq_eq, mul_comm]

/-- Every wheel-6 multiple `d2Val n ≥ (d2Val b) ^ 2` (`1 ≤ b`) also lies in one of the two C++
progressions starting at `d2Start b` or `d2CppAltStart b`. -/
theorem exists_d2CppAltStart_progression_of_dvd_d2Val {b n : ℕ} (hb : 1 ≤ b)
    (hdvd : d2Val b ∣ d2Val n) (hsq : (d2Val b) ^ 2 ≤ d2Val n) :
    ∃ t, n = d2Start b + t * d2Step₁Nat (d2Val b) ∨
      n = d2CppAltStart b + t * d2Step₁Nat (d2Val b) := by
  obtain ⟨q, hq_eq, hpq, hq_cases⟩ :=
    coprime_six_factor_cases (by have := d2Val_ge_five_of_pos hb; omega) hdvd hsq
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul] at hb hq_eq hpq ⊢
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    have hp_val : d2Val (2 * (r + 1)) = 6 * (r + 1) + 1 := d2Val_even (r + 1)
    rcases hq_cases with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hrm : r + 1 ≤ m := by rw [hp_val] at hpq; omega
      obtain ⟨t, rfl⟩ : ∃ t, m = r + 1 + t := ⟨m - (r + 1), by omega⟩
      refine ⟨t, Or.inl (d2Val_injective ?_)⟩
      rw [d2Start_even_eq_d2Seq1, ← d2Seq1_add, d2Val_d2Seq1 (d2Val_coprime_six _), hq_eq, mul_comm]
    · have hrm : r + 1 ≤ m := by rw [hp_val] at hpq; omega
      obtain ⟨t, rfl⟩ : ∃ t, m = r + (t + 1) := ⟨m - (r + 1), by omega⟩
      refine ⟨t + 1, Or.inr (d2Val_injective ?_)⟩
      rw [d2CppAltStart_even_succ, ← d2Seq2_add, d2Val_d2Seq2 (d2Val_coprime_six _),
        hq_eq, mul_comm]
  · have hp_val : d2Val (2 * k + 1) = 6 * k + 5 := d2Val_odd k
    rcases hq_cases with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hkm : k + 1 ≤ m := by rw [hp_val] at hpq; omega
      obtain ⟨t, rfl⟩ : ∃ t, m = k + 1 + t := ⟨m - (k + 1), by omega⟩
      refine ⟨t, Or.inr (d2Val_injective ?_)⟩
      rw [d2CppAltStart_odd, ← d2Seq1_add, d2Val_d2Seq1 (d2Val_coprime_six _), hq_eq, mul_comm]
    · have hkm : k ≤ m := by rw [hp_val] at hpq; omega
      obtain ⟨t, rfl⟩ : ∃ t, m = k + t := ⟨m - k, by omega⟩
      refine ⟨t, Or.inl (d2Val_injective ?_)⟩
      rw [d2Start_odd_eq_d2Seq2, ← d2Seq2_add, d2Val_d2Seq2 (d2Val_coprime_six _), hq_eq, mul_comm]

private lemma minFac_d2Val {n : ℕ} (hn1 : 1 ≤ n) :
    ∃ b, 1 ≤ b ∧ d2Val b = (d2Val n).minFac ∧ (d2Val b).Prime ∧
      d2Val b ∣ d2Val n ∧ d2Val b ≤ d2Val n := by
  have hn5 : 5 ≤ d2Val n := d2Val_ge_five_of_pos hn1
  let p := (d2Val n).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ d2Val n := Nat.minFac_dvd (d2Val n)
  have hpne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpdvd
    exact d2Val_not_dvd_two n hpdvd
  have hpne3 : p ≠ 3 := by
    intro h3
    rw [h3] at hpdvd
    exact d2Val_not_dvd_three n hpdvd
  obtain ⟨b, hb1, hp_eq, hbp⟩ := d2Val_prime_iff.mp ⟨hp, hpne2, hpne3⟩
  refine ⟨b, hb1, hp_eq.symm, hbp, ?_, ?_⟩
  · rwa [← hp_eq]
  · rw [← hp_eq]
    exact Nat.minFac_le (by omega)

/-! ### Set-Theoretic Second Development of SOE -/

/-- Wheel-6 index `n` is eliminated up to `e` in `D2SOE` if it lies on either progression
generated by some prime `d2Val b` with `1 ≤ b ≤ d2CutoffPaper e`. -/
@[expose]
def d2Eliminated (e n : ℕ) : Prop :=
  ∃ b, 1 ≤ b ∧ b ≤ d2CutoffPaper e ∧ (d2Val b).Prime ∧
    ∃ t, n = d2Start b + t * d2Step₁Nat (d2Val b) ∨
      n = d2AltStart b + t * d2Step₁Nat (d2Val b)

lemma d2Eliminated_def (e n : ℕ) :
    d2Eliminated e n ↔
      ∃ b, 1 ≤ b ∧ b ≤ d2CutoffPaper e ∧ (d2Val b).Prime ∧
        ∃ t, n = d2Start b + t * d2Step₁Nat (d2Val b) ∨
          n = d2AltStart b + t * d2Step₁Nat (d2Val b) :=
  Iff.rfl

/-- Bounded decidable characterization of `d2Eliminated e n`. -/
theorem d2Eliminated_iff_bounded (e n : ℕ) :
    d2Eliminated e n ↔
      ∃ b < d2CutoffPaper e + 1, 1 ≤ b ∧ (d2Val b).Prime ∧
        ((d2Start b ≤ n ∧ (n - d2Start b) % d2Step₁Nat (d2Val b) = 0) ∨
          (d2AltStart b ≤ n ∧ (n - d2AltStart b) % d2Step₁Nat (d2Val b) = 0)) := by
  rw [d2Eliminated_def]
  constructor
  · rintro ⟨b, hb1, hbe, hbp, t, rfl | rfl⟩
    · refine ⟨b, Nat.lt_succ_of_le hbe, hb1, hbp, Or.inl ⟨Nat.le_add_right _ _, ?_⟩⟩
      rw [Nat.add_sub_cancel_left]
      exact Nat.mul_mod_left t _
    · refine ⟨b, Nat.lt_succ_of_le hbe, hb1, hbp, Or.inr ⟨Nat.le_add_right _ _, ?_⟩⟩
      rw [Nat.add_sub_cancel_left]
      exact Nat.mul_mod_left t _
  · rintro ⟨b, hbe, hb1, hbp, ⟨hle, hmod⟩ | ⟨hle, hmod⟩⟩
    · refine ⟨b, hb1, Nat.lt_succ_iff.mp hbe, hbp,
        (n - d2Start b) / d2Step₁Nat (d2Val b), Or.inl ?_⟩
      have hdiv : d2Step₁Nat (d2Val b) ∣ n - d2Start b := Nat.dvd_of_mod_eq_zero hmod
      rw [Nat.div_mul_cancel hdiv, Nat.add_sub_of_le hle]
    · refine ⟨b, hb1, Nat.lt_succ_iff.mp hbe, hbp,
        (n - d2AltStart b) / d2Step₁Nat (d2Val b), Or.inr ?_⟩
      have hdiv : d2Step₁Nat (d2Val b) ∣ n - d2AltStart b := Nat.dvd_of_mod_eq_zero hmod
      rw [Nat.div_mul_cancel hdiv, Nat.add_sub_of_le hle]

instance (e n : ℕ) : Decidable (d2Eliminated e n) :=
  decidable_of_iff _ (d2Eliminated_iff_bounded e n).symm

/-- For `1 ≤ N` and `1 ≤ n ≤ d2MaxIdx N`, `d2Eliminated (d2MaxIdx N) n` holds if and only if
`d2Val n` is not prime. -/
theorem d2Eliminated_iff_not_prime {N n : ℕ} (hN : 1 ≤ N) (hn1 : 1 ≤ n) (hn : n ≤ d2MaxIdx N) :
    d2Eliminated (d2MaxIdx N) n ↔ ¬ (d2Val n).Prime := by
  constructor
  · rintro ⟨b, hb1, _, _, t, rfl | rfl⟩
    · exact not_prime_d2Val_d2Start_add_mul hb1 t
    · exact not_prime_d2Val_d2AltStart_add_mul hb1 t
  · intro hnp
    have hn5 : 5 ≤ d2Val n := d2Val_ge_five_of_pos hn1
    obtain ⟨b, hb1, hmin, hbp, hdvd, _⟩ := minFac_d2Val hn1
    have hsq : (d2Val b) ^ 2 ≤ d2Val n := by
      rw [hmin]
      exact Nat.minFac_sq_le_self (by omega) hnp
    have hbe : b ≤ d2CutoffPaper (d2MaxIdx N) :=
      le_d2CutoffPaper_d2MaxIdx_of_sq_le hN (hsq.trans ((d2Val_le_iff_le_d2MaxIdx hN).mpr hn))
    exact ⟨b, hb1, hbe, hbp, exists_d2AltStart_progression_of_dvd_d2Val hb1 hdvd hsq⟩

/-- The set-theoretic `D2SOE` prime finset up to `N`. -/
@[expose]
def d2SetPrimes (N : ℕ) : Finset ℕ :=
  (if 2 ≤ N then {2} else ∅) ∪ (if 3 ≤ N then {3} else ∅) ∪
    ((Finset.Icc 1 (d2MaxIdx N)).filter fun n ↦ ¬ d2Eliminated (d2MaxIdx N) n).image d2Val

lemma d2SetPrimes_def (N : ℕ) :
    d2SetPrimes N =
      (if 2 ≤ N then {2} else ∅) ∪ (if 3 ≤ N then {3} else ∅) ∪
        ((Finset.Icc 1 (d2MaxIdx N)).filter fun n ↦ ¬ d2Eliminated (d2MaxIdx N) n).image d2Val :=
  rfl

@[simp]
theorem mem_d2SetPrimes {N p : ℕ} :
    p ∈ d2SetPrimes N ↔
      (2 ≤ N ∧ p = 2) ∨ (3 ≤ N ∧ p = 3) ∨
        ∃ n, 1 ≤ n ∧ n ≤ d2MaxIdx N ∧ ¬ d2Eliminated (d2MaxIdx N) n ∧ d2Val n = p := by
  rw [d2SetPrimes_def, Finset.mem_union, Finset.mem_union, or_assoc]
  apply or_congr
  · split_ifs with h <;> simp [h]
  · apply or_congr
    · split_ifs with h <;> simp [h]
    · simp [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The set-theoretic `D2SOE` sieve equals `Nat.primesLE N`. -/
theorem d2SetPrimes_eq_primesLE (N : ℕ) : d2SetPrimes N = Nat.primesLE N := by
  ext p
  rw [mem_d2SetPrimes, Nat.mem_primesLE]
  constructor
  · rintro (⟨h2N, rfl⟩ | ⟨h3N, rfl⟩ | ⟨n, hn1, hn, hnot, rfl⟩)
    · exact ⟨h2N, Nat.prime_two⟩
    · exact ⟨h3N, Nat.prime_three⟩
    · have hN : 1 ≤ N :=
        hn1.trans (hn.trans ((d2MaxIdx_le_d2IdxNat N).trans (Nat.div_le_self N 3)))
      refine ⟨(d2Val_le_iff_le_d2MaxIdx hN).mpr hn, ?_⟩
      by_contra hnp
      exact hnot ((d2Eliminated_iff_not_prime hN hn1 hn).mpr hnp)
  · rintro ⟨hpN, hp⟩
    by_cases h2 : p = 2
    · subst h2
      exact Or.inl ⟨hpN, rfl⟩
    · by_cases h3 : p = 3
      · subst h3
        exact Or.inr (Or.inl ⟨hpN, rfl⟩)
      · have hN : 1 ≤ N := le_trans hp.one_lt.le hpN
        obtain ⟨n, hn1, rfl, hpn⟩ := d2Val_prime_iff.mp ⟨hp, h2, h3⟩
        have hn : n ≤ d2MaxIdx N := (d2Val_le_iff_le_d2MaxIdx hN).mp hpN
        have hnot : ¬ d2Eliminated (d2MaxIdx N) n := by
          rw [d2Eliminated_iff_not_prime hN hn1 hn]
          exact not_not.mpr hpn
        exact Or.inr (Or.inr ⟨n, hn1, hn, hnot, rfl⟩)

/-! ### Executable Array-Based Second Development of SOE -/

private def d2soeStepWith (altStart : ℕ → ℕ) (e : ℕ) (a : Array Bool) (b : ℕ) : Array Bool :=
  if 1 ≤ b ∧ !a.getD b true then
    let step := d2Step₁Nat (d2Val b)
    let a₁ := (List.range ((e - d2Start b) / step + 1)).foldl
      (fun arr t ↦ arr.setIfInBounds (d2Start b + t * step) true) a
    (List.range ((e - altStart b) / step + 1)).foldl
      (fun arr t ↦ arr.setIfInBounds (altStart b + t * step) true) a₁
  else a

private def d2soePrefixWith (altStart : ℕ → ℕ) (e k : ℕ) : Array Bool :=
  (List.range k).foldl (d2soeStepWith altStart e) (Array.replicate (e + 1) false)

private lemma size_foldl_setIfInBounds {α : Type*} (xs : List α) (f : α → ℕ)
    (arr : Array Bool) :
    (xs.foldl (fun a x ↦ a.setIfInBounds (f x) true) arr).size = arr.size := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Array.size_setIfInBounds]

private lemma getElem_foldl_setIfInBounds {α : Type*} (xs : List α) (f : α → ℕ)
    (arr : Array Bool) (j : ℕ) (hj : j < arr.size) :
    (xs.foldl (fun a x ↦ a.setIfInBounds (f x) true) arr)[j]'(by
        rw [size_foldl_setIfInBounds]; exact hj) =
      (arr[j] || decide (∃ x ∈ xs, f x = j)) := by
  induction xs generalizing arr with
  | nil => simp
  | cons x xs ih =>
    have hj' : j < (arr.setIfInBounds (f x) true).size := by
      rw [Array.size_setIfInBounds]; exact hj
    simp only [List.foldl_cons, ih (arr.setIfInBounds (f x) true) hj',
      Array.getElem_setIfInBounds hj, List.mem_cons, exists_eq_or_imp]
    by_cases hfx : f x = j <;> by_cases hex : ∃ y ∈ xs, f y = j <;> simp [hfx, hex]

private lemma size_d2soeStepWith (altStart : ℕ → ℕ) (e : ℕ) (a : Array Bool) (b : ℕ) :
    (d2soeStepWith altStart e a b).size = a.size := by
  by_cases h : 1 ≤ b ∧ !a.getD b true
  · have hstep : d2soeStepWith altStart e a b =
        let step := d2Step₁Nat (d2Val b)
        let a₁ := (List.range ((e - d2Start b) / step + 1)).foldl
          (fun arr t ↦ arr.setIfInBounds (d2Start b + t * step) true) a
        (List.range ((e - altStart b) / step + 1)).foldl
          (fun arr t ↦ arr.setIfInBounds (altStart b + t * step) true) a₁ := by
      rw [d2soeStepWith]; split_ifs; rfl
    rw [hstep]
    simp only [size_foldl_setIfInBounds]
  · have hstep : d2soeStepWith altStart e a b = a := by rw [d2soeStepWith]; split_ifs; rfl
    rw [hstep]

private lemma getElem_d2soeStepWith (altStart : ℕ → ℕ) (e : ℕ) (a : Array Bool) (b j : ℕ)
    (hj : j < a.size) :
    (d2soeStepWith altStart e a b)[j]'(by rw [size_d2soeStepWith]; exact hj) =
      if 1 ≤ b ∧ !a.getD b true then
        let step := d2Step₁Nat (d2Val b)
        (a[j] ||
          decide (∃ t < (e - d2Start b) / step + 1, d2Start b + t * step = j) ||
          decide (∃ t < (e - altStart b) / step + 1, altStart b + t * step = j))
      else a[j] := by
  by_cases h : 1 ≤ b ∧ !a.getD b true
  · have hstep : d2soeStepWith altStart e a b =
        let step := d2Step₁Nat (d2Val b)
        let a₁ := (List.range ((e - d2Start b) / step + 1)).foldl
          (fun arr t ↦ arr.setIfInBounds (d2Start b + t * step) true) a
        (List.range ((e - altStart b) / step + 1)).foldl
          (fun arr t ↦ arr.setIfInBounds (altStart b + t * step) true) a₁ := by
      rw [d2soeStepWith]; split_ifs; rfl
    have hrhs :
        (if 1 ≤ b ∧ !a.getD b true then
          let step := d2Step₁Nat (d2Val b)
          (a[j] ||
            decide (∃ t < (e - d2Start b) / step + 1, d2Start b + t * step = j) ||
            decide (∃ t < (e - altStart b) / step + 1, altStart b + t * step = j))
        else a[j]) =
          let step := d2Step₁Nat (d2Val b)
          (a[j] ||
            decide (∃ t < (e - d2Start b) / step + 1, d2Start b + t * step = j) ||
            decide (∃ t < (e - altStart b) / step + 1, altStart b + t * step = j)) := by
      split_ifs; rfl
    rw [hrhs]
    simp only [hstep]
    let step := d2Step₁Nat (d2Val b)
    let a₁ := (List.range ((e - d2Start b) / step + 1)).foldl
      (fun arr t ↦ arr.setIfInBounds (d2Start b + t * step) true) a
    have hj₁ : j < a₁.size := by
      dsimp only [a₁]
      rw [size_foldl_setIfInBounds]
      exact hj
    change (List.foldl (fun arr t ↦ arr.setIfInBounds (altStart b + t * step) true) a₁
      (List.range ((e - altStart b) / step + 1)))[j]'(by
        rw [size_foldl_setIfInBounds]; exact hj₁) = _
    rw [getElem_foldl_setIfInBounds _ _ a₁ j hj₁]
    have ha₁ : a₁[j]'hj₁ =
        (a[j] || decide (∃ t < (e - d2Start b) / step + 1, d2Start b + t * step = j)) := by
      dsimp only [a₁]
      rw [getElem_foldl_setIfInBounds _ _ a j hj]
      simp only [List.mem_range]
    rw [ha₁]
    simp only [List.mem_range, step]
  · have hstep : d2soeStepWith altStart e a b = a := by rw [d2soeStepWith]; split_ifs; rfl
    have hrhs :
        (if 1 ≤ b ∧ !a.getD b true then
          let step := d2Step₁Nat (d2Val b)
          (a[j] ||
            decide (∃ t < (e - d2Start b) / step + 1, d2Start b + t * step = j) ||
            decide (∃ t < (e - altStart b) / step + 1, altStart b + t * step = j))
        else a[j]) = a[j] := by
      split_ifs; rfl
    rw [hrhs]
    simp only [hstep]

private lemma size_d2soePrefixWith (altStart : ℕ → ℕ) (e k : ℕ) :
    (d2soePrefixWith altStart e k).size = e + 1 := by
  induction k with
  | zero => simp [d2soePrefixWith]
  | succ k ih =>
    simp only [d2soePrefixWith, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rw [size_d2soeStepWith]
    exact ih

private lemma getElem_d2soePrefixWith_iff (altStart : ℕ → ℕ)
    (halt_np : ∀ {b : ℕ}, 1 ≤ b → ∀ t, ¬ (d2Val (altStart b + t * d2Step₁Nat (d2Val b))).Prime)
    (halt_hit : ∀ {b n : ℕ}, 1 ≤ b → (d2Val b).Prime → d2Val b ∣ d2Val n →
      (d2Val b) ^ 2 ≤ d2Val n →
      ∃ t, n = d2Start b + t * d2Step₁Nat (d2Val b) ∨
        n = altStart b + t * d2Step₁Nat (d2Val b))
    (e k : ℕ) (hk : k ≤ d2CutoffPaper e + 1) :
    ∀ (j : ℕ) (hj : j ≤ e),
      (d2soePrefixWith altStart e k)[j]'(by rw [size_d2soePrefixWith]; omega) = true ↔
        ∃ b, 1 ≤ b ∧ b < k ∧ (d2Val b).Prime ∧
          ∃ t, j = d2Start b + t * d2Step₁Nat (d2Val b) ∨
            j = altStart b + t * d2Step₁Nat (d2Val b) := by
  induction k with
  | zero =>
    intro j _hj
    simp only [d2soePrefixWith, List.range_zero, List.foldl_nil, Array.getElem_replicate,
      Bool.false_eq_true, Nat.not_lt_zero, false_and, and_false, exists_false]
  | succ k ih =>
    have hk_le : k ≤ d2CutoffPaper e := by omega
    have hk_le' : k ≤ d2CutoffPaper e + 1 := Nat.le_succ_of_le hk_le
    have hk_e : k ≤ e := hk_le.trans (d2CutoffPaper_le_self e)
    have hk_size : k < (d2soePrefixWith altStart e k).size := by
      rw [size_d2soePrefixWith]; omega
    have hgetD : (d2soePrefixWith altStart e k).getD k true =
        (d2soePrefixWith altStart e k)[k]'hk_size :=
      (Array.getElem_eq_getD true).symm
    have hcond : (1 ≤ k ∧ !(d2soePrefixWith altStart e k).getD k true) ↔ (d2Val k).Prime := by
      rw [hgetD]
      constructor
      · rintro ⟨hk1, hfalse⟩
        by_contra hnp
        have hk5 : 5 ≤ d2Val k := d2Val_ge_five_of_pos hk1
        obtain ⟨b, hb1, hmin, hbp, hdvd, _⟩ := minFac_d2Val hk1
        have hpsq : (d2Val b) ^ 2 ≤ d2Val k := by
          rw [hmin]
          exact Nat.minFac_sq_le_self (by omega) hnp
        have hb5 : 5 ≤ d2Val b := d2Val_ge_five_of_pos hb1
        have hbk : b < k := by
          have hlt : d2Val b < d2Val k := by
            have hbsq : d2Val b < (d2Val b) ^ 2 := by
              rw [sq]
              exact Nat.lt_mul_self_iff.mpr (by omega)
            exact lt_of_lt_of_le hbsq hpsq
          exact d2Val_strictMono.lt_iff_lt.mp hlt
        obtain ⟨t, hkeq⟩ := halt_hit hb1 hbp hdvd hpsq
        have htrue : (d2soePrefixWith altStart e k)[k]'hk_size = true :=
          (ih hk_le' k hk_e).mpr ⟨b, hb1, hbk, hbp, t, hkeq⟩
        rw [htrue] at hfalse
        contradiction
      · intro hkp
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, d2Val_zero] at hkp
          exact Nat.not_prime_one hkp
        refine ⟨hk1, ?_⟩
        rw [Bool.not_eq_true', Bool.eq_false_iff]
        intro htrue
        obtain ⟨b, hb1, _, _, t, rfl | rfl⟩ := (ih hk_le' k hk_e).mp htrue
        · exact not_prime_d2Val_d2Start_add_mul hb1 t hkp
        · exact halt_np hb1 t hkp
    intro j hj
    have hj_size : j < (d2soePrefixWith altStart e k).size := by
      rw [size_d2soePrefixWith]; omega
    have hstep_eq :
        (d2soePrefixWith altStart e (k + 1))[j]'(by rw [size_d2soePrefixWith]; omega) =
          (d2soeStepWith altStart e (d2soePrefixWith altStart e k) k)[j]'(by
            rw [size_d2soeStepWith]; exact hj_size) := by
      simp only [d2soePrefixWith, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
    rw [hstep_eq, getElem_d2soeStepWith altStart e (d2soePrefixWith altStart e k) k j hj_size]
    by_cases hkp : (d2Val k).Prime
    · have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, d2Val_zero] at hkp
        exact Nat.not_prime_one hkp
      have hcond_true : 1 ≤ k ∧ !(d2soePrefixWith altStart e k).getD k true := hcond.mpr hkp
      simp only [hcond_true, and_self, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
      rw [ih hk_le' j hj]
      have hk_pos : 0 < d2Step₁Nat (d2Val k) := by
        rw [d2Step₁Nat_eq_two_mul]
        have := hkp.pos
        omega
      have hrange₁ :
          (∃ t < (e - d2Start k) / d2Step₁Nat (d2Val k) + 1,
            d2Start k + t * d2Step₁Nat (d2Val k) = j) ↔
            ∃ t, j = d2Start k + t * d2Step₁Nat (d2Val k) := by
        constructor
        · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
        · rintro ⟨t, rfl⟩
          refine ⟨t, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hk_pos).mpr ?_), rfl⟩
          omega
      have hrange₂ :
          (∃ t < (e - altStart k) / d2Step₁Nat (d2Val k) + 1,
            altStart k + t * d2Step₁Nat (d2Val k) = j) ↔
            ∃ t, j = altStart k + t * d2Step₁Nat (d2Val k) := by
        constructor
        · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
        · rintro ⟨t, rfl⟩
          refine ⟨t, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hk_pos).mpr ?_), rfl⟩
          omega
      rw [hrange₁, hrange₂]
      constructor
      · rintro ((⟨b, hb1, hbk, hbp, t, hform⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
        · exact ⟨b, hb1, Nat.lt_succ_of_lt hbk, hbp, t, hform⟩
        · exact ⟨k, hk1, Nat.lt_succ_self k, hkp, t, Or.inl rfl⟩
        · exact ⟨k, hk1, Nat.lt_succ_self k, hkp, t, Or.inr rfl⟩
      · rintro ⟨b, hb1, hbk, hbp, t, hform⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hbk with hlt | rfl
        · exact Or.inl (Or.inl ⟨b, hb1, hlt, hbp, t, hform⟩)
        · rcases hform with rfl | rfl
          · exact Or.inl (Or.inr ⟨t, rfl⟩)
          · exact Or.inr ⟨t, rfl⟩
    · have hcond_false : ¬ (1 ≤ k ∧ !(d2soePrefixWith altStart e k).getD k true) :=
        mt hcond.mp hkp
      simp only [hcond_false, ↓reduceIte]
      rw [ih hk_le' j hj]
      constructor
      · rintro ⟨b, hb1, hbk, hbp, t, hform⟩
        exact ⟨b, hb1, Nat.lt_succ_of_lt hbk, hbp, t, hform⟩
      · rintro ⟨b, hb1, hbk, hbp, t, hform⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hbk with hlt | rfl
        · exact ⟨b, hb1, hlt, hbp, t, hform⟩
        · exact absurd hbp hkp

private lemma d2soePrefixWith_cutoffPaper_eq_cutoff (altStart : ℕ → ℕ)
    (halt_pos : ∀ {b : ℕ}, 1 ≤ b → 1 ≤ altStart b)
    (halt_np : ∀ {b : ℕ}, 1 ≤ b → ∀ t, ¬ (d2Val (altStart b + t * d2Step₁Nat (d2Val b))).Prime)
    (halt_hit : ∀ {b n : ℕ}, 1 ≤ b → (d2Val b).Prime → d2Val b ∣ d2Val n →
      (d2Val b) ^ 2 ≤ d2Val n →
      ∃ t, n = d2Start b + t * d2Step₁Nat (d2Val b) ∨
        n = altStart b + t * d2Step₁Nat (d2Val b))
    (e : ℕ) :
    d2soePrefixWith altStart e (d2CutoffPaper e + 1) =
      d2soePrefixWith altStart e (d2Cutoff e + 1) := by
  rcases Nat.eq_or_lt_of_le (d2Cutoff_le_d2CutoffPaper e) with heq | hlt
  · rw [heq]
  · have hle_succ : d2CutoffPaper e ≤ d2Cutoff e + 1 := d2CutoffPaper_le_d2Cutoff_add_one e
    have hpaper : d2CutoffPaper e = d2Cutoff e + 1 := by omega
    rw [hpaper]
    set k := d2Cutoff e + 1
    have hstep_eq :
        d2soePrefixWith altStart e (k + 1) =
          d2soeStepWith altStart e (d2soePrefixWith altStart e k) k := by
      simp [d2soePrefixWith, List.range_succ]
    rw [hstep_eq]
    apply Array.ext
    · rw [size_d2soeStepWith]
    · intro j hj1 hj2
      have hj : j ≤ e := by
        rw [size_d2soePrefixWith] at hj2
        omega
      have hj_size : j < (d2soePrefixWith altStart e k).size := by
        rw [size_d2soePrefixWith]
        omega
      rw [getElem_d2soeStepWith altStart e (d2soePrefixWith altStart e k) k j hj_size]
      split_ifs with hcond
      · have hpre :=
          getElem_d2soePrefixWith_iff altStart halt_np halt_hit e k
            (by rw [hpaper]; exact Nat.le_succ _) j hj
        have hk_lt_start : e < d2Start k :=
          lt_d2Start_of_d2Cutoff_lt (Nat.lt_succ_self (d2Cutoff e))
        have hfalse1 :
            ¬ ∃ t < (e - d2Start k) / d2Step₁Nat (d2Val k) + 1,
              d2Start k + t * d2Step₁Nat (d2Val k) = j := by
          rintro ⟨t, _, ht⟩
          omega
        simp only [hfalse1, decide_false, Bool.or_false]
        by_cases h2 :
            ∃ t < (e - altStart k) / d2Step₁Nat (d2Val k) + 1,
              altStart k + t * d2Step₁Nat (d2Val k) = j
        · obtain ⟨t, _, rfl⟩ := h2
          have hj1_pos : 1 ≤ altStart k + t * d2Step₁Nat (d2Val k) :=
            le_trans (halt_pos hcond.1) (Nat.le_add_right _ _)
          have hnp : ¬ (d2Val (altStart k + t * d2Step₁Nat (d2Val k))).Prime :=
            halt_np hcond.1 t
          obtain ⟨b, hb1, hmin, hbp, hdvd, _⟩ := minFac_d2Val hj1_pos
          have h5 : 5 ≤ d2Val (altStart k + t * d2Step₁Nat (d2Val k)) :=
            d2Val_ge_five_of_pos hj1_pos
          have hsq : (d2Val b) ^ 2 ≤ d2Val (altStart k + t * d2Step₁Nat (d2Val k)) := by
            rw [hmin]
            exact Nat.minFac_sq_le_self (by omega) hnp
          have hbk : b < k := by
            have hsq_e : (d2Val b) ^ 2 ≤ d2Val e := hsq.trans (d2Val_strictMono.monotone hj)
            exact Nat.lt_succ_of_le (le_d2Cutoff_of_sq_le hsq_e)
          obtain ⟨t', ht'⟩ := halt_hit hb1 hbp hdvd hsq
          have htrue : (d2soePrefixWith altStart e k)[altStart k + t * d2Step₁Nat (d2Val k)] =
              true :=
            hpre.mpr ⟨b, hb1, hbk, hbp, t', ht'⟩
          rw [htrue]
          simp
        · simp only [h2, decide_false, Bool.or_false]
      · rfl

/-- Executable boolean array for `D2SOE` on wheel-6 indices `{0, ..., e}` using forward
complementary starts `d2AltStart` (`g + f₂` / `g + f₃`) and Eq. (4.9)'s `d2CutoffPaper`. -/
@[expose]
def d2soeArray (e : ℕ) : Array Bool :=
  (List.range (d2CutoffPaper e + 1)).foldl
    (fun a b ↦
      if 1 ≤ b ∧ !a.getD b true then
        let step := d2Step₁Nat (d2Val b)
        let a₁ := (List.range ((e - d2Start b) / step + 1)).foldl
          (fun arr t ↦ arr.setIfInBounds (d2Start b + t * step) true) a
        (List.range ((e - d2AltStart b) / step + 1)).foldl
          (fun arr t ↦ arr.setIfInBounds (d2AltStart b + t * step) true) a₁
      else a)
    (Array.replicate (e + 1) false)

lemma d2soeArray_def (e : ℕ) :
    d2soeArray e =
      (List.range (d2CutoffPaper e + 1)).foldl
        (fun a b ↦
          if 1 ≤ b ∧ !a.getD b true then
            let step := d2Step₁Nat (d2Val b)
            let a₁ := (List.range ((e - d2Start b) / step + 1)).foldl
              (fun arr t ↦ arr.setIfInBounds (d2Start b + t * step) true) a
            (List.range ((e - d2AltStart b) / step + 1)).foldl
              (fun arr t ↦ arr.setIfInBounds (d2AltStart b + t * step) true) a₁
          else a)
        (Array.replicate (e + 1) false) := rfl

private lemma d2soeArray_eq_d2soePrefixWith (e : ℕ) :
    d2soeArray e = d2soePrefixWith d2AltStart e (d2CutoffPaper e + 1) := rfl

@[simp]
theorem d2soeArray_size (e : ℕ) : (d2soeArray e).size = e + 1 := by
  rw [d2soeArray_eq_d2soePrefixWith, size_d2soePrefixWith]

/-- `d2soeArray e` coincides identically as a boolean array with running the outer loop only up
to the tighter floor-quotient cutoff `d2Cutoff e` (`⌊√(d2Val e) / 3⌋`). -/
theorem d2soeArray_eq_tight_cutoff (e : ℕ) :
    d2soeArray e =
      (List.range (d2Cutoff e + 1)).foldl
        (fun a b ↦
          if 1 ≤ b ∧ !a.getD b true then
            let step := d2Step₁Nat (d2Val b)
            let a₁ := (List.range ((e - d2Start b) / step + 1)).foldl
              (fun arr t ↦ arr.setIfInBounds (d2Start b + t * step) true) a
            (List.range ((e - d2AltStart b) / step + 1)).foldl
              (fun arr t ↦ arr.setIfInBounds (d2AltStart b + t * step) true) a₁
          else a)
        (Array.replicate (e + 1) false) :=
  d2soePrefixWith_cutoffPaper_eq_cutoff d2AltStart
    (fun hb ↦ hb.trans ((self_le_d2Start _).trans (d2Start_lt_d2AltStart _).le))
    (fun hb t ↦ not_prime_d2Val_d2AltStart_add_mul hb t)
    (fun hb _ hdvd hsq ↦ exists_d2AltStart_progression_of_dvd_d2Val hb hdvd hsq)
    e

/-- For every `1 ≤ n ≤ d2MaxIdx N` (`1 ≤ N`), entry `n` of `d2soeArray (d2MaxIdx N)` is `false`
if and only if `d2Val n` is prime. -/
theorem getElem_d2soeArray_eq_false_iff {N n : ℕ} (hN : 1 ≤ N) (hn1 : 1 ≤ n)
    (hn : n ≤ d2MaxIdx N) :
    (d2soeArray (d2MaxIdx N))[n]'(by rw [d2soeArray_size]; omega) = false ↔ (d2Val n).Prime := by
  have hprefix :=
    getElem_d2soePrefixWith_iff d2AltStart
      (fun hb t ↦ not_prime_d2Val_d2AltStart_add_mul hb t)
      (fun hb _ hdvd hsq ↦ exists_d2AltStart_progression_of_dvd_d2Val hb hdvd hsq)
      (d2MaxIdx N) (d2CutoffPaper (d2MaxIdx N) + 1) (le_refl _) n hn
  have hiff :
      (d2soeArray (d2MaxIdx N))[n]'(by rw [d2soeArray_size]; omega) = true ↔
        d2Eliminated (d2MaxIdx N) n := by
    simpa only [d2soeArray_eq_d2soePrefixWith, Nat.lt_succ_iff, d2Eliminated_def] using hprefix
  rw [← Bool.not_eq_true, hiff, d2Eliminated_iff_not_prime hN hn1 hn, not_not]

/-- The finset of primes up to `N` extracted from `d2soeArray (d2MaxIdx N)`. -/
@[expose]
def d2soePrimes (N : ℕ) : Finset ℕ :=
  (if 2 ≤ N then {2} else ∅) ∪ (if 3 ≤ N then {3} else ∅) ∪
    ((Finset.Icc 1 (d2MaxIdx N)).filter fun n ↦
      !(d2soeArray (d2MaxIdx N)).getD n true).image d2Val

lemma d2soePrimes_def (N : ℕ) :
    d2soePrimes N =
      (if 2 ≤ N then {2} else ∅) ∪ (if 3 ≤ N then {3} else ∅) ∪
        ((Finset.Icc 1 (d2MaxIdx N)).filter fun n ↦
          !(d2soeArray (d2MaxIdx N)).getD n true).image d2Val := rfl

@[simp]
theorem mem_d2soePrimes {N p : ℕ} :
    p ∈ d2soePrimes N ↔
      (2 ≤ N ∧ p = 2) ∨ (3 ≤ N ∧ p = 3) ∨
        ∃ n, 1 ≤ n ∧ n ≤ d2MaxIdx N ∧
          (d2soeArray (d2MaxIdx N)).getD n true = false ∧ d2Val n = p := by
  rw [d2soePrimes_def, Finset.mem_union, Finset.mem_union, or_assoc]
  apply or_congr
  · split_ifs with h <;> simp [h]
  · apply or_congr
    · split_ifs with h <;> simp [h]
    · simp [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The executable forward `D2SOE` sieve equals `Nat.primesLE N`. -/
theorem d2soePrimes_eq_primesLE (N : ℕ) : d2soePrimes N = Nat.primesLE N := by
  have heq : d2soePrimes N = d2SetPrimes N := by
    ext p
    rw [mem_d2soePrimes, mem_d2SetPrimes]
    apply or_congr Iff.rfl
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨n, hn1, hn, hgetD, rfl⟩
      have hN : 1 ≤ N :=
        hn1.trans (hn.trans ((d2MaxIdx_le_d2IdxNat N).trans (Nat.div_le_self N 3)))
      have hn_size : n < (d2soeArray (d2MaxIdx N)).size := by rw [d2soeArray_size]; omega
      have hfalse : (d2soeArray (d2MaxIdx N))[n]'hn_size = false := by
        rwa [Array.getElem_eq_getD true]
      have hp : (d2Val n).Prime := (getElem_d2soeArray_eq_false_iff hN hn1 hn).mp hfalse
      exact ⟨n, hn1, hn, by rw [d2Eliminated_iff_not_prime hN hn1 hn]; exact not_not.mpr hp, rfl⟩
    · rintro ⟨n, hn1, hn, hnot, rfl⟩
      have hN : 1 ≤ N :=
        hn1.trans (hn.trans ((d2MaxIdx_le_d2IdxNat N).trans (Nat.div_le_self N 3)))
      have hn_size : n < (d2soeArray (d2MaxIdx N)).size := by rw [d2soeArray_size]; omega
      have hp : (d2Val n).Prime := by
        by_contra hnp
        exact hnot ((d2Eliminated_iff_not_prime hN hn1 hn).mpr hnp)
      have hfalse : (d2soeArray (d2MaxIdx N))[n]'hn_size = false :=
        (getElem_d2soeArray_eq_false_iff hN hn1 hn).mpr hp
      exact ⟨n, hn1, hn, (Array.getElem_eq_getD true).symm.trans hfalse, rfl⟩
  rw [heq, d2SetPrimes_eq_primesLE]

/-- Executable boolean array for the C++ `D2SOE` variant on wheel-6 indices `{0, ..., e}` using
`d2CppAltStart` (`g - f₃` / `g + f₃`) and Eq. (4.9)'s `d2CutoffPaper`. -/
@[expose]
def d2soeCppArray (e : ℕ) : Array Bool :=
  (List.range (d2CutoffPaper e + 1)).foldl
    (fun a b ↦
      if 1 ≤ b ∧ !a.getD b true then
        let step := d2Step₁Nat (d2Val b)
        let a₁ := (List.range ((e - d2Start b) / step + 1)).foldl
          (fun arr t ↦ arr.setIfInBounds (d2Start b + t * step) true) a
        (List.range ((e - d2CppAltStart b) / step + 1)).foldl
          (fun arr t ↦ arr.setIfInBounds (d2CppAltStart b + t * step) true) a₁
      else a)
    (Array.replicate (e + 1) false)

lemma d2soeCppArray_def (e : ℕ) :
    d2soeCppArray e =
      (List.range (d2CutoffPaper e + 1)).foldl
        (fun a b ↦
          if 1 ≤ b ∧ !a.getD b true then
            let step := d2Step₁Nat (d2Val b)
            let a₁ := (List.range ((e - d2Start b) / step + 1)).foldl
              (fun arr t ↦ arr.setIfInBounds (d2Start b + t * step) true) a
            (List.range ((e - d2CppAltStart b) / step + 1)).foldl
              (fun arr t ↦ arr.setIfInBounds (d2CppAltStart b + t * step) true) a₁
          else a)
        (Array.replicate (e + 1) false) := rfl

private lemma d2soeCppArray_eq_d2soePrefixWith (e : ℕ) :
    d2soeCppArray e = d2soePrefixWith d2CppAltStart e (d2CutoffPaper e + 1) := rfl

@[simp]
theorem d2soeCppArray_size (e : ℕ) : (d2soeCppArray e).size = e + 1 := by
  rw [d2soeCppArray_eq_d2soePrefixWith, size_d2soePrefixWith]

private lemma one_le_d2CppAltStart {b : ℕ} (hb : 1 ≤ b) : 1 ≤ d2CppAltStart b := by
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [← two_mul, d2CppAltStart_even_succ, d2Seq2_def, d2IdxNat_def]
    have hge : 5 ≤ d2Val (2 * (m + 1)) := d2Val_ge_five_of_pos (by omega)
    have hmul : 25 ≤ (6 * m + 5) * d2Val (2 * (m + 1)) := by nlinarith
    omega
  · rw [d2CppAltStart_odd, d2Seq1_def, d2IdxNat_def]
    have hge : 5 ≤ d2Val (2 * k + 1) := d2Val_ge_five_of_pos hb
    have hmul : 25 ≤ (6 * (k + 1) + 1) * d2Val (2 * k + 1) := by nlinarith
    omega

/-- `d2soeCppArray e` coincides identically as a boolean array with running the outer loop only
up to the tighter floor-quotient cutoff `d2Cutoff e` (`⌊√(d2Val e) / 3⌋`). -/
theorem d2soeCppArray_eq_tight_cutoff (e : ℕ) :
    d2soeCppArray e =
      (List.range (d2Cutoff e + 1)).foldl
        (fun a b ↦
          if 1 ≤ b ∧ !a.getD b true then
            let step := d2Step₁Nat (d2Val b)
            let a₁ := (List.range ((e - d2Start b) / step + 1)).foldl
              (fun arr t ↦ arr.setIfInBounds (d2Start b + t * step) true) a
            (List.range ((e - d2CppAltStart b) / step + 1)).foldl
              (fun arr t ↦ arr.setIfInBounds (d2CppAltStart b + t * step) true) a₁
          else a)
        (Array.replicate (e + 1) false) :=
  d2soePrefixWith_cutoffPaper_eq_cutoff d2CppAltStart
    (fun hb ↦ one_le_d2CppAltStart hb)
    (fun hb t ↦ not_prime_d2Val_d2CppAltStart_add_mul hb t)
    (fun hb _ hdvd hsq ↦ exists_d2CppAltStart_progression_of_dvd_d2Val hb hdvd hsq)
    e

/-- For every `1 ≤ n ≤ d2MaxIdx N` (`1 ≤ N`), entry `n` of `d2soeCppArray (d2MaxIdx N)` is
`false` if and only if `d2Val n` is prime. -/
theorem getElem_d2soeCppArray_eq_false_iff {N n : ℕ} (hN : 1 ≤ N) (hn1 : 1 ≤ n)
    (hn : n ≤ d2MaxIdx N) :
    (d2soeCppArray (d2MaxIdx N))[n]'(by rw [d2soeCppArray_size]; omega) = false ↔
      (d2Val n).Prime := by
  have hprefix :=
    getElem_d2soePrefixWith_iff d2CppAltStart
      (fun hb t ↦ not_prime_d2Val_d2CppAltStart_add_mul hb t)
      (fun hb _ hdvd hsq ↦ exists_d2CppAltStart_progression_of_dvd_d2Val hb hdvd hsq)
      (d2MaxIdx N) (d2CutoffPaper (d2MaxIdx N) + 1) (le_refl _) n hn
  have hiff :
      (d2soeCppArray (d2MaxIdx N))[n]'(by rw [d2soeCppArray_size]; omega) = true ↔
        ∃ b, 1 ≤ b ∧ b ≤ d2CutoffPaper (d2MaxIdx N) ∧ (d2Val b).Prime ∧
          ∃ t, n = d2Start b + t * d2Step₁Nat (d2Val b) ∨
            n = d2CppAltStart b + t * d2Step₁Nat (d2Val b) := by
    simpa only [d2soeCppArray_eq_d2soePrefixWith, Nat.lt_succ_iff] using hprefix
  rw [← Bool.not_eq_true, hiff]
  constructor
  · intro hnot
    by_contra hnp
    have hn5 : 5 ≤ d2Val n := d2Val_ge_five_of_pos hn1
    obtain ⟨b, hb1, hmin, hbp, hdvd, _⟩ := minFac_d2Val hn1
    have hsq : (d2Val b) ^ 2 ≤ d2Val n := by
      rw [hmin]
      exact Nat.minFac_sq_le_self (by omega) hnp
    have hbe : b ≤ d2CutoffPaper (d2MaxIdx N) :=
      le_d2CutoffPaper_d2MaxIdx_of_sq_le hN (hsq.trans ((d2Val_le_iff_le_d2MaxIdx hN).mpr hn))
    exact hnot ⟨b, hb1, hbe, hbp, exists_d2CppAltStart_progression_of_dvd_d2Val hb1 hdvd hsq⟩
  · intro hp
    rintro ⟨b, hb1, _, _, t, rfl | rfl⟩
    · exact not_prime_d2Val_d2Start_add_mul hb1 t hp
    · exact not_prime_d2Val_d2CppAltStart_add_mul hb1 t hp

/-- The finset of primes up to `N` extracted from `d2soeCppArray (d2MaxIdx N)`. -/
@[expose]
def d2soeCppPrimes (N : ℕ) : Finset ℕ :=
  (if 2 ≤ N then {2} else ∅) ∪ (if 3 ≤ N then {3} else ∅) ∪
    ((Finset.Icc 1 (d2MaxIdx N)).filter fun n ↦
      !(d2soeCppArray (d2MaxIdx N)).getD n true).image d2Val

lemma d2soeCppPrimes_def (N : ℕ) :
    d2soeCppPrimes N =
      (if 2 ≤ N then {2} else ∅) ∪ (if 3 ≤ N then {3} else ∅) ∪
        ((Finset.Icc 1 (d2MaxIdx N)).filter fun n ↦
          !(d2soeCppArray (d2MaxIdx N)).getD n true).image d2Val := rfl

@[simp]
theorem mem_d2soeCppPrimes {N p : ℕ} :
    p ∈ d2soeCppPrimes N ↔
      (2 ≤ N ∧ p = 2) ∨ (3 ≤ N ∧ p = 3) ∨
        ∃ n, 1 ≤ n ∧ n ≤ d2MaxIdx N ∧
          (d2soeCppArray (d2MaxIdx N)).getD n true = false ∧ d2Val n = p := by
  rw [d2soeCppPrimes_def, Finset.mem_union, Finset.mem_union, or_assoc]
  apply or_congr
  · split_ifs with h <;> simp [h]
  · apply or_congr
    · split_ifs with h <;> simp [h]
    · simp [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The executable C++ `D2SOE` sieve equals `Nat.primesLE N`. -/
theorem d2soeCppPrimes_eq_primesLE (N : ℕ) : d2soeCppPrimes N = Nat.primesLE N := by
  have heq : d2soeCppPrimes N = d2SetPrimes N := by
    ext p
    rw [mem_d2soeCppPrimes, mem_d2SetPrimes]
    apply or_congr Iff.rfl
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨n, hn1, hn, hgetD, rfl⟩
      have hN : 1 ≤ N :=
        hn1.trans (hn.trans ((d2MaxIdx_le_d2IdxNat N).trans (Nat.div_le_self N 3)))
      have hn_size : n < (d2soeCppArray (d2MaxIdx N)).size := by rw [d2soeCppArray_size]; omega
      have hfalse : (d2soeCppArray (d2MaxIdx N))[n]'hn_size = false := by
        rwa [Array.getElem_eq_getD true]
      have hp : (d2Val n).Prime := (getElem_d2soeCppArray_eq_false_iff hN hn1 hn).mp hfalse
      exact ⟨n, hn1, hn, by rw [d2Eliminated_iff_not_prime hN hn1 hn]; exact not_not.mpr hp, rfl⟩
    · rintro ⟨n, hn1, hn, hnot, rfl⟩
      have hN : 1 ≤ N :=
        hn1.trans (hn.trans ((d2MaxIdx_le_d2IdxNat N).trans (Nat.div_le_self N 3)))
      have hn_size : n < (d2soeCppArray (d2MaxIdx N)).size := by rw [d2soeCppArray_size]; omega
      have hp : (d2Val n).Prime := by
        by_contra hnp
        exact hnot ((d2Eliminated_iff_not_prime hN hn1 hn).mpr hnp)
      have hfalse : (d2soeCppArray (d2MaxIdx N))[n]'hn_size = false :=
        (getElem_d2soeCppArray_eq_false_iff hN hn1 hn).mpr hp
      exact ⟨n, hn1, hn, (Array.getElem_eq_getD true).symm.trans hfalse, rfl⟩
  rw [heq, d2SetPrimes_eq_primesLE]

/-- `d2Eliminated e n` matches the real ceiling cutoff `d2CutoffReal e` from Eq. (4.9). -/
theorem d2Eliminated_cutoffReal_iff (e n : ℕ) :
    (∃ b : ℕ, 1 ≤ b ∧ (b : ℤ) ≤ d2CutoffReal e ∧ (d2Val b).Prime ∧
      ∃ t, n = d2Start b + t * d2Step₁Nat (d2Val b) ∨
        n = d2AltStart b + t * d2Step₁Nat (d2Val b)) ↔ d2Eliminated e n := by
  simp only [d2Eliminated_def, ← d2CutoffPaper_eq_d2CutoffReal, Int.ofNat_le]

/-- Extending the forward `D2SOE` outer-loop bound from the tighter floor-quotient cutoff
`d2Cutoff e` (`⌊√(d2Val e) / 3⌋`) to Eq. (4.9)'s `d2CutoffPaper e` marks no additional indices
`n ≤ e`. -/
theorem d2Eliminated_cutoff_iff {e n : ℕ} (hn : n ≤ e) :
    (∃ b : ℕ, 1 ≤ b ∧ b ≤ d2Cutoff e ∧ (d2Val b).Prime ∧
      ∃ t, n = d2Start b + t * d2Step₁Nat (d2Val b) ∨
        n = d2AltStart b + t * d2Step₁Nat (d2Val b)) ↔ d2Eliminated e n := by
  constructor
  · rintro ⟨b, hb1, hbe, hbp, t, hform⟩
    exact ⟨b, hb1, hbe.trans (d2Cutoff_le_d2CutoffPaper e), hbp, t, hform⟩
  · rintro ⟨b, hb1, hbpap, hbp, t, hform⟩
    have hble_add : b ≤ d2Cutoff e + 1 := hbpap.trans (d2CutoffPaper_le_d2Cutoff_add_one e)
    rcases Nat.lt_or_eq_of_le hble_add with hlt | rfl
    · exact ⟨b, hb1, Nat.lt_succ_iff.mp hlt, hbp, t, hform⟩
    · have hlt_start : e < d2Start (d2Cutoff e + 1) :=
        lt_d2Start_of_d2Cutoff_lt (Nat.lt_succ_self (d2Cutoff e))
      have hlt_alt : d2Start (d2Cutoff e + 1) < d2AltStart (d2Cutoff e + 1) :=
        d2Start_lt_d2AltStart _
      rcases hform with rfl | rfl <;> omega

/-! ### Search-Space Reduction and Joint Equivalence of All Sieves -/

/-- The `D2SOE` maximum index never exceeds the `D1SOE`/`DSOS` index limit. -/
theorem d2MaxIdx_le_d1Limit (N : ℕ) : d2MaxIdx N ≤ d1Limit N := by
  simp only [d2MaxIdx_def, d1Limit_def]
  omega

/-- `3 * d2MaxIdx N ≤ N` for every `N : ℕ`. -/
theorem three_mul_d2MaxIdx_le (N : ℕ) : 3 * d2MaxIdx N ≤ N := by
  simp only [d2MaxIdx_def]
  omega

/-- `2 * d1Limit N ≤ N` for every `N : ℕ`. -/
theorem two_mul_d1Limit_le (N : ℕ) : 2 * d1Limit N ≤ N := by
  simp only [d1Limit_def]
  omega

/-- For `1 ≤ N`, the tighter floor-quotient `D2SOE` outer-loop cutoff `d2Cutoff`
(`⌊√(d2Val e) / 3⌋`) never exceeds the `D1SOE`/`DSOS` outer-loop cutoff. -/
theorem d2Cutoff_d2MaxIdx_le_d1Cutoff_d1Limit {N : ℕ} (hN : 1 ≤ N) :
    d2Cutoff (d2MaxIdx N) ≤ d1Cutoff (d1Limit N) := by
  have hlt_sq : N < (oddVal (d1Cutoff (d1Limit N) + 1)) ^ 2 := by
    by_contra hle
    push Not at hle
    have hcontra := (le_d1Cutoff_d1Limit_iff hN).mpr hle
    omega
  rw [oddVal_def] at hlt_sq
  have hsqrt_lt : Nat.sqrt N < 2 * d1Cutoff (d1Limit N) + 3 := Nat.sqrt_lt'.mpr hlt_sq
  have hval_sqrt : Nat.sqrt (d2Val (d2MaxIdx N)) ≤ Nat.sqrt N :=
    Nat.sqrt_le_sqrt (d2Val_d2MaxIdx_le hN)
  rw [d2Cutoff_def]
  omega

/-- At `N = 5`, Eq. (4.9)'s ceiling cutoff `d2CutoffPaper (d2MaxIdx 5) = 1` strictly exceeds
`d1Cutoff (d1Limit 5) = 0` (since `⌊√5⌋ = 2 ≡ 2 (mod 3)`). -/
theorem d2CutoffPaper_d2MaxIdx_five :
    d2CutoffPaper (d2MaxIdx 5) = 1 ∧ d1Cutoff (d1Limit 5) = 0 := by
  have hm : d2MaxIdx 5 = 1 := rfl
  have hv : d2Val 1 = 5 := rfl
  have hl : d1Limit 5 = 2 := rfl
  have hsqrt4 : Nat.sqrt 4 = 2 := by
    change Nat.sqrt (2 * 2) = 2
    exact Nat.sqrt_eq 2
  have hsqrt5 : Nat.sqrt 5 = 2 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt'.mpr (by decide))
  rw [d2CutoffPaper_def, d1Cutoff_def, hm, hv, hl]
  simp [hsqrt4, hsqrt5]

/-- For all `N ≥ 9`, Eq. (4.9)'s ceiling cutoff `d2CutoffPaper (d2MaxIdx N)` never exceeds the
`D1SOE`/`DSOS` outer-loop cutoff `d1Cutoff (d1Limit N)`. -/
theorem d2CutoffPaper_d2MaxIdx_le_d1Cutoff_d1Limit_of_nine_le {N : ℕ} (hN : 9 ≤ N) :
    d2CutoffPaper (d2MaxIdx N) ≤ d1Cutoff (d1Limit N) := by
  by_cases h26 : N < 26
  · have hlt : d2Val (d2MaxIdx N) - 1 < 5 ^ 2 := by
      have hle := d2Val_d2MaxIdx_le (by omega : 1 ≤ N)
      omega
    have hsqrt_lt : Nat.sqrt (d2Val (d2MaxIdx N) - 1) < 5 := Nat.sqrt_lt'.mpr hlt
    have hge9 : 3 ^ 2 ≤ 2 * d1Limit N + 1 := by
      rw [d1Limit_def]
      omega
    have hsqrt_ge : 3 ≤ Nat.sqrt (2 * d1Limit N + 1) := Nat.le_sqrt'.mpr hge9
    rw [d2CutoffPaper_def, d1Cutoff_def]
    omega
  · have h26' : 26 ≤ N := by omega
    have hval : d2Val (d2MaxIdx N) - 1 ≤ N - 1 :=
      Nat.sub_le_sub_right (d2Val_d2MaxIdx_le (by omega)) 1
    have hs1 : Nat.sqrt (d2Val (d2MaxIdx N) - 1) ≤ Nat.sqrt (N - 1) := Nat.sqrt_le_sqrt hval
    have hs2 : Nat.sqrt (N - 1) ≤ Nat.sqrt (2 * d1Limit N + 1) := by
      apply Nat.sqrt_le_sqrt
      rw [d1Limit_def]
      omega
    have hge5 : 5 ^ 2 ≤ 2 * d1Limit N + 1 := by
      rw [d1Limit_def]
      omega
    have hsqrt_ge : 5 ≤ Nat.sqrt (2 * d1Limit N + 1) := Nat.le_sqrt'.mpr hge5
    rw [d2CutoffPaper_def, d1Cutoff_def]
    omega

/-- For `1 ≤ N`, the `D1SOE`/`DSOS` outer-loop cutoff never exceeds `soeLastBound N`. -/
theorem d1Cutoff_d1Limit_le_soeLastBound {N : ℕ} (hN : 1 ≤ N) :
    d1Cutoff (d1Limit N) ≤ soeLastBound N := by
  have hle := oddVal_d1Cutoff_le_soeLastBound hN
  rw [oddVal_def] at hle
  omega

/-- All ten set-theoretic and array-based prime sieves (`SOE`, `D1SOE`, `SOS`, `DSOS`, and both
`D2SOE` variants) coincide with `Nat.primesLE N` for every `N : ℕ`. -/
theorem all_sieves_eq_primesLE (N : ℕ) :
    soeSetPrimes N = Nat.primesLE N ∧
      soeArrayPrimes N = Nat.primesLE N ∧
      d1SetPrimes N = Nat.primesLE N ∧
      d1soePrimes N = Nat.primesLE N ∧
      sosSetPrimes N = Nat.primesLE N ∧
      dsosSetPrimes N = Nat.primesLE N ∧
      dsosPrimes N = Nat.primesLE N ∧
      d2SetPrimes N = Nat.primesLE N ∧
      d2soePrimes N = Nat.primesLE N ∧
      d2soeCppPrimes N = Nat.primesLE N :=
  ⟨soeSetPrimes_eq_primesLE N,
    soeArrayPrimes_eq_primesLE N,
    d1SetPrimes_eq_primesLE N,
    d1soePrimes_eq_primesLE N,
    sosSetPrimes_eq_primesLE N,
    dsosSetPrimes_eq_primesLE N,
    dsosPrimes_eq_primesLE N,
    d2SetPrimes_eq_primesLE N,
    d2soePrimes_eq_primesLE N,
    d2soeCppPrimes_eq_primesLE N⟩

end Papers.arxiv_2102_06653

end
