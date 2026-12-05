module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Factorials and Legendre's
   three-square theorem", arXiv:2101.01567, https://arxiv.org/abs/2101.01567. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.PrimeFin

import PaperLib.NumberTheory.Analytic.BertrandModFour
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Introduction: Factorials as Squares, Sums of Two Squares, and Sums of Four Squares

Formalization of the introductory results in Section 1 (``, lines 58–88) of Rob
Burns, *Factorials and Legendre's three-square theorem* (`arXiv:2101.01567v1`,
https://arxiv.org/abs/2101.01567), proved entirely under standard Lean axioms:

- Bertrand's postulate yields a prime $p \in (n/2, n]$ for every $n > 1$, so the highest power of
  $p$ dividing $n!$ is $1$ and $n!$ is never a perfect square.
- The sum of two squares theorem characterizing integers greater than $1$ representable as a sum
  of two integer squares by evenness of exponents of primes $p \equiv 3 \pmod 4$.
- Erdős's modulo-$4$ refinement of Bertrand's postulate: for every integer $n \ge 7$, there is a
  prime $p \equiv 3 \pmod 4$ with $n/2 < p \le n$.
- Erdős's classification of factorials expressible as sums of two squares: among positive
  integers $n$, $n!$ is a sum of two integer squares if and only if $n \in \{1, 2, 6\}$ (and over
  all $n \in \mathbb{N}$, if and only if $n \in \{0, 1, 2, 6\}$ since $0! = 1! = 1$).
- Lagrange's four-square theorem: every natural number, and in particular every factorial $n!$,
  is a sum of four integer squares.

## Main declarations

- `Papers.arxiv_2101_01567.exists_prime_in_half_window`,
  `Papers.arxiv_2101_01567.padicValNat_factorial_eq_one_of_lt_two_mul`,
  `Papers.arxiv_2101_01567.padicValNat_factorial_eq_one_of_half_lt`,
  `Papers.arxiv_2101_01567.multiplicity_factorial_eq_one_of_half_lt`,
  `Papers.arxiv_2101_01567.not_isSquare_factorial`,
  `Papers.arxiv_2101_01567.not_isSquare_int_factorial`: Bertrand's postulate in half-window form,
  unit $p$-adic valuation of $n!$ for primes in $(n/2, n]$, and non-squareness of $n!$ for $n > 1$.
- `Papers.arxiv_2101_01567.exists_nat_sq_add_sq_iff`,
  `Papers.arxiv_2101_01567.exists_int_sq_add_sq_iff_nat`,
  `Papers.arxiv_2101_01567.exists_int_sq_add_sq_iff_of_one_lt`,
  `Papers.arxiv_2101_01567.exists_int_sq_add_sq_iff_no_odd_prime_mod_four_eq_three`: the sum of
  two squares theorem over $\mathbb{N}$ and for integers $m > 1$.
- `Papers.arxiv_2101_01567.exists_prime_mod_four_eq_three_of_seven_le`: Erdős's theorem
  guaranteeing a prime $p \equiv 3 \pmod 4$ in $(n/2, n]$ for every $n \ge 7$.
- `Papers.arxiv_2101_01567.not_exists_sq_add_sq_factorial_of_seven_le`,
  `Papers.arxiv_2101_01567.exists_sq_add_sq_factorial_iff_of_pos`,
  `Papers.arxiv_2101_01567.exists_sq_add_sq_factorial_iff`,
  `Papers.arxiv_2101_01567.exists_nat_sq_add_sq_factorial_iff_of_pos`,
  `Papers.arxiv_2101_01567.exists_nat_sq_add_sq_factorial_iff`: Erdős's classification of
  factorials representable as sums of two squares.
- `Papers.arxiv_2101_01567.exists_int_sum_four_squares`,
  `Papers.arxiv_2101_01567.exists_sum_four_squares_factorial`,
  `Papers.arxiv_2101_01567.exists_nat_sum_four_squares_factorial`: Lagrange's four-square
  theorem for natural numbers and factorials.

## Source correspondence

* `factorial.tex`, Section 1 (``, lines 58–88):
  * Line 63 (Bertrand's postulate and non-squareness of $n!$ for $n > 1$):
    `exists_prime_in_half_window`, `padicValNat_factorial_eq_one_of_lt_two_mul`,
    `padicValNat_factorial_eq_one_of_half_lt`, `multiplicity_factorial_eq_one_of_half_lt`,
    `not_isSquare_factorial`, `not_isSquare_int_factorial`.
  * `` (lines 67–70): `exists_nat_sq_add_sq_iff`,
    `exists_int_sq_add_sq_iff_of_one_lt`,
    `exists_int_sq_add_sq_iff_no_odd_prime_mod_four_eq_three`.
  * `` (lines 78–81): `exists_prime_mod_four_eq_three_of_seven_le`.
  * Line 83 (Erdős's factorial two-squares classification):
    `not_exists_sq_add_sq_factorial_of_seven_le`, `exists_sq_add_sq_factorial_iff_of_pos`,
    `exists_sq_add_sq_factorial_iff`, `exists_nat_sq_add_sq_factorial_iff_of_pos`,
    `exists_nat_sq_add_sq_factorial_iff`.
  * Line 85 (Lagrange's four-square theorem for natural numbers and factorials):
    `exists_int_sum_four_squares`, `exists_sum_four_squares_factorial`,
    `exists_nat_sum_four_squares_factorial`.

## Formalization Notes

None in the scope of lines 58–88 of `arXiv:2101.01567v1`; the standing positive-integer domain
($n > 0$) in the classification of factorials expressible as sums of two squares is made explicit,
alongside the unconditional classification over all $n \in \mathbb{N}$ noting $0! = 1! = 1$.
-/

public section

namespace Papers.arxiv_2101_01567

section BertrandAndSquares

private lemma half_lt_cast_iff_lt_two_mul {n p : ℕ} :
    (n : ℝ) / 2 < (p : ℝ) ↔ n < 2 * p := by
  rw [div_lt_iff₀ two_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast (show (n : ℝ) < ((2 * p : ℕ) : ℝ) by push_cast; linarith)
  · have hr : (n : ℝ) < ((2 * p : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hr
    linarith

/-- By Bertrand's postulate, for every integer $n > 1$ there exists a prime $p$ satisfying
$n / 2 < p \le n$. -/
theorem exists_prime_in_half_window {n : ℕ} (hn : 1 < n) :
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) / 2 < (p : ℝ) ∧ p ≤ n := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  exact ⟨p, hp, half_lt_cast_iff_lt_two_mul.mpr (by omega), by omega⟩

/-- If $p$ is a prime satisfying $p \le n < 2p$, then the $p$-adic valuation of $n!$ equals $1$. -/
theorem padicValNat_factorial_eq_one_of_lt_two_mul {p n : ℕ} (hp : p.Prime)
    (hgt : n < 2 * p) (hle : p ≤ n) : padicValNat p n.factorial = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  have hsplit : p * 1 + (n - p) = n := by omega
  rw [← hsplit, multiplicity_factorial_mul_add 1 (by omega), multiplicity_factorial_mul]
  simp

/-- If $p$ is a prime in the half-window $(n/2, n]$, then the $p$-adic valuation of $n!$ equals
$1$. -/
theorem padicValNat_factorial_eq_one_of_half_lt {p n : ℕ} (hp : p.Prime)
    (hgt : (n : ℝ) / 2 < (p : ℝ)) (hle : p ≤ n) : padicValNat p n.factorial = 1 :=
  padicValNat_factorial_eq_one_of_lt_two_mul hp (half_lt_cast_iff_lt_two_mul.mp hgt) hle

/-- If $p$ is a prime in the half-window $(n/2, n]$, then the multiplicity of $p$ in $n!$ equals
$1$. -/
theorem multiplicity_factorial_eq_one_of_half_lt {p n : ℕ} (hp : p.Prime)
    (hgt : (n : ℝ) / 2 < (p : ℝ)) (hle : p ≤ n) : multiplicity p n.factorial = 1 := by
  rw [← Nat.padicValNat_def]
  exact padicValNat_factorial_eq_one_of_half_lt hp hgt hle

/-- For every integer $n > 1$, the factorial $n!$ is not a perfect square in $\mathbb{N}$. -/
theorem not_isSquare_factorial {n : ℕ} (hn : 1 < n) : ¬ IsSquare n.factorial := by
  rintro ⟨m, hm⟩
  obtain ⟨p, hp, hgt, hle⟩ := exists_prime_in_half_window hn
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm
    exact Nat.factorial_ne_zero n hm
  have hval : padicValNat p n.factorial = 1 :=
    padicValNat_factorial_eq_one_of_half_lt hp hgt hle
  rw [hm, Nat.padicValNat_def, Nat.multiplicity_mul hm0 hm0] at hval
  omega

/-- For every integer $n > 1$, the factorial $n!$ is not a perfect square in $\mathbb{Z}$. -/
theorem not_isSquare_int_factorial {n : ℕ} (hn : 1 < n) : ¬ IsSquare (n.factorial : ℤ) := by
  rintro ⟨z, hz⟩
  refine not_isSquare_factorial hn ⟨z.natAbs, ?_⟩
  have habs := congrArg Int.natAbs hz
  simpa [Int.natAbs_mul] using habs

end BertrandAndSquares

section SumOfTwoSquares

/-- A natural number $n$ can be written as a sum of two squares of natural numbers if and only if
every prime factor $p$ of $n$ with $p \equiv 3 \pmod 4$ divides $n$ to an even power. -/
theorem exists_nat_sq_add_sq_iff (n : ℕ) :
    (∃ x y : ℕ, x ^ 2 + y ^ 2 = n) ↔
      ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (padicValNat p n) := by
  simpa [eq_comm] using Nat.eq_sq_add_sq_iff (n := n)

/-- A natural number $n$ is a sum of two integer squares if and only if it is a sum of two
squares of natural numbers. -/
theorem exists_int_sq_add_sq_iff_nat (n : ℕ) :
    (∃ x y : ℤ, x ^ 2 + y ^ 2 = (n : ℤ)) ↔ ∃ x y : ℕ, x ^ 2 + y ^ 2 = n := by
  constructor
  · rintro ⟨x, y, hxy⟩
    refine ⟨x.natAbs, y.natAbs, ?_⟩
    have hcast : ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs]
      exact hxy
    exact Int.ofNat.inj hcast
  · rintro ⟨x, y, hxy⟩
    refine ⟨(x : ℤ), (y : ℤ), ?_⟩
    exact_mod_cast hxy

/-- **Sum of two squares theorem**: an integer $m > 1$ can be written as a sum of two integer
squares if and only if every prime $p \equiv 3 \pmod 4$ dividing $m$ occurs to an even exponent
in the prime decomposition of $m$. -/
theorem exists_int_sq_add_sq_iff_of_one_lt {m : ℤ} (hm : 1 < m) :
    (∃ x y : ℤ, x ^ 2 + y ^ 2 = m) ↔
      ∀ p ∈ m.natAbs.primeFactors, p % 4 = 3 → Even (padicValNat p m.natAbs) := by
  have hm_eq : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (by omega)
  conv_lhs => rw [← hm_eq]
  rw [exists_int_sq_add_sq_iff_nat, exists_nat_sq_add_sq_iff]

/-- Equivalent form of the sum of two squares theorem: an integer $m > 1$ can be written as a sum
of two integer squares if and only if its prime decomposition contains no term $p^k$ with
$p \equiv 3 \pmod 4$ prime and $k$ odd. -/
theorem exists_int_sq_add_sq_iff_no_odd_prime_mod_four_eq_three {m : ℤ} (hm : 1 < m) :
    (∃ x y : ℤ, x ^ 2 + y ^ 2 = m) ↔
      ¬ ∃ p ∈ m.natAbs.primeFactors, p % 4 = 3 ∧ Odd (padicValNat p m.natAbs) := by
  rw [exists_int_sq_add_sq_iff_of_one_lt hm]
  simp only [not_exists, not_and, Nat.not_odd_iff_even]

end SumOfTwoSquares

section ErdosFactorialTwoSquares

/-- **Erdős's modulo-$4$ Bertrand theorem**: for every integer $n \ge 7$, there exists a prime
$p \equiv 3 \pmod 4$ with $n / 2 < p \le n$. -/
theorem exists_prime_mod_four_eq_three_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (n : ℝ) / 2 < (p : ℝ) ∧ p ≤ n :=
  Nat.exists_prime_mod_four_eq_three_in_half_window hn

private lemma not_exists_sq_add_sq_factorial_of_prime_in_half_window {n p : ℕ}
    (hn : 1 < n) (hp : p.Prime) (hmod : p % 4 = 3)
    (hgt : (n : ℝ) / 2 < (p : ℝ)) (hle : p ≤ n) :
    ¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = (n.factorial : ℤ) := by
  intro hsum
  have hfac_gt : (1 : ℤ) < (n.factorial : ℤ) := by
    exact_mod_cast Nat.one_lt_factorial.mpr hn
  have heven := (exists_int_sq_add_sq_iff_of_one_lt hfac_gt).mp hsum p
    (by
      rw [Int.natAbs_natCast]
      exact Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_factorial hp.pos hle, Nat.factorial_ne_zero n⟩)
    hmod
  rw [Int.natAbs_natCast, padicValNat_factorial_eq_one_of_half_lt hp hgt hle] at heven
  exact Nat.not_even_one heven

/-- For every integer $n \ge 7$, the factorial $n!$ cannot be written as a sum of two integer
squares. -/
theorem not_exists_sq_add_sq_factorial_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    ¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = (n.factorial : ℤ) := by
  obtain ⟨p, hp, hmod, hgt, hle⟩ := exists_prime_mod_four_eq_three_of_seven_le hn
  exact not_exists_sq_add_sq_factorial_of_prime_in_half_window (by omega) hp hmod hgt hle

/-- **Erdős's factorial two-squares classification**: a positive integer $n$ has $n!$ representable
as a sum of two integer squares if and only if $n \in \{1, 2, 6\}$. -/
theorem exists_sq_add_sq_factorial_iff_of_pos {n : ℕ} (hn : 0 < n) :
    (∃ x y : ℤ, x ^ 2 + y ^ 2 = (n.factorial : ℤ)) ↔ n ∈ ({1, 2, 6} : Finset ℕ) := by
  constructor
  · intro hsum
    by_contra hnot
    by_cases h7 : 7 ≤ n
    · exact not_exists_sq_add_sq_factorial_of_seven_le h7 hsum
    · have h345 : n = 3 ∨ n = 4 ∨ n = 5 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
        omega
      have hgt3 : (n : ℝ) / 2 < ((3 : ℕ) : ℝ) :=
        half_lt_cast_iff_lt_two_mul.mpr (by omega)
      exact not_exists_sq_add_sq_factorial_of_prime_in_half_window
        (by omega) Nat.prime_three rfl hgt3 (by omega) hsum
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨1, 0, by norm_num [Nat.factorial]⟩
    · exact ⟨1, 1, by norm_num [Nat.factorial]⟩
    · exact ⟨24, 12, by norm_num [Nat.factorial]⟩

/-- Unconditional classification over all $n \in \mathbb{N}$: $n!$ is a sum of two integer
squares if and only if $n \in \{0, 1, 2, 6\}$ (noting $0! = 1! = 1$). -/
theorem exists_sq_add_sq_factorial_iff (n : ℕ) :
    (∃ x y : ℤ, x ^ 2 + y ^ 2 = (n.factorial : ℤ)) ↔ n ∈ ({0, 1, 2, 6} : Finset ℕ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro _; decide
    · intro _; exact ⟨1, 0, by norm_num [Nat.factorial]⟩
  · rw [exists_sq_add_sq_factorial_iff_of_pos hn]
    simp [hn.ne']

/-- Natural-number version of Erdős's classification: for positive $n \in \mathbb{N}$, $n!$ is a
sum of two natural-number squares if and only if $n \in \{1, 2, 6\}$. -/
theorem exists_nat_sq_add_sq_factorial_iff_of_pos {n : ℕ} (hn : 0 < n) :
    (∃ x y : ℕ, x ^ 2 + y ^ 2 = n.factorial) ↔ n ∈ ({1, 2, 6} : Finset ℕ) := by
  rw [← exists_int_sq_add_sq_iff_nat]
  exact exists_sq_add_sq_factorial_iff_of_pos hn

/-- Unconditional natural-number classification: $n!$ is a sum of two natural-number squares if
and only if $n \in \{0, 1, 2, 6\}$. -/
theorem exists_nat_sq_add_sq_factorial_iff (n : ℕ) :
    (∃ x y : ℕ, x ^ 2 + y ^ 2 = n.factorial) ↔ n ∈ ({0, 1, 2, 6} : Finset ℕ) := by
  rw [← exists_int_sq_add_sq_iff_nat]
  exact exists_sq_add_sq_factorial_iff n

end ErdosFactorialTwoSquares

section FourSquares

/-- **Lagrange's four-square theorem**: every natural number can be represented as the sum of four
integer squares. -/
theorem exists_int_sum_four_squares (n : ℕ) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ) := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  exact ⟨(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ), by exact_mod_cast h⟩

/-- Every factorial $n!$ can be represented as the sum of four integer squares. -/
theorem exists_sum_four_squares_factorial (n : ℕ) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n.factorial : ℤ) :=
  exists_int_sum_four_squares n.factorial

/-- Every factorial $n!$ can be represented as the sum of four squares of natural numbers. -/
theorem exists_nat_sum_four_squares_factorial (n : ℕ) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n.factorial :=
  Nat.sum_four_squares n.factorial

end FourSquares

end Papers.arxiv_2101_01567
