module

public import Papers.arxiv_2104_09726.PolyBernoulliLevel2
public import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Congruences and von Staudt--Clausen Theorem for Poly-Bernoulli Numbers with Level $2$

This module formalizes Sections 7 and 8 of Takao Komatsu, *Stirling numbers with level $2$ and
poly-Bernoulli numbers with level $2$* (`arXiv:2104.09726`), establishing the integer realization of
negative-index poly-Bernoulli numbers with level $2$, congruences modulo $6$, $5$, and $7$, the
specialization to Bernoulli numbers with level $2$, their initial values and fractional parts, the
von Staudt--Clausen theorem with level $2$, and the denominator coincidence with the cosecant
numbers.

## Main declarations

- `polyBernoulliLevel2Neg`, `polyBernoulliLevel2Neg_two_mul`, `cast_polyBernoulliLevel2Neg`:
  integer realization $\mathfrak{B}_n^{(-k)} \in \mathbb{Z}$ for $k, n \in \mathbb{N}$ and
  identification with `polyBernoulliLevel2 (-(k : ℤ)) n`.
- `six_dvd_polyBernoulliLevel2Neg_two_mul`, `polyBernoulliLevel2Neg_two_mul_zmod_six`:
  divisibility $6 \mid \mathfrak{B}_{2n}^{(-k)}$ for $n, k \ge 1$ (Theorem `th:cong6`).
- `polyBernoulliLevel2Neg_two_mul_zmod_five`, `polyBernoulliLevel2Neg_mod_five_table`:
  congruence modulo $5$ and full $2 \times 4$ periodicity table (Theorem `th:cong5`).
- `stirlingSecondLevel_two_two_right`, `polyBernoulliLevel2Neg_two_mul_zmod_seven`,
  `polyBernoulliLevel2Neg_mod_seven_table`: closed form for $\genfrac{\{}{\}}{0pt}{}{n}{2}_2$,
  congruence modulo $7$, and full $6 \times 6$ periodicity table (Theorem `th:cong7`).
- `bernoulliLevel2`, `bernoulliLevel2_zero`, `bernoulliLevel2_two_mul_add_one`,
  `bernoulliLevel2_two_mul`, `bernoulliLevel2_two` through `bernoulliLevel2_twenty`,
  `fract_bernoulliLevel2_zero` through `fract_bernoulliLevel2_twenty`: Bernoulli numbers with
  level $2$, their exact values for $0 \le 2n \le 20$, and Table 1 fractional parts.
- `bernoulliLevel2_vonStaudt_clausen`, `den_bernoulliLevel2_two_mul_eq_prod_primes`,
  `squarefree_den_bernoulliLevel2_two_mul`, `cosecantNumber`,
  `den_cosecantNumber_eq_den_bernoulliLevel2`, `den_cosecantTypo_three_ne_den_bernoulliLevel2`:
  von Staudt--Clausen theorem with level $2$ (Theorem `th:vs-c`), explicit examples at $n = 8, 9$,
  exact prime-product denominator formula, and equality with cosecant-number denominators.
- `exists_congruencesAndVonStaudt_witness`: concrete non-vacuity and errata witness.

## Source correspondence

- `main.tex`, Section 7 (lines 629–743): Theorem `th:cong6`,
  Theorem `th:cong5`, and Theorem `th:cong7`.
- `main.tex`, Section 8 (lines 749–871): definition of
  $\mathfrak{B}_n$, exact values $\mathfrak{B}_{2n}$ ($0 \le n \le 10$), Table 1 fractional parts,
  cosecant denominator remark, Theorem `th:vs-c`, and examples at $n = 8, 9$.

## Formalization Notes

- Section 8 (line 775) prints $-2(2^{2n-1} - 1) B_{2^n}$ for the cosecant numbers; the actual
  cosecant numbers have $B_{2n}$ in place of $B_{2^n}$, verified by
  `den_cosecantNumber_eq_den_bernoulliLevel2` and disproved for $B_{2^n}$ at $n = 3$ in
  `den_cosecantTypo_three_ne_den_bernoulliLevel2`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2104_09726

/-! ### Integer realization of $\mathfrak{B}_n^{(-k)}$ for $k \in \mathbb{N}$ -/

/-- Integer-valued poly-Bernoulli number with level $2$ at nonpositive superscript $-k$
($k, n \in \mathbb{N}$): zero when $n$ is odd, and
$\sum_{m=0}^{n/2} \genfrac{\{}{\}}{0pt}{}{n/2}{m}_2 (-1)^{n/2 - m} (2m)! (2m + 1)^k$ when $n$ is
even. -/
def polyBernoulliLevel2Neg (k n : ℕ) : ℤ :=
  if n % 2 = 0 then
    ∑ m ∈ Finset.range (n / 2 + 1),
      (stirlingSecondLevel 2 (n / 2) m : ℤ) * (-1 : ℤ) ^ (n / 2 - m) *
        ((2 * m).factorial : ℤ) * ((2 * m + 1 : ℤ) ^ k)
  else 0

/-- Unfolding identity for `polyBernoulliLevel2Neg`. -/
theorem polyBernoulliLevel2Neg_def (k n : ℕ) :
    polyBernoulliLevel2Neg k n =
      if n % 2 = 0 then
        ∑ m ∈ Finset.range (n / 2 + 1),
          (stirlingSecondLevel 2 (n / 2) m : ℤ) * (-1 : ℤ) ^ (n / 2 - m) *
            ((2 * m).factorial : ℤ) * ((2 * m + 1 : ℤ) ^ k)
      else 0 :=
  rfl

/-- Odd-indexed values of `polyBernoulliLevel2Neg` vanish. -/
@[simp]
theorem polyBernoulliLevel2Neg_two_mul_add_one (k n : ℕ) :
    polyBernoulliLevel2Neg k (2 * n + 1) = 0 := by
  rw [polyBernoulliLevel2Neg_def, ite_eq_right (by omega : (2 * n + 1) % 2 ≠ 0)]

/-- Explicit level-$2$ Stirling sum formula for `polyBernoulliLevel2Neg k (2 * n)`. -/
theorem polyBernoulliLevel2Neg_two_mul (k n : ℕ) :
    polyBernoulliLevel2Neg k (2 * n) =
      ∑ m ∈ Finset.range (n + 1),
        (stirlingSecondLevel 2 n m : ℤ) * (-1 : ℤ) ^ (n - m) *
          ((2 * m).factorial : ℤ) * ((2 * m + 1 : ℤ) ^ k) := by
  rw [polyBernoulliLevel2Neg_def, ite_eq_left (by omega : (2 * n) % 2 = 0),
    show (2 * n) / 2 = n by omega]

/-- Zeroth value of `polyBernoulliLevel2Neg`: $\mathfrak{B}_0^{(-k)} = 1$. -/
@[simp]
theorem polyBernoulliLevel2Neg_zero_right (k : ℕ) : polyBernoulliLevel2Neg k 0 = 1 := by
  rw [show (0 : ℕ) = 2 * 0 by rfl, polyBernoulliLevel2Neg_two_mul]
  simp

/-- For $n \ge 1$, the summation in `polyBernoulliLevel2Neg k (2 * n)` starts at $m = 1$. -/
theorem polyBernoulliLevel2Neg_two_mul_eq_sum_Icc {k n : ℕ} (hn : 1 ≤ n) :
    polyBernoulliLevel2Neg k (2 * n) =
      ∑ m ∈ Finset.Icc 1 n,
        (stirlingSecondLevel 2 n m : ℤ) * (-1 : ℤ) ^ (n - m) *
          ((2 * m).factorial : ℤ) * ((2 * m + 1 : ℤ) ^ k) := by
  rw [polyBernoulliLevel2Neg_two_mul, Finset.sum_range_succ']
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [stirlingSecondLevel_succ_zero, Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc]
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  · intro m _
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    omega
  · intro m _
    rfl

/-- Casting `polyBernoulliLevel2Neg k (2 * n)` to $\mathbb{Q}$ recovers
`polyBernoulliLevel2 (-(k : ℤ)) (2 * n)`. -/
theorem cast_polyBernoulliLevel2Neg_two_mul (k n : ℕ) :
    (polyBernoulliLevel2Neg k (2 * n) : ℚ) = polyBernoulliLevel2 (-(k : ℤ)) (2 * n) := by
  rw [polyBernoulliLevel2Neg_two_mul, polyBernoulliLevel2_two_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hbase : ((2 * m + 1 : ℤ) : ℚ) = (2 * m + 1 : ℚ) := by push_cast; rfl
  rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Int.cast_pow, hbase, zpow_neg,
    zpow_natCast, div_eq_mul_inv, inv_inv]

/-- Casting `polyBernoulliLevel2Neg k n` to $\mathbb{Q}$ recovers
`polyBernoulliLevel2 (-(k : ℤ)) n` for every $n \in \mathbb{N}$. -/
theorem cast_polyBernoulliLevel2Neg (k n : ℕ) :
    (polyBernoulliLevel2Neg k n : ℚ) = polyBernoulliLevel2 (-(k : ℤ)) n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, cast_polyBernoulliLevel2Neg_two_mul]
  · rw [polyBernoulliLevel2Neg_two_mul_add_one, polyBernoulliLevel2_two_mul_add_one, Int.cast_zero]

/-! ### Section 7: Congruences modulo $6$, $5$, and $7$ -/

/-- For $n, k \ge 1$, $6$ divides $\mathfrak{B}_{2n}^{(-k)}$. -/
theorem six_dvd_polyBernoulliLevel2Neg_two_mul {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (6 : ℤ) ∣ polyBernoulliLevel2Neg k (2 * n) := by
  rw [polyBernoulliLevel2Neg_two_mul_eq_sum_Icc hn]
  refine Finset.dvd_sum fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h6 : (6 : ℤ) ∣ ((2 * 1).factorial : ℤ) * ((2 * (1 : ℤ) + 1) ^ (k' + 1)) := by
      rw [pow_succ]
      refine ⟨(2 * (1 : ℤ) + 1) ^ k', ?_⟩
      norm_num [Nat.factorial]
      ring
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right h6 _
  · have h3le : 3 ≤ 2 * m := by omega
    have h6fac : 6 ∣ (2 * m).factorial := by
      simpa [Nat.factorial] using Nat.factorial_dvd_factorial h3le
    have h6facZ : (6 : ℤ) ∣ ((2 * m).factorial : ℤ) := Int.natCast_dvd_natCast.mpr h6fac
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h6facZ _) _

/-- For $n, k \ge 1$, $\mathfrak{B}_{2n}^{(-k)} \equiv 0 \pmod 6$. -/
theorem polyBernoulliLevel2Neg_two_mul_zmod_six {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (polyBernoulliLevel2Neg k (2 * n) : ZMod 6) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mpr (six_dvd_polyBernoulliLevel2Neg_two_mul hn hk)

/-- Modulo $5$ formula for $n, k \ge 1$:
$\mathfrak{B}_{2n}^{(-k)} \equiv (-1)^{n - 1} \cdot 2 \cdot 3^k \pmod 5$. -/
theorem polyBernoulliLevel2Neg_two_mul_zmod_five {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (polyBernoulliLevel2Neg k (2 * n) : ZMod 5) = (-1 : ZMod 5) ^ (n - 1) * 2 * 3 ^ k := by
  rw [polyBernoulliLevel2Neg_two_mul_eq_sum_Icc hn, Int.cast_sum]
  rw [Finset.sum_eq_single 1]
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [stirlingSecondLevel_one_right 2 n']
    push_cast
    norm_num [Nat.factorial]
  · intro m hm hm1
    have hm_ge1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_ge2 : 2 ≤ m := by omega
    rcases eq_or_lt_of_le hm_ge2 with rfl | hm3
    · have hk0 : k ≠ 0 := by omega
      have h5 : (5 : ZMod 5) ^ k = 0 := by
        rw [show (5 : ZMod 5) = 0 by decide, zero_pow hk0]
      push_cast
      rw [h5, mul_zero]
    · have h5fac : 5 ∣ (2 * m).factorial :=
        (Nat.Prime.dvd_factorial Nat.prime_five).mpr (by omega)
      have h5Z : ((2 * m).factorial : ZMod 5) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 5).mpr h5fac
      push_cast
      rw [h5Z, mul_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) hnot

private lemma zmod_pow_mod_eq {M : ℕ} (a : ZMod M) (m k : ℕ) (ha : a ^ m = 1) :
    a ^ k = a ^ (k % m) := by
  conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, ha, one_pow, one_mul]

/-- Explicit $2 \times 4$ periodicity table for $\mathfrak{B}_{2n}^{(-k)} \pmod 5$ for $n, k \ge 1$,
indexed by $(n \bmod 2, k \bmod 4)$. -/
theorem polyBernoulliLevel2Neg_mod_five_table {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (polyBernoulliLevel2Neg k (2 * n) : ZMod 5) =
      if n % 2 = 0 then
        match k % 4 with | 0 => 3 | 1 => 4 | 2 => 2 | _ => 1
      else
        match k % 4 with | 0 => 2 | 1 => 1 | 2 => 3 | _ => 4 := by
  rw [polyBernoulliLevel2Neg_two_mul_zmod_five hn hk,
    zmod_pow_mod_eq (-1 : ZMod 5) 2 (n - 1) (by decide),
    zmod_pow_mod_eq (3 : ZMod 5) 4 k (by decide)]
  by_cases hn2 : n % 2 = 0
  · have hnm : (n - 1) % 2 = 1 := by omega
    rw [ite_eq_left hn2, hnm]
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with
      h | h | h | h <;> (rw [h]; decide)
  · have hnm : (n - 1) % 2 = 0 := by omega
    rw [ite_eq_right hn2, hnm]
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with
      h | h | h | h <;> (rw [h]; decide)

/-- Three times the second-column level-$2$ Stirling number equals $4^{n - 1} - 1$:
$3 \genfrac{\{}{\}}{0pt}{}{n}{2}_2 = 4^{n - 1} - 1$ for every $n \in \mathbb{N}$. -/
theorem three_mul_stirlingSecondLevel_two_two (n : ℕ) :
    3 * stirlingSecondLevel 2 n 2 = 4 ^ (n - 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [stirlingSecondLevel_succ_succ, stirlingSecondLevel_one_right,
        show (1 + 1 : ℕ) ^ 2 = 4 by norm_num, mul_add, ← mul_assoc, mul_comm 3 4,
        mul_assoc, ih, show n + 1 + 1 - 1 = (n + 1 - 1) + 1 by omega, pow_succ']
      have hpow : 1 ≤ 4 ^ (n + 1 - 1) := Nat.one_le_pow _ _ (by decide)
      omega

/-- Closed-form second-column evaluation for level-$2$ Stirling numbers of the second kind:
$\genfrac{\{}{\}}{0pt}{}{n}{2}_2 = \frac{4^{n - 1} - 1}{3}$. -/
theorem stirlingSecondLevel_two_two_right (n : ℕ) :
    stirlingSecondLevel 2 n 2 = (4 ^ (n - 1) - 1) / 3 := by
  rw [← three_mul_stirlingSecondLevel_two_two n, Nat.mul_div_right _ (by decide)]

/-- Modulo $7$ formula for $n, k \ge 1$:
$\mathfrak{B}_{2n}^{(-k)} \equiv (-1)^{n - 1} \cdot 2 \cdot 3^k +
(-1)^n (4^{n - 1} - 1) 5^k \pmod 7$. -/
theorem polyBernoulliLevel2Neg_two_mul_zmod_seven {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (polyBernoulliLevel2Neg k (2 * n) : ZMod 7) =
      (-1 : ZMod 7) ^ (n - 1) * 2 * 3 ^ k +
        (-1 : ZMod 7) ^ n * ((4 : ZMod 7) ^ (n - 1) - 1) * 5 ^ k := by
  rw [polyBernoulliLevel2Neg_two_mul_eq_sum_Icc hn, Int.cast_sum]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [Finset.Icc_self]
    norm_num
  · have hsplit : Finset.Icc 1 n = insert 1 (insert 2 (((Finset.Icc 1 n).erase 1).erase 2)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_erase]
      omega
    have h1not : (1 : ℕ) ∉ insert 2 (((Finset.Icc 1 n).erase 1).erase 2) := by simp
    have h2not : (2 : ℕ) ∉ ((Finset.Icc 1 n).erase 1).erase 2 := by simp
    rw [hsplit, Finset.sum_insert h1not, Finset.sum_insert h2not]
    have hrest :
        ∑ m ∈ ((Finset.Icc 1 n).erase 1).erase 2,
            (((stirlingSecondLevel 2 n m : ℤ) * (-1 : ℤ) ^ (n - m) *
              ((2 * m).factorial : ℤ) * ((2 * m + 1 : ℤ) ^ k) : ℤ) : ZMod 7) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_Icc] at hm
      have hm3 : 3 ≤ m := by omega
      rcases eq_or_lt_of_le hm3 with rfl | hm4
      · have hk0 : k ≠ 0 := by omega
        have h7 : (7 : ZMod 7) ^ k = 0 := by
          rw [show (7 : ZMod 7) = 0 by decide, zero_pow hk0]
        push_cast
        rw [h7, mul_zero]
      · have h7fac : 7 ∣ (2 * m).factorial :=
          (Nat.Prime.dvd_factorial (by decide : Nat.Prime 7)).mpr (by omega)
        have h7Z : ((2 * m).factorial : ZMod 7) = 0 :=
          (ZMod.natCast_eq_zero_iff _ 7).mpr h7fac
        push_cast
        rw [h7Z, mul_zero, zero_mul]
    rw [hrest, add_zero]
    have h1 :
        (((stirlingSecondLevel 2 n 1 : ℤ) * (-1 : ℤ) ^ (n - 1) *
            ((2 * 1).factorial : ℤ) * ((2 * (1 : ℕ) + 1 : ℤ) ^ k) : ℤ) : ZMod 7) =
          (-1 : ZMod 7) ^ (n - 1) * 2 * 3 ^ k := by
      rw [show n = (n - 1) + 1 by omega, stirlingSecondLevel_one_right 2 (n - 1)]
      push_cast
      norm_num [Nat.factorial]
    have hpow2 : (-1 : ZMod 7) ^ (n - 2) = (-1 : ZMod 7) ^ n := by
      conv_rhs => rw [show n = (n - 2) + 2 by omega, pow_add,
        show (-1 : ZMod 7) ^ 2 = 1 by decide, mul_one]
    have hS2 :
        (stirlingSecondLevel 2 n 2 : ZMod 7) * 24 =
          (4 : ZMod 7) ^ (n - 1) - 1 := by
      have h3 : ((3 * stirlingSecondLevel 2 n 2 : ℕ) : ZMod 7) =
          ((4 ^ (n - 1) - 1 : ℕ) : ZMod 7) := by
        rw [three_mul_stirlingSecondLevel_two_two n]
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h3
      calc (stirlingSecondLevel 2 n 2 : ZMod 7) * 24
          = 8 * (3 * (stirlingSecondLevel 2 n 2 : ZMod 7)) := by ring
        _ = 1 * ((4 : ZMod 7) ^ (n - 1) - 1) := by
            rw [h3, show (8 : ZMod 7) = 1 by decide]
        _ = (4 : ZMod 7) ^ (n - 1) - 1 := one_mul _
    have h2 :
        (((stirlingSecondLevel 2 n 2 : ℤ) * (-1 : ℤ) ^ (n - 2) *
            ((2 * 2).factorial : ℤ) * ((2 * (2 : ℕ) + 1 : ℤ) ^ k) : ℤ) : ZMod 7) =
          (-1 : ZMod 7) ^ n * ((4 : ZMod 7) ^ (n - 1) - 1) * 5 ^ k := by
      push_cast
      rw [show (4 : ℕ).factorial = 24 by decide, hpow2]
      calc (stirlingSecondLevel 2 n 2 : ZMod 7) * (-1 : ZMod 7) ^ n * 24 * 5 ^ k
          = (-1 : ZMod 7) ^ n * ((stirlingSecondLevel 2 n 2 : ZMod 7) * 24) * 5 ^ k := by ring
        _ = (-1 : ZMod 7) ^ n * ((4 : ZMod 7) ^ (n - 1) - 1) * 5 ^ k := by rw [hS2]
    exact congrArg₂ (· + ·) h1 h2

private lemma zmod7_table_eval : ∀ r c : Fin 6,
    (-1 : ZMod 7) ^ (if r.val = 0 then 5 else r.val - 1) * 2 * 3 ^ c.val +
        (-1 : ZMod 7) ^ r.val * ((4 : ZMod 7) ^ (if r.val = 0 then 5 else r.val - 1) - 1) *
          5 ^ c.val =
      match r.val with
      | 0 => match c.val with | 0 => 6 | 1 => 6 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 0
      | 1 => match c.val with | 0 => 2 | 1 => 6 | 2 => 4 | 3 => 5 | 4 => 1 | _ => 3
      | 2 => match c.val with | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 6 | 4 => 5 | _ => 6
      | 3 => match c.val with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 6 | 4 => 6 | _ => 0
      | 4 => match c.val with | 0 => 5 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 6 | _ => 4
      | _ => match c.val with | 0 => 6 | 1 => 5 | 2 => 6 | 3 => 1 | 4 => 2 | _ => 1 := by
  decide

/-- Explicit $6 \times 6$ periodicity table for $\mathfrak{B}_{2n}^{(-k)} \pmod 7$ for $n, k \ge 1$,
indexed by $(n \bmod 6, k \bmod 6)$. -/
theorem polyBernoulliLevel2Neg_mod_seven_table {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (polyBernoulliLevel2Neg k (2 * n) : ZMod 7) =
      match n % 6 with
      | 0 => match k % 6 with | 0 => 6 | 1 => 6 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 0
      | 1 => match k % 6 with | 0 => 2 | 1 => 6 | 2 => 4 | 3 => 5 | 4 => 1 | _ => 3
      | 2 => match k % 6 with | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 6 | 4 => 5 | _ => 6
      | 3 => match k % 6 with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 6 | 4 => 6 | _ => 0
      | 4 => match k % 6 with | 0 => 5 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 6 | _ => 4
      | _ => match k % 6 with | 0 => 6 | 1 => 5 | 2 => 6 | 3 => 1 | 4 => 2 | _ => 1 := by
  rw [polyBernoulliLevel2Neg_two_mul_zmod_seven hn hk,
    zmod_pow_mod_eq (-1 : ZMod 7) 6 (n - 1) (by decide),
    zmod_pow_mod_eq (-1 : ZMod 7) 6 n (by decide),
    zmod_pow_mod_eq (4 : ZMod 7) 6 (n - 1) (by decide),
    zmod_pow_mod_eq (3 : ZMod 7) 6 k (by decide),
    zmod_pow_mod_eq (5 : ZMod 7) 6 k (by decide)]
  have hnm : (n - 1) % 6 = if n % 6 = 0 then 5 else n % 6 - 1 := by
    split_ifs <;> omega
  rw [hnm]
  exact zmod7_table_eval ⟨n % 6, Nat.mod_lt n (by decide)⟩ ⟨k % 6, Nat.mod_lt k (by decide)⟩

/-! ### Section 8: Bernoulli numbers with level $2$, Table 1, and von Staudt--Clausen -/

/-- Bernoulli numbers with level $2$: $\mathfrak{B}_n = \mathfrak{B}_n^{(1)} \in \mathbb{Q}$. -/
noncomputable def bernoulliLevel2 (n : ℕ) : ℚ :=
  polyBernoulliLevel2 1 n

/-- Unfolding identity for `bernoulliLevel2`. -/
theorem bernoulliLevel2_def (n : ℕ) :
    bernoulliLevel2 n = polyBernoulliLevel2 1 n :=
  rfl

/-- Zeroth Bernoulli number with level $2$: $\mathfrak{B}_0 = 1$. -/
@[simp]
theorem bernoulliLevel2_zero : bernoulliLevel2 0 = 1 :=
  polyBernoulliLevel2_zero_right 1

/-- Odd-indexed Bernoulli numbers with level $2$ vanish: $\mathfrak{B}_{2n + 1} = 0$. -/
@[simp]
theorem bernoulliLevel2_two_mul_add_one (n : ℕ) : bernoulliLevel2 (2 * n + 1) = 0 :=
  polyBernoulliLevel2_two_mul_add_one 1 n

/-- Explicit level-$2$ Stirling expression for $\mathfrak{B}_{2n}$:
$\mathfrak{B}_{2n} = \sum_{m=0}^n \genfrac{\{}{\}}{0pt}{}{n}{m}_2
\frac{(-1)^{n - m} (2m)!}{2m + 1}$. -/
theorem bernoulliLevel2_two_mul (n : ℕ) :
    bernoulliLevel2 (2 * n) =
      ∑ m ∈ Finset.range (n + 1),
        (stirlingSecondLevel 2 n m : ℚ) * (-1 : ℚ) ^ (n - m) *
          ((2 * m).factorial : ℚ) / (2 * m + 1 : ℚ) := by
  simpa [bernoulliLevel2_def] using polyBernoulliLevel2_two_mul 1 n

/-- For $n \ge 1$, the summation in `bernoulliLevel2 (2 * n)` starts at $m = 1$. -/
theorem bernoulliLevel2_two_mul_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) :
    bernoulliLevel2 (2 * n) =
      ∑ m ∈ Finset.Icc 1 n,
        (stirlingSecondLevel 2 n m : ℚ) * (-1 : ℚ) ^ (n - m) *
          ((2 * m).factorial : ℚ) / (2 * m + 1 : ℚ) := by
  rw [bernoulliLevel2_two_mul, Finset.sum_range_succ']
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [stirlingSecondLevel_succ_zero, Nat.cast_zero, zero_mul, zero_div, add_zero]
  refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc]
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  · intro m _
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    omega
  · intro m _
    push_cast
    rfl

private lemma stirling2_5 :
    stirlingSecondLevel 2 5 1 = 1 ∧ stirlingSecondLevel 2 5 2 = 85 ∧
    stirlingSecondLevel 2 5 3 = 147 ∧ stirlingSecondLevel 2 5 4 = 30 ∧
    stirlingSecondLevel 2 5 5 = 1 := by
  decide

private lemma stirling2_6 :
    stirlingSecondLevel 2 6 1 = 1 ∧ stirlingSecondLevel 2 6 2 = 341 ∧
    stirlingSecondLevel 2 6 3 = 1408 ∧ stirlingSecondLevel 2 6 4 = 627 ∧
    stirlingSecondLevel 2 6 5 = 55 ∧ stirlingSecondLevel 2 6 6 = 1 := by
  refine ⟨stirlingSecondLevel_one_right 2 5, ?_, ?_, ?_, ?_,
    stirlingSecondLevel_self 2 6⟩ <;>
    (rw [stirlingSecondLevel_succ_succ]; simp only [stirling2_5]; norm_num)

private lemma stirling2_7 :
    stirlingSecondLevel 2 7 1 = 1 ∧ stirlingSecondLevel 2 7 2 = 1365 ∧
    stirlingSecondLevel 2 7 3 = 13013 ∧ stirlingSecondLevel 2 7 4 = 11440 ∧
    stirlingSecondLevel 2 7 5 = 2002 ∧ stirlingSecondLevel 2 7 6 = 91 ∧
    stirlingSecondLevel 2 7 7 = 1 := by
  refine ⟨stirlingSecondLevel_one_right 2 6, ?_, ?_, ?_, ?_, ?_,
    stirlingSecondLevel_self 2 7⟩ <;>
    (rw [stirlingSecondLevel_succ_succ]; simp only [stirling2_6]; norm_num)

private lemma stirling2_8 :
    stirlingSecondLevel 2 8 1 = 1 ∧ stirlingSecondLevel 2 8 2 = 5461 ∧
    stirlingSecondLevel 2 8 3 = 118482 ∧ stirlingSecondLevel 2 8 4 = 196053 ∧
    stirlingSecondLevel 2 8 5 = 61490 ∧ stirlingSecondLevel 2 8 6 = 5278 ∧
    stirlingSecondLevel 2 8 7 = 140 ∧ stirlingSecondLevel 2 8 8 = 1 := by
  refine ⟨stirlingSecondLevel_one_right 2 7, ?_, ?_, ?_, ?_, ?_, ?_,
    stirlingSecondLevel_self 2 8⟩ <;>
    (rw [stirlingSecondLevel_succ_succ]; simp only [stirling2_7]; norm_num)

private lemma stirling2_9 :
    stirlingSecondLevel 2 9 1 = 1 ∧ stirlingSecondLevel 2 9 2 = 21845 ∧
    stirlingSecondLevel 2 9 3 = 1071799 ∧ stirlingSecondLevel 2 9 4 = 3255330 ∧
    stirlingSecondLevel 2 9 5 = 1733303 ∧ stirlingSecondLevel 2 9 6 = 251498 ∧
    stirlingSecondLevel 2 9 7 = 12138 ∧ stirlingSecondLevel 2 9 8 = 204 ∧
    stirlingSecondLevel 2 9 9 = 1 := by
  refine ⟨stirlingSecondLevel_one_right 2 8, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    stirlingSecondLevel_self 2 9⟩ <;>
    (rw [stirlingSecondLevel_succ_succ]; simp only [stirling2_8]; norm_num)

private lemma stirling2_10 :
    stirlingSecondLevel 2 10 1 = 1 ∧ stirlingSecondLevel 2 10 2 = 87381 ∧
    stirlingSecondLevel 2 10 3 = 9668036 ∧ stirlingSecondLevel 2 10 4 = 53157079 ∧
    stirlingSecondLevel 2 10 5 = 46587905 ∧ stirlingSecondLevel 2 10 6 = 10787231 ∧
    stirlingSecondLevel 2 10 7 = 846260 ∧ stirlingSecondLevel 2 10 8 = 25194 ∧
    stirlingSecondLevel 2 10 9 = 285 ∧ stirlingSecondLevel 2 10 10 = 1 := by
  refine ⟨stirlingSecondLevel_one_right 2 9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    stirlingSecondLevel_self 2 10⟩ <;>
    (rw [stirlingSecondLevel_succ_succ]; simp only [stirling2_9]; norm_num)

/-- Exact value $\mathfrak{B}_2 = \frac{2}{3}$. -/
theorem bernoulliLevel2_two : bernoulliLevel2 2 = 2 / 3 := by
  rw [bernoulliLevel2_def, polyBernoulliLevel2_two_right]; norm_num

/-- Exact value $\mathfrak{B}_4 = \frac{62}{15}$. -/
theorem bernoulliLevel2_four : bernoulliLevel2 4 = 62 / 15 := by
  rw [bernoulliLevel2_def, polyBernoulliLevel2_four_right]; norm_num

/-- Exact value $\mathfrak{B}_6 = \frac{1670}{21}$. -/
theorem bernoulliLevel2_six : bernoulliLevel2 6 = 1670 / 21 := by
  rw [bernoulliLevel2_def, polyBernoulliLevel2_six_right]; norm_num

/-- Exact value $\mathfrak{B}_8 = \frac{47102}{15}$. -/
theorem bernoulliLevel2_eight : bernoulliLevel2 8 = 47102 / 15 := by
  rw [bernoulliLevel2_def, polyBernoulliLevel2_eight_right]; norm_num

/-- Exact value $\mathfrak{B}_{10} = \frac{6936718}{33}$. -/
theorem bernoulliLevel2_ten : bernoulliLevel2 10 = 6936718 / 33 := by
  rw [bernoulliLevel2_def, polyBernoulliLevel2_ten_right]; norm_num

/-- Exact value $\mathfrak{B}_{12} = \frac{29167388522}{1365}$. -/
theorem bernoulliLevel2_twelve : bernoulliLevel2 12 = 29167388522 / 1365 := by
  rw [show (12 : ℕ) = 2 * 6 by rfl, bernoulliLevel2_two_mul_eq_sum_Icc (by decide),
    show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, stirling2_6]
  norm_num [Nat.factorial]

/-- Exact value $\mathfrak{B}_{14} = \frac{9208191626}{3}$. -/
theorem bernoulliLevel2_fourteen : bernoulliLevel2 14 = 9208191626 / 3 := by
  rw [show (14 : ℕ) = 2 * 7 by rfl, bernoulliLevel2_two_mul_eq_sum_Icc (by decide),
    show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, stirling2_7]
  norm_num [Nat.factorial]

/-- Exact value $\mathfrak{B}_{16} = \frac{150996747969694}{255}$. -/
theorem bernoulliLevel2_sixteen : bernoulliLevel2 16 = 150996747969694 / 255 := by
  rw [show (16 : ℕ) = 2 * 8 by rfl, bernoulliLevel2_two_mul_eq_sum_Icc (by decide),
    show Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, stirling2_8]
  norm_num [Nat.factorial]

/-- Exact value $\mathfrak{B}_{18} = \frac{58943788779804242}{399}$. -/
theorem bernoulliLevel2_eighteen : bernoulliLevel2 18 = 58943788779804242 / 399 := by
  rw [show (18 : ℕ) = 2 * 9 by rfl, bernoulliLevel2_two_mul_eq_sum_Icc (by decide),
    show Finset.Icc 1 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, stirling2_9]
  norm_num [Nat.factorial]

/-- Exact value $\mathfrak{B}_{20} = \frac{7637588708954836042}{165}$. -/
theorem bernoulliLevel2_twenty : bernoulliLevel2 20 = 7637588708954836042 / 165 := by
  rw [show (20 : ℕ) = 2 * 10 by rfl, bernoulliLevel2_two_mul_eq_sum_Icc (by decide),
    show Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, stirling2_10]
  norm_num [Nat.factorial]

private lemma fract_eq_of_eq_intCast_add {x y : ℚ} (z : ℤ) (h : x = (z : ℚ) + y)
    (hy0 : 0 ≤ y) (hy1 : y < 1) : Int.fract x = y := by
  rw [h, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hy0, hy1⟩]

/-- Table 1 fractional part at $n = 0$: $\mathfrak{B}_0 \bmod 1 = 0$. -/
theorem fract_bernoulliLevel2_zero : Int.fract (bernoulliLevel2 0) = 0 := by
  simp

/-- Table 1 fractional part at $n = 2$: $\mathfrak{B}_2 \bmod 1 = \frac{2}{3}$. -/
theorem fract_bernoulliLevel2_two : Int.fract (bernoulliLevel2 2) = 2 / 3 :=
  fract_eq_of_eq_intCast_add 0 (by rw [bernoulliLevel2_two]; norm_num) (by norm_num) (by norm_num)

/-- Table 1 fractional part at $n = 4$: $\mathfrak{B}_4 \bmod 1 = \frac{2}{15}$. -/
theorem fract_bernoulliLevel2_four : Int.fract (bernoulliLevel2 4) = 2 / 15 :=
  fract_eq_of_eq_intCast_add 4 (by rw [bernoulliLevel2_four]; norm_num) (by norm_num) (by norm_num)

/-- Table 1 fractional part at $n = 6$: $\mathfrak{B}_6 \bmod 1 = \frac{11}{21}$. -/
theorem fract_bernoulliLevel2_six : Int.fract (bernoulliLevel2 6) = 11 / 21 :=
  fract_eq_of_eq_intCast_add 79 (by rw [bernoulliLevel2_six]; norm_num) (by norm_num) (by norm_num)

/-- Table 1 fractional part at $n = 8$: $\mathfrak{B}_8 \bmod 1 = \frac{2}{15}$. -/
theorem fract_bernoulliLevel2_eight : Int.fract (bernoulliLevel2 8) = 2 / 15 :=
  fract_eq_of_eq_intCast_add 3140 (by rw [bernoulliLevel2_eight]; norm_num)
    (by norm_num) (by norm_num)

/-- Table 1 fractional part at $n = 10$: $\mathfrak{B}_{10} \bmod 1 = \frac{19}{33}$. -/
theorem fract_bernoulliLevel2_ten : Int.fract (bernoulliLevel2 10) = 19 / 33 :=
  fract_eq_of_eq_intCast_add 210203 (by rw [bernoulliLevel2_ten]; norm_num)
    (by norm_num) (by norm_num)

/-- Table 1 fractional part at $n = 12$: $\mathfrak{B}_{12} \bmod 1 = \frac{272}{1365}$. -/
theorem fract_bernoulliLevel2_twelve : Int.fract (bernoulliLevel2 12) = 272 / 1365 :=
  fract_eq_of_eq_intCast_add 21368050 (by rw [bernoulliLevel2_twelve]; norm_num)
    (by norm_num) (by norm_num)

/-- Table 1 fractional part at $n = 14$: $\mathfrak{B}_{14} \bmod 1 = \frac{2}{3}$. -/
theorem fract_bernoulliLevel2_fourteen : Int.fract (bernoulliLevel2 14) = 2 / 3 :=
  fract_eq_of_eq_intCast_add 3069397208 (by rw [bernoulliLevel2_fourteen]; norm_num)
    (by norm_num) (by norm_num)

/-- Table 1 fractional part at $n = 16$: $\mathfrak{B}_{16} \bmod 1 = \frac{19}{255}$. -/
theorem fract_bernoulliLevel2_sixteen : Int.fract (bernoulliLevel2 16) = 19 / 255 :=
  fract_eq_of_eq_intCast_add 592144109685 (by rw [bernoulliLevel2_sixteen]; norm_num)
    (by norm_num) (by norm_num)

/-- Table 1 fractional part at $n = 18$: $\mathfrak{B}_{18} \bmod 1 = \frac{188}{399}$. -/
theorem fract_bernoulliLevel2_eighteen : Int.fract (bernoulliLevel2 18) = 188 / 399 :=
  fract_eq_of_eq_intCast_add 147728793934346 (by rw [bernoulliLevel2_eighteen]; norm_num)
    (by norm_num) (by norm_num)

/-- Table 1 fractional part at $n = 20$: $\mathfrak{B}_{20} \bmod 1 = \frac{37}{165}$. -/
theorem fract_bernoulliLevel2_twenty : Int.fract (bernoulliLevel2 20) = 37 / 165 :=
  fract_eq_of_eq_intCast_add 46288416417908097 (by rw [bernoulliLevel2_twenty]; norm_num)
    (by norm_num) (by norm_num)

/-! ### Proof of Theorem `th:vs-c` (von Staudt--Clausen theorem with level 2) -/

private lemma odd_not_prime_dvd_factorial {m : ℕ} (hm : 1 ≤ m) (hnp : ¬ (2 * m + 1).Prime) :
    2 * m + 1 ∣ (2 * m).factorial := by
  let N := 2 * m + 1
  let a := N.minFac
  have hN1 : N ≠ 1 := by omega
  have haP : a.Prime := Nat.minFac_prime hN1
  have hadvd : a ∣ N := Nat.minFac_dvd N
  have ha_lt : a < N := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun h ↦ by
    rw [h] at haP
    exact hnp haP
  have ha2 : a ≠ 2 := by
    intro h2
    have h2dvd : 2 ∣ N := h2 ▸ hadvd
    omega
  have ha3 : 3 ≤ a := by
    have := haP.two_le
    omega
  let b := N / a
  have hab : a * b = N := Nat.mul_div_cancel' hadvd
  have hb1 : 1 < b := by
    by_contra hle
    have h1 : b ≤ 1 := by omega
    have hmul : a * b ≤ a * 1 := Nat.mul_le_mul_left a h1
    omega
  have hb_lt : b < N := by nlinarith
  have hfac_prod : (2 * m).factorial = ∏ i ∈ Finset.Ico 1 (2 * m + 1), i :=
    (Finset.prod_Ico_id_eq_factorial (2 * m)).symm
  rw [hfac_prod]
  rcases eq_or_ne a b with h_ab | hne
  · have hab' : a * a = N := by rwa [← h_ab] at hab
    have h3a : 3 * a ≤ a * a := Nat.mul_le_mul_right a ha3
    have h2a_le : 2 * a ≤ 2 * m := by
      dsimp only [N] at hab'
      omega
    have ha_ne_2a : a ≠ 2 * a := by omega
    have hsub : {a, 2 * a} ⊆ Finset.Ico 1 (2 * m + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hx ⊢
      rcases hx with rfl | rfl <;> omega
    have hdvd_pair :
        ∏ i ∈ ({a, 2 * a} : Finset ℕ), i ∣ ∏ i ∈ Finset.Ico 1 (2 * m + 1), i :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    rw [Finset.prod_pair ha_ne_2a] at hdvd_pair
    have hN_dvd : N ∣ a * (2 * a) := ⟨2, by linarith [hab']⟩
    exact hN_dvd.trans hdvd_pair
  · have hsub : {a, b} ⊆ Finset.Ico 1 (2 * m + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hx ⊢
      rcases hx with rfl | rfl <;> omega
    have hdvd_pair : ∏ i ∈ ({a, b} : Finset ℕ), i ∣ ∏ i ∈ Finset.Ico 1 (2 * m + 1), i :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    rw [Finset.prod_pair hne, hab] at hdvd_pair
    exact hdvd_pair

private lemma sum_neg_one_pow_choose_sub_eq {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 m, (-1 : ℤ) ^ j * ((2 * m).choose (m - j) : ℤ) =
      -((2 * m - 1).choose m : ℤ) := by
  have hIcc : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨t, ht, htj⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  let h : ℕ → ℤ := fun u ↦
    if u < m then (-1 : ℤ) ^ (u + 1) * ((2 * m - 1).choose (m - 1 - u) : ℤ) else 0
  have hstep :
      ∑ t ∈ Finset.range m, (-1 : ℤ) ^ (t + 1) * ((2 * m).choose (m - (t + 1)) : ℤ) =
        ∑ t ∈ Finset.range m, (h t - h (t + 1)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htm : t < m := Finset.mem_range.mp ht
    by_cases hlast : t + 1 = m
    · have hnt : ¬ t + 1 < m := by omega
      dsimp only [h]
      rw [ite_eq_left htm, ite_eq_right hnt, sub_zero, hlast, Nat.sub_self,
        Nat.choose_zero_right, Nat.cast_one, mul_one, show m - 1 - t = 0 by omega,
        Nat.choose_zero_right, Nat.cast_one, mul_one]
    · have ht1m : t + 1 < m := by omega
      dsimp only [h]
      rw [ite_eq_left htm, ite_eq_left ht1m]
      have h2m : 2 * m = (2 * m - 1) + 1 := by omega
      have hsub : m - (t + 1) = (m - 1 - (t + 1)) + 1 := by omega
      have hsub' : m - 1 - t = (m - 1 - (t + 1)) + 1 := by omega
      rw [h2m, hsub, Nat.choose_succ_succ, hsub', pow_succ (-1 : ℤ) (t + 1)]
      push_cast
      ring
  rw [hstep, Finset.sum_range_sub' h m]
  have hm0 : 0 < m := hm
  have hm_not : ¬ m < m := Nat.lt_irrefl m
  dsimp only [h]
  rw [ite_eq_left hm0, ite_eq_right hm_not, zero_add, pow_one, neg_one_mul, Nat.sub_zero,
    sub_zero]
  congr 1
  have hsymm : (2 * m - 1).choose (m - 1) = (2 * m - 1).choose m := by
    rw [← Nat.choose_symm (by omega : m - 1 ≤ 2 * m - 1),
      show 2 * m - 1 - (m - 1) = m by omega]
  exact_mod_cast hsymm

private lemma prod_range_add_two (m : ℕ) :
    ∏ i ∈ Finset.range m, (i + 2) = (m + 1) * m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    ring

private lemma choose_two_mul_sub_one_zmod {m : ℕ} (hm : 1 ≤ m) (hp : (2 * m + 1).Prime) :
    (((2 * m - 1).choose m : ℕ) : ZMod (2 * m + 1)) =
      (-1 : ZMod (2 * m + 1)) ^ m * ((m : ZMod (2 * m + 1)) + 1) := by
  let p := 2 * m + 1
  have hfp : Fact p.Prime := ⟨hp⟩
  have hdesc : (m.factorial : ZMod p) * (((2 * m - 1).choose m : ℕ) : ZMod p) =
      (((2 * m - 1).descFactorial m : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose]
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hprod : (((2 * m - 1).descFactorial m : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ m * (∏ i ∈ Finset.range m, ((i + 2 : ℕ) : ZMod p)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hterm : ∀ i ∈ Finset.range m, ((2 * m - 1 - i : ℕ) : ZMod p) =
        (-1 : ZMod p) * ((i + 2 : ℕ) : ZMod p) := by
      intro i hi
      have him : i < m := Finset.mem_range.mp hi
      have hadd : (2 * m - 1 - i) + (i + 2) = p := by omega
      have hcast : ((2 * m - 1 - i : ℕ) : ZMod p) + ((i + 2 : ℕ) : ZMod p) = 0 := by
        have := congrArg (Nat.cast (R := ZMod p)) hadd
        simpa [hp0] using this
      linear_combination hcast
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
  have hfac_prod : (∏ i ∈ Finset.range m, ((i + 2 : ℕ) : ZMod p)) =
      ((m : ZMod p) + 1) * (m.factorial : ZMod p) := by
    have hN := congrArg (Nat.cast (R := ZMod p)) (prod_range_add_two m)
    simpa [Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hN
  rw [hprod, hfac_prod] at hdesc
  have hfac_ne : (m.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  apply mul_left_cancel₀ hfac_ne
  linear_combination hdesc

private lemma sum_choose_mul_pow_eq_zero_of_lt {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    ∑ j ∈ Finset.Icc 1 m, (-1 : ℤ) ^ j * ((2 * m).choose (m - j) : ℤ) * (j : ℤ) ^ (2 * r) = 0 := by
  suffices hQ :
      ∑ j ∈ Finset.Icc 1 m,
          (-1 : ℚ) ^ j * ((2 * m).choose (m - j) : ℚ) * (j : ℚ) ^ (2 * r) = 0 by
    exact_mod_cast hQ
  have hcf0 : centralFactorialSecond (2 * r) (2 * m) = 0 :=
    centralFactorialSecond_eq_zero_of_lt (by omega : 2 * r < 2 * m)
  rw [centralFactorialSecond_def] at hcf0
  have hfac0 : (((2 * m).factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hsum0 := (mul_eq_zero.mp hcf0).resolve_left hfac0
  have hsplit : Finset.range (2 * m + 1) =
      Finset.range m ∪ insert m (Finset.Icc (m + 1) (2 * m)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range m) (insert m (Finset.Icc (m + 1) (2 * m))) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_range] at hi1
    simp only [Finset.mem_insert, Finset.mem_Icc] at hi2
    omega
  have hnotmem : m ∉ Finset.Icc (m + 1) (2 * m) := by simp
  have hmid :
      (-1 : ℚ) ^ (2 * m - m) * ((2 * m).choose m : ℚ) *
          ((m : ℚ) - (2 * m : ℕ) / 2) ^ (2 * r) = 0 := by
    have h0 : (m : ℚ) - ((2 * m : ℕ) : ℚ) / 2 = 0 := by push_cast; ring
    rw [h0, zero_pow (by omega : 2 * r ≠ 0), mul_zero]
  have hleft :
      ∑ i ∈ Finset.range m,
          (-1 : ℚ) ^ (2 * m - i) * ((2 * m).choose i : ℚ) *
            ((i : ℚ) - ((2 * m : ℕ) : ℚ) / 2) ^ (2 * r) =
        ∑ j ∈ Finset.Icc 1 m,
          (-1 : ℚ) ^ (m - j) * ((2 * m).choose (m - j) : ℚ) * (j : ℚ) ^ (2 * r) := by
    refine Finset.sum_bij (fun i _ ↦ m - i) (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun j hj ↦ ⟨m - j, by rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega),
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun i hi ↦ ?_)
    · rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr (by omega)
    · rw [Finset.mem_range] at ha hb; omega
    · rw [Finset.mem_range] at hi
      have hsign : (-1 : ℚ) ^ (2 * m - i) = (-1 : ℚ) ^ i := by
        have h1 : 2 * m - i = i + 2 * (m - i) := by omega
        rw [h1, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      have hbase :
          ((i : ℚ) - ((2 * m : ℕ) : ℚ) / 2) ^ (2 * r) = ((m - i : ℕ) : ℚ) ^ (2 * r) := by
        rw [Nat.cast_sub hi.le, pow_mul, pow_mul, show ((i : ℚ) - ((2 * m : ℕ) : ℚ) / 2) ^ 2 =
          ((m : ℚ) - (i : ℚ)) ^ 2 by push_cast; ring]
      rw [Nat.sub_sub_self hi.le, hsign, hbase]
  have hright :
      ∑ i ∈ Finset.Icc (m + 1) (2 * m),
          (-1 : ℚ) ^ (2 * m - i) * ((2 * m).choose i : ℚ) *
            ((i : ℚ) - ((2 * m : ℕ) : ℚ) / 2) ^ (2 * r) =
        ∑ j ∈ Finset.Icc 1 m,
          (-1 : ℚ) ^ (m - j) * ((2 * m).choose (m - j) : ℚ) * (j : ℚ) ^ (2 * r) := by
    refine Finset.sum_bij (fun i _ ↦ i - m) (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun j hj ↦ ⟨m + j, by rw [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
      (fun i hi ↦ ?_)
    · rw [Finset.mem_Icc] at hi ⊢; omega
    · rw [Finset.mem_Icc] at ha hb; omega
    · rw [Finset.mem_Icc] at hi
      have hpow : 2 * m - i = m - (i - m) := by omega
      have hch : (2 * m).choose i = (2 * m).choose (m - (i - m)) := by
        rw [← hpow, Nat.choose_symm (by omega)]
      have hbase : (i : ℚ) - ((2 * m : ℕ) : ℚ) / 2 = ((i - m : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hpow, ← hch, hbase]
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert hnotmem, hmid, zero_add, hleft, hright]
    at hsum0
  have hhalf :
      ∑ j ∈ Finset.Icc 1 m,
          (-1 : ℚ) ^ (m - j) * ((2 * m).choose (m - j) : ℚ) * (j : ℚ) ^ (2 * r) = 0 := by
    linarith
  have hmul := congrArg ((-1 : ℚ) ^ m * ·) hhalf
  rw [mul_zero, Finset.mul_sum] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
  have hsign : (-1 : ℚ) ^ m * (-1 : ℚ) ^ (m - j) = (-1 : ℚ) ^ j := by
    have hm_eq : m = j + (m - j) := by omega
    calc (-1 : ℚ) ^ m * (-1 : ℚ) ^ (m - j)
        = (-1 : ℚ) ^ (j + (m - j)) * (-1 : ℚ) ^ (m - j) := by rw [← hm_eq]
      _ = (-1 : ℚ) ^ j * ((-1 : ℚ) ^ (m - j) * (-1 : ℚ) ^ (m - j)) := by
          rw [pow_add, mul_assoc]
      _ = (-1 : ℚ) ^ j := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  calc (-1 : ℚ) ^ j * ((2 * m).choose (m - j) : ℚ) * (j : ℚ) ^ (2 * r)
      = ((-1 : ℚ) ^ m * (-1 : ℚ) ^ (m - j)) *
          ((2 * m).choose (m - j) : ℚ) * (j : ℚ) ^ (2 * r) := by rw [hsign]
    _ = (-1 : ℚ) ^ m * ((-1 : ℚ) ^ (m - j) * ((2 * m).choose (m - j) : ℚ) * (j : ℚ) ^ (2 * r)) := by
        ring

private lemma term_bernoulliLevel2_eq_sum_choose {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (stirlingSecondLevel 2 n m : ℚ) * (-1 : ℚ) ^ (n - m) * ((2 * m).factorial : ℚ) /
        (2 * m + 1 : ℚ) =
      (2 * (-1 : ℚ) ^ n / (2 * m + 1 : ℚ)) *
        ((∑ j ∈ Finset.Icc 1 m,
          (-1 : ℤ) ^ j * ((2 * m).choose (m - j) : ℤ) * (j : ℤ) ^ (2 * n) : ℤ) : ℚ) := by
  rw [stirlingSecondLevel_two_eq_sum_choose hm1 hmn]
  have hfac0 : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
  have hsign : (-1 : ℚ) ^ (n - m) * (-1 : ℚ) ^ (m - j) = (-1 : ℚ) ^ n * (-1 : ℚ) ^ j := by
    have h1 : (n - m) + (m - j) = n - j := by omega
    have h2 : n = (n - j) + j := by omega
    calc (-1 : ℚ) ^ (n - m) * (-1 : ℚ) ^ (m - j)
        = (-1 : ℚ) ^ (n - j) := by rw [← pow_add, h1]
      _ = (-1 : ℚ) ^ (n - j) * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : ℚ) ^ n * (-1 : ℚ) ^ j := by
          rw [← mul_assoc, ← pow_add, ← h2]
  field_simp [hfac0]
  calc (-1 : ℚ) ^ (m - j) * ((2 * m).choose (m - j) : ℚ) * (j : ℚ) ^ (2 * n) *
          (-1 : ℚ) ^ (n - m)
      = ((-1 : ℚ) ^ (n - m) * (-1 : ℚ) ^ (m - j)) * ((2 * m).choose (m - j) : ℚ) *
          (j : ℚ) ^ (2 * n) := by ring
    _ = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ j) * ((2 * m).choose (m - j) : ℚ) *
          (j : ℚ) ^ (2 * n) := by rw [hsign]
    _ = ((2 * m).choose (m - j) : ℚ) * (j : ℚ) ^ (2 * n) * (-1 : ℚ) ^ n * (-1 : ℚ) ^ j := by
        ring

private lemma zmod_pow_two_mul_eq_one_of_dvd {p m n j : ℕ} (hp : p.Prime) (hp_eq : p = 2 * m + 1)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) (hmn : m ∣ n) :
    (j : ZMod p) ^ (2 * n) = 1 := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have hj0 : (j : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hj1 (by omega)
  have hflt : (j : ZMod p) ^ (2 * m) = 1 := by
    rw [show 2 * m = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hj0
  obtain ⟨q, rfl⟩ := hmn
  rw [show 2 * (m * q) = (2 * m) * q by ring, pow_mul, hflt, one_pow]

/-- Von Staudt--Clausen theorem for Bernoulli numbers with level $2$: for every $n \ge 1$,
$\mathfrak{B}_{2n} + \sum_{p \text{ odd prime},\, (p - 1) \mid 2n} \frac{(-1)^{n - (p - 1)/2}}{p}
\in \mathbb{Z}$. -/
theorem bernoulliLevel2_vonStaudt_clausen {n : ℕ} (hn : 1 ≤ n) :
    bernoulliLevel2 (2 * n) +
        ∑ p ∈ (Finset.range (2 * n + 2)).filter (fun p ↦ p.Prime ∧ 2 < p ∧ p - 1 ∣ 2 * n),
          (-1 : ℚ) ^ (n - (p - 1) / 2) / (p : ℚ) ∈ Set.range Int.cast := by
  let S := (Finset.range (2 * n + 2)).filter (fun p ↦ p.Prime ∧ 2 < p ∧ p - 1 ∣ 2 * n)
  let M := (Finset.Icc 1 n).filter (fun m ↦ (2 * m + 1).Prime ∧ m ∣ n)
  have hsum_eq :
      ∑ p ∈ S, (-1 : ℚ) ^ (n - (p - 1) / 2) / (p : ℚ) =
        ∑ m ∈ M, (-1 : ℚ) ^ (n - m) / (2 * m + 1 : ℚ) := by
    refine Finset.sum_bij (fun p _ ↦ (p - 1) / 2) (fun p hp ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun m hm ↦ ⟨2 * m + 1, ?_, by omega⟩) (fun p hp ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨_, hp_prime, hp2, hpk⟩ := hp
      have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
      obtain ⟨m, rfl⟩ := hp_odd
      have hm_eq : (2 * m + 1 - 1) / 2 = m := by omega
      have hmn : m ∣ n := by
        have : 2 * m ∣ 2 * n := by simpa [show 2 * m + 1 - 1 = 2 * m by omega] using hpk
        exact Nat.dvd_of_mul_dvd_mul_left (by decide) this
      have hm_le : m ≤ n := Nat.le_of_dvd hn hmn
      simp only [M, Finset.mem_filter, Finset.mem_Icc, hm_eq]
      refine ⟨⟨by omega, hm_le⟩, hp_prime, hmn⟩
    · simp only [S, Finset.mem_filter, Finset.mem_range] at ha hb
      have ha_odd : Odd a := ha.2.1.odd_of_ne_two (by omega)
      have hb_odd : Odd b := hb.2.1.odd_of_ne_two (by omega)
      obtain ⟨ma, rfl⟩ := ha_odd
      obtain ⟨mb, rfl⟩ := hb_odd
      omega
    · simp only [M, Finset.mem_filter, Finset.mem_Icc] at hm
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, hm.2.1, by omega, ?_⟩
      rw [show 2 * m + 1 - 1 = 2 * m by omega]
      exact Nat.mul_dvd_mul_left 2 hm.2.2
    · simp only [S, Finset.mem_filter, Finset.mem_range] at hp
      have hp_odd : Odd p := hp.2.1.odd_of_ne_two (by omega)
      obtain ⟨m, rfl⟩ := hp_odd
      have hm_eq : (2 * m + 1 - 1) / 2 = m := by omega
      rw [hm_eq]
      push_cast
      rfl
  have hsum_ite :
      ∑ m ∈ M, (-1 : ℚ) ^ (n - m) / (2 * m + 1 : ℚ) =
        ∑ m ∈ Finset.Icc 1 n,
          if (2 * m + 1).Prime ∧ m ∣ n then (-1 : ℚ) ^ (n - m) / (2 * m + 1 : ℚ) else 0 := by
    rw [Finset.sum_filter]
  rw [bernoulliLevel2_two_mul_eq_sum_Icc hn, hsum_eq, hsum_ite, ← Finset.sum_add_distrib]
  change (∑ m ∈ Finset.Icc 1 n, _) ∈ (Int.castRingHom ℚ).range
  refine Subring.sum_mem (Int.castRingHom ℚ).range fun m hm ↦ ?_
  rw [RingHom.mem_range]
  simp only [Int.coe_castRingHom]
  obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
  by_cases hp : (2 * m + 1).Prime
  · let p := 2 * m + 1
    have hfp : Fact p.Prime := ⟨hp⟩
    let Sm : ℤ := ∑ j ∈ Finset.Icc 1 m,
      (-1 : ℤ) ^ j * ((2 * m).choose (m - j) : ℤ) * (j : ℤ) ^ (2 * n)
    have hT := term_bernoulliLevel2_eq_sum_choose hm1 hmn
    by_cases hdvd : m ∣ n
    · rw [ite_eq_left ⟨hp, hdvd⟩, hT]
      change ∃ x : ℤ, (x : ℚ) = 2 * (-1 : ℚ) ^ n / (2 * (m : ℚ) + 1) * (Sm : ℚ) +
          (-1 : ℚ) ^ (n - m) / (2 * (m : ℚ) + 1)
      have hSm_zmod : (Sm : ZMod p) = -(((2 * m - 1).choose m : ℕ) : ZMod p) := by
        have hsum_zmod : (Sm : ZMod p) =
            ∑ j ∈ Finset.Icc 1 m, (-1 : ZMod p) ^ j * (((2 * m).choose (m - j) : ℕ) : ZMod p) := by
          simp only [Sm, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
            Int.cast_natCast]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
          rw [zmod_pow_two_mul_eq_one_of_dvd hp rfl hj1 hjm hdvd, mul_one]
        rw [hsum_zmod]
        have hZ := congrArg (Int.cast (R := ZMod p)) (sum_neg_one_pow_choose_sub_eq hm1)
        simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Int.cast_natCast] using hZ
      have hp_dvd : (p : ℤ) ∣ 2 * Sm + (-1 : ℤ) ^ m := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hSm_zmod, choose_two_mul_sub_one_zmod hm1 hp]
        have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
        have hp_eq : (p : ZMod p) = 2 * (m : ZMod p) + 1 := by push_cast [p]; rfl
        have h2m1 : 2 * (m : ZMod p) + 1 = 0 := hp_eq.symm.trans hp0
        calc 2 * -((-1 : ZMod p) ^ m * ((m : ZMod p) + 1)) + (-1 : ZMod p) ^ m
            = (-1 : ZMod p) ^ m * -(2 * (m : ZMod p) + 1) := by ring
          _ = 0 := by rw [h2m1, neg_zero, mul_zero]
      obtain ⟨k, hk⟩ := hp_dvd
      have hsign : (-1 : ℚ) ^ (n - m) = (-1 : ℚ) ^ n * (-1 : ℚ) ^ m := by
        have hnm : n = (n - m) + m := by omega
        conv_rhs => rw [hnm, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
          one_pow, mul_one]
      have hp_ne : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
      have hkQ : (2 * (Sm : ℚ) + (-1 : ℚ) ^ m) = (2 * (m : ℚ) + 1) * (k : ℚ) := by
        have := congrArg (Int.cast (R := ℚ)) hk
        push_cast [p] at this
        exact this
      refine ⟨(-1 : ℤ) ^ n * k, ?_⟩
      rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      calc (-1 : ℚ) ^ n * (k : ℚ)
          = (-1 : ℚ) ^ n * ((2 * (Sm : ℚ) + (-1 : ℚ) ^ m) / (2 * (m : ℚ) + 1)) := by
              rw [hkQ, mul_div_cancel_left₀ _ hp_ne]
        _ = 2 * (-1 : ℚ) ^ n / (2 * (m : ℚ) + 1) * (Sm : ℚ) +
              (-1 : ℚ) ^ n * (-1 : ℚ) ^ m / (2 * (m : ℚ) + 1) := by ring
        _ = 2 * (-1 : ℚ) ^ n / (2 * (m : ℚ) + 1) * (Sm : ℚ) +
              (-1 : ℚ) ^ (n - m) / (2 * (m : ℚ) + 1) := by rw [hsign]
    · rw [ite_eq_right (fun ⟨_, h⟩ ↦ hdvd h), add_zero, hT]
      change ∃ x : ℤ, (x : ℚ) = 2 * (-1 : ℚ) ^ n / (2 * (m : ℚ) + 1) * (Sm : ℚ)
      let r := n % m
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun hr0 ↦ hdvd (Nat.dvd_of_mod_eq_zero hr0))
      have hrm : r < m := Nat.mod_lt n (by omega)
      have hSm_zmod : (Sm : ZMod p) = 0 := by
        have hsum_zmod : (Sm : ZMod p) =
            ∑ j ∈ Finset.Icc 1 m,
              (-1 : ZMod p) ^ j * (((2 * m).choose (m - j) : ℕ) : ZMod p) *
                (j : ZMod p) ^ (2 * r) := by
          simp only [Sm, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
            Int.cast_natCast]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
          have hj0 : (j : ZMod p) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff]
            exact Nat.not_dvd_of_pos_of_lt hj1 (by omega)
          have hflt : (j : ZMod p) ^ (2 * m) = 1 := by
            rw [show 2 * m = p - 1 by omega]
            exact ZMod.pow_card_sub_one_eq_one hj0
          have hdiv_mod : 2 * n = (2 * m) * (n / m) + 2 * r := by
            calc 2 * n = 2 * (m * (n / m) + r) := by rw [Nat.div_add_mod n m]
              _ = (2 * m) * (n / m) + 2 * r := by ring
          rw [hdiv_mod, pow_add, pow_mul, hflt, one_pow, one_mul]
        rw [hsum_zmod]
        have hZ := congrArg (Int.cast (R := ZMod p)) (sum_choose_mul_pow_eq_zero_of_lt hr1 hrm)
        simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Int.cast_natCast] using hZ
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd Sm p).mp hSm_zmod
      have hp_ne : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
      have hkQ : (Sm : ℚ) = (2 * (m : ℚ) + 1) * (k : ℚ) := by
        have := congrArg (Int.cast (R := ℚ)) hk
        push_cast [p] at this
        exact this
      refine ⟨2 * (-1 : ℤ) ^ n * k, ?_⟩
      symm
      rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_neg, Int.cast_one,
        hkQ]
      field_simp [hp_ne]
  · rw [ite_eq_right (fun ⟨h, _⟩ ↦ hp h), add_zero]
    obtain ⟨k, hk⟩ := odd_not_prime_dvd_factorial hm1 hp
    refine ⟨(stirlingSecondLevel 2 n m : ℤ) * (-1 : ℤ) ^ (n - m) * (k : ℤ), ?_⟩
    have hkQ : ((2 * m).factorial : ℚ) = (2 * (m : ℚ) + 1) * (k : ℚ) := by
      have := congrArg (Nat.cast (R := ℚ)) hk
      push_cast at this
      exact this
    have hp_ne : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    rw [hkQ]
    field_simp [hp_ne]

/-- Explicit Section 8 example at $n = 8$ ($2n = 16$):
$(\mathfrak{B}_{16} \bmod 1) - \frac{1}{3} + \frac{1}{5} + \frac{1}{17} = 0$, matching the
odd-prime set $\{3, 5, 17\}$ in `bernoulliLevel2_vonStaudt_clausen`. -/
theorem bernoulliLevel2_sixteen_example :
    Int.fract (bernoulliLevel2 16) - 1 / 3 + 1 / 5 + 1 / 17 = 0 ∧
      (Finset.range (2 * 8 + 2)).filter (fun p ↦ p.Prime ∧ 2 < p ∧ p - 1 ∣ 2 * 8) =
        {3, 5, 17} := by
  refine ⟨?_, by decide⟩
  rw [fract_bernoulliLevel2_sixteen]
  norm_num

/-- Explicit Section 8 example at $n = 9$ ($2n = 18$):
$(\mathfrak{B}_{18} \bmod 1) + \frac{1}{3} + \frac{1}{7} + \frac{1}{19} = 1$, matching the
odd-prime set $\{3, 7, 19\}$ in `bernoulliLevel2_vonStaudt_clausen`. -/
theorem bernoulliLevel2_eighteen_example :
    Int.fract (bernoulliLevel2 18) + 1 / 3 + 1 / 7 + 1 / 19 = 1 ∧
      (Finset.range (2 * 9 + 2)).filter (fun p ↦ p.Prime ∧ 2 < p ∧ p - 1 ∣ 2 * 9) =
        {3, 7, 19} := by
  refine ⟨?_, by decide⟩
  rw [fract_bernoulliLevel2_eighteen]
  norm_num

/-! ### Exact denominator theorem and comparison with cosecant numbers -/

private lemma den_neg_one_pow_div_nat {e p : ℕ} (hp : 0 < p) :
    ((-1 : ℚ) ^ e / (p : ℚ)).den = p := by
  have hfrac : (-1 : ℚ) ^ e / (p : ℚ) = (((-1 : ℤ) ^ e : ℤ) : ℚ) / (((p : ℕ) : ℤ) : ℚ) := by
    push_cast; rfl
  rw [hfrac, ← Int.natCast_inj]
  refine Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr hp) ?_
  simp

/-- Exact denominator formula for Bernoulli numbers with level $2$: for every $n \ge 1$,
$\mathrm{den}(\mathfrak{B}_{2n}) = \prod_{p \text{ odd prime},\, (p - 1) \mid 2n} p$. -/
theorem den_bernoulliLevel2_two_mul_eq_prod_primes {n : ℕ} (hn : 1 ≤ n) :
    (bernoulliLevel2 (2 * n)).den =
      ∏ p ∈ (Finset.range (2 * n + 2)).filter (fun p ↦ p.Prime ∧ 2 < p ∧ p - 1 ∣ 2 * n), p := by
  let S := (Finset.range (2 * n + 2)).filter (fun p ↦ p.Prime ∧ 2 < p ∧ p - 1 ∣ 2 * n)
  let f : ℕ → ℚ := fun p ↦ (-1 : ℚ) ^ (n - (p - 1) / 2) / (p : ℚ)
  obtain ⟨z, hz⟩ := bernoulliLevel2_vonStaudt_clausen hn
  have hB : bernoulliLevel2 (2 * n) = (z : ℚ) - ∑ p ∈ S, f p := eq_sub_of_add_eq hz.symm
  have hdvd_prod : (bernoulliLevel2 (2 * n)).den ∣ ∏ p ∈ S, p := by
    have hden := Finset.Rat.den_sum_dvd_prod_den S f
    rw [hB, Rat.intCast_sub_den]
    refine hden.trans (dvd_of_eq (Finset.prod_congr rfl fun p hp ↦ ?_))
    exact den_neg_one_pow_div_nat (Finset.mem_filter.mp hp).2.1.pos
  have hprime_dvd : ∀ p ∈ S, p ∣ (bernoulliLevel2 (2 * n)).den := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2.1
    let R : ℚ := (z : ℚ) - ∑ q ∈ S.erase p, f q
    have hR_den : R.den ∣ ∏ q ∈ S.erase p, q := by
      have hden := Finset.Rat.den_sum_dvd_prod_den (S.erase p) f
      rw [show R = (z : ℚ) - ∑ q ∈ S.erase p, f q by rfl, Rat.intCast_sub_den]
      refine hden.trans (dvd_of_eq (Finset.prod_congr rfl fun q hq ↦ ?_))
      exact den_neg_one_pow_div_nat (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.1.pos
    have hp_ndvd_prod : ¬ p ∣ ∏ q ∈ S.erase p, q := by
      intro hdvd
      obtain ⟨q, hq, hqp⟩ := hp_prime.prime.exists_mem_finset_dvd hdvd
      have hq_mem := Finset.mem_of_mem_erase hq
      have hq_prime : q.Prime := (Finset.mem_filter.mp hq_mem).2.1
      have heq := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hqp
      exact (Finset.mem_erase.mp hq).1 heq.symm
    have hp_ndvd_R : ¬ p ∣ R.den := fun h ↦ hp_ndvd_prod (h.trans hR_den)
    have hdiff : R - bernoulliLevel2 (2 * n) = f p := by
      rw [hB, ← Finset.add_sum_erase S f hp]
      dsimp only [R]
      ring
    have hp_dvd_mul : p ∣ R.den * (bernoulliLevel2 (2 * n)).den := by
      have hsub := Rat.sub_den_dvd R (bernoulliLevel2 (2 * n))
      rwa [hdiff, den_neg_one_pow_div_nat hp_prime.pos] at hsub
    exact (hp_prime.dvd_mul.mp hp_dvd_mul).resolve_left hp_ndvd_R
  have hprod_dvd : ∏ p ∈ S, p ∣ (bernoulliLevel2 (2 * n)).den := by
    classical
    have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        (∀ p ∈ T, p ∣ (bernoulliLevel2 (2 * n)).den) →
        ∏ p ∈ T, p ∣ (bernoulliLevel2 (2 * n)).den := by
      intro T hTp hTd
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.prod_insert ha]
        have haP : a.Prime := hTp a (Finset.mem_insert_self a T)
        have hcop : Nat.Coprime a (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
          (Nat.coprime_primes haP (hTp q (Finset.mem_insert_of_mem hq))).mpr
            (fun h ↦ ha (h ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd (hTd a (Finset.mem_insert_self a T))
          (ih (fun q hq ↦ hTp q (Finset.mem_insert_of_mem hq))
            (fun q hq ↦ hTd q (Finset.mem_insert_of_mem hq)))
    exact hgen S (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) hprime_dvd
  exact Nat.dvd_antisymm hdvd_prod hprod_dvd

/-- The denominator of every even-indexed Bernoulli number with level $2$ is squarefree. -/
theorem squarefree_den_bernoulliLevel2_two_mul (n : ℕ) :
    Squarefree (bernoulliLevel2 (2 * n)).den := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [den_bernoulliLevel2_two_mul_eq_prod_primes hn]
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hsq
    let S := (Finset.range (2 * n + 2)).filter (fun q ↦ q.Prime ∧ 2 < q ∧ q - 1 ∣ 2 * n)
    have hp_dvd : p ∣ ∏ q ∈ S, q := (dvd_mul_left p p).trans hsq
    obtain ⟨q, hq, hqp⟩ := hp.prime.exists_mem_finset_dvd hp_dvd
    have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2.1
    obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hqp
    have hrest : p ∣ ∏ r ∈ S.erase p, r := by
      rw [← Finset.mul_prod_erase S (fun q ↦ q) hq] at hsq
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hsq
    obtain ⟨r, hr, hrp⟩ := hp.prime.exists_mem_finset_dvd hrest
    have hr_prime : r.Prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2.1
    exact (Finset.mem_erase.mp hr).1 ((Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hrp).symm

/-- The $n$-th cosecant number (Section 8, line 775 with the $B_{2n}$ correction):
$1$ for $n = 0$ and $-2(2^{2n - 1} - 1) B_{2n}$ for $n \ge 1$. -/
def cosecantNumber (n : ℕ) : ℚ :=
  if n = 0 then 1 else -2 * ((2 : ℚ) ^ (2 * n - 1) - 1) * _root_.bernoulli (2 * n)

/-- Unfolding identity for `cosecantNumber`. -/
theorem cosecantNumber_def (n : ℕ) :
    cosecantNumber n =
      if n = 0 then 1 else -2 * ((2 : ℚ) ^ (2 * n - 1) - 1) * _root_.bernoulli (2 * n) :=
  rfl

/-- Zeroth cosecant number: `cosecantNumber 0 = 1`. -/
@[simp]
theorem cosecantNumber_zero : cosecantNumber 0 = 1 := by
  simp [cosecantNumber_def]

/-- Explicit formula for `cosecantNumber n` when $n \ge 1$. -/
theorem cosecantNumber_eq_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    cosecantNumber n = -2 * ((2 : ℚ) ^ (2 * n - 1) - 1) * _root_.bernoulli (2 * n) := by
  rw [cosecantNumber_def, ite_eq_right (by omega)]

/-- Denominator coincidence between cosecant numbers and Bernoulli numbers with level $2$:
for $n \ge 1$, $\mathrm{den}(\mathrm{cosecantNumber}(n)) = \mathrm{den}(\mathfrak{B}_{2n})$. -/
theorem den_cosecantNumber_eq_den_bernoulliLevel2 {n : ℕ} (hn : 1 ≤ n) :
    (cosecantNumber n).den = (bernoulliLevel2 (2 * n)).den := by
  let S_all := (Finset.range (2 * n + 2)).filter (fun p ↦ p.Prime ∧ p - 1 ∣ 2 * n)
  let S := (Finset.range (2 * n + 2)).filter (fun p ↦ p.Prime ∧ 2 < p ∧ p - 1 ∣ 2 * n)
  have hS_split : S_all = insert 2 S := by
    ext p
    simp only [S_all, S, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases eq_or_lt_of_le h2.two_le with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, h2, hgt, h3⟩
    · rintro (rfl | ⟨h1, h2, _, h3⟩)
      · exact ⟨by omega, Nat.prime_two, one_dvd _⟩
      · exact ⟨h1, h2, h3⟩
  have h2not : (2 : ℕ) ∉ S := by
    simp [S]
  have hB_den : (_root_.bernoulli (2 * n)).den = 2 * ∏ p ∈ S, p := by
    rw [Bernoulli.den_bernoulli_two_mul_eq_prod_primes hn]
    change ∏ p ∈ S_all, p = 2 * ∏ p ∈ S, p
    rw [hS_split, Finset.prod_insert h2not]
  let D : ℕ := ∏ p ∈ S, p
  have hDpos : 0 < D := Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.1.pos
  set B := _root_.bernoulli (2 * n)
  let M : ℤ := (2 : ℤ) ^ (2 * n - 1) - 1
  have hcsc_frac : cosecantNumber n = ((-M * B.num : ℤ) : ℚ) / (D : ℚ) := by
    rw [cosecantNumber_eq_of_one_le hn]
    have hB_eq : B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
    have hB_den' : (B.den : ℚ) = 2 * (D : ℚ) := by exact_mod_cast hB_den
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
    have hM_eq : (M : ℚ) = (2 : ℚ) ^ (2 * n - 1) - 1 := by push_cast [M]; rfl
    change -2 * ((2 : ℚ) ^ (2 * n - 1) - 1) * B = ((-M * B.num : ℤ) : ℚ) / (D : ℚ)
    conv_lhs => rw [hB_eq, hB_den']
    rw [Int.cast_mul, Int.cast_neg, hM_eq]
    field_simp [hD0]
  have hcop : Nat.Coprime (-M * B.num).natAbs (D : ℤ).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_neg]
    refine Nat.Coprime.prod_right fun p hp ↦ ?_
    obtain ⟨_, hp_prime, hp2, hpk⟩ := Finset.mem_filter.mp hp
    rw [Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]
    intro hdvd
    rcases hp_prime.dvd_mul.mp hdvd with hpM | hpB
    · have hpM_Z : (p : ℤ) ∣ M := Int.natCast_dvd.mpr hpM
      have h0 : ((2 * M : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (dvd_mul_of_dvd_right hpM_Z 2)
      have h2M : 2 * M = (2 : ℤ) ^ (2 * n) - 2 := by
        have hexp : 2 * n = (2 * n - 1) + 1 := by omega
        calc 2 * M = 2 * (2 : ℤ) ^ (2 * n - 1) - 2 := by dsimp only [M]; ring
          _ = (2 : ℤ) ^ ((2 * n - 1) + 1) - 2 := by rw [pow_succ']
          _ = (2 : ℤ) ^ (2 * n) - 2 := by rw [← hexp]
      have hfp : Fact p.Prime := ⟨hp_prime⟩
      have h2ne : (2 : ZMod p) ≠ 0 := by
        change ((2 : ℕ) : ZMod p) ≠ 0
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_two hp2
      have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
      obtain ⟨q, hq⟩ := hpk
      have h2pow : (2 : ZMod p) ^ (2 * n) = 1 := by
        rw [hq, pow_mul, hflt, one_pow]
      rw [h2M] at h0
      push_cast at h0
      rw [h2pow] at h0
      have h10 : (-1 : ZMod p) = 0 := by
        calc (-1 : ZMod p) = 1 - 2 := by ring
          _ = 0 := h0
      have hone0 : (1 : ZMod p) = 0 := by simpa using neg_eq_zero.mp h10
      exact absurd hone0 one_ne_zero
    · have hpD : p ∣ D := Finset.dvd_prod_of_mem id hp
      have hpBden : p ∣ B.den := hpD.trans (hB_den ▸ dvd_mul_left D 2)
      exact Nat.not_coprime_of_dvd_of_dvd hp_prime.one_lt hpB hpBden B.reduced
  have hden_csc : (cosecantNumber n).den = D := by
    rw [hcsc_frac, ← Int.natCast_inj]
    exact Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr hDpos) hcop
  rw [hden_csc, den_bernoulliLevel2_two_mul_eq_prod_primes hn]

/-- Counterexample witnessing the Section 8 (line 775) source typo $-2(2^{2n-1}-1)B_{2^n}$ at
$n = 3$: substituting $B_{2^3} = B_8 = -1/30$ gives denominator $15 \ne 21$. -/
theorem den_cosecantTypo_three_ne_den_bernoulliLevel2 :
    (-2 * ((2 : ℚ) ^ (2 * 3 - 1) - 1) * _root_.bernoulli (2 ^ 3)).den ≠
      (bernoulliLevel2 (2 * 3)).den := by
  have hB5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have hB7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have hB6 : bernoulli' 6 = 1 / 42 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, hB5, Nat.choose]
  have hB8' : bernoulli' 8 = -1 / 30 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, hB5, hB6, hB7, Nat.choose]
  have hB8 : _root_.bernoulli 8 = -1 / 30 := by
    rw [_root_.bernoulli_eq_bernoulli'_of_ne_one (by decide), hB8']
  have hlhs : (-2 * ((2 : ℚ) ^ (2 * 3 - 1) - 1) * _root_.bernoulli (2 ^ 3)).den = 15 := by
    rw [show (2 ^ 3 : ℕ) = 8 by decide, hB8]
    norm_num
  have hrhs : (bernoulliLevel2 (2 * 3)).den = 21 := by
    rw [show 2 * 3 = 6 by rfl, bernoulliLevel2_six]
    norm_num
  omega

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness demonstrating concrete values and congruences of
`polyBernoulliLevel2Neg`, `bernoulliLevel2`, `cosecantNumber`, and the Section 8
von Staudt--Clausen theorem and denominator comparison. -/
theorem exists_congruencesAndVonStaudt_witness :
    Nontrivial (ZMod 7) ∧
      (polyBernoulliLevel2Neg 2 (2 * 3) : ZMod 6) = 0 ∧
      (polyBernoulliLevel2Neg 2 (2 * 3) : ZMod 5) = 3 ∧
      (polyBernoulliLevel2Neg 2 (2 * 3) : ZMod 7) = 0 ∧
      bernoulliLevel2 6 = 1670 / 21 ∧
      Int.fract (bernoulliLevel2 6) = 11 / 21 ∧
      (cosecantNumber 3).den = (bernoulliLevel2 6).den ∧
      (cosecantNumber 3).den = 21 := by
  refine ⟨ZMod.nontrivial_iff.mpr (by decide),
    polyBernoulliLevel2Neg_two_mul_zmod_six (by decide) (by decide), ?_, ?_,
    bernoulliLevel2_six, fract_bernoulliLevel2_six,
    den_cosecantNumber_eq_den_bernoulliLevel2 (by decide), ?_⟩
  · rw [polyBernoulliLevel2Neg_mod_five_table (by decide) (by decide)]
    decide
  · rw [polyBernoulliLevel2Neg_mod_seven_table (by decide) (by decide)]
    decide
  · rw [den_cosecantNumber_eq_den_bernoulliLevel2 (by decide), show 2 * 3 = 6 by rfl,
      bernoulliLevel2_six]
    norm_num

end Papers.arxiv_2104_09726
