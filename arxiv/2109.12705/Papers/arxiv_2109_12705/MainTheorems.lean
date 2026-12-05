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

public import Papers.arxiv_2109_12705.BoyadzhievIdentities
public import Papers.arxiv_2109_12705.GeneratingFunctions
public import Papers.arxiv_2109_12705.ParityGeneratingFunctions

/-!
# Main Theorems and Worpitzky Reformulation of `arXiv:2109.12705`

This module combines the parity-splitting reductions from
`Papers.arxiv_2109_12705.BoyadzhievIdentities`, the generating-function proof of Theorem 2
from `Papers.arxiv_2109_12705.GeneratingFunctions`, and the parity harmonic generating
functions from `Papers.arxiv_2109_12705.ParityGeneratingFunctions` to establish Theorems 1 and 2
and Remark 2 (with the missing `k = 0` term restored) of Jacob Sprittulla's paper
(*The ordered Bell numbers as weighted sums of odd or even Stirling numbers of the second kind*,
`arXiv:2109.12705`).

## Main declarations

- `Papers.arxiv_2109_12705.theorem_Hn`: Theorem 2 (``, ``),
  evaluating $H(n) = 1$ at $n = 1$ and $H(n) = 2 B(n - 1)$ for $n \ge 2$.
- `Papers.arxiv_2109_12705.evenHarmonicStirlingSum_eq_orderedBell`,
  `Papers.arxiv_2109_12705.oddHarmonicStirlingSum_eq_orderedBell`,
  `Papers.arxiv_2109_12705.eq_sum5`,
  `Papers.arxiv_2109_12705.orderedBell_eq_sum_even_succ`,
  `Papers.arxiv_2109_12705.orderedBell_eq_sum_odd_succ`: Eq. `\eqref{eq:sum5}` and explicit-sum
  forms of `\eqref{eq:sumk1}`.
- `Papers.arxiv_2109_12705.theorem_4ways`, `Papers.arxiv_2109_12705.theorem_4ways_int`:
  Theorem 1 (``), giving all four even/odd weighted Stirling representations of
  `Nat.orderedBell n` for $n \ge 1$.
- `Papers.arxiv_2109_12705.sum_worpitzkyNumber_even`,
  `Papers.arxiv_2109_12705.sum_worpitzkyNumber_odd`,
  `Papers.arxiv_2109_12705.sum_worpitzkyNumber_even_Icc_one`: repaired Remark 2 identities for
  `worpitzkyNumber`.
- `Papers.arxiv_2109_12705.exists_mainTheorems_witness`: non-vacuity and concrete evaluation
  witness covering Theorems 1–2 and Remarks 1–2.

## Source correspondence

Source file: `main.tex` (`arXiv:2109.12705`):

- `` (`main.tex:85-98`), `` (`main.tex:89-92`), and
  `` (`main.tex:93-95`): `theorem_4ways`, `theorem_4ways_int`,
  `orderedBell_eq_sum_even_succ`, `orderedBell_eq_sum_odd_succ`.
- `` and `` (`main.tex:137-148`): `theorem_Hn`.
- `` (`main.tex:150-157`): `evenHarmonicStirlingSum_eq_orderedBell`,
  `oddHarmonicStirlingSum_eq_orderedBell`, `eq_sum5`.
- Remark 2 (`main.tex:201-209`): `sum_worpitzkyNumber_even`, `sum_worpitzkyNumber_odd`,
  `sum_worpitzkyNumber_even_Icc_one`.

## Formalization Notes

In Remark 2 (`main.tex:204`), the even Worpitzky sum is printed starting at $k = 1$ instead of
$k = 0$, omitting $W(n, 0) = 1$; `sum_worpitzkyNumber_even` proves the corrected identity starting
at $k = 0$, while `sum_worpitzkyNumber_even_Icc_one` and `Papers/arxiv_2109_12705/Errata.lean`
verify the exact $-1$ deficit when starting at $k = 1$.
-/

public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2109_12705

/-! ### Harmonic Stirling sums and shifted ordered Bell formulas -/

section TheoremTwoAndSumFive

/-- Evaluation of the harmonic Stirling sum: for $n \ge 1$,
$H(n) = 1$ if $n = 1$ and $H(n) = 2 B(n - 1)$ if $n \ge 2$. -/
theorem theorem_Hn {n : ℕ} (hn : 1 ≤ n) :
    harmonicStirlingSum n = if n = 1 then 1 else 2 * Nat.orderedBell (n - 1) := by
  rw [harmonicStirlingSum_eq n]
  have hn0 : n ≠ 0 := by omega
  simp [hn0]

/-- Even-index harmonic Stirling sum formula:
$H_e(n) = B(n - 1)$ for all $n \ge 2$. -/
theorem evenHarmonicStirlingSum_eq_orderedBell {n : ℕ} (hn : 2 ≤ n) :
    evenHarmonicStirlingSum n = Nat.orderedBell (n - 1) :=
  evenHarmonicStirlingSum_eq_of_harmonic_eq hn (harmonicStirlingSum_eq_two_mul_orderedBell hn)

/-- Odd-index harmonic Stirling sum formula:
$H_o(n) = B(n - 1)$ for all $n \ge 1$. -/
theorem oddHarmonicStirlingSum_eq_orderedBell {n : ℕ} (hn : 1 ≤ n) :
    oddHarmonicStirlingSum n = Nat.orderedBell (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [oddHarmonicStirlingSum_one, Nat.orderedBell_zero]
  · exact oddHarmonicStirlingSum_eq_of_harmonic_eq hn2
      (harmonicStirlingSum_eq_two_mul_orderedBell hn2)

/-- Combined parity identity for harmonic Stirling sums: for all $n \ge 2$,
$H_e(n) = H_o(n) = B(n - 1)$. -/
theorem eq_sum5 {n : ℕ} (hn : 2 ≤ n) :
    evenHarmonicStirlingSum n = oddHarmonicStirlingSum n ∧
      oddHarmonicStirlingSum n = Nat.orderedBell (n - 1) :=
  ⟨evenHarmonicStirlingSum_eq_oddHarmonicStirlingSum hn,
    oddHarmonicStirlingSum_eq_orderedBell (by omega)⟩

/-- Shifted even-index weighted Stirling formula for ordered Bell numbers: for $n \ge 1$,
$B(n) = \sum_{k=1}^{\lfloor (n + 1) / 2 \rfloor} (2k - 1)!\, S(n + 1, 2k)$. -/
theorem orderedBell_eq_sum_even_succ {n : ℕ} (hn : 1 ≤ n) :
    Nat.orderedBell n =
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (2 * k - 1).factorial * (n + 1).stirlingSecond (2 * k) := by
  have h := evenHarmonicStirlingSum_eq_orderedBell (n := n + 1) (by omega)
  rw [Nat.add_sub_cancel, evenHarmonicStirlingSum_def] at h
  exact h.symm

/-- Shifted odd-index weighted Stirling formula for ordered Bell numbers:
for all $n \in \mathbb{N}$,
$B(n) = \sum_{k=0}^{\lfloor (n + 1) / 2 \rfloor} (2k)!\, S(n + 1, 2k + 1)$. -/
theorem orderedBell_eq_sum_odd_succ (n : ℕ) :
    Nat.orderedBell n =
      ∑ k ∈ Finset.range ((n + 1) / 2 + 1),
        (2 * k).factorial * (n + 1).stirlingSecond (2 * k + 1) := by
  have h := oddHarmonicStirlingSum_eq_orderedBell (n := n + 1) (by omega)
  rw [Nat.add_sub_cancel, oddHarmonicStirlingSum_def] at h
  exact h.symm

end TheoremTwoAndSumFive

/-! ### Four weighted parity Stirling representations of `B(n)` -/

section TheoremOne

/-- For all $n \ge 1$, the ordered Bell number $B(n)$ admits four even/odd weighted
Stirling-number representations using $S(n, \cdot)$ and $S(n + 1, \cdot)$. -/
theorem theorem_4ways {n : ℕ} (hn : 1 ≤ n) :
    (Nat.orderedBell n : ℤ) =
      (-1 : ℤ) ^ (n + 1) +
        2 * ∑ k ∈ Finset.range (n / 2 + 1),
          ((2 * k).factorial * n.stirlingSecond (2 * k) : ℤ) ∧
    (Nat.orderedBell n : ℤ) =
      (-1 : ℤ) ^ n +
        2 * ∑ k ∈ Finset.range (n / 2 + 1),
          ((2 * k + 1).factorial * n.stirlingSecond (2 * k + 1) : ℤ) ∧
    Nat.orderedBell n =
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (2 * k - 1).factorial * (n + 1).stirlingSecond (2 * k) ∧
    Nat.orderedBell n =
      ∑ k ∈ Finset.range ((n + 1) / 2 + 1),
        (2 * k).factorial * (n + 1).stirlingSecond (2 * k + 1) :=
  ⟨orderedBell_eq_evenBellStirlingSum n,
    orderedBell_eq_oddBellStirlingSum n,
    orderedBell_eq_sum_even_succ hn,
    orderedBell_eq_sum_odd_succ n⟩

/-- Integer-cast variant giving all four even/odd weighted Stirling representations of $B(n)$
in `ℤ` for $n \ge 1$. -/
theorem theorem_4ways_int {n : ℕ} (hn : 1 ≤ n) :
    (Nat.orderedBell n : ℤ) =
      (-1 : ℤ) ^ (n + 1) +
        2 * ∑ k ∈ Finset.range (n / 2 + 1),
          ((2 * k).factorial * n.stirlingSecond (2 * k) : ℤ) ∧
    (Nat.orderedBell n : ℤ) =
      (-1 : ℤ) ^ n +
        2 * ∑ k ∈ Finset.range (n / 2 + 1),
          ((2 * k + 1).factorial * n.stirlingSecond (2 * k + 1) : ℤ) ∧
    (Nat.orderedBell n : ℤ) =
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        ((2 * k - 1).factorial * (n + 1).stirlingSecond (2 * k) : ℤ) ∧
    (Nat.orderedBell n : ℤ) =
      ∑ k ∈ Finset.range ((n + 1) / 2 + 1),
        ((2 * k).factorial * (n + 1).stirlingSecond (2 * k + 1) : ℤ) := by
  obtain ⟨h1, h2, h3, h4⟩ := theorem_4ways hn
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h3, Nat.cast_sum]
    simp only [Nat.cast_mul]
  · rw [h4, Nat.cast_sum]
    simp only [Nat.cast_mul]

end TheoremOne

/-! ### Worpitzky number parity sums -/

section RemarkTwo

/-- Even-index Worpitzky sum starting at $k = 0$:
$\sum_{k=0}^{\lfloor n/2 \rfloor} W(n, 2k) = B(n)$ for all $n \in \mathbb{N}$. -/
theorem sum_worpitzkyNumber_even (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1), worpitzkyNumber n (2 * k) = Nat.orderedBell n := by
  have h := orderedBell_eq_sum_odd_succ n
  rw [h]
  simp only [worpitzkyNumber_def]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m) / 2 + 1 = m + 1 := by omega
    have h2 : (m + m + 1) / 2 + 1 = m + 1 := by omega
    rw [h1, h2]
  · have h1 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
    have h2 : (2 * m + 1 + 1) / 2 + 1 = m + 1 + 1 := by omega
    rw [h1, h2]
    conv_rhs => rw [Finset.sum_range_succ]
    have htop : (2 * (m + 1)).factorial * (2 * m + 1 + 1).stirlingSecond (2 * (m + 1) + 1) =
        0 := by
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : 2 * m + 1 + 1 < 2 * (m + 1) + 1), mul_zero]
    rw [htop, add_zero]

/-- Odd-index Worpitzky sum:
$\sum_{k=0}^{\lfloor n/2 \rfloor} W(n, 2k + 1) = B(n)$ for all $n \ge 1$. -/
theorem sum_worpitzkyNumber_odd {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n / 2 + 1), worpitzkyNumber n (2 * k + 1) = Nat.orderedBell n := by
  have h := orderedBell_eq_sum_even_succ hn
  have hshift :
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (2 * k - 1).factorial * (n + 1).stirlingSecond (2 * k) =
        ∑ k ∈ Finset.range ((n + 1) / 2), worpitzkyNumber n (2 * k + 1) := by
    refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk
      have hkn : k < (n + 1) / 2 := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      omega
    · intro k _
      omega
    · intro k hk
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      have h1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
      have h2 : 2 * k = 2 * (k - 1) + 1 + 1 := by omega
      rw [worpitzkyNumber_def, h1, h2]
  rw [h, hshift]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m) / 2 + 1 = m + 1 := by omega
    have h2 : (m + m + 1) / 2 = m := by omega
    rw [h1, h2, Finset.sum_range_succ,
      worpitzkyNumber_eq_zero_of_lt (by omega : m + m < 2 * m + 1), add_zero]
  · have h1 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
    have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [h1, h2]

/-- Truncated even-index Worpitzky sum starting at $k = 1$:
$\sum_{k=1}^{\lfloor n/2 \rfloor} W(n, 2k) = B(n) - 1$ for $n \ge 1$. -/
theorem sum_worpitzkyNumber_even_Icc_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n / 2), worpitzkyNumber n (2 * k) = Nat.orderedBell n - 1 := by
  have heven := sum_worpitzkyNumber_even n
  have hrange :
      ∑ k ∈ Finset.range (n / 2 + 1), worpitzkyNumber n (2 * k) =
        worpitzkyNumber n 0 + ∑ k ∈ Finset.Icc 1 (n / 2), worpitzkyNumber n (2 * k) := by
    rw [Finset.sum_range_succ']
    have hshift :
        ∑ k ∈ Finset.range (n / 2), worpitzkyNumber n (2 * (k + 1)) =
          ∑ k ∈ Finset.Icc 1 (n / 2), worpitzkyNumber n (2 * k) := by
      refine Finset.sum_nbij' (fun k ↦ k + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        have hk' : k < n / 2 := Finset.mem_range.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k hk
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_range.mpr (by omega)
      · intro k _
        omega
      · intro k hk
        obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
        omega
      · intro k _
        rfl
    rw [hshift, mul_zero, add_comm]
  have hpos : 1 ≤ Nat.orderedBell n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Nat.orderedBell_pos _
  rw [hrange, worpitzkyNumber_zero_right] at heven
  omega

end RemarkTwo

/-! ### Non-vacuity and concrete evaluation witness -/

/-- Non-vacuity and concrete evaluation witness verifying the four ordered Bell Stirling
representations at `n = 3` and `n = 4`, the harmonic parity sums at `n = 4`, the distinctness of
`evenHarmonicSeries ℚ` and `oddHarmonicSeries ℚ`, and the Worpitzky parity sums at `n = 3`. -/
theorem exists_mainTheorems_witness :
    Nat.orderedBell 3 = 13 ∧
      Nat.orderedBell 4 = 75 ∧
      ((Nat.orderedBell 3 : ℤ) =
        (-1 : ℤ) ^ (3 + 1) +
          2 * ∑ k ∈ Finset.range (3 / 2 + 1),
            ((2 * k).factorial * (3 : ℕ).stirlingSecond (2 * k) : ℤ) ∧
      (Nat.orderedBell 3 : ℤ) =
        (-1 : ℤ) ^ 3 +
          2 * ∑ k ∈ Finset.range (3 / 2 + 1),
            ((2 * k + 1).factorial * (3 : ℕ).stirlingSecond (2 * k + 1) : ℤ) ∧
      Nat.orderedBell 3 =
        ∑ k ∈ Finset.Icc 1 ((3 + 1) / 2),
          (2 * k - 1).factorial * (3 + 1).stirlingSecond (2 * k) ∧
      Nat.orderedBell 3 =
        ∑ k ∈ Finset.range ((3 + 1) / 2 + 1),
          (2 * k).factorial * (3 + 1).stirlingSecond (2 * k + 1)) ∧
      ((Nat.orderedBell 4 : ℤ) =
        (-1 : ℤ) ^ (4 + 1) +
          2 * ∑ k ∈ Finset.range (4 / 2 + 1),
            ((2 * k).factorial * (4 : ℕ).stirlingSecond (2 * k) : ℤ) ∧
      (Nat.orderedBell 4 : ℤ) =
        (-1 : ℤ) ^ 4 +
          2 * ∑ k ∈ Finset.range (4 / 2 + 1),
            ((2 * k + 1).factorial * (4 : ℕ).stirlingSecond (2 * k + 1) : ℤ) ∧
      Nat.orderedBell 4 =
        ∑ k ∈ Finset.Icc 1 ((4 + 1) / 2),
          (2 * k - 1).factorial * (4 + 1).stirlingSecond (2 * k) ∧
      Nat.orderedBell 4 =
        ∑ k ∈ Finset.range ((4 + 1) / 2 + 1),
          (2 * k).factorial * (4 + 1).stirlingSecond (2 * k + 1)) ∧
      (evenHarmonicStirlingSum 4 = Nat.orderedBell 3 ∧
        oddHarmonicStirlingSum 4 = Nat.orderedBell 3) ∧
      evenHarmonicSeries ℚ ≠ oddHarmonicSeries ℚ ∧
      (∑ k ∈ Finset.range (3 / 2 + 1), worpitzkyNumber 3 (2 * k) = Nat.orderedBell 3 ∧
        ∑ k ∈ Finset.range (3 / 2 + 1), worpitzkyNumber 3 (2 * k + 1) = Nat.orderedBell 3 ∧
        ∑ k ∈ Finset.Icc 1 (3 / 2), worpitzkyNumber 3 (2 * k) = Nat.orderedBell 3 - 1) := by
  refine ⟨Nat.orderedBell_three, ?_, theorem_4ways (by omega : 1 ≤ 3),
    theorem_4ways (by omega : 1 ≤ 4), eq_sum5_of_egf (by omega : 2 ≤ 4), ?_,
    sum_worpitzkyNumber_even 3, sum_worpitzkyNumber_odd (by omega : 1 ≤ 3),
    sum_worpitzkyNumber_even_Icc_one (by omega : 1 ≤ 3)⟩
  · decide
  · intro h
    have hc := congrArg (PowerSeries.coeff 1) h
    simp [evenHarmonicStirlingSum_one, oddHarmonicStirlingSum_one] at hc

end Papers.arxiv_2109_12705
