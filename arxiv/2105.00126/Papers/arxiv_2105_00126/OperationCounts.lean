module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
José Eduardo Carvajal-Rubio, Juan Diego Sánchez-Torres, Michael Defoort,
Mohamed Djemai, Alexander G. Loukianov,
"On the Efficient Implementation of an Implicit Discrete-Time Differentiator",
arXiv:2105.00126 (v1), https://arxiv.org/abs/2105.00126.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.IntervalArithmetic.Horner
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithmic Operation Counters for HIDD Evaluation Methods (Section III.A–III.C)

Row-wise, iteration-wise, and Horner-recursive operation counters and closed-form identities for
the four discrete-time homogeneous implicit differentiator (HIDD) methods in Sections III.A–III.C
of Carvajal-Rubio, Sánchez-Torres, Defoort, Djemai, and Loukianov (`arXiv:2105.00126v1`,
`conference_041818.tex`).

## Main declarations

- **Direct state & polynomial counters**: `directStateAddLoop`, `directStateAddCount`,
  `directStateMulLoopActual`, `directStateMulCount`,
  `directStateMulLoopActual_sub_directStateMulCount`, `directStateTimeComplexity`,
  `directStateTimeComplexityActual`, `directPolyAddLoop`, `directPolyAddCount`,
  `directPolyMulLoop`, `directPolyMulCount`, `directPolyOpLoop`, `directPolyTimeComplexity`.
- **Horner state & Half-Horner counters**: `hornerStateRowOpLoop`, `hornerStateOpLoop`,
  `hornerStateAddCount`, `hornerStateMulCount`, `hornerStateTimeComplexity`,
  `halfHornerPolyAddLoop`, `halfHornerPolyAddCount`, `halfHornerPolyMulLoop`,
  `halfHornerPolyMulCount`, `halfHornerPolyOpLoop`, `halfHornerPolyTimeComplexity`.
- **Full-Horner & modified Shaw–Traub counters**: `fullHornerPolyOpLoop`,
  `fullHornerPolyTimeComplexity`, `shawTraubIterMuls`, `shawTraubIterAdds`,
  `shawTraubIterAssigns`, `shawTraubPolyOpLoop`, `shawTraubPolyTimeComplexity`.

## Source correspondence

- Section III.A (`conference_041818.tex:265–321`): `directStateRowAddCount`,
  `directStateAddLoop`, `directStateAddCount` ($N_{A1}$), `directStateRowMulCountActual`,
  `directStateMulLoopActual`, `directStateMulCount` ($N_{M1}$), `directStateTimeComplexity`
  ($T_1$), `directStateTimeComplexityActual`, `directPolyAddLoop`, `directPolyAddCount`
  ($N_{A2}$), `directPolyMulLoop`, `directPolyMulCount` ($N_{M2}$), `directPolyOpLoop`,
  `directPolyTimeComplexity` ($T_2$).
- Section III.B (`conference_041818.tex:323–430`): `hornerStateRowOpLoop`, `hornerStateOpLoop`,
  `hornerStateAddCount` ($N_{A3}$), `hornerStateMulCount` ($N_{M3}$),
  `hornerStateTimeComplexity`, `halfHornerPolyAddLoop`, `halfHornerPolyAddCount` ($N_{A4}$),
  `halfHornerPolyMulLoop`, `halfHornerPolyMulCount` ($N_{M4}$), `halfHornerPolyOpLoop`,
  `halfHornerPolyTimeComplexity` ($T_4$), `fullHornerPolyOpLoop`,
  `fullHornerPolyTimeComplexity` ($T_5$).
- Section III.C (`conference_041818.tex:432–464`): `shawTraubIterMuls`, `shawTraubIterAdds`,
  `shawTraubIterAssigns`, `shawTraubPolyOpLoop`, `shawTraubPolyTimeComplexity` ($T_6$).

## Formalization Notes

- **Statement Discrepancy — Direct state multiplication count $N_{M1}$
  (`conference_041818.tex:272`)**: The actual row-by-row counter `directStateMulLoopActual`
  evaluates to $\frac{n^3}{6} + n^2 + \frac{5}{6} n$, exceeding the paper's `directStateMulCount`
  ($\frac{n^3}{6} + n^2 - \frac{1}{6} n - 1$) by $n + 1$ for every $n \in \mathbb{N}$
  (`directStateMulLoopActual_sub_directStateMulCount`). At $n = 0$ the stated formula gives $-1$,
  and at $n = 2$ it gives $4 < 6 = N_{M3}(2)$ while the actual loop performs $7 > 6$
  multiplications.
- Section III.C Shaw–Traub total complexity (`conference_041818.tex:458–462`) is
  documented in `Papers/arxiv_2105_00126/TimeComplexity.lean`; full details for all four
  discrepancies appear in `README.md`.
-/

public section

namespace Papers.arxiv_2105_00126

/-! ### Private arithmetic helpers -/

private lemma two_dvd_nat_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma six_dvd_nat_cube_sub_self (n : ℕ) : 6 ∣ n ^ 3 - n := by
  rcases n with _ | m
  · simp
  · have hle : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by decide) (m + 1)
    have hfac : (m + 1) ^ 3 - (m + 1) = m * (m + 1) * (m + 2) := by zify [hle]; ring
    rw [hfac]
    have h3 : 3 ∣ m * (m + 1) * (m + 2) := by
      have hm := Nat.mod_lt m (by decide : 0 < 3)
      rcases (by omega : 3 ∣ m ∨ 3 ∣ (m + 1) ∨ 3 ∣ (m + 2)) with h | h | h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
      · exact dvd_mul_of_dvd_right h _
    exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
      (dvd_mul_of_dvd_left (two_dvd_nat_mul_succ m) _) h3

private lemma six_dvd_int_cube_sub_self (n : ℕ) : (6 : ℤ) ∣ (n : ℤ) ^ 3 - (n : ℤ) := by
  have hle : n ≤ n ^ 3 := by
    rcases n with _ | m
    · simp
    · exact Nat.le_self_pow (by decide) (m + 1)
  simpa [Int.ofNat_sub hle] using Int.natCast_dvd_natCast.mpr (six_dvd_nat_cube_sub_self n)

private lemma sum_range_succ_two_mul_add_one (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (2 * i + 1) = (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_range_succ_id_rat (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_succ_tri_rat (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (k + 1), (p : ℚ) =
      (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 6 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, sum_range_succ_id_rat (k + 1)]; push_cast; ring

/-! ### Section III.A: Direct State Evaluation ($N_{A1}, N_{M1}, T_1$) -/

/-- Row-wise addition/subtraction count in row `i` (`k = n - i`) of direct state evaluation
(`conference_041818.tex:240–245`): `k + 1` summand additions/subtractions plus `k` additions. -/
def directStateRowAddCount (k : ℕ) : ℕ := 2 * k + 1
/-- Definitional formula for `directStateRowAddCount`. -/
theorem directStateRowAddCount_def (k : ℕ) : directStateRowAddCount k = 2 * k + 1 := by rfl

/-- Loop addition/subtraction counter for direct state evaluation across rows `0 ≤ i ≤ n`. -/
def directStateAddLoop (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), directStateRowAddCount (n - i)
/-- Definitional formula for `directStateAddLoop`. -/
theorem directStateAddLoop_def (n : ℕ) :
    directStateAddLoop n = ∑ i ∈ Finset.range (n + 1), directStateRowAddCount (n - i) := by rfl

/-- Exact closed form `(n + 1) ^ 2` for `directStateAddLoop`. -/
theorem directStateAddLoop_eq (n : ℕ) : directStateAddLoop n = (n + 1) ^ 2 := by
  rw [directStateAddLoop_def]
  have hrefl : ∑ i ∈ Finset.range (n + 1), directStateRowAddCount (n - i) =
      ∑ i ∈ Finset.range (n + 1), (2 * i + 1) := by
    simpa [Nat.add_sub_cancel, directStateRowAddCount_def] using
      Finset.sum_range_reflect (fun k ↦ directStateRowAddCount k) (n + 1)
  rw [hrefl, sum_range_succ_two_mul_add_one]

private lemma sum_range_succ_two_mul_sub_add_one (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (2 * (n - i) + 1) = (n + 1) ^ 2 := by
  simpa [directStateAddLoop_def, directStateRowAddCount_def] using directStateAddLoop_eq n

/-- Number of additions and subtractions $N_{A1}(n) = (n + 1)^2$ for direct state evaluation. -/
def directStateAddCount (n : ℕ) : ℚ := ((n : ℚ) + 1) ^ 2
/-- Definitional formula for `directStateAddCount`. -/
theorem directStateAddCount_def (n : ℕ) : directStateAddCount n = ((n : ℚ) + 1) ^ 2 := by rfl

/-- Exact identity `(directStateAddLoop n : ℚ) = directStateAddCount n`. -/
theorem directStateAddLoop_cast_eq (n : ℕ) :
    (directStateAddLoop n : ℚ) = directStateAddCount n := by
  rw [directStateAddLoop_eq, directStateAddCount_def]; push_cast; ring

/-- Row-by-row summation representation of `directStateAddCount`. -/
theorem directStateAddCount_eq_sum_range (n : ℕ) :
    directStateAddCount n =
      ((∑ i ∈ Finset.range (n + 1), (2 * (n - i) + 1) : ℕ) : ℚ) := by
  rw [directStateAddCount_def, sum_range_succ_two_mul_sub_add_one]; push_cast; ring

/-- Actual row-wise multiplication count in row `i` (`k = n - i`) of direct state evaluation
(`conference_041818.tex:240–245`): `k` multiplications for $\phi_{j-i+1} z_{j,k}$ ($\phi_1 = 1$
elided) plus `p` multiplications for $\bar{b}^\ast r_0^p$ for $p = 0, \dots, k$. -/
def directStateRowMulCountActual (k : ℕ) : ℕ := k + ∑ p ∈ Finset.range (k + 1), p
/-- Definitional formula for `directStateRowMulCountActual`. -/
theorem directStateRowMulCountActual_def (k : ℕ) :
    directStateRowMulCountActual k = k + ∑ p ∈ Finset.range (k + 1), p := by rfl

/-- Actual loop multiplication counter for direct state evaluation across rows `0 ≤ i ≤ n`. -/
def directStateMulLoopActual (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), directStateRowMulCountActual (n - i)
/-- Definitional formula for `directStateMulLoopActual`. -/
theorem directStateMulLoopActual_def (n : ℕ) :
    directStateMulLoopActual n =
      ∑ i ∈ Finset.range (n + 1), directStateRowMulCountActual (n - i) := by rfl

/-- Exact closed form $\frac{n^3}{6} + n^2 + \frac{5}{6} n$ for `directStateMulLoopActual`. -/
theorem directStateMulLoopActual_eq (n : ℕ) :
    (directStateMulLoopActual n : ℚ) =
      (n : ℚ) ^ 3 / 6 + (n : ℚ) ^ 2 + 5 * (n : ℚ) / 6 := by
  rw [directStateMulLoopActual_def]
  have hrefl : ∑ i ∈ Finset.range (n + 1), directStateRowMulCountActual (n - i) =
      ∑ k ∈ Finset.range (n + 1), directStateRowMulCountActual k := by
    simpa [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun k ↦ directStateRowMulCountActual k) (n + 1)
  rw [hrefl]; simp only [directStateRowMulCountActual_def, Finset.sum_add_distrib]
  push_cast; rw [sum_range_succ_id_rat, sum_range_succ_tri_rat]; ring

/-- Paper's formula $N_{M1}(n) = \frac{n^3}{6} + n^2 - \frac{1}{6} n - 1$ for direct state
evaluation multiplications. -/
def directStateMulCount (n : ℕ) : ℚ :=
  (n : ℚ) ^ 3 / 6 + (n : ℚ) ^ 2 - (n : ℚ) / 6 - 1
/-- Definitional formula for `directStateMulCount`. -/
theorem directStateMulCount_def (n : ℕ) :
    directStateMulCount n = (n : ℚ) ^ 3 / 6 + (n : ℚ) ^ 2 - (n : ℚ) / 6 - 1 := by rfl

/-- Exact algebraic offset between the actual row-by-row multiplication loop and $N_{M1}(n)$:
`(directStateMulLoopActual n : ℚ) - directStateMulCount n = n + 1`. -/
theorem directStateMulLoopActual_sub_directStateMulCount (n : ℕ) :
    (directStateMulLoopActual n : ℚ) - directStateMulCount n = (n : ℚ) + 1 := by
  rw [directStateMulLoopActual_eq, directStateMulCount_def]; ring

/-- In `ℤ`, $(n : \mathbb{Z})^3 + 6 n^2 - n - 6$ is divisible by `6` for every `n : ℕ`. -/
theorem six_dvd_directStateMulNum_int (n : ℕ) :
    (6 : ℤ) ∣ (n : ℤ) ^ 3 + 6 * (n : ℤ) ^ 2 - (n : ℤ) - 6 := by
  have hrew : (n : ℤ) ^ 3 + 6 * (n : ℤ) ^ 2 - (n : ℤ) - 6 =
      ((n : ℤ) ^ 3 - (n : ℤ)) + 6 * ((n : ℤ) ^ 2 - 1) := by ring
  rw [hrew]; exact dvd_add (six_dvd_int_cube_sub_self n) (dvd_mul_right 6 _)

/-- In `ℕ`, $n^3 + 6 n^2 - n - 6$ is divisible by `6` for every `1 ≤ n` (guarding `Nat.sub`). -/
theorem six_dvd_directStateMulNum {n : ℕ} (hn : 1 ≤ n) : 6 ∣ n ^ 3 + 6 * n ^ 2 - n - 6 := by
  rcases n with _ | m
  · omega
  · have hm : m + 1 + 6 ≤ (m + 1) ^ 3 + 6 * (m + 1) ^ 2 := by
      have := Nat.le_self_pow (by decide : 3 ≠ 0) (m + 1)
      have := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m); linarith
    refine Int.natCast_dvd_natCast.mp ?_
    rw [Nat.sub_sub, Int.ofNat_sub hm]; push_cast
    simpa [sub_sub] using six_dvd_directStateMulNum_int (m + 1)

/-- Expression of `directStateMulCount` as an integer numerator divided by `6`. -/
theorem directStateMulCount_eq_div_six (n : ℕ) :
    directStateMulCount n =
      (((n : ℤ) ^ 3 + 6 * (n : ℤ) ^ 2 - (n : ℤ) - 6 : ℤ) : ℚ) / 6 := by
  rw [directStateMulCount_def]; push_cast; ring

/-- `directStateMulCount n` is an exact integer for every `n : ℕ`. -/
theorem exists_int_eq_directStateMulCount (n : ℕ) :
    ∃ k : ℤ, (k : ℚ) = directStateMulCount n := by
  rcases six_dvd_directStateMulNum_int n with ⟨k, hk⟩
  exact ⟨k, by rw [directStateMulCount_eq_div_six, hk]; push_cast; ring⟩

private lemma directStateMulCount_eq_factored (n : ℕ) :
    directStateMulCount n = ((n : ℚ) - 1) * ((n : ℚ) + 1) * ((n : ℚ) + 6) / 6 := by
  rw [directStateMulCount_def]; ring

/-- `directStateMulCount n` is nonnegative for all `1 ≤ n`. -/
theorem directStateMulCount_nonneg_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ directStateMulCount n := by
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [directStateMulCount_eq_factored]
  have h0 : 0 ≤ (n : ℚ) - 1 := sub_nonneg.mpr hn1
  positivity

/-- `directStateMulCount n` is strictly positive for all `2 ≤ n`. -/
theorem directStateMulCount_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    0 < directStateMulCount n := by
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [directStateMulCount_eq_factored]
  have h0 : 0 < (n : ℚ) - 1 := by linarith
  positivity

/-- For `1 ≤ n`, `directStateMulCount n` is an exact natural number. -/
theorem exists_nat_eq_directStateMulCount_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, (k : ℚ) = directStateMulCount n := by
  rcases exists_int_eq_directStateMulCount n with ⟨k, hk⟩
  have hnonneg : 0 ≤ k := by exact_mod_cast hk.symm ▸ directStateMulCount_nonneg_of_one_le hn
  refine ⟨k.toNat, ?_⟩
  rw [← hk]; exact_mod_cast Int.toNat_of_nonneg hnonneg

/-- At `n = 1`, $N_{M1}(1) = 0$ is strictly smaller than `directStateMulLoopActual 1 = 2`. -/
theorem directStateMulCount_one_lt_actual :
    directStateMulCount 1 < (directStateMulLoopActual 1 : ℚ) := by
  have h : directStateMulLoopActual 1 = 2 := by decide
  rw [h, directStateMulCount_def]; norm_num

/-- Time complexity $T_1(n) = \frac{n^3}{6} + 2 n^2 + \frac{17}{6} n + 1$ for direct state
evaluation after obtaining $r_0$. -/
def directStateTimeComplexity (n : ℕ) : ℚ :=
  (n : ℚ) ^ 3 / 6 + 2 * (n : ℚ) ^ 2 + 17 * (n : ℚ) / 6 + 1
/-- Definitional formula for `directStateTimeComplexity`. -/
theorem directStateTimeComplexity_def (n : ℕ) :
    directStateTimeComplexity n =
      (n : ℚ) ^ 3 / 6 + 2 * (n : ℚ) ^ 2 + 17 * (n : ℚ) / 6 + 1 := by rfl

/-- Decomposition of `directStateTimeComplexity` into additions, multiplications, and $n + 1$
assignments of $z_{i,k+1}$. -/
theorem directStateTimeComplexity_eq_add_mul_assign (n : ℕ) :
    directStateTimeComplexity n =
      directStateAddCount n + directStateMulCount n + ((n : ℚ) + 1) := by
  rw [directStateTimeComplexity_def, directStateAddCount_def, directStateMulCount_def]; ring

/-- `directStateTimeComplexity n` is an exact natural number for every `n : ℕ`. -/
theorem exists_nat_eq_directStateTimeComplexity (n : ℕ) :
    ∃ k : ℕ, (k : ℚ) = directStateTimeComplexity n := by
  rcases exists_int_eq_directStateMulCount n with ⟨m, hm⟩
  let z : ℤ := m + ((n : ℤ) + 1) ^ 2 + ((n : ℤ) + 1)
  have hq : (z : ℚ) = directStateTimeComplexity n := by
    rw [directStateTimeComplexity_eq_add_mul_assign, directStateAddCount_def, ← hm]
    push_cast [z]; ring
  have hnonneg : 0 ≤ z := by
    exact_mod_cast hq.symm ▸ (by rw [directStateTimeComplexity_def]; positivity :
      0 ≤ directStateTimeComplexity n)
  refine ⟨z.toNat, ?_⟩
  rw [← hq]; exact_mod_cast Int.toNat_of_nonneg hnonneg

/-- Actual loop-based operation count for direct state evaluation: row additions, actual row
multiplications, and `n + 1` assignments. -/
def directStateTimeComplexityActual (n : ℕ) : ℕ :=
  directStateAddLoop n + directStateMulLoopActual n + (n + 1)
/-- Definitional formula for `directStateTimeComplexityActual`. -/
theorem directStateTimeComplexityActual_def (n : ℕ) :
    directStateTimeComplexityActual n =
      directStateAddLoop n + directStateMulLoopActual n + (n + 1) := by rfl

/-- Exact offset between `directStateTimeComplexityActual` and `directStateTimeComplexity`. -/
theorem directStateTimeComplexityActual_cast_eq (n : ℕ) :
    (directStateTimeComplexityActual n : ℚ) =
      directStateTimeComplexity n + ((n : ℚ) + 1) := by
  rw [directStateTimeComplexityActual_def]; push_cast
  rw [directStateAddLoop_cast_eq, directStateMulLoopActual_eq, directStateTimeComplexity_def,
    directStateAddCount_def]; ring

/-- Benchmarks for direct state evaluation counts (`n ∈ {0, 1, 2, 3, 7, 10, 30}`). -/
theorem directState_benchmarks :
    directStateAddCount 3 = 16 ∧ directStateAddCount 7 = 64 ∧
      directStateAddCount 10 = 121 ∧ directStateAddCount 30 = 961 ∧
      directStateMulCount 0 = -1 ∧ directStateMulCount 1 = 0 ∧ directStateMulCount 2 = 4 ∧
      directStateMulCount 3 = 12 ∧ directStateMulCount 7 = 104 ∧
      directStateMulCount 10 = 264 ∧ directStateMulCount 30 = 5394 ∧
      directStateMulLoopActual 0 = 0 ∧ directStateMulLoopActual 1 = 2 ∧
      directStateMulLoopActual 2 = 7 ∧
      directStateTimeComplexity 3 = 32 ∧ directStateTimeComplexity 7 = 176 ∧
      directStateTimeComplexity 10 = 396 ∧ directStateTimeComplexity 30 = 6386 := by
  have h0 : directStateMulLoopActual 0 = 0 := by decide
  have h1 : directStateMulLoopActual 1 = 2 := by decide
  have h2 : directStateMulLoopActual 2 = 7 := by decide
  rw [h0, h1, h2]
  norm_num [directStateAddCount_def, directStateMulCount_def, directStateTimeComplexity_def]

/-! ### Section III.A: Direct Polynomial Evaluation ($N_{A2}, N_{M2}, T_2$) -/

/-- Loop addition counter for direct evaluation of `p`, `p'`, and `p''` over `jBar` Halley
iterations: `(n + 2)` in `p(r)`, `n` in `p'(r)`, and `(n - 1)` in `p''(r)`. -/
def directPolyAddLoop (jBar n : ℕ) : ℕ := jBar * ((n + 2) + n + (n - 1))
/-- Definitional formula for `directPolyAddLoop`. -/
theorem directPolyAddLoop_def (jBar n : ℕ) :
    directPolyAddLoop jBar n = jBar * ((n + 2) + n + (n - 1)) := by rfl

/-- Number of additions and subtractions $N_{A2}(n) = \bar{j}(3n + 1)$ for direct polynomial and
derivative evaluation over $\bar{j}$ Halley iterations. -/
def directPolyAddCount (jBar n : ℕ) : ℚ := (jBar : ℚ) * (3 * (n : ℚ) + 1)
/-- Definitional formula for `directPolyAddCount`. -/
theorem directPolyAddCount_def (jBar n : ℕ) :
    directPolyAddCount jBar n = (jBar : ℚ) * (3 * (n : ℚ) + 1) := by rfl

/-- For `1 ≤ n`, `directPolyAddLoop jBar n` agrees with `directPolyAddCount jBar n`. -/
theorem directPolyAddLoop_cast_eq {n : ℕ} (jBar : ℕ) (hn : 1 ≤ n) :
    (directPolyAddLoop jBar n : ℚ) = directPolyAddCount jBar n := by
  have h : (n + 2) + n + (n - 1) = 3 * n + 1 := by omega
  rw [directPolyAddLoop_def, h, directPolyAddCount_def]; push_cast; ring

/-- Loop multiplication counter for direct evaluation of `p`, `p'`, and `p''` over `jBar`
Halley iterations: `n` for $r^{n+1}$ plus $\sum_{l \le n} l$ in `p`, $\sum_{l \le n} l$ in
`p'`, and $\sum_{l < n} l$ in `p''`. -/
def directPolyMulLoop (jBar n : ℕ) : ℕ :=
  jBar * (n + ∑ l ∈ Finset.range (n + 1), l +
    ∑ l ∈ Finset.range (n + 1), l + ∑ l ∈ Finset.range n, l)
/-- Definitional formula for `directPolyMulLoop`. -/
theorem directPolyMulLoop_def (jBar n : ℕ) :
    directPolyMulLoop jBar n =
      jBar * (n + ∑ l ∈ Finset.range (n + 1), l +
        ∑ l ∈ Finset.range (n + 1), l + ∑ l ∈ Finset.range n, l) := by rfl

/-- Number of multiplications and divisions
$N_{M2}(n) = \bar{j}(\frac{3}{2} n^2 + \frac{3}{2} n)$ for direct polynomial evaluation. -/
def directPolyMulCount (jBar n : ℕ) : ℚ :=
  (jBar : ℚ) * (3 * (n : ℚ) ^ 2 / 2 + 3 * (n : ℚ) / 2)
/-- Definitional formula for `directPolyMulCount`. -/
theorem directPolyMulCount_def (jBar n : ℕ) :
    directPolyMulCount jBar n =
      (jBar : ℚ) * (3 * (n : ℚ) ^ 2 / 2 + 3 * (n : ℚ) / 2) := by rfl

/-- Summation derivation of `directPolyMulCount` from `sum_range_succ_id`. -/
theorem directPolyMulCount_eq_mul_sum_range (jBar n : ℕ) :
    directPolyMulCount jBar n =
      (jBar : ℚ) * (3 * ((∑ i ∈ Finset.range (n + 1), i : ℕ) : ℚ)) := by
  rw [directPolyMulCount_def]; push_cast; rw [sum_range_succ_id_rat]; ring

/-- Exact identity `(directPolyMulLoop jBar n : ℚ) = directPolyMulCount jBar n` for all `n`. -/
theorem directPolyMulLoop_cast_eq (jBar n : ℕ) :
    (directPolyMulLoop jBar n : ℚ) = directPolyMulCount jBar n := by
  rw [directPolyMulLoop_def, directPolyMulCount_eq_mul_sum_range]
  have hsucc : n + ∑ l ∈ Finset.range n, l = ∑ l ∈ Finset.range (n + 1), l := by
    rw [Finset.sum_range_succ, Nat.add_comm]
  have hinner : n + ∑ l ∈ Finset.range (n + 1), l +
      ∑ l ∈ Finset.range (n + 1), l + ∑ l ∈ Finset.range n, l =
      3 * ∑ l ∈ Finset.range (n + 1), l := by linarith
  rw [hinner]; push_cast; ring

/-- `directPolyMulCount jBar n` is an exact natural number for all `jBar` and `n`. -/
theorem exists_nat_eq_directPolyMulCount (jBar n : ℕ) :
    ∃ k : ℕ, (k : ℚ) = directPolyMulCount jBar n :=
  ⟨directPolyMulLoop jBar n, directPolyMulLoop_cast_eq jBar n⟩

/-- Loop operation counter for direct polynomial root estimation with `3` Halley iterations and
`43` auxiliary Halley/loop/comparison operations. -/
def directPolyOpLoop (n : ℕ) : ℕ := directPolyAddLoop 3 n + directPolyMulLoop 3 n + 43
/-- Definitional formula for `directPolyOpLoop`. -/
theorem directPolyOpLoop_def (n : ℕ) :
    directPolyOpLoop n = directPolyAddLoop 3 n + directPolyMulLoop 3 n + 43 := by rfl

/-- Time complexity $T_2(n) = \frac{9}{2} n^2 + \frac{27}{2} n + 46$ of direct polynomial root
estimation using $\bar{j} = 3$ Halley iterations. -/
def directPolyTimeComplexity (n : ℕ) : ℚ :=
  9 * (n : ℚ) ^ 2 / 2 + 27 * (n : ℚ) / 2 + 46
/-- Definitional formula for `directPolyTimeComplexity`. -/
theorem directPolyTimeComplexity_def (n : ℕ) :
    directPolyTimeComplexity n = 9 * (n : ℚ) ^ 2 / 2 + 27 * (n : ℚ) / 2 + 46 := by rfl

/-- Decomposition of `directPolyTimeComplexity` with $\bar{j} = 3$ and `43` auxiliary ops. -/
theorem directPolyTimeComplexity_eq_halley_three (n : ℕ) :
    directPolyTimeComplexity n =
      directPolyAddCount 3 n + directPolyMulCount 3 n + 43 := by
  rw [directPolyTimeComplexity_def, directPolyAddCount_def, directPolyMulCount_def]
  push_cast; ring

/-- For `1 ≤ n`, `directPolyOpLoop n` agrees with `directPolyTimeComplexity n`. -/
theorem directPolyOpLoop_cast_eq {n : ℕ} (hn : 1 ≤ n) :
    (directPolyOpLoop n : ℚ) = directPolyTimeComplexity n := by
  rw [directPolyOpLoop_def]; push_cast
  rw [directPolyAddLoop_cast_eq 3 hn, directPolyMulLoop_cast_eq,
    directPolyTimeComplexity_eq_halley_three]

/-- `directPolyTimeComplexity n` is an exact natural number for every `n : ℕ`. -/
theorem exists_nat_eq_directPolyTimeComplexity (n : ℕ) :
    ∃ k : ℕ, (k : ℚ) = directPolyTimeComplexity n := by
  rcases exists_nat_eq_directPolyMulCount 3 n with ⟨m, hm⟩
  refine ⟨3 * (3 * n + 1) + m + 43, ?_⟩
  rw [directPolyTimeComplexity_eq_halley_three, directPolyAddCount_def, ← hm]; push_cast; ring

/-- Benchmarks for direct polynomial evaluation counts (`jBar = 3`, `n ∈ {3, 7, 10, 30}`). -/
theorem directPoly_benchmarks (m : ℕ) :
    directPolyAddCount 0 m = 0 ∧ directPolyAddCount 3 3 = 30 ∧
      directPolyAddCount 3 7 = 66 ∧ directPolyAddCount 3 10 = 93 ∧
      directPolyAddCount 3 30 = 273 ∧
      directPolyMulCount 0 m = 0 ∧ directPolyMulCount 3 3 = 54 ∧
      directPolyMulCount 3 7 = 252 ∧ directPolyMulCount 3 10 = 495 ∧
      directPolyMulCount 3 30 = 4185 ∧
      directPolyTimeComplexity 3 = 127 ∧ directPolyTimeComplexity 7 = 361 ∧
      directPolyTimeComplexity 10 = 631 ∧ directPolyTimeComplexity 30 = 4501 := by
  norm_num [directPolyAddCount_def, directPolyMulCount_def, directPolyTimeComplexity_def]

/-! ### Section III.B: Horner State & Half-Horner Polynomial Counts -/

/-- Row-wise operation count in row `i` (`k = n - i`) of Horner state evaluation
(`conference_041818.tex:327-341`): `k` additions and `k` multiplications for
the $\phi z$ sum ($\phi_1 = 1$ elided), `NumericalAnalysis.hornerOpCount k` Horner operations,
`1` combining addition/subtraction, and `1` assignment. -/
def hornerStateRowOpLoop (k : ℕ) : ℕ :=
  2 * k + NumericalAnalysis.hornerOpCount k + 2
/-- Definitional formula for `hornerStateRowOpLoop`. -/
theorem hornerStateRowOpLoop_def (k : ℕ) :
    hornerStateRowOpLoop k = 2 * k + NumericalAnalysis.hornerOpCount k + 2 := by rfl

/-- Loop operation counter for Horner state evaluation across rows `0 ≤ i ≤ n`. -/
def hornerStateOpLoop (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), hornerStateRowOpLoop (n - i)
/-- Definitional formula for `hornerStateOpLoop`. -/
theorem hornerStateOpLoop_def (n : ℕ) :
    hornerStateOpLoop n = ∑ i ∈ Finset.range (n + 1), hornerStateRowOpLoop (n - i) := by rfl

/-- Number of additions and subtractions $N_{A3}(n) = (n + 1)^2$ for Horner state evaluation. -/
def hornerStateAddCount (n : ℕ) : ℚ := ((n : ℚ) + 1) ^ 2
/-- Definitional formula for `hornerStateAddCount`. -/
theorem hornerStateAddCount_def (n : ℕ) : hornerStateAddCount n = ((n : ℚ) + 1) ^ 2 := by rfl

/-- `hornerStateAddCount` equals `directStateAddCount` for every `n : ℕ`. -/
theorem hornerStateAddCount_eq_directStateAddCount (n : ℕ) :
    hornerStateAddCount n = directStateAddCount n := by
  rw [hornerStateAddCount_def, directStateAddCount_def]

/-- Number of multiplications and divisions $N_{M3}(n) = n(n + 1)$ for Horner state evaluation. -/
def hornerStateMulCount (n : ℕ) : ℚ := (n : ℚ) * ((n : ℚ) + 1)
/-- Definitional formula for `hornerStateMulCount`. -/
theorem hornerStateMulCount_def (n : ℕ) :
    hornerStateMulCount n = (n : ℚ) * ((n : ℚ) + 1) := by rfl

/-- Exact difference $N_{M1}(n) - N_{M3}(n) = \frac{n^3 - 7n - 6}{6}$. -/
theorem directStateMulCount_sub_hornerStateMulCount (n : ℕ) :
    directStateMulCount n - hornerStateMulCount n =
      ((n : ℚ) ^ 3 - 7 * (n : ℚ) - 6) / 6 := by
  rw [directStateMulCount_def, hornerStateMulCount_def]; ring

/-- At `n = 3`, `hornerStateMulCount 3` and `directStateMulCount 3` both equal `12`. -/
theorem hornerStateMulCount_three_eq_directStateMulCount_three :
    hornerStateMulCount 3 = directStateMulCount 3 := by
  norm_num [hornerStateMulCount_def, directStateMulCount_def]

private lemma directStateMul_sub_hornerStateMul_factored (n : ℕ) :
    directStateMulCount n - hornerStateMulCount n =
      ((n : ℚ) - 3) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 6 := by
  rw [directStateMulCount_sub_hornerStateMulCount]; ring

/-- For all `3 ≤ n`, $N_{M3}(n) \le N_{M1}(n)$ (equality at `n = 3`). -/
theorem hornerStateMulCount_le_directStateMulCount_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    hornerStateMulCount n ≤ directStateMulCount n := by
  have hn3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [← sub_nonneg, directStateMul_sub_hornerStateMul_factored]
  have h0 : 0 ≤ (n : ℚ) - 3 := by linarith
  positivity

/-- For all `4 ≤ n`, $N_{M3}(n) < N_{M1}(n)$. -/
theorem hornerStateMulCount_lt_directStateMulCount_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    hornerStateMulCount n < directStateMulCount n := by
  have hn4 : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [← sub_pos, directStateMul_sub_hornerStateMul_factored]
  have h0 : 0 < (n : ℚ) - 3 := by linarith
  positivity

/-- At `n = 2`, the paper's $N_{M1}(2) = 4 < 6 = N_{M3}(2) < 7 = \mathrm{actual\ loop}$. -/
theorem directStateMulCount_two_lt_hornerStateMulCount_two :
    directStateMulCount 2 < hornerStateMulCount 2 ∧
      hornerStateMulCount 2 < (directStateMulLoopActual 2 : ℚ) := by
  have h2 : directStateMulLoopActual 2 = 7 := by decide
  rw [h2, directStateMulCount_def, hornerStateMulCount_def]; norm_num

/-- Quadratic time complexity $2 n^2 + 4 n + 2$ for Horner state evaluation. -/
def hornerStateTimeComplexity (n : ℕ) : ℚ := 2 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 2
/-- Definitional formula for `hornerStateTimeComplexity`. -/
theorem hornerStateTimeComplexity_def (n : ℕ) :
    hornerStateTimeComplexity n = 2 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 2 := by rfl

/-- Exact identity `(hornerStateOpLoop n : ℚ) = hornerStateTimeComplexity n`. -/
theorem hornerStateOpLoop_cast_eq (n : ℕ) :
    (hornerStateOpLoop n : ℚ) = hornerStateTimeComplexity n := by
  rw [hornerStateOpLoop_def]
  have hrefl : ∑ i ∈ Finset.range (n + 1), hornerStateRowOpLoop (n - i) =
      ∑ k ∈ Finset.range (n + 1), hornerStateRowOpLoop k := by
    simpa [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun k ↦ hornerStateRowOpLoop k) (n + 1)
  rw [hrefl]
  have hrow : ∀ k, hornerStateRowOpLoop k = 4 * k + 2 := fun k ↦ by
    rw [hornerStateRowOpLoop_def, NumericalAnalysis.hornerOpCount_eq]; ring
  simp only [hrow]; push_cast
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [sum_range_succ_id_rat, hornerStateTimeComplexity_def]; push_cast; ring

/-- Decomposition of `hornerStateTimeComplexity` into additions, multiplications, and `n + 1`
assignments. -/
theorem hornerStateTimeComplexity_eq_add_mul_assign (n : ℕ) :
    hornerStateTimeComplexity n =
      hornerStateAddCount n + hornerStateMulCount n + ((n : ℚ) + 1) := by
  rw [hornerStateTimeComplexity_def, hornerStateAddCount_def, hornerStateMulCount_def]; ring

/-- Decomposition of `hornerStateOpLoop` into `hornerStateAddCount`, `hornerStateMulCount`, and
`n + 1` assignments. -/
theorem hornerStateOpLoop_cast_eq_add_mul_assign (n : ℕ) :
    (hornerStateOpLoop n : ℚ) =
      hornerStateAddCount n + hornerStateMulCount n + ((n : ℚ) + 1) := by
  rw [hornerStateOpLoop_cast_eq, hornerStateTimeComplexity_eq_add_mul_assign]

/-- For all `4 ≤ n`, Horner state evaluation is strictly faster than direct state evaluation. -/
theorem hornerStateTimeComplexity_lt_directStateTimeComplexity_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    hornerStateTimeComplexity n < directStateTimeComplexity n := by
  rw [hornerStateTimeComplexity_eq_add_mul_assign, directStateTimeComplexity_eq_add_mul_assign,
    hornerStateAddCount_eq_directStateAddCount]
  linarith [hornerStateMulCount_lt_directStateMulCount_of_four_le hn]

/-- Benchmarks for Horner state evaluation counts (`n ∈ {2, 3, 7, 10, 30}`). -/
theorem hornerState_benchmarks :
    hornerStateAddCount 3 = 16 ∧ hornerStateAddCount 7 = 64 ∧
      hornerStateAddCount 10 = 121 ∧ hornerStateAddCount 30 = 961 ∧
      hornerStateMulCount 2 = 6 ∧ hornerStateMulCount 3 = 12 ∧
      hornerStateMulCount 7 = 56 ∧ hornerStateMulCount 10 = 110 ∧
      hornerStateMulCount 30 = 930 ∧
      hornerStateTimeComplexity 3 = 32 ∧ hornerStateTimeComplexity 7 = 128 ∧
      hornerStateTimeComplexity 10 = 242 ∧ hornerStateTimeComplexity 30 = 1922 := by
  norm_num [hornerStateAddCount_def, hornerStateMulCount_def, hornerStateTimeComplexity_def]

/-- Loop addition counter for Half-Horner polynomial/derivative evaluation over `jBar`
iterations: `(n + 2)` in `p`, `n` in `p'`, and `(n - 1)` in `p''`. -/
def halfHornerPolyAddLoop (jBar n : ℕ) : ℕ := jBar * ((n + 2) + n + (n - 1))
/-- Definitional formula for `halfHornerPolyAddLoop`. -/
theorem halfHornerPolyAddLoop_def (jBar n : ℕ) :
    halfHornerPolyAddLoop jBar n = jBar * ((n + 2) + n + (n - 1)) := by rfl

/-- Number of additions and subtractions $N_{A4}(n) = \bar{j}(3n + 1)$ for Half-Horner. -/
def halfHornerPolyAddCount (jBar n : ℕ) : ℚ := (jBar : ℚ) * (3 * (n : ℚ) + 1)
/-- Definitional formula for `halfHornerPolyAddCount`. -/
theorem halfHornerPolyAddCount_def (jBar n : ℕ) :
    halfHornerPolyAddCount jBar n = (jBar : ℚ) * (3 * (n : ℚ) + 1) := by rfl

/-- For `1 ≤ n`, `halfHornerPolyAddLoop jBar n` equals `halfHornerPolyAddCount jBar n`. -/
theorem halfHornerPolyAddLoop_cast_eq {n : ℕ} (jBar : ℕ) (hn : 1 ≤ n) :
    (halfHornerPolyAddLoop jBar n : ℚ) = halfHornerPolyAddCount jBar n := by
  have h : (n + 2) + n + (n - 1) = 3 * n + 1 := by omega
  rw [halfHornerPolyAddLoop_def, h, halfHornerPolyAddCount_def]; push_cast; ring

/-- `halfHornerPolyAddCount` coincides with `directPolyAddCount`. -/
theorem halfHornerPolyAddCount_eq_directPolyAddCount (jBar n : ℕ) :
    halfHornerPolyAddCount jBar n = directPolyAddCount jBar n := by
  rw [halfHornerPolyAddCount_def, directPolyAddCount_def]

/-- Loop multiplication counter for Half-Horner polynomial/derivative evaluation over `jBar`
iterations: `n` in `p` (leading `1 * r` elided), `n` in `p'`, and `(n - 1)` in `p''`. -/
def halfHornerPolyMulLoop (jBar n : ℕ) : ℕ := jBar * (n + n + (n - 1))
/-- Definitional formula for `halfHornerPolyMulLoop`. -/
theorem halfHornerPolyMulLoop_def (jBar n : ℕ) :
    halfHornerPolyMulLoop jBar n = jBar * (n + n + (n - 1)) := by rfl

/-- Number of multiplications and divisions $N_{M4}(n) = \bar{j}(3n - 1)$ for Half-Horner. -/
def halfHornerPolyMulCount (jBar n : ℕ) : ℚ := (jBar : ℚ) * (3 * (n : ℚ) - 1)
/-- Definitional formula for `halfHornerPolyMulCount`. -/
theorem halfHornerPolyMulCount_def (jBar n : ℕ) :
    halfHornerPolyMulCount jBar n = (jBar : ℚ) * (3 * (n : ℚ) - 1) := by rfl

/-- For `1 ≤ n`, `halfHornerPolyMulLoop jBar n` equals `halfHornerPolyMulCount jBar n`. -/
theorem halfHornerPolyMulLoop_cast_eq {n : ℕ} (jBar : ℕ) (hn : 1 ≤ n) :
    (halfHornerPolyMulLoop jBar n : ℚ) = halfHornerPolyMulCount jBar n := by
  have h : n + n + (n - 1) = 3 * n - 1 := by omega
  rw [halfHornerPolyMulLoop_def, h, halfHornerPolyMulCount_def, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ 3 * n)]
  push_cast; ring

/-- For `1 ≤ jBar` and `2 ≤ n`, $N_{M4}(n) < N_{M2}(n)$. -/
theorem halfHornerPolyMulCount_lt_directPolyMulCount {jBar n : ℕ} (hj : 1 ≤ jBar) (hn : 2 ≤ n) :
    halfHornerPolyMulCount jBar n < directPolyMulCount jBar n := by
  have hjpos : (0 : ℚ) < (jBar : ℚ) := by exact_mod_cast hj
  have hn1 : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hsub : directPolyMulCount jBar n - halfHornerPolyMulCount jBar n =
      (jBar : ℚ) * (3 * (n : ℚ) * ((n : ℚ) - 1) + 2) / 2 := by
    rw [directPolyMulCount_def, halfHornerPolyMulCount_def]; ring
  rw [← sub_pos, hsub]; positivity

/-- Half-Horner operation counter via `NumericalAnalysis.hornerOpCount`: `3` Halley iterations
each evaluating `p`, `p'`, and `p''` via Horner's rule plus `43` auxiliary operations. -/
def halfHornerPolyOpLoop (n : ℕ) : ℕ :=
  3 * ((NumericalAnalysis.hornerOpCount n + 2) +
    NumericalAnalysis.hornerOpCount n + NumericalAnalysis.hornerOpCount (n - 1)) + 43
/-- Definitional formula for `halfHornerPolyOpLoop`. -/
theorem halfHornerPolyOpLoop_def (n : ℕ) :
    halfHornerPolyOpLoop n =
      3 * ((NumericalAnalysis.hornerOpCount n + 2) +
        NumericalAnalysis.hornerOpCount n + NumericalAnalysis.hornerOpCount (n - 1)) + 43 := by
  rfl

/-- Decomposition of `halfHornerPolyOpLoop` into additions, multiplications, and `43` ops. -/
theorem halfHornerPolyOpLoop_eq_add_mul_aux (n : ℕ) :
    halfHornerPolyOpLoop n =
      halfHornerPolyAddLoop 3 n + halfHornerPolyMulLoop 3 n + 43 := by
  rw [halfHornerPolyOpLoop_def, halfHornerPolyAddLoop_def, halfHornerPolyMulLoop_def,
    NumericalAnalysis.hornerOpCount_eq, NumericalAnalysis.hornerOpCount_eq]
  ring

/-- Linear time complexity $T_4(n) = 18 n + 43$ of Half-Horner polynomial root estimation. -/
def halfHornerPolyTimeComplexity (n : ℕ) : ℚ := 18 * (n : ℚ) + 43
/-- Definitional formula for `halfHornerPolyTimeComplexity`. -/
theorem halfHornerPolyTimeComplexity_def (n : ℕ) :
    halfHornerPolyTimeComplexity n = 18 * (n : ℚ) + 43 := by rfl

/-- For `1 ≤ n`, `halfHornerPolyOpLoop n` equals `halfHornerPolyTimeComplexity n`. -/
theorem halfHornerPolyOpLoop_cast_eq {n : ℕ} (hn : 1 ≤ n) :
    (halfHornerPolyOpLoop n : ℚ) = halfHornerPolyTimeComplexity n := by
  rw [halfHornerPolyOpLoop_def, NumericalAnalysis.hornerOpCount_eq,
    NumericalAnalysis.hornerOpCount_eq]
  have h : 3 * ((2 * n + 2) + 2 * n + 2 * (n - 1)) + 43 = 18 * n + 43 := by omega
  rw [h, halfHornerPolyTimeComplexity_def]; push_cast; ring

/-- Decomposition of `halfHornerPolyTimeComplexity` with $\bar{j} = 3$ and `43` auxiliary ops. -/
theorem halfHornerPolyTimeComplexity_eq_halley_three (n : ℕ) :
    halfHornerPolyTimeComplexity n =
      halfHornerPolyAddCount 3 n + halfHornerPolyMulCount 3 n + 43 := by
  rw [halfHornerPolyTimeComplexity_def, halfHornerPolyAddCount_def, halfHornerPolyMulCount_def]
  push_cast; ring

/-- For `1 ≤ n`, Half-Horner satisfies $T_4(n) < T_2(n)$. -/
theorem halfHornerPolyTimeComplexity_lt_directPolyTimeComplexity_of_one_le {n : ℕ}
    (hn : 1 ≤ n) :
    halfHornerPolyTimeComplexity n < directPolyTimeComplexity n := by
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hsub : directPolyTimeComplexity n - halfHornerPolyTimeComplexity n =
      9 * (n : ℚ) * ((n : ℚ) - 1) / 2 + 3 := by
    rw [directPolyTimeComplexity_def, halfHornerPolyTimeComplexity_def]; ring
  rw [← sub_pos, hsub]
  have h0 : 0 ≤ (n : ℚ) - 1 := sub_nonneg.mpr hn1
  positivity

/-- Benchmarks for Half-Horner polynomial evaluation counts (`n ∈ {3, 7, 10, 30}`). -/
theorem halfHornerPoly_benchmarks (m : ℕ) :
    halfHornerPolyAddCount 0 m = 0 ∧ halfHornerPolyAddCount 3 3 = 30 ∧
      halfHornerPolyAddCount 3 7 = 66 ∧ halfHornerPolyAddCount 3 10 = 93 ∧
      halfHornerPolyAddCount 3 30 = 273 ∧
      halfHornerPolyMulCount 0 m = 0 ∧ halfHornerPolyMulCount 3 3 = 24 ∧
      halfHornerPolyMulCount 3 7 = 60 ∧ halfHornerPolyMulCount 3 10 = 87 ∧
      halfHornerPolyMulCount 3 30 = 267 ∧
      halfHornerPolyTimeComplexity 3 = 97 ∧ halfHornerPolyTimeComplexity 7 = 169 ∧
      halfHornerPolyTimeComplexity 10 = 223 ∧ halfHornerPolyTimeComplexity 30 = 583 := by
  norm_num [halfHornerPolyAddCount_def, halfHornerPolyMulCount_def,
    halfHornerPolyTimeComplexity_def]

/-! ### Section III.B–III.C: Full-Horner ($T_5$) & Modified Shaw–Traub ($T_6$) -/

/-- Full-Horner operation counter (`conference_041818.tex:383-399`, `2 ≤ n`):
initialization (`6`), loop `n - 2` steps (`12 * (n - 2)`), terminal step (`12`), and `10`
iteration-level ops over `3` Halley iterations plus `43` auxiliary operations. -/
def fullHornerPolyOpLoop (n : ℕ) : ℕ := 3 * (6 + 12 * (n - 2) + 12 + 10) + 43
/-- Definitional formula for `fullHornerPolyOpLoop`. -/
theorem fullHornerPolyOpLoop_def (n : ℕ) :
    fullHornerPolyOpLoop n = 3 * (6 + 12 * (n - 2) + 12 + 10) + 43 := by rfl

/-- Linear time complexity $T_5(n) = 36 n + 55$ of Full-Horner polynomial root estimation. -/
def fullHornerPolyTimeComplexity (n : ℕ) : ℚ := 36 * (n : ℚ) + 55
/-- Definitional formula for `fullHornerPolyTimeComplexity`. -/
theorem fullHornerPolyTimeComplexity_def (n : ℕ) :
    fullHornerPolyTimeComplexity n = 36 * (n : ℚ) + 55 := by rfl

/-- For `2 ≤ n`, `fullHornerPolyOpLoop n` equals `fullHornerPolyTimeComplexity n`. -/
theorem fullHornerPolyOpLoop_cast_eq {n : ℕ} (hn : 2 ≤ n) :
    (fullHornerPolyOpLoop n : ℚ) = fullHornerPolyTimeComplexity n := by
  have h : 3 * (6 + 12 * (n - 2) + 12 + 10) + 43 = 36 * n + 55 := by omega
  rw [fullHornerPolyOpLoop_def, h, fullHornerPolyTimeComplexity_def]; push_cast; ring

/-- For every `n : ℕ`, $T_4(n) < T_5(n)$. -/
theorem halfHornerPolyTimeComplexity_lt_fullHornerPolyTimeComplexity (n : ℕ) :
    halfHornerPolyTimeComplexity n < fullHornerPolyTimeComplexity n := by
  rw [halfHornerPolyTimeComplexity_def, fullHornerPolyTimeComplexity_def]; linarith

/-- Benchmarks for `fullHornerPolyTimeComplexity` at `n ∈ {3, 7, 10, 30}`. -/
theorem fullHornerPolyTimeComplexity_benchmarks :
    fullHornerPolyTimeComplexity 3 = 163 ∧ fullHornerPolyTimeComplexity 7 = 307 ∧
      fullHornerPolyTimeComplexity 10 = 415 ∧ fullHornerPolyTimeComplexity 30 = 1135 := by
  norm_num [fullHornerPolyTimeComplexity_def]

/-- Multiplications and divisions per Halley iteration in modified Shaw–Traub
(`conference_041818.tex:437-446`): `n - 1` powers, `n` initial column products, `1` for $T_0^0$,
and `3` output ops. -/
def shawTraubIterMuls (n : ℕ) : ℕ := (n - 1) + n + 1 + 3
/-- Definitional formula for `shawTraubIterMuls`. -/
theorem shawTraubIterMuls_def (n : ℕ) : shawTraubIterMuls n = (n - 1) + n + 1 + 3 := by rfl

/-- Additions/subtractions per Halley iteration in modified Shaw–Traub
(`conference_041818.tex:437-446`): `1` for $T_n^{-1} = a_0 \pm b_k$ and `3n` table
recurrences. -/
def shawTraubIterAdds (n : ℕ) : ℕ := 1 + 3 * n
/-- Definitional formula for `shawTraubIterAdds`. -/
theorem shawTraubIterAdds_def (n : ℕ) : shawTraubIterAdds n = 1 + 3 * n := by rfl

/-- Variable assignments per Halley iteration in modified Shaw–Traub
(`conference_041818.tex:437-446`), after eliminating diagonal copies $T_1^1, T_2^2$:
`n + (n + 1) + 1 + 3n + 3 = 5n + 5`. -/
def shawTraubIterAssigns (n : ℕ) : ℕ := n + (n + 1) + 1 + 3 * n + 3
/-- Definitional formula for `shawTraubIterAssigns`. -/
theorem shawTraubIterAssigns_def (n : ℕ) :
    shawTraubIterAssigns n = n + (n + 1) + 1 + 3 * n + 3 := by rfl

/-- Loop operation counter for modified Shaw–Traub (`conference_041818.tex:437-446`) over `3`
Halley iterations plus `43` auxiliary operations. -/
def shawTraubPolyOpLoop (n : ℕ) : ℕ :=
  3 * (shawTraubIterMuls n + shawTraubIterAdds n + shawTraubIterAssigns n) + 43
/-- Definitional formula for `shawTraubPolyOpLoop`. -/
theorem shawTraubPolyOpLoop_def (n : ℕ) :
    shawTraubPolyOpLoop n =
      3 * (shawTraubIterMuls n + shawTraubIterAdds n + shawTraubIterAssigns n) + 43 := by rfl

/-- Linear time complexity $T_6(n) = 30 n + 70$ of modified Shaw–Traub evaluation. -/
def shawTraubPolyTimeComplexity (n : ℕ) : ℚ := 30 * (n : ℚ) + 70
/-- Definitional formula for `shawTraubPolyTimeComplexity`. -/
theorem shawTraubPolyTimeComplexity_def (n : ℕ) :
    shawTraubPolyTimeComplexity n = 30 * (n : ℚ) + 70 := by rfl

/-- For `1 ≤ n`, `shawTraubPolyOpLoop n` equals `shawTraubPolyTimeComplexity n`. -/
theorem shawTraubPolyOpLoop_cast_eq {n : ℕ} (hn : 1 ≤ n) :
    (shawTraubPolyOpLoop n : ℚ) = shawTraubPolyTimeComplexity n := by
  rw [shawTraubPolyOpLoop_def, shawTraubIterMuls_def, shawTraubIterAdds_def,
    shawTraubIterAssigns_def]
  have h : 3 * (((n - 1) + n + 1 + 3) + (1 + 3 * n) + (n + (n + 1) + 1 + 3 * n + 3)) + 43 =
      30 * n + 70 := by omega
  rw [h, shawTraubPolyTimeComplexity_def]; push_cast; ring

/-- For every `n : ℕ`, $T_4(n) < T_6(n)$. -/
theorem halfHornerPolyTimeComplexity_lt_shawTraubPolyTimeComplexity (n : ℕ) :
    halfHornerPolyTimeComplexity n < shawTraubPolyTimeComplexity n := by
  rw [halfHornerPolyTimeComplexity_def, shawTraubPolyTimeComplexity_def]; linarith

/-- For every `3 ≤ n`, $T_6(n) < T_5(n)$. -/
theorem shawTraubPolyTimeComplexity_lt_fullHornerPolyTimeComplexity_of_three_le {n : ℕ}
    (hn : 3 ≤ n) :
    shawTraubPolyTimeComplexity n < fullHornerPolyTimeComplexity n := by
  have hn3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [shawTraubPolyTimeComplexity_def, fullHornerPolyTimeComplexity_def]; linarith

/-- Benchmarks for `shawTraubPolyTimeComplexity` at `n ∈ {3, 7, 10, 30}`. -/
theorem shawTraubPolyTimeComplexity_benchmarks :
    shawTraubPolyTimeComplexity 3 = 160 ∧ shawTraubPolyTimeComplexity 7 = 280 ∧
      shawTraubPolyTimeComplexity 10 = 370 ∧ shawTraubPolyTimeComplexity 30 = 970 := by
  norm_num [shawTraubPolyTimeComplexity_def]

end Papers.arxiv_2105_00126

end
