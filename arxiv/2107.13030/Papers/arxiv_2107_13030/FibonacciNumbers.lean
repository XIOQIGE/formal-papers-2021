module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "One level summations for
   powers of Fibonacci and Lucas polynomials", arXiv:2107.13030 (v1),
   https://arxiv.org/abs/2107.13030. Original paper copyright (c) 2021 Helmut Prodinger, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Positivity

/-!
# Generating Functions and Single-Level Summations for Fibonacci and Lucas Numbers

This module formalizes the generating-function identities, classical binomial coefficient sums,
Kuhapatanakul's double-sum identity for `F_{n + 1} ^ 2`, and Prodinger's linearizations and
single-sum identities for `F_n ^ 2`, `L_n`, and `F_n ^ 3` from Section 1 of Helmut Prodinger,
*One level summations for powers of Fibonacci and Lucas polynomials* (arXiv:2107.13030v1).

## Main declarations

* Generating function of the Fibonacci sequence:
  * `Papers.arxiv_2107_13030.isUnit_one_sub_X_sub_X_sq`,
    `Papers.arxiv_2107_13030.fibPowerSeries_mul_one_sub`,
    `Papers.arxiv_2107_13030.fibPowerSeries_eq_X_mul_inv`: formal power series rational generating
    function `(∑ F_n X ^ n) * (1 - X - X ^ 2) = X` and inverse representation over any commutative
    ring.
  * `Papers.arxiv_2107_13030.summable_fib_mul_pow`,
    `Papers.arxiv_2107_13030.summable_add_sq_pow`,
    `Papers.arxiv_2107_13030.summable_pow_succ_mul_one_add_pow`,
    `Papers.arxiv_2107_13030.one_sub_sub_sq_ne_zero`: convergence and non-vanishing denominator on
    `{z : ℝ | |z| + z ^ 2 < 1}`.
  * `Papers.arxiv_2107_13030.tsum_fib_mul_pow`,
    `Papers.arxiv_2107_13030.div_one_sub_sub_sq_eq_mul_tsum`,
    `Papers.arxiv_2107_13030.mul_tsum_add_sq_eq_tsum_pow_succ_mul`,
    `Papers.arxiv_2107_13030.fib_generating_function_chain`,
    `Papers.arxiv_2107_13030.tsum_fib_mul_pow_one_third`: analytic generating function chain over
    `ℝ` and concrete evaluation at `z = 1 / 3`.
* Classical binomial coefficient sums for `F_{n + 1}`:
  * `Papers.arxiv_2107_13030.fib_succ_eq_tsum_coeff`,
    `Papers.arxiv_2107_13030.fib_succ_eq_sum_coeff_one_add_X_pow`,
    `Papers.arxiv_2107_13030.fib_succ_eq_sum_choose_sub`,
    `Papers.arxiv_2107_13030.fib_succ_eq_sum_sub_choose`.
* Kuhapatanakul's double-sum formula for `F_{n + 1} ^ 2`:
  * `Papers.arxiv_2107_13030.fib_succ_sq_eq_double_sum`.
* Linearizations and single-sum formulas for `F_n ^ 2`, `L_n`, and `F_n ^ 3`:
  * `Papers.arxiv_2107_13030.fib_sq_eq_linear_fib`,
    `Papers.arxiv_2107_13030.fib_sq_eq_lucas_div_five`,
    `Papers.arxiv_2107_13030.fib_sq_eq_lucas_div_five_of_one_le`,
    `Papers.arxiv_2107_13030.lucas_eq_sum_div_choose`,
    `Papers.arxiv_2107_13030.fib_sq_eq_single_sum`,
    `Papers.arxiv_2107_13030.fib_cube_eq_linear_fib`,
    `Papers.arxiv_2107_13030.fib_cube_eq_single_sum`.

## Source correspondence

* `main.tex` (`arXiv:2107.13030v1`, Section 1, lines 90–129):
  * Lines 90–93 (generating function of Fibonacci numbers):
    `Papers.arxiv_2107_13030.isUnit_one_sub_X_sub_X_sq`,
    `Papers.arxiv_2107_13030.fibPowerSeries_mul_one_sub`,
    `Papers.arxiv_2107_13030.fibPowerSeries_eq_X_mul_inv`,
    `Papers.arxiv_2107_13030.summable_fib_mul_pow`,
    `Papers.arxiv_2107_13030.summable_add_sq_pow`,
    `Papers.arxiv_2107_13030.summable_pow_succ_mul_one_add_pow`,
    `Papers.arxiv_2107_13030.one_sub_sub_sq_ne_zero`,
    `Papers.arxiv_2107_13030.tsum_fib_mul_pow`,
    `Papers.arxiv_2107_13030.div_one_sub_sub_sq_eq_mul_tsum`,
    `Papers.arxiv_2107_13030.mul_tsum_add_sq_eq_tsum_pow_succ_mul`,
    `Papers.arxiv_2107_13030.fib_generating_function_chain`,
    `Papers.arxiv_2107_13030.tsum_fib_mul_pow_one_third`.
  * Lines 94–97 (coefficient comparison for `F_{n + 1}`):
    `Papers.arxiv_2107_13030.fib_succ_eq_tsum_coeff`,
    `Papers.arxiv_2107_13030.fib_succ_eq_sum_coeff_one_add_X_pow`,
    `Papers.arxiv_2107_13030.fib_succ_eq_sum_choose_sub`,
    `Papers.arxiv_2107_13030.fib_succ_eq_sum_sub_choose`.
  * Lines 100–103 (Kuhapatanakul's double sum for `F_{n + 1} ^ 2`):
    `Papers.arxiv_2107_13030.fib_succ_sq_eq_double_sum`.
  * Lines 107–119 (linearization of `F_n ^ 2`, Lucas single sum, and single sum for `F_n ^ 2`):
    `Papers.arxiv_2107_13030.fib_sq_eq_linear_fib`,
    `Papers.arxiv_2107_13030.fib_sq_eq_lucas_div_five`,
    `Papers.arxiv_2107_13030.fib_sq_eq_lucas_div_five_of_one_le`,
    `Papers.arxiv_2107_13030.lucas_eq_sum_div_choose`,
    `Papers.arxiv_2107_13030.fib_sq_eq_single_sum`.
  * Lines 120–128 (linearization and single sum for `F_n ^ 3`):
    `Papers.arxiv_2107_13030.fib_cube_eq_linear_fib`,
    `Papers.arxiv_2107_13030.fib_cube_eq_single_sum`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_13030

open scoped Polynomial PowerSeries

section PowerSeries

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, the denominator `1 - X - X ^ 2` of the Fibonacci generating
series is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_X_sub_X_sq :
    IsUnit (1 - PowerSeries.X - PowerSeries.X ^ 2 : R⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [sq]

/-- Formal power series recurrence identity `(∑_{n ≥ 0} F_n X ^ n) * (1 - X - X ^ 2) = X` over any
commutative ring `R`. -/
theorem fibPowerSeries_mul_one_sub :
    (PowerSeries.mk fun n ↦ (Nat.fib n : R)) * (1 - PowerSeries.X - PowerSeries.X ^ 2) =
      PowerSeries.X := by
  rw [mul_sub, mul_sub, mul_one, sq, ← mul_assoc]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_X]
      rw [ite_eq_right (by omega), show m + 1 + 1 = m + 2 from rfl, Nat.fib_add_two]
      push_cast
      ring

/-- Rational formal power series representation `∑_{n ≥ 0} F_n X ^ n = X * (1 - X - X ^ 2)⁻¹` over
any commutative ring `R`. -/
theorem fibPowerSeries_eq_X_mul_inv :
    (PowerSeries.mk fun n ↦ (Nat.fib n : R)) =
      (PowerSeries.X : R⟦X⟧) * ↑(isUnit_one_sub_X_sub_X_sq (R := R)).unit⁻¹ := by
  set u := (isUnit_one_sub_X_sub_X_sq (R := R)).unit
  have hu : (u : R⟦X⟧) = 1 - PowerSeries.X - PowerSeries.X ^ 2 := IsUnit.unit_spec _
  calc
    (PowerSeries.mk fun n ↦ (Nat.fib n : R))
      = (PowerSeries.mk fun n ↦ (Nat.fib n : R)) * ((u : R⟦X⟧) * (↑u⁻¹ : R⟦X⟧)) := by simp
    _ = ((PowerSeries.mk fun n ↦ (Nat.fib n : R)) * (u : R⟦X⟧)) * (↑u⁻¹ : R⟦X⟧) := by
        rw [mul_assoc]
    _ = (PowerSeries.X : R⟦X⟧) * (↑u⁻¹ : R⟦X⟧) := by rw [hu, fibPowerSeries_mul_one_sub]

end PowerSeries

section AnalyticGeneratingFunction

private lemma one_sub_sub_sq_mul_sum_fib_range (z : ℝ) (N : ℕ) :
    (1 - z - z ^ 2) * (∑ n ∈ Finset.range (N + 1), (Nat.fib n : ℝ) * z ^ n) =
      z - (Nat.fib (N + 1) : ℝ) * z ^ (N + 1) - (Nat.fib N : ℝ) * z ^ (N + 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, show N + 1 + 1 = N + 2 from rfl, Nat.fib_add_two]
    push_cast
    ring

/-- For `z : ℝ` satisfying `|z| + z ^ 2 < 1`, the denominator `1 - z - z ^ 2` is nonzero. -/
theorem one_sub_sub_sq_ne_zero {z : ℝ} (hz : |z| + z ^ 2 < 1) :
    1 - z - z ^ 2 ≠ 0 := by
  have hle : z ≤ |z| := le_abs_self z
  linarith

/-- For `z : ℝ` satisfying `|z| + z ^ 2 < 1`, the Fibonacci power series `∑_{n ≥ 0} F_n z ^ n`
converges in `ℝ`. -/
theorem summable_fib_mul_pow {z : ℝ} (hz : |z| + z ^ 2 < 1) :
    Summable (fun n : ℕ ↦ (Nat.fib n : ℝ) * z ^ n) := by
  set r : ℝ := |z|
  have hr0 : 0 ≤ r := abs_nonneg z
  have hr_pos : 0 < 1 - r - r ^ 2 := by
    have hrsq : r ^ 2 = z ^ 2 := sq_abs z
    linarith
  have hnorm_sum : Summable (fun n : ℕ ↦ (Nat.fib n : ℝ) * r ^ n) := by
    refine summable_of_sum_range_le (c := r / (1 - r - r ^ 2)) (fun n ↦ by positivity) ?_
    intro N
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact div_nonneg hr0 hr_pos.le
    | succ N =>
      rw [le_div_iff₀' hr_pos, one_sub_sub_sq_mul_sum_fib_range]
      have h1 : 0 ≤ (Nat.fib (N + 1) : ℝ) * r ^ (N + 1) := by positivity
      have h2 : 0 ≤ (Nat.fib N : ℝ) * r ^ (N + 2) := by positivity
      linarith
  refine Summable.of_norm ?_
  refine hnorm_sum.congr fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]

/-- For `z : ℝ` satisfying `|z| + z ^ 2 < 1`, the geometric series `∑_{k ≥ 0} (z + z ^ 2) ^ k`
converges in `ℝ`. -/
theorem summable_add_sq_pow {z : ℝ} (hz : |z| + z ^ 2 < 1) :
    Summable (fun k : ℕ ↦ (z + z ^ 2) ^ k) := by
  refine summable_geometric_of_abs_lt_one ?_
  calc
    |z + z ^ 2| ≤ |z| + |z ^ 2| := abs_add_le z (z ^ 2)
    _ = |z| + z ^ 2 := by rw [abs_sq]
    _ < 1 := hz

/-- For `z : ℝ` satisfying `|z| + z ^ 2 < 1`, the series `∑_{k ≥ 0} z ^ (k + 1) * (1 + z) ^ k`
converges in `ℝ`. -/
theorem summable_pow_succ_mul_one_add_pow {z : ℝ} (hz : |z| + z ^ 2 < 1) :
    Summable (fun k : ℕ ↦ z ^ (k + 1) * (1 + z) ^ k) := by
  refine ((summable_add_sq_pow hz).mul_left z).congr fun k ↦ ?_
  have hmul : z + z ^ 2 = z * (1 + z) := by ring
  rw [hmul, mul_pow]
  ring

/-- Analytic generating function evaluation `∑'_{n ≥ 0} F_n z ^ n = z / (1 - z - z ^ 2)` for every
real `z` satisfying `|z| + z ^ 2 < 1`. -/
theorem tsum_fib_mul_pow {z : ℝ} (hz : |z| + z ^ 2 < 1) :
    (∑' n : ℕ, (Nat.fib n : ℝ) * z ^ n) = z / (1 - z - z ^ 2) := by
  have hsum := summable_fib_mul_pow hz
  have hne := one_sub_sub_sq_ne_zero hz
  have ht0 := hsum.tendsto_atTop_zero
  have ht1 : Filter.Tendsto (fun N : ℕ ↦ (Nat.fib (N + 1) : ℝ) * z ^ (N + 1))
      Filter.atTop (nhds 0) :=
    ht0.comp (Filter.tendsto_add_atTop_nat 1)
  have ht2 : Filter.Tendsto (fun N : ℕ ↦ (Nat.fib N : ℝ) * z ^ (N + 2))
      Filter.atTop (nhds 0) := by
    have hmul : (fun N : ℕ ↦ (Nat.fib N : ℝ) * z ^ (N + 2)) =
        fun N : ℕ ↦ ((Nat.fib N : ℝ) * z ^ N) * z ^ 2 := by
      ext N
      ring
    rw [hmul, show (0 : ℝ) = 0 * z ^ 2 by ring]
    exact ht0.mul_const (z ^ 2)
  have hlhs : Filter.Tendsto
      (fun N : ℕ ↦ (1 - z - z ^ 2) * ∑ n ∈ Finset.range (N + 1), (Nat.fib n : ℝ) * z ^ n)
      Filter.atTop (nhds ((1 - z - z ^ 2) * ∑' n : ℕ, (Nat.fib n : ℝ) * z ^ n)) :=
    (hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).const_mul (1 - z - z ^ 2)
  have hrhs : Filter.Tendsto
      (fun N : ℕ ↦ (1 - z - z ^ 2) * ∑ n ∈ Finset.range (N + 1), (Nat.fib n : ℝ) * z ^ n)
      Filter.atTop (nhds z) := by
    simp_rw [one_sub_sub_sq_mul_sum_fib_range]
    simpa using (tendsto_const_nhds.sub ht1).sub ht2
  have heq : (1 - z - z ^ 2) * (∑' n : ℕ, (Nat.fib n : ℝ) * z ^ n) = z :=
    tendsto_nhds_unique hlhs hrhs
  rw [eq_div_iff hne]
  linarith

/-- Geometric series expansion `z / (1 - z - z ^ 2) = z * ∑'_{k ≥ 0} (z + z ^ 2) ^ k` for every
real `z` satisfying `|z| + z ^ 2 < 1`. -/
theorem div_one_sub_sub_sq_eq_mul_tsum {z : ℝ} (hz : |z| + z ^ 2 < 1) :
    z / (1 - z - z ^ 2) = z * ∑' k : ℕ, (z + z ^ 2) ^ k := by
  have habs : |z + z ^ 2| < 1 := by
    calc
      |z + z ^ 2| ≤ |z| + |z ^ 2| := abs_add_le z (z ^ 2)
      _ = |z| + z ^ 2 := by rw [abs_sq]
      _ < 1 := hz
  rw [tsum_geometric_of_abs_lt_one habs, sub_sub, div_eq_mul_inv]

/-- Termwise factorization `z * ∑'_{k ≥ 0} (z + z ^ 2) ^ k = ∑'_{k ≥ 0} z ^ (k + 1) * (1 + z) ^ k`
for every real `z` satisfying `|z| + z ^ 2 < 1`. -/
theorem mul_tsum_add_sq_eq_tsum_pow_succ_mul {z : ℝ} (hz : |z| + z ^ 2 < 1) :
    z * (∑' k : ℕ, (z + z ^ 2) ^ k) = ∑' k : ℕ, z ^ (k + 1) * (1 + z) ^ k := by
  have hsum : HasSum (fun k : ℕ ↦ z * (z + z ^ 2) ^ k) (z * ∑' k : ℕ, (z + z ^ 2) ^ k) :=
    (summable_add_sq_pow hz).hasSum.mul_left z
  have hterm : (fun k : ℕ ↦ z * (z + z ^ 2) ^ k) =
      fun k : ℕ ↦ z ^ (k + 1) * (1 + z) ^ k := by
    ext k
    have hmul : z + z ^ 2 = z * (1 + z) := by ring
    rw [hmul, mul_pow]
    ring
  rw [hterm] at hsum
  exact hsum.tsum_eq.symm

/-- Complete three-step analytic generating function chain
`∑'_{n ≥ 0} F_n z ^ n = z / (1 - z - z ^ 2) = z * ∑'_{k ≥ 0} (z + z ^ 2) ^ k =
∑'_{k ≥ 0} z ^ (k + 1) * (1 + z) ^ k` for `|z| + z ^ 2 < 1`. -/
theorem fib_generating_function_chain {z : ℝ} (hz : |z| + z ^ 2 < 1) :
    (∑' n : ℕ, (Nat.fib n : ℝ) * z ^ n) = z / (1 - z - z ^ 2) ∧
      z / (1 - z - z ^ 2) = z * (∑' k : ℕ, (z + z ^ 2) ^ k) ∧
      z * (∑' k : ℕ, (z + z ^ 2) ^ k) = ∑' k : ℕ, z ^ (k + 1) * (1 + z) ^ k :=
  ⟨tsum_fib_mul_pow hz, div_one_sub_sub_sq_eq_mul_tsum hz, mul_tsum_add_sq_eq_tsum_pow_succ_mul hz⟩

/-- Concrete evaluation `∑'_{n ≥ 0} F_n * (1 / 3) ^ n = 3 / 5` on the convergence domain
`|z| + z ^ 2 < 1`. -/
theorem tsum_fib_mul_pow_one_third :
    (∑' n : ℕ, (Nat.fib n : ℝ) * (1 / 3 : ℝ) ^ n) = 3 / 5 := by
  have hz : |(1 / 3 : ℝ)| + (1 / 3 : ℝ) ^ 2 < 1 := by norm_num
  rw [tsum_fib_mul_pow hz]
  norm_num

end AnalyticGeneratingFunction

section BinomialSums

/-- Classical antidiagonal binomial sum `F_{n + 1} = ∑_{k = 0}^n k.choose (n - k)`. -/
theorem fib_succ_eq_sum_choose_sub (n : ℕ) :
    Nat.fib (n + 1) = ∑ k ∈ Finset.range (n + 1), k.choose (n - k) := by
  rw [Nat.fib_succ_eq_sum_choose,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ i.choose j)]

/-- Unshifted coefficient extraction identity
`F_{n + 1} = ∑_{k = 0}^n [X ^ (n - k)] ((1 + X) ^ k)` in `ℕ[X]`. -/
theorem fib_succ_eq_sum_coeff_one_add_X_pow (n : ℕ) :
    Nat.fib (n + 1) =
      ∑ k ∈ Finset.range (n + 1), ((1 + Polynomial.X : ℕ[X]) ^ k).coeff (n - k) := by
  rw [fib_succ_eq_sum_choose_sub]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_one_add_X_pow, Nat.cast_id]

/-- Coefficient extraction identity
`F_{n + 1} = ∑'_{k ≥ 0} [X ^ (n + 1)] (X ^ (k + 1) * (1 + X) ^ k)` in `ℕ[X]`. -/
theorem fib_succ_eq_tsum_coeff (n : ℕ) :
    Nat.fib (n + 1) =
      ∑' k : ℕ, ((Polynomial.X : ℕ[X]) ^ (k + 1) * (1 + Polynomial.X) ^ k).coeff (n + 1) := by
  rw [fib_succ_eq_sum_choose_sub, tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.succ_le_succ hkn), Nat.succ_sub_succ_eq_sub,
      Polynomial.coeff_one_add_X_pow, Nat.cast_id]
  · intro k hk
    have hkn : ¬ k + 1 ≤ n + 1 := by
      simp only [Finset.mem_range] at hk
      omega
    rw [Polynomial.coeff_X_pow_mul', ite_eq_right hkn]

/-- Single-sum binomial formula `F_{n + 1} = ∑_{i = 0}^{⌊n / 2⌋} (n - i).choose i`. -/
theorem fib_succ_eq_sum_sub_choose (n : ℕ) :
    Nat.fib (n + 1) = ∑ i ∈ Finset.range (n / 2 + 1), (n - i).choose i := by
  rw [fib_succ_eq_sum_choose_sub, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have hrefl :
      ∑ i ∈ Finset.range (n + 1), (n - i).choose (n - (n - i)) =
        ∑ i ∈ Finset.range (n + 1), (n - i).choose i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.sub_sub_self hin]
  rw [hrefl]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
  intro i hi hni
  simp only [Finset.mem_range] at hi hni
  exact Nat.choose_eq_zero_of_lt (by omega)

end BinomialSums

section KuhapatanakulDoubleSum

private def kuhapatanakulSeq (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m / 3 + 1), ∑ j ∈ Finset.range (i + 1),
    i.choose j * (m - 2 * i - j).choose i

private def kuhapatanakulTerm (m i j : ℕ) : ℕ :=
  if 2 * i + j ≤ m then i.choose j * (m - 2 * i - j).choose i else 0

private def kuhapatanakulSum (m A B : ℕ) : ℕ :=
  ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, kuhapatanakulTerm m i j

private lemma kuhapatanakulTerm_eq_zero_of_lt_j (m i j : ℕ) (hij : i < j) :
    kuhapatanakulTerm m i j = 0 := by
  simp [kuhapatanakulTerm, Nat.choose_eq_zero_of_lt hij]

private lemma kuhapatanakulTerm_eq_zero_of_div_three_lt (m i j : ℕ) (hi : m / 3 < i) :
    kuhapatanakulTerm m i j = 0 := by
  by_cases hle : 2 * i + j ≤ m
  · have hlt : m - 2 * i - j < i := by omega
    simp [kuhapatanakulTerm, hle, Nat.choose_eq_zero_of_lt hlt]
  · simp [kuhapatanakulTerm, hle]

private lemma kuhapatanakulSeq_eq_sum {m A B : ℕ} (hA : m / 3 + 1 ≤ A) (hB : m / 3 + 1 ≤ B) :
    kuhapatanakulSeq m = kuhapatanakulSum m A B := by
  unfold kuhapatanakulSeq kuhapatanakulSum
  have houter :
      ∑ i ∈ Finset.range (m / 3 + 1), ∑ j ∈ Finset.range B, kuhapatanakulTerm m i j =
        ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, kuhapatanakulTerm m i j := by
    refine Finset.sum_subset (Finset.range_mono hA) fun i _ hni ↦ ?_
    have hi : m / 3 < i := by
      simp only [Finset.mem_range] at hni
      omega
    exact Finset.sum_eq_zero fun j _ ↦ kuhapatanakulTerm_eq_zero_of_div_three_lt m i j hi
  rw [← houter]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m / 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hinner :
      ∑ j ∈ Finset.range (i + 1), kuhapatanakulTerm m i j =
        ∑ j ∈ Finset.range B, kuhapatanakulTerm m i j := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnj ↦ ?_
    have hij : i < j := by
      simp only [Finset.mem_range] at hnj
      omega
    exact kuhapatanakulTerm_eq_zero_of_lt_j m i j hij
  rw [← hinner]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hle : 2 * i + j ≤ m := by omega
  simp [kuhapatanakulTerm, hle]

private lemma kuhapatanakulTerm_add_four_zero (m j : ℕ) :
    kuhapatanakulTerm (m + 4) 0 j = kuhapatanakulTerm (m + 3) 0 j := by
  cases j with
  | zero => simp [kuhapatanakulTerm]
  | succ j => simp [kuhapatanakulTerm]

private lemma kuhapatanakulTerm_add_four_succ_zero (m i : ℕ) :
    kuhapatanakulTerm (m + 4) (i + 1) 0 =
      kuhapatanakulTerm (m + 3) (i + 1) 0 + kuhapatanakulTerm (m + 1) i 0 := by
  by_cases h3 : 2 * (i + 1) ≤ m + 3
  · have h4 : 2 * (i + 1) ≤ m + 4 := by omega
    have h1 : 2 * i ≤ m + 1 := by omega
    have hsub : m + 4 - 2 * (i + 1) = (m + 3 - 2 * (i + 1)) + 1 := by omega
    have hsub1 : m + 1 - 2 * i = m + 3 - 2 * (i + 1) := by omega
    simp only [kuhapatanakulTerm, add_zero, Nat.sub_zero, h4, h3, h1, ↓reduceIte,
      Nat.choose_zero_right, one_mul]
    rw [hsub, hsub1, Nat.choose_succ_succ, add_comm]
  · by_cases h4 : 2 * (i + 1) ≤ m + 4
    · have heq : 2 * (i + 1) = m + 4 := by omega
      have h1 : ¬ 2 * i ≤ m + 1 := by omega
      simp [kuhapatanakulTerm, h1, heq]
    · have h1 : ¬ 2 * i ≤ m + 1 := by omega
      simp [kuhapatanakulTerm, h4, h3, h1]

private lemma kuhapatanakulTerm_add_four_succ_succ (m i j : ℕ) :
    kuhapatanakulTerm (m + 4) (i + 1) (j + 1) =
      kuhapatanakulTerm (m + 3) (i + 1) (j + 1) +
        kuhapatanakulTerm (m + 1) i (j + 1) +
        kuhapatanakulTerm m i j := by
  by_cases h3 : 2 * (i + 1) + (j + 1) ≤ m + 3
  · have h4 : 2 * (i + 1) + (j + 1) ≤ m + 4 := by omega
    have h1 : 2 * i + (j + 1) ≤ m + 1 := by omega
    have h0 : 2 * i + j ≤ m := by omega
    set r := m + 3 - 2 * (i + 1) - (j + 1)
    have hr4 : m + 4 - 2 * (i + 1) - (j + 1) = r + 1 := by omega
    have hr1 : m + 1 - 2 * i - (j + 1) = r := by omega
    have hr0 : m - 2 * i - j = r := by omega
    simp only [kuhapatanakulTerm, h4, h3, h1, h0, ↓reduceIte, hr4, hr1, hr0]
    rw [Nat.choose_succ_succ r i, Nat.choose_succ_succ i j]
    ring
  · by_cases h4 : 2 * (i + 1) + (j + 1) ≤ m + 4
    · have hsub : m + 4 - 2 * (i + 1) - (j + 1) = 0 := by omega
      have h1 : ¬ 2 * i + (j + 1) ≤ m + 1 := by omega
      have h0 : ¬ 2 * i + j ≤ m := by omega
      simp [kuhapatanakulTerm, h4, h3, h1, h0, hsub]
    · have h1 : ¬ 2 * i + (j + 1) ≤ m + 1 := by omega
      have h0 : ¬ 2 * i + j ≤ m := by omega
      simp [kuhapatanakulTerm, h4, h3, h1, h0]

private lemma kuhapatanakulSeq_add_four (m : ℕ) :
    kuhapatanakulSeq (m + 4) =
      kuhapatanakulSeq (m + 3) + kuhapatanakulSeq (m + 1) + kuhapatanakulSeq m := by
  rw [kuhapatanakulSeq_eq_sum (m := m + 4) (A := m + 5) (B := m + 5) (by omega) (by omega),
    kuhapatanakulSeq_eq_sum (m := m + 3) (A := m + 5) (B := m + 5) (by omega) (by omega),
    kuhapatanakulSeq_eq_sum (m := m + 1) (A := m + 4) (B := m + 5) (by omega) (by omega),
    kuhapatanakulSeq_eq_sum (m := m) (A := m + 4) (B := m + 4) (by omega) (by omega)]
  unfold kuhapatanakulSum
  conv_lhs =>
    rw [Finset.sum_range_succ' (fun i ↦ ∑ j ∈ Finset.range (m + 5),
      kuhapatanakulTerm (m + 4) i j) (m + 4)]
  conv_rhs =>
    rw [Finset.sum_range_succ' (fun i ↦ ∑ j ∈ Finset.range (m + 5),
      kuhapatanakulTerm (m + 3) i j) (m + 4)]
  simp_rw [kuhapatanakulTerm_add_four_zero]
  have hrow : ∀ i : ℕ,
      ∑ j ∈ Finset.range (m + 5), kuhapatanakulTerm (m + 4) (i + 1) j =
        (∑ j ∈ Finset.range (m + 5), kuhapatanakulTerm (m + 3) (i + 1) j) +
          (∑ j ∈ Finset.range (m + 5), kuhapatanakulTerm (m + 1) i j) +
          (∑ j ∈ Finset.range (m + 4), kuhapatanakulTerm m i j) := by
    intro i
    rw [Finset.sum_range_succ' _ (m + 4), Finset.sum_range_succ' _ (m + 4),
      Finset.sum_range_succ' _ (m + 4), kuhapatanakulTerm_add_four_succ_zero]
    simp_rw [kuhapatanakulTerm_add_four_succ_succ, Finset.sum_add_distrib]
    omega
  simp_rw [hrow, Finset.sum_add_distrib]
  omega

private def fibProdParity (m : ℕ) : ℕ :=
  if m % 2 = 0 then Nat.fib (m / 2 + 1) ^ 2 else Nat.fib (m / 2 + 1) * Nat.fib (m / 2 + 2)

private lemma fibProdParity_add_four (m : ℕ) :
    fibProdParity (m + 4) =
      fibProdParity (m + 3) + fibProdParity (m + 1) + fibProdParity m := by
  unfold fibProdParity
  by_cases hm : m % 2 = 0
  · set k := m / 2
    have h0 : (m + 4) % 2 = 0 := by omega
    have h3 : (m + 3) % 2 ≠ 0 := by omega
    have h1 : (m + 1) % 2 ≠ 0 := by omega
    have hd4 : (m + 4) / 2 = k + 2 := by omega
    have hd3 : (m + 3) / 2 = k + 1 := by omega
    have hd1 : (m + 1) / 2 = k := by omega
    simp only [h0, hm, h3, h1, ↓reduceIte, hd4, hd3, hd1]
    have hf3 : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hf2 : Nat.fib (k + 1 + 1) = Nat.fib (k + 2) := rfl
    rw [hf2, hf3]
    ring
  · set k := m / 2
    have h0 : (m + 4) % 2 ≠ 0 := by omega
    have h3 : (m + 3) % 2 = 0 := by omega
    have h1 : (m + 1) % 2 = 0 := by omega
    have hd4 : (m + 4) / 2 = k + 2 := by omega
    have hd3 : (m + 3) / 2 = k + 2 := by omega
    have hd1 : (m + 1) / 2 = k + 1 := by omega
    simp only [h0, hm, h3, h1, ↓reduceIte, hd4, hd3, hd1]
    have hf4 : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    have hf3 : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hf2 : Nat.fib (k + 1 + 1) = Nat.fib (k + 2) := rfl
    rw [hf4, hf3, hf2]
    ring

private lemma kuhapatanakulSeq_eq_fibProdParity (m : ℕ) :
    kuhapatanakulSeq m = fibProdParity m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | m + 4 =>
      rw [kuhapatanakulSeq_add_four, fibProdParity_add_four, ih (m + 3) (by omega),
        ih (m + 1) (by omega), ih m (by omega)]

/-- Kuhapatanakul's double-sum formula
`F_{n + 1} ^ 2 = ∑_{0 ≤ j ≤ i ≤ 2n / 3} i.choose j * (2n - 2i - j).choose i`. -/
theorem fib_succ_sq_eq_double_sum (n : ℕ) :
    Nat.fib (n + 1) ^ 2 =
      ∑ i ∈ Finset.range (2 * n / 3 + 1), ∑ j ∈ Finset.range (i + 1),
        i.choose j * (2 * n - 2 * i - j).choose i := by
  have h := (kuhapatanakulSeq_eq_fibProdParity (2 * n)).symm
  simpa [kuhapatanakulSeq, fibProdParity] using h

end KuhapatanakulDoubleSum

section SquaresAndLucas

/-- Linearization of squared Fibonacci numbers
`F_n ^ 2 = (2 / 5) * F_{2(n + 1)} - (3 / 5) * F_{2n} - (2 / 5) * (-1) ^ n` over `ℚ`. -/
theorem fib_sq_eq_linear_fib (n : ℕ) :
    (Nat.fib n : ℚ) ^ 2 =
      (2 / 5 : ℚ) * Nat.fib (2 * (n + 1)) - (3 / 5 : ℚ) * Nat.fib (2 * n) -
        (2 / 5 : ℚ) * (-1) ^ n := by
  have hf2n2 : (Nat.fib (2 * (n + 1)) : ℚ) =
      (Nat.fib (n + 1) : ℚ) * (2 * Nat.fib n + Nat.fib (n + 1)) := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega]
    exact_mod_cast Nat.fib_two_mul_add_two n
  have hle : Nat.fib n ≤ 2 * Nat.fib (n + 1) := by
    have hmono := Nat.fib_le_fib_succ (n := n)
    omega
  have hf2n : (Nat.fib (2 * n) : ℚ) =
      (Nat.fib n : ℚ) * (2 * Nat.fib (n + 1) - Nat.fib n) := by
    have hnat := Nat.fib_two_mul n
    have hq := congrArg (Nat.cast (R := ℚ)) hnat
    rwa [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat] at hq
  have hcass : ((Nat.fib n : ℚ) + Nat.fib (n + 1)) * Nat.fib n - (Nat.fib (n + 1) : ℚ) ^ 2 =
      -((-1 : ℚ) ^ n) := by
    have hc := congrArg (Int.cast (R := ℚ)) (Nat.fib_add_two_mul_fib_sub_sq n)
    rw [Nat.fib_add_two] at hc
    push_cast at hc
    have hpow1 : (-1 : ℚ) ^ (n + 1) = -((-1 : ℚ) ^ n) := by
      rw [pow_succ]
      ring
    rw [hpow1] at hc
    linarith
  have hpow : (-1 : ℚ) ^ n =
      (Nat.fib (n + 1) : ℚ) ^ 2 - ((Nat.fib n : ℚ) + Nat.fib (n + 1)) * Nat.fib n := by
    linarith
  rw [hf2n2, hf2n, hpow]
  ring

/-- Representation of squared Fibonacci numbers via even-indexed Lucas numbers
`F_n ^ 2 = L_{2n} / 5 + 2 * (-1) ^ (n - 1) / 5` over `ℚ` for every `n : ℕ`. -/
theorem fib_sq_eq_lucas_div_five (n : ℕ) :
    (Nat.fib n : ℚ) ^ 2 =
      (Nat.lucas (2 * n) : ℚ) / 5 + 2 * (-1 : ℚ) ^ ((n : ℤ) - 1) / 5 := by
  have hnorm : (Nat.lucas n : ℚ) ^ 2 - 5 * (Nat.fib n : ℚ) ^ 2 = 4 * (-1 : ℚ) ^ n := by
    exact_mod_cast Nat.lucas_sq_sub_five_mul_fib_sq n
  have h2n : (Nat.lucas (2 * n) : ℚ) = (Nat.lucas n : ℚ) ^ 2 - 2 * (-1 : ℚ) ^ n := by
    exact_mod_cast Nat.lucas_two_mul_intCast n
  have hzpow : (-1 : ℚ) ^ ((n : ℤ) - 1) = -((-1 : ℚ) ^ n) := by
    have hmul : (-1 : ℚ) ^ ((n : ℤ) - 1) * (-1 : ℚ) = (-1 : ℚ) ^ n := by
      rw [← zpow_add_one₀ (by norm_num : (-1 : ℚ) ≠ 0), sub_add_cancel, zpow_natCast]
    linarith
  rw [hzpow]
  linarith

/-- Representation of squared Fibonacci numbers via even-indexed Lucas numbers
`F_n ^ 2 = L_{2n} / 5 + 2 * (-1) ^ (n - 1) / 5` over `ℚ` for `1 ≤ n`. -/
theorem fib_sq_eq_lucas_div_five_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℚ) ^ 2 =
      (Nat.lucas (2 * n) : ℚ) / 5 + 2 * (-1 : ℚ) ^ (n - 1) / 5 := by
  rw [fib_sq_eq_lucas_div_five n]
  have hsub : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := (Int.ofNat_sub hn).symm
  rw [hsub, zpow_natCast]

/-- Single-sum binomial representation of Lucas numbers
`L_n = ∑_{k = 0}^{⌊n / 2⌋} (n / (n - k)) * (n - k).choose k` over `ℚ` for `1 ≤ n`. -/
theorem lucas_eq_sum_div_choose {n : ℕ} (hn : 1 ≤ n) :
    (Nat.lucas n : ℚ) =
      ∑ k ∈ Finset.range (n / 2 + 1), ((n : ℚ) / (n - k : ℚ)) * (n - k).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero => simp
  | succ r =>
    have hluc : Nat.lucas (r + 1 + 1) = Nat.fib (r + 1) + Nat.fib (r + 3) :=
      Nat.lucas_succ_eq_fib_add_fib_add_two (r + 1)
    rw [hluc, Nat.cast_add, fib_succ_eq_sum_sub_choose r,
      show r + 3 = (r + 2) + 1 from rfl, fib_succ_eq_sum_sub_choose (r + 2)]
    have hdiv : (r + 1 + 1) / 2 = r / 2 + 1 := by omega
    rw [hdiv]
    push_cast
    rw [Finset.sum_range_succ' _ (r / 2 + 1), Finset.sum_range_succ' _ (r / 2 + 1)]
    have hn0 : (r : ℚ) + 1 + 1 ≠ 0 := by positivity
    have hk0 :
        (((r : ℚ) + 1 + 1) / ((r : ℚ) + 1 + 1 - (0 : ℕ))) *
            ((r + 1 + 1 - 0).choose 0 : ℚ) = 1 := by
      simp [div_self hn0]
    rw [hk0]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one]
    have hcomb :
        (∑ k ∈ Finset.range (r / 2 + 1), ((r - k).choose k : ℚ)) +
          ((∑ i ∈ Finset.range (r / 2 + 1), ((r + 2 - (i + 1)).choose (i + 1) : ℚ)) + 1) =
        (∑ j ∈ Finset.range (r / 2 + 1),
          (((r - j).choose j : ℚ) + ((r + 2 - (j + 1)).choose (j + 1) : ℚ))) + 1 := by
      rw [← add_assoc, ← Finset.sum_add_distrib]
    rw [hcomb]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := by
      have hj2 : j < r / 2 + 1 := Finset.mem_range.mp hj
      omega
    have hsub1 : r + 2 - (j + 1) = r - j + 1 := by omega
    have habs : (r - j + 1) * (r - j).choose j = (r - j + 1).choose (j + 1) * (j + 1) :=
      Nat.add_one_mul_choose_eq (r - j) j
    have habsq : ((r - j + 1 : ℕ) : ℚ) * ((r - j).choose j : ℚ) =
        ((r - j + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
      exact_mod_cast habs
    have hden_eq : (r : ℚ) + 1 + 1 - ((j : ℚ) + 1) = ((r - j + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_add, Nat.cast_sub hjr, Nat.cast_one]
      ring
    have hden_ne : ((r - j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hj1 : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by
      push_cast
      rfl
    rw [hsub1, hj1, hden_eq]
    rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hden_ne]
    calc
      ((r : ℚ) + 1 + 1) * ↑((r - j + 1).choose (j + 1))
        = (((r - j + 1 : ℕ) : ℚ) + ((j + 1 : ℕ) : ℚ)) * ↑((r - j + 1).choose (j + 1)) := by
            rw [Nat.cast_add, Nat.cast_sub hjr]
            push_cast
            ring
      _ = ((r - j + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) +
            ↑((r - j + 1).choose (j + 1)) * ↑(r - j + 1) := by ring
      _ = ((r - j + 1 : ℕ) : ℚ) * ↑((r - j).choose j) +
            ↑((r - j + 1).choose (j + 1)) * ↑(r - j + 1) := by rw [← habsq]
      _ = (↑((r - j).choose j) + ↑((r - j + 1).choose (j + 1))) * ↑(r - j + 1) := by ring

/-- Prodinger's single-sum formula for squared Fibonacci numbers
`F_n ^ 2 = (1 / 5) * ∑_{k = 0}^n (2n / (2n - k)) * (2n - k).choose k + 2 * (-1) ^ (n - 1) / 5`
over `ℚ` for `1 ≤ n`. -/
theorem fib_sq_eq_single_sum {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℚ) ^ 2 =
      (1 / 5 : ℚ) *
          (∑ k ∈ Finset.range (n + 1), ((2 * n : ℚ) / (2 * n - k : ℚ)) * (2 * n - k).choose k) +
        2 * (-1 : ℚ) ^ (n - 1) / 5 := by
  have h2n : 1 ≤ 2 * n := by omega
  rw [fib_sq_eq_lucas_div_five_of_one_le hn, lucas_eq_sum_div_choose h2n,
    Nat.mul_div_right n two_pos]
  push_cast
  ring

end SquaresAndLucas

section Cubes

/-- Linearization of cubed Fibonacci numbers
`F_n ^ 3 = (1 / 5) * F_{3n} - (3 / 5) * (-1) ^ n * F_n` over `ℚ`. -/
theorem fib_cube_eq_linear_fib (n : ℕ) :
    (Nat.fib n : ℚ) ^ 3 =
      (1 / 5 : ℚ) * Nat.fib (3 * n) - (3 / 5 : ℚ) * (-1) ^ n * Nat.fib n := by
  cases n with
  | zero => simp
  | succ m =>
    have hf3 : Nat.fib (3 * (m + 1)) =
        Nat.fib (2 * m + 2) * Nat.fib m + Nat.fib (2 * m + 3) * Nat.fib (m + 1) := by
      rw [show 3 * (m + 1) = (2 * m + 2) + m + 1 by omega]
      exact Nat.fib_add (2 * m + 2) m
    have hf2m2 : Nat.fib (2 * m + 2) = Nat.fib (m + 1) * (2 * Nat.fib m + Nat.fib (m + 1)) :=
      Nat.fib_two_mul_add_two m
    have hf2m3 : Nat.fib (2 * m + 3) =
        (Nat.fib m + Nat.fib (m + 1)) ^ 2 + Nat.fib (m + 1) ^ 2 := by
      rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, Nat.fib_two_mul_add_one (m + 1),
        show m + 1 + 1 = m + 2 from rfl, Nat.fib_add_two]
    have hcass : (-1 : ℚ) ^ (m + 1) =
        ((Nat.fib m : ℚ) + Nat.fib (m + 1)) * Nat.fib m - (Nat.fib (m + 1) : ℚ) ^ 2 := by
      have hc := congrArg (Int.cast (R := ℚ)) (Nat.fib_add_two_mul_fib_sub_sq m)
      rw [Nat.fib_add_two] at hc
      push_cast at hc
      linarith
    have hf3q : (Nat.fib (3 * (m + 1)) : ℚ) =
        (Nat.fib (m + 1) : ℚ) * (2 * Nat.fib m + Nat.fib (m + 1)) * Nat.fib m +
          (((Nat.fib m : ℚ) + Nat.fib (m + 1)) ^ 2 + (Nat.fib (m + 1) : ℚ) ^ 2) *
            Nat.fib (m + 1) := by
      rw [hf3, hf2m2, hf2m3]
      push_cast
      ring
    rw [hf3q, hcass]
    ring

/-- Prodinger's single-level binomial summation formula for cubed Fibonacci numbers
`F_n ^ 3 = (1 / 5) * ∑_{i = 0}^{⌊(3n - 1) / 2⌋} (3n - 1 - i).choose i -
(3 / 5) * (-1) ^ n * ∑_{i = 0}^{⌊(n - 1) / 2⌋} (n - 1 - i).choose i` over `ℚ` for `1 ≤ n`. -/
theorem fib_cube_eq_single_sum {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℚ) ^ 3 =
      (1 / 5 : ℚ) *
          (∑ i ∈ Finset.range ((3 * n - 1) / 2 + 1), ((3 * n - 1 - i).choose i : ℚ)) -
        (3 / 5 : ℚ) * (-1) ^ n *
          (∑ i ∈ Finset.range ((n - 1) / 2 + 1), ((n - 1 - i).choose i : ℚ)) := by
  have hf3n : Nat.fib (3 * n) =
      ∑ i ∈ Finset.range ((3 * n - 1) / 2 + 1), (3 * n - 1 - i).choose i := by
    conv_lhs => rw [show 3 * n = (3 * n - 1) + 1 by omega]
    exact fib_succ_eq_sum_sub_choose (3 * n - 1)
  have hfn : Nat.fib n =
      ∑ i ∈ Finset.range ((n - 1) / 2 + 1), (n - 1 - i).choose i := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    exact fib_succ_eq_sum_sub_choose (n - 1)
  rw [fib_cube_eq_linear_fib n, hf3n, hfn]
  push_cast
  ring

end Cubes

end Papers.arxiv_2107_13030

end
