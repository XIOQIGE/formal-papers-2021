module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauseer, "Proof of
   the Bessenrodt--Ono inequality by Induction", arXiv:2108.00191v1,
   https://arxiv.org/abs/2108.00191, DOI: https://doi.org/10.1007/s40993-021-00301-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DArcais
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Two-Colored Partitions and Largest Real Roots of Turán Polynomials

This module formalizes the $x = 2$ ($2$-colored partition) Bessenrodt--Ono inequality via Euler's
divisor-sum recurrence and associated Laguerre / binomial lower bounds, together with the largest
real root theory for the D'Arcais Turán difference polynomials $\Delta_{a, b}(X)$ and its
specialization to the exceptional pair $(a, b) = (6, 4)$ in `arXiv:2108.00191v1`.

## Main declarations

- `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_two_table`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_two_two_two`: exact values of
  `(dArcaisBessenrodtOno ℝ a b).eval 2` for `a, b ∈ {1, 2, 3, 4}`.
- `Papers.arxiv_2108_00191.three_mul_sq_mul_one_add_log_lt_sum_two_pow`: asymptotic dominance of
  the $5$-term binomial lower bound over `3 * a ^ 2 * (1 + log (2 * a))` for `40 ≤ a`.
- `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_two_pos`,
  `Papers.arxiv_2108_00191.eval_dArcais_two_add_lt_mul`: positivity
  `(dArcaisBessenrodtOno ℝ a b).eval 2 > 0` and strict log-superadditivity
  `(dArcais ℝ (a + b)).eval 2 < (dArcais ℝ a).eval 2 * (dArcais ℝ b).eval 2` for `1 ≤ a`, `1 ≤ b`,
  and `5 ≤ a + b`.
- `Papers.arxiv_2108_00191.dArcaisTuranLargestRoot`,
  `Papers.arxiv_2108_00191.dArcaisTuranLargestRoot_def`,
  `Papers.arxiv_2108_00191.zero_mem_dArcaisTuranDelta_zeroSet`,
  `Papers.arxiv_2108_00191.finite_dArcaisTuranDelta_zeroSet`,
  `Papers.arxiv_2108_00191.eval_dArcaisTuranDelta_largestRoot`,
  `Papers.arxiv_2108_00191.le_dArcaisTuranLargestRoot_of_eval_eq_zero`,
  `Papers.arxiv_2108_00191.eval_dArcaisTuranDelta_pos_of_largestRoot_lt`,
  `Papers.arxiv_2108_00191.eval_dArcaisTuranDelta_nonneg_of_largestRoot_le`: largest real root
  $x_{a, b}$ of `dArcaisTuranDelta ℝ a b` and eventual positivity / nonnegativity above $x_{a, b}$
  for `b + 1 < a`.
- `Papers.arxiv_2108_00191.two_lt_dArcaisTuranLargestRoot_six_four`,
  `Papers.arxiv_2108_00191.eval_dArcaisTuranDelta_six_four_nonneg_of_largestRoot_le`: strict bound
  `2 < dArcaisTuranLargestRoot 6 4` and nonnegativity of `(dArcaisTuranDelta ℝ 6 4).eval x` for
  `dArcaisTuranLargestRoot 6 4 ≤ x`.

## Source correspondence

Source file: `main.tex` (`arXiv:2108.00191v1`):
- ``, Eq. `` (lines 235–242):
  `Papers.arxiv_2108_00191.dArcaisTuranLargestRoot`,
  `Papers.arxiv_2108_00191.dArcaisTuranLargestRoot_def`,
  `Papers.arxiv_2108_00191.zero_mem_dArcaisTuranDelta_zeroSet`,
  `Papers.arxiv_2108_00191.finite_dArcaisTuranDelta_zeroSet`,
  `Papers.arxiv_2108_00191.eval_dArcaisTuranDelta_largestRoot`,
  `Papers.arxiv_2108_00191.le_dArcaisTuranLargestRoot_of_eval_eq_zero`,
  `Papers.arxiv_2108_00191.eval_dArcaisTuranDelta_pos_of_largestRoot_lt`,
  `Papers.arxiv_2108_00191.eval_dArcaisTuranDelta_nonneg_of_largestRoot_le`,
  `Papers.arxiv_2108_00191.two_lt_dArcaisTuranLargestRoot_six_four`,
  `Papers.arxiv_2108_00191.eval_dArcaisTuranDelta_six_four_nonneg_of_largestRoot_le`.
- Section 3.2 (lines 629–680, Eq. ``):
  `Papers.arxiv_2108_00191.three_mul_sq_mul_one_add_log_lt_sum_two_pow`,
  `Papers.arxiv_2108_00191.sum_two_pow_lt_three_mul_sq_mul_one_add_log_fifteen`,
  `Papers.arxiv_2108_00191.sum_two_pow_lt_three_mul_sq_mul_one_add_log_thirty_nine`,
  `Papers.arxiv_2108_00191.three_mul_sq_mul_one_add_log_lt_eval_dArcais_two`,
  `Papers.arxiv_2108_00191.eval_dArcais_two_lt_three_mul_sq_mul_one_add_log_fifteen`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_two_pos`,
  `Papers.arxiv_2108_00191.eval_dArcais_two_add_lt_mul`.
- `` (lines 682–695):
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_two_table`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_two_two_two`.

## Formalization Notes

All theorem and table statements in this module hold verbatim as stated in `arXiv:2108.00191v1`.
In the proof of the Section 3.2 theorem (`main.tex` lines 670 and 676–677), the inline remark that
Eq. `` is positive for all `a ≥ 15` requires `a ≥ 40` for the `5`-term binomial
sum (`sum_two_pow_lt_three_mul_sq_mul_one_add_log_fifteen`,
`sum_two_pow_lt_three_mul_sq_mul_one_add_log_thirty_nine`, and
`three_mul_sq_mul_one_add_log_lt_sum_two_pow`) and `a ≥ 16` before replacing `P_{a - 1}(2)` by the
binomial sum (`eval_dArcais_two_lt_three_mul_sq_mul_one_add_log_fifteen` and
`three_mul_sq_mul_one_add_log_lt_eval_dArcais_two`); extending the finite table check to
`a + b ≤ 30` yields `eval_dArcaisBessenrodtOno_two_pos` verbatim.
-/

public section

open scoped Nat

namespace Papers.arxiv_2108_00191

open Polynomial

/-! ### Section 1: Exact $2$-Colored Partition Table and Low-Index Bessenrodt--Ono Values -/

private def twoColoredList : List ℕ :=
  [1, 2, 5, 10, 20, 36, 65, 110, 185, 300,
   481, 752, 1165, 1770, 2665, 3956, 5822, 8470, 12230, 17490,
   24842, 35002, 49010, 68150, 94235, 129512, 177087, 240840, 326015, 439190,
   589128]

private def twoSigmaLoop (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => twoSigmaLoop m d + cond (Nat.beq (m % (d + 1)) 0) ((d + 1) * 2) 0

private lemma twoSigmaLoop_eq (m k : ℕ) :
    twoSigmaLoop m k = ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ m), d * 2 := by
  induction k with
  | zero => simp [twoSigmaLoop]
  | succ k ih =>
    rw [twoSigmaLoop, ih]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.filter_insert]
    cases h : Nat.beq (m % (k + 1)) 0
    · have hndvd : ¬ k + 1 ∣ m := fun hdvd ↦ by
        rw [Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)] at h; cases h
      rw [ite_eq_right hndvd]; simp
    · have hdvd : k + 1 ∣ m := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)
      have hnotMem : k + 1 ∉ (Finset.Icc 1 k).filter (· ∣ m) :=
        fun hmem ↦ hnot (Finset.mem_filter.mp hmem).1
      rw [ite_eq_left hdvd, Finset.sum_insert hnotMem, add_comm]
      rfl

private lemma twoSigmaLoop_self {m : ℕ} (hm : 1 ≤ m) :
    twoSigmaLoop m m = Combinatorics.weightedDivisorSum (fun _ ↦ 2) m := by
  rw [twoSigmaLoop_eq, Combinatorics.weightedDivisorSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  exact ⟨fun ⟨_, hdm⟩ ↦ ⟨hdm, by omega⟩,
    fun ⟨hdm, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdm (by omega), Nat.le_of_dvd (by omega) hdm⟩, hdm⟩⟩

private def eulerRhsLoop (tbl : List ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => eulerRhsLoop tbl n m + twoSigmaLoop (m + 1) (m + 1) * tbl.getD (n - (m + 1)) 0

private lemma eulerRhsLoop_eq_sum_Icc (tbl : List ℕ) (n k : ℕ) :
    eulerRhsLoop tbl n k =
      ∑ m ∈ Finset.Icc 1 k,
        Combinatorics.weightedDivisorSum (fun _ ↦ 2) m * tbl.getD (n - m) 0 := by
  induction k with
  | zero => simp [eulerRhsLoop]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [eulerRhsLoop, ih, twoSigmaLoop_self (Nat.succ_pos m), hIcc,
      Finset.sum_insert (by simp), add_comm]

private def checkEulerTable (tbl : List ℕ) : ℕ → Bool
  | 0 => Nat.beq (tbl.getD 0 0) 1
  | n + 1 =>
    Nat.beq ((n + 1) * tbl.getD (n + 1) 0) (eulerRhsLoop tbl (n + 1) (n + 1)) &&
      checkEulerTable tbl n

private lemma checkEulerTable_twoColoredList : checkEulerTable twoColoredList 30 = true := rfl

private lemma checkEulerTable_at {tbl : List ℕ} {N : ℕ} (h : checkEulerTable tbl N = true) :
    tbl.getD 0 0 = 1 ∧
      ∀ n, 1 ≤ n → n ≤ N → n * tbl.getD n 0 = eulerRhsLoop tbl n n := by
  induction N with
  | zero =>
    rw [checkEulerTable, Nat.beq_eq] at h
    exact ⟨h, fun _ h1 h0 ↦ by omega⟩
  | succ k ih =>
    rw [checkEulerTable, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨h0, hstep⟩ := ih h.2
    refine ⟨h0, fun n hn1 hn ↦ ?_⟩
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact h.1
    · exact hstep n hn1 (by omega)

private lemma weightedPartitionCount_two_eq_getD {k : ℕ} (hk : k ≤ 30) :
    Combinatorics.weightedPartitionCount (fun _ ↦ 2) k = twoColoredList.getD k 0 := by
  obtain ⟨h0, hstep⟩ := checkEulerTable_at checkEulerTable_twoColoredList
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases eq_zero_or_pos k with rfl | hkpos
    · simpa using h0.symm
    · have hrec := Combinatorics.mul_weightedPartitionCount_eq_sum_Icc (fun _ ↦ 2) k
      have heq : k * twoColoredList.getD k 0 =
          ∑ m ∈ Finset.Icc 1 k,
            Combinatorics.weightedDivisorSum (fun _ ↦ 2) m *
              Combinatorics.weightedPartitionCount (fun _ ↦ 2) (k - m) := by
        rw [hstep k hkpos hk, eulerRhsLoop_eq_sum_Icc]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_bds := Finset.mem_Icc.mp hm
        rw [ih (k - m) (by omega) (by omega)]
      exact Nat.eq_of_mul_eq_mul_left hkpos (hrec.trans heq.symm)

private lemma eval_dArcais_two_eq_compute (n : ℕ) :
    (dArcais ℝ n).eval 2 = (Combinatorics.weightedPartitionCompute (fun _ ↦ 2) n : ℝ) := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, eval_natCast_dArcais,
    ← Combinatorics.weightedPartitionCompute_eq]

private lemma eval_dArcaisBessenrodtOno_two_eq_compute (a b : ℕ) :
    (dArcaisBessenrodtOno ℝ a b).eval 2 =
      (Combinatorics.weightedPartitionCompute (fun _ ↦ 2) a : ℝ) *
        (Combinatorics.weightedPartitionCompute (fun _ ↦ 2) b : ℝ) -
      (Combinatorics.weightedPartitionCompute (fun _ ↦ 2) (a + b) : ℝ) := by
  rw [eval_dArcaisBessenrodtOno, eval_dArcais_two_eq_compute, eval_dArcais_two_eq_compute,
    eval_dArcais_two_eq_compute]

private lemma eval_dArcaisBessenrodtOno_two_eq_of_getD {a b : ℕ} (hab : a + b ≤ 30) :
    (dArcaisBessenrodtOno ℝ a b).eval 2 =
      (twoColoredList.getD a 0 : ℝ) * (twoColoredList.getD b 0 : ℝ) -
        (twoColoredList.getD (a + b) 0 : ℝ) := by
  rw [eval_dArcaisBessenrodtOno_two_eq_compute, Combinatorics.weightedPartitionCompute_eq,
    Combinatorics.weightedPartitionCompute_eq, Combinatorics.weightedPartitionCompute_eq,
    weightedPartitionCount_two_eq_getD (by omega), weightedPartitionCount_two_eq_getD (by omega),
    weightedPartitionCount_two_eq_getD hab]

/-- At `a = b = 2` and `x = 2`, `(dArcaisBessenrodtOno ℝ 2 2).eval 2 = 5`. -/
theorem eval_dArcaisBessenrodtOno_two_two_two :
    (dArcaisBessenrodtOno ℝ 2 2).eval 2 = 5 := by
  have hp2 : twoColoredList.getD 2 0 = 5 := Nat.beq_eq.mp rfl
  have hp4 : twoColoredList.getD 4 0 = 20 := Nat.beq_eq.mp rfl
  rw [eval_dArcaisBessenrodtOno_two_eq_of_getD (by omega), show 2 + 2 = 4 from rfl, hp2, hp4]
  norm_num

/-- Exact values of `(dArcaisBessenrodtOno ℝ a b).eval 2` for all `a, b ∈ {1, 2, 3, 4}`. -/
theorem eval_dArcaisBessenrodtOno_two_table :
    (dArcaisBessenrodtOno ℝ 1 1).eval 2 = -1 ∧
      (dArcaisBessenrodtOno ℝ 1 2).eval 2 = 0 ∧
      (dArcaisBessenrodtOno ℝ 1 3).eval 2 = 0 ∧
      (dArcaisBessenrodtOno ℝ 1 4).eval 2 = 4 ∧
      (dArcaisBessenrodtOno ℝ 2 1).eval 2 = 0 ∧
      (dArcaisBessenrodtOno ℝ 2 2).eval 2 = 5 ∧
      (dArcaisBessenrodtOno ℝ 2 3).eval 2 = 14 ∧
      (dArcaisBessenrodtOno ℝ 2 4).eval 2 = 35 ∧
      (dArcaisBessenrodtOno ℝ 3 1).eval 2 = 0 ∧
      (dArcaisBessenrodtOno ℝ 3 2).eval 2 = 14 ∧
      (dArcaisBessenrodtOno ℝ 3 3).eval 2 = 35 ∧
      (dArcaisBessenrodtOno ℝ 3 4).eval 2 = 90 ∧
      (dArcaisBessenrodtOno ℝ 4 1).eval 2 = 4 ∧
      (dArcaisBessenrodtOno ℝ 4 2).eval 2 = 35 ∧
      (dArcaisBessenrodtOno ℝ 4 3).eval 2 = 90 ∧
      (dArcaisBessenrodtOno ℝ 4 4).eval 2 = 215 := by
  have hp1 : twoColoredList.getD 1 0 = 2 := Nat.beq_eq.mp rfl
  have hp2 : twoColoredList.getD 2 0 = 5 := Nat.beq_eq.mp rfl
  have hp3 : twoColoredList.getD 3 0 = 10 := Nat.beq_eq.mp rfl
  have hp4 : twoColoredList.getD 4 0 = 20 := Nat.beq_eq.mp rfl
  have hp5 : twoColoredList.getD 5 0 = 36 := Nat.beq_eq.mp rfl
  have hp6 : twoColoredList.getD 6 0 = 65 := Nat.beq_eq.mp rfl
  have hp7 : twoColoredList.getD 7 0 = 110 := Nat.beq_eq.mp rfl
  have hp8 : twoColoredList.getD 8 0 = 185 := Nat.beq_eq.mp rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, eval_dArcaisBessenrodtOno_two_two_two, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;>
  · rw [eval_dArcaisBessenrodtOno_two_eq_of_getD (by omega)]
    simp only [Nat.reduceAdd, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
    norm_num

/-! ### Section 2: Inductive Proof of the $2$-Colored Bessenrodt--Ono Inequality -/

private def checkTwoColoredPair (tbl : List ℕ) (a b : ℕ) : Bool :=
  Nat.ble (tbl.getD (a + b) 0 + 1) (tbl.getD a 0 * tbl.getD b 0)

private def checkTwoColoredRow (tbl : List ℕ) (a : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 =>
    (if Nat.ble 5 (a + (b + 1)) && Nat.ble (a + (b + 1)) 30 then
      checkTwoColoredPair tbl a (b + 1)
    else true) && checkTwoColoredRow tbl a b

private def checkTwoColoredGrid (tbl : List ℕ) : ℕ → Bool
  | 0 => true
  | a + 1 => checkTwoColoredRow tbl (a + 1) 30 && checkTwoColoredGrid tbl a

private lemma checkTwoColoredGrid_30 : checkTwoColoredGrid twoColoredList 30 = true := rfl

private lemma checkTwoColoredRow_sound {tbl : List ℕ} {a B : ℕ}
    (hrow : checkTwoColoredRow tbl a B = true) {b : ℕ} (hb1 : 1 ≤ b) (hbB : b ≤ B)
    (h5 : 5 ≤ a + b) (h30 : a + b ≤ 30) :
    tbl.getD (a + b) 0 < tbl.getD a 0 * tbl.getD b 0 := by
  induction B with
  | zero => omega
  | succ k ih =>
    rw [checkTwoColoredRow, Bool.and_eq_true] at hrow
    rcases eq_or_lt_of_le hbB with rfl | hlt
    · have hcond : (Nat.ble 5 (a + (k + 1)) && Nat.ble (a + (k + 1)) 30) = true := by
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
        exact ⟨h5, h30⟩
      rw [hcond, ite_eq_left rfl, checkTwoColoredPair, Nat.ble_eq] at hrow
      exact hrow.1
    · exact ih hrow.2 (by omega)

private lemma checkTwoColoredGrid_sound {tbl : List ℕ} {A : ℕ}
    (hgrid : checkTwoColoredGrid tbl A = true) {a b : ℕ} (ha1 : 1 ≤ a) (haA : a ≤ A)
    (hb1 : 1 ≤ b) (hb30 : b ≤ 30) (h5 : 5 ≤ a + b) (h30 : a + b ≤ 30) :
    tbl.getD (a + b) 0 < tbl.getD a 0 * tbl.getD b 0 := by
  induction A with
  | zero => omega
  | succ k ih =>
    rw [checkTwoColoredGrid, Bool.and_eq_true] at hgrid
    rcases eq_or_lt_of_le haA with rfl | hlt
    · exact checkTwoColoredRow_sound hgrid.1 hb1 hb30 h5 h30
    · exact ih hgrid.2 (by omega)

private lemma eval_dArcaisBessenrodtOno_two_pos_of_add_le_30 {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h5 : 5 ≤ a + b) (h30 : a + b ≤ 30) :
    0 < (dArcaisBessenrodtOno ℝ a b).eval 2 := by
  rw [eval_dArcaisBessenrodtOno_two_eq_of_getD h30, sub_pos, ← Nat.cast_mul, Nat.cast_lt]
  exact checkTwoColoredGrid_sound checkTwoColoredGrid_30 ha (by omega) hb (by omega) h5 h30

private lemma one_add_log_80_lt : 1 + Real.log 80 < 27 / 5 := by
  have hexp1 : (173 / 100 : ℝ) < Real.exp (11 / 20) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (11 / 20 : ℝ)) (by positivity) 5
    have hnum : (173 / 100 : ℝ) <
        ∑ i ∈ Finset.range 5, (11 / 20 : ℝ) ^ i / (i ! : ℝ) := by
      norm_num [Finset.sum_range_succ]
    exact hnum.trans_le hsum
  have hexp8 : (80 : ℝ) < Real.exp (22 / 5) := by
    calc (80 : ℝ) < (173 / 100 : ℝ) ^ 8 := by norm_num
      _ < Real.exp (11 / 20) ^ 8 := pow_lt_pow_left₀ hexp1 (by positivity) (by omega)
      _ = Real.exp (22 / 5) := by
          rw [← Real.exp_nat_mul]
          congr 1
          norm_num
  have hlog : Real.log 80 < 22 / 5 := (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp8
  linarith

private lemma one_add_log_32_lt : 1 + Real.log 32 < 9 / 2 := by
  have hexp1 : (179 / 100 : ℝ) < Real.exp (7 / 12) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (7 / 12 : ℝ)) (by positivity) 5
    have hnum : (179 / 100 : ℝ) <
        ∑ i ∈ Finset.range 5, (7 / 12 : ℝ) ^ i / (i ! : ℝ) := by
      norm_num [Finset.sum_range_succ]
    exact hnum.trans_le hsum
  have hexp6 : (32 : ℝ) < Real.exp (7 / 2) := by
    calc (32 : ℝ) < (179 / 100 : ℝ) ^ 6 := by norm_num
      _ < Real.exp (7 / 12) ^ 6 := pow_lt_pow_left₀ hexp1 (by positivity) (by omega)
      _ = Real.exp (7 / 2) := by
          rw [← Real.exp_nat_mul]
          congr 1
          norm_num
  have hlog : Real.log 32 < 7 / 2 := (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp6
  linarith

private lemma cast_choose_eq_descFactorial_div (n k : ℕ) :
    (n.choose k : ℝ) = (n.descFactorial k : ℝ) / (k ! : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.descFactorial_eq_factorial_mul_choose n k)
  push_cast at h
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hfac]
  linarith

/-- For every integer `a ≥ 40`, `3 * a ^ 2 * (1 + log (2 * a))` is strictly dominated by the
$5$-term binomial lower bound `∑ l ∈ Icc 1 5, ((a - 2).choose (l - 1)) / l! * 2 ^ l`. -/
theorem three_mul_sq_mul_one_add_log_lt_sum_two_pow {a : ℕ} (ha : 40 ≤ a) :
    3 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) <
      ∑ l ∈ Finset.Icc 1 5, ((a - 2).choose (l - 1) : ℝ) / (l ! : ℝ) * (2 : ℝ) ^ l := by
  set t : ℝ := (a : ℝ) - 40
  have ht : 0 ≤ t := by
    have : (40 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have ha_eq : (a : ℝ) = t + 40 := by ring
  have hlog_bound : 1 + Real.log (2 * (a : ℝ)) < 27 / 5 + t / 40 := by
    have h2a : 2 * (a : ℝ) = 80 * (1 + t / 40) := by linarith
    have hpos : 0 < 1 + t / 40 := by positivity
    rw [h2a, Real.log_mul (by positivity) hpos.ne']
    have hle := Real.log_le_sub_one_of_pos hpos
    linarith [one_add_log_80_lt]
  have ha0 : 0 < a := by omega
  have hlhs : 3 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) <
      3 * (t + 40) ^ 2 * (27 / 5 + t / 40) := by
    calc 3 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ)))
        < 3 * (a : ℝ) ^ 2 * (27 / 5 + t / 40) :=
          mul_lt_mul_of_pos_left hlog_bound (by positivity)
      _ = 3 * (t + 40) ^ 2 * (27 / 5 + t / 40) := by rw [ha_eq]
  have hsum_eq : (∑ l ∈ Finset.Icc 1 5, ((a - 2).choose (l - 1) : ℝ) / (l ! : ℝ) * (2 : ℝ) ^ l) =
      3 * (t + 40) ^ 2 * (27 / 5 + t / 40) +
        (1210 / 3 + 6257 / 5 * t + 7163 / 90 * t ^ 2 + 199 / 120 * t ^ 3 + 1 / 90 * t ^ 4) := by
    have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
      Finset.sum_pair (by decide : (4 : ℕ) ≠ 5), Nat.reduceSub, cast_choose_eq_descFactorial_div,
      Nat.descFactorial_zero, Nat.descFactorial_succ, Nat.sub_zero]
    have hc2 : ((a - 2 : ℕ) : ℝ) = t + 38 := by
      rw [Nat.cast_sub (by omega : 2 ≤ a)]; push_cast; linarith
    have hc3 : ((a - 2 - 1 : ℕ) : ℝ) = t + 37 := by
      rw [show a - 2 - 1 = a - 3 by omega, Nat.cast_sub (by omega : 3 ≤ a)]; push_cast; linarith
    have hc4 : ((a - 2 - 2 : ℕ) : ℝ) = t + 36 := by
      rw [show a - 2 - 2 = a - 4 by omega, Nat.cast_sub (by omega : 4 ≤ a)]; push_cast; linarith
    have hc5 : ((a - 2 - 3 : ℕ) : ℝ) = t + 35 := by
      rw [show a - 2 - 3 = a - 5 by omega, Nat.cast_sub (by omega : 5 ≤ a)]; push_cast; linarith
    push_cast
    rw [hc2, hc3, hc4, hc5]
    norm_num [Nat.factorial]
    ring
  rw [hsum_eq]
  have hrem : 0 < 1210 / 3 + 6257 / 5 * t + 7163 / 90 * t ^ 2 + 199 / 120 * t ^ 3 +
      1 / 90 * t ^ 4 := by positivity
  linarith

/-- At `a = 15`, the `5`-term binomial sum
`∑ l ∈ Icc 1 5, ((15 - 2).choose (l - 1)) / l! * 2 ^ l` is strictly smaller than
`3 * 15 ^ 2 * (1 + log (2 * 15))`. -/
theorem sum_two_pow_lt_three_mul_sq_mul_one_add_log_fifteen :
    (∑ l ∈ Finset.Icc 1 5, ((15 - 2).choose (l - 1) : ℝ) / (l ! : ℝ) * (2 : ℝ) ^ l) <
      3 * (15 : ℝ) ^ 2 * (1 + Real.log (2 * (15 : ℝ))) := by
  have hsum : (∑ l ∈ Finset.Icc 1 5, ((15 - 2).choose (l - 1) : ℝ) / (l ! : ℝ) * (2 : ℝ) ^ l) =
      1540 / 3 := by
    rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
    norm_num [Nat.choose, Nat.factorial]
  have hlog : 0 < Real.log (2 * (15 : ℝ)) := Real.log_pos (by norm_num)
  rw [hsum]
  norm_num at hlog ⊢
  linarith

/-- Sharpness of `40 ≤ a` in `three_mul_sq_mul_one_add_log_lt_sum_two_pow`: at `a = 39` (with e.g.
`b = 39`, `a + b = 78 > 28`), the `5`-term binomial sum is strictly smaller than
`3 * 39 ^ 2 * (1 + log (2 * 39))`. -/
theorem sum_two_pow_lt_three_mul_sq_mul_one_add_log_thirty_nine :
    (∑ l ∈ Finset.Icc 1 5, ((39 - 2).choose (l - 1) : ℝ) / (l ! : ℝ) * (2 : ℝ) ^ l) <
      3 * (39 : ℝ) ^ 2 * (1 + Real.log (2 * (39 : ℝ))) := by
  have hsum : (∑ l ∈ Finset.Icc 1 5, ((39 - 2).choose (l - 1) : ℝ) / (l ! : ℝ) * (2 : ℝ) ^ l) =
      23756 := by
    rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
    norm_num [Nat.choose, Nat.factorial]
  have hexp_inv : (20 / 21 : ℝ) ≤ Real.exp (-(1 / 21 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 21 : ℝ))]
  have hexp_step : Real.exp (1 / 21) ≤ 21 / 20 := by
    have hmul := mul_le_mul_of_nonneg_left hexp_inv (Real.exp_pos (1 / 21)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hexp_pow : Real.exp (89 / 21) < 2 * (39 : ℝ) := by
    calc Real.exp (89 / 21) = Real.exp (1 / 21) ^ 89 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
      _ ≤ (21 / 20 : ℝ) ^ 89 := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_step 89
      _ < 2 * (39 : ℝ) := by norm_num
  have hlog : 89 / 21 < Real.log (2 * (39 : ℝ)) :=
    Real.log_exp (89 / 21 : ℝ) ▸ Real.log_lt_log (Real.exp_pos _) hexp_pow
  rw [hsum]
  norm_num at hlog ⊢
  linarith

/-- Sharpness of `16 ≤ a` in `three_mul_sq_mul_one_add_log_lt_eval_dArcais_two`: at `a = 15`,
`(dArcais ℝ (15 - 1)).eval 2 < 3 * 15 ^ 2 * (1 + log (2 * 15))`. -/
theorem eval_dArcais_two_lt_three_mul_sq_mul_one_add_log_fifteen :
    (dArcais ℝ (15 - 1)).eval 2 < 3 * (15 : ℝ) ^ 2 * (1 + Real.log (2 * (15 : ℝ))) := by
  have hp14 : twoColoredList.getD 14 0 = 2665 := Nat.beq_eq.mp rfl
  have hev : (dArcais ℝ (15 - 1)).eval 2 = 2665 := by
    rw [show 15 - 1 = 14 from rfl, eval_dArcais_two_eq_compute,
      Combinatorics.weightedPartitionCompute_eq, weightedPartitionCount_two_eq_getD (by omega),
      hp14]
    norm_num
  have hexp_inv : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have hexp_step : Real.exp (1 / 10) ≤ 10 / 9 := by
    have hmul := mul_le_mul_of_nonneg_left hexp_inv (Real.exp_pos (1 / 10)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hexp_pow : Real.exp (32 / 10) < 2 * (15 : ℝ) := by
    calc Real.exp (32 / 10) = Real.exp (1 / 10) ^ 32 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
      _ ≤ (10 / 9 : ℝ) ^ 32 := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_step 32
      _ < 2 * (15 : ℝ) := by norm_num
  have hlog : 32 / 10 < Real.log (2 * (15 : ℝ)) :=
    Real.log_exp (32 / 10 : ℝ) ▸ Real.log_lt_log (Real.exp_pos _) hexp_pow
  rw [hev]
  norm_num at hlog ⊢
  linarith

/-- For every integer `a ≥ 16`, `3 * a ^ 2 * (1 + log (2 * a)) < (dArcais ℝ (a - 1)).eval 2`. -/
theorem three_mul_sq_mul_one_add_log_lt_eval_dArcais_two {a : ℕ} (ha : 16 ≤ a) :
    3 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) < (dArcais ℝ (a - 1)).eval 2 := by
  have ha0 : 0 < a := by omega
  by_cases ha40 : 40 ≤ a
  · have hbin := sum_Icc_choose_div_factorial_mul_pow_le_eval_dArcais
      (n := a - 1) (by omega) 5 (x := (2 : ℝ)) (by positivity)
    rw [show a - 1 - 1 = a - 2 by omega] at hbin
    exact (three_mul_sq_mul_one_add_log_lt_sum_two_pow ha40).trans_le hbin
  · have hmono := monotone_eval_dArcais_of_one_le (x := (2 : ℝ)) (by norm_num)
    have hval : ∀ {m : ℕ}, m ≤ 30 →
        (dArcais ℝ m).eval 2 = (twoColoredList.getD m 0 : ℝ) := fun {_} hm ↦ by
      rw [eval_dArcais_two_eq_compute, Combinatorics.weightedPartitionCompute_eq,
        weightedPartitionCount_two_eq_getD hm]
    rcases eq_or_lt_of_le ha with rfl | ha17
    · have hp15 : twoColoredList.getD 15 0 = 3956 := Nat.beq_eq.mp rfl
      rw [show 16 - 1 = 15 from rfl, hval (by omega), hp15]
      push_cast
      rw [show (3 * 16 ^ 2 : ℝ) = 768 by norm_num, show (2 * 16 : ℝ) = 32 by norm_num]
      linarith [one_add_log_32_lt]
    · have hlog80 : 1 + Real.log (2 * (a : ℝ)) < 27 / 5 := by
        have hle : Real.log (2 * (a : ℝ)) ≤ Real.log 80 :=
          Real.log_le_log (by positivity) (by
            have : (a : ℝ) ≤ 39 := by exact_mod_cast (by omega : a ≤ 39)
            linarith)
        linarith [one_add_log_80_lt]
      have hlhs : 3 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) <
          3 * (a : ℝ) ^ 2 * (27 / 5) := mul_lt_mul_of_pos_left hlog80 (by positivity)
      by_cases ha18 : a ≤ 18
      · have ha' : (a : ℝ) ≤ 18 := by exact_mod_cast ha18
        have hp16_nat : twoColoredList.getD 16 0 = 5822 := Nat.beq_eq.mp rfl
        have hp16 : (3 * (18 : ℝ) ^ 2 * (27 / 5) : ℝ) < (dArcais ℝ 16).eval 2 := by
          rw [hval (by omega), hp16_nat]; norm_num
        have h1 : 3 * (a : ℝ) ^ 2 * (27 / 5) ≤ 3 * (18 : ℝ) ^ 2 * (27 / 5) := by nlinarith
        exact (hlhs.trans_le h1).trans (hp16.trans_le (hmono (by omega)))
      · by_cases ha22 : a ≤ 22
        · have ha' : (a : ℝ) ≤ 22 := by exact_mod_cast ha22
          have hp18_nat : twoColoredList.getD 18 0 = 12230 := Nat.beq_eq.mp rfl
          have hp18 : (3 * (22 : ℝ) ^ 2 * (27 / 5) : ℝ) < (dArcais ℝ 18).eval 2 := by
            rw [hval (by omega), hp18_nat]; norm_num
          have h1 : 3 * (a : ℝ) ^ 2 * (27 / 5) ≤ 3 * (22 : ℝ) ^ 2 * (27 / 5) := by nlinarith
          exact (hlhs.trans_le h1).trans (hp18.trans_le (hmono (by omega)))
        · have ha' : (a : ℝ) ≤ 39 := by exact_mod_cast (by omega : a ≤ 39)
          have hp21_nat : twoColoredList.getD 21 0 = 35002 := Nat.beq_eq.mp rfl
          have hp21 : (3 * (39 : ℝ) ^ 2 * (27 / 5) : ℝ) < (dArcais ℝ 21).eval 2 := by
            rw [hval (by omega), hp21_nat]; norm_num
          have h1 : 3 * (a : ℝ) ^ 2 * (27 / 5) ≤ 3 * (39 : ℝ) ^ 2 * (27 / 5) := by nlinarith
          exact (hlhs.trans_le h1).trans (hp21.trans_le (hmono (by omega)))

private noncomputable def twoColoredLeft (a b : ℕ) : ℝ :=
  -∑ j ∈ Finset.Icc 1 b,
    ((ArithmeticFunction.sigma 1 (j + a) : ℝ) / ((a + b : ℕ) : ℝ)) * (dArcais ℝ (b - j)).eval 2

private noncomputable def twoColoredTerm (a b k : ℕ) : ℝ :=
  (ArithmeticFunction.sigma 1 k : ℝ) *
    ((dArcais ℝ (a - k)).eval 2 * (dArcais ℝ b).eval 2 / (a : ℝ) -
      (dArcais ℝ (a + b - k)).eval 2 / ((a + b : ℕ) : ℝ))

private lemma eval_dArcaisBessenrodtOno_two_eq_two_mul_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (dArcaisBessenrodtOno ℝ a b).eval 2 =
      2 * (twoColoredLeft a b + ∑ k ∈ Finset.Icc 1 a, twoColoredTerm a b k) := by
  rw [eval_dArcaisBessenrodtOno, eval_dArcais_of_one_le ha 2,
    eval_dArcais_of_one_le (by omega : 1 ≤ a + b) 2]
  have hsplit : Finset.Icc 1 (a + b) = Finset.Icc 1 a ∪ Finset.Icc (a + 1) (a + b) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) (a + b)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hshift :
      (∑ k ∈ Finset.Icc (a + 1) (a + b),
        (ArithmeticFunction.sigma 1 k : ℝ) * (dArcais ℝ (a + b - k)).eval 2) =
      ∑ j ∈ Finset.Icc 1 b,
        (ArithmeticFunction.sigma 1 (j + a) : ℝ) * (dArcais ℝ (b - j)).eval 2 := by
    refine Finset.sum_bij (fun k _ ↦ k - a) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ hEq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      rw [show k - a + a = k by omega, show a + b - k = b - (k - a) by omega]
  rw [hshift, twoColoredLeft]
  simp only [twoColoredTerm]
  rw [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
    sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
  have hsum :
      ∑ x ∈ Finset.Icc 1 a,
        (2 / (a : ℝ) * ((ArithmeticFunction.sigma 1 x : ℝ) * (dArcais ℝ (a - x)).eval 2) *
            (dArcais ℝ b).eval 2 -
          2 / ((a + b : ℕ) : ℝ) *
            ((ArithmeticFunction.sigma 1 x : ℝ) * (dArcais ℝ (a + b - x)).eval 2)) =
      2 * ∑ k ∈ Finset.Icc 1 a,
        (ArithmeticFunction.sigma 1 k : ℝ) *
          ((dArcais ℝ (a - k)).eval 2 * (dArcais ℝ b).eval 2 / (a : ℝ) -
            (dArcais ℝ (a + b - k)).eval 2 / ((a + b : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hleft :
      ∑ j ∈ Finset.Icc 1 b,
        2 / ((a + b : ℕ) : ℝ) *
          ((ArithmeticFunction.sigma 1 (j + a) : ℝ) * (dArcais ℝ (b - j)).eval 2) =
      2 * ∑ j ∈ Finset.Icc 1 b,
        (ArithmeticFunction.sigma 1 (j + a) : ℝ) / ((a + b : ℕ) : ℝ) *
          (dArcais ℝ (b - j)).eval 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma twoColoredLeft_gt {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    -(b : ℝ) * (dArcais ℝ b).eval 2 * (1 + Real.log ((a + b : ℕ) : ℝ)) < twoColoredLeft a b := by
  have hab_pos : 0 < a + b := by omega
  have hne : (Finset.Icc 1 b).Nonempty := Finset.nonempty_Icc.mpr hb
  have hlt :
      ∑ j ∈ Finset.Icc 1 b,
        ((ArithmeticFunction.sigma 1 (j + a) : ℝ) / ((a + b : ℕ) : ℝ)) *
          (dArcais ℝ (b - j)).eval 2 <
      ∑ _j ∈ Finset.Icc 1 b, (dArcais ℝ b).eval 2 * (1 + Real.log ((a + b : ℕ) : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ ?_
    have hj_bds := Finset.mem_Icc.mp hj
    have hja1 : 1 < j + a := by omega
    have hja_pos : 0 < j + a := by omega
    have hsig := ArithmeticFunction.sigma_one_lt_mul_one_add_log hja1
    have hlog_le : Real.log ((j + a : ℕ) : ℝ) ≤ Real.log ((a + b : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : j + a ≤ a + b))
    have hlog_pos : 0 < 1 + Real.log ((a + b : ℕ) : ℝ) := by
      have : 0 ≤ Real.log ((a + b : ℕ) : ℝ) := Real.log_nonneg (by
        exact_mod_cast (by omega : 1 ≤ a + b))
      linarith
    have hja_le : ((j + a : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j + a ≤ a + b)
    have hdiv_lt : (ArithmeticFunction.sigma 1 (j + a) : ℝ) / ((a + b : ℕ) : ℝ) <
        1 + Real.log ((a + b : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : ((j + a : ℕ) : ℝ) * (1 + Real.log ((j + a : ℕ) : ℝ)) ≤
          ((j + a : ℕ) : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : ((j + a : ℕ) : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) ≤
          (1 + Real.log ((a + b : ℕ) : ℝ)) * ((a + b : ℕ) : ℝ) := by nlinarith
      exact hsig.trans_le (h1.trans h2)
    have hp_pos : 0 < (dArcais ℝ (b - j)).eval 2 := eval_dArcais_pos (by positivity) (b - j)
    have hp_le : (dArcais ℝ (b - j)).eval 2 ≤ (dArcais ℝ b).eval 2 :=
      monotone_eval_dArcais_of_one_le (by norm_num) (by omega)
    calc ((ArithmeticFunction.sigma 1 (j + a) : ℝ) / ((a + b : ℕ) : ℝ)) *
            (dArcais ℝ (b - j)).eval 2
        < (1 + Real.log ((a + b : ℕ) : ℝ)) * (dArcais ℝ (b - j)).eval 2 :=
          mul_lt_mul_of_pos_right hdiv_lt hp_pos
      _ ≤ (dArcais ℝ b).eval 2 * (1 + Real.log ((a + b : ℕ) : ℝ)) := by nlinarith
  have hlt' :
      ∑ j ∈ Finset.Icc 1 b,
        ((ArithmeticFunction.sigma 1 (j + a) : ℝ) / ((a + b : ℕ) : ℝ)) *
          (dArcais ℝ (b - j)).eval 2 <
      (b : ℝ) * ((dArcais ℝ b).eval 2 * (1 + Real.log ((a + b : ℕ) : ℝ))) := by
    simpa [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right] using hlt
  rw [twoColoredLeft]
  linarith

private lemma twoColoredTerm_one_gt {a b : ℕ} (ha : 16 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a)
    (ih : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → 5 ≤ a' + b' → a' + b' < a + b →
      0 < (dArcaisBessenrodtOno ℝ a' b').eval 2) :
    (b : ℝ) / (2 * (a : ℝ) ^ 2) * (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2 <
      twoColoredTerm a b 1 := by
  have hih := ih (a - 1) b (by omega) hb (by omega) (by omega)
  rw [eval_dArcaisBessenrodtOno, sub_pos, show a - 1 + b = a + b - 1 by omega] at hih
  rw [twoColoredTerm, ArithmeticFunction.sigma_one, Nat.cast_one, one_mul]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
  have hprod_pos : 0 < (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2 :=
    mul_pos (eval_dArcais_pos (by positivity) _) (eval_dArcais_pos (by positivity) _)
  have hstep1 :
      (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2 * ((b : ℝ) / ((a : ℝ) * ((a + b : ℕ) : ℝ)))
        < (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2 / (a : ℝ) -
            (dArcais ℝ (a + b - 1)).eval 2 / ((a + b : ℕ) : ℝ) := by
    have hdiv : (dArcais ℝ (a + b - 1)).eval 2 / ((a + b : ℕ) : ℝ) <
        (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2 / ((a + b : ℕ) : ℝ) :=
      div_lt_div_of_pos_right hih hab_pos
    have hident :
        (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2 / (a : ℝ) -
          (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2 / ((a + b : ℕ) : ℝ) =
        (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2 *
          ((b : ℝ) / ((a : ℝ) * ((a + b : ℕ) : ℝ))) := by
      push_cast
      field_simp [ha_pos.ne', hab_pos.ne']
      ring
    linarith
  have hab_le : (a : ℝ) * ((a + b : ℕ) : ℝ) ≤ 2 * (a : ℝ) ^ 2 := by
    have : ((a + b : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
      exact_mod_cast (by omega : a + b ≤ 2 * a)
    nlinarith
  have hfrac : (b : ℝ) / (2 * (a : ℝ) ^ 2) ≤ (b : ℝ) / ((a : ℝ) * ((a + b : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos ha_pos hab_pos) hab_le
  calc (b : ℝ) / (2 * (a : ℝ) ^ 2) * (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2
      = (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2 * ((b : ℝ) / (2 * (a : ℝ) ^ 2)) := by
          ring
    _ ≤ (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2 *
          ((b : ℝ) / ((a : ℝ) * ((a + b : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hfrac hprod_pos.le
    _ < (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2 / (a : ℝ) -
          (dArcais ℝ (a + b - 1)).eval 2 / ((a + b : ℕ) : ℝ) := hstep1

private lemma twoColoredTerm_nonneg_of_ne_one_one {a b k : ℕ} (ha : 16 ≤ a) (hb : 1 ≤ b)
    (hk2 : 2 ≤ k) (hka : k ≤ a) (hne : ¬ (k = a - 1 ∧ b = 1))
    (ih : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → 5 ≤ a' + b' → a' + b' < a + b →
      0 < (dArcaisBessenrodtOno ℝ a' b').eval 2) :
    0 ≤ twoColoredTerm a b k := by
  rw [twoColoredTerm]
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  rcases eq_or_lt_of_le hka with rfl | hlt
  · rw [Nat.sub_self, show k + b - k = b by omega, dArcais_zero, eval_one, one_mul, sub_nonneg]
    exact div_le_div_of_nonneg_left (eval_dArcais_nonneg (by positivity) b) (by positivity)
      (by exact_mod_cast (by omega : k ≤ k + b))
  · have hlt_div : (dArcais ℝ (a + b - k)).eval 2 / ((a + b : ℕ) : ℝ) ≤
        (dArcais ℝ (a + b - k)).eval 2 / (a : ℝ) :=
      div_le_div_of_nonneg_left (eval_dArcais_nonneg (by positivity) _) (by positivity)
        (by exact_mod_cast (by omega : a ≤ a + b))
    suffices hdiff : 0 ≤ (dArcaisBessenrodtOno ℝ (a - k) b).eval 2 by
      rw [eval_dArcaisBessenrodtOno, show a - k + b = a + b - k by omega, sub_nonneg] at hdiff
      have hdiv : (dArcais ℝ (a + b - k)).eval 2 / (a : ℝ) ≤
          (dArcais ℝ (a - k)).eval 2 * (dArcais ℝ b).eval 2 / (a : ℝ) :=
        div_le_div_of_nonneg_right hdiff (by positivity)
      linarith
    by_cases h5 : 5 ≤ (a - k) + b
    · exact (ih (a - k) b (by omega) hb h5 (by omega)).le
    · obtain ⟨_, h12, h13, _, h21, h22, _, _, h31, _⟩ := eval_dArcaisBessenrodtOno_two_table
      have hm1 : 1 ≤ a - k := by omega
      have hsum4 : (a - k) + b ≤ 4 := by omega
      have hnot11 : ¬ (a - k = 1 ∧ b = 1) := fun ⟨h1, h2⟩ ↦ hne ⟨by omega, h2⟩
      rcases (show (a - k = 1 ∧ b = 2) ∨ (a - k = 1 ∧ b = 3) ∨ (a - k = 2 ∧ b = 1) ∨
          (a - k = 2 ∧ b = 2) ∨ (a - k = 3 ∧ b = 1) by omega) with
        ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
      · rw [hA, hB]; linarith

private lemma sum_Icc_two_twoColoredTerm_gt {a b : ℕ} (ha : 16 ≤ a) (hb : 1 ≤ b)
    (ih : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → 5 ≤ a' + b' → a' + b' < a + b →
      0 < (dArcaisBessenrodtOno ℝ a' b').eval 2) :
    -(1 + Real.log ((a + b : ℕ) : ℝ)) < ∑ k ∈ Finset.Icc 2 a, twoColoredTerm a b k := by
  have hlog_pos : 0 < 1 + Real.log ((a + b : ℕ) : ℝ) := by
    have : 0 ≤ Real.log ((a + b : ℕ) : ℝ) := Real.log_nonneg (by
      exact_mod_cast (by omega : 1 ≤ a + b))
    linarith
  rcases eq_or_lt_of_le hb with rfl | hb2
  · have hmem : a - 1 ∈ Finset.Icc 2 a := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have herase_nonneg : 0 ≤ ∑ k ∈ (Finset.Icc 2 a).erase (a - 1), twoColoredTerm a 1 k := by
      refine Finset.sum_nonneg fun k hk ↦ ?_
      obtain ⟨hkne, hkIcc⟩ := Finset.mem_erase.mp hk
      obtain ⟨hk2, hka⟩ := Finset.mem_Icc.mp hkIcc
      exact twoColoredTerm_nonneg_of_ne_one_one ha le_rfl hk2 hka (fun h ↦ hkne h.1) ih
    have hterm : -(1 + Real.log ((a + 1 : ℕ) : ℝ)) < twoColoredTerm a 1 (a - 1) := by
      rw [twoColoredTerm, show a - (a - 1) = 1 by omega, show a + 1 - (a - 1) = 2 by omega]
      have hp2_pos : 0 < (dArcais ℝ 2).eval 2 := eval_dArcais_pos (by positivity) 2
      have hdiv_lt : (dArcais ℝ 2).eval 2 / ((a + 1 : ℕ) : ℝ) < (dArcais ℝ 2).eval 2 / (a : ℝ) :=
        div_lt_div_of_pos_left hp2_pos (by positivity) (by exact_mod_cast (by omega : a < a + 1))
      have h11 := eval_dArcaisBessenrodtOno_two_table.1
      rw [eval_dArcaisBessenrodtOno] at h11
      have hdiff_gt : -(1 / (a : ℝ)) <
          (dArcais ℝ 1).eval 2 * (dArcais ℝ 1).eval 2 / (a : ℝ) -
            (dArcais ℝ 2).eval 2 / ((a + 1 : ℕ) : ℝ) := by
        have : (dArcais ℝ 1).eval 2 * (dArcais ℝ 1).eval 2 / (a : ℝ) -
            (dArcais ℝ 2).eval 2 / (a : ℝ) = -(1 / (a : ℝ)) := by
          field_simp; linarith
        linarith
      have ha0 : 0 < a := by omega
      have ha1_pos : 0 < a - 1 := by omega
      have hsig_pos : 0 < (ArithmeticFunction.sigma 1 (a - 1) : ℝ) :=
        Nat.cast_pos.mpr (ArithmeticFunction.sigma_one_pos (by omega))
      have hsig_lt := ArithmeticFunction.sigma_one_lt_mul_one_add_log (n := a - 1) (by omega)
      have hlog_le : Real.log ((a - 1 : ℕ) : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a - 1 ≤ a + 1))
      have ha1_lt : ((a - 1 : ℕ) : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : a - 1 < a)
      have hbound : (ArithmeticFunction.sigma 1 (a - 1) : ℝ) / (a : ℝ) <
          1 + Real.log ((a + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : ((a - 1 : ℕ) : ℝ) * (1 + Real.log ((a - 1 : ℕ) : ℝ)) ≤
            ((a - 1 : ℕ) : ℝ) * (1 + Real.log ((a + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : ((a - 1 : ℕ) : ℝ) * (1 + Real.log ((a + 1 : ℕ) : ℝ)) <
            (1 + Real.log ((a + 1 : ℕ) : ℝ)) * (a : ℝ) := by nlinarith
        exact (hsig_lt.trans_le h1).trans h2
      have hmul_gt := mul_lt_mul_of_pos_left hdiff_gt hsig_pos
      rw [mul_neg, mul_one_div] at hmul_gt
      linarith
    linarith
  · have hnonneg : 0 ≤ ∑ k ∈ Finset.Icc 2 a, twoColoredTerm a b k := by
      refine Finset.sum_nonneg fun k hk ↦ ?_
      obtain ⟨hk2, hka⟩ := Finset.mem_Icc.mp hk
      exact twoColoredTerm_nonneg_of_ne_one_one ha hb hk2 hka (fun h ↦ by omega) ih
    linarith

/-- For all integers `a ≥ 1` and `b ≥ 1` with `a + b ≥ 5`, `(dArcaisBessenrodtOno ℝ a b).eval 2`
is strictly positive. -/
theorem eval_dArcaisBessenrodtOno_two_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : 5 ≤ a + b) : 0 < (dArcaisBessenrodtOno ℝ a b).eval 2 := by
  suffices hsum : ∀ n : ℕ, ∀ a b : ℕ, a + b = n → 1 ≤ a → 1 ≤ b → 5 ≤ n →
      0 < (dArcaisBessenrodtOno ℝ a b).eval 2 from
    hsum (a + b) a b rfl ha hb hab
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hEq ha hb hn5
    wlog hba : b ≤ a generalizing a b
    · rw [dArcaisBessenrodtOno_comm]
      exact this b a (by omega) hb ha (by omega)
    by_cases ha15 : a ≤ 15
    · exact eval_dArcaisBessenrodtOno_two_pos_of_add_le_30 ha hb (by omega) (by omega)
    · have ha16 : 16 ≤ a := by omega
      have ha0 : 0 < a := by omega
      have hab0 : 0 < a + b := by omega
      have ih' : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → 5 ≤ a' + b' → a' + b' < a + b →
          0 < (dArcaisBessenrodtOno ℝ a' b').eval 2 := fun a' b' ha' hb' h5' hlt' ↦
        ih (a' + b') (by omega) a' b' rfl ha' hb' h5'
      rw [eval_dArcaisBessenrodtOno_two_eq_two_mul_add ha hb]
      refine mul_pos (by positivity) ?_
      have hIcc1 : Finset.Icc 1 a = insert 1 (Finset.Icc 2 a) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp)]
      have hL := twoColoredLeft_gt (by omega : 2 ≤ a) hb
      have hR1 := twoColoredTerm_one_gt ha16 hb hba ih'
      have hR23 := sum_Icc_two_twoColoredTerm_gt ha16 hb ih'
      have hbPb : 2 ≤ (b : ℝ) * (dArcais ℝ b).eval 2 := by
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        have hp1 : (2 : ℝ) ≤ (dArcais ℝ b).eval 2 := by
          have := monotone_eval_dArcais_of_one_le (x := (2 : ℝ)) (by norm_num) hb
          simpa using this
        nlinarith
      have hlog_pos : 0 < 1 + Real.log ((a + b : ℕ) : ℝ) := by
        have : 0 ≤ Real.log ((a + b : ℕ) : ℝ) := Real.log_nonneg (by
          exact_mod_cast (by omega : 1 ≤ a + b))
        linarith
      have hlog2a : Real.log ((a + b : ℕ) : ℝ) ≤ Real.log (2 * (a : ℝ)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a + b ≤ 2 * a))
      have hmain := three_mul_sq_mul_one_add_log_lt_eval_dArcais_two ha16
      have ha_pos : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
      have hbPb_pos : 0 < (b : ℝ) * (dArcais ℝ b).eval 2 := by linarith
      have hcomb :
          (b : ℝ) * (dArcais ℝ b).eval 2 / (2 * (a : ℝ) ^ 2) *
              ((dArcais ℝ (a - 1)).eval 2 - 3 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ)))) ≤
            -(b : ℝ) * (dArcais ℝ b).eval 2 * (1 + Real.log ((a + b : ℕ) : ℝ)) +
              ((b : ℝ) / (2 * (a : ℝ) ^ 2) * (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2 -
                (1 + Real.log ((a + b : ℕ) : ℝ))) := by
        have hstep1 :
            (b : ℝ) * (dArcais ℝ b).eval 2 / (2 * (a : ℝ) ^ 2) *
              ((dArcais ℝ (a - 1)).eval 2 -
                3 * (a : ℝ) ^ 2 * (1 + Real.log ((a + b : ℕ) : ℝ))) =
            -(b : ℝ) * (dArcais ℝ b).eval 2 * (1 + Real.log ((a + b : ℕ) : ℝ)) +
              ((b : ℝ) / (2 * (a : ℝ) ^ 2) * (dArcais ℝ (a - 1)).eval 2 * (dArcais ℝ b).eval 2 -
                (1 / 2) * ((b : ℝ) * (dArcais ℝ b).eval 2) *
                  (1 + Real.log ((a + b : ℕ) : ℝ))) := by
          field_simp [ha_pos.ne']
          ring
        have hstep2 :
            1 + Real.log ((a + b : ℕ) : ℝ) ≤
              (1 / 2) * ((b : ℝ) * (dArcais ℝ b).eval 2) * (1 + Real.log ((a + b : ℕ) : ℝ)) := by
          nlinarith
        have hstep3 :
            (b : ℝ) * (dArcais ℝ b).eval 2 / (2 * (a : ℝ) ^ 2) *
                ((dArcais ℝ (a - 1)).eval 2 - 3 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ)))) ≤
              (b : ℝ) * (dArcais ℝ b).eval 2 / (2 * (a : ℝ) ^ 2) *
                ((dArcais ℝ (a - 1)).eval 2 -
                  3 * (a : ℝ) ^ 2 * (1 + Real.log ((a + b : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
        linarith
      have hpos_lhs :
          0 < (b : ℝ) * (dArcais ℝ b).eval 2 / (2 * (a : ℝ) ^ 2) *
            ((dArcais ℝ (a - 1)).eval 2 - 3 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ)))) :=
        mul_pos (div_pos hbPb_pos (by positivity)) (sub_pos.mpr hmain)
      linarith

/-- Strict log-superadditivity of the D'Arcais polynomials at `x = 2`: for all integers `a ≥ 1`
and `b ≥ 1` with `a + b ≥ 5`,
`(dArcais ℝ (a + b)).eval 2 < (dArcais ℝ a).eval 2 * (dArcais ℝ b).eval 2`. -/
theorem eval_dArcais_two_add_lt_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 5 ≤ a + b) :
    (dArcais ℝ (a + b)).eval 2 < (dArcais ℝ a).eval 2 * (dArcais ℝ b).eval 2 := by
  have h := eval_dArcaisBessenrodtOno_two_pos ha hb hab
  rwa [eval_dArcaisBessenrodtOno, sub_pos] at h

/-! ### Section 3: Largest Real Root of the Turán Polynomial and the $(6, 4)$ Clause -/

/-- The **largest real root** $x_{a, b}$ of the D'Arcais Turán difference polynomial
`dArcaisTuranDelta ℝ a b`, defined as `sSup {x : ℝ | (dArcaisTuranDelta ℝ a b).eval x = 0}`. -/
noncomputable def dArcaisTuranLargestRoot (a b : ℕ) : ℝ :=
  sSup {x : ℝ | (dArcaisTuranDelta ℝ a b).eval x = 0}

/-- Definitional unfolding of `dArcaisTuranLargestRoot`. -/
theorem dArcaisTuranLargestRoot_def (a b : ℕ) :
    dArcaisTuranLargestRoot a b = sSup {x : ℝ | (dArcaisTuranDelta ℝ a b).eval x = 0} := by rfl

/-- For `1 ≤ a` and every `b : ℕ`, `0` is a real root of `dArcaisTuranDelta ℝ a b`. -/
theorem zero_mem_dArcaisTuranDelta_zeroSet {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (dArcaisTuranDelta ℝ a b).eval 0 = 0 := by
  rw [eval_dArcaisTuranDelta, eval_zero_dArcais ℝ (b + 1), ite_eq_right (Nat.succ_ne_zero b),
    mul_zero, eval_zero_dArcais ℝ a, ite_eq_right (by omega : a ≠ 0), zero_mul, sub_self]

/-- For `b + 1 < a`, the set of real roots of `dArcaisTuranDelta ℝ a b` is finite. -/
theorem finite_dArcaisTuranDelta_zeroSet {a b : ℕ} (hab : b + 1 < a) :
    {x : ℝ | (dArcaisTuranDelta ℝ a b).eval x = 0}.Finite := by
  have hne : dArcaisTuranDelta ℝ a b ≠ 0 := by
    intro h0
    have hdeg := natDegree_dArcaisTuranDelta ℝ hab
    rw [h0, natDegree_zero] at hdeg
    omega
  refine (dArcaisTuranDelta ℝ a b).roots.toFinset.finite_toSet.subset fun x hx ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne]
  exact hx

/-- For `b + 1 < a`, `dArcaisTuranLargestRoot a b` is itself a root of `dArcaisTuranDelta ℝ a b`. -/
theorem eval_dArcaisTuranDelta_largestRoot {a b : ℕ} (hab : b + 1 < a) :
    (dArcaisTuranDelta ℝ a b).eval (dArcaisTuranLargestRoot a b) = 0 := by
  rw [dArcaisTuranLargestRoot_def]
  exact Set.Nonempty.csSup_mem ⟨0, zero_mem_dArcaisTuranDelta_zeroSet (by omega) b⟩
    (finite_dArcaisTuranDelta_zeroSet hab)

/-- For `b + 1 < a`, every real root `x` of `dArcaisTuranDelta ℝ a b` satisfies
`x ≤ dArcaisTuranLargestRoot a b`. -/
theorem le_dArcaisTuranLargestRoot_of_eval_eq_zero {a b : ℕ} (hab : b + 1 < a) {x : ℝ}
    (hx : (dArcaisTuranDelta ℝ a b).eval x = 0) :
    x ≤ dArcaisTuranLargestRoot a b := by
  rw [dArcaisTuranLargestRoot_def]
  exact le_csSup (finite_dArcaisTuranDelta_zeroSet hab).bddAbove hx

/-- For `b + 1 < a`, `dArcaisTuranDelta ℝ a b` is strictly positive on
`(dArcaisTuranLargestRoot a b, ∞)`. -/
theorem eval_dArcaisTuranDelta_pos_of_largestRoot_lt {a b : ℕ} (hab : b + 1 < a) {x : ℝ}
    (hx : dArcaisTuranLargestRoot a b < x) :
    0 < (dArcaisTuranDelta ℝ a b).eval x :=
  zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
    (fun _ hy ↦ (le_dArcaisTuranLargestRoot_of_eval_eq_zero hab hy).trans_lt hx)
    (leadingCoeff_dArcaisTuranDelta_pos hab).le

/-- For `b + 1 < a`, `dArcaisTuranDelta ℝ a b` is nonnegative on
`[dArcaisTuranLargestRoot a b, ∞)`. -/
theorem eval_dArcaisTuranDelta_nonneg_of_largestRoot_le {a b : ℕ} (hab : b + 1 < a) {x : ℝ}
    (hx : dArcaisTuranLargestRoot a b ≤ x) :
    0 ≤ (dArcaisTuranDelta ℝ a b).eval x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [eval_dArcaisTuranDelta_largestRoot hab]
  · exact (eval_dArcaisTuranDelta_pos_of_largestRoot_lt hab hlt).le

/-- The largest real root $x_{6, 4}$ of `dArcaisTuranDelta ℝ 6 4` satisfies `2 < x_{6, 4}`. -/
theorem two_lt_dArcaisTuranLargestRoot_six_four :
    2 < dArcaisTuranLargestRoot 6 4 := by
  by_contra! hle
  have hnonneg := eval_dArcaisTuranDelta_nonneg_of_largestRoot_le (by omega : 4 + 1 < 6) hle
  linarith [dArcaisTuranDelta_six_four_eval_two]

/-- For every real `x ≥ dArcaisTuranLargestRoot 6 4`, `(dArcaisTuranDelta ℝ 6 4).eval x ≥ 0`. -/
theorem eval_dArcaisTuranDelta_six_four_nonneg_of_largestRoot_le {x : ℝ}
    (hx : dArcaisTuranLargestRoot 6 4 ≤ x) :
    0 ≤ (dArcaisTuranDelta ℝ 6 4).eval x :=
  eval_dArcaisTuranDelta_nonneg_of_largestRoot_le (by omega : 4 + 1 < 6) hx

end Papers.arxiv_2108_00191
