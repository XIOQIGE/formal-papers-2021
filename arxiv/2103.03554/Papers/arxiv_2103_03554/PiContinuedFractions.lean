module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirali Kadyrov, Nurdaulet Shynarbek,
   Alibek Orynbassar, "On the solutions of second order difference equations with variable
   coefficients", arXiv:2103.03554v2, https://arxiv.org/abs/2103.03554. Original paper
   copyright (c) 2021-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2103_03554.ContinuedFractions
public import Papers.arxiv_2103_03554.ShiftFactorization

import PaperLib.Analysis.SpecialFunctions.InverseBinomialArcsin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generalized Continued Fraction Representations of `8 / π^2` and `18 / π^2`

Formalization of Section 4 (`\label{thm:8pi2}`, `\label{thm:18pi2}`, lines 127–136 and
255–291) of S. Kadyrov, N. Shynarbek, and A. Orynbassar, *On the solutions of second order
difference equations with variable coefficients* (`arXiv:2103.03554v2`, 2024-02-01).

Using Corollary 1.3 (`homog_secondOrder_prod_of_init_ne_zero`), Theorem 1.2
(`homog_secondOrder_closedForm`), Lemma 1.4 (`cfSeq_factorization`), and the arcsine-squared
inverse central binomial series from `PaperLib.Analysis.SpecialFunctions.InverseBinomialArcsin`,
this module proves both Ramanujan Machine continued fraction formulas for `π^2`
unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2103.03554».cfSeqA8`, `Papers.«arxiv-2103.03554».cfSeqB8`:
  coefficients `a_n = -(2n - 1) n^3` and `b_n = 3n(n + 1) + 1` for `\label{thm:8pi2}`.
* `Papers.«arxiv-2103.03554».cfSeqA18`, `Papers.«arxiv-2103.03554».cfSeqB18`:
  coefficients `a_n = -4n^4 + 2n^3` and `b_n = n(5n + 6) + 2` for `\label{thm:18pi2}`.
* `Papers.«arxiv-2103.03554».approxNumSeq_cf8`, `Papers.«arxiv-2103.03554».approxDenSeq_cf8`,
  `Papers.«arxiv-2103.03554».hasSum_sherman_eq_3_78`:
  exact continuants `A_n = (2n + 2)! / 2^(n + 1)` and `B_n`, plus Sherman Eq. (3.78).
* `Papers.«arxiv-2103.03554».approxNumSeq_cf18`, `Papers.«arxiv-2103.03554».approxDenSeq_cf18`,
  `Papers.«arxiv-2103.03554».hasSum_sherman_eq_3_75`:
  exact continuants `A_n = (2n + 2)!` and `B_n`, plus Sherman Eq. (3.75).
* `Papers.«arxiv-2103.03554».tendsto_convs_cf8_eq_eight_div_pi_sq`,
  `Papers.«arxiv-2103.03554».tendsto_convs'_cf8_eq_eight_div_pi_sq`:
  Theorem 1.5 (`\label{thm:8pi2}`), showing both recursive convergents `A_n / B_n` and direct
  finite continued-fraction truncations converge to `8 / π^2`.
* `Papers.«arxiv-2103.03554».tendsto_convs_cf18_eq_eighteen_div_pi_sq`,
  `Papers.«arxiv-2103.03554».tendsto_convs'_cf18_eq_eighteen_div_pi_sq`:
  Theorem 1.6 (`\label{thm:18pi2}`), showing both recursive convergents `A_n / B_n` and direct
  finite continued-fraction truncations converge to `18 / π^2`.

## Source correspondence

From `interacttfssample.tex` (`arXiv:2103.03554v2`):

* Theorem 1.5 (`\label{thm:8pi2}`, lines 127–130; proof lines 258–278):
  `cfSeqA8`, `cfSeqB8`, `approxNumSeq_cf8`, `approxDenSeq_cf8`, `hasSum_sherman_eq_3_78`,
  `tendsto_convs_cf8_eq_eight_div_pi_sq`, `tendsto_convs'_cf8_eq_eight_div_pi_sq`.
* Theorem 1.6 (`\label{thm:18pi2}`, lines 133–136; proof lines 280–291):
  `cfSeqA18`, `cfSeqB18`, `approxNumSeq_cf18`, `approxDenSeq_cf18`, `hasSum_sherman_eq_3_75`,
  `tendsto_convs_cf18_eq_eighteen_div_pi_sq`, `tendsto_convs'_cf18_eq_eighteen_div_pi_sq`.

## Source notes

Inside the Section 4 proofs (lines 269, 275, 287), the source repeats the `∏_{j=1}^{i-1} c_i`
index typo from Theorem 1.2 (`\label{thm:mainh}`); the proofs here apply the repaired
`homog_secondOrder_closedForm` with `∏_{j=1}^{i-1} c_j`.
-/

public section

namespace Papers.arxiv_2103_03554

open Filter Finset Real
open scoped Nat Topology

/-! ### Shared factorial and continuant ratio helpers -/

private lemma prod_Icc_sq_eq_factorial_sq (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 = ((m ! : ℝ) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_Icc_split {α : Type*} [CommMonoid α] (f : ℕ → α) {i n : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (∏ j ∈ Finset.Icc 1 i, f j) * (∏ j ∈ Finset.Icc (i + 1) n, f j) =
      ∏ j ∈ Finset.Icc 1 n, f j := by
  have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Icc (i + 1) n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 i ∪ Finset.Icc (i + 1) n = Finset.Icc 1 n := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← Finset.prod_union hdisj, hunion]

private lemma approxDenSeq_eq_approxNumSeq_mul_sum {a b c d : ℕ → ℝ}
    (hcd_add : ∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n)
    (hcd_mul : ∀ n : ℕ, 1 ≤ n → c n * d n = -a n)
    (hd1 : d 1 = b 0)
    (hd_ne : ∀ n : ℕ, 1 ≤ n → d n ≠ 0) (n : ℕ) :
    approxDenSeq a b (n : ℤ) =
      approxNumSeq a b (n : ℤ) *
        ∑ i ∈ Finset.Icc 1 (n + 1),
          (∏ j ∈ Finset.Icc 1 (i - 1), c j) / (∏ j ∈ Finset.Icc 1 i, d j) := by
  have hA := homog_secondOrder_prod_of_init_ne_zero hcd_add hcd_mul
    (y := approxNumSeq a b) (by norm_num) (by simpa using hd1)
    (approxNumSeq_recurrence a b) n
  have hB := homog_secondOrder_closedForm hcd_add hcd_mul
    (y := approxDenSeq a b) (approxDenSeq_recurrence a b) n
  simp only [approxNumSeq_neg_one, one_mul] at hA
  simp only [approxDenSeq_neg_one, approxDenSeq_zero, mul_zero, sub_zero, one_mul, zero_mul,
    add_zero] at hB
  rw [hB, hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hsplit := prod_Icc_split d hi.1 hi.2
  have hprod_ne : (∏ j ∈ Finset.Icc 1 i, d j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hd_ne j (Finset.mem_Icc.mp hj).1
  rw [← hsplit]
  field_simp [hprod_ne]

private lemma two_mul_factorial_eq_choose_mul (i : ℕ) :
    ((2 * i)! : ℝ) = ((2 * i).choose i : ℝ) * ((i ! : ℝ) ^ 2) := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ 2 * i)
  rw [show 2 * i - i = i by omega] at h
  have hcast := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at hcast
  linarith

/-! ### Continued fraction for `8 / π^2` (Theorem 1.5, `\label{thm:8pi2}`) -/

/-- Partial numerators `a_n = -(2n - 1) n^3` for Theorem 1.5 (`\label{thm:8pi2}`). -/
def cfSeqA8 (n : ℕ) : ℝ := -(2 * (n : ℝ) - 1) * (n : ℝ) ^ 3

/-- Partial denominators `b_n = 3n(n + 1) + 1` for Theorem 1.5 (`\label{thm:8pi2}`). -/
def cfSeqB8 (n : ℕ) : ℝ := 3 * (n : ℝ) * ((n : ℝ) + 1) + 1

/-- Defining formula for `Papers.«arxiv-2103.03554».cfSeqA8`. -/
theorem cfSeqA8_def (n : ℕ) : cfSeqA8 n = -(2 * (n : ℝ) - 1) * (n : ℝ) ^ 3 := by
  unfold cfSeqA8
  rfl

/-- Defining formula for `Papers.«arxiv-2103.03554».cfSeqB8`. -/
theorem cfSeqB8_def (n : ℕ) : cfSeqB8 n = 3 * (n : ℝ) * ((n : ℝ) + 1) + 1 := by
  unfold cfSeqB8
  rfl

private def cfSeqD8 (n : ℕ) : ℝ := (n : ℝ) * (2 * (n : ℝ) - 1)

private def cfSeqC8 (n : ℕ) : ℝ := (n : ℝ) ^ 2

private lemma cfSeqD8_ne_zero {n : ℕ} (hn : 1 ≤ n) : cfSeqD8 n ≠ 0 := by
  dsimp only [cfSeqD8]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact mul_ne_zero (by linarith) (by linarith)

private lemma cfSeq8_cd_add (n : ℕ) : cfSeqC8 n + cfSeqD8 (n + 1) = cfSeqB8 n := by
  dsimp only [cfSeqC8, cfSeqD8, cfSeqB8]
  push_cast
  ring

private lemma cfSeq8_cd_mul (n : ℕ) : cfSeqC8 n * cfSeqD8 n = -cfSeqA8 n := by
  dsimp only [cfSeqC8, cfSeqD8, cfSeqA8]
  ring

private lemma prod_cfSeqD8 (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, cfSeqD8 j = ((2 * m)! : ℝ) / (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih]
    dsimp only [cfSeqD8]
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      pow_succ]
    push_cast
    ring

/-- Explicit formula (line 265) for the numerator continuants `A_n` of `cfSeqA8, cfSeqB8`:
`A_n = (n + 1)! (2n + 1)‼ = (2(n + 1))! / 2^(n + 1)`. -/
theorem approxNumSeq_cf8 (n : ℕ) :
    approxNumSeq cfSeqA8 cfSeqB8 (n : ℤ) =
      ((n + 1)! : ℝ) * ((2 * n + 1)‼ : ℝ) ∧
    approxNumSeq cfSeqA8 cfSeqB8 (n : ℤ) = ((2 * (n + 1))! : ℝ) / (2 : ℝ) ^ (n + 1) := by
  have hA := homog_secondOrder_prod_of_init_ne_zero (a := cfSeqA8) (b := cfSeqB8)
    (c := cfSeqC8) (d := cfSeqD8) (y := approxNumSeq cfSeqA8 cfSeqB8)
    (fun m _ ↦ cfSeq8_cd_add m) (fun m _ ↦ cfSeq8_cd_mul m) (by norm_num)
    (by norm_num [cfSeqD8, cfSeqB8]) (approxNumSeq_recurrence cfSeqA8 cfSeqB8) n
  simp only [approxNumSeq_neg_one, one_mul] at hA
  have hA2 : approxNumSeq cfSeqA8 cfSeqB8 (n : ℤ) =
      ((2 * (n + 1))! : ℝ) / (2 : ℝ) ^ (n + 1) := by
    rw [hA, prod_cfSeqD8]
  refine ⟨?_, hA2⟩
  rw [hA2]
  have hfac := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, Nat.doubleFactorial_two_mul] at hfac
  have hcast := congrArg (Nat.cast : ℕ → ℝ) hfac
  push_cast at hcast
  rw [hcast]
  field_simp

/-- Explicit formula (line 276) for the denominator continuants `B_n` of `cfSeqA8, cfSeqB8`:
`B_n = A_n * ∑_{k=0}^n (2^(k + 1) / ((k + 1)^2 * (2k + 2).choose (k + 1)))`, and `0 < B_n`. -/
theorem approxDenSeq_cf8 (n : ℕ) :
    approxDenSeq cfSeqA8 cfSeqB8 (n : ℤ) =
      approxNumSeq cfSeqA8 cfSeqB8 (n : ℤ) *
        ∑ k ∈ Finset.range (n + 1),
          (2 : ℝ) ^ (k + 1) /
            (((k + 1 : ℝ) ^ 2) * ((2 * (k + 1)).choose (k + 1) : ℝ)) ∧
    0 < approxDenSeq cfSeqA8 cfSeqB8 (n : ℤ) := by
  have hB := approxDenSeq_eq_approxNumSeq_mul_sum (a := cfSeqA8) (b := cfSeqB8)
    (c := cfSeqC8) (d := cfSeqD8) (fun m _ ↦ cfSeq8_cd_add m) (fun m _ ↦ cfSeq8_cd_mul m)
    (by norm_num [cfSeqD8, cfSeqB8]) (fun m hm ↦ cfSeqD8_ne_zero hm) n
  have hsum :
      (∑ i ∈ Finset.Icc 1 (n + 1),
        (∏ j ∈ Finset.Icc 1 (i - 1), cfSeqC8 j) / (∏ j ∈ Finset.Icc 1 i, cfSeqD8 j)) =
      ∑ k ∈ Finset.range (n + 1),
        (2 : ℝ) ^ (k + 1) / (((k + 1 : ℝ) ^ 2) * ((2 * (k + 1)).choose (k + 1) : ℝ)) := by
    have hIcc : Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).image (· + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hIcc, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel]
    have hc : ∏ j ∈ Finset.Icc 1 k, cfSeqC8 j = ((k ! : ℝ) ^ 2) :=
      prod_Icc_sq_eq_factorial_sq k
    have hd : ∏ j ∈ Finset.Icc 1 (k + 1), cfSeqD8 j =
        ((2 * (k + 1))! : ℝ) / (2 : ℝ) ^ (k + 1) := prod_cfSeqD8 (k + 1)
    rw [hc, hd, two_mul_factorial_eq_choose_mul (k + 1), Nat.factorial_succ]
    have hch_ne : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hch_ne, hfac_ne, hk_ne]
  have hBeq : approxDenSeq cfSeqA8 cfSeqB8 (n : ℤ) =
      approxNumSeq cfSeqA8 cfSeqB8 (n : ℤ) *
        ∑ k ∈ Finset.range (n + 1),
          (2 : ℝ) ^ (k + 1) / (((k + 1 : ℝ) ^ 2) * ((2 * (k + 1)).choose (k + 1) : ℝ)) := by
    rw [hB, hsum]
  refine ⟨hBeq, ?_⟩
  rw [hBeq, (approxNumSeq_cf8 n).2]
  have hA_pos : 0 < ((2 * (n + 1))! : ℝ) / (2 : ℝ) ^ (n + 1) := by positivity
  have hS_pos : 0 < ∑ k ∈ Finset.range (n + 1),
      (2 : ℝ) ^ (k + 1) / (((k + 1 : ℝ) ^ 2) * ((2 * (k + 1)).choose (k + 1) : ℝ)) := by
    refine Finset.sum_pos (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    have hch_pos : (0 : ℝ) < ((2 * (k + 1)).choose (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  exact mul_pos hA_pos hS_pos

/-- Sherman's series identity (Eq. (3.78) of `[sherman2000summation]`, cited at line 276):
`∑_{k=0}^∞ (k + 1)!^2 * 2^(k + 1) / ((k + 1)^2 * (2k + 2)!) = π^2 / 8`. -/
theorem hasSum_sherman_eq_3_78 :
    HasSum
      (fun k : ℕ ↦
        (((k + 1)! : ℝ) ^ 2 * (2 : ℝ) ^ (k + 1)) /
          (((k + 1 : ℝ) ^ 2) * ((2 * (k + 1))! : ℝ)))
      (π ^ 2 / 8) := by
  have hθ : (π / 2 : ℝ) ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have htsum := Real.tsum_pow_div_sq_mul_centralBinom_eq hθ
  have hsin : 4 * Real.sin ((π / 2) / 2) ^ 2 = 2 := by
    rw [show (π / 2 : ℝ) / 2 = π / 4 by ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsin] at htsum
  have hsumm := Real.summable_pow_div_sq_mul_centralBinom (u := 2) (by norm_num)
  have hhas : HasSum
      (fun k : ℕ ↦
        (2 : ℝ) ^ (k + 1) / (((k + 1 : ℝ) ^ 2) * ((2 * (k + 1)).choose (k + 1) : ℝ)))
      (π ^ 2 / 8) := by
    have hval : (π / 2 : ℝ) ^ 2 / 2 = π ^ 2 / 8 := by ring
    rw [← hval, ← htsum]
    exact hsumm.hasSum
  refine hhas.congr_fun fun k ↦ ?_
  rw [two_mul_factorial_eq_choose_mul (k + 1)]
  have hch_ne : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hfac_ne : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hch_ne, hfac_ne, hk_ne]

/-- **Theorem 1.5 (`\label{thm:8pi2}`)** (convergent `A_n / B_n` form):
the recursive convergents `(genContFractOfSeq cfSeqA8 cfSeqB8).convs n = A_n / B_n` converge to
`8 / π^2`. -/
theorem tendsto_convs_cf8_eq_eight_div_pi_sq :
    Tendsto (genContFractOfSeq cfSeqA8 cfSeqB8).convs atTop (𝓝 (8 / π ^ 2)) := by
  have hcongr (n : ℕ) :
      (genContFractOfSeq cfSeqA8 cfSeqB8).convs n =
        (∑ k ∈ Finset.range (n + 1),
          (((k + 1)! : ℝ) ^ 2 * (2 : ℝ) ^ (k + 1)) /
            (((k + 1 : ℝ) ^ 2) * ((2 * (k + 1))! : ℝ)))⁻¹ := by
    rw [genContFractOfSeq_convs_eq, (approxDenSeq_cf8 n).1]
    have hA_ne : approxNumSeq cfSeqA8 cfSeqB8 (n : ℤ) ≠ 0 := by
      rw [(approxNumSeq_cf8 n).2]
      positivity
    rw [div_mul_cancel_left₀ hA_ne]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [two_mul_factorial_eq_choose_mul (k + 1)]
    have hch_ne : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hfac_ne : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
    have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hch_ne, hfac_ne, hk_ne]
  have hsum_lim : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        (((k + 1)! : ℝ) ^ 2 * (2 : ℝ) ^ (k + 1)) /
          (((k + 1 : ℝ) ^ 2) * ((2 * (k + 1))! : ℝ)))
      atTop (𝓝 (π ^ 2 / 8)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hasSum_sherman_eq_3_78.tendsto_sum_nat
  have hpi_ne : (π ^ 2 / 8 : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  have hinv := (hsum_lim.inv₀ hpi_ne).congr (fun n ↦ (hcongr n).symm)
  rwa [show (π ^ 2 / 8 : ℝ)⁻¹ = 8 / π ^ 2 by ring] at hinv

/-- **Theorem 1.5 (`\label{thm:8pi2}`)** (direct finite truncation `convs'` form):
the direct finite continued-fraction evaluations
`(genContFractOfSeq cfSeqA8 cfSeqB8).convs' n = b_0 + a_1 / (b_1 + ... + a_n / b_n)` converge
to `8 / π^2`. -/
theorem tendsto_convs'_cf8_eq_eight_div_pi_sq :
    Tendsto (genContFractOfSeq cfSeqA8 cfSeqB8).convs' atTop (𝓝 (8 / π ^ 2)) := by
  refine tendsto_convs_cf8_eq_eight_div_pi_sq.congr fun n ↦ ?_
  refine genContFractOfSeq_convs_eq_convs' (a := cfSeqA8) (b := cfSeqB8) ?_ ?_ n
  · intro k
    dsimp only [cfSeqB8]
    positivity
  · intro k
    dsimp only [cfSeqA8, cfSeqB8]
    push_cast
    have h1 : (0 : ℝ) ≤ 2 * ((k : ℝ) + 2) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : (0 : ℝ) ≤ (2 * ((k : ℝ) + 2) - 1) * ((k : ℝ) + 2) ^ 3 := by positivity
    rw [neg_mul, abs_neg, abs_of_nonneg hpos]
    have hpoly :
        (3 * ((k : ℝ) + 1) * (((k : ℝ) + 1) + 1) + 1) *
            (3 * ((k : ℝ) + 2) * (((k : ℝ) + 2) + 1) + 1) -
          4 * ((2 * ((k : ℝ) + 2) - 1) * ((k : ℝ) + 2) ^ 3) =
          (k : ℝ) ^ 4 + 12 * (k : ℝ) ^ 3 + 45 * (k : ℝ) ^ 2 + 68 * (k : ℝ) + 37 := by ring
    have hnonneg :
        (0 : ℝ) ≤ (k : ℝ) ^ 4 + 12 * (k : ℝ) ^ 3 + 45 * (k : ℝ) ^ 2 + 68 * (k : ℝ) + 37 := by
      positivity
    linarith

/-! ### Continued fraction for `18 / π^2` (Theorem 1.6, `\label{thm:18pi2}`) -/

/-- Partial numerators `a_n = -4n^4 + 2n^3` for Theorem 1.6 (`\label{thm:18pi2}`). -/
def cfSeqA18 (n : ℕ) : ℝ := -4 * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3

/-- Partial denominators `b_n = n(5n + 6) + 2` for Theorem 1.6 (`\label{thm:18pi2}`). -/
def cfSeqB18 (n : ℕ) : ℝ := (n : ℝ) * (5 * (n : ℝ) + 6) + 2

/-- Defining formula for `Papers.«arxiv-2103.03554».cfSeqA18`. -/
theorem cfSeqA18_def (n : ℕ) : cfSeqA18 n = -4 * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 := by
  unfold cfSeqA18
  rfl

/-- Defining formula for `Papers.«arxiv-2103.03554».cfSeqB18`. -/
theorem cfSeqB18_def (n : ℕ) : cfSeqB18 n = (n : ℝ) * (5 * (n : ℝ) + 6) + 2 := by
  unfold cfSeqB18
  rfl

private def cfSeqD18 (n : ℕ) : ℝ := 2 * (n : ℝ) * (2 * (n : ℝ) - 1)

private def cfSeqC18 (n : ℕ) : ℝ := (n : ℝ) ^ 2

private lemma cfSeqD18_ne_zero {n : ℕ} (hn : 1 ≤ n) : cfSeqD18 n ≠ 0 := by
  dsimp only [cfSeqD18]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact mul_ne_zero (by linarith) (by linarith)

private lemma cfSeq18_cd_add (n : ℕ) : cfSeqC18 n + cfSeqD18 (n + 1) = cfSeqB18 n := by
  dsimp only [cfSeqC18, cfSeqD18, cfSeqB18]
  push_cast
  ring

private lemma cfSeq18_cd_mul (n : ℕ) : cfSeqC18 n * cfSeqD18 n = -cfSeqA18 n := by
  dsimp only [cfSeqC18, cfSeqD18, cfSeqA18]
  ring

private lemma prod_cfSeqD18 (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, cfSeqD18 j = ((2 * m)! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih]
    dsimp only [cfSeqD18]
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring

/-- Explicit formula (line 284) for the numerator continuants `A_n` of `cfSeqA18, cfSeqB18`:
`A_n = (2n + 2)!`. -/
theorem approxNumSeq_cf18 (n : ℕ) :
    approxNumSeq cfSeqA18 cfSeqB18 (n : ℤ) = ((2 * n + 2)! : ℝ) := by
  have hA := homog_secondOrder_prod_of_init_ne_zero (a := cfSeqA18) (b := cfSeqB18)
    (c := cfSeqC18) (d := cfSeqD18) (y := approxNumSeq cfSeqA18 cfSeqB18)
    (fun m _ ↦ cfSeq18_cd_add m) (fun m _ ↦ cfSeq18_cd_mul m) (by norm_num)
    (by norm_num [cfSeqD18, cfSeqB18]) (approxNumSeq_recurrence cfSeqA18 cfSeqB18) n
  simp only [approxNumSeq_neg_one, one_mul] at hA
  rw [hA, prod_cfSeqD18, show 2 * (n + 1) = 2 * n + 2 by omega]

/-- Explicit formula (line 287) for the denominator continuants `B_n` of `cfSeqA18, cfSeqB18`:
`B_n = A_n * ∑_{k=0}^n (k!^2 / (2k + 2)!)`, and `0 < B_n`. -/
theorem approxDenSeq_cf18 (n : ℕ) :
    approxDenSeq cfSeqA18 cfSeqB18 (n : ℤ) =
      approxNumSeq cfSeqA18 cfSeqB18 (n : ℤ) *
        ∑ k ∈ Finset.range (n + 1),
          ((k ! : ℝ) ^ 2) / ((2 * (k + 1))! : ℝ) ∧
    0 < approxDenSeq cfSeqA18 cfSeqB18 (n : ℤ) := by
  have hB := approxDenSeq_eq_approxNumSeq_mul_sum (a := cfSeqA18) (b := cfSeqB18)
    (c := cfSeqC18) (d := cfSeqD18) (fun m _ ↦ cfSeq18_cd_add m) (fun m _ ↦ cfSeq18_cd_mul m)
    (by norm_num [cfSeqD18, cfSeqB18]) (fun m hm ↦ cfSeqD18_ne_zero hm) n
  have hsum :
      (∑ i ∈ Finset.Icc 1 (n + 1),
        (∏ j ∈ Finset.Icc 1 (i - 1), cfSeqC18 j) / (∏ j ∈ Finset.Icc 1 i, cfSeqD18 j)) =
      ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ) ^ 2) / ((2 * (k + 1))! : ℝ) := by
    have hIcc : Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).image (· + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hIcc, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel]
    simp only [cfSeqC18]
    rw [prod_Icc_sq_eq_factorial_sq k, prod_cfSeqD18 (k + 1)]
  have hBeq : approxDenSeq cfSeqA18 cfSeqB18 (n : ℤ) =
      approxNumSeq cfSeqA18 cfSeqB18 (n : ℤ) *
        ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ) ^ 2) / ((2 * (k + 1))! : ℝ) := by
    rw [hB, hsum]
  refine ⟨hBeq, ?_⟩
  rw [hBeq, approxNumSeq_cf18 n]
  have hA_pos : (0 : ℝ) < ((2 * n + 2)! : ℝ) := by positivity
  have hS_pos : 0 < ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ) ^ 2) / ((2 * (k + 1))! : ℝ) :=
    Finset.sum_pos (fun k _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  exact mul_pos hA_pos hS_pos

/-- Sherman's series identity (Eq. (3.75) of `[sherman2000summation]`, cited at line 289):
`∑_{k=0}^∞ k!^2 / (2k + 2)! = π^2 / 18`. -/
theorem hasSum_sherman_eq_3_75 :
    HasSum (fun k : ℕ ↦ ((k ! : ℝ) ^ 2) / ((2 * (k + 1))! : ℝ)) (π ^ 2 / 18) := by
  have hθ : (π / 3 : ℝ) ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have htsum := Real.tsum_pow_div_sq_mul_centralBinom_eq hθ
  have hsin : 4 * Real.sin ((π / 3) / 2) ^ 2 = 1 := by
    rw [show (π / 3 : ℝ) / 2 = π / 6 by ring, Real.sin_pi_div_six]
    norm_num
  rw [hsin] at htsum
  have hsumm := Real.summable_pow_div_sq_mul_centralBinom (u := 1) (by norm_num)
  have hhas : HasSum
      (fun k : ℕ ↦
        (1 : ℝ) ^ (k + 1) / (((k + 1 : ℝ) ^ 2) * ((2 * (k + 1)).choose (k + 1) : ℝ)))
      (π ^ 2 / 18) := by
    have hval : (π / 3 : ℝ) ^ 2 / 2 = π ^ 2 / 18 := by ring
    rw [← hval, ← htsum]
    exact hsumm.hasSum
  refine hhas.congr_fun fun k ↦ ?_
  rw [one_pow, two_mul_factorial_eq_choose_mul (k + 1), Nat.factorial_succ]
  have hch_ne : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hch_ne, hfac_ne, hk_ne]

/-- **Theorem 1.6 (`\label{thm:18pi2}`)** (convergent `A_n / B_n` form):
the recursive convergents `(genContFractOfSeq cfSeqA18 cfSeqB18).convs n = A_n / B_n` converge to
`18 / π^2`. -/
theorem tendsto_convs_cf18_eq_eighteen_div_pi_sq :
    Tendsto (genContFractOfSeq cfSeqA18 cfSeqB18).convs atTop (𝓝 (18 / π ^ 2)) := by
  have hcongr (n : ℕ) :
      (genContFractOfSeq cfSeqA18 cfSeqB18).convs n =
        (∑ k ∈ Finset.range (n + 1), ((k ! : ℝ) ^ 2) / ((2 * (k + 1))! : ℝ))⁻¹ := by
    rw [genContFractOfSeq_convs_eq, (approxDenSeq_cf18 n).1]
    have hA_ne : approxNumSeq cfSeqA18 cfSeqB18 (n : ℤ) ≠ 0 := by
      rw [approxNumSeq_cf18 n]
      positivity
    rw [div_mul_cancel_left₀ hA_ne]
  have hsum_lim : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ) ^ 2) / ((2 * (k + 1))! : ℝ))
      atTop (𝓝 (π ^ 2 / 18)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hasSum_sherman_eq_3_75.tendsto_sum_nat
  have hpi_ne : (π ^ 2 / 18 : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  have hinv := (hsum_lim.inv₀ hpi_ne).congr (fun n ↦ (hcongr n).symm)
  rwa [show (π ^ 2 / 18 : ℝ)⁻¹ = 18 / π ^ 2 by ring] at hinv

/-- **Theorem 1.6 (`\label{thm:18pi2}`)** (direct finite truncation `convs'` form):
the direct finite continued-fraction evaluations
`(genContFractOfSeq cfSeqA18 cfSeqB18).convs' n = b_0 + a_1 / (b_1 + ... + a_n / b_n)` converge
to `18 / π^2`. -/
theorem tendsto_convs'_cf18_eq_eighteen_div_pi_sq :
    Tendsto (genContFractOfSeq cfSeqA18 cfSeqB18).convs' atTop (𝓝 (18 / π ^ 2)) := by
  refine tendsto_convs_cf18_eq_eighteen_div_pi_sq.congr fun n ↦ ?_
  refine genContFractOfSeq_convs_eq_convs' (a := cfSeqA18) (b := cfSeqB18) ?_ ?_ n
  · intro k
    dsimp only [cfSeqB18]
    positivity
  · intro k
    dsimp only [cfSeqA18, cfSeqB18]
    push_cast
    have hfac : 4 * ((k : ℝ) + 2) ^ 4 - 2 * ((k : ℝ) + 2) ^ 3 =
        2 * ((k : ℝ) + 2) ^ 3 * (2 * (k : ℝ) + 3) := by ring
    have hpos : (0 : ℝ) ≤ 4 * ((k : ℝ) + 2) ^ 4 - 2 * ((k : ℝ) + 2) ^ 3 := by
      rw [hfac]
      positivity
    have habs : |-4 * ((k : ℝ) + 2) ^ 4 + 2 * ((k : ℝ) + 2) ^ 3| =
        4 * ((k : ℝ) + 2) ^ 4 - 2 * ((k : ℝ) + 2) ^ 3 := by
      rw [show -4 * ((k : ℝ) + 2) ^ 4 + 2 * ((k : ℝ) + 2) ^ 3 =
          -(4 * ((k : ℝ) + 2) ^ 4 - 2 * ((k : ℝ) + 2) ^ 3) by ring, abs_neg,
        abs_of_nonneg hpos]
    rw [habs]
    have hdiff : ((k : ℝ) + 1) * (5 * ((k : ℝ) + 1) + 6) + 2 -
        (5 * (k : ℝ) ^ 2 + 16 * (k : ℝ) + 13) = 0 := by ring
    have hpoly :
        (((k : ℝ) + 1) * (5 * ((k : ℝ) + 1) + 6) + 2) *
            (((k : ℝ) + 2) * (5 * ((k : ℝ) + 2) + 6) + 2) -
          4 * (4 * ((k : ℝ) + 2) ^ 4 - 2 * ((k : ℝ) + 2) ^ 3) =
          9 * (k : ℝ) ^ 4 + 90 * (k : ℝ) ^ 3 + 315 * (k : ℝ) ^ 2 + 466 * (k : ℝ) + 250 := by
      ring
    have hnonneg :
        (0 : ℝ) ≤ 9 * (k : ℝ) ^ 4 + 90 * (k : ℝ) ^ 3 + 315 * (k : ℝ) ^ 2 + 466 * (k : ℝ) + 250 :=
      by positivity
    linarith [hdiff]

end Papers.arxiv_2103_03554
