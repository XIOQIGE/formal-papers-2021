module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ennis, William Holland, Omer
   Mujawar, Aadit Narayanan, Frank Neubrander, Marie Neubrander, Christina Simino, "Words in
   Random Binary Sequences I", arXiv:2107.01029 (v1), https://arxiv.org/abs/2107.01029. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2107_01029.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Papers.arxiv_2107_01029.GeneratingFunctions
import Papers.arxiv_2107_01029.ThreeLetterRecurrences

/-!
# Closed-Form Counts, Generating Functions, Moments, and Tail Bounds for `HHT` and `HTT`

This module formalizes Corollary 3.4 of Ennis, Holland, Mujawar, Narayanan, Neubrander, Neubrander,
and Simino, *Words in Random Binary Sequences I* (`arXiv:2107.01029v1`), together with the
corresponding results for the bit-complement dual words `TTH` and `THH`, under standard Lean
axioms.

## Main declarations

- `firstAppearanceCount_HHT_eq_fib_sub_one`, `firstAppearanceCount_HTT_eq_fib_sub_one`,
  `firstAppearanceCount_TTH_eq_fib_sub_one`, `firstAppearanceCount_THH_eq_fib_sub_one`: the
  Fibonacci-minus-one identity $a_W(n) = F_n - 1$ for $n \ge 1$ and $W \in \{HHT, HTT, TTH, THH\}$.
- `firstAppearanceCount_HHT_closedForm`, `firstAppearanceCount_HTT_closedForm`,
  `firstAppearanceCount_HHT_round`, `firstAppearanceCount_HTT_round` (and duals): Binet closed
  form and nearest-integer rounding formula `(\ref{HHTa})`
  $a_W(n) = \mathrm{Round}\!\left[\frac{1}{\sqrt{5}}\left(\frac{1+\sqrt{5}}{2}\right)^n\right] - 1$.
- `partialGenFun_HHT`, `partialGenFun_HTT`, `hasSum_genFun_HHT`, `genFun_HHT`, `hasSum_genFun_HTT`,
  `genFun_HTT` (and duals): partial generating polynomials $f_{W,m}(x)$ and rational generating
  function $f_W(x) = \frac{-x^3}{-x^3 + 2x - 1}$ for $|x| < \frac{\sqrt{5} - 1}{2}$.
- `expectedFlips_HHT`, `varianceFlips_HHT`, `stdDevFlips_HHT` (and for `HTT`, `TTH`, `THH`):
  expected waiting time $\mu_W = 8$, variance $\mathrm{Var}_W = 24$, and standard deviation
  $\sigma_W = \sqrt{24}$.
- `probAtLeast_HHT`, `probAtLeast_HTT` (and duals), `probAtLeast_HHT_fifteen`, and
  `abs_probAtLeast_HHT_fifteen_sub`: tail probability
  $p_W(\ge N) = \frac{2 a_W(N+1) - a_W(N-1)}{2^{N-1}}$ for $N \ge 2$ and the numerical estimate
  $p_{HHT}(\ge 15) = \frac{399}{4096} \approx 0.1$.

## Source correspondence

- Corollary 3.4 and equation `(\ref{HHTa})`: `PaperFinalEdits.tex`, Section 3 (lines 439–488).

## Formalization Notes

None.
-/

open Filter Topology
open scoped BigOperators ENNReal NNReal

public section

namespace Papers.arxiv_2107_01029

/-! ### Fibonacci-minus-one counts and rounding formula `(\ref{HHTa})` -/

private theorem fib_sub_one_add_three {n : ℕ} (hn : 1 ≤ n) :
    Nat.fib (n + 3) - 1 = 2 * (Nat.fib (n + 2) - 1) - (Nat.fib n - 1) := by
  have hpos1 : 1 ≤ Nat.fib n := Nat.fib_pos.mpr (by omega)
  have hpos2 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
  have hf1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have hf2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  omega

/-- Corollary 3.4 (`W = HHT`): for every $n \ge 1$, $a_{HHT}(n) = F_n - 1$. -/
theorem firstAppearanceCount_HHT_eq_fib_sub_one {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHHT n = Nat.fib n - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn1
    · simp [firstAppearanceCount_HHT_one]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn1) with rfl | hn2
    · simp [firstAppearanceCount_HHT_two]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · have hfib3 : Nat.fib 3 = 2 := by decide
      rw [firstAppearanceCount_HHT_three, hfib3]
    have hn4 : 4 ≤ n := Nat.succ_le_of_lt hn3
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [firstAppearanceCount_HHT_add_three (by omega : 1 ≤ k),
      ih (k + 2) (by omega) (by omega), ih k (by omega) (by omega),
      fib_sub_one_add_three (by omega : 1 ≤ k)]

/-- Corollary 3.4 (`W = HTT`): for every $n \ge 1$, $a_{HTT}(n) = F_n - 1$. -/
theorem firstAppearanceCount_HTT_eq_fib_sub_one {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHTT n = Nat.fib n - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn1
    · simp [firstAppearanceCount_HTT_one]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn1) with rfl | hn2
    · simp [firstAppearanceCount_HTT_two]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · have hfib3 : Nat.fib 3 = 2 := by decide
      rw [firstAppearanceCount_HTT_three, hfib3]
    have hn4 : 4 ≤ n := Nat.succ_le_of_lt hn3
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [firstAppearanceCount_HTT_add_three (by omega : 1 ≤ k),
      ih (k + 2) (by omega) (by omega), ih k (by omega) (by omega),
      fib_sub_one_add_three (by omega : 1 ≤ k)]

/-- Dual Fibonacci-minus-one identity for `W = TTH`: $a_{TTH}(n) = F_n - 1$ for all $n \ge 1$. -/
theorem firstAppearanceCount_TTH_eq_fib_sub_one {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordTTH n = Nat.fib n - 1 := by
  rw [firstAppearanceCount_TTH_eq_HHT]
  exact firstAppearanceCount_HHT_eq_fib_sub_one hn

/-- Dual Fibonacci-minus-one identity for `W = THH`: $a_{THH}(n) = F_n - 1$ for all $n \ge 1$. -/
theorem firstAppearanceCount_THH_eq_fib_sub_one {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordTHH n = Nat.fib n - 1 := by
  rw [firstAppearanceCount_THH_eq_HTT]
  exact firstAppearanceCount_HTT_eq_fib_sub_one hn

private theorem real_fib_sub_one_eq_binet {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.fib n - 1 : ℕ) : ℝ) =
      (1 / Real.sqrt 5) * (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) - 1 := by
  have hpos : 1 ≤ Nat.fib n := Nat.fib_pos.mpr (by omega)
  rw [Nat.cast_sub hpos, Nat.cast_one, Real.coe_fib_eq n]
  have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  have hgc : Real.goldenConj = (1 - Real.sqrt 5) / 2 := rfl
  rw [hgr, hgc]
  ring

/-- Corollary 3.4 (Binet closed form for `HHT`): for every $n \ge 1$,
$a_{HHT}(n) = \frac{1}{\sqrt{5}}\left[\left(\frac{1+\sqrt{5}}{2}\right)^n -
\left(\frac{1-\sqrt{5}}{2}\right)^n\right] - 1$. -/
theorem firstAppearanceCount_HHT_closedForm {n : ℕ} (hn : 1 ≤ n) :
    (firstAppearanceCount wordHHT n : ℝ) =
      (1 / Real.sqrt 5) * (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) - 1 := by
  rw [firstAppearanceCount_HHT_eq_fib_sub_one hn]
  exact real_fib_sub_one_eq_binet hn

/-- Corollary 3.4 (Binet closed form for `HTT`): for every $n \ge 1$,
$a_{HTT}(n) = \frac{1}{\sqrt{5}}\left[\left(\frac{1+\sqrt{5}}{2}\right)^n -
\left(\frac{1-\sqrt{5}}{2}\right)^n\right] - 1$. -/
theorem firstAppearanceCount_HTT_closedForm {n : ℕ} (hn : 1 ≤ n) :
    (firstAppearanceCount wordHTT n : ℝ) =
      (1 / Real.sqrt 5) * (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) - 1 := by
  rw [firstAppearanceCount_HTT_eq_fib_sub_one hn]
  exact real_fib_sub_one_eq_binet hn

private theorem round_goldenRatio_pow_div_sqrt5 (n : ℕ) :
    round ((1 / Real.sqrt 5) * ((1 + Real.sqrt 5) / 2) ^ n) = (Nat.fib n : ℤ) := by
  rw [round_eq_iff]
  have hfib : ((Nat.fib n : ℤ) : ℝ) =
      (Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5 := by
    exact_mod_cast Real.coe_fib_eq n
  rw [hfib]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hsqrt5 : 2 < Real.sqrt 5 := by
    rw [← hsqrt4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := by linarith
  have hconj_abs : |Real.goldenConj| ≤ 1 := by
    rw [abs_le]
    exact ⟨le_of_lt Real.neg_one_lt_goldenConj,
      le_of_lt (lt_trans Real.goldenConj_neg zero_lt_one)⟩
  have hpow_abs : |Real.goldenConj ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hconj_abs
  have herr_abs : |Real.goldenConj ^ n / Real.sqrt 5| < 1 / 2 := by
    rw [abs_div, abs_of_pos hsqrt5_pos]
    calc
      |Real.goldenConj ^ n| / Real.sqrt 5 ≤ 1 / Real.sqrt 5 :=
        div_le_div_of_nonneg_right hpow_abs (le_of_lt hsqrt5_pos)
      _ < 1 / 2 := by
        rw [div_lt_div_iff₀ hsqrt5_pos (by norm_num)]
        linarith
  have herr := abs_lt.mp herr_abs
  have hgr : (1 + Real.sqrt 5) / 2 = Real.goldenRatio := rfl
  rw [hgr]
  have hdiff : (1 / Real.sqrt 5) * Real.goldenRatio ^ n -
      (Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5 =
      Real.goldenConj ^ n / Real.sqrt 5 := by
    ring
  constructor <;> linarith

/-- Corollary 3.4 (``, `W = HHT`): for every $n \ge 1$,
$a_{HHT}(n) = \mathrm{Round}\!\left[\frac{1}{\sqrt{5}}
\left(\frac{1+\sqrt{5}}{2}\right)^n\right] - 1$. -/
theorem firstAppearanceCount_HHT_round {n : ℕ} (hn : 1 ≤ n) :
    (firstAppearanceCount wordHHT n : ℤ) =
      round ((1 / Real.sqrt 5) * ((1 + Real.sqrt 5) / 2) ^ n) - 1 := by
  have hpos : 1 ≤ Nat.fib n := Nat.fib_pos.mpr (by omega)
  rw [firstAppearanceCount_HHT_eq_fib_sub_one hn, Nat.cast_sub hpos, Nat.cast_one,
    round_goldenRatio_pow_div_sqrt5 n]

/-- Corollary 3.4 (``, `W = HTT`): for every $n \ge 1$,
$a_{HTT}(n) = \mathrm{Round}\!\left[\frac{1}{\sqrt{5}}
\left(\frac{1+\sqrt{5}}{2}\right)^n\right] - 1$. -/
theorem firstAppearanceCount_HTT_round {n : ℕ} (hn : 1 ≤ n) :
    (firstAppearanceCount wordHTT n : ℤ) =
      round ((1 / Real.sqrt 5) * ((1 + Real.sqrt 5) / 2) ^ n) - 1 := by
  have hpos : 1 ≤ Nat.fib n := Nat.fib_pos.mpr (by omega)
  rw [firstAppearanceCount_HTT_eq_fib_sub_one hn, Nat.cast_sub hpos, Nat.cast_one,
    round_goldenRatio_pow_div_sqrt5 n]

/-- Dual rounding formula for `W = TTH`: for every $n \ge 1$,
$a_{TTH}(n) = \mathrm{Round}\!\left[\frac{1}{\sqrt{5}}
\left(\frac{1+\sqrt{5}}{2}\right)^n\right] - 1$. -/
theorem firstAppearanceCount_TTH_round {n : ℕ} (hn : 1 ≤ n) :
    (firstAppearanceCount wordTTH n : ℤ) =
      round ((1 / Real.sqrt 5) * ((1 + Real.sqrt 5) / 2) ^ n) - 1 := by
  rw [firstAppearanceCount_TTH_eq_HHT]
  exact firstAppearanceCount_HHT_round hn

/-- Dual rounding formula for `W = THH`: for every $n \ge 1$,
$a_{THH}(n) = \mathrm{Round}\!\left[\frac{1}{\sqrt{5}}
\left(\frac{1+\sqrt{5}}{2}\right)^n\right] - 1$. -/
theorem firstAppearanceCount_THH_round {n : ℕ} (hn : 1 ≤ n) :
    (firstAppearanceCount wordTHH n : ℤ) =
      round ((1 / Real.sqrt 5) * ((1 + Real.sqrt 5) / 2) ^ n) - 1 := by
  rw [firstAppearanceCount_THH_eq_HTT]
  exact firstAppearanceCount_HTT_round hn

/-! ### Partial and infinite generating functions for `HHT`, `HTT`, `TTH`, and `THH` -/

private theorem no_overlap_rec3_real {W : List Bool} (hW : W = wordHTT ∨ W = wordHHT)
    {n : ℕ} (hn : 4 ≤ n) :
    (firstAppearanceCount W n : ℝ) =
      2 * (firstAppearanceCount W (n - 1) : ℝ) +
        0 * (firstAppearanceCount W (n - 2) : ℝ) +
        (-1) * (firstAppearanceCount W (n - 3) : ℝ) := by
  have hsum :
      (firstAppearanceCount W n : ℝ) + (firstAppearanceCount W (n - 3) : ℝ) =
        2 * (firstAppearanceCount W (n - 1) : ℝ) := by
    have hnat := firstAppearanceCount_no_overlap_add_three_sum hW (by omega : 1 ≤ n - 3)
    have h3 : n - 3 + 3 = n := by omega
    have h2 : n - 3 + 2 = n - 1 := by omega
    rw [h3, h2] at hnat
    exact_mod_cast hnat
  linarith

private theorem partialGenFun_no_overlap {W : List Bool} (hW : W = wordHTT ∨ W = wordHHT)
    (ha1 : firstAppearanceCount W 1 = 0) (ha2 : firstAppearanceCount W 2 = 0)
    (ha3 : firstAppearanceCount W 3 = 1) {m : ℕ} (hm : 3 ≤ m) {x : ℝ} (hx : x ≠ 0)
    (hden : -x ^ 3 + 2 * x - 1 ≠ 0) :
    partialGenFun W m x =
      (-x ^ 3 / (-x ^ 3 + 2 * x - 1)) *
        (1 - x ^ m *
          ((firstAppearanceCount W (m + 1) : ℝ) / x ^ 2 -
            (firstAppearanceCount W (m - 1) : ℝ) / x -
            (firstAppearanceCount W m : ℝ))) := by
  have hden' : (-1 : ℝ) * x ^ 3 + 0 * x ^ 2 + 2 * x - 1 ≠ 0 := by
    convert hden using 1
    ring
  rw [partialGenFun_def,
    rec3_partialGenFun (a := fun n ↦ (firstAppearanceCount W n : ℝ))
      (by exact_mod_cast ha1) (by exact_mod_cast ha2) (by exact_mod_cast ha3)
      (fun n hn ↦ no_overlap_rec3_real hW hn) hm hx hden']
  have hden_eq : (-1 : ℝ) * x ^ 3 + 0 * x ^ 2 + 2 * x - 1 = -x ^ 3 + 2 * x - 1 := by ring
  rw [hden_eq]
  congr 2
  ring

/-- Corollary 3.4 (`W = HHT`, partial generating function): for $m \ge 3$, $x \ne 0$, and
$-x^3 + 2x - 1 \ne 0$,
$$f_{HHT,m}(x) = \frac{-x^3}{-x^3 + 2x - 1}\left(1 - x^m\left(\frac{a_{HHT}(m+1)}{x^2} -
\frac{a_{HHT}(m-1)}{x} - a_{HHT}(m)\right)\right).$$ -/
theorem partialGenFun_HHT {m : ℕ} (hm : 3 ≤ m) {x : ℝ} (hx : x ≠ 0)
    (hden : -x ^ 3 + 2 * x - 1 ≠ 0) :
    partialGenFun wordHHT m x =
      (-x ^ 3 / (-x ^ 3 + 2 * x - 1)) *
        (1 - x ^ m *
          ((firstAppearanceCount wordHHT (m + 1) : ℝ) / x ^ 2 -
            (firstAppearanceCount wordHHT (m - 1) : ℝ) / x -
            (firstAppearanceCount wordHHT m : ℝ))) :=
  partialGenFun_no_overlap (Or.inr rfl) firstAppearanceCount_HHT_one
    firstAppearanceCount_HHT_two firstAppearanceCount_HHT_three hm hx hden

/-- Corollary 3.4 (`W = HTT`, partial generating function): for $m \ge 3$, $x \ne 0$, and
$-x^3 + 2x - 1 \ne 0$,
$$f_{HTT,m}(x) = \frac{-x^3}{-x^3 + 2x - 1}\left(1 - x^m\left(\frac{a_{HTT}(m+1)}{x^2} -
\frac{a_{HTT}(m-1)}{x} - a_{HTT}(m)\right)\right).$$ -/
theorem partialGenFun_HTT {m : ℕ} (hm : 3 ≤ m) {x : ℝ} (hx : x ≠ 0)
    (hden : -x ^ 3 + 2 * x - 1 ≠ 0) :
    partialGenFun wordHTT m x =
      (-x ^ 3 / (-x ^ 3 + 2 * x - 1)) *
        (1 - x ^ m *
          ((firstAppearanceCount wordHTT (m + 1) : ℝ) / x ^ 2 -
            (firstAppearanceCount wordHTT (m - 1) : ℝ) / x -
            (firstAppearanceCount wordHTT m : ℝ))) :=
  partialGenFun_no_overlap (Or.inl rfl) firstAppearanceCount_HTT_one
    firstAppearanceCount_HTT_two firstAppearanceCount_HTT_three hm hx hden

/-- Dual partial generating function for `W = TTH`. -/
theorem partialGenFun_TTH {m : ℕ} (hm : 3 ≤ m) {x : ℝ} (hx : x ≠ 0)
    (hden : -x ^ 3 + 2 * x - 1 ≠ 0) :
    partialGenFun wordTTH m x =
      (-x ^ 3 / (-x ^ 3 + 2 * x - 1)) *
        (1 - x ^ m *
          ((firstAppearanceCount wordTTH (m + 1) : ℝ) / x ^ 2 -
            (firstAppearanceCount wordTTH (m - 1) : ℝ) / x -
            (firstAppearanceCount wordTTH m : ℝ))) := by
  have hfn : firstAppearanceCount wordTTH = firstAppearanceCount wordHHT :=
    funext firstAppearanceCount_TTH_eq_HHT
  rw [partialGenFun_def, hfn, ← partialGenFun_def]
  exact partialGenFun_HHT hm hx hden

/-- Dual partial generating function for `W = THH`. -/
theorem partialGenFun_THH {m : ℕ} (hm : 3 ≤ m) {x : ℝ} (hx : x ≠ 0)
    (hden : -x ^ 3 + 2 * x - 1 ≠ 0) :
    partialGenFun wordTHH m x =
      (-x ^ 3 / (-x ^ 3 + 2 * x - 1)) *
        (1 - x ^ m *
          ((firstAppearanceCount wordTHH (m + 1) : ℝ) / x ^ 2 -
            (firstAppearanceCount wordTHH (m - 1) : ℝ) / x -
            (firstAppearanceCount wordTHH m : ℝ))) := by
  have hfn : firstAppearanceCount wordTHH = firstAppearanceCount wordHTT :=
    funext firstAppearanceCount_THH_eq_HTT
  rw [partialGenFun_def, hfn, ← partialGenFun_def]
  exact partialGenFun_HTT hm hx hden

private theorem fib_le_goldenRatio_pow (n : ℕ) : (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ n := by
  rw [Real.coe_fib_eq n]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hsqrt5_gt : 2 < Real.sqrt 5 := by
    rw [← hsqrt4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := by linarith
  have hgr_ge_one : 1 ≤ Real.goldenRatio := by
    have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    linarith
  have hgr_pow_ge_one : 1 ≤ Real.goldenRatio ^ n := one_le_pow₀ hgr_ge_one
  have hconj_abs : |Real.goldenConj| ≤ 1 := by
    rw [abs_le]
    exact ⟨le_of_lt Real.neg_one_lt_goldenConj,
      le_of_lt (lt_trans Real.goldenConj_neg zero_lt_one)⟩
  have hconj_pow_abs : |Real.goldenConj ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hconj_abs
  have hneg_conj : -Real.goldenConj ^ n ≤ Real.goldenRatio ^ n := by
    have hle : -Real.goldenConj ^ n ≤ |Real.goldenConj ^ n| := neg_le_abs _
    linarith
  have hgr_pow_nonneg : 0 ≤ Real.goldenRatio ^ n := pow_nonneg (le_of_lt Real.goldenRatio_pos) n
  rw [div_le_iff₀ hsqrt5_pos]
  nlinarith

private theorem cubic_den_ne_zero_of_abs_lt {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    -x ^ 3 + 2 * x - 1 ≠ 0 := by
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 3 := by
    rw [← hsqrt9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx1 : 1 - x ≠ 0 := by
    have := (abs_lt.mp hx).2
    linarith
  have hgr_mul : Real.goldenRatio * ((Real.sqrt 5 - 1) / 2) = 1 := by
    have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    rw [hgr]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hphi_x : |Real.goldenRatio * x| < 1 := by
    rw [abs_mul, abs_of_pos Real.goldenRatio_pos, ← hgr_mul]
    exact mul_lt_mul_of_pos_left hx Real.goldenRatio_pos
  have hpsi_abs : |Real.goldenConj| < Real.goldenRatio := by
    rw [abs_of_neg Real.goldenConj_neg]
    have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    have hgc : Real.goldenConj = (1 - Real.sqrt 5) / 2 := rfl
    linarith
  have hpsi_x : |Real.goldenConj * x| < 1 := by
    rw [abs_mul]
    calc
      |Real.goldenConj| * |x| ≤ Real.goldenRatio * |x| :=
        mul_le_mul_of_nonneg_right (le_of_lt hpsi_abs) (abs_nonneg x)
      _ < 1 := by simpa [abs_mul, abs_of_pos Real.goldenRatio_pos] using hphi_x
  have h1 : 1 - Real.goldenRatio * x ≠ 0 := by
    have := (abs_lt.mp hphi_x).2
    linarith
  have h2 : 1 - Real.goldenConj * x ≠ 0 := by
    have := (abs_lt.mp hpsi_x).2
    linarith
  have hquad : (1 - Real.goldenRatio * x) * (1 - Real.goldenConj * x) = -(x ^ 2 + x - 1) := by
    linear_combination -x * Real.goldenRatio_add_goldenConj +
      x ^ 2 * Real.goldenRatio_mul_goldenConj
  have hquad_ne : x ^ 2 + x - 1 ≠ 0 := by
    intro h0
    rw [h0, neg_zero] at hquad
    exact mul_ne_zero h1 h2 hquad
  have hfac : -x ^ 3 + 2 * x - 1 = (1 - x) * (x ^ 2 + x - 1) := by ring
  rw [hfac]
  exact mul_ne_zero hx1 hquad_ne

private theorem hasSum_genFun_no_overlap {W : List Bool} (hW : W = wordHTT ∨ W = wordHHT)
    (ha1 : firstAppearanceCount W 1 = 0) (ha2 : firstAppearanceCount W 2 = 0)
    (ha3 : firstAppearanceCount W 3 = 1)
    (hfib : ∀ {n : ℕ}, 1 ≤ n → firstAppearanceCount W n = Nat.fib n - 1)
    {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    HasSum (fun n : ℕ ↦ (firstAppearanceCount W (n + 1) : ℝ) * x ^ (n + 1))
      (-x ^ 3 / (-x ^ 3 + 2 * x - 1)) := by
  have hden : (-1 : ℝ) * x ^ 3 + 0 * x ^ 2 + 2 * x - 1 ≠ 0 := by
    convert cubic_den_ne_zero_of_abs_lt hx using 1
    ring
  have hgr_mul : Real.goldenRatio * ((Real.sqrt 5 - 1) / 2) = 1 := by
    have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    rw [hgr]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hxR : ‖x‖ * Real.goldenRatio < 1 := by
    rw [Real.norm_eq_abs, mul_comm, ← hgr_mul]
    exact mul_lt_mul_of_pos_left hx Real.goldenRatio_pos
  have ha_bound : ∀ n : ℕ, ‖(firstAppearanceCount W n : ℝ)‖ ≤ 1 * Real.goldenRatio ^ n := by
    intro n
    rw [Real.norm_natCast, one_mul]
    cases n with
    | zero =>
      have hlen : W.length = 3 := by
        rcases hW with rfl | rfl
        · exact length_wordHTT
        · exact length_wordHHT
      rw [firstAppearanceCount_threeLetter_zero hlen]
      simp
    | succ k =>
      have hpos : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
      rw [hfib (by omega : 1 ≤ k + 1), Nat.cast_sub hpos, Nat.cast_one]
      have hle := fib_le_goldenRatio_pow (k + 1)
      linarith
  have hres :=
    rec3_hasSum_of_bound (a := fun n ↦ (firstAppearanceCount W n : ℝ))
      (by exact_mod_cast ha1) (by exact_mod_cast ha2) (by exact_mod_cast ha3)
      (fun n hn ↦ no_overlap_rec3_real hW hn) hden
      (le_of_lt Real.goldenRatio_pos) hxR ha_bound
  have hden_eq : (-1 : ℝ) * x ^ 3 + 0 * x ^ 2 + 2 * x - 1 = -x ^ 3 + 2 * x - 1 := by ring
  rwa [hden_eq] at hres

/-- Corollary 3.4 (`W = HHT`): for $|x| < \frac{\sqrt{5} - 1}{2}$,
$\sum_{n=0}^\infty a_{HHT}(n+1) x^{n+1} = \frac{-x^3}{-x^3 + 2x - 1}$. -/
theorem hasSum_genFun_HHT {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    HasSum (fun n : ℕ ↦ (firstAppearanceCount wordHHT (n + 1) : ℝ) * x ^ (n + 1))
      (-x ^ 3 / (-x ^ 3 + 2 * x - 1)) :=
  hasSum_genFun_no_overlap (Or.inr rfl) firstAppearanceCount_HHT_one
    firstAppearanceCount_HHT_two firstAppearanceCount_HHT_three
    firstAppearanceCount_HHT_eq_fib_sub_one hx

/-- Corollary 3.4 (`W = HHT`): for $|x| < \frac{\sqrt{5} - 1}{2}$,
$f_{HHT}(x) = \frac{-x^3}{-x^3 + 2x - 1}$. -/
theorem genFun_HHT {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    genFun wordHHT x = -x ^ 3 / (-x ^ 3 + 2 * x - 1) := by
  rw [genFun_def, FormalMultilinearSeries.sum, genSeries_def]
  have h0 : HasSum (fun n : ℕ ↦
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦
        if k = 0 then 0 else (firstAppearanceCount wordHHT k : ℝ)) n (fun _ ↦ x))
      (-x ^ 3 / (-x ^ 3 + 2 * x - 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, FormalMultilinearSeries.ofScalars_apply_eq, ↓reduceIte,
      pow_zero, smul_eq_mul, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, sub_zero]
    exact hasSum_genFun_HHT hx
  exact h0.tsum_eq

/-- Corollary 3.4 (`W = HTT`): for $|x| < \frac{\sqrt{5} - 1}{2}$,
$\sum_{n=0}^\infty a_{HTT}(n+1) x^{n+1} = \frac{-x^3}{-x^3 + 2x - 1}$. -/
theorem hasSum_genFun_HTT {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    HasSum (fun n : ℕ ↦ (firstAppearanceCount wordHTT (n + 1) : ℝ) * x ^ (n + 1))
      (-x ^ 3 / (-x ^ 3 + 2 * x - 1)) :=
  hasSum_genFun_no_overlap (Or.inl rfl) firstAppearanceCount_HTT_one
    firstAppearanceCount_HTT_two firstAppearanceCount_HTT_three
    firstAppearanceCount_HTT_eq_fib_sub_one hx

/-- Corollary 3.4 (`W = HTT`): for $|x| < \frac{\sqrt{5} - 1}{2}$,
$f_{HTT}(x) = \frac{-x^3}{-x^3 + 2x - 1}$. -/
theorem genFun_HTT {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    genFun wordHTT x = -x ^ 3 / (-x ^ 3 + 2 * x - 1) := by
  rw [genFun_def, FormalMultilinearSeries.sum, genSeries_def]
  have h0 : HasSum (fun n : ℕ ↦
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦
        if k = 0 then 0 else (firstAppearanceCount wordHTT k : ℝ)) n (fun _ ↦ x))
      (-x ^ 3 / (-x ^ 3 + 2 * x - 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, FormalMultilinearSeries.ofScalars_apply_eq, ↓reduceIte,
      pow_zero, smul_eq_mul, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, sub_zero]
    exact hasSum_genFun_HTT hx
  exact h0.tsum_eq

/-- Dual generating series identity for `W = TTH` on $|x| < \frac{\sqrt{5} - 1}{2}$. -/
theorem hasSum_genFun_TTH {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    HasSum (fun n : ℕ ↦ (firstAppearanceCount wordTTH (n + 1) : ℝ) * x ^ (n + 1))
      (-x ^ 3 / (-x ^ 3 + 2 * x - 1)) := by
  simpa only [firstAppearanceCount_TTH_eq_HHT] using hasSum_genFun_HHT hx

/-- Dual generating function identity for `W = TTH` on $|x| < \frac{\sqrt{5} - 1}{2}$. -/
theorem genFun_TTH {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    genFun wordTTH x = -x ^ 3 / (-x ^ 3 + 2 * x - 1) := by
  have hfn : firstAppearanceCount wordTTH = firstAppearanceCount wordHHT :=
    funext firstAppearanceCount_TTH_eq_HHT
  rw [genFun_def, genSeries_def, hfn, ← genSeries_def, ← genFun_def]
  exact genFun_HHT hx

/-- Dual generating series identity for `W = THH` on $|x| < \frac{\sqrt{5} - 1}{2}$. -/
theorem hasSum_genFun_THH {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    HasSum (fun n : ℕ ↦ (firstAppearanceCount wordTHH (n + 1) : ℝ) * x ^ (n + 1))
      (-x ^ 3 / (-x ^ 3 + 2 * x - 1)) := by
  simpa only [firstAppearanceCount_THH_eq_HTT] using hasSum_genFun_HTT hx

/-- Dual generating function identity for `W = THH` on $|x| < \frac{\sqrt{5} - 1}{2}$. -/
theorem genFun_THH {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    genFun wordTHH x = -x ^ 3 / (-x ^ 3 + 2 * x - 1) := by
  have hfn : firstAppearanceCount wordTHH = firstAppearanceCount wordHTT :=
    funext firstAppearanceCount_THH_eq_HTT
  rw [genFun_def, genSeries_def, hfn, ← genSeries_def, ← genFun_def]
  exact genFun_HTT hx

/-! ### Expectation, variance, and standard deviation for `HHT`, `HTT`, `TTH`, and `THH` -/

private theorem half_lt_goldenConj_neg : (1 / 2 : ℝ) < (Real.sqrt 5 - 1) / 2 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hsqrt5 : 2 < Real.sqrt 5 := by
    rw [← hsqrt4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private theorem hasDerivAt_cubic_rat {x : ℝ} (hden : -x ^ 3 + 2 * x - 1 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -t ^ 3 / (-t ^ 3 + 2 * t - 1))
      (x ^ 2 * (3 - 4 * x) / (-x ^ 3 + 2 * x - 1) ^ 2) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ -t ^ 3) (-3 * x ^ 2) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul (-1 : ℝ)
  have hq : HasDerivAt (fun t : ℝ ↦ -t ^ 3 + 2 * t - 1) (-3 * x ^ 2 + 2) x := by
    have h1 := ((hasDerivAt_pow 3 x).const_mul (-1 : ℝ)).add ((hasDerivAt_id x).const_mul (2 : ℝ))
    simpa using h1.sub_const (1 : ℝ)
  have hdiv := hp.div hq hden
  have hval :
      (-3 * x ^ 2 * (-x ^ 3 + 2 * x - 1) - -x ^ 3 * (-3 * x ^ 2 + 2)) /
          (-x ^ 3 + 2 * x - 1) ^ 2 =
        x ^ 2 * (3 - 4 * x) / (-x ^ 3 + 2 * x - 1) ^ 2 := by
    ring
  rwa [hval] at hdiv

private theorem deriv_cubic_rat_half :
    deriv (fun t : ℝ ↦ -t ^ 3 / (-t ^ 3 + 2 * t - 1)) (1 / 2) = 16 := by
  have hden : -((1 / 2 : ℝ) ^ 3) + 2 * (1 / 2 : ℝ) - 1 ≠ 0 := by norm_num
  rw [(hasDerivAt_cubic_rat hden).deriv]
  norm_num

private theorem deriv_deriv_cubic_rat_half :
    deriv (deriv (fun t : ℝ ↦ -t ^ 3 / (-t ^ 3 + 2 * t - 1))) (1 / 2) = 320 := by
  have hcont : Continuous (fun t : ℝ ↦ -t ^ 3 + 2 * t - 1) := by fun_prop
  have hopen : IsOpen {t : ℝ | -t ^ 3 + 2 * t - 1 ≠ 0} := isOpen_ne.preimage hcont
  have hnhds : {t : ℝ | -t ^ 3 + 2 * t - 1 ≠ 0} ∈ 𝓝 (1 / 2 : ℝ) :=
    hopen.mem_nhds (by norm_num)
  have hev :
      deriv (fun t : ℝ ↦ -t ^ 3 / (-t ^ 3 + 2 * t - 1)) =ᶠ[𝓝 (1 / 2 : ℝ)]
        fun t : ℝ ↦ t ^ 2 * (3 - 4 * t) / (-t ^ 3 + 2 * t - 1) ^ 2 := by
    filter_upwards [hnhds] with t ht
    exact (hasDerivAt_cubic_rat ht).deriv
  rw [hev.deriv_eq]
  have hn : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (3 - 4 * t))
      (2 * (1 / 2 : ℝ) * (3 - 4 * (1 / 2 : ℝ)) + (1 / 2 : ℝ) ^ 2 * (-4)) (1 / 2) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (1 / 2 : ℝ) ^ 1) (1 / 2) :=
      hasDerivAt_pow 2 (1 / 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ 3 - 4 * t) (-4) (1 / 2) := by
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (4 : ℝ)).const_sub (3 : ℝ)
    convert h1.mul h2 using 1
    ring
  have hq : HasDerivAt (fun t : ℝ ↦ -t ^ 3 + 2 * t - 1)
      (-3 * (1 / 2 : ℝ) ^ 2 + 2) (1 / 2) := by
    have h1 := ((hasDerivAt_pow 3 (1 / 2 : ℝ)).const_mul (-1 : ℝ)).add
      ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 : ℝ))
    simpa using h1.sub_const (1 : ℝ)
  have hd : HasDerivAt (fun t : ℝ ↦ (-t ^ 3 + 2 * t - 1) ^ 2)
      (2 * (-((1 / 2 : ℝ) ^ 3) + 2 * (1 / 2 : ℝ) - 1) ^ 1 * (-3 * (1 / 2 : ℝ) ^ 2 + 2)) (1 / 2) :=
    hq.pow 2
  have hden2 : (-((1 / 2 : ℝ) ^ 3) + 2 * (1 / 2 : ℝ) - 1) ^ 2 ≠ 0 := by norm_num
  change deriv ((fun t : ℝ ↦ t ^ 2 * (3 - 4 * t)) /
    fun t : ℝ ↦ (-t ^ 3 + 2 * t - 1) ^ 2) (1 / 2) = 320
  rw [(hn.div hd hden2).deriv]
  norm_num

private theorem expectedFlips_eq_eight_of_hasSum {W : List Bool}
    (hg : ∀ x : ℝ, |x| < (Real.sqrt 5 - 1) / 2 →
      HasSum (fun n : ℕ ↦ (firstAppearanceCount W (n + 1) : ℝ) * x ^ (n + 1))
        (-x ^ 3 / (-x ^ 3 + 2 * x - 1))) :
    expectedFlips W = 8 := by
  rw [expectedFlips_eq_of_hasSum half_lt_goldenConj_neg hg, deriv_cubic_rat_half]
  norm_num

private theorem varianceFlips_eq_twentyFour_of_hasSum {W : List Bool}
    (hg : ∀ x : ℝ, |x| < (Real.sqrt 5 - 1) / 2 →
      HasSum (fun n : ℕ ↦ (firstAppearanceCount W (n + 1) : ℝ) * x ^ (n + 1))
        (-x ^ 3 / (-x ^ 3 + 2 * x - 1))) :
    varianceFlips W = 24 := by
  rw [varianceFlips_eq_of_hasSum half_lt_goldenConj_neg hg, deriv_deriv_cubic_rat_half,
    expectedFlips_eq_eight_of_hasSum hg]
  norm_num

/-- Corollary 3.4 (`W = HHT`): the expected number of fair coin flips until `HHT` first appears is
$\mu_{HHT} = 8$. -/
theorem expectedFlips_HHT : expectedFlips wordHHT = 8 :=
  expectedFlips_eq_eight_of_hasSum fun _ hx ↦ hasSum_genFun_HHT hx

/-- Corollary 3.4 (`W = HHT`): the variance of the number of fair coin flips until `HHT` first
appears is $\mathrm{Var}_{HHT} = 24$. -/
theorem varianceFlips_HHT : varianceFlips wordHHT = 24 :=
  varianceFlips_eq_twentyFour_of_hasSum fun _ hx ↦ hasSum_genFun_HHT hx

/-- Corollary 3.4 (`W = HHT`): the standard deviation of the number of fair coin flips until `HHT`
first appears is $\sigma_{HHT} = \sqrt{24}$. -/
theorem stdDevFlips_HHT : stdDevFlips wordHHT = Real.sqrt 24 := by
  rw [stdDevFlips_def, varianceFlips_HHT]

/-- Corollary 3.4 (`W = HTT`): the expected number of fair coin flips until `HTT` first appears is
$\mu_{HTT} = 8$. -/
theorem expectedFlips_HTT : expectedFlips wordHTT = 8 :=
  expectedFlips_eq_eight_of_hasSum fun _ hx ↦ hasSum_genFun_HTT hx

/-- Corollary 3.4 (`W = HTT`): the variance of the number of fair coin flips until `HTT` first
appears is $\mathrm{Var}_{HTT} = 24$. -/
theorem varianceFlips_HTT : varianceFlips wordHTT = 24 :=
  varianceFlips_eq_twentyFour_of_hasSum fun _ hx ↦ hasSum_genFun_HTT hx

/-- Corollary 3.4 (`W = HTT`): the standard deviation of the number of fair coin flips until `HTT`
first appears is $\sigma_{HTT} = \sqrt{24}$. -/
theorem stdDevFlips_HTT : stdDevFlips wordHTT = Real.sqrt 24 := by
  rw [stdDevFlips_def, varianceFlips_HTT]

/-- Dual expected waiting time for `W = TTH`: $\mu_{TTH} = 8$. -/
theorem expectedFlips_TTH : expectedFlips wordTTH = 8 :=
  expectedFlips_eq_eight_of_hasSum fun _ hx ↦ hasSum_genFun_TTH hx

/-- Dual variance for `W = TTH`: $\mathrm{Var}_{TTH} = 24$. -/
theorem varianceFlips_TTH : varianceFlips wordTTH = 24 :=
  varianceFlips_eq_twentyFour_of_hasSum fun _ hx ↦ hasSum_genFun_TTH hx

/-- Dual standard deviation for `W = TTH`: $\sigma_{TTH} = \sqrt{24}$. -/
theorem stdDevFlips_TTH : stdDevFlips wordTTH = Real.sqrt 24 := by
  rw [stdDevFlips_def, varianceFlips_TTH]

/-- Dual expected waiting time for `W = THH`: $\mu_{THH} = 8$. -/
theorem expectedFlips_THH : expectedFlips wordTHH = 8 :=
  expectedFlips_eq_eight_of_hasSum fun _ hx ↦ hasSum_genFun_THH hx

/-- Dual variance for `W = THH`: $\mathrm{Var}_{THH} = 24$. -/
theorem varianceFlips_THH : varianceFlips wordTHH = 24 :=
  varianceFlips_eq_twentyFour_of_hasSum fun _ hx ↦ hasSum_genFun_THH hx

/-- Dual standard deviation for `W = THH`: $\sigma_{THH} = \sqrt{24}$. -/
theorem stdDevFlips_THH : stdDevFlips wordTHH = Real.sqrt 24 := by
  rw [stdDevFlips_def, varianceFlips_THH]

/-! ### Tail probabilities $p_W(\ge N)$ and numerical approximation at $N = 15$ -/

private theorem probAtLeast_no_overlap {W : List Bool} (hW : W = wordHTT ∨ W = wordHHT)
    (ha1 : firstAppearanceCount W 1 = 0) (ha2 : firstAppearanceCount W 2 = 0)
    (ha3 : firstAppearanceCount W 3 = 1) {N : ℕ} (hN : 2 ≤ N) :
    probAtLeast W N =
      (2 * (firstAppearanceCount W (N + 1) : ℝ) - (firstAppearanceCount W (N - 1) : ℝ)) /
        (2 : ℝ) ^ (N - 1) := by
  rw [probAtLeast_def]
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [probAtMost_def, Finset.Icc_self, Finset.sum_singleton, firstAppearanceProb_def, ha1, ha3]
    norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN2) with rfl | hN3
  · have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    have ha4 : firstAppearanceCount W 4 = 2 := by
      have h := firstAppearanceCount_no_overlap_add_three_sum hW (n := 1) le_rfl
      rw [ha1, ha3] at h
      omega
    rw [probAtMost_def, hIcc, Finset.sum_pair (by decide), firstAppearanceProb_def,
      firstAppearanceProb_def, ha1, ha2, ha4]
    norm_num
  have hN4 : 4 ≤ N := Nat.succ_le_of_lt hN3
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hm3 : 3 ≤ m := by omega
  rw [Nat.add_sub_cancel, probAtMost_eq_partialGenFun,
    partialGenFun_no_overlap hW ha1 ha2 ha3 hm3 (by norm_num) (by norm_num)]
  have hrec :
      (firstAppearanceCount W (m + 2) : ℝ) + (firstAppearanceCount W (m - 1) : ℝ) =
        2 * (firstAppearanceCount W (m + 1) : ℝ) := by
    have hnat := firstAppearanceCount_no_overlap_add_three_sum hW (n := m - 1) (by omega)
    have h1 : m - 1 + 3 = m + 2 := by omega
    have h2 : m - 1 + 2 = m + 1 := by omega
    rw [h1, h2] at hnat
    exact_mod_cast hnat
  have hcoef : -((1 / 2 : ℝ) ^ 3) / (-((1 / 2 : ℝ) ^ 3) + 2 * (1 / 2 : ℝ) - 1) = 1 := by
    norm_num
  rw [hcoef]
  simp only [one_mul, sub_sub_cancel, one_div, inv_pow]
  have hlin :
      (firstAppearanceCount W (m + 1) : ℝ) / ((2 : ℝ) ^ 2)⁻¹ -
          (firstAppearanceCount W (m - 1) : ℝ) / (2 : ℝ)⁻¹ -
          (firstAppearanceCount W m : ℝ) =
        2 * (firstAppearanceCount W (m + 2) : ℝ) - (firstAppearanceCount W m : ℝ) := by
    have hdiv2 : (firstAppearanceCount W (m + 1) : ℝ) / ((2 : ℝ) ^ 2)⁻¹ =
        4 * (firstAppearanceCount W (m + 1) : ℝ) := by ring
    have hdiv1 : (firstAppearanceCount W (m - 1) : ℝ) / (2 : ℝ)⁻¹ =
        2 * (firstAppearanceCount W (m - 1) : ℝ) := by ring
    rw [hdiv2, hdiv1]
    linarith
  rw [hlin, div_eq_inv_mul]

/-- Corollary 3.4 (`W = HHT`): for every $N \ge 2$,
$p_{HHT}(\ge N) = \frac{2 a_{HHT}(N + 1) - a_{HHT}(N - 1)}{2^{N - 1}}$. -/
theorem probAtLeast_HHT {N : ℕ} (hN : 2 ≤ N) :
    probAtLeast wordHHT N =
      (2 * (firstAppearanceCount wordHHT (N + 1) : ℝ) -
          (firstAppearanceCount wordHHT (N - 1) : ℝ)) /
        (2 : ℝ) ^ (N - 1) :=
  probAtLeast_no_overlap (Or.inr rfl) firstAppearanceCount_HHT_one
    firstAppearanceCount_HHT_two firstAppearanceCount_HHT_three hN

/-- Corollary 3.4 (`W = HTT`): for every $N \ge 2$,
$p_{HTT}(\ge N) = \frac{2 a_{HTT}(N + 1) - a_{HTT}(N - 1)}{2^{N - 1}}$. -/
theorem probAtLeast_HTT {N : ℕ} (hN : 2 ≤ N) :
    probAtLeast wordHTT N =
      (2 * (firstAppearanceCount wordHTT (N + 1) : ℝ) -
          (firstAppearanceCount wordHTT (N - 1) : ℝ)) /
        (2 : ℝ) ^ (N - 1) :=
  probAtLeast_no_overlap (Or.inl rfl) firstAppearanceCount_HTT_one
    firstAppearanceCount_HTT_two firstAppearanceCount_HTT_three hN

/-- Dual tail probability formula for `W = TTH`: for every $N \ge 2$,
$p_{TTH}(\ge N) = \frac{2 a_{TTH}(N + 1) - a_{TTH}(N - 1)}{2^{N - 1}}$. -/
theorem probAtLeast_TTH {N : ℕ} (hN : 2 ≤ N) :
    probAtLeast wordTTH N =
      (2 * (firstAppearanceCount wordTTH (N + 1) : ℝ) -
          (firstAppearanceCount wordTTH (N - 1) : ℝ)) /
        (2 : ℝ) ^ (N - 1) := by
  have hfn : firstAppearanceCount wordTTH = firstAppearanceCount wordHHT :=
    funext firstAppearanceCount_TTH_eq_HHT
  simp only [probAtLeast_def, probAtMost_def, firstAppearanceProb_def, hfn]
  simp only [← firstAppearanceProb_def, ← probAtMost_def, ← probAtLeast_def]
  exact probAtLeast_HHT hN

/-- Dual tail probability formula for `W = THH`: for every $N \ge 2$,
$p_{THH}(\ge N) = \frac{2 a_{THH}(N + 1) - a_{THH}(N - 1)}{2^{N - 1}}$. -/
theorem probAtLeast_THH {N : ℕ} (hN : 2 ≤ N) :
    probAtLeast wordTHH N =
      (2 * (firstAppearanceCount wordTHH (N + 1) : ℝ) -
          (firstAppearanceCount wordTHH (N - 1) : ℝ)) /
        (2 : ℝ) ^ (N - 1) := by
  have hfn : firstAppearanceCount wordTHH = firstAppearanceCount wordHTT :=
    funext firstAppearanceCount_THH_eq_HTT
  simp only [probAtLeast_def, probAtMost_def, firstAppearanceProb_def, hfn]
  simp only [← firstAppearanceProb_def, ← probAtMost_def, ← probAtLeast_def]
  exact probAtLeast_HTT hN

/-- Corollary 3.4: $p_{HHT}(\ge 15) = \frac{399}{4096}$. -/
theorem probAtLeast_HHT_fifteen : probAtLeast wordHHT 15 = 399 / 4096 := by
  rw [probAtLeast_HHT (by omega : 2 ≤ 15),
    firstAppearanceCount_HHT_eq_fib_sub_one (by omega : 1 ≤ 16),
    firstAppearanceCount_HHT_eq_fib_sub_one (by omega : 1 ≤ 14)]
  norm_num

/-- Corollary 3.4: $|p_{HHT}(\ge 15) - \frac{1}{10}| < \frac{1}{100}$
($p_{HHT}(\ge 15) \approx 0.1$). -/
theorem abs_probAtLeast_HHT_fifteen_sub : |probAtLeast wordHHT 15 - 1 / 10| < 1 / 100 := by
  rw [probAtLeast_HHT_fifteen]
  norm_num

/-- Corollary 3.4: $p_{HTT}(\ge 15) = \frac{399}{4096}$. -/
theorem probAtLeast_HTT_fifteen : probAtLeast wordHTT 15 = 399 / 4096 := by
  rw [probAtLeast_HTT (by omega : 2 ≤ 15),
    firstAppearanceCount_HTT_eq_fib_sub_one (by omega : 1 ≤ 16),
    firstAppearanceCount_HTT_eq_fib_sub_one (by omega : 1 ≤ 14)]
  norm_num

/-- Corollary 3.4: $|p_{HTT}(\ge 15) - \frac{1}{10}| < \frac{1}{100}$
($p_{HTT}(\ge 15) \approx 0.1$). -/
theorem abs_probAtLeast_HTT_fifteen_sub : |probAtLeast wordHTT 15 - 1 / 10| < 1 / 100 := by
  rw [probAtLeast_HTT_fifteen]
  norm_num

end Papers.arxiv_2107_01029
