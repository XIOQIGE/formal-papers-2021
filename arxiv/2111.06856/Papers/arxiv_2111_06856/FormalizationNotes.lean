module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Reviriego, Alfonso Sánchez-Macián,
   Stefan Walzer, Peter C. Dillinger, "Approximate Membership Query Filters with a False
   Positive Free Set", arXiv:2111.06856, https://arxiv.org/abs/2111.06856. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06856.MemoryAnalysis
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Formalization Notes and Boundary Witnesses for `arXiv:2111.06856`

This module provides compiling witnesses under standard Lean axioms documenting three minor
boundary/arithmetic discrepancies in `main.tex` (`arXiv:2111.06856`),
paired with the sharp repaired statements proved in `Papers.arxiv_2111_06856.MemoryAnalysis`.

## Main results

* `Papers.arxiv_2111_06856.tf_strict_ineq_boundary_witness`: at `s = 100, r = 4, t = 3200`
  (all standing hypotheses hold, with `t / 2^{r-1} > 2 s`), `optATF` gives `a = 1`, for which
  `t / 2^{r + a - 1} = 2 * s` (not strictly `< 2 * s` as written at `main.tex:316`), while both
  `a = 1` and `a = 2` attain the exact global minimum of `memTF`.
* `Papers.arxiv_2111_06856.cMin_strict_ineq_boundary_witness`: at `s = 100, r = 4, t = 800`,
  `cMin = 1 + ⌈t / (s * 2^{r-1})⌉ = 2` achieves `(s + f) / cMin = s` (not strictly `< s` as written
  at `main.tex:375`), confirming that `≤ s` is the exact characterization (`cMin_minimal_le`).
* `Papers.arxiv_2111_06856.if_example_1_8_bits_witness`: at `t / (s * 2^{r-1}) = 1.8`, both
  `a = 0` and `a = 1` tie at `3` extra bits in Eq. (`eqra`) (`main.tex:401`), rather than `4` as
  noted in prose at `main.tex:415`.
-/

public section

namespace Papers.arxiv_2111_06856

/-- Boundary witness for `main.tex:316` (Two Filters `a` selection): under standing hypotheses
`s = 100 > 0`, `r = 4 > 1`, `t = 3200` (`t / 2^{r-1} = 400 > 200 = 2 * s`), the formula
`a = ⌈log₂(t / (2^{r-1} * s))⌉ - 1` yields `a = 1`, for which `t / 2^{r + a - 1} = 2 * s`
(refuting strict `< 2 * s`), while `a = 1` and `a = 2` tie for the exact global minimum memory. -/
theorem tf_strict_ineq_boundary_witness (ε : ℝ) (hε : 0 ≤ 1 + ε) :
    let s : ℝ := 100
    let t : ℝ := 3200
    let r : ℕ := 4
    2 * s < t / (2 : ℝ) ^ (r - 1) ∧
    optATF s t r = 1 ∧
    ¬ (t / (2 : ℝ) ^ (r + optATF s t r - 1) < 2 * s) ∧
    t / (2 : ℝ) ^ (r + optATF s t r - 1) = 2 * s ∧
    memTF s t ε r 1 = memTF s t ε r 2 ∧
    ∀ a : ℕ, memTF s t ε r 1 ≤ memTF s t ε r a := by
  intro s t r
  have hgt : 2 * s < t / (2 : ℝ) ^ (r - 1) := by dsimp [s, t, r]; norm_num
  have hlog4 : Real.logb 2 (t / ((2 : ℝ) ^ (r - 1) * s)) = 2 := by
    have hval : t / ((2 : ℝ) ^ (r - 1) * s) = (2 : ℝ) ^ (2 : ℕ) := by dsimp [s, t, r]; norm_num
    rw [hval, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have ha : optATF s t r = 1 := by
    rw [optATF_eq_ceil_sub_one hgt, hlog4, Nat.ceil_ofNat]
  have heq : t / (2 : ℝ) ^ (r + optATF s t r - 1) = 2 * s := by
    rw [ha]; dsimp [s, t, r]; norm_num
  have htie : memTF s t ε r 1 = memTF s t ε r 2 := by
    have hdiff := memTF_succ_sub s t ε (r := r) (by dsimp [r]; omega) 1
    have hzero : s - t / (2 : ℝ) ^ (r + 1) = 0 := by dsimp [s, t, r]; norm_num
    rw [hzero, mul_zero] at hdiff
    linarith
  have hmin : ∀ a : ℕ, memTF s t ε r 1 ≤ memTF s t ε r a := by
    intro a
    rw [← ha]
    exact memTF_optATF_le (by dsimp [s]; norm_num) hε (by dsimp [r]; norm_num) a
  exact ⟨hgt, ha, by linarith, heq, htie, hmin⟩

/-- Boundary witness for `main.tex:375-380` (Eq. `eqfmin`): under standing hypotheses
`s = 100 > 0`, `r = 4 > 1`, `t = 800`, we have `cMin = 1 + ⌈t / (s * 2^{r-1})⌉ = 2` and
`(s + t / 2^{r-1}) / cMin = s` (refuting strict `< s`, while confirming `≤ s`). -/
theorem cMin_strict_ineq_boundary_witness :
    let s : ℝ := 100
    let t : ℝ := 800
    let r : ℕ := 4
    cMin s t r 0 = 2 ∧
    ¬ ((s + t / (2 : ℝ) ^ (r - 1)) / (cMin s t r 0 : ℝ) < s) ∧
    (s + t / (2 : ℝ) ^ (r - 1)) / (cMin s t r 0 : ℝ) = s := by
  intro s t r
  have hc_le : cMin s t r 0 ≤ 2 := by
    rw [← cMin_minimal_le (by dsimp [s]; norm_num) (by omega : 0 < 2)]
    dsimp [s, t, r]; norm_num
  have hc_not_le1 : ¬ cMin s t r 0 ≤ 1 := by
    rw [← cMin_minimal_le (by dsimp [s]; norm_num) (by omega : 0 < 1)]
    dsimp [s, t, r]; norm_num
  have hc : cMin s t r 0 = 2 := by omega
  have heq : (s + t / (2 : ℝ) ^ (r - 1)) / (cMin s t r 0 : ℝ) = s := by
    rw [hc]; dsimp [s, t, r]; norm_num
  exact ⟨hc, by linarith, heq⟩

/-- Arithmetic witness for the worked example at `main.tex:415`: when `t / (s * 2^{r-1}) = 1.8`,
`optAIF = 1` and both `a = 0` (`cMin = 3`) and `a = 1` (`cMin = 2`) require `3` bits in Eq.
(`eqra`), rather than `4` as written in prose at `main.tex:415`, confirming the exact tie while
reducing FPP from `2^{-r}` to `2^{-(r+1)}`. -/
theorem if_example_1_8_bits_witness {s t : ℝ} {r : ℕ} (hs : 0 < s) (hr : 1 ≤ r)
    (hratio : t / (s * (2 : ℝ) ^ (r - 1)) = 9 / 5) :
    cMin s t r 0 = 3 ∧ optAIF s t r = 1 ∧ cMin s t r 1 = 2 ∧
      ifExtraBits s t r 0 = 3 ∧ ifExtraBits s t r 1 = 3 ∧
      ifExtraBits s t r 0 ≠ 4 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
  have ht_eq : t = (9 / 5 : ℝ) * (s * (2 : ℝ) ^ (r - 1)) := by
    have hpos : 0 < s * (2 : ℝ) ^ (r - 1) := mul_pos hs hpow_pos
    rw [← hratio]; field_simp [hpos.ne']
  have ht : 0 < t := by rw [ht_eq]; positivity
  have ht_div : t / (2 : ℝ) ^ (r - 1) = (9 / 5 : ℝ) * s := by
    rw [ht_eq]; field_simp [hpow_pos.ne']
  have hc_le3 : cMin s t r 0 ≤ 3 := by
    rw [← cMin_minimal_le hs (by omega : 0 < 3), add_zero, ht_div]
    norm_num; linarith
  have hc_not_le2 : ¬ cMin s t r 0 ≤ 2 := by
    rw [← cMin_minimal_le hs (by omega : 0 < 2), add_zero, ht_div]
    norm_num; linarith
  have hc0 : cMin s t r 0 = 3 := by omega
  have hopt : optAIF s t r = 1 := by
    have h := optAIF_eq_ceil_logb (r := r) hs ht
    dsimp only at h
    rw [hratio] at h
    have hgt1 : (1 : ℝ) < 9 / 5 := by norm_num
    rw [h]
    simp only [hgt1, ↓reduceIte]
    have hlog_pos : 0 < Real.logb 2 (9 / 5 : ℝ) := Real.logb_pos (by norm_num) hgt1
    have hlog_le1 : Real.logb 2 (9 / 5 : ℝ) ≤ 1 := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
        (by norm_num : (9 / 5 : ℝ) ≤ 2)
      rwa [Real.logb_self_eq_one (by norm_num)] at this
    have hle1 : Nat.ceil (Real.logb 2 (9 / 5 : ℝ)) ≤ 1 := Nat.ceil_le.mpr (by simpa using hlog_le1)
    have hge1 : 1 ≤ Nat.ceil (Real.logb 2 (9 / 5 : ℝ)) := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      have := Nat.ceil_eq_zero.mp h0
      linarith
    omega
  have hc1 : cMin s t r 1 = 2 := by
    rw [← hopt]
    exact cMin_after_optAIF_eq_two hs ht hr
  have hex0 : ifExtraBits s t r 0 = 3 := by rw [ifExtraBits_zero, hc0]
  have hex1 : ifExtraBits s t r 1 = 3 := by
    rw [← hopt, ifExtraBits_optAIF hs ht hr, hopt]
  exact ⟨hc0, hopt, hc1, hex0, hex1, by omega⟩

/-- Concrete unconditional instantiation of `if_example_1_8_bits_witness` at
`s = 100`, `t = 1440`, `r = 4` (`1440 / (100 * 2^3) = 1.8 = 9 / 5`). -/
theorem if_example_1_8_concrete_witness :
    cMin 100 1440 4 0 = 3 ∧ optAIF 100 1440 4 = 1 ∧ cMin 100 1440 4 1 = 2 ∧
      ifExtraBits 100 1440 4 0 = 3 ∧ ifExtraBits 100 1440 4 1 = 3 ∧
      ifExtraBits 100 1440 4 0 ≠ 4 :=
  if_example_1_8_bits_witness (by norm_num) (by omega) (by norm_num)

end Papers.arxiv_2111_06856
