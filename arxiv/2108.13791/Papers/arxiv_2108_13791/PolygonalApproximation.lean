module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihang Liu, Wilfredo O. Urbina, "On the
   Cantor set and the Cantor-Lebesgue functions", arXiv:2108.13791 (v1),
   https://arxiv.org/abs/2108.13791. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polygonal Approximations of the Cantor–Lebesgue Function

This module formalizes the geometric polygonal approximation construction of the Cantor–Lebesgue
function from Section 2 of Liu and Urbina, *On the Cantor set and the Cantor–Lebesgue functions*
(`arXiv:2108.13791v1`), proved under standard Lean axioms.

Starting from the clamped identity `cantorApprox 0 x = max 0 (min 1 x)` (equal to `x` on
`[0, 1]`, `0` on `(-∞, 0]`, and `1` on `[1, ∞)`), each successive approximant
`cantorApprox (n + 1)` rescales `cantorApprox n` by `1 / 2` on `[0, 1 / 3]`, takes the constant
value `1 / 2` on `(1 / 3, 2 / 3)` (matching `cantorApprox n` for all `n ≥ 1`), and rescales
`cantorApprox n` by `1 / 2` plus `1 / 2` on `[2 / 3, 1]`.

## Main definitions

* `Papers.arxiv_2108_13791.cantorApprox`: inductive sequence of polygonal approximants on `ℝ`.
* `Papers.arxiv_2108_13791.paperF3Raw`: verbatim 15-branch expression for the third approximant
  from the source text.

## Main results

* `cantorApprox_one_eq`, `cantorApprox_two_eq`, `cantorApprox_three_eq`: explicit closed-form
  formulas on `[0, 1]` for `n = 1, 2, 3`.
* `paperF3Raw_not_monotoneOn`, `paperF3Raw_not_continuousOn`: counterexamples showing that the
  verbatim formula `paperF3Raw` fails monotonicity and continuity on `[0, 1]`, contrasted with
  `monotone_cantorApprox 3` and `continuous_cantorApprox 3`.
* `continuous_cantorApprox`, `monotone_cantorApprox`: global continuity and monotonicity of each
  `cantorApprox n`.
* `abs_cantorApprox_succ_sub_le`, `abs_cantorApprox_sub_le_of_le`: uniform Cauchy bounds
  `|cantorApprox (n + 1) x - cantorApprox n x| ≤ 2⁻⁽ⁿ⁺¹⁾` and
  `|cantorApprox n x - cantorApprox m x| ≤ 2⁻ᵐ`.
* `cantorApprox_eq_of_notMem_preCantorSet`: stability of `cantorApprox n` on `[0, 1] \ C_m`
  for `m ≤ n`.
* `cantorFunction_mul_three_of_Icc`, `cantorFunction_eq_half_of_Icc`,
  `cantorFunction_three_mul_sub_two_of_Icc`: functional self-similarity equations for
  `TauCeti.cantorFunction`.
* `abs_cantorApprox_sub_cantorFunction_le`, `tendstoUniformly_cantorApprox_cantorFunction`,
  `cantorFunction_eq_cantorApprox_of_notMem_preCantorSet`: quantitative `2⁻ⁿ` uniform error
  bound, global uniform convergence `cantorApprox n → TauCeti.cantorFunction`, and exact
  agreement on `[0, 1] \ C_n`.

## Source correspondence and formalization notes

* Section 2 (polygonal approximants `F_1, F_2, F_3`, inductive recurrence `F_{n+1}`, Cauchy
  estimate, uniform convergence, and constancy off `C_n`): formalized in full.
* Statement discrepancy in `arXiv:2108.13791v1` (Section 2, 15-branch formula for `F_3`): on the
  subinterval `2 / 9 ≤ x ≤ 7 / 27`, the source text prints `(27 / 8) x - 1 / 4` instead of
  `(27 / 8) x - 1 / 2`. At `x = 2 / 9` and `x = 7 / 27`, `(27 / 8) x - 1 / 4` evaluates to
  `1 / 2` and `5 / 8` rather than `1 / 4` and `3 / 8`, causing a jump discontinuity and a drop
  from `paperF3Raw (13 / 54) = 9 / 16` to `paperF3Raw (5 / 18) = 3 / 8`. Replacing `- 1 / 4` by
  `- 1 / 2` restores continuity and monotonicity and matches `cantorApprox 3`.
-/

@[expose] public section

namespace Papers.arxiv_2108_13791

open Real Set Filter Topology

/-- Inductive polygonal approximants to the Cantor–Lebesgue function, extended constantly by `0` on
`(-∞, 0]` and by `1` on `[1, ∞)`. -/
noncomputable def cantorApprox : ℕ → ℝ → ℝ
  | 0, x => max 0 (min 1 x)
  | n + 1, x =>
    if x ≤ 1 / 3 then (1 / 2) * cantorApprox n (3 * x)
    else if x < 2 / 3 then 1 / 2
    else (1 / 2) * cantorApprox n (3 * x - 2) + 1 / 2

/-- Base case equation for `cantorApprox` at index `0`. -/
@[simp]
theorem cantorApprox_zero (x : ℝ) : cantorApprox 0 x = max 0 (min 1 x) := rfl

/-- Recursive step equation for `cantorApprox` at index `n + 1`. -/
theorem cantorApprox_succ (n : ℕ) (x : ℝ) :
    cantorApprox (n + 1) x =
      if x ≤ 1 / 3 then (1 / 2) * cantorApprox n (3 * x)
      else if x < 2 / 3 then 1 / 2
      else (1 / 2) * cantorApprox n (3 * x - 2) + 1 / 2 := rfl

/-- Definitional characterization of `cantorApprox n x` by cases on `n`. -/
theorem cantorApprox_def (n : ℕ) (x : ℝ) :
    cantorApprox n x = match n with
      | 0 => max 0 (min 1 x)
      | k + 1 =>
        if x ≤ 1 / 3 then (1 / 2) * cantorApprox k (3 * x)
        else if x < 2 / 3 then 1 / 2
        else (1 / 2) * cantorApprox k (3 * x - 2) + 1 / 2 := by
  cases n <;> rfl

/-- Every polygonal approximant vanishes on `(-∞, 0]`. -/
@[simp]
theorem cantorApprox_of_nonpos {n : ℕ} {x : ℝ} (hx : x ≤ 0) : cantorApprox n x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [cantorApprox_zero, min_eq_right (by linarith), max_eq_left hx]
  | succ n ih =>
    have h13 : x ≤ 1 / 3 := by linarith
    rw [cantorApprox_succ, ih (by linarith)]
    simp only [h13, ↓reduceIte, mul_zero]

/-- Every polygonal approximant equals `1` on `[1, ∞)`. -/
@[simp]
theorem cantorApprox_of_one_le {n : ℕ} {x : ℝ} (hx : 1 ≤ x) : cantorApprox n x = 1 := by
  induction n generalizing x with
  | zero =>
    rw [cantorApprox_zero, min_eq_left hx, max_eq_right zero_le_one]
  | succ n ih =>
    have h13 : ¬ (x ≤ 1 / 3) := by linarith
    have h23 : ¬ (x < 2 / 3) := by linarith
    have hih : cantorApprox n (3 * x - 2) = 1 := ih (by linarith)
    rw [cantorApprox_succ, hih]
    simp only [h13, h23, ↓reduceIte]
    norm_num

/-- Every polygonal approximant maps `0` to `0`. -/
theorem cantorApprox_zero_val (n : ℕ) : cantorApprox n 0 = 0 :=
  cantorApprox_of_nonpos le_rfl

/-- Every polygonal approximant maps `1` to `1`. -/
theorem cantorApprox_one_val (n : ℕ) : cantorApprox n 1 = 1 :=
  cantorApprox_of_one_le le_rfl

/-- For `n ≥ 1`, `cantorApprox n (1 / 3) = 1 / 2`. -/
theorem cantorApprox_third_val {n : ℕ} (hn : 1 ≤ n) : cantorApprox n (1 / 3) = 1 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cantorApprox_succ]
  norm_num

/-- For `n ≥ 1`, `cantorApprox n (2 / 3) = 1 / 2`. -/
theorem cantorApprox_two_thirds_val {n : ℕ} (hn : 1 ≤ n) : cantorApprox n (2 / 3) = 1 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cantorApprox_succ]
  norm_num

/-- For `n ≥ 1`, `cantorApprox n` takes the constant value `1 / 2` on `[1 / 3, 2 / 3]`. -/
theorem cantorApprox_eq_half_of_Icc {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 1 / 3 ≤ x) (hx1 : x ≤ 2 / 3) : cantorApprox n x = 1 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cantorApprox_succ]
  split_ifs with h1 h2
  · rw [le_antisymm h1 hx0]
    norm_num
  · rfl
  · rw [le_antisymm hx1 (not_lt.mp h2)]
    norm_num

/-- For `n ≥ 1`, the middle-third branch of `cantorApprox (n + 1)` equals `cantorApprox n x`. -/
theorem cantorApprox_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    cantorApprox (n + 1) x =
      if x ≤ 1 / 3 then (1 / 2) * cantorApprox n (3 * x)
      else if x < 2 / 3 then cantorApprox n x
      else (1 / 2) * cantorApprox n (3 * x - 2) + 1 / 2 := by
  rw [cantorApprox_succ]
  split_ifs with h1 h2
  · rfl
  · exact (cantorApprox_eq_half_of_Icc hn (not_le.mp h1).le h2.le).symm
  · rfl

/-- Every polygonal approximant is everywhere nonnegative. -/
theorem cantorApprox_nonneg (n : ℕ) (x : ℝ) : 0 ≤ cantorApprox n x := by
  induction n generalizing x with
  | zero =>
    rw [cantorApprox_zero]
    exact le_max_left _ _
  | succ n ih =>
    rw [cantorApprox_succ]
    split_ifs
    · exact mul_nonneg (by norm_num) (ih _)
    · norm_num
    · linarith [ih (3 * x - 2)]

/-- Every polygonal approximant is everywhere bounded above by `1`. -/
theorem cantorApprox_le_one (n : ℕ) (x : ℝ) : cantorApprox n x ≤ 1 := by
  induction n generalizing x with
  | zero =>
    rw [cantorApprox_zero]
    exact max_le zero_le_one (min_le_left _ _)
  | succ n ih =>
    rw [cantorApprox_succ]
    split_ifs
    · linarith [ih (3 * x)]
    · norm_num
    · linarith [ih (3 * x - 2)]

/-! ### Closed-form formulas for `n = 1, 2, 3` and the raw `F₃` erratum -/

private lemma ite_congr_eq {P Q : Prop} [Decidable P] [Decidable Q]
    {a b c d : ℝ} (ha : a = c) (hb : b = d) (hpq : P ↔ Q) :
    (if P then a else b) = (if Q then c else d) := by
  by_cases h : P
  · simp only [h, hpq.mp h, ↓reduceIte, ha]
  · simp only [h, mt hpq.mpr h, ↓reduceIte, hb]

/-- Explicit three-branch piecewise-linear formula for `cantorApprox 1` on `[0, 1]`. -/
theorem cantorApprox_one_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cantorApprox 1 x =
      if x ≤ 1 / 3 then (3 / 2) * x
      else if x < 2 / 3 then 1 / 2
      else (3 / 2) * x - 1 / 2 := by
  rcases hx with ⟨hx0, hx1⟩
  rw [cantorApprox_succ, cantorApprox_zero, cantorApprox_zero]
  split_ifs with h1 h2
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rfl
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

private lemma cantorApprox_two_left {x : ℝ} (hx0 : 0 ≤ x) (hx13 : x ≤ 1 / 3) :
    (1 / 2) * cantorApprox 1 (3 * x) =
      if x ≤ 1 / 9 then (9 / 4) * x
      else if x ≤ 2 / 9 then 1 / 4
      else (9 / 4) * x - 1 / 4 := by
  rw [cantorApprox_one_eq ⟨by linarith, by linarith⟩]
  rcases le_or_gt x (1 / 9) with h1 | h1
  · have h3 : 3 * x ≤ 1 / 3 := by linarith
    simp only [h1, h3, ↓reduceIte]
    ring
  · have h3 : ¬ (3 * x ≤ 1 / 3) := by linarith
    have h1' : ¬ (x ≤ 1 / 9) := not_le.mpr h1
    simp only [h3, h1', ↓reduceIte]
    rcases lt_or_ge x (2 / 9) with h2 | h2
    · have h3' : 3 * x < 2 / 3 := by linarith
      simp only [h3', h2.le, ↓reduceIte]
      norm_num
    · have h3' : ¬ (3 * x < 2 / 3) := by linarith
      simp only [h3', ↓reduceIte]
      rcases eq_or_lt_of_le h2 with rfl | h2'
      · norm_num
      · have h2'' : ¬ (x ≤ 2 / 9) := not_le.mpr h2'
        simp only [h2'', ↓reduceIte]
        ring

private lemma cantorApprox_two_right {x : ℝ} (hx23 : 2 / 3 < x) (hx1 : x ≤ 1) :
    (1 / 2) * cantorApprox 1 (3 * x - 2) + 1 / 2 =
      if x ≤ 7 / 9 then (9 / 4) * x - 1
      else if x ≤ 8 / 9 then 3 / 4
      else (9 / 4) * x - 5 / 4 := by
  rw [cantorApprox_one_eq ⟨by linarith, by linarith⟩]
  rcases le_or_gt x (7 / 9) with h1 | h1
  · have h3 : 3 * x - 2 ≤ 1 / 3 := by linarith
    simp only [h1, h3, ↓reduceIte]
    ring
  · have h3 : ¬ (3 * x - 2 ≤ 1 / 3) := by linarith
    have h1' : ¬ (x ≤ 7 / 9) := not_le.mpr h1
    simp only [h3, h1', ↓reduceIte]
    rcases lt_or_ge x (8 / 9) with h2 | h2
    · have h3' : 3 * x - 2 < 2 / 3 := by linarith
      simp only [h3', h2.le, ↓reduceIte]
      norm_num
    · have h3' : ¬ (3 * x - 2 < 2 / 3) := by linarith
      simp only [h3', ↓reduceIte]
      rcases eq_or_lt_of_le h2 with rfl | h2'
      · norm_num
      · have h2'' : ¬ (x ≤ 8 / 9) := not_le.mpr h2'
        simp only [h2'', ↓reduceIte]
        ring

/-- Explicit seven-branch piecewise-linear formula for `cantorApprox 2` on `[0, 1]`. -/
theorem cantorApprox_two_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cantorApprox 2 x =
      if x ≤ 1 / 9 then (9 / 4) * x
      else if x ≤ 2 / 9 then 1 / 4
      else if x ≤ 1 / 3 then (9 / 4) * x - 1 / 4
      else if x ≤ 2 / 3 then 1 / 2
      else if x ≤ 7 / 9 then (9 / 4) * x - 1
      else if x ≤ 8 / 9 then 3 / 4
      else (9 / 4) * x - 5 / 4 := by
  rcases hx with ⟨hx0, hx1⟩
  rw [cantorApprox_succ]
  rcases le_or_gt x (1 / 3) with h13 | h13
  · simp only [h13, ↓reduceIte]
    exact cantorApprox_two_left hx0 h13
  · have h3 : ¬ (x ≤ 1 / 3) := not_le.mpr h13
    have h1 : ¬ (x ≤ 1 / 9) := by linarith
    have h2 : ¬ (x ≤ 2 / 9) := by linarith
    rcases lt_or_ge x (2 / 3) with h23 | h23
    · simp only [h1, h2, h3, h23, h23.le, ↓reduceIte]
    · rcases eq_or_lt_of_le h23 with rfl | h23'
      · norm_num
      · have h4 : ¬ (x ≤ 2 / 3) := not_le.mpr h23'
        have h23'' : ¬ (x < 2 / 3) := not_lt.mpr h23
        simp only [h1, h2, h3, h4, h23'', ↓reduceIte]
        exact cantorApprox_two_right h23' hx1

/-- Explicit repaired fifteen-branch piecewise-linear formula for `cantorApprox 3` on `[0, 1]`,
with `(27 / 8) * x - 1 / 2` on `[2 / 9, 7 / 27]`. -/
theorem cantorApprox_three_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cantorApprox 3 x =
      if x ≤ 1 / 27 then (27 / 8) * x
      else if x ≤ 2 / 27 then 1 / 8
      else if x ≤ 1 / 9 then (27 / 8) * x - 1 / 8
      else if x ≤ 2 / 9 then 1 / 4
      else if x ≤ 7 / 27 then (27 / 8) * x - 1 / 2
      else if x ≤ 8 / 27 then 3 / 8
      else if x ≤ 1 / 3 then (27 / 8) * x - 5 / 8
      else if x ≤ 2 / 3 then 1 / 2
      else if x ≤ 19 / 27 then (27 / 8) * x - 7 / 4
      else if x ≤ 20 / 27 then 5 / 8
      else if x ≤ 7 / 9 then (27 / 8) * x - 15 / 8
      else if x ≤ 8 / 9 then 3 / 4
      else if x ≤ 25 / 27 then (27 / 8) * x - 9 / 4
      else if x ≤ 26 / 27 then 7 / 8
      else (27 / 8) * x - 19 / 8 := by
  rcases hx with ⟨hx0, hx1⟩
  rw [cantorApprox_succ]
  rcases le_or_gt x (1 / 3) with h13 | h13
  · simp only [h13, ↓reduceIte]
    rw [cantorApprox_two_eq ⟨by linarith, by linarith⟩]
    simp only [mul_ite]
    iterate 6
      refine ite_congr_eq (by ring) ?_ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ring
  · have h_lt : ∀ y : ℝ, y ≤ 1 / 3 → ¬ (x ≤ y) := fun y hy hxy ↦ not_le.mpr h13 (hxy.trans hy)
    rcases lt_or_ge x (2 / 3) with h23 | h23
    · simp only [h_lt (1 / 27) (by norm_num), h_lt (2 / 27) (by norm_num),
        h_lt (1 / 9) (by norm_num), h_lt (2 / 9) (by norm_num),
        h_lt (7 / 27) (by norm_num), h_lt (8 / 27) (by norm_num),
        not_le.mpr h13, h23, h23.le, ↓reduceIte]
    · rcases eq_or_lt_of_le h23 with rfl | h23'
      · norm_num
      · have h_lt2 : ∀ y : ℝ, y ≤ 2 / 3 → ¬ (x ≤ y) := fun y hy hxy ↦
          not_le.mpr h23' (hxy.trans hy)
        simp only [h_lt2 (1 / 27) (by norm_num), h_lt2 (2 / 27) (by norm_num),
          h_lt2 (1 / 9) (by norm_num), h_lt2 (2 / 9) (by norm_num),
          h_lt2 (7 / 27) (by norm_num), h_lt2 (8 / 27) (by norm_num),
          h_lt2 (1 / 3) (by norm_num), h_lt2 (2 / 3) le_rfl, not_lt.mpr h23, ↓reduceIte]
        rw [cantorApprox_two_eq ⟨by linarith, by linarith⟩]
        simp only [mul_ite, ite_add]
        iterate 6
          refine ite_congr_eq (by ring) ?_ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        ring

/-- Verbatim 15-branch expression for the third polygonal approximant as printed in the source
paper, containing `(27 / 8) * x - 1 / 4` on `[2 / 9, 7 / 27]`. -/
noncomputable def paperF3Raw (x : ℝ) : ℝ :=
  if x ≤ 1 / 27 then (27 / 8) * x
  else if x ≤ 2 / 27 then 1 / 8
  else if x ≤ 1 / 9 then (27 / 8) * x - 1 / 8
  else if x < 2 / 9 then 1 / 4
  else if x ≤ 7 / 27 then (27 / 8) * x - 1 / 4
  else if x ≤ 8 / 27 then 3 / 8
  else if x ≤ 1 / 3 then (27 / 8) * x - 5 / 8
  else if x ≤ 2 / 3 then 1 / 2
  else if x ≤ 19 / 27 then (27 / 8) * x - 7 / 4
  else if x ≤ 20 / 27 then 5 / 8
  else if x ≤ 7 / 9 then (27 / 8) * x - 15 / 8
  else if x ≤ 8 / 9 then 3 / 4
  else if x ≤ 25 / 27 then (27 / 8) * x - 9 / 4
  else if x ≤ 26 / 27 then 7 / 8
  else (27 / 8) * x - 19 / 8

/-- Definitional unfolding of `paperF3Raw`. -/
theorem paperF3Raw_def (x : ℝ) :
    paperF3Raw x =
      if x ≤ 1 / 27 then (27 / 8) * x
      else if x ≤ 2 / 27 then 1 / 8
      else if x ≤ 1 / 9 then (27 / 8) * x - 1 / 8
      else if x < 2 / 9 then 1 / 4
      else if x ≤ 7 / 27 then (27 / 8) * x - 1 / 4
      else if x ≤ 8 / 27 then 3 / 8
      else if x ≤ 1 / 3 then (27 / 8) * x - 5 / 8
      else if x ≤ 2 / 3 then 1 / 2
      else if x ≤ 19 / 27 then (27 / 8) * x - 7 / 4
      else if x ≤ 20 / 27 then 5 / 8
      else if x ≤ 7 / 9 then (27 / 8) * x - 15 / 8
      else if x ≤ 8 / 9 then 3 / 4
      else if x ≤ 25 / 27 then (27 / 8) * x - 9 / 4
      else if x ≤ 26 / 27 then 7 / 8
      else (27 / 8) * x - 19 / 8 := rfl

/-- Counterexample showing `paperF3Raw` is not monotone on `[0, 1]`:
`13 / 54 < 5 / 18` in `[0, 1]`, yet
`paperF3Raw (13 / 54) = 9 / 16 > 3 / 8 = paperF3Raw (5 / 18)`. -/
theorem paperF3Raw_not_monotoneOn : ¬ MonotoneOn paperF3Raw (Set.Icc 0 1) := by
  intro hmono
  have h1 : (13 / 54 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have h2 : (5 / 18 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hle := hmono h1 h2 (by norm_num)
  norm_num [paperF3Raw] at hle

/-- Counterexample showing `paperF3Raw` is not continuous on `[0, 1]`:
`paperF3Raw (2 / 9) = 1 / 2` while `paperF3Raw y = 1 / 4` for all `y ∈ (1 / 9, 2 / 9)`. -/
theorem paperF3Raw_not_continuousOn : ¬ ContinuousOn paperF3Raw (Set.Icc 0 1) := by
  intro hcont
  have hc := Metric.continuousWithinAt_iff.mp (hcont (2 / 9) (by norm_num)) (1 / 8) (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := hc
  let y : ℝ := 2 / 9 - min (δ / 2) (1 / 18)
  have hy_eq : y = 2 / 9 - min (δ / 2) (1 / 18) := rfl
  have hmin_pos : 0 < min (δ / 2) (1 / 18) := lt_min (half_pos hδ) (by norm_num)
  have hmin_le : min (δ / 2) (1 / 18) ≤ 1 / 18 := min_le_right _ _
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hy_dist : dist y (2 / 9) < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [min_le_left (δ / 2) (1 / 18)]
  have hval : dist (paperF3Raw y) (paperF3Raw (2 / 9)) < 1 / 8 := hball hy_mem hy_dist
  have hy1 : ¬ (y ≤ 1 / 27) := by linarith
  have hy2 : ¬ (y ≤ 2 / 27) := by linarith
  have hy3 : ¬ (y ≤ 1 / 9) := by linarith
  have hy4 : y < 2 / 9 := by linarith
  have hy_raw : paperF3Raw y = 1 / 4 := by
    rw [paperF3Raw_def]
    simp only [hy1, hy2, hy3, hy4, ↓reduceIte]
  have h29_raw : paperF3Raw (2 / 9) = 1 / 2 := by norm_num [paperF3Raw]
  rw [hy_raw, h29_raw, Real.dist_eq] at hval
  norm_num at hval

/-! ### Continuity, monotonicity, uniform Cauchy bounds, and stability off `preCantorSet` -/

/-- Every polygonal approximant `cantorApprox n` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_cantorApprox (n : ℕ) : Continuous (cantorApprox n) := by
  induction n with
  | zero =>
    have h0 : cantorApprox 0 = fun x ↦ max 0 (min 1 x) := rfl
    rw [h0]
    fun_prop
  | succ n ih =>
    have h_eq : cantorApprox (n + 1) = fun x ↦
        if x ≤ 1 / 3 then (1 / 2) * cantorApprox n (3 * x)
        else if x ≤ 2 / 3 then (1 / 2 : ℝ)
        else (1 / 2) * cantorApprox n (3 * x - 2) + 1 / 2 := by
      ext x
      rw [cantorApprox_succ]
      rcases le_or_gt x (1 / 3) with h1 | h1
      · simp only [h1, ↓reduceIte]
      · have h1' : ¬ (x ≤ 1 / 3) := not_le.mpr h1
        rcases lt_or_ge x (2 / 3) with h2 | h2
        · simp only [h1', h2, h2.le, ↓reduceIte]
        · rcases eq_or_lt_of_le h2 with rfl | h2'
          · norm_num
          · have h2'' : ¬ (x < 2 / 3) := not_lt.mpr h2
            have h2''' : ¬ (x ≤ 2 / 3) := not_le.mpr h2'
            simp only [h1', h2'', h2''', ↓reduceIte]
    rw [h_eq]
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun x hx ↦ ?_
    · refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const
        fun x hx ↦ ?_
      change x = 2 / 3 at hx
      rw [hx]
      norm_num
    · change x = 1 / 3 at hx
      rw [hx]
      norm_num

/-- Every polygonal approximant `cantorApprox n` is monotone on `ℝ`. -/
theorem monotone_cantorApprox (n : ℕ) : Monotone (cantorApprox n) := by
  induction n with
  | zero =>
    intro x y hxy
    simp only [cantorApprox_zero]
    exact max_le_max_left 0 (min_le_min_left 1 hxy)
  | succ n ih =>
    intro x y hxy
    rw [cantorApprox_succ, cantorApprox_succ]
    have h_left : ∀ z, z ≤ 1 / 3 → (1 / 2) * cantorApprox n (3 * z) ≤ 1 / 2 := fun z _ ↦ by
      linarith [cantorApprox_le_one n (3 * z)]
    have h_right : ∀ z, 2 / 3 ≤ z →
        (1 / 2 : ℝ) ≤ (1 / 2) * cantorApprox n (3 * z - 2) + 1 / 2 := fun z _ ↦ by
      linarith [cantorApprox_nonneg n (3 * z - 2)]
    split_ifs with hx1 hy1 hy2 hx2 hy1' hy2'
    · exact mul_le_mul_of_nonneg_left (ih (by linarith)) (by norm_num)
    · exact h_left x hx1
    · exact (h_left x hx1).trans (h_right y (not_lt.mp hy2))
    · linarith
    · exact le_rfl
    · exact h_right y (not_lt.mp hy2')
    · linarith
    · linarith
    · have hih := ih (by linarith : 3 * x - 2 ≤ 3 * y - 2)
      linarith

/-- Successive polygonal approximants differ uniformly by at most `2⁻⁽ⁿ⁺¹⁾`. -/
theorem abs_cantorApprox_succ_sub_le (n : ℕ) (x : ℝ) :
    |cantorApprox (n + 1) x - cantorApprox n x| ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by
  induction n generalizing x with
  | zero =>
    rw [pow_one, cantorApprox_succ]
    simp only [cantorApprox_zero]
    split_ifs with h1 h2
    · have h0 : 0 ≤ max 0 (min 1 x) := le_max_left _ _
      have h1' : max 0 (min 1 x) ≤ 1 / 3 := max_le (by norm_num) (min_le_of_right_le h1)
      have ha0 : 0 ≤ (1 / 2) * max 0 (min 1 (3 * x)) :=
        mul_nonneg (by norm_num) (le_max_left _ _)
      have ha1 : (1 / 2) * max 0 (min 1 (3 * x)) ≤ 1 / 2 := by
        linarith [max_le zero_le_one (min_le_left (1 : ℝ) (3 * x))]
      rw [abs_sub_le_iff]
      constructor <;> linarith
    · have h0 : 1 / 3 ≤ max 0 (min 1 x) :=
        le_max_of_le_right (le_min (by norm_num) (le_of_not_ge h1))
      have h1' : max 0 (min 1 x) ≤ 2 / 3 :=
        max_le (by norm_num) (min_le_of_right_le (le_of_lt h2))
      rw [abs_sub_le_iff]
      constructor <;> linarith
    · have h0 : 2 / 3 ≤ max 0 (min 1 x) :=
        le_max_of_le_right (le_min (by norm_num) (not_lt.mp h2))
      have h1' : max 0 (min 1 x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have ha0 : (1 / 2 : ℝ) ≤ (1 / 2) * max 0 (min 1 (3 * x - 2)) + 1 / 2 := by
        linarith [le_max_left (0 : ℝ) (min 1 (3 * x - 2))]
      have ha1 : (1 / 2) * max 0 (min 1 (3 * x - 2)) + 1 / 2 ≤ 1 := by
        linarith [max_le zero_le_one (min_le_left (1 : ℝ) (3 * x - 2))]
      rw [abs_sub_le_iff]
      constructor <;> linarith
  | succ n ih =>
    rw [cantorApprox_succ (n + 1) x, cantorApprox_succ n x]
    split_ifs
    · rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
      refine (mul_le_mul_of_nonneg_left (ih (3 * x)) (by norm_num)).trans_eq ?_
      ring
    · rw [sub_self, abs_zero]
      positivity
    · rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
      refine (mul_le_mul_of_nonneg_left (ih (3 * x - 2)) (by norm_num)).trans_eq ?_
      ring

private lemma abs_cantorApprox_add_sub_le (m k : ℕ) (x : ℝ) :
    |cantorApprox (m + k) x - cantorApprox m x| ≤ ((2 : ℝ) ^ m)⁻¹ - ((2 : ℝ) ^ (m + k))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htri : |cantorApprox (m + (k + 1)) x - cantorApprox m x| ≤
        |cantorApprox (m + k + 1) x - cantorApprox (m + k) x| +
          |cantorApprox (m + k) x - cantorApprox m x| := by
      simpa [Nat.add_assoc] using
        abs_sub_le (cantorApprox (m + (k + 1)) x) (cantorApprox (m + k) x) (cantorApprox m x)
    have hstep := abs_cantorApprox_succ_sub_le (m + k) x
    have halg : ((2 : ℝ) ^ (m + k + 1))⁻¹ + (((2 : ℝ) ^ m)⁻¹ - ((2 : ℝ) ^ (m + k))⁻¹) =
        ((2 : ℝ) ^ m)⁻¹ - ((2 : ℝ) ^ (m + (k + 1)))⁻¹ := by
      rw [show m + (k + 1) = m + k + 1 by ring, pow_succ]
      ring
    linarith

/-- Uniform Cauchy estimate: for `m ≤ n`, `|cantorApprox n x - cantorApprox m x| ≤ 2⁻ᵐ`. -/
theorem abs_cantorApprox_sub_le_of_le {m n : ℕ} (hmn : m ≤ n) (x : ℝ) :
    |cantorApprox n x - cantorApprox m x| ≤ ((2 : ℝ) ^ m)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h1 := abs_cantorApprox_add_sub_le m k x
  have h2 : (0 : ℝ) ≤ ((2 : ℝ) ^ (m + k))⁻¹ := by positivity
  linarith

private lemma mul_three_mem_diff_preCantorSet {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1 \ preCantorSet (n + 1)) (hx13 : x ≤ 1 / 3) :
    3 * x ∈ Set.Icc (0 : ℝ) 1 \ preCantorSet n := by
  refine ⟨⟨by linarith [hx.1.1], by linarith⟩, fun hmem ↦ hx.2 ?_⟩
  rw [preCantorSet_succ]
  exact Or.inl ⟨3 * x, hmem, by ring⟩

private lemma three_mul_sub_two_mem_diff_preCantorSet {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1 \ preCantorSet (n + 1)) (hx23 : 2 / 3 ≤ x) :
    3 * x - 2 ∈ Set.Icc (0 : ℝ) 1 \ preCantorSet n := by
  refine ⟨⟨by linarith, by linarith [hx.1.2]⟩, fun hmem ↦ hx.2 ?_⟩
  rw [preCantorSet_succ]
  exact Or.inr ⟨3 * x - 2, hmem, by ring⟩

private lemma cantorApprox_succ_eq_of_notMem_preCantorSet {m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1 \ preCantorSet m) :
    cantorApprox (m + 1) x = cantorApprox m x := by
  induction m generalizing x with
  | zero =>
    rw [preCantorSet_zero] at hx
    exact absurd hx.1 hx.2
  | succ m ih =>
    rw [cantorApprox_succ (m + 1) x, cantorApprox_succ m x]
    split_ifs with h1 h2
    · rw [ih (mul_three_mem_diff_preCantorSet hx h1)]
    · rfl
    · rw [ih (three_mul_sub_two_mem_diff_preCantorSet hx (not_lt.mp h2))]

/-- Once `x` has been removed from `[0, 1]` by stage `m` (`x ∈ [0, 1] \ preCantorSet m`), all
later polygonal approximants `cantorApprox n` (`m ≤ n`) agree with `cantorApprox m` at `x`. -/
theorem cantorApprox_eq_of_notMem_preCantorSet {m n : ℕ} (hmn : m ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1 \ preCantorSet m) :
    cantorApprox n x = cantorApprox m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmem : x ∈ Set.Icc (0 : ℝ) 1 \ preCantorSet (m + k) :=
      ⟨hx.1, fun h ↦ hx.2 (preCantorSet_antitone (Nat.le_add_right m k) h)⟩
    rw [← Nat.add_assoc, cantorApprox_succ_eq_of_notMem_preCantorSet hmem, ih]

/-! ### Self-similarity of `TauCeti.cantorFunction` and uniform convergence -/

private lemma cantorFunction_div_three_of_mem_cantorSet {y : ℝ} (hy : y ∈ cantorSet) :
    TauCeti.cantorFunction (y / 3) = (1 / 2) * TauCeti.cantorFunction y := by
  let s : ℕ → Bool := cantorSetEquivNatToBool ⟨y, hy⟩
  have hsy : (cantorSetEquivNatToBool.symm s : ℝ) = y :=
    congrArg Subtype.val (Equiv.symm_apply_apply cantorSetEquivNatToBool ⟨y, hy⟩)
  let s0 : ℕ → Bool := fun | 0 => false | k + 1 => s k
  have hs0_eq : (cantorSetEquivNatToBool.symm s0 : ℝ) = y / 3 := by
    change Real.ofDigits (fun i ↦ cond (s0 i) (2 : Fin 3) 0) = y / 3
    rw [Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.range_one, Finset.sum_singleton,
      Real.ofDigitsTerm]
    have htail : Real.ofDigits (fun i ↦ cond (s0 (i + 1)) (2 : Fin 3) 0) = y := hsy
    rw [htail]
    simp [s0]
    ring
  rw [← hs0_eq, TauCeti.cantorFunction_cantorSetEquivNatToBool_symm s0,
    ← hsy, TauCeti.cantorFunction_cantorSetEquivNatToBool_symm s,
    Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ cond (s0 i) (1 : Fin 2) 0) 1,
    Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm]
  simp [s0]

private lemma cantorFunction_two_add_div_three_of_mem_cantorSet {y : ℝ} (hy : y ∈ cantorSet) :
    TauCeti.cantorFunction ((2 + y) / 3) = (1 / 2) * TauCeti.cantorFunction y + 1 / 2 := by
  let s : ℕ → Bool := cantorSetEquivNatToBool ⟨y, hy⟩
  have hsy : (cantorSetEquivNatToBool.symm s : ℝ) = y :=
    congrArg Subtype.val (Equiv.symm_apply_apply cantorSetEquivNatToBool ⟨y, hy⟩)
  let s1 : ℕ → Bool := fun | 0 => true | k + 1 => s k
  have hs1_eq : (cantorSetEquivNatToBool.symm s1 : ℝ) = (2 + y) / 3 := by
    change Real.ofDigits (fun i ↦ cond (s1 i) (2 : Fin 3) 0) = (2 + y) / 3
    rw [Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.range_one, Finset.sum_singleton,
      Real.ofDigitsTerm]
    have htail : Real.ofDigits (fun i ↦ cond (s1 (i + 1)) (2 : Fin 3) 0) = y := hsy
    rw [htail]
    simp [s1]
    ring
  rw [← hs1_eq, TauCeti.cantorFunction_cantorSetEquivNatToBool_symm s1,
    ← hsy, TauCeti.cantorFunction_cantorSetEquivNatToBool_symm s,
    Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ cond (s1 i) (1 : Fin 2) 0) 1,
    Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm]
  simp [s1]
  ring

private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  have h := (cantorSetEquivNatToBool.symm (fun _ ↦ true)).2
  have h1 : (cantorSetEquivNatToBool.symm (fun _ ↦ true) : ℝ) = 1 := by
    change Real.ofDigits (fun _ ↦ cond true (2 : Fin 3) 0) = 1
    simpa [show (fun _ ↦ cond true (2 : Fin 3) 0) = fun _ ↦ Fin.last 2 from rfl] using
      Real.ofDigits_const_last_eq_one 2
  rwa [h1] at h

private lemma cantorFunction_eq_of_Ioo_disjoint_cantorSet {a b : ℝ} (hab : a ≤ b)
    (hdisj : ∀ t ∈ Set.Ioo a b, t ∉ cantorSet) :
    TauCeti.cantorFunction a = TauCeti.cantorFunction b := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · rfl
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope TauCeti.cantorFunction (fun _ ↦ 0) hab
    TauCeti.continuous_cantorFunction.continuousOn
    fun t ht ↦ TauCeti.hasDerivAt_cantorFunction_of_notMem (hdisj t ht)
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [eq_comm, div_eq_zero_iff] at hc
  exact (sub_eq_zero.mp (hc.resolve_right hne)).symm

/-- Left-third self-similarity of `TauCeti.cantorFunction`:
for `0 ≤ x ≤ 1 / 3`, `cantorFunction x = (1 / 2) * cantorFunction (3 * x)`. -/
theorem cantorFunction_mul_three_of_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    TauCeti.cantorFunction x = (1 / 2) * TauCeti.cantorFunction (3 * x) := by
  let S : Set ℝ := cantorSet ∩ Set.Iic (3 * x)
  have hS_comp : IsCompact S := isCompact_cantorSet.inter_right isClosed_Iic
  have hS_ne : S.Nonempty := ⟨0, ⟨zero_mem_cantorSet, Set.mem_Iic.mpr (by linarith)⟩⟩
  obtain ⟨ha_mem, ha_le⟩ := hS_comp.sSup_mem hS_ne
  change sSup S ≤ 3 * x at ha_le
  let a : ℝ := sSup S
  have ha_le' : a ≤ 3 * x := ha_le
  have h_right : TauCeti.cantorFunction a = TauCeti.cantorFunction (3 * x) := by
    refine cantorFunction_eq_of_Ioo_disjoint_cantorSet ha_le' fun t ht htC ↦ ?_
    have hle : t ≤ a := le_csSup ⟨3 * x, fun _ h ↦ h.2⟩ ⟨htC, ht.2.le⟩
    linarith [ht.1]
  have h_left : TauCeti.cantorFunction (a / 3) = TauCeti.cantorFunction x := by
    refine cantorFunction_eq_of_Ioo_disjoint_cantorSet (by linarith) fun t ht htC ↦ ?_
    rw [cantorSet_eq_union_halves] at htC
    rcases htC with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rcases ht with ⟨ht1, ht2⟩
      dsimp only at ht1 ht2
      have hy_le : y ≤ a := le_csSup ⟨3 * x, fun _ h ↦ h.2⟩ ⟨hy, Set.mem_Iic.mpr (by linarith)⟩
      linarith
    · rcases ht with ⟨_, ht2⟩
      dsimp only at ht2
      have hy0 : 0 ≤ y := (cantorSet_subset_unitInterval hy).1
      linarith
  rw [← h_left, cantorFunction_div_three_of_mem_cantorSet ha_mem, h_right]

/-- Middle-third constancy of `TauCeti.cantorFunction`:
for `1 / 3 ≤ x ≤ 2 / 3`, `cantorFunction x = 1 / 2`. -/
theorem cantorFunction_eq_half_of_Icc {x : ℝ} (hx0 : 1 / 3 ≤ x) (hx1 : x ≤ 2 / 3) :
    TauCeti.cantorFunction x = 1 / 2 := by
  have h13 : TauCeti.cantorFunction (1 / 3) = 1 / 2 := by
    have h := cantorFunction_div_three_of_mem_cantorSet one_mem_cantorSet
    rwa [TauCeti.cantorFunction_one, mul_one] at h
  have h23 : TauCeti.cantorFunction (2 / 3) = 1 / 2 := by
    have h := cantorFunction_two_add_div_three_of_mem_cantorSet zero_mem_cantorSet
    rwa [add_zero, TauCeti.cantorFunction_zero, mul_zero, zero_add] at h
  exact le_antisymm
    ((TauCeti.monotone_cantorFunction hx1).trans_eq h23)
    (h13.symm.trans_le (TauCeti.monotone_cantorFunction hx0))

/-- Right-third self-similarity of `TauCeti.cantorFunction`:
for `2 / 3 ≤ x ≤ 1`, `cantorFunction x = (1 / 2) * cantorFunction (3 * x - 2) + 1 / 2`. -/
theorem cantorFunction_three_mul_sub_two_of_Icc {x : ℝ} (hx0 : 2 / 3 ≤ x) (hx1 : x ≤ 1) :
    TauCeti.cantorFunction x = (1 / 2) * TauCeti.cantorFunction (3 * x - 2) + 1 / 2 := by
  let S : Set ℝ := cantorSet ∩ Set.Ici (3 * x - 2)
  have hS_comp : IsCompact S := isCompact_cantorSet.inter_right isClosed_Ici
  have hS_ne : S.Nonempty := ⟨1, ⟨one_mem_cantorSet, Set.mem_Ici.mpr (by linarith)⟩⟩
  obtain ⟨hb_mem, hb_ge⟩ := hS_comp.sInf_mem hS_ne
  change 3 * x - 2 ≤ sInf S at hb_ge
  let b : ℝ := sInf S
  have hb_ge' : 3 * x - 2 ≤ b := hb_ge
  have h_left : TauCeti.cantorFunction (3 * x - 2) = TauCeti.cantorFunction b := by
    refine cantorFunction_eq_of_Ioo_disjoint_cantorSet hb_ge' fun t ht htC ↦ ?_
    have hge : b ≤ t := csInf_le ⟨3 * x - 2, fun _ h ↦ h.2⟩ ⟨htC, ht.1.le⟩
    linarith [ht.2]
  have h_right : TauCeti.cantorFunction x = TauCeti.cantorFunction ((2 + b) / 3) := by
    refine cantorFunction_eq_of_Ioo_disjoint_cantorSet (by linarith) fun t ht htC ↦ ?_
    rw [cantorSet_eq_union_halves] at htC
    rcases htC with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rcases ht with ⟨ht1, _⟩
      dsimp only at ht1
      have hy1 : y ≤ 1 := (cantorSet_subset_unitInterval hy).2
      linarith
    · rcases ht with ⟨ht1, ht2⟩
      dsimp only at ht1 ht2
      have hy_ge : b ≤ y := csInf_le ⟨3 * x - 2, fun _ h ↦ h.2⟩ ⟨hy, Set.mem_Ici.mpr (by linarith)⟩
      linarith
  rw [h_right, cantorFunction_two_add_div_three_of_mem_cantorSet hb_mem, h_left]

/-- Quantitative uniform error bound between the `n`-th polygonal approximant and
`TauCeti.cantorFunction`: `|cantorApprox n x - TauCeti.cantorFunction x| ≤ 2⁻ⁿ` for all `x`. -/
theorem abs_cantorApprox_sub_cantorFunction_le (n : ℕ) (x : ℝ) :
    |cantorApprox n x - TauCeti.cantorFunction x| ≤ ((2 : ℝ) ^ n)⁻¹ := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, inv_one]
    have h0 : |cantorApprox 0 x - TauCeti.cantorFunction x| ≤ 1 - 0 :=
      abs_sub_le_of_le_of_le (cantorApprox_nonneg 0 x) (cantorApprox_le_one 0 x)
        (TauCeti.cantorFunction_nonneg x) (TauCeti.cantorFunction_le_one x)
    linarith
  | succ n ih =>
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [cantorApprox_of_nonpos hx0, TauCeti.cantorFunction_of_nonpos hx0, sub_self, abs_zero]
      positivity
    · rcases le_or_gt 1 x with hx1 | hx1
      · rw [cantorApprox_of_one_le hx1, TauCeti.cantorFunction_of_one_le hx1, sub_self, abs_zero]
        positivity
      · rw [cantorApprox_succ]
        split_ifs with h13 h23
        · rw [cantorFunction_mul_three_of_Icc hx0.le h13, ← mul_sub, abs_mul,
            abs_of_nonneg (by norm_num)]
          refine (mul_le_mul_of_nonneg_left (ih (3 * x)) (by norm_num)).trans_eq ?_
          ring
        · rw [cantorFunction_eq_half_of_Icc (not_le.mp h13).le h23.le, sub_self, abs_zero]
          positivity
        · rw [cantorFunction_three_mul_sub_two_of_Icc (not_lt.mp h23) hx1.le,
            add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
          refine (mul_le_mul_of_nonneg_left (ih (3 * x - 2)) (by norm_num)).trans_eq ?_
          ring

/-- The polygonal approximants `cantorApprox n` converge uniformly on `ℝ` to
`TauCeti.cantorFunction`. -/
theorem tendstoUniformly_cantorApprox_cantorFunction :
    TendstoUniformly cantorApprox TauCeti.cantorFunction Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn x ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have hle := abs_cantorApprox_sub_cantorFunction_le n x
  have hpow : ((2 : ℝ) ^ n)⁻¹ ≤ (1 / 2 : ℝ) ^ N := by
    rw [one_div, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hn
  linarith

/-- On the complement `[0, 1] \ preCantorSet n` of the `n`-th pre-Cantor set,
`TauCeti.cantorFunction` agrees identically with `cantorApprox n`. -/
theorem cantorFunction_eq_cantorApprox_of_notMem_preCantorSet {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1 \ preCantorSet n) :
    TauCeti.cantorFunction x = cantorApprox n x := by
  induction n generalizing x with
  | zero =>
    rw [preCantorSet_zero] at hx
    exact absurd hx.1 hx.2
  | succ n ih =>
    rw [cantorApprox_succ]
    split_ifs with h13 h23
    · rw [cantorFunction_mul_three_of_Icc hx.1.1 h13,
        ih (mul_three_mem_diff_preCantorSet hx h13)]
    · exact cantorFunction_eq_half_of_Icc (not_le.mp h13).le h23.le
    · rw [cantorFunction_three_mul_sub_two_of_Icc (not_lt.mp h23) hx.1.2,
        ih (three_mul_sub_two_mem_diff_preCantorSet hx (not_lt.mp h23))]

end Papers.arxiv_2108_13791
