module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blelloch, Magdalen Dobson, "The
   Geometry of Tree-Based Sorting", arXiv:2110.11836, https://arxiv.org/abs/2110.11836. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wilber's Interleave Bound and the Log-Interleave Bound

This module formalizes Wilber's interleave bound (`main.tex:281`), the log-interleave bound
(`def: lib`, `main.tex:529-531`), and the upper/lower comparison theorem (`thm: lib`,
`main.tex:236-238, 538, 558-601`) from Blelloch and Dobson,
*The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`).

## Main definitions

* `switches`, `runLengths`, `libCost`: switch count, minimal run decomposition, and
  log-run cost `∑ lg(|r_i| + 1)` of a labeled query sequence.
* `StaticTree`, `balancedStaticTreeAux`, `staticTreeOfPerm`: full binary leaf trees and
  the balanced recursive-halving static tree of a permutation.
* `ibVertex`, `libVertex`, `ibTree`, `libTree`, `ib`, `lib`: Wilber's interleave bound
  and the log-interleave bound.

## Main results

* `sum_logb_le_equal_runs`, `sum_logb_eq_equal_runs_iff`, `libCost_le_equal_runs`
  (`lem: equalsize`): equal-size runs maximize `lib(v) - ib(v)` for a fixed `ib(v)`.
* `ibcompare_general`, `lem_ibcompare` (`lem: ibcompare`): the key logarithm comparison
  `lg(lg n + 1) * (S + n / lg n) ≥ S * lg(n / S + 1)`.
* `ib_le_lib`, `lib_le_six_mul_logb_logb_add_one`, `thm_lib` (`thm: lib`):
  `ib(π) ≤ lib(π) ≤ 12 * lg(lg n) * ib(π)` for all `n ≥ 4`.
-/

public section

namespace Papers.arxiv_2110_11836

/-! ### Switch counts, minimal run decomposition, and convexity bounds -/

section RunsAndSwitches

/-- Number of adjacent switches between `false` and `true` in a boolean list. -/
def switches : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a ≠ b then 1 else 0) + switches (b :: rest)

@[simp] theorem switches_nil : switches [] = 0 := by rfl

@[simp] theorem switches_singleton (a : Bool) : switches [a] = 0 := by rfl

@[simp] theorem switches_cons_cons (a b : Bool) (rest : List Bool) :
    switches (a :: b :: rest) = (if a ≠ b then 1 else 0) + switches (b :: rest) := by rfl

/-- Auxiliary accumulator for decomposing a non-empty boolean list into minimal runs of
consecutive equal labels. -/
def runLengthsAux (cur : Bool) (cnt : ℕ) : List Bool → List ℕ
  | [] => [cnt]
  | b :: rest =>
      if b = cur then runLengthsAux cur (cnt + 1) rest
      else cnt :: runLengthsAux b 1 rest

/-- Minimal decomposition of a boolean list into lengths of maximal consecutive runs of equal
labels (`S(v_j)` in `def: lib`, `main.tex:530`). -/
def runLengths : List Bool → List ℕ
  | [] => []
  | b :: rest => runLengthsAux b 1 rest

@[simp] theorem runLengths_nil : runLengths [] = [] := by rfl

theorem runLengths_cons (b : Bool) (rest : List Bool) :
    runLengths (b :: rest) = runLengthsAux b 1 rest := by rfl

theorem runLengthsAux_nil (cur : Bool) (cnt : ℕ) :
    runLengthsAux cur cnt [] = [cnt] := by rfl

theorem runLengthsAux_cons (cur : Bool) (cnt : ℕ) (b : Bool) (rest : List Bool) :
    runLengthsAux cur cnt (b :: rest) =
      if b = cur then runLengthsAux cur (cnt + 1) rest
      else cnt :: runLengthsAux b 1 rest := by rfl

private theorem sum_runLengthsAux (cur : Bool) (cnt : ℕ) (rest : List Bool) :
    (runLengthsAux cur cnt rest).sum = cnt + rest.length := by
  induction rest generalizing cur cnt with
  | nil => simp [runLengthsAux]
  | cons b rest ih =>
    simp only [runLengthsAux]
    split_ifs
    · rw [ih]; simp; omega
    · simp only [List.sum_cons, ih, List.length_cons]; omega

/-- The run lengths sum to the length of the list. -/
theorem sum_runLengths (l : List Bool) : (runLengths l).sum = l.length := by
  cases l with
  | nil => rfl
  | cons b rest => simp [runLengths, sum_runLengthsAux]; omega

private theorem pos_of_mem_runLengthsAux {cur : Bool} {cnt : ℕ} (hcnt : 1 ≤ cnt)
    {rest : List Bool} {r : ℕ} (hr : r ∈ runLengthsAux cur cnt rest) : 1 ≤ r := by
  induction rest generalizing cur cnt with
  | nil =>
    simp only [runLengthsAux, List.mem_singleton] at hr
    omega
  | cons b rest ih =>
    simp only [runLengthsAux] at hr
    split_ifs at hr
    · exact ih (by omega) hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hcnt
      · exact ih le_rfl hr

/-- Every run in the minimal decomposition has length at least 1. -/
theorem pos_of_mem_runLengths {l : List Bool} {r : ℕ} (hr : r ∈ runLengths l) : 1 ≤ r := by
  cases l with
  | nil => simp at hr
  | cons b rest => exact pos_of_mem_runLengthsAux le_rfl hr

private theorem length_runLengthsAux (cur : Bool) (cnt : ℕ) (rest : List Bool) :
    (runLengthsAux cur cnt rest).length = switches (cur :: rest) + 1 := by
  induction rest generalizing cur cnt with
  | nil => simp [runLengthsAux]
  | cons b rest ih =>
    simp only [runLengthsAux, switches_cons_cons]
    by_cases hbc : b = cur
    · subst hbc
      simp only [↓reduceIte, ne_eq, not_true_eq_false, zero_add]
      exact ih _ (cnt + 1)
    · have hcb : cur ≠ b := fun h => hbc h.symm
      simp only [hbc, ↓reduceIte, List.length_cons]
      have hite : (if cur ≠ b then 1 else 0) = 1 := by simp [hcb]
      rw [hite, ih b 1]
      omega

/-- A non-empty boolean list decomposes into `switches l + 1` consecutive runs. -/
theorem length_runLengths {l : List Bool} (hl : l ≠ []) :
    (runLengths l).length = switches l + 1 := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons b rest => exact length_runLengthsAux b 1 rest

/-- If a boolean list contains both `false` and `true`, it has at least one switch. -/
theorem one_le_switches_of_both {l : List Bool} (hf : false ∈ l) (ht : true ∈ l) :
    1 ≤ switches l := by
  induction l with
  | nil => simp at hf
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hf ht
      rw [← hf] at ht
      exact (Bool.false_ne_true ht.symm).elim
    | cons b rest =>
      simp only [switches_cons_cons]
      by_cases hab : a = b
      · subst hab
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        have hf' : false ∈ a :: rest := by
          rcases List.mem_cons.mp hf with rfl | h
          · exact List.mem_cons_self
          · exact h
        have ht' : true ∈ a :: rest := by
          rcases List.mem_cons.mp ht with rfl | h
          · exact List.mem_cons_self
          · exact h
        exact ih hf' ht'
      · simp [hab]

/-- The log-interleave cost `∑_{r ∈ S} log₂(r + 1)` of a labeled boolean list (`def: lib`). -/
@[expose] noncomputable def libCost (l : List Bool) : ℝ :=
  ((runLengths l).map fun (r : ℕ) => Real.logb 2 ((r : ℝ) + 1)).sum

theorem libCost_nil : libCost [] = 0 := by
  simp [libCost]

theorem libCost_of_runLengths {l : List Bool} {rs : List ℕ} (h : runLengths l = rs) :
    libCost l = (rs.map fun (r : ℕ) => Real.logb 2 ((r : ℝ) + 1)).sum := by
  rw [libCost, h]

/-- Every run contributes at least `log₂(2) = 1`, so `switches l + 1 ≤ libCost l` for any
non-empty list. -/
theorem switches_add_one_le_libCost {l : List Bool} (hl : l ≠ []) :
    (switches l : ℝ) + 1 ≤ libCost l := by
  have h1 : ∀ r ∈ runLengths l, (1 : ℝ) ≤ Real.logb 2 ((r : ℝ) + 1) := by
    intro r hr
    have hr1 : (2 : ℝ) ≤ (r : ℝ) + 1 := by
      have := pos_of_mem_runLengths hr
      exact_mod_cast Nat.add_le_add_right this 1
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 ((r : ℝ) + 1) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hr1
  have hsum : ((runLengths l).length : ℝ) ≤ libCost l := by
    unfold libCost
    have hle : ∀ rs : List ℕ, (∀ r ∈ rs, (1 : ℝ) ≤ Real.logb 2 ((r : ℝ) + 1)) →
        (rs.length : ℝ) ≤ (rs.map fun (r : ℕ) => Real.logb 2 ((r : ℝ) + 1)).sum := by
      intro rs hrs
      induction rs with
      | nil => simp
      | cons r rs ih =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
        have hhead := hrs r List.mem_cons_self
        have htail := ih fun x hx => hrs x (List.mem_cons_of_mem _ hx)
        linarith
    exact hle (runLengths l) h1
  rw [length_runLengths hl, Nat.cast_add, Nat.cast_one] at hsum
  exact hsum

theorem switches_le_libCost (l : List Bool) : (switches l : ℝ) ≤ libCost l := by
  by_cases hl : l = []
  · subst hl; simp [libCost]
  · linarith [switches_add_one_le_libCost hl]

private theorem sum_map_log_sub (μ : ℝ) (xs : List ℕ) :
    (xs.map fun (r : ℕ) => Real.log ((r : ℝ) + 1) - Real.log μ).sum =
      (xs.map fun (r : ℕ) => Real.log ((r : ℝ) + 1)).sum - (xs.length : ℝ) * Real.log μ := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

private theorem sum_map_div_sub_one (μ : ℝ) (xs : List ℕ) :
    (xs.map fun (r : ℕ) => ((r : ℝ) + 1) / μ - 1).sum =
      ((xs.sum : ℝ) + (xs.length : ℝ)) / μ - (xs.length : ℝ) := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

private theorem sum_map_logb_eq_div (xs : List ℕ) :
    (xs.map fun (r : ℕ) => Real.logb 2 ((r : ℝ) + 1)).sum =
      (xs.map fun (r : ℕ) => Real.log ((r : ℝ) + 1)).sum / Real.log 2 := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Real.logb]
    ring

/-- Elementary Jensen inequality for `x ↦ log₂(x + 1)` over a positive list of run lengths
(`lem: equalsize`, `main.tex:558-560`). -/
theorem sum_logb_le_equal_runs {rs : List ℕ} (hne : rs ≠ []) :
    (rs.map fun (r : ℕ) => Real.logb 2 ((r : ℝ) + 1)).sum ≤
      (rs.length : ℝ) * Real.logb 2 ((rs.sum : ℝ) / (rs.length : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < (rs.length : ℝ) := by
    exact_mod_cast List.length_pos_of_ne_nil hne
  set μ : ℝ := (rs.sum : ℝ) / (rs.length : ℝ) + 1
  have hμ_pos : 0 < μ := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln_le : ∀ xs : List ℕ,
      (xs.map fun (r : ℕ) => Real.log ((r : ℝ) + 1) - Real.log μ).sum ≤
        (xs.map fun (r : ℕ) => ((r : ℝ) + 1) / μ - 1).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons r xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hr_pos : 0 < (r : ℝ) + 1 := by positivity
      have hstep : Real.log ((r : ℝ) + 1) - Real.log μ ≤ ((r : ℝ) + 1) / μ - 1 := by
        rw [← Real.log_div hr_pos.ne' hμ_pos.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hr_pos hμ_pos)
      linarith
  have hzero : ((rs.sum : ℝ) + (rs.length : ℝ)) / μ - (rs.length : ℝ) = 0 := by
    have hmul : (rs.sum : ℝ) + (rs.length : ℝ) = (rs.length : ℝ) * μ := by
      simp only [μ]; field_simp [hk_pos.ne']
    rw [hmul, mul_div_cancel_right₀ _ hμ_pos.ne', sub_self]
  have hln_total :
      (rs.map fun (r : ℕ) => Real.log ((r : ℝ) + 1)).sum ≤ (rs.length : ℝ) * Real.log μ := by
    have := hln_le rs
    rw [sum_map_log_sub, sum_map_div_sub_one, hzero] at this
    linarith
  rw [sum_map_logb_eq_div, Real.logb, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hln_total hlog2_pos.le

/-- Equality holds in `sum_logb_le_equal_runs` iff every run has the same size `rs.sum / rs.length`
(`lem: equalsize`, `main.tex:558-560`). -/
theorem sum_logb_eq_equal_runs_iff {rs : List ℕ} (hne : rs ≠ []) :
    (rs.map fun (r : ℕ) => Real.logb 2 ((r : ℝ) + 1)).sum =
        (rs.length : ℝ) * Real.logb 2 ((rs.sum : ℝ) / (rs.length : ℝ) + 1) ↔
      ∀ r ∈ rs, (r : ℝ) = (rs.sum : ℝ) / (rs.length : ℝ) := by
  have hk_pos : (0 : ℝ) < (rs.length : ℝ) := by
    exact_mod_cast List.length_pos_of_ne_nil hne
  set μ : ℝ := (rs.sum : ℝ) / (rs.length : ℝ) + 1
  have hμ_pos : 0 < μ := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro heq r hr
    by_contra hne_r
    have hne_div : ((r : ℝ) + 1) / μ ≠ 1 := by
      intro h1
      have h2 : (r : ℝ) + 1 = μ := (div_eq_one_iff_eq hμ_pos.ne').mp h1
      exact hne_r (by simp only [μ] at h2; linarith)
    have hstrict : ∀ xs : List ℕ, r ∈ xs →
        (xs.map fun (x : ℕ) => Real.log ((x : ℝ) + 1) - Real.log μ).sum <
          (xs.map fun (x : ℕ) => ((x : ℝ) + 1) / μ - 1).sum := by
      intro xs hrx
      induction xs with
      | nil => simp at hrx
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hx_pos : 0 < (x : ℝ) + 1 := by positivity
        have hstep_le : ∀ y : ℕ, Real.log ((y : ℝ) + 1) - Real.log μ ≤ ((y : ℝ) + 1) / μ - 1 := by
          intro y
          have hy_pos : 0 < (y : ℝ) + 1 := by positivity
          rw [← Real.log_div hy_pos.ne' hμ_pos.ne']
          exact Real.log_le_sub_one_of_pos (div_pos hy_pos hμ_pos)
        have htail_le : ∀ ys : List ℕ,
            (ys.map fun (y : ℕ) => Real.log ((y : ℝ) + 1) - Real.log μ).sum ≤
              (ys.map fun (y : ℕ) => ((y : ℝ) + 1) / μ - 1).sum := by
          intro ys
          induction ys with
          | nil => simp
          | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; linarith [hstep_le y]
        rcases List.mem_cons.mp hrx with rfl | hrx'
        · have hlt : Real.log ((r : ℝ) + 1) - Real.log μ < ((r : ℝ) + 1) / μ - 1 := by
            rw [← Real.log_div hx_pos.ne' hμ_pos.ne']
            exact Real.log_lt_sub_one_of_pos (div_pos hx_pos hμ_pos) hne_div
          linarith [htail_le xs]
        · linarith [hstep_le x, ih hrx']
    have hlt := hstrict rs hr
    have hzero : ((rs.sum : ℝ) + (rs.length : ℝ)) / μ - (rs.length : ℝ) = 0 := by
      have hmul : (rs.sum : ℝ) + (rs.length : ℝ) = (rs.length : ℝ) * μ := by
        simp only [μ]; field_simp [hk_pos.ne']
      rw [hmul, mul_div_cancel_right₀ _ hμ_pos.ne', sub_self]
    rw [sum_map_log_sub, sum_map_div_sub_one, hzero] at hlt
    rw [sum_map_logb_eq_div, Real.logb, ← mul_div_assoc] at heq
    have heq' : (rs.map fun (x : ℕ) => Real.log ((x : ℝ) + 1)).sum =
        (rs.length : ℝ) * Real.log μ :=
      (div_left_inj₀ hlog2_pos.ne').mp heq
    linarith
  · intro hall
    have hmap : rs.map (fun (r : ℕ) => Real.logb 2 ((r : ℝ) + 1)) =
        List.replicate rs.length (Real.logb 2 μ) := by
      refine List.ext_getElem (by simp) ?_
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_replicate]
      rw [hall _ (List.getElem_mem _)]
    rw [hmap, List.sum_replicate, nsmul_eq_mul]

/-- Lemma `lem: equalsize` (`main.tex:558-560`): for any non-empty labeled sequence with
`S = switches l`, `libCost l` is bounded by `(S + 1) * log₂(l.length / (S + 1) + 1)`,
with equality iff all runs have equal length. -/
theorem libCost_le_equal_runs {l : List Bool} (hl : l ≠ []) :
    libCost l ≤ ((switches l : ℝ) + 1) *
      Real.logb 2 ((l.length : ℝ) / ((switches l : ℝ) + 1) + 1) := by
  have hne : runLengths l ≠ [] := by
    intro h
    have := length_runLengths hl
    rw [h] at this
    simp at this
  have h := sum_logb_le_equal_runs hne
  rw [sum_runLengths, length_runLengths hl, Nat.cast_add, Nat.cast_one] at h
  exact h

/-- `x ↦ x * log₂(a / x + 1)` is monotone increasing on `(0, ∞)` for any `a > 0`. -/
theorem mul_logb_div_add_one_mono {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hxy : x ≤ y) :
    x * Real.logb 2 (a / x + 1) ≤ y * Real.logb 2 (a / y + 1) := by
  have hy : 0 < y := hx.trans_le hxy
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
  set p : ℝ := x / y
  have hp0 : 0 < p := div_pos hx hy
  have hp1 : p ≤ 1 := (div_le_one hy).mpr hxy
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hconc := strictConcaveOn_log_Ioi.concaveOn
  have hmem1 : (a / x + 1) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by positivity)
  have hmem2 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hcomb := hconc.2 hmem1 hmem2 hp0.le h1p (by ring : p + (1 - p) = 1)
  have harg : p • (a / x + 1) + (1 - p) • (1 : ℝ) = a / y + 1 := by
    simp only [smul_eq_mul, p]
    field_simp [hx.ne', hy.ne']
    ring
  rw [harg, smul_eq_mul, smul_eq_mul, Real.log_one, mul_zero, add_zero] at hcomb
  have hmul := mul_le_mul_of_nonneg_left hcomb hy.le
  have hpy : y * p = x := mul_div_cancel₀ x hy.ne'
  calc x * Real.log (a / x + 1) = y * (p * Real.log (a / x + 1)) := by rw [← mul_assoc, hpy]
    _ ≤ y * Real.log (a / y + 1) := hmul

/-- Generalized `lem: ibcompare` (`main.tex:565-589`): for any `n > 0`, `S > 0`, and threshold
`M > 0`, `log₂(M + 1) * (S + n / M) ≥ S * log₂(n / S + 1)`. -/
theorem ibcompare_general {n S M : ℝ} (hn : 0 < n) (hS : 0 < S) (hM : 0 < M) :
    S * Real.logb 2 (n / S + 1) ≤ Real.logb 2 (M + 1) * (S + n / M) := by
  have hlogM_nonneg : 0 ≤ Real.logb 2 (M + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  by_cases hcmp : n / M ≤ S
  · have hdiv : n / S ≤ M := by
      rw [div_le_iff₀ hS]
      have := (div_le_iff₀ hM).mp hcmp
      linarith
    have hlog : Real.logb 2 (n / S + 1) ≤ Real.logb 2 (M + 1) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    calc S * Real.logb 2 (n / S + 1)
        ≤ S * Real.logb 2 (M + 1) := mul_le_mul_of_nonneg_left hlog hS.le
      _ = Real.logb 2 (M + 1) * S := mul_comm _ _
      _ ≤ Real.logb 2 (M + 1) * (S + n / M) :=
          mul_le_mul_of_nonneg_left (by linarith [div_pos hn hM]) hlogM_nonneg
  · have hlt : S ≤ n / M := le_of_not_ge hcmp
    have hmono := mul_logb_div_add_one_mono hn hS hlt
    have hdiv_eq : n / (n / M) = M := div_div_cancel₀ hn.ne'
    rw [hdiv_eq] at hmono
    calc S * Real.logb 2 (n / S + 1)
        ≤ (n / M) * Real.logb 2 (M + 1) := hmono
      _ = Real.logb 2 (M + 1) * (n / M) := mul_comm _ _
      _ ≤ Real.logb 2 (M + 1) * (S + n / M) :=
          mul_le_mul_of_nonneg_left (by linarith) hlogM_nonneg

/-- Lemma `lem: ibcompare` (`main.tex:565-570`): with `c = 1`, for all `n ≥ 2` and `S > 0`,
`log₂(log₂ n + 1) * (S + n / log₂ n) ≥ S * log₂(n / S + 1)`. -/
theorem lem_ibcompare {n S : ℝ} (hn : 2 ≤ n) (hS : 0 < S) :
    S * Real.logb 2 (n / S + 1) ≤
      Real.logb 2 (Real.logb 2 n + 1) * (S + n / Real.logb 2 n) := by
  have hlog_pos : 0 < Real.logb 2 n := by
    have : (1 : ℝ) ≤ Real.logb 2 n := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn
    linarith
  exact ibcompare_general (by linarith) hS hlog_pos

end RunsAndSwitches

/-! ### Static binary trees, `ib`, and `lib` -/

section StaticTrees

variable {α : Type*}

/-- A full binary static tree with keys at the leaves (`main.tex:281, 529`). -/
inductive StaticTree (α : Type*) : Type _
  | leaf (a : α) : StaticTree α
  | node (left right : StaticTree α) : StaticTree α
  deriving DecidableEq, Repr

/-- Leaves of a static binary tree in left-to-right order. -/
@[expose] def StaticTree.leaves : StaticTree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

@[simp] theorem StaticTree.leaves_leaf (a : α) : (StaticTree.leaf a).leaves = [a] := rfl

@[simp] theorem StaticTree.leaves_node (l r : StaticTree α) :
    (StaticTree.node l r).leaves = l.leaves ++ r.leaves := rfl

/-- Number of leaves in a static binary tree. -/
@[expose] def StaticTree.numLeaves : StaticTree α → ℕ
  | .leaf _ => 1
  | .node l r => l.numLeaves + r.numLeaves

@[simp] theorem StaticTree.numLeaves_leaf (a : α) : (StaticTree.leaf a).numLeaves = 1 := rfl

@[simp] theorem StaticTree.numLeaves_node (l r : StaticTree α) :
    (StaticTree.node l r).numLeaves = l.numLeaves + r.numLeaves := rfl

/-- Number of internal nodes in a static binary tree. -/
@[expose] def StaticTree.numInternal : StaticTree α → ℕ
  | .leaf _ => 0
  | .node l r => 1 + l.numInternal + r.numInternal

/-- Depth (maximum leaf depth) of a static binary tree. -/
@[expose] def StaticTree.depth : StaticTree α → ℕ
  | .leaf _ => 0
  | .node l r => 1 + max l.depth r.depth

@[simp] theorem StaticTree.depth_leaf (a : α) : (StaticTree.leaf a).depth = 0 := rfl

@[simp] theorem StaticTree.depth_node (l r : StaticTree α) :
    (StaticTree.node l r).depth = 1 + max l.depth r.depth := rfl

/-- Sum of `numLeaves` over all internal vertices of a static binary tree. -/
def StaticTree.internalWeight : StaticTree α → ℕ
  | .leaf _ => 0
  | .node l r => (l.numLeaves + r.numLeaves) + l.internalWeight + r.internalWeight

theorem StaticTree.numLeaves_pos (t : StaticTree α) : 1 ≤ t.numLeaves := by
  induction t with
  | leaf _ => exact le_rfl
  | node l r ihl _ => simp [numLeaves]; omega

theorem StaticTree.length_leaves (t : StaticTree α) : t.leaves.length = t.numLeaves := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr => simp [leaves, numLeaves, ihl, ihr]

theorem StaticTree.numInternal_add_one (t : StaticTree α) : t.numInternal + 1 = t.numLeaves := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr => simp [numInternal, numLeaves]; omega

theorem StaticTree.internalWeight_le (t : StaticTree α) :
    t.internalWeight ≤ t.numLeaves * t.depth := by
  induction t with
  | leaf _ => simp [internalWeight, depth]
  | node l r ihl ihr =>
    simp only [internalWeight, numLeaves, depth]
    have hl : l.numLeaves * l.depth ≤ l.numLeaves * max l.depth r.depth :=
      Nat.mul_le_mul_left _ (le_max_left _ _)
    have hr : r.numLeaves * r.depth ≤ r.numLeaves * max l.depth r.depth :=
      Nat.mul_le_mul_left _ (le_max_right _ _)
    nlinarith

/-- Finite set of keys stored at the leaves of a static binary tree. -/
@[expose] def StaticTree.leafSet [DecidableEq α] (t : StaticTree α) : Finset α :=
  t.leaves.toFinset

@[simp] theorem StaticTree.leafSet_leaf [DecidableEq α] (a : α) :
    (StaticTree.leaf a).leafSet = {a} := by
  simp [leafSet]

theorem StaticTree.mem_leafSet [DecidableEq α] {t : StaticTree α} {x : α} :
    x ∈ t.leafSet ↔ x ∈ t.leaves :=
  List.mem_toFinset

theorem StaticTree.leafSet_node [DecidableEq α] (l r : StaticTree α) :
    (StaticTree.node l r).leafSet = l.leafSet ∪ r.leafSet := by
  simp [leafSet, leaves]

theorem StaticTree.leafSet_nonempty [DecidableEq α] (t : StaticTree α) : t.leafSet.Nonempty := by
  induction t with
  | leaf a => exact ⟨a, by simp [leafSet, leaves]⟩
  | node l _ ihl _ =>
    obtain ⟨x, hx⟩ := ihl
    exact ⟨x, by rw [leafSet_node]; exact Finset.mem_union_left _ hx⟩

theorem StaticTree.card_leafSet_eq [DecidableEq α] {t : StaticTree α} (hnd : t.leaves.Nodup) :
    t.leafSet.card = t.numLeaves := by
  rw [leafSet, List.toFinset_card_of_nodup hnd, length_leaves]

/-- The left/right label sequence at an internal vertex `(l, r)` when its descendant keys are
queried in sorted order (`true` for left subtree, `false` for right subtree). -/
@[expose] def vertexLabels [LinearOrder α] (l r : StaticTree α) : List Bool :=
  ((l.leafSet ∪ r.leafSet).sort (· ≤ ·)).map fun k => decide (k ∈ l.leafSet)

/-- Interleave bound `IB(v)` at an internal vertex `(l, r)` (`main.tex:281`). -/
@[expose] def ibVertex [LinearOrder α] (l r : StaticTree α) : ℕ :=
  switches (vertexLabels l r)

/-- Log-interleave bound `LIB(v)` at an internal vertex `(l, r)` (`def: lib`, `main.tex:530`). -/
@[expose] noncomputable def libVertex [LinearOrder α] (l r : StaticTree α) : ℝ :=
  libCost (vertexLabels l r)

/-- Wilber's interleave bound `IB(P)` summed over all internal vertices of a static tree `P`. -/
@[expose] def ibTree [LinearOrder α] : StaticTree α → ℕ
  | .leaf _ => 0
  | .node l r => ibVertex l r + ibTree l + ibTree r

/-- The log-interleave bound `LIB(P)` summed over all internal vertices of a static tree `P`. -/
@[expose] noncomputable def libTree [LinearOrder α] : StaticTree α → ℝ
  | .leaf _ => 0
  | .node l r => libVertex l r + libTree l + libTree r

@[simp] theorem ibTree_leaf [LinearOrder α] (a : α) : ibTree (.leaf a) = 0 := rfl

@[simp] theorem libTree_leaf [LinearOrder α] (a : α) : libTree (.leaf a) = 0 := rfl

theorem ibTree_node [LinearOrder α] (l r : StaticTree α) :
    ibTree (.node l r) = ibVertex l r + ibTree l + ibTree r := by rfl

theorem libTree_node [LinearOrder α] (l r : StaticTree α) :
    libTree (.node l r) = libVertex l r + libTree l + libTree r := by rfl

theorem vertexLabels_eq_map_of_sort [LinearOrder α] {l r : StaticTree α} {xs : List α}
    (h : (l.leafSet ∪ r.leafSet).sort (· ≤ ·) = xs) :
    vertexLabels l r = xs.map fun k => decide (k ∈ l.leafSet) := by
  rw [vertexLabels, h]

theorem ibVertex_eq_of_labels [LinearOrder α] {l r : StaticTree α} {xs : List Bool}
    (h : vertexLabels l r = xs) : ibVertex l r = switches xs := by
  rw [ibVertex, h]

theorem libVertex_eq_of_labels [LinearOrder α] {l r : StaticTree α} {xs : List Bool}
    (h : vertexLabels l r = xs) : libVertex l r = libCost xs := by
  rw [libVertex, h]

theorem libVertex_eq_libCost [LinearOrder α] (l r : StaticTree α) :
    libVertex l r = libCost (vertexLabels l r) := rfl

theorem length_vertexLabels [LinearOrder α] (l r : StaticTree α) :
    (vertexLabels l r).length = (l.leafSet ∪ r.leafSet).card := by
  simp [vertexLabels, Finset.length_sort]

theorem vertexLabels_ne_nil [LinearOrder α] (l r : StaticTree α) :
    vertexLabels l r ≠ [] := by
  intro h
  have hlen := length_vertexLabels l r
  rw [h, List.length_nil] at hlen
  obtain ⟨x, hx⟩ := l.leafSet_nonempty
  have hpos : 0 < (l.leafSet ∪ r.leafSet).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_union_left _ hx⟩
  omega

/-- At every internal vertex with disjoint left and right subtrees, `ibVertex l r ≥ 1`. -/
theorem one_le_ibVertex [LinearOrder α] {l r : StaticTree α}
    (hdisj : Disjoint l.leafSet r.leafSet) : 1 ≤ ibVertex l r := by
  obtain ⟨x, hx⟩ := l.leafSet_nonempty
  obtain ⟨y, hy⟩ := r.leafSet_nonempty
  have hy_not_l : y ∉ l.leafSet := Finset.disjoint_right.mp hdisj hy
  have htrue : true ∈ vertexLabels l r := by
    simp only [vertexLabels, List.mem_map, Finset.mem_sort, Finset.mem_union]
    exact ⟨x, Or.inl hx, by simp [hx]⟩
  have hfalse : false ∈ vertexLabels l r := by
    simp only [vertexLabels, List.mem_map, Finset.mem_sort, Finset.mem_union]
    exact ⟨y, Or.inr hy, by simp [hy_not_l]⟩
  exact one_le_switches_of_both hfalse htrue

/-- For every static tree with distinct leaves, `numInternal ≤ ibTree`. -/
theorem numInternal_le_ibTree [LinearOrder α] {t : StaticTree α} (hnd : t.leaves.Nodup) :
    t.numInternal ≤ ibTree t := by
  induction t with
  | leaf _ => simp [StaticTree.numInternal, ibTree]
  | node l r ihl ihr =>
    simp only [StaticTree.leaves, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj_list⟩ := hnd
    have hdisj : Disjoint l.leafSet r.leafSet :=
      Finset.disjoint_left.mpr fun x hxl hxr =>
        hdisj_list x (List.mem_toFinset.mp hxl) x (List.mem_toFinset.mp hxr) rfl
    have h1 := one_le_ibVertex hdisj
    have hl := ihl hndl
    have hr := ihr hndr
    simp only [StaticTree.numInternal, ibTree]
    omega

/-- For any static tree `t`, `ibTree t ≤ libTree t` (first inequality of `thm: lib`). -/
theorem ibTree_le_libTree [LinearOrder α] (t : StaticTree α) :
    (ibTree t : ℝ) ≤ libTree t := by
  induction t with
  | leaf _ => simp [ibTree, libTree]
  | node l r ihl ihr =>
    simp only [ibTree, libTree, Nat.cast_add]
    have h : (ibVertex l r : ℝ) ≤ libVertex l r := switches_le_libCost (vertexLabels l r)
    linarith

/-- Upper bound on `libTree t` in terms of `ibTree t` and `t.internalWeight` for any threshold
`M > 0`, generalizing `main.tex:594-599`. -/
theorem libTree_le_of_threshold [LinearOrder α] {t : StaticTree α} (hnd : t.leaves.Nodup)
    {M : ℝ} (hM : 0 < M) :
    libTree t ≤ Real.logb 2 (M + 1) *
      ((ibTree t : ℝ) + (t.numInternal : ℝ) + (t.internalWeight : ℝ) / M) := by
  induction t with
  | leaf _ =>
    simp [libTree, ibTree, StaticTree.numInternal, StaticTree.internalWeight]
  | node l r ihl ihr =>
    simp only [StaticTree.leaves, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj_list⟩ := hnd
    have hdisj : Disjoint l.leafSet r.leafSet :=
      Finset.disjoint_left.mpr fun x hxl hxr =>
        hdisj_list x (List.mem_toFinset.mp hxl) x (List.mem_toFinset.mp hxr) rfl
    have hl := ihl hndl
    have hr := ihr hndr
    have hcard : (l.leafSet ∪ r.leafSet).card = l.numLeaves + r.numLeaves := by
      rw [Finset.card_union_of_disjoint hdisj, l.card_leafSet_eq hndl, r.card_leafSet_eq hndr]
    have hne := vertexLabels_ne_nil l r
    have hv1 : libVertex l r ≤ ((ibVertex l r : ℝ) + 1) *
        Real.logb 2 (((l.numLeaves + r.numLeaves : ℕ) : ℝ) / ((ibVertex l r : ℝ) + 1) + 1) := by
      have := libCost_le_equal_runs hne
      rwa [length_vertexLabels, hcard] at this
    have hpos_nv : (0 : ℝ) < ((l.numLeaves + r.numLeaves : ℕ) : ℝ) := by
      have := l.numLeaves_pos
      exact_mod_cast (by omega : 0 < l.numLeaves + r.numLeaves)
    have hpos_S : (0 : ℝ) < (ibVertex l r : ℝ) + 1 := by positivity
    have hv2 := ibcompare_general hpos_nv hpos_S hM
    have hv : libVertex l r ≤ Real.logb 2 (M + 1) *
        (((ibVertex l r : ℝ) + 1) + ((l.numLeaves + r.numLeaves : ℕ) : ℝ) / M) :=
      hv1.trans hv2
    simp only [libTree, ibTree, StaticTree.numInternal, StaticTree.internalWeight, Nat.cast_add,
      Nat.cast_one] at hv ⊢
    have hdiv : ((l.numLeaves : ℝ) + (r.numLeaves : ℝ) + (l.internalWeight : ℝ) +
        (r.internalWeight : ℝ)) / M =
        ((l.numLeaves : ℝ) + (r.numLeaves : ℝ)) / M +
        (l.internalWeight : ℝ) / M + (r.internalWeight : ℝ) / M := by ring
    rw [hdiv]
    linarith

/-- Build a balanced recursive-halving static binary tree from a non-empty list. -/
def balancedStaticTreeAux : (xs : List α) → xs ≠ [] → StaticTree α
  | [], h => (h rfl).elim
  | [a], _ => .leaf a
  | a :: b :: rest, _ =>
      let xs := a :: b :: rest
      let m := xs.length / 2
      have hne1 : xs.take m ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this
        simp only [xs, m, List.length_cons] at this
        omega
      have hne2 : xs.drop m ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at this
        simp only [xs, m, List.length_cons] at this
        omega
      .node (balancedStaticTreeAux (xs.take m) hne1) (balancedStaticTreeAux (xs.drop m) hne2)
termination_by xs _ => xs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

theorem balancedStaticTreeAux_singleton (a : α) (h : [a] ≠ []) :
    balancedStaticTreeAux [a] h = .leaf a := by
  simp [balancedStaticTreeAux]

theorem balancedStaticTreeAux_eq_node {xs : List α} (h : xs ≠ []) (h2 : 2 ≤ xs.length) :
    ∃ (h1 : xs.take (xs.length / 2) ≠ []) (h2' : xs.drop (xs.length / 2) ≠ []),
      balancedStaticTreeAux xs h =
        .node (balancedStaticTreeAux (xs.take (xs.length / 2)) h1)
          (balancedStaticTreeAux (xs.drop (xs.length / 2)) h2') := by
  cases xs with
  | nil => simp at h2
  | cons a tail =>
    cases tail with
    | nil => simp at h2
    | cons b rest =>
      refine ⟨by intro he; have := congrArg List.length he; simp at this,
        by intro he; have := congrArg List.length he; simp at this; omega,
        by simp [balancedStaticTreeAux]⟩

theorem leaves_balancedStaticTreeAux (xs : List α) (h : xs ≠ []) :
    (balancedStaticTreeAux xs h).leaves = xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    cases xs with
    | nil => exact (h rfl).elim
    | cons a tail =>
      cases tail with
      | nil => simp [balancedStaticTreeAux]
      | cons b rest =>
        simp only [balancedStaticTreeAux, StaticTree.leaves]
        set xs' := a :: b :: rest
        set m := xs'.length / 2
        have hlen1 : (xs'.take m).length < n := by
          simp only [List.length_take, m, xs', List.length_cons] at hn ⊢; omega
        have hlen2 : (xs'.drop m).length < n := by
          simp only [List.length_drop, m, xs', List.length_cons] at hn ⊢; omega
        rw [ih _ hlen1 _ _ rfl, ih _ hlen2 _ _ rfl, List.take_append_drop]

theorem numLeaves_balancedStaticTreeAux (xs : List α) (h : xs ≠ []) :
    (balancedStaticTreeAux xs h).numLeaves = xs.length := by
  rw [← StaticTree.length_leaves, leaves_balancedStaticTreeAux]

theorem depth_balancedStaticTreeAux_le (xs : List α) (h : xs ≠ []) :
    ∀ d : ℕ, xs.length ≤ 2 ^ d → (balancedStaticTreeAux xs h).depth ≤ d := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    intro d hd
    rw [← hn] at hd
    cases xs with
    | nil => exact (h rfl).elim
    | cons a tail =>
      cases tail with
      | nil => simp [balancedStaticTreeAux]
      | cons b rest =>
        cases d with
        | zero => simp only [pow_zero, List.length_cons] at hd; omega
        | succ d =>
          simp only [balancedStaticTreeAux, StaticTree.depth]
          set xs' := a :: b :: rest
          set m := xs'.length / 2
          have hlen1 : (xs'.take m).length < n := by
            simp only [List.length_take, m, xs', List.length_cons] at hn ⊢; omega
          have hlen2 : (xs'.drop m).length < n := by
            simp only [List.length_drop, m, xs', List.length_cons] at hn ⊢; omega
          have h1 : (xs'.take m).length ≤ 2 ^ d := by
            simp only [List.length_take, m]
            have : xs'.length ≤ 2 * 2 ^ d := by simpa [xs', pow_succ, Nat.mul_comm] using hd
            omega
          have h2 : (xs'.drop m).length ≤ 2 ^ d := by
            simp only [List.length_drop, m]
            have : xs'.length ≤ 2 * 2 ^ d := by simpa [xs', pow_succ, Nat.mul_comm] using hd
            omega
          have hd1 := ih _ hlen1 _ (by
            intro he; have := congrArg List.length he
            simp only [List.length_take, List.length_nil, m, xs', List.length_cons] at this; omega)
            rfl d h1
          have hd2 := ih _ hlen2 _ (by
            intro he; have := congrArg List.length he
            simp only [List.length_drop, List.length_nil, m, xs', List.length_cons] at this; omega)
            rfl d h2
          dsimp only [xs', m] at hd1 hd2
          rw [Nat.add_comm 1]
          exact Nat.succ_le_succ (max_le hd1 hd2)

/-- Depth of `balancedStaticTreeAux xs h` is at most `Nat.clog 2 xs.length`. -/
theorem depth_balancedStaticTreeAux_le_clog (xs : List α) (h : xs ≠ []) :
    (balancedStaticTreeAux xs h).depth ≤ Nat.clog 2 xs.length :=
  depth_balancedStaticTreeAux_le xs h (Nat.clog 2 xs.length) (Nat.le_pow_clog (by norm_num) _)

/-- Canonical balanced static binary tree of a permutation `π : Equiv.Perm (Fin n)` (`n ≥ 1`). -/
@[expose] def staticTreeOfPerm {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) : StaticTree (Fin n) :=
  balancedStaticTreeAux (List.ofFn π) (by
    intro h
    have := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at this
    omega)

theorem leaves_staticTreeOfPerm {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    (staticTreeOfPerm hn π).leaves = List.ofFn π :=
  leaves_balancedStaticTreeAux _ _

theorem nodup_leaves_staticTreeOfPerm {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    (staticTreeOfPerm hn π).leaves.Nodup := by
  rw [leaves_staticTreeOfPerm, List.nodup_ofFn]
  exact π.injective

theorem staticTreeOfPerm_eq_of_balanced {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n))
    (hne : List.ofFn π ≠ []) {t : StaticTree (Fin n)}
    (h : balancedStaticTreeAux (List.ofFn π) hne = t) :
    staticTreeOfPerm hn π = t :=
  h

/-- Wilber's interleave bound `IB(π)` on the canonical balanced static tree of `π`. -/
@[expose] def ib {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  if hn : 0 < n then ibTree (staticTreeOfPerm hn π) else 0

/-- The log-interleave bound `LIB(π)` (`def: lib`) on the canonical balanced static tree of `π`. -/
@[expose] noncomputable def lib {n : ℕ} (π : Equiv.Perm (Fin n)) : ℝ :=
  if hn : 0 < n then libTree (staticTreeOfPerm hn π) else 0

theorem ib_eq_ibTree {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    ib π = ibTree (staticTreeOfPerm hn π) := by
  simp [ib, hn]

theorem lib_eq_libTree {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    lib π = libTree (staticTreeOfPerm hn π) := by
  simp [lib, hn]

/-- First inequality of `thm: lib` (`main.tex:237`): `ib(π) ≤ lib(π)` for every permutation `π`. -/
theorem ib_le_lib {n : ℕ} (π : Equiv.Perm (Fin n)) : (ib π : ℝ) ≤ lib π := by
  unfold ib lib
  split_ifs with hn
  · exact ibTree_le_libTree _
  · simp

/-- For `n ≥ 1`, `n - 1 ≤ ib π`. -/
theorem pred_le_ib {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) : n - 1 ≤ ib π := by
  simp only [ib, hn, ↓reduceDIte]
  have h1 := numInternal_le_ibTree (nodup_leaves_staticTreeOfPerm hn π)
  have h2 := (staticTreeOfPerm hn π).numInternal_add_one
  have h3 : (staticTreeOfPerm hn π).numLeaves = n := by
    rw [← StaticTree.length_leaves, leaves_staticTreeOfPerm, List.length_ofFn]
  omega

/-- Auxiliary arithmetic bound: for `n ≥ 2`, `(Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 n`. -/
theorem clog_two_le_two_mul_logb {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
  have hpow : (2 : ℕ) ^ (Nat.clog 2 n - 1) < n := by
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    exact (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
  have hpow_r : (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ (n : ℝ) := by exact_mod_cast hpow.le
  have hlog : ((Nat.clog 2 n - 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc ((Nat.clog 2 n - 1 : ℕ) : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 n - 1)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_r
  have h1_le_log : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by exact_mod_cast hn)
  have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  linarith

/-- Non-asymptotic upper bound for `thm: lib`: for every `n ≥ 2` and permutation `π`,
`lib(π) ≤ 6 * log₂(log₂ n + 1) * ib(π)`. -/
theorem lib_le_six_mul_logb_logb_add_one {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    lib π ≤ 6 * Real.logb 2 (Real.logb 2 (n : ℝ) + 1) * (ib π : ℝ) := by
  have hn0 : 0 < n := by omega
  simp only [lib, ib, hn0, ↓reduceDIte]
  set t := staticTreeOfPerm hn0 π
  have hnd : t.leaves.Nodup := nodup_leaves_staticTreeOfPerm hn0 π
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by exact_mod_cast hn)
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hbase := libTree_le_of_threshold hnd hlog_pos
  have hleaves : t.numLeaves = n := by
    rw [← StaticTree.length_leaves, leaves_staticTreeOfPerm, List.length_ofFn]
  have hint_eq : t.numInternal = n - 1 := by have := t.numInternal_add_one; omega
  have hib_ge : (n - 1 : ℕ) ≤ ibTree t := by have := numInternal_le_ibTree hnd; omega
  have hn_le_2ib : (n : ℝ) ≤ 2 * (ibTree t : ℝ) := by
    have : n ≤ 2 * (n - 1) := by omega
    have : n ≤ 2 * ibTree t := this.trans (Nat.mul_le_mul_left 2 hib_ge)
    exact_mod_cast this
  have hdepth : t.depth ≤ Nat.clog 2 n := by
    have := depth_balancedStaticTreeAux_le_clog (List.ofFn π) (by
      intro h; have := congrArg List.length h; simp at this; omega)
    simpa [t, staticTreeOfPerm, List.length_ofFn] using this
  have hwt : (t.internalWeight : ℝ) ≤ (n : ℝ) * (2 * Real.logb 2 (n : ℝ)) := by
    calc (t.internalWeight : ℝ)
        ≤ ((t.numLeaves * t.depth : ℕ) : ℝ) := by exact_mod_cast t.internalWeight_le
      _ = (n : ℝ) * (t.depth : ℝ) := by rw [Nat.cast_mul, hleaves]
      _ ≤ (n : ℝ) * (Nat.clog 2 n : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hdepth) (by positivity)
      _ ≤ (n : ℝ) * (2 * Real.logb 2 (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (clog_two_le_two_mul_logb hn) (by positivity)
  have hwt_div : (t.internalWeight : ℝ) / Real.logb 2 (n : ℝ) ≤ 2 * (n : ℝ) := by
    rw [div_le_iff₀ hlog_pos]; linarith
  have hnumInt_le : (t.numInternal : ℝ) ≤ (ibTree t : ℝ) := by
    rw [hint_eq]; exact_mod_cast hib_ge
  have hloglog_nonneg : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  calc libTree t
      ≤ Real.logb 2 (Real.logb 2 (n : ℝ) + 1) *
          ((ibTree t : ℝ) + (t.numInternal : ℝ) + (t.internalWeight : ℝ) / Real.logb 2 (n : ℝ)) :=
        hbase
    _ ≤ Real.logb 2 (Real.logb 2 (n : ℝ) + 1) * (6 * (ibTree t : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hloglog_nonneg; linarith
    _ = 6 * Real.logb 2 (Real.logb 2 (n : ℝ) + 1) * (ibTree t : ℝ) := by ring

/-- Theorem `thm: lib` (`main.tex:236-238, 538, 593-601`): for every permutation `π` of `n ≥ 4`
keys, `ib(π) ≤ lib(π) ≤ 12 * log₂(log₂ n) * ib(π)`. -/
theorem thm_lib {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin n)) :
    (ib π : ℝ) ≤ lib π ∧ lib π ≤ 12 * Real.logb 2 (Real.logb 2 (n : ℝ)) * (ib π : ℝ) := by
  refine ⟨ib_le_lib π, ?_⟩
  have h2 : 2 ≤ n := by omega
  have hbase := lib_le_six_mul_logb_logb_add_one h2 π
  have hlog2_ge : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by norm_cast)
  have hstep : Real.logb 2 (Real.logb 2 (n : ℝ) + 1) ≤ 2 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) hlog2_ge
    calc Real.logb 2 (Real.logb 2 (n : ℝ) + 1)
        ≤ Real.logb 2 (2 * Real.logb 2 (n : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      _ = Real.logb 2 2 + Real.logb 2 (Real.logb 2 (n : ℝ)) :=
          Real.logb_mul (by norm_num) (by linarith)
      _ = 1 + Real.logb 2 (Real.logb 2 (n : ℝ)) := by rw [Real.logb_self_eq_one (by norm_num)]
      _ ≤ 2 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by linarith
  have hib_nonneg : (0 : ℝ) ≤ (ib π : ℝ) := Nat.cast_nonneg _
  calc lib π ≤ 6 * Real.logb 2 (Real.logb 2 (n : ℝ) + 1) * (ib π : ℝ) := hbase
    _ ≤ 6 * (2 * Real.logb 2 (Real.logb 2 (n : ℝ))) * (ib π : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by norm_num)) hib_nonneg
    _ = 12 * Real.logb 2 (Real.logb 2 (n : ℝ)) * (ib π : ℝ) := by ring

end StaticTrees

end Papers.arxiv_2110_11836
