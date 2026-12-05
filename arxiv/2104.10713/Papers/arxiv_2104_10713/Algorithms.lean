module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Schwob, Peter Shiue, Rama
   Venkat, "Novel Theorems and Algorithms Relating to the Collatz Conjecture", arXiv:2104.10713,
   https://arxiv.org/abs/2104.10713. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Digits.Defs
public import Papers.arxiv_2104_10713.Basic

import Mathlib.Data.Nat.Digits.Lemmas
import Papers.arxiv_2104_10713.PeakValues

/-!
# Collatz Tree Generation, Iteration/Peak Algorithms, and Descent Reduction

This module formalizes Section 3 (Algorithms 1, 2, 3 and Table 4) and Section 4 (Conclusion) of
Schwob, Shiue, and Venkat (`arXiv:2104.10713`) on the canonical classical Collatz map
`Nat.collatzClassicStep` and canonical conjecture `Nat.CollatzConjecture`. Every theorem is proved
under standard Lean axioms (zero `sorry`, zero custom axioms, zero `native_decide`).

## Main declarations

- **Algorithm 1**: `leftParent`, `rightParent`, `HasRightParent`, `hasRightParent_iff`,
  `instDecidablePredHasRightParent`, `rightParentOption`, `algorithm1Step`,
  `collatz_leftParent`, `collatz_rightParent`, `odd_rightParent`,
  `hasRightParent_iff_exists_odd`, `preimage_eq_left_or_right`, `node_8_no_rightParent`,
  `node_16_parents`, `mem_algorithm1Step_iff`, `algorithm1Step_sound`.
- **Algorithm 2 & Table 4**: `totalStoppingTime`, `stoppingTime`, `totalStoppingTime_spec`,
  `totalStoppingTime_of_conjecture`, `stoppingTime_spec`, `stoppingTime_le_totalStoppingTime`,
  `stoppingTime_of_conjecture`, `digits_base_two_three_four_sound`, `table_4_verification`.
- **Algorithm 3 & Conclusion**: `peakAnalysis`, `peakAnalysis_spec`, `peakAnalysis_sup_eq`,
  `example_15_peak_and_steps`, `section_4_universal_descent_iff`, `section_4_stoppingTime_iff`,
  `section_4_subset_cover_reduction`.

## Source correspondence

- `paper.tex` (`arXiv:2104.10713`):
  - Section 3 (``), Subsection 3.1 (lines 603–638, Algorithm 1):
    `leftParent`, `rightParent`, `HasRightParent`, `rightParentOption`, `algorithm1Step`,
    `collatz_leftParent`, `collatz_rightParent`, `odd_rightParent`, `preimage_eq_left_or_right`,
    `node_8_no_rightParent`, `node_16_parents`, `algorithm1Step_sound`.
  - Section 3 (``), Subsection 3.2 (lines 640–708, Algorithm 2 and Table 4):
    `totalStoppingTime`, `stoppingTime`, `totalStoppingTime_spec`,
    `totalStoppingTime_of_conjecture`, `stoppingTime_spec`, `stoppingTime_le_totalStoppingTime`,
    `stoppingTime_of_conjecture`, `digits_base_two_three_four_sound`, `table_4_verification`.
  - Section 3 (``), Subsection 3.3 (lines 709–748, Algorithm 3):
    `peakAnalysis`, `peakAnalysis_spec`, `peakAnalysis_sup_eq`, `example_15_peak_and_steps`.
  - Section 4 (lines 749–754, Conclusion):
    `section_4_universal_descent_iff`, `section_4_stoppingTime_iff`,
    `section_4_subset_cover_reduction`.

## Formalization Notes

None.
-/

public section

open PaperLib

namespace Papers.arxiv_2104_10713

/-! ### 1. Algorithm 1: Inverse Binary Tree Generation -/

/-- The **left parent** of a node `n` in the inverse Collatz binary tree, namely `2 * n`. -/
def leftParent (n : ℕ) : ℕ := 2 * n

/-- The candidate **right parent** `(n - 1) / 3` of a node `n` in the inverse Collatz tree. -/
def rightParent (n : ℕ) : ℕ := (n - 1) / 3

/-- Predicate asserting that `n` admits an odd Collatz preimage (right parent), characterized by
`0 < n ∧ n % 6 = 4`. -/
def HasRightParent (n : ℕ) : Prop := 0 < n ∧ n % 6 = 4

/-- Unfolding characterization of `HasRightParent`. -/
@[simp, grind =]
theorem hasRightParent_iff {n : ℕ} : HasRightParent n ↔ 0 < n ∧ n % 6 = 4 := by rfl

/-- Computable decidability instance for `HasRightParent`. -/
instance instDecidablePredHasRightParent : DecidablePred HasRightParent :=
  fun n ↦ decidable_of_iff (0 < n ∧ n % 6 = 4) hasRightParent_iff.symm

/-- Optional right parent of `n`: `some ((n - 1) / 3)` when `0 < n ∧ n % 6 = 4`, else `none`. -/
def rightParentOption (n : ℕ) : Option ℕ :=
  if 0 < n ∧ n % 6 = 4 then some ((n - 1) / 3) else none

/-- One step of inverse binary-tree generation starting from child node `n`: emits the 9
left-branch powers `n * 2 ^ (i + 1)` (`i ∈ List.range 9`) and, when `HasRightParent n` holds,
emits `m = (n - 1) / 3` together with `m * 2 ^ (i + 1)` and, whenever `HasRightParent m`,
`(m - 1) / 3`. -/
def algorithm1Step (n : ℕ) : List ℕ :=
  let leftBranch := (List.range 9).map fun i ↦ n * 2 ^ (i + 1)
  let rightBranch :=
    if HasRightParent n then
      let m := rightParent n
      m :: (List.range 9).flatMap fun i ↦
        (m * 2 ^ (i + 1)) :: if HasRightParent m then [rightParent m] else []
    else []
  leftBranch ++ rightBranch

/-- Applying `Nat.collatzClassicStep` to `leftParent n` returns `n`. -/
@[simp]
theorem collatz_leftParent (n : ℕ) : Nat.collatzClassicStep (leftParent n) = n :=
  Nat.collatzClassicStep_two_mul n

/-- Applying `Nat.collatzClassicStep` to `rightParent n` returns `n` whenever
`HasRightParent n`. -/
theorem collatz_rightParent {n : ℕ} (h : HasRightParent n) :
    Nat.collatzClassicStep (rightParent n) = n := by
  rcases hasRightParent_iff.mp h with ⟨_, hmod⟩
  rw [rightParent, collatzClassicStep_mod_two_eq_one (by omega)]
  omega

/-- Whenever `HasRightParent n` holds, `rightParent n` is odd. -/
theorem odd_rightParent {n : ℕ} (h : HasRightParent n) : Odd (rightParent n) := by
  rcases hasRightParent_iff.mp h with ⟨_, hmod⟩
  rw [rightParent, Nat.odd_iff]
  omega

/-- Semantic equivalence: `HasRightParent n` holds if and only if `n` has an odd classical
Collatz preimage. -/
theorem hasRightParent_iff_exists_odd {n : ℕ} :
    HasRightParent n ↔ ∃ u : ℕ, Odd u ∧ Nat.collatzClassicStep u = n := by
  constructor
  · intro h
    exact ⟨rightParent n, odd_rightParent h, collatz_rightParent h⟩
  · rintro ⟨u, hu, rfl⟩
    rw [Nat.collatzClassicStep_of_odd hu, hasRightParent_iff]
    rcases Nat.odd_iff.mp hu with hmod
    omega

/-- Exact preimage dichotomy in terms of `leftParent` and `rightParent`: for `n > 0`, `m > 0`
maps to `n` under `Nat.collatzClassicStep` iff `m = leftParent n` or
`HasRightParent n ∧ m = rightParent n`. -/
theorem preimage_eq_left_or_right {m n : ℕ} (hn : 0 < n) :
    Nat.collatzClassicStep m = n ∧ 0 < m ↔
      m = leftParent n ∨ (HasRightParent n ∧ m = rightParent n) := by
  rw [leftParent, rightParent, hasRightParent_iff]
  constructor
  · rintro ⟨hm, hmpos⟩
    by_cases he : m % 2 = 0
    · rw [collatzClassicStep_mod_two_eq_zero he] at hm
      exact Or.inl (by omega)
    · rw [collatzClassicStep_mod_two_eq_one (by omega)] at hm
      exact Or.inr ⟨⟨hn, by omega⟩, by omega⟩
  · rintro (rfl | ⟨⟨_, hmod⟩, rfl⟩)
    · exact ⟨Nat.collatzClassicStep_two_mul n, by omega⟩
    · refine ⟨?_, by omega⟩
      rw [collatzClassicStep_mod_two_eq_one (by omega)]
      omega

/-- Node `8` has left parent `16` and no right parent: `rightParentOption 8 = none` and there is
no odd `u` with `Nat.collatzClassicStep u = 8`. -/
theorem node_8_no_rightParent :
    leftParent 8 = 16 ∧ rightParentOption 8 = none ∧
      ¬ ∃ u : ℕ, Odd u ∧ Nat.collatzClassicStep u = 8 := by
  refine ⟨by rfl, by decide, ?_⟩
  rintro ⟨u, hu, h8⟩
  rw [Nat.collatzClassicStep_of_odd hu] at h8
  omega

/-- Node `16` has left parent `32` and right parent `5`, with `Nat.collatzClassicStep 32 = 16` and
`Nat.collatzClassicStep 5 = 16`. -/
theorem node_16_parents :
    leftParent 16 = 32 ∧ rightParentOption 16 = some 5 ∧
      Nat.collatzClassicStep 32 = 16 ∧ Nat.collatzClassicStep 5 = 16 :=
  ⟨by rfl, by decide, by decide, by decide⟩

/-- Exact membership characterization for `algorithm1Step n`. -/
theorem mem_algorithm1Step_iff {n x : ℕ} :
    x ∈ algorithm1Step n ↔
      (∃ i ∈ List.range 9, x = n * 2 ^ (i + 1)) ∨
        (HasRightParent n ∧
          (x = rightParent n ∨
            (∃ i ∈ List.range 9, x = rightParent n * 2 ^ (i + 1)) ∨
            (HasRightParent (rightParent n) ∧ x = rightParent (rightParent n)))) := by
  simp only [algorithm1Step, List.mem_append, List.mem_map]
  split_ifs with hn hm
  · simp only [List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl | ⟨i, hi, rfl | rfl⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨hn, Or.inl rfl⟩
      · exact Or.inr ⟨hn, Or.inr (Or.inl ⟨i, hi, rfl⟩)⟩
      · exact Or.inr ⟨hn, Or.inr (Or.inr ⟨hm, rfl⟩)⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨_, rfl | ⟨i, hi, rfl⟩ | ⟨_, rfl⟩⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨i, hi, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨0, by decide, Or.inr rfl⟩)
  · simp only [List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl | ⟨i, hi, rfl⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨hn, Or.inl rfl⟩
      · exact Or.inr ⟨hn, Or.inr (Or.inl ⟨i, hi, rfl⟩)⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨_, rfl | ⟨i, hi, rfl⟩ | ⟨hm', _⟩⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
      · exact absurd hm' hm
  · simp only [List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact Or.inl ⟨i, hi, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨hn', _⟩)
      · exact ⟨i, hi, rfl⟩
      · exact absurd hn' hn

/-- Soundness of inverse binary-tree generation: for any positive child node `n > 0`, every
ancestor `x` emitted by `algorithm1Step n` is strictly positive and reaches `n` in at least one
classical Collatz step. -/
theorem algorithm1Step_sound {n : ℕ} (hn : 0 < n) {x : ℕ} (hx : x ∈ algorithm1Step n) :
    0 < x ∧ ∃ k : ℕ, 1 ≤ k ∧ Nat.collatzClassicStep^[k] x = n := by
  rcases mem_algorithm1Step_iff.mp hx with
    ⟨i, _, rfl⟩ | ⟨hrn, rfl | ⟨i, _, rfl⟩ | ⟨hrm, rfl⟩⟩
  · exact ⟨Nat.mul_pos hn (Nat.two_pow_pos (i + 1)), i + 1, by omega,
      collatzClassicStep_iter_mul_two_pow n (i + 1)⟩
  · exact ⟨(odd_rightParent hrn).pos, 1, le_rfl, by simpa using collatz_rightParent hrn⟩
  · refine ⟨Nat.mul_pos (odd_rightParent hrn).pos (Nat.two_pow_pos (i + 1)), i + 2, by omega, ?_⟩
    rw [show i + 2 = (i + 1) + 1 by omega, Function.iterate_succ_apply',
      collatzClassicStep_iter_mul_two_pow, collatz_rightParent hrn]
  · refine ⟨(odd_rightParent hrm).pos, 2, by omega, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_one,
      collatz_rightParent hrm, collatz_rightParent hrn]

/-! ### 2. Algorithm 2: Iteration Analysis and Table 4 -/

/-- The **total stopping time** of `n` under `Nat.collatzClassicStep`, defined as the least `k : ℕ`
such that `Nat.collatzClassicStep^[k] n = 1` (taking the standard `ℕ` totalized value `0` when `n`
never reaches `1`). -/
noncomputable def totalStoppingTime (n : ℕ) : ℕ :=
  sInf { k : ℕ | Nat.collatzClassicStep^[k] n = 1 }

/-- The **(finite) stopping time** of `n` under `Nat.collatzClassicStep`, defined as the least
positive `k ≥ 1` such that `Nat.collatzClassicStep^[k] n < n` (taking the standard `ℕ` totalized
value `0` when no iterate drops strictly below `n`). -/
noncomputable def stoppingTime (n : ℕ) : ℕ :=
  sInf { k : ℕ | 1 ≤ k ∧ Nat.collatzClassicStep^[k] n < n }

/-- Exact minimality specification for `totalStoppingTime n` whenever `n` terminates. -/
theorem totalStoppingTime_spec {n : ℕ} (h : Nat.CollatzTerminates n) :
    Nat.collatzClassicStep^[totalStoppingTime n] n = 1 ∧
      ∀ m < totalStoppingTime n, Nat.collatzClassicStep^[m] n ≠ 1 := by
  have hne : { k : ℕ | Nat.collatzClassicStep^[k] n = 1 }.Nonempty :=
    collatzTerminates_iff_classic_all.mp h
  exact ⟨Nat.sInf_mem hne, fun _ hm ↦ Nat.notMem_of_lt_sInf hm⟩

/-- Conditional specification for `totalStoppingTime n` under `Nat.CollatzConjecture`. -/
theorem totalStoppingTime_of_conjecture (hC : Nat.CollatzConjecture) {n : ℕ} (hn : 0 < n) :
    Nat.collatzClassicStep^[totalStoppingTime n] n = 1 ∧
      ∀ m < totalStoppingTime n, Nat.collatzClassicStep^[m] n ≠ 1 :=
  totalStoppingTime_spec (Nat.CollatzConjecture.terminates hC hn)

private lemma one_le_totalStoppingTime {n : ℕ} (hn : 2 ≤ n) (h : Nat.CollatzTerminates n) :
    1 ≤ totalStoppingTime n := by
  by_contra hlt
  have h0 : totalStoppingTime n = 0 := by omega
  have h1 := (totalStoppingTime_spec h).1
  rw [h0, Function.iterate_zero_apply] at h1
  omega

/-- Exact minimality specification for `stoppingTime n` whenever some iterate `k ≥ 1` drops
strictly below `n`. -/
theorem stoppingTime_spec {n : ℕ} (hex : ∃ k : ℕ, 1 ≤ k ∧ Nat.collatzClassicStep^[k] n < n) :
    1 ≤ stoppingTime n ∧ Nat.collatzClassicStep^[stoppingTime n] n < n ∧
      ∀ m, 1 ≤ m → m < stoppingTime n → n ≤ Nat.collatzClassicStep^[m] n := by
  have hmem : stoppingTime n ∈ { k : ℕ | 1 ≤ k ∧ Nat.collatzClassicStep^[k] n < n } :=
    Nat.sInf_mem hex
  refine ⟨hmem.1, hmem.2, fun m hm1 hmlt ↦ ?_⟩
  have hnot : m ∉ { k : ℕ | 1 ≤ k ∧ Nat.collatzClassicStep^[k] n < n } :=
    Nat.notMem_of_lt_sInf hmlt
  simp only [Set.mem_ofPred_eq, not_and, not_lt] at hnot
  exact hnot hm1

/-- For `n ≥ 2` terminating, `stoppingTime n` satisfies
`1 ≤ stoppingTime n ≤ totalStoppingTime n`. -/
theorem stoppingTime_le_totalStoppingTime {n : ℕ} (hn : 2 ≤ n) (h : Nat.CollatzTerminates n) :
    1 ≤ stoppingTime n ∧ stoppingTime n ≤ totalStoppingTime n := by
  have hmem : totalStoppingTime n ∈ { k : ℕ | 1 ≤ k ∧ Nat.collatzClassicStep^[k] n < n } :=
    ⟨one_le_totalStoppingTime hn h, by rw [(totalStoppingTime_spec h).1]; omega⟩
  exact ⟨(stoppingTime_spec ⟨totalStoppingTime n, hmem⟩).1, Nat.sInf_le hmem⟩

/-- Conditional specification for `stoppingTime n` under `Nat.CollatzConjecture` for `n ≥ 2`. -/
theorem stoppingTime_of_conjecture (hC : Nat.CollatzConjecture) {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ stoppingTime n ∧ Nat.collatzClassicStep^[stoppingTime n] n < n ∧
      ∀ m, 1 ≤ m → m < stoppingTime n → n ≤ Nat.collatzClassicStep^[m] n := by
  have h := Nat.CollatzConjecture.terminates hC (by omega : 1 ≤ n)
  exact stoppingTime_spec ⟨totalStoppingTime n, one_le_totalStoppingTime hn h,
    by rw [(totalStoppingTime_spec h).1]; omega⟩

/-- Soundness of little-endian `Nat.digits b n` for bases `b ∈ {2, 3, 4}`: positional evaluation
`Nat.ofDigits b (Nat.digits b n)` recovers `n` and every digit is strictly less than `b`. -/
theorem digits_base_two_three_four_sound {b : ℕ} (hb : b = 2 ∨ b = 3 ∨ b = 4) (n : ℕ) :
    Nat.ofDigits b (Nat.digits b n) = n ∧ ∀ d ∈ Nat.digits b n, d < b := by
  have hb1 : 1 < b := by omega
  exact ⟨Nat.ofDigits_digits b n, fun d hd ↦ Nat.digits_lt_base hb1 hd⟩

private lemma totalStoppingTime_eq_of_decide {n k : ℕ}
    (hk : Nat.collatzClassicStep^[k] n = 1)
    (hmin : (List.range k).all (fun m ↦ decide (Nat.collatzClassicStep^[m] n ≠ 1)) = true) :
    totalStoppingTime n = k := by
  have hle : totalStoppingTime n ≤ k := Nat.sInf_le hk
  apply le_antisymm hle
  by_contra hlt
  have hmem : totalStoppingTime n ∈ List.range k := List.mem_range.mpr (by omega)
  rw [List.all_eq_true] at hmin
  have hterm : Nat.CollatzTerminates n := collatzTerminates_iff_classic_all.mpr ⟨k, hk⟩
  exact of_decide_eq_true (hmin (totalStoppingTime n) hmem) (totalStoppingTime_spec hterm).1

private lemma stoppingTime_eq_of_decide {n c : ℕ} (hc : 1 ≤ c)
    (hlt : Nat.collatzClassicStep^[c] n < n)
    (hmin : (List.range c).all
      (fun m ↦ decide (m = 0 ∨ n ≤ Nat.collatzClassicStep^[m] n)) = true) :
    stoppingTime n = c := by
  have hle : stoppingTime n ≤ c := Nat.sInf_le ⟨hc, hlt⟩
  apply le_antisymm hle
  by_contra hlt'
  have hspec := stoppingTime_spec ⟨c, hc, hlt⟩
  have hmem : stoppingTime n ∈ List.range c := List.mem_range.mpr (by omega)
  rw [List.all_eq_true] at hmin
  rcases of_decide_eq_true (hmin (stoppingTime n) hmem) with h0 | hge <;> omega

private lemma digits_eq_of_ofDigits {b n : ℕ} {L : List ℕ} (hb : 1 < b)
    (hv : Nat.ofDigits b L = n ∧ L.all (fun d ↦ decide (d < b)) = true ∧
      L.getLast? ≠ some 0) :
    Nat.digits b n = L := by
  rcases hv with ⟨rfl, hlt, hne⟩
  refine Nat.digits_ofDigits b hb L (fun d hd ↦ ?_) (fun hnil ↦ ?_)
  · rw [List.all_eq_true] at hlt
    exact of_decide_eq_true (hlt d hd)
  · rw [List.getLast?_eq_some_getLast hnil] at hne
    exact fun hzero ↦ hne (congrArg some hzero)

private lemma table4_row {n tot stop : ℕ} {d2 d3 d4 : List ℕ}
    (htot : Nat.collatzClassicStep^[tot] n = 1 ∧
      (List.range tot).all (fun m ↦ decide (Nat.collatzClassicStep^[m] n ≠ 1)) = true)
    (hstop : 1 ≤ stop ∧ Nat.collatzClassicStep^[stop] n < n ∧
      (List.range stop).all
        (fun m ↦ decide (m = 0 ∨ n ≤ Nat.collatzClassicStep^[m] n)) = true)
    (hd : (Nat.ofDigits 2 d2 = n ∧ d2.all (fun d ↦ decide (d < 2)) = true ∧
        d2.getLast? ≠ some 0) ∧
      (Nat.ofDigits 3 d3 = n ∧ d3.all (fun d ↦ decide (d < 3)) = true ∧
        d3.getLast? ≠ some 0) ∧
      (Nat.ofDigits 4 d4 = n ∧ d4.all (fun d ↦ decide (d < 4)) = true ∧
        d4.getLast? ≠ some 0)) :
    totalStoppingTime n = tot ∧ stoppingTime n = stop ∧
      Nat.digits 2 n = d2 ∧ Nat.digits 3 n = d3 ∧ Nat.digits 4 n = d4 :=
  ⟨totalStoppingTime_eq_of_decide htot.1 htot.2,
    stoppingTime_eq_of_decide hstop.1 hstop.2.1 hstop.2.2,
    digits_eq_of_ofDigits (by decide) hd.1,
    digits_eq_of_ofDigits (by decide) hd.2.1,
    digits_eq_of_ofDigits (by decide) hd.2.2⟩

/-- Exact verification of all 10 odd seeds `n ∈ {3, 5, 7, 9, 11, 13, 15, 17, 19, 21}` for
`totalStoppingTime n`, `stoppingTime n`, and little-endian base-2, base-3, and base-4 digits. -/
theorem table_4_verification :
    (totalStoppingTime 3 = 7 ∧ stoppingTime 3 = 6 ∧
      Nat.digits 2 3 = [1, 1] ∧ Nat.digits 3 3 = [0, 1] ∧ Nat.digits 4 3 = [3]) ∧
    (totalStoppingTime 5 = 5 ∧ stoppingTime 5 = 3 ∧
      Nat.digits 2 5 = [1, 0, 1] ∧ Nat.digits 3 5 = [2, 1] ∧ Nat.digits 4 5 = [1, 1]) ∧
    (totalStoppingTime 7 = 16 ∧ stoppingTime 7 = 11 ∧
      Nat.digits 2 7 = [1, 1, 1] ∧ Nat.digits 3 7 = [1, 2] ∧ Nat.digits 4 7 = [3, 1]) ∧
    (totalStoppingTime 9 = 19 ∧ stoppingTime 9 = 3 ∧
      Nat.digits 2 9 = [1, 0, 0, 1] ∧ Nat.digits 3 9 = [0, 0, 1] ∧ Nat.digits 4 9 = [1, 2]) ∧
    (totalStoppingTime 11 = 14 ∧ stoppingTime 11 = 8 ∧
      Nat.digits 2 11 = [1, 1, 0, 1] ∧ Nat.digits 3 11 = [2, 0, 1] ∧ Nat.digits 4 11 = [3, 2]) ∧
    (totalStoppingTime 13 = 9 ∧ stoppingTime 13 = 3 ∧
      Nat.digits 2 13 = [1, 0, 1, 1] ∧ Nat.digits 3 13 = [1, 1, 1] ∧ Nat.digits 4 13 = [1, 3]) ∧
    (totalStoppingTime 15 = 17 ∧ stoppingTime 15 = 11 ∧
      Nat.digits 2 15 = [1, 1, 1, 1] ∧ Nat.digits 3 15 = [0, 2, 1] ∧ Nat.digits 4 15 = [3, 3]) ∧
    (totalStoppingTime 17 = 12 ∧ stoppingTime 17 = 3 ∧
      Nat.digits 2 17 = [1, 0, 0, 0, 1] ∧ Nat.digits 3 17 = [2, 2, 1] ∧
        Nat.digits 4 17 = [1, 0, 1]) ∧
    (totalStoppingTime 19 = 20 ∧ stoppingTime 19 = 6 ∧
      Nat.digits 2 19 = [1, 1, 0, 0, 1] ∧ Nat.digits 3 19 = [1, 0, 2] ∧
        Nat.digits 4 19 = [3, 0, 1]) ∧
    (totalStoppingTime 21 = 7 ∧ stoppingTime 21 = 3 ∧
      Nat.digits 2 21 = [1, 0, 1, 0, 1] ∧ Nat.digits 3 21 = [0, 1, 2] ∧
        Nat.digits 4 21 = [1, 1, 1]) :=
  ⟨table4_row (by decide) (by decide) (by decide),
    table4_row (by decide) (by decide) (by decide),
    table4_row (by decide) (by decide) (by decide),
    table4_row (by decide) (by decide) (by decide),
    table4_row (by decide) (by decide) (by decide),
    table4_row (by decide) (by decide) (by decide),
    table4_row (by decide) (by decide) (by decide),
    table4_row (by decide) (by decide) (by decide),
    table4_row (by decide) (by decide) (by decide),
    table4_row (by decide) (by decide) (by decide)⟩

/-! ### 3. Algorithm 3: Peak Analysis -/

/-- Output pair `(peak, c)` of peak analysis on `n`, pairing the classical Collatz orbit peak
`collatzPeak n` with `totalStoppingTime n`. -/
noncomputable def peakAnalysis (n : ℕ) : ℕ × ℕ := (collatzPeak n, totalStoppingTime n)

/-- Exact specification of `peakAnalysis n` for any `n > 0` terminating: the first component
equals `max 4 (sup_{k ≤ totalStoppingTime n} Nat.collatzClassicStep^[k] n)` and the second
component is the iterate count at which `1` is reached. -/
theorem peakAnalysis_spec {n : ℕ} (hn : 0 < n) (h : Nat.CollatzTerminates n) :
    (peakAnalysis n).1 =
        max 4 ((Finset.range ((peakAnalysis n).2 + 1)).sup
          fun k ↦ Nat.collatzClassicStep^[k] n) ∧
      Nat.collatzClassicStep^[(peakAnalysis n).2] n = 1 := by
  have h1 : Nat.collatzClassicStep^[totalStoppingTime n] n = 1 := (totalStoppingTime_spec h).1
  have hbdd := collatzTerminates_bddAbove_classic h
  refine ⟨le_antisymm ?_ ?_, h1⟩
  · rw [peakAnalysis, collatzPeak_eq_max_of_iter_eq_one h1]
  · refine max_le ?_
      (Finset.sup_le fun k _ ↦ collatzClassicStep_iter_le_collatzPeak hbdd k)
    exact Nat.le_of_dvd (collatzPeak_pos hn hbdd) (theorem_2_10 hn hbdd).1

/-- For every `n ≥ 3` terminating, the peak value `(peakAnalysis n).1` equals the finite supremum
`sup_{k ≤ totalStoppingTime n} Nat.collatzClassicStep^[k] n` without the `max 4` floor. -/
theorem peakAnalysis_sup_eq {n : ℕ} (hn : 3 ≤ n) (h : Nat.CollatzTerminates n) :
    (peakAnalysis n).1 =
      (Finset.range ((peakAnalysis n).2 + 1)).sup fun k ↦ Nat.collatzClassicStep^[k] n := by
  rw [(peakAnalysis_spec (by omega) h).1, max_eq_right]
  by_cases hn4 : 4 ≤ n
  · have h0 : 0 ∈ Finset.range ((peakAnalysis n).2 + 1) := Finset.mem_range.mpr (by omega)
    exact le_trans hn4 (Finset.le_sup (f := fun k ↦ Nat.collatzClassicStep^[k] n) h0)
  · have hn3 : n = 3 := by omega
    subst hn3
    have htot : 1 ≤ (peakAnalysis 3).2 := one_le_totalStoppingTime (by decide) h
    have h1 : 1 ∈ Finset.range ((peakAnalysis 3).2 + 1) := Finset.mem_range.mpr (by omega)
    exact le_trans (by decide : 4 ≤ Nat.collatzClassicStep^[1] 3)
      (Finset.le_sup (f := fun k ↦ Nat.collatzClassicStep^[k] 3) h1)

/-- Benchmark verification for `n = 15`: `peakAnalysis 15 = (160, 17)`, i.e.,
`collatzPeak 15 = 160` and `totalStoppingTime 15 = 17`. -/
theorem example_15_peak_and_steps : peakAnalysis 15 = (160, 17) := by
  refine Prod.ext ?_ (totalStoppingTime_eq_of_decide (by decide) (by decide))
  rw [peakAnalysis,
    collatzPeak_eq_max_of_iter_eq_one (by decide : Nat.collatzClassicStep^[17] 15 = 1)]
  decide

/-! ### 4. Conclusion: Universal Descent and Subset-Covering Reductions -/

/-- Universal descent equivalence: every integer `n ≥ 2` drops strictly below `n` after at least
one classical Collatz iteration if and only if `Nat.CollatzConjecture` holds. -/
theorem section_4_universal_descent_iff :
    (∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ Nat.collatzClassicStep^[k] n < n) ↔
      Nat.CollatzConjecture := by
  rw [Nat.collatzConjecture_iff_classic]
  constructor
  · intro hdrop n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le hn with rfl | hgt
      · exact ⟨0, rfl⟩
      · obtain ⟨k, -, hklt⟩ := hdrop n hgt
        have hpos : 1 ≤ Nat.collatzClassicStep^[k] n := collatzClassicStep_iter_pos hn k
        obtain ⟨m, hm⟩ := ih (Nat.collatzClassicStep^[k] n) hklt hpos
        exact ⟨m + k, by rwa [Function.iterate_add_apply]⟩
  · intro hC n hn2
    obtain ⟨k, hk⟩ := hC n (by omega)
    have hkpos : 1 ≤ k := by
      by_contra hk0
      have h0 : k = 0 := by omega
      rw [h0, Function.iterate_zero_apply] at hk
      omega
    exact ⟨k, hkpos, by rw [hk]; omega⟩

/-- Stopping-time characterization of the Collatz conjecture: `Nat.CollatzConjecture` holds if
and only if `1 ≤ stoppingTime n` for every `n ≥ 2`. -/
theorem section_4_stoppingTime_iff :
    (∀ n : ℕ, 2 ≤ n → 1 ≤ stoppingTime n) ↔ Nat.CollatzConjecture := by
  constructor
  · intro hstop
    rw [← section_4_universal_descent_iff]
    exact fun n hn ↦ Nat.nonempty_of_pos_sInf (hstop n hn)
  · intro hC n hn
    exact (stoppingTime_of_conjecture hC hn).1

/-- Subset-covering reduction for the Collatz conjecture: if a predicate `P : ℕ → Prop` implies
finite descent `∃ k ≥ 1, Nat.collatzClassicStep^[k] n < n` on `{n | 2 ≤ n}`, then verifying
`Nat.CollatzTerminates n` on the uncovered complement `{n ≥ 2 | ¬ P n}` suffices to establish
`Nat.CollatzConjecture`. -/
theorem section_4_subset_cover_reduction {P : ℕ → Prop}
    (hP : ∀ n : ℕ, 2 ≤ n → P n → ∃ k : ℕ, 1 ≤ k ∧ Nat.collatzClassicStep^[k] n < n)
    (hrem : ∀ n : ℕ, 2 ≤ n → ¬ P n → Nat.CollatzTerminates n) :
    Nat.CollatzConjecture := by
  rw [Nat.collatzConjecture_iff_classic]
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · exact ⟨0, rfl⟩
    · by_cases hPn : P n
      · obtain ⟨k, -, hklt⟩ := hP n hgt hPn
        have hpos : 1 ≤ Nat.collatzClassicStep^[k] n := collatzClassicStep_iter_pos hn k
        obtain ⟨m, hm⟩ := ih (Nat.collatzClassicStep^[k] n) hklt hpos
        exact ⟨m + k, by rwa [Function.iterate_add_apply]⟩
      · exact collatzTerminates_iff_classic_all.mp (hrem n hgt hPn)

end Papers.arxiv_2104_10713
