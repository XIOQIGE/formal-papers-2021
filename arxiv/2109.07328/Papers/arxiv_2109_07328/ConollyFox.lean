module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas M. Lewis, Fabian Salinas, "Optimal
   pebbling of complete binary trees and a meta-Fibonacci sequence", arXiv:2109.07328,
   https://arxiv.org/abs/2109.07328. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2109_07328.Sequences

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connections with the Conolly–Fox Sequence

This module formalizes Section 6 (and the introductory recurrence in Section 1.1) of Lewis and
Salinas (`arXiv:2109.07328v1`), establishing the exact identity relating the binary-tree pebbling
partial sums `partialSumS` ($s_n$) to the Conolly–Fox meta-Fibonacci sequence `conollyFox` ($c_n$)
under standard Lean axioms:

$$s_n = 4 c_n + n.$$

We construct the recursively doubled `{0, 1}`-lists `listD` ($D_k$), their 1-indexed limit
difference sequence `seqD` ($d_n$, OEIS A079559), and the partial-sum sequence
`conollyFox n = ∑_{i=1}^n d_i`. Using the dyadic self-similarity of `listD`, we prove
unconditionally that `conollyFox` satisfies the initial conditions $c(1) = 1$, $c(2) = 2$ and the
nested meta-Fibonacci recurrence

$$c(n) = c(n - c(n - 1)) + c(n - 1 - c(n - 2)) \qquad (n \ge 3),$$

that these initial conditions and recurrence uniquely determine $c(n)$ for all $n \ge 1$, and that
$a_n = 4 d_n + 1$ yields $s_n = 4 c_n + n$. (Note that while Section 1.1 of the preprint writes
"$n \ge 2$" after $c(1) = 1, c(2) = 2$, the 1-indexed recurrence avoids $c(0)$ for $n \ge 3$ and
also holds at $n = 2$ with the natural convention $c(0) = 0$.)

## Main declarations

* `Papers.arxiv_2109_07328.listD`: recursively doubled `{0, 1}`-lists `D_k` with `D_0 = []`,
  `D_1 = [1]`, and `D_{k+2} = join [D_{k+1}, D_{k+1}, [0]]`.
* `Papers.arxiv_2109_07328.listA_eq_map_listD`: entrywise relation
  `listA k = (listD k).map (fun d ↦ 4 * d + 1)`.
* `Papers.arxiv_2109_07328.seqD`: 1-indexed limit difference sequence `d_n` (`d_0 = 0`).
* `Papers.arxiv_2109_07328.seqA_eq_four_mul_seqD_add_one`: identity `a_n = 4 d_n + 1` (`1 ≤ n`).
* `Papers.arxiv_2109_07328.conollyFox`: the Conolly–Fox sequence `c_n = ∑_{i=1}^n d_i`.
* `Papers.arxiv_2109_07328.conollyFox_recurrence`: unconditional nested recurrence
  `c(n) = c(n - c(n - 1)) + c(n - 1 - c(n - 2))` for `3 ≤ n` (and `2 ≤ n` with `c(0) = 0`).
* `Papers.arxiv_2109_07328.eq_conollyFox_of_recurrence`: uniqueness of any sequence satisfying
  `c(1) = 1`, `c(2) = 2`, and the nested recurrence for `3 ≤ n`.
* `Papers.arxiv_2109_07328.partialSumS_eq_four_mul_conollyFox_add_self`: main identity
  `s_n = 4 c_n + n` for `1 ≤ n`.

## Source correspondence

* §1.1 (``, Eq. ``, `Paper.tex`, lines 225–240):
  `conollyFox_one`, `conollyFox_two`, `conollyFox_recurrence`,
  `conollyFox_recurrence_of_two_le`, `eq_conollyFox_of_recurrence`.
* §6 (``, Theorem ``, Tables `` and
  ``, `Paper.tex`, lines 1008–1069):
  `listD`, `length_listD`, `mem_listD_zero_or_one`, `listD_isPrefix`, `listA_eq_map_listD`,
  `seqD`, `seqA_eq_four_mul_seqD_add_one`, `partialSumS_eq_four_mul_sum_seqD_add_self`,
  `conollyFox`, `partialSumS_eq_four_mul_conollyFox_add_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07328

private lemma getElem_eq_of_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) {i : ℕ}
    (hi₁ : i < L₁.length) (hi₂ : i < L₂.length) : L₁[i]'hi₁ = L₂[i]'hi₂ := by
  subst h
  rfl

private lemma sub_one_lt_two_pow_sub_one_of_pos {n : ℕ} (hn : 1 ≤ n) : n - 1 < 2 ^ n - 1 := by
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  omega

/-! ### Recursively doubled `{0, 1}`-lists `listD` and relation to `listA` -/

/-- Finite lists `D_k` of entries in `{0, 1}`, with `D_0 = []`, `D_1 = [1]`, and
`D_{k+2} = join [D_{k+1}, D_{k+1}, [0]]`. -/
def listD : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | k + 2 => join [listD (k + 1), listD (k + 1), [0]]

@[simp] theorem listD_zero : listD 0 = [] := by rfl

@[simp] theorem listD_one : listD 1 = [1] := by rfl

theorem listD_succ_succ (k : ℕ) :
    listD (k + 2) = join [listD (k + 1), listD (k + 1), [0]] := by rfl

/-- Recursive `join` formula `D_{k+1} = join [D_k, D_k, [0]]` for `1 ≤ k`. -/
theorem listD_add_one_eq_join {k : ℕ} (hk : 1 ≤ k) :
    listD (k + 1) = join [listD k, listD k, [0]] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Append-form recurrence `listD (k + 2) = listD (k + 1) ++ listD (k + 1) ++ [0]`. -/
theorem listD_succ_succ_eq_append (k : ℕ) :
    listD (k + 2) = listD (k + 1) ++ listD (k + 1) ++ [0] := by
  rw [listD_succ_succ, join_cons, join_cons, join_cons, join_nil, List.append_nil,
    ← List.append_assoc]

/-- Recursive concatenation formula `D_{k+1} = D_k ++ D_k ++ [0]` for `1 ≤ k`. -/
theorem listD_add_one {k : ℕ} (hk : 1 ≤ k) : listD (k + 1) = listD k ++ listD k ++ [0] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact listD_succ_succ_eq_append m

/-- Concrete evaluation `D_2 = [1, 1, 0]`. -/
theorem listD_two : listD 2 = [1, 1, 0] := by simp [listD_succ_succ]

/-- Concrete evaluation `D_3 = [1, 1, 0, 1, 1, 0, 0]`. -/
theorem listD_three : listD 3 = [1, 1, 0, 1, 1, 0, 0] := by simp [listD_succ_succ]

/-- Concrete evaluation `D_4 = [1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0]`. -/
theorem listD_four : listD 4 = [1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0] := by
  simp [listD_succ_succ]

/-- The length of `listD k` is `2 ^ k - 1`. -/
@[simp]
theorem length_listD (k : ℕ) : (listD k).length = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      rw [listD_succ_succ_eq_append, List.length_append, List.length_append,
        List.length_singleton, ih]
      have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hstep : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      omega

/-- The length of `listD k` equals `mersenne k`. -/
theorem length_listD_eq_mersenne (k : ℕ) : (listD k).length = mersenne k := by
  have h := succ_mersenne k; rw [length_listD]; omega

/-- Every entry of `listD k` is either `0` or `1`. -/
theorem mem_listD_zero_or_one {k x : ℕ} (hx : x ∈ listD k) : x = 0 ∨ x = 1 := by
  induction k with
  | zero => cases hx
  | succ k ih =>
    cases k with
    | zero =>
      change x ∈ listD 1 at hx
      simp only [listD_one, List.mem_singleton] at hx
      exact Or.inr hx
    | succ m =>
      rw [listD_succ_succ_eq_append, List.mem_append, List.mem_append, List.mem_singleton] at hx
      rcases hx with (h1 | h2) | rfl
      · exact ih h1
      · exact ih h2
      · exact Or.inl rfl

/-- Every entry of `listD k` is at most `1`. -/
theorem le_one_of_mem_listD {k x : ℕ} (hx : x ∈ listD k) : x ≤ 1 := by
  rcases mem_listD_zero_or_one hx with rfl | rfl <;> omega

/-- Prefix stability of `listD`: whenever `1 ≤ k ≤ m`, `listD k` is a prefix of `listD m`. -/
theorem listD_isPrefix {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) : listD k <+: listD m := by
  induction hkm with
  | refl => exact List.prefix_refl _
  | @step b hkb ih =>
    refine ih.trans ?_
    rw [listD_add_one (le_trans hk hkb), List.append_assoc]
    exact List.prefix_append _ _

/-- For `1 ≤ k`, the sum of all entries in `listD k` is `2 ^ (k - 1)`. -/
theorem listSum_listD {k : ℕ} (hk : 1 ≤ k) : listSum (listD k) = 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 1 ≤ m + 1 := by omega
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, listD_add_one hm, listSum_append, listSum_append,
      listSum_singleton, ih hm]
    simp only [Nat.add_sub_cancel]; ring

/-- Entrywise affine relation `listA k = (listD k).map (fun d ↦ 4 * d + 1)`. -/
theorem listA_eq_map_listD (k : ℕ) : listA k = (listD k).map (fun d ↦ 4 * d + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [listA_succ_succ, listD_succ_succ_eq_append, List.map_append, List.map_append,
        List.map_singleton, ← ih]

/-! ### Limit difference sequence `seqD` and relation to `seqA` and `partialSumS` -/

/-- The 1-indexed limit sequence `d_n` of the lists `D_k`, with `d_0 = 0`. -/
def seqD (n : ℕ) : ℕ :=
  if hn : 1 ≤ n then
    (listD n)[n - 1]'(by rw [length_listD]; exact sub_one_lt_two_pow_sub_one_of_pos hn)
  else 0

theorem seqD_def (n : ℕ) :
    seqD n =
      if hn : 1 ≤ n then
        (listD n)[n - 1]'(by rw [length_listD]; exact sub_one_lt_two_pow_sub_one_of_pos hn)
      else 0 := by rfl

@[simp] theorem seqD_zero : seqD 0 = 0 := by rfl

/-- For every `k` and `1 ≤ n ≤ (listD k).length`, the `(n - 1)`-th 0-indexed entry of `listD k`
equals `seqD n`. -/
theorem getElem_listD_eq_seqD {k n : ℕ} (hn : 1 ≤ n) (hnk : n ≤ (listD k).length) :
    (listD k)[n - 1]'(by omega) = seqD n := by
  have hk : 1 ≤ k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [listD_zero, List.length_nil] at hnk; omega
    · omega
  simp only [seqD, hn, ↓reduceDIte]
  rcases le_total k n with hkn | hnk'
  · exact (listD_isPrefix hk hkn).getElem (by omega)
  · exact ((listD_isPrefix hn hnk').getElem (by
      rw [length_listD]; exact sub_one_lt_two_pow_sub_one_of_pos hn)).symm

/-- 1-indexed list projection `listProj n (listD k)` agrees with `seqD n` when
`1 ≤ n ≤ (listD k).length`. -/
theorem listProj_listD_eq_seqD {k n : ℕ} (hn : 1 ≤ n) (hnk : n ≤ (listD k).length) :
    listProj n (listD k) = seqD n := by
  rw [listProj_eq_getElem hn hnk, getElem_listD_eq_seqD hn hnk]

@[simp] theorem seqD_one : seqD 1 = 1 := by rfl

/-- Every term of `seqD` (including `seqD 0 = 0`) is either `0` or `1`. -/
theorem seqD_eq_zero_or_one (n : ℕ) : seqD n = 0 ∨ seqD n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Or.inl rfl
  · refine mem_listD_zero_or_one (k := n) ?_
    have hn1 : 1 ≤ n := by omega
    simp only [seqD, hn1, ↓reduceDIte]
    exact List.getElem_mem _

/-- Upper bound `seqD n ≤ 1` for every `n : ℕ`. -/
theorem seqD_le_one (n : ℕ) : seqD n ≤ 1 := by
  rcases seqD_eq_zero_or_one n with h | h <;> omega

/-- Periodicity of `seqD` across the duplicated blocks of `listD (k + 1)`. -/
theorem seqD_two_pow_sub_one_add {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ k - 1) :
    seqD (2 ^ k - 1 + i) = seqD i := by
  have hlenk : (listD k).length = 2 ^ k - 1 := length_listD k
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hlen1 : 2 ^ k - 1 + i ≤ (listD (k + 1)).length := by rw [length_listD]; omega
  rw [← getElem_listD_eq_seqD (by omega) hlen1,
    ← getElem_listD_eq_seqD (k := k) hi1 (by rw [hlenk]; exact hi2)]
  have happ : listD (k + 1) = listD k ++ (listD k ++ [0]) := by
    rw [listD_add_one hk, List.append_assoc]
  rw [getElem_eq_of_eq happ (by omega) (by rw [← happ]; omega),
    List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
  congr 1; omega

/-- The final entry of `listD (k + 1)` (at index `2 ^ (k + 1) - 1`, for `1 ≤ k`) is `0`. -/
theorem seqD_two_pow_succ_sub_one {k : ℕ} (hk : 1 ≤ k) : seqD (2 ^ (k + 1) - 1) = 0 := by
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [← getElem_listD_eq_seqD (k := k + 1) (by omega) (by rw [length_listD])]
  have happ : listD (k + 1) = (listD k ++ listD k) ++ [0] := listD_add_one hk
  rw [getElem_eq_of_eq happ (by rw [length_listD]; omega) (by rw [← happ, length_listD]; omega),
    List.getElem_append_right (by rw [List.length_append, length_listD]; omega)]
  simp

/-- At every power of two `2 ^ k`, `seqD (2 ^ k) = 1`. -/
@[simp]
theorem seqD_two_pow (k : ℕ) : seqD (2 ^ k) = 1 := by
  cases k with
  | zero => exact seqD_one
  | succ m =>
    have hpow : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
    rw [show 2 ^ (m + 1) = 2 ^ (m + 1) - 1 + 1 by omega,
      seqD_two_pow_sub_one_add (by omega) (by omega) (by omega), seqD_one]

@[simp] theorem seqD_two : seqD 2 = 1 := seqD_two_pow 1

@[simp] theorem seqD_three : seqD 3 = 0 := seqD_two_pow_succ_sub_one (k := 1) (by omega)

/-- For every positive integer `n`, `seqA n = 4 * seqD n + 1`. -/
theorem seqA_eq_four_mul_seqD_add_one {n : ℕ} (hn : 1 ≤ n) : seqA n = 4 * seqD n + 1 := by
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have hnA : n ≤ (listA n).length := by rw [length_listA]; omega
  have hnD : n ≤ (listD n).length := by rw [length_listD]; omega
  rw [← getElem_listA_eq_seqA hn hnA, ← getElem_listD_eq_seqD hn hnD]
  have hmap : listA n = (listD n).map (fun d ↦ 4 * d + 1) := listA_eq_map_listD n
  rw [getElem_eq_of_eq hmap (by omega) (by rw [← hmap]; omega), List.getElem_map]

/-- Partial-sum relation `s_n = 4 * (∑_{i=1}^n d_i) + n` for every `n : ℕ`. -/
theorem partialSumS_eq_four_mul_sum_seqD_add_self (n : ℕ) :
    partialSumS n = 4 * (∑ i ∈ Finset.Icc 1 n, seqD i) + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [partialSumS_succ, ih, seqA_eq_four_mul_seqD_add_one (by omega),
      Finset.sum_Icc_succ_top (by omega)]
    ring

/-! ### The Conolly–Fox sequence `conollyFox`, meta-Fibonacci recurrence, and Theorem `StoC` -/

/-- The Conolly–Fox sequence `c(n) = ∑_{i=1}^n d_i`, with `c(0) = 0`, `c(1) = 1`, `c(2) = 2`. -/
def conollyFox (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, seqD i

theorem conollyFox_def (n : ℕ) : conollyFox n = ∑ i ∈ Finset.Icc 1 n, seqD i := by rfl

@[simp] theorem conollyFox_zero : conollyFox 0 = 0 := by rfl

theorem conollyFox_succ (n : ℕ) : conollyFox (n + 1) = conollyFox n + seqD (n + 1) := by
  rw [conollyFox, conollyFox, Finset.sum_Icc_succ_top (by omega)]

@[simp] theorem conollyFox_one : conollyFox 1 = 1 := by
  rw [conollyFox_succ, conollyFox_zero, zero_add, seqD_one]

@[simp] theorem conollyFox_two : conollyFox 2 = 2 := by
  rw [conollyFox_succ, conollyFox_one, seqD_two]

@[simp] theorem conollyFox_three : conollyFox 3 = 2 := by
  rw [conollyFox_succ, conollyFox_two, seqD_three]

/-- `seqD` is the first-difference sequence of `conollyFox`: `c(n + 1) - c(n) = d_{n + 1}`. -/
@[simp]
theorem conollyFox_succ_sub_conollyFox (n : ℕ) :
    conollyFox (n + 1) - conollyFox n = seqD (n + 1) := by
  rw [conollyFox_succ, Nat.add_sub_cancel_left]

/-- First-difference identity `c(n) - c(n - 1) = d_n` for all `n : ℕ`. -/
theorem conollyFox_sub_conollyFox_pred (n : ℕ) : conollyFox n - conollyFox (n - 1) = seqD n := by
  cases n with
  | zero => simp
  | succ m => exact conollyFox_succ_sub_conollyFox m

/-- Slow-growth step bound `conollyFox (n + 1) ≤ conollyFox n + 1`. -/
theorem conollyFox_succ_le (n : ℕ) : conollyFox (n + 1) ≤ conollyFox n + 1 := by
  rw [conollyFox_succ]; have hd := seqD_le_one (n + 1); omega

/-- Monotonicity of `conollyFox`. -/
theorem conollyFox_mono : Monotone conollyFox :=
  monotone_nat_of_le_succ fun n ↦ by rw [conollyFox_succ]; omega

/-- Positivity `1 ≤ conollyFox n` for every `1 ≤ n`. -/
theorem one_le_conollyFox {n : ℕ} (hn : 1 ≤ n) : 1 ≤ conollyFox n := by
  simpa only [conollyFox_one] using conollyFox_mono hn

/-- Upper bound `conollyFox n ≤ n` for every `n : ℕ`. -/
theorem conollyFox_le_self (n : ℕ) : conollyFox n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => have hstep := conollyFox_succ_le n; omega

/-- Strict upper bound `conollyFox n < n` for every `3 ≤ n`. -/
theorem conollyFox_lt_self {n : ℕ} (hn : 3 ≤ n) : conollyFox n < n := by
  refine Nat.le_induction (by simp) (fun k _ ih ↦ ?_) n hn
  have hstep := conollyFox_succ_le k; omega

/-- Exact characterization `conollyFox n = n ↔ n ≤ 2`. -/
theorem conollyFox_eq_self_iff {n : ℕ} : conollyFox n = n ↔ n ≤ 2 := by
  refine ⟨fun heq ↦ ?_, fun hle ↦ by interval_cases n <;> simp⟩
  by_contra hgt; have := conollyFox_lt_self (n := n) (by omega); omega

/-- Exact characterization `conollyFox n < n ↔ 3 ≤ n`. -/
theorem conollyFox_lt_self_iff {n : ℕ} : conollyFox n < n ↔ 3 ≤ n := by
  refine ⟨fun hlt ↦ ?_, conollyFox_lt_self⟩
  by_contra hle; have := conollyFox_eq_self_iff (n := n).mpr (by omega); omega

/-- Dyadic shift identity `c((2 ^ k - 1) + m) = c(2 ^ k - 1) + c(m)` for `1 ≤ k` and
`m ≤ 2 ^ k - 1`. -/
theorem conollyFox_two_pow_sub_one_add {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ 2 ^ k - 1) :
    conollyFox (2 ^ k - 1 + m) = conollyFox (2 ^ k - 1) + conollyFox m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, conollyFox_succ, ih (by omega),
      show 2 ^ k - 1 + m + 1 = 2 ^ k - 1 + (m + 1) by omega,
      seqD_two_pow_sub_one_add hk (by omega) hm, conollyFox_succ]
    ring

/-- At Mersenne indices `2 ^ k - 1` (`1 ≤ k`), `conollyFox (2 ^ k - 1) = 2 ^ (k - 1)`. -/
@[simp]
theorem conollyFox_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    conollyFox (2 ^ k - 1) = 2 ^ (k - 1) := by
  refine Nat.le_induction (by simp) (fun m hm ih ↦ ?_) k hk
  have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  rw [show 2 ^ (m + 1) - 1 = (2 ^ m - 1 + (2 ^ m - 1)) + 1 by omega, conollyFox_succ,
    conollyFox_two_pow_sub_one_add hm (le_refl _), ih,
    show (2 ^ m - 1 + (2 ^ m - 1)) + 1 = 2 ^ (m + 1) - 1 by omega,
    seqD_two_pow_succ_sub_one hm, add_zero]
  have hpow3 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    ring
  change 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m; omega

/-- For `1 ≤ k`, `conollyFox (2 ^ k - 1)` coincides with `listSum (listD k)`. -/
theorem conollyFox_two_pow_sub_one_eq_listSum_listD {k : ℕ} (hk : 1 ≤ k) :
    conollyFox (2 ^ k - 1) = listSum (listD k) := by
  rw [conollyFox_two_pow_sub_one hk, listSum_listD hk]

/-- Explicit dyadic block formula `c((2 ^ k - 1) + m) = 2 ^ (k - 1) + c(m)` for `1 ≤ k` and
`m ≤ 2 ^ k - 1`. -/
theorem conollyFox_two_pow_sub_one_add_eq {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ 2 ^ k - 1) :
    conollyFox (2 ^ k - 1 + m) = 2 ^ (k - 1) + conollyFox m := by
  rw [conollyFox_two_pow_sub_one_add hk hm, conollyFox_two_pow_sub_one hk]

/-- At powers of two `2 ^ k` (`1 ≤ k`), `conollyFox (2 ^ k) = 2 ^ (k - 1) + 1`. -/
theorem conollyFox_two_pow {k : ℕ} (hk : 1 ≤ k) : conollyFox (2 ^ k) = 2 ^ (k - 1) + 1 := by
  have hpow : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  rw [show 2 ^ k = 2 ^ k - 1 + 1 by omega, conollyFox_two_pow_sub_one_add_eq hk (by omega),
    conollyFox_one]

/-- Plateau evaluation `conollyFox (2 ^ k - 2) = 2 ^ (k - 1)` for `2 ≤ k`. -/
theorem conollyFox_two_pow_sub_two {k : ℕ} (hk : 2 ≤ k) :
    conollyFox (2 ^ k - 2) = 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpow1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  have hpow2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
  rw [show 2 ^ (j + 2) - 2 = 2 ^ (j + 1) - 1 + (2 ^ (j + 1) - 1) by omega,
    conollyFox_two_pow_sub_one_add_eq (by omega) (le_refl _),
    conollyFox_two_pow_sub_one (by omega)]
  change 2 ^ j + 2 ^ j = 2 ^ (j + 1); ring

/-- Plateau evaluation `conollyFox (2 ^ k - 3) = 2 ^ (k - 1)` for `3 ≤ k`. -/
theorem conollyFox_two_pow_sub_three {k : ℕ} (hk : 3 ≤ k) :
    conollyFox (2 ^ k - 3) = 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpow1 : 2 ≤ 2 ^ (j + 2) := Nat.le_self_pow (by omega) 2
  have hpow2 : 2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by ring
  rw [show 2 ^ (j + 3) - 3 = 2 ^ (j + 2) - 1 + (2 ^ (j + 2) - 2) by omega,
    conollyFox_two_pow_sub_one_add_eq (by omega) (by omega),
    conollyFox_two_pow_sub_two (by omega)]
  change 2 ^ (j + 1) + 2 ^ (j + 1) = 2 ^ (j + 2); ring

private lemma succ_sub_conollyFox_le {a b : ℕ} (hab : a ≤ b) :
    a + 1 - conollyFox a ≤ b + 1 - conollyFox b := by
  refine monotone_nat_of_le_succ (f := fun j : ℕ ↦ j + 1 - conollyFox j) (fun j ↦ ?_) hab
  have hle := conollyFox_le_self j; have hstep := conollyFox_succ_le j; omega

/-- The Conolly–Fox sequence satisfies the nested meta-Fibonacci recurrence
`c(n) = c(n - c(n - 1)) + c(n - 1 - c(n - 2))` for all `2 ≤ n` (with `c(0) = 0`). -/
theorem conollyFox_recurrence_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    conollyFox n =
      conollyFox (n - conollyFox (n - 1)) + conollyFox (n - 1 - conollyFox (n - 2)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · interval_cases n <;> simp
    · have hk2 : 2 ≤ Nat.log 2 (n + 1) := Nat.le_log_of_pow_le (by omega) (by omega)
      have hlow : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
      have hhigh : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) (n + 1)
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hk2
      rw [hj] at hlow hhigh
      have hpow_j2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      have hpow_j1 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      have hpow_j3 : 2 ^ (j + 2 + 1) = 2 * 2 ^ (j + 2) := by ring
      set m := n - (2 ^ (j + 2) - 1)
      have hn_eq : n = 2 ^ (j + 2) - 1 + m := by omega
      have hm_le : m ≤ 2 ^ (j + 2) - 1 := by omega
      rcases eq_or_ne m 0 with hm0 | hm0
      · have hn_pow : n = 2 ^ (j + 2) - 1 := by omega
        have hj1 : 1 ≤ j := by rcases eq_or_ne j 0 with rfl | hj0 <;> omega
        have hc_n : conollyFox n = 2 ^ (j + 1) := by
          rw [hn_pow, conollyFox_two_pow_sub_one (by omega)]; rfl
        have hc_n1 : conollyFox (n - 1) = 2 ^ (j + 1) := by
          rw [show n - 1 = 2 ^ (j + 2) - 2 by omega, conollyFox_two_pow_sub_two (by omega)]; rfl
        have hc_n2 : conollyFox (n - 2) = 2 ^ (j + 1) := by
          rw [show n - 2 = 2 ^ (j + 2) - 3 by omega, conollyFox_two_pow_sub_three (by omega)]; rfl
        rw [hc_n, hc_n1, hc_n2, show n - 2 ^ (j + 1) = 2 ^ (j + 1) - 1 by omega,
          show n - 1 - 2 ^ (j + 1) = 2 ^ (j + 1) - 2 by omega,
          conollyFox_two_pow_sub_one (by omega), conollyFox_two_pow_sub_two (by omega)]
        change 2 ^ (j + 1) = 2 ^ j + 2 ^ j; omega
      · rcases eq_or_ne m 1 with hm1 | hm1
        · have hc_n : conollyFox n = 2 ^ (j + 1) + 1 := by
            rw [show n = 2 ^ (j + 2) by omega, conollyFox_two_pow (by omega)]; rfl
          have hc_n1 : conollyFox (n - 1) = 2 ^ (j + 1) := by
            rw [show n - 1 = 2 ^ (j + 2) - 1 by omega, conollyFox_two_pow_sub_one (by omega)]; rfl
          have hc_n2 : conollyFox (n - 2) = 2 ^ (j + 1) := by
            rw [show n - 2 = 2 ^ (j + 2) - 2 by omega, conollyFox_two_pow_sub_two (by omega)]; rfl
          rw [hc_n, hc_n1, hc_n2, show n - 2 ^ (j + 1) = 2 ^ (j + 1) by omega,
            show n - 1 - 2 ^ (j + 1) = 2 ^ (j + 1) - 1 by omega,
            conollyFox_two_pow (by omega), conollyFox_two_pow_sub_one (by omega)]
          change 2 ^ (j + 1) + 1 = 2 ^ j + 1 + 2 ^ j; omega
        · have hm2 : 2 ≤ m := by omega
          have hc_n : conollyFox n = 2 ^ (j + 1) + conollyFox m := by
            rw [hn_eq, conollyFox_two_pow_sub_one_add_eq (by omega) hm_le]; rfl
          have hc_n1 : conollyFox (n - 1) = 2 ^ (j + 1) + conollyFox (m - 1) := by
            rw [show n - 1 = 2 ^ (j + 2) - 1 + (m - 1) by omega,
              conollyFox_two_pow_sub_one_add_eq (by omega) (by omega)]; rfl
          have hc_n2 : conollyFox (n - 2) = 2 ^ (j + 1) + conollyFox (m - 2) := by
            rw [show n - 2 = 2 ^ (j + 2) - 1 + (m - 2) by omega,
              conollyFox_two_pow_sub_one_add_eq (by omega) (by omega)]; rfl
          have hcm1_le := conollyFox_le_self (m - 1)
          have hcm2_le := conollyFox_le_self (m - 2)
          have htop : (2 ^ (j + 2) - 2) + 1 - conollyFox (2 ^ (j + 2) - 2) = 2 ^ (j + 1) - 1 := by
            rw [conollyFox_two_pow_sub_two (by omega)]
            change 2 ^ (j + 2) - 2 + 1 - 2 ^ (j + 1) = 2 ^ (j + 1) - 1; omega
          have hr1_le : m - conollyFox (m - 1) ≤ 2 ^ (j + 1) - 1 := by
            have hmono := succ_sub_conollyFox_le (a := m - 1) (b := 2 ^ (j + 2) - 2) (by omega)
            rw [show m - 1 + 1 = m by omega, htop] at hmono; exact hmono
          have hr2_le : m - 1 - conollyFox (m - 2) ≤ 2 ^ (j + 1) - 1 := by
            have hmono := succ_sub_conollyFox_le (a := m - 2) (b := 2 ^ (j + 2) - 2) (by omega)
            rw [show m - 2 + 1 = m - 1 by omega, htop] at hmono; exact hmono
          rw [hc_n,
            show n - conollyFox (n - 1) = 2 ^ (j + 1) - 1 + (m - conollyFox (m - 1)) by
              rw [hc_n1]; omega,
            show n - 1 - conollyFox (n - 2) = 2 ^ (j + 1) - 1 + (m - 1 - conollyFox (m - 2)) by
              rw [hc_n2]; omega,
            conollyFox_two_pow_sub_one_add_eq (by omega) hr1_le,
            conollyFox_two_pow_sub_one_add_eq (by omega) hr2_le]
          have ihm := ih m (by omega) hm2
          change 2 ^ (j + 1) + conollyFox m = 2 ^ j + conollyFox (m - conollyFox (m - 1)) +
            (2 ^ j + conollyFox (m - 1 - conollyFox (m - 2))); omega

/-- Unconditional nested meta-Fibonacci recurrence for the Conolly–Fox sequence:
for all `3 ≤ n`, `c(n) = c(n - c(n - 1)) + c(n - 1 - c(n - 2))`. -/
theorem conollyFox_recurrence {n : ℕ} (hn : 3 ≤ n) :
    conollyFox n =
      conollyFox (n - conollyFox (n - 1)) + conollyFox (n - 1 - conollyFox (n - 2)) :=
  conollyFox_recurrence_of_two_le (by omega)

/-- For `3 ≤ n`, the first recursive index `n - c(n - 1)` is at least `1`. -/
theorem one_le_sub_conollyFox_pred {n : ℕ} (hn : 3 ≤ n) : 1 ≤ n - conollyFox (n - 1) := by
  have hle := conollyFox_le_self (n - 1); omega

/-- For `2 ≤ n`, the first recursive index `n - c(n - 1)` is strictly less than `n`. -/
theorem sub_conollyFox_pred_lt {n : ℕ} (hn : 2 ≤ n) : n - conollyFox (n - 1) < n := by
  have hpos := one_le_conollyFox (n := n - 1) (by omega); omega

/-- For `3 ≤ n`, the second recursive index `n - 1 - c(n - 2)` is at least `1`. -/
theorem one_le_pred_sub_conollyFox_sub_two {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ n - 1 - conollyFox (n - 2) := by
  rcases eq_or_ne n 3 with rfl | hn3
  · simp
  · rcases eq_or_ne n 4 with rfl | hn4
    · simp
    · have hlt := conollyFox_lt_self (n := n - 2) (by omega); omega

/-- For `3 ≤ n`, the second recursive index `n - 1 - c(n - 2)` is strictly less than `n`. -/
theorem pred_sub_conollyFox_sub_two_lt {n : ℕ} (hn : 3 ≤ n) :
    n - 1 - conollyFox (n - 2) < n := by omega

/-- Uniqueness of the Conolly–Fox sequence: any function `f : ℕ → ℕ` satisfying `f 1 = 1`,
`f 2 = 2`, and `f n = f (n - f (n - 1)) + f (n - 1 - f (n - 2))` for `3 ≤ n` agrees with
`conollyFox` on all positive integers (regardless of `f 0`). -/
theorem eq_conollyFox_of_recurrence {f : ℕ → ℕ} (hf1 : f 1 = 1) (hf2 : f 2 = 2)
    (hrec : ∀ {n : ℕ}, 3 ≤ n → f n = f (n - f (n - 1)) + f (n - 1 - f (n - 2)))
    {n : ℕ} (hn : 1 ≤ n) : f n = conollyFox n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [hf1, conollyFox_one]
    · rcases eq_or_ne n 2 with rfl | hn2
      · rw [hf2, conollyFox_two]
      · have hn3 : 3 ≤ n := by omega
        rw [hrec hn3, ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega),
          ih (n - conollyFox (n - 1)) (sub_conollyFox_pred_lt (by omega))
            (one_le_sub_conollyFox_pred hn3),
          ih (n - 1 - conollyFox (n - 2)) (pred_sub_conollyFox_sub_two_lt hn3)
            (one_le_pred_sub_conollyFox_sub_two hn3),
          ← conollyFox_recurrence hn3]

/-- Equivalence characterizing `conollyFox` on positive integers by its initial conditions and
nested recurrence. -/
theorem forall_eq_conollyFox_iff {f : ℕ → ℕ} :
    (∀ {n : ℕ}, 1 ≤ n → f n = conollyFox n) ↔
      f 1 = 1 ∧ f 2 = 2 ∧
        ∀ {n : ℕ}, 3 ≤ n → f n = f (n - f (n - 1)) + f (n - 1 - f (n - 2)) := by
  refine ⟨fun hf ↦ ⟨by rw [hf (by omega), conollyFox_one],
    by rw [hf (by omega), conollyFox_two], fun {n} hn ↦ ?_⟩, ?_⟩
  · rw [hf (by omega), hf (show 1 ≤ n - 1 by omega), hf (show 1 ≤ n - 2 by omega),
      hf (one_le_sub_conollyFox_pred hn), hf (one_le_pred_sub_conollyFox_sub_two hn)]
    exact conollyFox_recurrence hn
  · rintro ⟨hf1, hf2, hrec⟩ n hn
    exact eq_conollyFox_of_recurrence hf1 hf2 hrec hn

/-- For every positive integer `n`, the pebbling partial sum `partialSumS n` and the Conolly–Fox
sequence `conollyFox n` satisfy `s_n = 4 c_n + n`. -/
theorem partialSumS_eq_four_mul_conollyFox_add_self {n : ℕ} (hn : 1 ≤ n) :
    partialSumS n = 4 * conollyFox n + n := by
  refine Nat.le_induction (by simp) (fun m _ ih ↦ ?_) n hn
  rw [partialSumS_succ, ih, conollyFox_succ, seqA_eq_four_mul_seqD_add_one (by omega)]; ring

/-- Unconditional identity `s_n = 4 c_n + n` valid for all `n : ℕ` (including `n = 0`). -/
theorem partialSumS_eq_four_mul_conollyFox_add_self_all (n : ℕ) :
    partialSumS n = 4 * conollyFox n + n :=
  partialSumS_eq_four_mul_sum_seqD_add_self n

/-- Explicit recovery `conollyFox n = (partialSumS n - n) / 4` for all `n : ℕ`. -/
theorem conollyFox_eq_partialSumS_sub_div_four (n : ℕ) :
    conollyFox n = (partialSumS n - n) / 4 := by
  have h := partialSumS_eq_four_mul_conollyFox_add_self_all n; omega

/-- Congruence `partialSumS n ≡ n [MOD 4]` for all `n : ℕ`. -/
theorem four_dvd_partialSumS_sub_self (n : ℕ) : 4 ∣ partialSumS n - n :=
  ⟨conollyFox n, by have h := partialSumS_eq_four_mul_conollyFox_add_self_all n; omega⟩

/-- Verification of the first 15 values of `seqD` (`n = 1, …, 15`). -/
theorem map_seqD_Icc_one_fifteen :
    (List.range' 1 15).map seqD = [1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0] := by
  rw [← listD_four]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_range', one_mul]
  have hbound : 1 + i ≤ (listD 4).length := by rw [length_listD] at hi₂ ⊢; omega
  rw [← getElem_listD_eq_seqD (k := 4) (n := 1 + i) (by omega) hbound]
  congr 1; omega

/-- Verification of the first 15 values of `conollyFox` (`n = 1, …, 15`). -/
theorem map_conollyFox_Icc_one_fifteen :
    (List.range' 1 15).map conollyFox = [1, 2, 2, 3, 4, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8] := by
  have hs := @conollyFox_two_pow_sub_one_add_eq
  have h4 : conollyFox 4 = 3 := conollyFox_two_pow (k := 2) (by omega)
  have h5 : conollyFox 5 = 4 := by simpa using hs (k := 2) (m := 2) (by omega) (by omega)
  have h6 : conollyFox 6 = 4 := conollyFox_two_pow_sub_two (k := 3) (by omega)
  have h7 : conollyFox 7 = 4 := conollyFox_two_pow_sub_one (k := 3) (by omega)
  have h8 : conollyFox 8 = 5 := conollyFox_two_pow (k := 3) (by omega)
  have h9 : conollyFox 9 = 6 := by simpa using hs (k := 3) (m := 2) (by omega) (by omega)
  have h10 : conollyFox 10 = 6 := by simpa using hs (k := 3) (m := 3) (by omega) (by omega)
  have h11 : conollyFox 11 = 7 := by
    rw [show (11 : ℕ) = 2 ^ 3 - 1 + 4 by omega, hs (by omega) (by omega), h4]; omega
  have h12 : conollyFox 12 = 8 := by
    rw [show (12 : ℕ) = 2 ^ 3 - 1 + 5 by omega, hs (by omega) (by omega), h5]; omega
  have h13 : conollyFox 13 = 8 := conollyFox_two_pow_sub_three (k := 4) (by omega)
  have h14 : conollyFox 14 = 8 := conollyFox_two_pow_sub_two (k := 4) (by omega)
  have h15 : conollyFox 15 = 8 := conollyFox_two_pow_sub_one (k := 4) (by omega)
  change [conollyFox 1, conollyFox 2, conollyFox 3, conollyFox 4, conollyFox 5, conollyFox 6,
    conollyFox 7, conollyFox 8, conollyFox 9, conollyFox 10, conollyFox 11, conollyFox 12,
    conollyFox 13, conollyFox 14, conollyFox 15] = _
  rw [conollyFox_one, conollyFox_two, conollyFox_three,
    h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

end Papers.arxiv_2109_07328
