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
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2109_07328.Sequences

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Greedy Mersenne (`M`-) Expansions

This module formalizes the greedy `M`-expansion (Mersenne representation) of nonnegative integers
from Section 2 of Lewis and Salinas (`arXiv:2109.07328v1`):

$$n = \varepsilon_1 M_1 + \cdots + \varepsilon_\ell M_\ell, \qquad M_i = 2^i - 1,$$

where each digit satisfies $\varepsilon_i \in \{0, 1, 2\}$, there are no trailing zeros, and any
digit equal to $2$ is preceded exclusively by $0$s. We define the parametric weighted sum
`sumWeighted`, the `M`-evaluation `evalM`, the maximal Mersenne index `mMaxIndex`, the greedy
digit list `mDigits` ($\langle n \rangle_M$), and the admissibility predicate `IsValidMDigits`,
and prove existence, evaluation, and uniqueness of the `M`-expansion.

## Main declarations

* `Papers.arxiv_2109_07328.sumWeighted`: generic weighted sum of a digit list.
* `Papers.arxiv_2109_07328.evalM`: Mersenne weighted evaluation `∑ ε_i M_i`.
* `Papers.arxiv_2109_07328.mMaxIndex`: largest Mersenne index `max {i : M_i ≤ n}`.
* `Papers.arxiv_2109_07328.mDigits`: greedy `M`-expansion digit list `⟨n⟩_M`.
* `Papers.arxiv_2109_07328.IsValidMDigits`: admissibility predicate for `M`-digit lists.
* `Papers.arxiv_2109_07328.mDigits_unique`: uniqueness of admissible `M`-expansions.

## Source correspondence

* §2 (``, Eq. ``, `Paper.tex`, lines 316–334):
  `evalM`, `mMaxIndex`, `mDigits`, `IsValidMDigits`, `isValidMDigits_mDigits`, `evalM_mDigits`,
  `mDigits_unique`, `mDigits_of_lt_two_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07328

/-! ### Parametric weighted digit evaluation -/

/-- Weighted digit sum `∑_{i < |ε|} ε_i f(i)`. -/
def sumWeighted (f : ℕ → ℕ) (ε : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range ε.length, ε.getD i 0 * f i

theorem sumWeighted_def (f : ℕ → ℕ) (ε : List ℕ) :
    sumWeighted f ε = ∑ i ∈ Finset.range ε.length, ε.getD i 0 * f i := by rfl

@[simp]
theorem sumWeighted_nil (f : ℕ → ℕ) : sumWeighted f [] = 0 := by
  simp [sumWeighted]

@[simp]
theorem sumWeighted_append_singleton (f : ℕ → ℕ) (ε : List ℕ) (d : ℕ) :
    sumWeighted f (ε ++ [d]) = sumWeighted f ε + d * f ε.length := by
  rw [sumWeighted, sumWeighted, List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i < ε.length := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt, ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
    simp

@[simp]
theorem sumWeighted_replicate_zero (f : ℕ → ℕ) (m : ℕ) :
    sumWeighted f (List.replicate m 0) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', sumWeighted_append_singleton, ih, zero_mul, add_zero]

@[simp]
theorem sumWeighted_padRight (f : ℕ → ℕ) (h : ℕ) (ε : List ℕ) :
    sumWeighted f (padRight h ε) = sumWeighted f ε := by
  rcases le_or_gt h ε.length with hh | hh
  · have heq : padRight h ε = ε := by
      rw [padRight_def, Nat.sub_eq_zero_of_le hh, List.replicate_zero, List.append_nil]
    rw [heq]
  · have hsplit : h = ε.length + (h - ε.length) := by omega
    have hleft :
        ∑ i ∈ Finset.range ε.length, (padRight h ε).getD i 0 * f i = sumWeighted f ε := by
      rw [sumWeighted]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [getD_padRight]
    have hright :
        ∑ x ∈ Finset.range (h - ε.length),
          (padRight h ε).getD (ε.length + x) 0 * f (ε.length + x) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [getD_padRight, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
        Option.getD_none, zero_mul]
    rw [sumWeighted, length_padRight_of_le hh.le]
    conv_lhs => rw [hsplit, Finset.sum_range_add]
    rw [← hsplit, hleft, hright, add_zero]

/-- Constant-`1` weight sum equals `listSum`. -/
theorem sumWeighted_one_eq_listSum (ε : List ℕ) :
    sumWeighted (fun _ ↦ 1) ε = listSum ε := by
  simp [sumWeighted, listSum_eq_sum_range]

/-- Updating entry `idx` of `u` changes `sumWeighted f` by `(v - u[idx]) * f idx`. -/
theorem sumWeighted_set (f : ℕ → ℕ) (u : List ℕ) {idx : ℕ} (hidx : idx < u.length) (v : ℕ) :
    sumWeighted f (u.set idx v) + u[idx] * f idx = sumWeighted f u + v * f idx := by
  have hmem : idx ∈ Finset.range u.length := Finset.mem_range.mpr hidx
  rw [sumWeighted, sumWeighted, List.length_set, ← Finset.add_sum_erase _ _ hmem,
    ← Finset.add_sum_erase _ _ hmem]
  have herase :
      ∑ x ∈ (Finset.range u.length).erase idx, (u.set idx v).getD x 0 * f x =
        ∑ x ∈ (Finset.range u.length).erase idx, u.getD x 0 * f x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hne : x ≠ idx := (Finset.mem_erase.mp hx).1
    have hxlt : x < u.length := Finset.mem_range.mp (Finset.mem_erase.mp hx).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_set]; exact hxlt),
      List.getElem_set_ne hne.symm, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxlt, Option.getD_some]
  have hget_set : (u.set idx v).getD idx 0 = v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_set]; exact hidx),
      List.getElem_set_self, Option.getD_some]
  have hget_u : u.getD idx 0 = u[idx] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  rw [herase, hget_set, hget_u]
  ring

/-- `sumWeighted f` distributes over `List.zipWith (· + ·)` of equal-length lists. -/
theorem sumWeighted_zipWith_add (f : ℕ → ℕ) {u w : List ℕ} (hlen : u.length = w.length) :
    sumWeighted f (List.zipWith (· + ·) u w) = sumWeighted f u + sumWeighted f w := by
  have hzw : (List.zipWith (· + ·) u w).length = u.length := by
    rw [List.length_zipWith, hlen, min_self]
  rw [sumWeighted, sumWeighted, sumWeighted, hzw, ← hlen, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_u : i < u.length := Finset.mem_range.mp hi
  have hi_w : i < w.length := hlen ▸ hi_u
  have hi_z : i < (List.zipWith (· + ·) u w).length := hzw ▸ hi_u
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_z, Option.getD_some,
    List.getElem_zipWith, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_u,
    Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_w, Option.getD_some]
  ring

/-! ### Greedy `M`-expansion -/

/-- Evaluation `∑_{i=1}^{|ε|} ε_i M_i` of a digit list `ε` in the Mersenne number system. -/
def evalM (ε : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range ε.length, ε.getD i 0 * mersenne (i + 1)

theorem evalM_def (ε : List ℕ) :
    evalM ε = ∑ i ∈ Finset.range ε.length, ε.getD i 0 * mersenne (i + 1) := by rfl

/-- Expression of `evalM` as `sumWeighted`. -/
theorem evalM_eq_sumWeighted (ε : List ℕ) :
    evalM ε = sumWeighted (fun i ↦ mersenne (i + 1)) ε := by rfl

/-- Equivalent `Fin`-indexed formulation of `evalM`. -/
theorem evalM_eq_sum_fin (ε : List ℕ) :
    evalM ε = ∑ i : Fin ε.length, ε[i] * mersenne ((i : ℕ) + 1) := by
  rw [evalM, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rfl

@[simp]
theorem evalM_nil : evalM [] = 0 := by
  rw [evalM_eq_sumWeighted, sumWeighted_nil]

@[simp]
theorem evalM_append_singleton (ε : List ℕ) (d : ℕ) :
    evalM (ε ++ [d]) = evalM ε + d * mersenne (ε.length + 1) := by
  rw [evalM_eq_sumWeighted, sumWeighted_append_singleton, ← evalM_eq_sumWeighted]

@[simp]
theorem evalM_singleton (d : ℕ) : evalM [d] = d := by
  have hm1 : mersenne 1 = 1 := by rw [mersenne_succ, mersenne_zero]
  simpa [hm1] using evalM_append_singleton [] d

@[simp]
theorem evalM_replicate_zero (m : ℕ) : evalM (List.replicate m 0) = 0 := by
  rw [evalM_eq_sumWeighted, sumWeighted_replicate_zero]

/-- Evaluation of a Mersenne basis vector with `m` leading zeros and last digit `d`. -/
theorem evalM_replicate_zero_append_singleton (m d : ℕ) :
    evalM (List.replicate m 0 ++ [d]) = d * mersenne (m + 1) := by
  rw [evalM_append_singleton, evalM_replicate_zero, List.length_replicate, zero_add]

@[simp]
theorem evalM_padRight (h : ℕ) (ε : List ℕ) : evalM (padRight h ε) = evalM ε := by
  rw [evalM_eq_sumWeighted, sumWeighted_padRight, ← evalM_eq_sumWeighted]

/-- Binary-weighted identity `∑_{i=1}^{|ε|} ε_i 2^i = evalM ε + listSum ε` (`2^i = M_i + 1`). -/
theorem sum_getD_mul_two_pow_succ (ε : List ℕ) :
    ∑ i ∈ Finset.range ε.length, ε.getD i 0 * 2 ^ (i + 1) = evalM ε + listSum ε := by
  rw [evalM, listSum_eq_sum_range, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← succ_mersenne (i + 1)]
  ring

/-- Largest Mersenne index `ℓ = max {i : M_i ≤ n}`, equal to `⌊log₂(n + 1)⌋`. -/
def mMaxIndex (n : ℕ) : ℕ :=
  Nat.log 2 (n + 1)

theorem mMaxIndex_def (n : ℕ) : mMaxIndex n = Nat.log 2 (n + 1) := by rfl

@[simp]
theorem mMaxIndex_zero : mMaxIndex 0 = 0 := by
  rw [mMaxIndex]; simp

/-- Galois equivalence `i ≤ mMaxIndex n ↔ mersenne i ≤ n`. -/
theorem le_mMaxIndex_iff {i n : ℕ} : i ≤ mMaxIndex n ↔ mersenne i ≤ n := by
  rw [mMaxIndex, Nat.le_log_iff_pow_le (by omega) (by omega), ← succ_mersenne i]
  omega

/-- Lower bound `mersenne (mMaxIndex n) ≤ n`. -/
theorem mersenne_mMaxIndex_le (n : ℕ) : mersenne (mMaxIndex n) ≤ n :=
  le_mMaxIndex_iff.mp le_rfl

/-- Strict upper bound `n < mersenne (mMaxIndex n + 1)`. -/
theorem lt_mersenne_mMaxIndex_succ (n : ℕ) : n < mersenne (mMaxIndex n + 1) := by
  by_contra hge
  push Not at hge
  have hle : mMaxIndex n + 1 ≤ mMaxIndex n := le_mMaxIndex_iff.mpr hge
  omega

/-- Doubling bound `n ≤ 2 * mersenne (mMaxIndex n)`. -/
theorem le_two_mul_mersenne_mMaxIndex (n : ℕ) : n ≤ 2 * mersenne (mMaxIndex n) := by
  have hlt := lt_mersenne_mMaxIndex_succ n
  rw [mersenne_succ] at hlt
  omega

/-- For `1 ≤ n`, `1 ≤ mMaxIndex n`. -/
theorem one_le_mMaxIndex {n : ℕ} (hn : 1 ≤ n) : 1 ≤ mMaxIndex n :=
  le_mMaxIndex_iff.mpr (by simpa [mersenne_succ, mersenne_zero] using hn)

/-- Exact characterization of `mMaxIndex n`. -/
theorem mMaxIndex_eq_iff {n ℓ : ℕ} :
    mMaxIndex n = ℓ ↔ mersenne ℓ ≤ n ∧ n < mersenne (ℓ + 1) := by
  constructor
  · rintro rfl
    exact ⟨mersenne_mMaxIndex_le n, lt_mersenne_mMaxIndex_succ n⟩
  · rintro ⟨hle, hlt⟩
    have h1 : ℓ ≤ mMaxIndex n := le_mMaxIndex_iff.mpr hle
    have h2 : ¬ ℓ + 1 ≤ mMaxIndex n := fun hge ↦ by
      have hge' := le_mMaxIndex_iff.mp hge
      omega
    omega

/-- Greedy `M`-expansion digit list `⟨n⟩_M` of a nonnegative integer `n`. -/
def mDigits (n : ℕ) : List ℕ :=
  if n = 0 then
    []
  else
    let ℓ := mMaxIndex n
    let r := n - mersenne ℓ
    if r = 0 then
      List.replicate (ℓ - 1) 0 ++ [1]
    else if r = mersenne ℓ then
      List.replicate (ℓ - 1) 0 ++ [2]
    else
      padRight (ℓ - 1) (mDigits r) ++ [1]
termination_by n
decreasing_by
  have hpos : 0 < mersenne (mMaxIndex n) := mersenne_pos.mpr (one_le_mMaxIndex (by omega))
  exact Nat.sub_lt (by omega) hpos

@[simp]
theorem mDigits_zero : mDigits 0 = [] := by
  rw [mDigits.eq_def]
  simp

/-- The length of `mDigits n` equals `mMaxIndex n` (`= ⌊log₂(n + 1)⌋`). -/
@[simp]
theorem length_mDigits (n : ℕ) : (mDigits n).length = mMaxIndex n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [mDigits.eq_def]
      simp only [hn, ↓reduceIte]
      have hℓ : 1 ≤ mMaxIndex n := one_le_mMaxIndex (by omega)
      have hmpos : 0 < mersenne (mMaxIndex n) := mersenne_pos.mpr hℓ
      have hle2 : n ≤ 2 * mersenne (mMaxIndex n) := le_two_mul_mersenne_mMaxIndex n
      set ℓ := mMaxIndex n
      set r := n - mersenne ℓ
      split_ifs with hr0 hrm
      · simp [hℓ]
      · simp [hℓ]
      · have hr_idx : mMaxIndex r ≤ ℓ - 1 := by
          by_contra hgt
          have hmle : mersenne ℓ ≤ r := le_mMaxIndex_iff.mp (by omega)
          omega
        have hlen_r : (mDigits r).length = mMaxIndex r := ih r (by omega)
        rw [List.length_append, List.length_singleton, length_padRight_of_le (by omega)]
        omega

/-- Prefix-closed digit-bound and `2`-preceded-by-`0`s invariant for Mersenne digit lists. -/
def IsAdmissibleMDigits (ε : List ℕ) : Prop :=
  (∀ d ∈ ε, d ≤ 2) ∧
    (∀ (i j : ℕ) (hi : i < ε.length) (hj : j < ε.length), i < j → ε[j] = 2 → ε[i] = 0)

theorem isAdmissibleMDigits_def (ε : List ℕ) :
    IsAdmissibleMDigits ε ↔
      (∀ d ∈ ε, d ≤ 2) ∧
        (∀ (i j : ℕ) (hi : i < ε.length) (hj : j < ε.length), i < j → ε[j] = 2 → ε[i] = 0) :=
  Iff.rfl

/-- Admissibility predicate for greedy `M`-expansion digit lists `⟨n⟩_M`:
digits lie in `{0, 1, 2}`, there are no trailing zeros, and any `2` is preceded only by `0`s. -/
def IsValidMDigits (ε : List ℕ) : Prop :=
  (∀ d ∈ ε, d ≤ 2) ∧
    (∀ h : ε ≠ [], ε.getLast h ≠ 0) ∧
    (∀ (i j : ℕ) (hi : i < ε.length) (hj : j < ε.length), i < j → ε[j] = 2 → ε[i] = 0)

theorem isValidMDigits_def (ε : List ℕ) :
    IsValidMDigits ε ↔
      (∀ d ∈ ε, d ≤ 2) ∧
        (∀ h : ε ≠ [], ε.getLast h ≠ 0) ∧
        (∀ (i j : ℕ) (hi : i < ε.length) (hj : j < ε.length), i < j → ε[j] = 2 → ε[i] = 0) :=
  Iff.rfl

/-- Weakening from `IsValidMDigits` to `IsAdmissibleMDigits`. -/
theorem IsValidMDigits.admissible {ε : List ℕ} (h : IsValidMDigits ε) :
    IsAdmissibleMDigits ε := by
  rw [isValidMDigits_def] at h
  exact ⟨h.1, h.2.2⟩

private lemma isAdmissibleMDigits_replicate_zero (m : ℕ) :
    IsAdmissibleMDigits (List.replicate m 0) :=
  ⟨fun d hd ↦ by rw [List.mem_replicate] at hd; omega, fun _ _ _ _ _ _ ↦ by simp⟩

private lemma isAdmissibleMDigits_padRight {h : ℕ} {ε : List ℕ} (hε : IsAdmissibleMDigits ε) :
    IsAdmissibleMDigits (padRight h ε) := by
  refine ⟨fun d hd ↦ ?_, fun i j hi hj hij hj2 ↦ ?_⟩
  · rw [mem_padRight_iff] at hd
    rcases hd with hd | ⟨_, rfl⟩
    · exact hε.1 d hd
    · omega
  · have hj_lt : j < ε.length := by
      by_contra hj_ge
      have hzero : (padRight h ε)[j] = 0 := getElem_padRight_of_le (by omega) hj
      omega
    have hi_lt : i < ε.length := lt_trans hij hj_lt
    have hj_eq : ε[j] = 2 := by rw [← getElem_padRight_of_lt hj_lt hj]; exact hj2
    rw [getElem_padRight_of_lt hi_lt hi]
    exact hε.2 i j hi_lt hj_lt hij hj_eq

private lemma isAdmissibleMDigits_append_one {ε : List ℕ} (hε : IsAdmissibleMDigits ε) :
    IsAdmissibleMDigits (ε ++ [1]) := by
  refine ⟨fun d hd ↦ ?_, fun i j hi hj hij hj2 ↦ ?_⟩
  · rw [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact hε.1 d hd
    · omega
  · rw [List.length_append, List.length_singleton] at hi hj
    have hj_lt : j < ε.length := by
      by_contra hj_ge
      have hj_eq : j = ε.length := by omega
      subst hj_eq
      have h1 : (ε ++ [1])[ε.length] = 1 := by simp
      omega
    have hi_lt : i < ε.length := lt_trans hij hj_lt
    have hj_eq : ε[j] = 2 := by simpa [List.getElem_append_left hj_lt] using hj2
    simpa [List.getElem_append_left hi_lt] using hε.2 i j hi_lt hj_lt hij hj_eq

private lemma isAdmissibleMDigits_replicate_zero_append_two (m : ℕ) :
    IsAdmissibleMDigits (List.replicate m 0 ++ [2]) := by
  refine ⟨fun d hd ↦ ?_, fun i j _ hj hij _ ↦ ?_⟩
  · rw [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · rw [List.mem_replicate] at hd; omega
    · omega
  · rw [List.length_append, List.length_replicate, List.length_singleton] at hj
    have hi_lt : i < m := by omega
    rw [List.getElem_append_left (by simpa using hi_lt), List.getElem_replicate]

/-- Dropping the trailing digit preserves `IsAdmissibleMDigits`. -/
theorem isAdmissibleMDigits_of_append_singleton {ε : List ℕ} {d : ℕ}
    (h : IsAdmissibleMDigits (ε ++ [d])) : IsAdmissibleMDigits ε := by
  refine ⟨fun x hx ↦ h.1 x (List.mem_append_left _ hx), fun i j hi hj hij hj2 ↦ ?_⟩
  have hi' : i < (ε ++ [d]).length := by rw [List.length_append]; omega
  have hj' : j < (ε ++ [d]).length := by rw [List.length_append]; omega
  have hj2' : (ε ++ [d])[j] = 2 := by simpa [List.getElem_append_left hj] using hj2
  simpa [List.getElem_append_left hi] using h.2 i j hi' hj' hij hj2'

/-- If `init ++ [2]` is admissible, then every entry of `init` is `0`. -/
theorem eq_replicate_zero_of_append_two {init : List ℕ}
    (h : IsAdmissibleMDigits (init ++ [2])) :
    init = List.replicate init.length 0 := by
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  rw [List.getElem_replicate]
  have hi' : i < (init ++ [2]).length := by rw [List.length_append]; omega
  have hj' : init.length < (init ++ [2]).length := by simp
  simpa [List.getElem_append_left hi1] using h.2 i init.length hi' hj' hi1 (by simp)

private lemma evalM_lt_mersenne_of_admissible {ε : List ℕ} (hε : IsAdmissibleMDigits ε) :
    evalM ε < mersenne (ε.length + 1) := by
  induction ε using List.reverseRecOn with
  | nil => simp [mersenne_succ, mersenne_zero]
  | append_singleton init d ih =>
    have hinit : IsAdmissibleMDigits init := isAdmissibleMDigits_of_append_singleton hε
    have hd : d ≤ 2 := hε.1 d (by simp)
    rw [evalM_append_singleton, List.length_append, List.length_singleton,
      mersenne_succ (init.length + 1)]
    rcases eq_or_lt_of_le hd with rfl | hd1
    · have hrep : init = List.replicate init.length 0 := eq_replicate_zero_of_append_two hε
      have hz : evalM init = 0 := by conv_lhs => rw [hrep]; exact evalM_replicate_zero init.length
      omega
    · have hlt : evalM init < mersenne (init.length + 1) := ih hinit
      have hdle : d * mersenne (init.length + 1) ≤ 1 * mersenne (init.length + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-- Every greedy `M`-expansion `mDigits n` satisfies `IsValidMDigits`. -/
theorem isValidMDigits_mDigits (n : ℕ) : IsValidMDigits (mDigits n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp [IsValidMDigits]
    · rw [mDigits.eq_def]
      simp only [hn, ↓reduceIte]
      have hmpos : 0 < mersenne (mMaxIndex n) :=
        mersenne_pos.mpr (one_le_mMaxIndex (by omega))
      set ℓ := mMaxIndex n
      set r := n - mersenne ℓ
      split_ifs with hr0 hrm
      · have hadm := isAdmissibleMDigits_append_one (isAdmissibleMDigits_replicate_zero (ℓ - 1))
        exact ⟨hadm.1, fun _ ↦ by simp, hadm.2⟩
      · have hadm := isAdmissibleMDigits_replicate_zero_append_two (ℓ - 1)
        exact ⟨hadm.1, fun _ ↦ by simp, hadm.2⟩
      · have hadm := isAdmissibleMDigits_append_one
          (isAdmissibleMDigits_padRight (h := ℓ - 1) (ih r (by omega)).admissible)
        exact ⟨hadm.1, fun _ ↦ by simp, hadm.2⟩

/-- Evaluation of the greedy `M`-expansion recovers `n`: `evalM (mDigits n) = n`. -/
@[simp]
theorem evalM_mDigits (n : ℕ) : evalM (mDigits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [mDigits.eq_def]
      simp only [hn, ↓reduceIte]
      have hℓ : 1 ≤ mMaxIndex n := one_le_mMaxIndex (by omega)
      have hmle : mersenne (mMaxIndex n) ≤ n := mersenne_mMaxIndex_le n
      have hle2 : n ≤ 2 * mersenne (mMaxIndex n) := le_two_mul_mersenne_mMaxIndex n
      have hmpos : 0 < mersenne (mMaxIndex n) := mersenne_pos.mpr hℓ
      set ℓ := mMaxIndex n
      set r := n - mersenne ℓ
      split_ifs with hr0 hrm
      · rw [evalM_replicate_zero_append_singleton, Nat.sub_add_cancel hℓ]; omega
      · rw [evalM_replicate_zero_append_singleton, Nat.sub_add_cancel hℓ]; omega
      · have hr_idx : mMaxIndex r ≤ ℓ - 1 := by
          by_contra hgt
          have hmle' : mersenne ℓ ≤ r := le_mMaxIndex_iff.mp (by omega)
          omega
        have hlen_pad : (padRight (ℓ - 1) (mDigits r)).length = ℓ - 1 :=
          length_padRight_of_le (by rw [length_mDigits]; exact hr_idx)
        rw [evalM_append_singleton, evalM_padRight, hlen_pad, Nat.sub_add_cancel hℓ,
          ih r (by omega)]
        omega

/-- `evalM ε = 0` holds if and only if every entry of `ε` is `0`. -/
theorem evalM_eq_zero_iff {ε : List ℕ} : evalM ε = 0 ↔ ∀ d ∈ ε, d = 0 := by
  constructor
  · intro hz d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hsum : ∑ k ∈ Finset.range ε.length, ε.getD k 0 * mersenne (k + 1) = 0 := by
      rw [← evalM_def]; exact hz
    rw [Finset.sum_eq_zero_iff] at hsum
    have hterm := hsum i (Finset.mem_range.mpr hi)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      mul_eq_zero] at hterm
    have hmpos : 0 < mersenne (i + 1) := mersenne_pos.mpr (by omega)
    rcases hterm with h0 | h0
    · exact h0
    · omega
  · intro hall
    rw [evalM]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hilt : i < ε.length := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some,
      hall ε[i] (List.getElem_mem hilt), zero_mul]

/-- An `M`-digit list evaluating to `0` consists solely of zeros. -/
theorem eq_replicate_zero_of_evalM_eq_zero {ε : List ℕ} (hz : evalM ε = 0) :
    ε = List.replicate ε.length 0 :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    rw [List.getElem_replicate]
    exact evalM_eq_zero_iff.mp hz ε[i] (List.getElem_mem hi)

/-- Trimming trailing zeros from a positively evaluating admissible `M`-digit list produces a
valid `M`-digit list padding back to the original list. -/
theorem exists_valid_trim_of_admissible {init : List ℕ} (hinit : IsAdmissibleMDigits init)
    (hpos : 0 < evalM init) :
    ∃ ε', IsValidMDigits ε' ∧ ε'.length ≤ init.length ∧ init = padRight init.length ε' := by
  induction init using List.reverseRecOn with
  | nil => simp at hpos
  | append_singleton xs d ih =>
    rcases eq_or_ne d 0 with rfl | hd
    · rw [evalM_append_singleton, zero_mul, add_zero] at hpos
      obtain ⟨ε', hε', hlen, hxs⟩ := ih (isAdmissibleMDigits_of_append_singleton hinit) hpos
      refine ⟨ε', hε', by rw [List.length_append]; omega, ?_⟩
      rw [List.length_append, List.length_singleton, padRight_def]
      have hsub : xs.length + 1 - ε'.length = (xs.length - ε'.length) + 1 := by omega
      rw [hsub, List.replicate_succ', ← List.append_assoc, ← padRight_def, ← hxs]
    · exact ⟨xs ++ [d], ⟨hinit.1, fun _ ↦ by simpa using hd, hinit.2⟩, le_rfl,
        (padRight_length_self (xs ++ [d])).symm⟩

/-- Uniqueness of the `M`-expansion: if `IsValidMDigits ε` and `evalM ε = n`, then
`ε = mDigits n`. -/
theorem mDigits_unique {ε : List ℕ} {n : ℕ} (hε : IsValidMDigits ε) (heval : evalM ε = n) :
    ε = mDigits n := by
  induction n using Nat.strongRecOn generalizing ε with
  | ind n ih =>
    by_cases hne : ε = []
    · subst hne; simp only [evalM_nil] at heval; subst heval; simp
    · set init := ε.dropLast
      set d := ε.getLast hne
      have hsplit : init ++ [d] = ε := List.dropLast_append_getLast hne
      have hlast_ne : d ≠ 0 := hε.2.1 hne
      have hd_le : d ≤ 2 := hε.1 d (List.getLast_mem hne)
      have hadm : IsAdmissibleMDigits (init ++ [d]) := by simpa [hsplit] using hε.admissible
      have hinit_adm : IsAdmissibleMDigits init := isAdmissibleMDigits_of_append_singleton hadm
      set ℓ := init.length + 1
      have hℓ_pos : 1 ≤ ℓ := by omega
      have hlen_ε : ε.length = ℓ := by
        rw [← hsplit, List.length_append, List.length_singleton]
      have heval' : evalM init + d * mersenne ℓ = n := by
        rw [← heval, ← hsplit, evalM_append_singleton]
      have hm_le : mersenne ℓ ≤ n := by
        have hd1 : 1 * mersenne ℓ ≤ d * mersenne ℓ := Nat.mul_le_mul_right _ (by omega)
        omega
      have hn_lt : n < mersenne (ℓ + 1) := by
        rw [← heval, ← hlen_ε]; exact evalM_lt_mersenne_of_admissible hε.admissible
      have hmax : mMaxIndex n = ℓ := mMaxIndex_eq_iff.mpr ⟨hm_le, hn_lt⟩
      have hmpos : 0 < mersenne ℓ := mersenne_pos.mpr hℓ_pos
      have hn0 : n ≠ 0 := by omega
      rw [← hsplit, mDigits.eq_def]
      simp only [hn0, ↓reduceIte, hmax]
      rcases (by omega : d = 1 ∨ d = 2) with hd1 | hd2
      · rw [hd1] at heval' ⊢
        have hr_eq : n - mersenne ℓ = evalM init := by omega
        have hr_lt : evalM init < mersenne ℓ := evalM_lt_mersenne_of_admissible hinit_adm
        by_cases hr0 : evalM init = 0
        · have hrep := eq_replicate_zero_of_evalM_eq_zero hr0
          simp [hr_eq, hr0, ℓ, ← hrep]
        · have hrm : evalM init ≠ mersenne ℓ := by omega
          simp only [hr_eq, hr0, hrm, ↓reduceIte]
          obtain ⟨ε', hε', _, hpad⟩ :=
            exists_valid_trim_of_admissible hinit_adm (Nat.pos_of_ne_zero hr0)
          have heval_ε' : evalM ε' = evalM init := by conv_rhs => rw [hpad, evalM_padRight]
          have hε'_eq : ε' = mDigits (evalM init) := ih (evalM init) (by omega) hε' heval_ε'
          rw [← hε'_eq]
          simp [ℓ, ← hpad]
      · rw [hd2] at hadm heval' ⊢
        have hrep : init = List.replicate init.length 0 := eq_replicate_zero_of_append_two hadm
        have hz : evalM init = 0 := by
          conv_lhs => rw [hrep]; exact evalM_replicate_zero init.length
        have hr_eq : n - mersenne ℓ = mersenne ℓ := by omega
        simp [hr_eq, hmpos.ne', ℓ, ← hrep]

/-- Greedy step of `mDigits` when `1 ≤ ℓ` and `n = mersenne ℓ`. -/
theorem mDigits_of_eq_mersenne {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    mDigits (mersenne ℓ) = List.replicate (ℓ - 1) 0 ++ [1] := by
  have hmpos : 0 < mersenne ℓ := mersenne_pos.mpr hℓ
  have hlt : mersenne ℓ < mersenne (ℓ + 1) := mersenne_lt_mersenne.mpr (by omega)
  have hmax : mMaxIndex (mersenne ℓ) = ℓ := mMaxIndex_eq_iff.mpr ⟨le_rfl, hlt⟩
  have hn0 : mersenne ℓ ≠ 0 := by omega
  rw [mDigits.eq_def]
  simp [hn0, hmax]

/-- Greedy step of `mDigits` when `1 ≤ ℓ` and `n = 2 * mersenne ℓ`. -/
theorem mDigits_of_eq_two_mul_mersenne {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    mDigits (2 * mersenne ℓ) = List.replicate (ℓ - 1) 0 ++ [2] := by
  have hmpos : 0 < mersenne ℓ := mersenne_pos.mpr hℓ
  have hlt : 2 * mersenne ℓ < mersenne (ℓ + 1) := by rw [mersenne_succ]; omega
  have hmax : mMaxIndex (2 * mersenne ℓ) = ℓ := mMaxIndex_eq_iff.mpr ⟨by omega, hlt⟩
  have hn0 : 2 * mersenne ℓ ≠ 0 := by omega
  have hsub : 2 * mersenne ℓ - mersenne ℓ = mersenne ℓ := by omega
  rw [mDigits.eq_def]
  simp [hn0, hmax, hsub, hmpos.ne']

/-- Unified greedy step of `mDigits` when `1 ≤ ℓ`, `mersenne ℓ ≤ n`, and `n < 2 * mersenne ℓ`. -/
theorem mDigits_of_lt_two_mul {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hle : mersenne ℓ ≤ n)
    (hlt : n < 2 * mersenne ℓ) :
    mDigits n = padRight (ℓ - 1) (mDigits (n - mersenne ℓ)) ++ [1] := by
  have hn_lt : n < mersenne (ℓ + 1) := by rw [mersenne_succ]; omega
  have hmax : mMaxIndex n = ℓ := mMaxIndex_eq_iff.mpr ⟨hle, hn_lt⟩
  have hmpos : 0 < mersenne ℓ := mersenne_pos.mpr hℓ
  have hn0 : n ≠ 0 := by omega
  rw [mDigits.eq_def]
  simp only [hn0, ↓reduceIte, hmax]
  set r := n - mersenne ℓ
  by_cases hr0 : r = 0
  · simp [hr0]
  · have hrm : r ≠ mersenne ℓ := by omega
    simp [hr0, hrm]

end Papers.arxiv_2109_07328
