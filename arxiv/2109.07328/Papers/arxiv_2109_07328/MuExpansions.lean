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

public import Papers.arxiv_2109_07328.MExpansions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Greedy `μ`-Expansions and the `μ`-Expansion of `s_n`

This module formalizes the greedy `μ`-expansion of nonnegative integers and its exact relationship
with the partial-sum sequence `partialSumS` from Section 2 of Lewis and Salinas
(`arXiv:2109.07328v1`):

$$n = r + \varepsilon_1 \mu_1 + \cdots + \varepsilon_\ell \mu_\ell, \qquad \mu_i = 3 M_i + 2,$$

where $r \in \{0, 1, 2, 3, 4\}$, $\varepsilon_i \in \{0, 1, 2\}$, there are no trailing zeros,
and if $\varepsilon_j = 2$ for some $j$, then $r = 0$ and $\varepsilon_i = 0$ for all $i < j$.
We define `evalMu`, `muMaxIndex`, `muRem`, `muDigits`, and `IsValidMuExpansion`, prove existence
and uniqueness of the greedy `μ`-expansion, and prove Lemma `ExpandS` ($\langle s_n \rangle_\mu =
\langle n \rangle_M$) and Lemma `SFormula` ($s_n = 3 n + 2 \sigma(\langle n \rangle_M)$).

## Main declarations

* `Papers.arxiv_2109_07328.evalMu`: weighted evaluation `∑ ε_i μ_i`.
* `Papers.arxiv_2109_07328.muMaxIndex`: largest `μ`-index `max {i ≥ 1 : μ_i ≤ n}`.
* `Papers.arxiv_2109_07328.muRem`, `Papers.arxiv_2109_07328.muDigits`:
  greedy `μ`-remainder `r` and digit list `⟨n⟩_μ`.
* `Papers.arxiv_2109_07328.IsValidMuExpansion`, `Papers.arxiv_2109_07328.muExpansion_unique`:
  admissibility and uniqueness of `μ`-expansions.
* `Papers.arxiv_2109_07328.muRem_partialSumS`, `Papers.arxiv_2109_07328.muDigits_partialSumS`:
  Lemma `ExpandS` (`⟨s_n⟩_μ = ⟨n⟩_M`).
* `Papers.arxiv_2109_07328.partialSumS_eq_three_mul_add_two_mul_listSum`:
  Lemma `SFormula` (`s_n = 3 n + 2 σ(⟨n⟩_M)`).

## Source correspondence

* §2 (``, Eq. ``, `Paper.tex`, lines 336–356):
  `evalMu`, `muMaxIndex`, `muRem`, `muDigits`, `IsValidMuExpansion`,
  `isValidMuExpansion_muDigits`, `muRem_add_evalMu_muDigits`, `muExpansion_unique`.
* §2 (``, `Paper.tex`, lines 369–398):
  `partialSumS_mersenne_add`, `partialSumS_mersenne`, `evalMu_mDigits`, `muRem_partialSumS`,
  `muDigits_partialSumS`.
* §2 (``, `Paper.tex`, lines 401–414):
  `partialSumS_eq_three_mul_add_two_mul_listSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07328

/-! ### Greedy `μ`-expansion -/

/-- Evaluation `∑_{i=1}^{|ε|} ε_i μ_i` of a digit list `ε` in the `μ`-number system. -/
def evalMu (ε : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range ε.length, ε.getD i 0 * muNum (i + 1)

theorem evalMu_def (ε : List ℕ) :
    evalMu ε = ∑ i ∈ Finset.range ε.length, ε.getD i 0 * muNum (i + 1) := by rfl

/-- Expression of `evalMu` as `sumWeighted`. -/
theorem evalMu_eq_sumWeighted (ε : List ℕ) :
    evalMu ε = sumWeighted (fun i ↦ muNum (i + 1)) ε := by
  rw [evalMu_def, sumWeighted_def]

/-- Equivalent `Fin`-indexed formulation of `evalMu`. -/
theorem evalMu_eq_sum_fin (ε : List ℕ) :
    evalMu ε = ∑ i : Fin ε.length, ε[i] * muNum ((i : ℕ) + 1) := by
  rw [evalMu, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rfl

@[simp]
theorem evalMu_nil : evalMu [] = 0 := by
  rw [evalMu_eq_sumWeighted, sumWeighted_nil]

@[simp]
theorem evalMu_append_singleton (ε : List ℕ) (d : ℕ) :
    evalMu (ε ++ [d]) = evalMu ε + d * muNum (ε.length + 1) := by
  rw [evalMu_eq_sumWeighted, sumWeighted_append_singleton, ← evalMu_eq_sumWeighted]

@[simp]
theorem evalMu_singleton (d : ℕ) : evalMu [d] = 5 * d := by
  simpa [mul_comm] using evalMu_append_singleton [] d

@[simp]
theorem evalMu_replicate_zero (m : ℕ) : evalMu (List.replicate m 0) = 0 := by
  rw [evalMu_eq_sumWeighted, sumWeighted_replicate_zero]

/-- Evaluation of a `μ`-basis vector with `m` leading zeros and last digit `d`. -/
theorem evalMu_replicate_zero_append_singleton (m d : ℕ) :
    evalMu (List.replicate m 0 ++ [d]) = d * muNum (m + 1) := by
  rw [evalMu_append_singleton, evalMu_replicate_zero, List.length_replicate, zero_add]

@[simp]
theorem evalMu_padRight (h : ℕ) (ε : List ℕ) : evalMu (padRight h ε) = evalMu ε := by
  rw [evalMu_eq_sumWeighted, sumWeighted_padRight, ← evalMu_eq_sumWeighted]

/-- Linear identity `evalMu ε = 3 * evalM ε + 2 * listSum ε` valid for every digit list `ε`. -/
theorem evalMu_eq_three_mul_evalM_add_two_mul_listSum (ε : List ℕ) :
    evalMu ε = 3 * evalM ε + 2 * listSum ε := by
  rw [evalMu_def, evalM_def, listSum_eq_sum_range, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [muNum_def]
  ring

/-- Difference identity `evalMu ε - evalM ε = ∑_{i=1}^{|ε|} ε_i 2^{i+1}` (`μ_i - M_i = 2^{i+1}`). -/
theorem evalMu_sub_evalM_eq_sum (ε : List ℕ) :
    evalMu ε - evalM ε = ∑ i ∈ Finset.range ε.length, ε.getD i 0 * 2 ^ (i + 2) := by
  have hadd : evalM ε + ∑ i ∈ Finset.range ε.length, ε.getD i 0 * 2 ^ (i + 2) = evalMu ε := by
    rw [evalM_def, evalMu_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub := muNum_sub_mersenne (i + 1)
    have hle : mersenne (i + 1) ≤ muNum (i + 1) := mersenne_le_muNum (i + 1)
    have hpow2 : 2 ^ (i + 2) = 2 ^ (i + 1 + 1) := rfl
    have hmu : mersenne (i + 1) + 2 ^ (i + 2) = muNum (i + 1) := by omega
    rw [← mul_add, hmu]
  omega

/-- Largest `μ`-index `ℓ = max {i ≥ 1 : μ_i ≤ n}` (and `0` for `n ≤ 4`). -/
def muMaxIndex (n : ℕ) : ℕ :=
  mMaxIndex ((n - 2) / 3)

theorem muMaxIndex_def (n : ℕ) : muMaxIndex n = mMaxIndex ((n - 2) / 3) := by rfl

/-- For `n ≤ 4`, `muMaxIndex n = 0`. -/
theorem muMaxIndex_eq_zero_of_le_four {n : ℕ} (hn : n ≤ 4) : muMaxIndex n = 0 := by
  have hdiv : (n - 2) / 3 = 0 := by omega
  simp [muMaxIndex, hdiv]

/-- Galois equivalence `i ≤ muMaxIndex n ↔ muNum i ≤ n` for `1 ≤ i`. -/
theorem le_muMaxIndex_iff {i n : ℕ} (hi : 1 ≤ i) : i ≤ muMaxIndex n ↔ muNum i ≤ n := by
  rw [muMaxIndex, le_mMaxIndex_iff, muNum_def]
  have hmpos : 1 ≤ mersenne i := mersenne_pos.mpr hi
  omega

/-- For `5 ≤ n`, `1 ≤ muMaxIndex n`. -/
theorem one_le_muMaxIndex {n : ℕ} (hn : 5 ≤ n) : 1 ≤ muMaxIndex n :=
  (le_muMaxIndex_iff le_rfl).mpr (by simpa using hn)

/-- For `5 ≤ n`, `muNum (muMaxIndex n) ≤ n`. -/
theorem muNum_muMaxIndex_le {n : ℕ} (hn : 5 ≤ n) : muNum (muMaxIndex n) ≤ n :=
  (le_muMaxIndex_iff (one_le_muMaxIndex hn)).mp le_rfl

/-- Strict upper bound `n < muNum (muMaxIndex n + 1)`. -/
theorem lt_muNum_muMaxIndex_succ (n : ℕ) : n < muNum (muMaxIndex n + 1) := by
  by_contra hge
  push Not at hge
  have hle : muMaxIndex n + 1 ≤ muMaxIndex n := (le_muMaxIndex_iff (by omega)).mpr hge
  omega

/-- Doubling bound `n ≤ 2 * muNum (muMaxIndex n)`. -/
theorem le_two_mul_muNum_muMaxIndex (n : ℕ) : n ≤ 2 * muNum (muMaxIndex n) := by
  have hlt := lt_muNum_muMaxIndex_succ n
  rw [muNum_succ] at hlt
  omega

/-- Exact characterization of `muMaxIndex n = ℓ` for `1 ≤ ℓ`. -/
theorem muMaxIndex_eq_iff {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    muMaxIndex n = ℓ ↔ muNum ℓ ≤ n ∧ n < muNum (ℓ + 1) := by
  constructor
  · intro h
    have hn5 : 5 ≤ n := by
      by_contra hlt5
      have hz : muMaxIndex n = 0 := muMaxIndex_eq_zero_of_le_four (by omega)
      omega
    subst h
    exact ⟨muNum_muMaxIndex_le hn5, lt_muNum_muMaxIndex_succ n⟩
  · rintro ⟨hle, hlt⟩
    have h1 : ℓ ≤ muMaxIndex n := (le_muMaxIndex_iff hℓ).mpr hle
    have h2 : ¬ ℓ + 1 ≤ muMaxIndex n := fun hge ↦ by
      have hge' := (le_muMaxIndex_iff (by omega)).mp hge
      omega
    omega

/-- Remainder `r ∈ {0, 1, 2, 3, 4}` of the greedy `μ`-expansion of `n`. -/
def muRem (n : ℕ) : ℕ :=
  if n ≤ 4 then
    n
  else
    let ℓ := muMaxIndex n
    let r := n - muNum ℓ
    if r = 0 then
      0
    else if r = muNum ℓ then
      0
    else
      muRem r
termination_by n
decreasing_by
  have hm5 : 5 ≤ muNum (muMaxIndex n) := five_le_muNum (one_le_muMaxIndex (by omega))
  exact Nat.sub_lt (by omega) (by omega)

/-- Digit list `⟨n⟩_μ` of the greedy `μ`-expansion of `n`. -/
def muDigits (n : ℕ) : List ℕ :=
  if n ≤ 4 then
    []
  else
    let ℓ := muMaxIndex n
    let r := n - muNum ℓ
    if r = 0 then
      List.replicate (ℓ - 1) 0 ++ [1]
    else if r = muNum ℓ then
      List.replicate (ℓ - 1) 0 ++ [2]
    else
      padRight (ℓ - 1) (muDigits r) ++ [1]
termination_by n
decreasing_by
  have hm5 : 5 ≤ muNum (muMaxIndex n) := five_le_muNum (one_le_muMaxIndex (by omega))
  exact Nat.sub_lt (by omega) (by omega)

@[simp]
theorem muRem_of_le_four {n : ℕ} (hn : n ≤ 4) : muRem n = n := by
  rw [muRem.eq_def]; simp [hn]

@[simp]
theorem muDigits_of_le_four {n : ℕ} (hn : n ≤ 4) : muDigits n = [] := by
  rw [muDigits.eq_def]; simp [hn]

/-- Base remainder `muRem 0 = 0`. -/
theorem muRem_zero : muRem 0 = 0 := by simp

/-- Base `μ`-digit list `muDigits 0 = []`. -/
theorem muDigits_zero : muDigits 0 = [] := by simp

/-- The length of `muDigits n` equals `muMaxIndex n`. -/
@[simp]
theorem length_muDigits (n : ℕ) : (muDigits n).length = muMaxIndex n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ 4
    · rw [muDigits_of_le_four hn, muMaxIndex_eq_zero_of_le_four hn, List.length_nil]
    · rw [muDigits.eq_def]
      simp only [hn, ↓reduceIte]
      have hn5 : 5 ≤ n := by omega
      have hℓ : 1 ≤ muMaxIndex n := one_le_muMaxIndex hn5
      have hmpos : 5 ≤ muNum (muMaxIndex n) := five_le_muNum hℓ
      have hle2 : n ≤ 2 * muNum (muMaxIndex n) := le_two_mul_muNum_muMaxIndex n
      set ℓ := muMaxIndex n
      set r := n - muNum ℓ
      split_ifs with hr0 hrm
      · simp [hℓ]
      · simp [hℓ]
      · have hr_idx : muMaxIndex r ≤ ℓ - 1 := by
          by_contra hgt
          have hmle : muNum ℓ ≤ r := (le_muMaxIndex_iff hℓ).mp (by omega)
          omega
        have hlen_r : (muDigits r).length = muMaxIndex r := ih r (by omega)
        rw [List.length_append, List.length_singleton, length_padRight_of_le (by omega)]
        omega

/-- Admissibility predicate for a `μ`-expansion `(r, ε)`: `r ≤ 4`, `IsValidMDigits ε`, and if
`2 ∈ ε` then `r = 0`. -/
def IsValidMuExpansion (r : ℕ) (ε : List ℕ) : Prop :=
  r ≤ 4 ∧ IsValidMDigits ε ∧ (2 ∈ ε → r = 0)

theorem isValidMuExpansion_def (r : ℕ) (ε : List ℕ) :
    IsValidMuExpansion r ε ↔ r ≤ 4 ∧ IsValidMDigits ε ∧ (2 ∈ ε → r = 0) :=
  Iff.rfl

private lemma isAdmissibleMDigits_replicate_zero (m : ℕ) :
    IsAdmissibleMDigits (List.replicate m 0) := by
  rw [isAdmissibleMDigits_def]
  exact ⟨fun d hd ↦ by rw [List.mem_replicate] at hd; omega, fun _ _ _ _ _ _ ↦ by simp⟩

private lemma isAdmissibleMDigits_padRight {h : ℕ} {ε : List ℕ} (hε : IsAdmissibleMDigits ε) :
    IsAdmissibleMDigits (padRight h ε) := by
  rw [isAdmissibleMDigits_def] at hε ⊢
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
  rw [isAdmissibleMDigits_def] at hε ⊢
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
  rw [isAdmissibleMDigits_def]
  refine ⟨fun d hd ↦ ?_, fun i j _ hj hij _ ↦ ?_⟩
  · rw [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · rw [List.mem_replicate] at hd; omega
    · omega
  · rw [List.length_append, List.length_replicate, List.length_singleton] at hj
    have hi_lt : i < m := by omega
    rw [List.getElem_append_left (by simpa using hi_lt), List.getElem_replicate]

private lemma evalMu_lt_muNum_of_admissible {r : ℕ} {ε : List ℕ} (hr : r ≤ 4)
    (hε : IsAdmissibleMDigits ε) (h2 : 2 ∈ ε → r = 0) :
    r + evalMu ε < muNum (ε.length + 1) := by
  induction ε using List.reverseRecOn with
  | nil =>
    simp only [evalMu_nil, add_zero, List.length_nil, zero_add, muNum_one]
    omega
  | append_singleton init d ih =>
    have hinit : IsAdmissibleMDigits init := isAdmissibleMDigits_of_append_singleton hε
    have hd : d ≤ 2 := (isAdmissibleMDigits_def _).mp hε |>.1 d (by simp)
    rw [evalMu_append_singleton, List.length_append, List.length_singleton,
      muNum_succ (init.length + 1)]
    rcases eq_or_lt_of_le hd with rfl | hd1
    · have hr0 : r = 0 := h2 (by simp)
      have hrep : init = List.replicate init.length 0 := eq_replicate_zero_of_append_two hε
      have hz : evalMu init = 0 := by
        conv_lhs => rw [hrep]; exact evalMu_replicate_zero init.length
      omega
    · have hlt : r + evalMu init < muNum (init.length + 1) :=
        ih hinit fun hm ↦ h2 (List.mem_append_left _ hm)
      have hdle : d * muNum (init.length + 1) ≤ 1 * muNum (init.length + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-- Existence of the greedy `μ`-expansion: `(muRem n, muDigits n)` satisfies
`IsValidMuExpansion`. -/
theorem isValidMuExpansion_muDigits (n : ℕ) : IsValidMuExpansion (muRem n) (muDigits n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ 4
    · rw [muRem_of_le_four hn, muDigits_of_le_four hn]
      exact ⟨hn, by simp [isValidMDigits_def], by simp⟩
    · rw [muRem.eq_def, muDigits.eq_def]
      simp only [hn, ↓reduceIte]
      have hmpos : 5 ≤ muNum (muMaxIndex n) := five_le_muNum (one_le_muMaxIndex (by omega))
      set ℓ := muMaxIndex n
      set r := n - muNum ℓ
      split_ifs with hr0 hrm
      · have hadm := isAdmissibleMDigits_append_one (isAdmissibleMDigits_replicate_zero (ℓ - 1))
        rw [isAdmissibleMDigits_def] at hadm
        refine ⟨by omega, ?_, fun _ ↦ rfl⟩
        rw [isValidMDigits_def]
        exact ⟨hadm.1, fun _ ↦ by simp, hadm.2⟩
      · have hadm := isAdmissibleMDigits_replicate_zero_append_two (ℓ - 1)
        rw [isAdmissibleMDigits_def] at hadm
        refine ⟨by omega, ?_, fun _ ↦ rfl⟩
        rw [isValidMDigits_def]
        exact ⟨hadm.1, fun _ ↦ by simp, hadm.2⟩
      · obtain ⟨hr_le, hr_val, hr_two⟩ := ih r (by omega)
        have hadm := isAdmissibleMDigits_append_one
          (isAdmissibleMDigits_padRight (h := ℓ - 1) hr_val.admissible)
        rw [isAdmissibleMDigits_def] at hadm
        refine ⟨hr_le, ?_, fun hmem ↦ ?_⟩
        · rw [isValidMDigits_def]
          exact ⟨hadm.1, fun _ ↦ by simp, hadm.2⟩
        · rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | h12
          · rw [mem_padRight_iff] at hmem
            rcases hmem with hmem | ⟨_, h20⟩
            · exact hr_two hmem
            · omega
          · omega

/-- Remainder bound `muRem n ≤ 4` for all `n`. -/
theorem muRem_le_four (n : ℕ) : muRem n ≤ 4 :=
  (isValidMuExpansion_muDigits n).1

/-- Evaluation of `(muRem n, muDigits n)` recovers `n`: `muRem n + evalMu (muDigits n) = n`. -/
@[simp]
theorem muRem_add_evalMu_muDigits (n : ℕ) : muRem n + evalMu (muDigits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ 4
    · simp [hn]
    · rw [muRem.eq_def, muDigits.eq_def]
      simp only [hn, ↓reduceIte]
      have hn5 : 5 ≤ n := by omega
      have hℓ : 1 ≤ muMaxIndex n := one_le_muMaxIndex hn5
      have hmle : muNum (muMaxIndex n) ≤ n := muNum_muMaxIndex_le hn5
      have hle2 : n ≤ 2 * muNum (muMaxIndex n) := le_two_mul_muNum_muMaxIndex n
      have hmpos : 5 ≤ muNum (muMaxIndex n) := five_le_muNum hℓ
      set ℓ := muMaxIndex n
      set r := n - muNum ℓ
      split_ifs with hr0 hrm
      · rw [evalMu_replicate_zero_append_singleton, Nat.sub_add_cancel hℓ]; omega
      · rw [evalMu_replicate_zero_append_singleton, Nat.sub_add_cancel hℓ]; omega
      · have hr_idx : muMaxIndex r ≤ ℓ - 1 := by
          by_contra hgt
          have hmle' : muNum ℓ ≤ r := (le_muMaxIndex_iff hℓ).mp (by omega)
          omega
        have hlen_pad : (padRight (ℓ - 1) (muDigits r)).length = ℓ - 1 :=
          length_padRight_of_le (by rw [length_muDigits]; exact hr_idx)
        rw [evalMu_append_singleton, evalMu_padRight, hlen_pad, Nat.sub_add_cancel hℓ, ← add_assoc,
          ih r (by omega)]
        omega

/-- `evalMu ε = 0` holds if and only if `evalM ε = 0`. -/
theorem evalMu_eq_zero_iff_evalM_eq_zero {ε : List ℕ} : evalMu ε = 0 ↔ evalM ε = 0 := by
  rw [evalM_eq_zero_iff]
  constructor
  · intro hz d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hsum : ∑ k ∈ Finset.range ε.length, ε.getD k 0 * muNum (k + 1) = 0 := by
      rw [← evalMu_def]; exact hz
    rw [Finset.sum_eq_zero_iff] at hsum
    have hterm := hsum i (Finset.mem_range.mpr hi)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      mul_eq_zero] at hterm
    have hmpos : 5 ≤ muNum (i + 1) := five_le_muNum (by omega)
    rcases hterm with h0 | h0
    · exact h0
    · omega
  · intro hall
    rw [evalMu]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hilt : i < ε.length := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some,
      hall ε[i] (List.getElem_mem hilt), zero_mul]

/-- Uniqueness of the `μ`-expansion: if `IsValidMuExpansion r ε` and `r + evalMu ε = n`, then
`r = muRem n` and `ε = muDigits n`. -/
theorem muExpansion_unique {r n : ℕ} {ε : List ℕ} (h : IsValidMuExpansion r ε)
    (heval : r + evalMu ε = n) : r = muRem n ∧ ε = muDigits n := by
  induction n using Nat.strongRecOn generalizing r ε with
  | ind n ih =>
    rcases h with ⟨hr_le, hε, h2⟩
    by_cases hne : ε = []
    · subst hne; simp only [evalMu_nil, add_zero] at heval; subst heval
      exact ⟨(muRem_of_le_four hr_le).symm, (muDigits_of_le_four hr_le).symm⟩
    · set init := ε.dropLast
      set d := ε.getLast hne
      have hsplit : init ++ [d] = ε := List.dropLast_append_getLast hne
      have hε_adm : IsAdmissibleMDigits ε := hε.admissible
      rw [isValidMDigits_def] at hε
      have hlast_ne : d ≠ 0 := hε.2.1 hne
      have hd_le : d ≤ 2 := hε.1 d (List.getLast_mem hne)
      have hadm : IsAdmissibleMDigits (init ++ [d]) := by simpa [hsplit] using hε_adm
      have hinit_adm : IsAdmissibleMDigits init := isAdmissibleMDigits_of_append_singleton hadm
      set ℓ := init.length + 1
      have hℓ_pos : 1 ≤ ℓ := by omega
      have hlen_ε : ε.length = ℓ := by
        rw [← hsplit, List.length_append, List.length_singleton]
      have heval' : r + evalMu init + d * muNum ℓ = n := by
        rw [← heval, ← hsplit, evalMu_append_singleton, add_assoc]
      have hm_le : muNum ℓ ≤ n := by
        have hd1 : 1 * muNum ℓ ≤ d * muNum ℓ := Nat.mul_le_mul_right _ (by omega)
        omega
      have hn_lt : n < muNum (ℓ + 1) := by
        rw [← heval, ← hlen_ε]; exact evalMu_lt_muNum_of_admissible hr_le hε_adm h2
      have hmax : muMaxIndex n = ℓ := (muMaxIndex_eq_iff hℓ_pos).mpr ⟨hm_le, hn_lt⟩
      have hm5 : 5 ≤ muNum ℓ := five_le_muNum hℓ_pos
      have hn4 : ¬ n ≤ 4 := by omega
      rw [← hsplit, muRem.eq_def, muDigits.eq_def]
      simp only [hn4, ↓reduceIte, hmax]
      rcases (by omega : d = 1 ∨ d = 2) with hd1 | hd2
      · rw [hd1] at heval' ⊢
        have h2_init : 2 ∈ init → r = 0 := fun hm ↦
          h2 (by rw [← hsplit]; exact List.mem_append_left _ hm)
        have hrem_eq : n - muNum ℓ = r + evalMu init := by omega
        have hrem_lt : r + evalMu init < muNum ℓ :=
          evalMu_lt_muNum_of_admissible hr_le hinit_adm h2_init
        by_cases hz : evalMu init = 0
        · have hzM : evalM init = 0 := evalMu_eq_zero_iff_evalM_eq_zero.mp hz
          have hrep := eq_replicate_zero_of_evalM_eq_zero hzM
          by_cases hr0 : r = 0
          · simp [hrem_eq, hz, hr0, ℓ, ← hrep]
          · have hne_mu : r ≠ muNum ℓ := by omega
            simp [hrem_eq, hz, hr0, hne_mu, hr_le, ℓ, ← hrep]
        · have hzM : 0 < evalM init :=
            Nat.pos_of_ne_zero (mt evalMu_eq_zero_iff_evalM_eq_zero.mpr hz)
          obtain ⟨ε', hε', _, hpad⟩ := exists_valid_trim_of_admissible hinit_adm hzM
          have heval_ε' : evalMu ε' = evalMu init := by conv_rhs => rw [hpad, evalMu_padRight]
          have h2_ε' : 2 ∈ ε' → r = 0 := fun hm ↦
            h2_init (by rw [hpad, mem_padRight_iff]; exact Or.inl hm)
          have hrem_ne0 : r + evalMu init ≠ 0 := by omega
          have hrem_nemu : r + evalMu init ≠ muNum ℓ := by omega
          obtain ⟨hr_eq, hε'_eq⟩ :=
            ih (r + evalMu init) (by omega) ⟨hr_le, hε', h2_ε'⟩ (by rw [heval_ε'])
          simp only [hrem_eq, hrem_ne0, hrem_nemu, ↓reduceIte]
          refine ⟨hr_eq, ?_⟩
          rw [← hε'_eq]
          simp [ℓ, ← hpad]
      · rw [hd2] at hadm heval' ⊢
        have hr0 : r = 0 := h2 (by rw [← hsplit, hd2]; simp)
        have hrep : init = List.replicate init.length 0 := eq_replicate_zero_of_append_two hadm
        have hz : evalMu init = 0 := by
          conv_lhs => rw [hrep]; exact evalMu_replicate_zero init.length
        have hrem_eq : n - muNum ℓ = muNum ℓ := by omega
        have hmu_ne0 : muNum ℓ ≠ 0 := by omega
        simp only [hrem_eq, hmu_ne0, ↓reduceIte, hr0, true_and]
        rw [hrep]
        dsimp [ℓ]

/-- Unified greedy step of `muRem` when `1 ≤ ℓ`, `muNum ℓ ≤ n`, and `n < 2 * muNum ℓ`. -/
theorem muRem_of_lt_two_mul {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hle : muNum ℓ ≤ n)
    (hlt : n < 2 * muNum ℓ) : muRem n = muRem (n - muNum ℓ) := by
  have hn_lt : n < muNum (ℓ + 1) := by rw [muNum_succ]; omega
  have hmax : muMaxIndex n = ℓ := (muMaxIndex_eq_iff hℓ).mpr ⟨hle, hn_lt⟩
  have hm5 : 5 ≤ muNum ℓ := five_le_muNum hℓ
  have hn4 : ¬ n ≤ 4 := by omega
  rw [muRem.eq_def]
  simp only [hn4, ↓reduceIte, hmax]
  set r := n - muNum ℓ
  by_cases hr0 : r = 0
  · simp [hr0]
  · have hrm : r ≠ muNum ℓ := by omega
    simp [hr0, hrm]

/-- Unified greedy step of `muDigits` when `1 ≤ ℓ`, `muNum ℓ ≤ n`, and `n < 2 * muNum ℓ`. -/
theorem muDigits_of_lt_two_mul {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hle : muNum ℓ ≤ n)
    (hlt : n < 2 * muNum ℓ) :
    muDigits n = padRight (ℓ - 1) (muDigits (n - muNum ℓ)) ++ [1] := by
  have hn_lt : n < muNum (ℓ + 1) := by rw [muNum_succ]; omega
  have hmax : muMaxIndex n = ℓ := (muMaxIndex_eq_iff hℓ).mpr ⟨hle, hn_lt⟩
  have hm5 : 5 ≤ muNum ℓ := five_le_muNum hℓ
  have hn4 : ¬ n ≤ 4 := by omega
  rw [muDigits.eq_def]
  simp only [hn4, ↓reduceIte, hmax]
  set r := n - muNum ℓ
  by_cases hr0 : r = 0
  · simp [hr0]
  · have hrm : r ≠ muNum ℓ := by omega
    simp [hr0, hrm]

/-- Digit-sum step `listSum (muDigits n) = listSum (muDigits (n - muNum ℓ)) + 1` when
`1 ≤ ℓ`, `muNum ℓ ≤ n`, and `n < 2 * muNum ℓ`. -/
theorem listSum_muDigits_of_lt_two_mul {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hle : muNum ℓ ≤ n)
    (hlt : n < 2 * muNum ℓ) :
    listSum (muDigits n) = listSum (muDigits (n - muNum ℓ)) + 1 := by
  rw [muDigits_of_lt_two_mul hℓ hle hlt, listSum_append, listSum_padRight, listSum_singleton]

/-! ### `μ`-expansion of `partialSumS` (Lemmas `ExpandS` and `SFormula`) -/

/-- Block additivity `s_{M_ℓ + r} = s_{M_ℓ} + s_r` for `1 ≤ ℓ` and `r ≤ M_ℓ`. -/
theorem partialSumS_mersenne_add {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : r ≤ mersenne ℓ) :
    partialSumS (mersenne ℓ + r) = partialSumS (mersenne ℓ) + partialSumS r := by
  have hm_eq : mersenne ℓ = 2 ^ ℓ - 1 := by
    have h := succ_mersenne ℓ
    omega
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : mersenne ℓ + (r + 1) = (mersenne ℓ + r) + 1 := by omega
    have hr_lt : r + 1 ≤ 2 ^ ℓ - 1 := by omega
    rw [h1, partialSumS_succ, ih (by omega), partialSumS_succ, add_assoc]
    congr 2
    rw [hm_eq, add_assoc]
    exact seqA_two_pow_sub_one_add hℓ (by omega) hr_lt

/-- At every positive Mersenne index `k ≥ 1`, `s_{M_k} = μ_k`. -/
theorem partialSumS_mersenne {k : ℕ} (hk : 1 ≤ k) : partialSumS (mersenne k) = muNum k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hm1 : mersenne 1 = 1 := by rw [mersenne_succ, mersenne_zero]
    rw [hm1, partialSumS_one, muNum_one]
  | succ k hk ih =>
    have hsplit : mersenne (k + 1) = (mersenne k + mersenne k) + 1 := by
      rw [mersenne_succ]; ring
    have hpow : mersenne (k + 1) = 2 ^ (k + 1) - 1 := by
      have h := succ_mersenne (k + 1)
      omega
    rw [hsplit, partialSumS_succ, partialSumS_mersenne_add hk le_rfl, ih, ← hsplit, hpow,
      seqA_two_pow_succ_sub_one hk, muNum_succ]
    ring

/-- Evaluating `evalMu` on the `M`-digits `mDigits n` gives `partialSumS n`. -/
@[simp]
theorem evalMu_mDigits (n : ℕ) : evalMu (mDigits n) = partialSumS n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hℓ : 1 ≤ mMaxIndex n := one_le_mMaxIndex (by omega)
      have hmle : mersenne (mMaxIndex n) ≤ n := mersenne_mMaxIndex_le n
      have hle2 : n ≤ 2 * mersenne (mMaxIndex n) := le_two_mul_mersenne_mMaxIndex n
      have hmpos : 0 < mersenne (mMaxIndex n) := mersenne_pos.mpr hℓ
      set ℓ := mMaxIndex n
      set r := n - mersenne ℓ
      have hn_eq : n = mersenne ℓ + r := by omega
      have hs_eq : partialSumS n = muNum ℓ + partialSumS r := by
        rw [hn_eq, partialSumS_mersenne_add hℓ (by omega), partialSumS_mersenne hℓ]
      by_cases hr0 : r = 0
      · have hn_m : n = mersenne ℓ := by omega
        rw [hn_m, mDigits_of_eq_mersenne hℓ, evalMu_replicate_zero_append_singleton,
          Nat.sub_add_cancel hℓ, ← hn_m, hs_eq, hr0]
        simp
      · by_cases hrm : r = mersenne ℓ
        · have hn_2m : n = 2 * mersenne ℓ := by omega
          rw [hn_2m, mDigits_of_eq_two_mul_mersenne hℓ, evalMu_replicate_zero_append_singleton,
            Nat.sub_add_cancel hℓ, ← hn_2m, hs_eq, hrm, partialSumS_mersenne hℓ]
          ring
        · have hn_lt : n < 2 * mersenne ℓ := by omega
          have hr_idx : mMaxIndex r ≤ ℓ - 1 := by
            by_contra hgt
            have hmle' : mersenne ℓ ≤ r := le_mMaxIndex_iff.mp (by omega)
            omega
          have hlen_pad : (padRight (ℓ - 1) (mDigits r)).length = ℓ - 1 :=
            length_padRight_of_le (by rw [length_mDigits]; exact hr_idx)
          rw [mDigits_of_lt_two_mul hℓ hmle hn_lt, evalMu_append_singleton, evalMu_padRight,
            hlen_pad, Nat.sub_add_cancel hℓ, ih r (by omega), hs_eq]
          ring

/-- The `μ`-expansion of `partialSumS n` has remainder `0`. -/
@[simp]
theorem muRem_partialSumS (n : ℕ) : muRem (partialSumS n) = 0 :=
  ((muExpansion_unique ⟨by omega, isValidMDigits_mDigits n, fun _ ↦ rfl⟩
    (by simp [evalMu_mDigits])).1).symm

/-- The `μ`-digit list of `partialSumS n` equals the `M`-digit list of `n`:
`⟨s_n⟩_μ = ⟨n⟩_M`. -/
@[simp]
theorem muDigits_partialSumS (n : ℕ) : muDigits (partialSumS n) = mDigits n :=
  ((muExpansion_unique ⟨by omega, isValidMDigits_mDigits n, fun _ ↦ rfl⟩
    (by simp [evalMu_mDigits])).2).symm

/-- Closed formula `s_n = 3 n + 2 σ(⟨n⟩_M)` connecting `partialSumS`, `n`, and `mDigits`. -/
theorem partialSumS_eq_three_mul_add_two_mul_listSum (n : ℕ) :
    partialSumS n = 3 * n + 2 * listSum (mDigits n) := by
  rw [← evalMu_mDigits, evalMu_eq_three_mul_evalM_add_two_mul_listSum, evalM_mDigits]

end Papers.arxiv_2109_07328
