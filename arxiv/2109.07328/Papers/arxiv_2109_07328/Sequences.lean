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
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Sequences, Partial Sums, and List Operations for Optimal Binary Tree Pebbling

This module formalizes the foundational sequence constructions and list operations from Sections 1
and 2 of Lewis and Salinas (`arXiv:2109.07328v1`):

- The recursively doubled lists `listA` over `{1, 5}`, their limit sequence `seqA`, the
  partial-sum sequence `partialSumS`, and the threshold sequence `kMax h = max {k : s_k ≤ 2^h}`.
- The Mersenne-companion sequence `muNum i = 3 * mersenne i + 2`, built directly on Mathlib's
  `mersenne` (`Mathlib.NumberTheory.LucasLehmer`).
- Basic list operations `listProj` ($P_k$), `listSum` ($\sigma$), `listShift` ($S$), and
  `padRight` ($\mathrm{Pad}_h$).

## Main declarations

* `Papers.arxiv_2109_07328.join`, `Papers.arxiv_2109_07328.listA`,
  `Papers.arxiv_2109_07328.seqA`: list concatenation, finite `{1, 5}`-lists `A_k`, and limit
  sequence `a_n`.
* `Papers.arxiv_2109_07328.partialSumS`, `Papers.arxiv_2109_07328.kMax`:
  partial sums `s_n = ∑_{i=1}^n a_i` and threshold `k(h) = max {k : s_k ≤ 2^h}`.
* `Papers.arxiv_2109_07328.muNum`: companion sequence `μ_i = 3 M_i + 2`.
* `Papers.arxiv_2109_07328.listProj`, `Papers.arxiv_2109_07328.listSum`,
  `Papers.arxiv_2109_07328.listShift`, `Papers.arxiv_2109_07328.padRight`:
  1-indexed projection `P_k`, sum `σ`, left-shift `S`, and right zero-padding `Pad_h`.

## Source correspondence

* §1.1 (`Paper.tex`, lines 143–183, Tables `ASequence` and `PartialSums`):
  `join`, `listA`, `length_listA`, `listA_isPrefix`, `seqA`, `getElem_listA_eq_seqA`,
  `seqA_eq_one_or_five`, `partialSumS`, `partialSumS_strictMono`.
* §1.2 (`Paper.tex`, lines 186–195):
  `kMax`, `partialSumS_kMax_le`, `two_pow_lt_partialSumS_kMax_succ`, `partialSumS_le_two_pow_iff`.
* §2 (``, `Paper.tex`, lines 316–368):
  `muNum`, `listProj`, `listSum`, `listShift`, `padRight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07328

/-! ### Lists `A_k`, limit sequence `a_n`, partial sums `s_n`, and threshold `k(h)` -/

/-- Concatenation of a list of lists in order, denoted `Join[L₁, …, Lᵢ]`. -/
def join {α : Type*} (Ls : List (List α)) : List α :=
  Ls.flatten

theorem join_def {α : Type*} (Ls : List (List α)) : join Ls = Ls.flatten := by rfl

@[simp]
theorem join_nil {α : Type*} : join ([] : List (List α)) = [] := by rfl

@[simp]
theorem join_cons {α : Type*} (L : List α) (Ls : List (List α)) :
    join (L :: Ls) = L ++ join Ls := by rfl

/-- Finite lists `A_k` of entries in `{1, 5}`, with `A_0 = []`, `A_1 = [5]`, and
`A_{k+1} = A_k ++ A_k ++ [1]` for `k ≥ 1`. -/
def listA : ℕ → List ℕ
  | 0 => []
  | 1 => [5]
  | k + 2 => listA (k + 1) ++ listA (k + 1) ++ [1]

@[simp]
theorem listA_zero : listA 0 = [] := by rfl

@[simp]
theorem listA_one : listA 1 = [5] := by rfl

theorem listA_succ_succ (k : ℕ) : listA (k + 2) = listA (k + 1) ++ listA (k + 1) ++ [1] := by rfl

/-- Recursive concatenation formula `A_{k+1} = A_k ++ A_k ++ [1]` for `1 ≤ k`. -/
theorem listA_add_one {k : ℕ} (hk : 1 ≤ k) : listA (k + 1) = listA k ++ listA k ++ [1] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Formulation of `A_{k+1}` via `join` for `1 ≤ k`. -/
theorem listA_add_one_eq_join {k : ℕ} (hk : 1 ≤ k) :
    listA (k + 1) = join [listA k, listA k, [1]] := by
  rw [listA_add_one hk, join_cons, join_cons, join_cons, join_nil, List.append_nil,
    List.append_assoc]

/-- The length of `listA k` is `2 ^ k - 1`. -/
@[simp]
theorem length_listA (k : ℕ) : (listA k).length = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      rw [listA_succ_succ, List.length_append, List.length_append, List.length_singleton, ih]
      have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hstep : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      omega

/-- Every entry of `listA k` is either `1` or `5`. -/
theorem mem_listA_eq_one_or_five {k x : ℕ} (hx : x ∈ listA k) : x = 1 ∨ x = 5 := by
  induction k with
  | zero => cases hx
  | succ k ih =>
    cases k with
    | zero =>
      change x ∈ listA 1 at hx
      simp only [listA_one, List.mem_singleton] at hx
      exact Or.inr hx
    | succ m =>
      rw [listA_succ_succ, List.mem_append, List.mem_append, List.mem_singleton] at hx
      rcases hx with (h1 | h2) | rfl
      · exact ih h1
      · exact ih h2
      · exact Or.inl rfl

/-- Prefix stability of `listA`: whenever `1 ≤ k ≤ m`, `listA k` is a prefix of `listA m`. -/
theorem listA_isPrefix {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) : listA k <+: listA m := by
  induction hkm with
  | refl => exact List.prefix_refl _
  | @step b hkb ih =>
    refine ih.trans ?_
    rw [listA_add_one (le_trans hk hkb), List.append_assoc]
    exact List.prefix_append _ _

private lemma sub_one_lt_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : n - 1 < 2 ^ n - 1 := by
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  omega

/-- The 1-indexed limit sequence `a_n` of the lists `A_k`, with `a_0 = 0`. -/
def seqA (n : ℕ) : ℕ :=
  if hn : 1 ≤ n then
    (listA n)[n - 1]'(by rw [length_listA]; exact sub_one_lt_two_pow_sub_one hn)
  else
    0

theorem seqA_def (n : ℕ) :
    seqA n =
      if hn : 1 ≤ n then
        (listA n)[n - 1]'(by rw [length_listA]; exact sub_one_lt_two_pow_sub_one hn)
      else 0 := by rfl

@[simp]
theorem seqA_zero : seqA 0 = 0 := by rfl

/-- For every `k` and `1 ≤ n ≤ (listA k).length`, the `(n - 1)`-th 0-indexed entry of `listA k`
equals `seqA n`. -/
theorem getElem_listA_eq_seqA {k n : ℕ} (hn : 1 ≤ n) (hnk : n ≤ (listA k).length) :
    (listA k)[n - 1]'(by omega) = seqA n := by
  have hk : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    simp only [listA_zero, List.length_nil] at hnk
    omega
  simp only [seqA, hn, ↓reduceDIte]
  rcases le_total k n with hkn | hnk'
  · exact (listA_isPrefix hk hkn).getElem (by omega)
  · exact ((listA_isPrefix hn hnk').getElem (by
      rw [length_listA]; exact sub_one_lt_two_pow_sub_one hn)).symm

@[simp]
theorem seqA_one : seqA 1 = 5 := by rfl

/-- For every positive integer `n`, `seqA n` is either `1` or `5`. -/
theorem seqA_eq_one_or_five {n : ℕ} (hn : 1 ≤ n) : seqA n = 1 ∨ seqA n = 5 := by
  refine mem_listA_eq_one_or_five (k := n) ?_
  simp only [seqA, hn, ↓reduceDIte]
  exact List.getElem_mem _

/-- Every positive-index term of `seqA` is at least `1`. -/
theorem one_le_seqA {n : ℕ} (hn : 1 ≤ n) : 1 ≤ seqA n := by
  rcases seqA_eq_one_or_five hn with h | h <;> omega

/-- Periodicity of `seqA` across the duplicated blocks of `listA (ℓ + 1)`. -/
theorem seqA_two_pow_sub_one_add {ℓ i : ℕ} (hℓ : 1 ≤ ℓ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ ℓ - 1) :
    seqA (2 ^ ℓ - 1 + i) = seqA i := by
  have hlenℓ : (listA ℓ).length = 2 ^ ℓ - 1 := length_listA ℓ
  have hpow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
  have hlen1 : 2 ^ ℓ - 1 + i ≤ (listA (ℓ + 1)).length := by rw [length_listA]; omega
  rw [← getElem_listA_eq_seqA (by omega) hlen1,
    ← getElem_listA_eq_seqA (k := ℓ) hi1 (by rw [hlenℓ]; exact hi2)]
  have happ : listA (ℓ + 1) = listA ℓ ++ (listA ℓ ++ [1]) := by
    rw [listA_add_one hℓ, List.append_assoc]
  have hget :
      (listA (ℓ + 1))[2 ^ ℓ - 1 + i - 1]'(by omega) =
        (listA ℓ ++ (listA ℓ ++ [1]))[2 ^ ℓ - 1 + i - 1]'(by rw [← happ]; omega) := by congr 1
  rw [hget, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
  congr 1
  omega

/-- The final entry of `listA (ℓ + 1)` (at index `2 ^ (ℓ + 1) - 1`, for `1 ≤ ℓ`) is `1`. -/
theorem seqA_two_pow_succ_sub_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : seqA (2 ^ (ℓ + 1) - 1) = 1 := by
  have hpow1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hpow2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
  rw [← getElem_listA_eq_seqA (k := ℓ + 1) (by omega) (by rw [length_listA])]
  have happ : listA (ℓ + 1) = (listA ℓ ++ listA ℓ) ++ [1] := listA_add_one hℓ
  have hget :
      (listA (ℓ + 1))[2 ^ (ℓ + 1) - 1 - 1]'(by rw [length_listA]; omega) =
        ((listA ℓ ++ listA ℓ) ++ [1])[2 ^ (ℓ + 1) - 1 - 1]'(by
          rw [← happ, length_listA]; omega) := by congr 1
  rw [hget, List.getElem_append_right (by rw [List.length_append, length_listA]; omega)]
  simp

/-- The partial sum sequence `s_n = ∑_{i=1}^n a_i`. -/
def partialSumS (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, seqA i

theorem partialSumS_def (n : ℕ) : partialSumS n = ∑ i ∈ Finset.Icc 1 n, seqA i := by rfl

@[simp]
theorem partialSumS_zero : partialSumS 0 = 0 := by rfl

@[simp]
theorem partialSumS_succ (n : ℕ) : partialSumS (n + 1) = partialSumS n + seqA (n + 1) := by
  rw [partialSumS, partialSumS, Finset.sum_Icc_succ_top (by omega)]

/-- Initial value `s_1 = 5`. -/
theorem partialSumS_one : partialSumS 1 = 5 := by rfl

/-- The sequence of partial sums `partialSumS` is strictly increasing. -/
theorem partialSumS_strictMono : StrictMono partialSumS := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [partialSumS_succ]
  have hpos : 1 ≤ seqA (n + 1) := one_le_seqA (by omega)
  omega

/-- Monotonicity of `partialSumS`. -/
theorem partialSumS_mono : Monotone partialSumS :=
  partialSumS_strictMono.monotone

@[simp]
theorem partialSumS_le_iff {m n : ℕ} : partialSumS m ≤ partialSumS n ↔ m ≤ n :=
  partialSumS_strictMono.le_iff_le

@[simp]
theorem partialSumS_lt_iff {m n : ℕ} : partialSumS m < partialSumS n ↔ m < n :=
  partialSumS_strictMono.lt_iff_lt

/-- Every nonnegative integer `n` satisfies `n ≤ partialSumS n`. -/
theorem le_partialSumS (n : ℕ) : n ≤ partialSumS n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [partialSumS_succ]
    have h1 : 1 ≤ seqA (n + 1) := one_le_seqA (by omega)
    omega

/-- Concrete evaluation `s_8 = 28`. -/
theorem partialSumS_eight : partialSumS 8 = 28 := by rfl

/-- Concrete evaluation `s_9 = 33`. -/
theorem partialSumS_nine : partialSumS 9 = 33 := by rfl

/-- Threshold sequence `k(h) = max {k : s_k ≤ 2^h}`. -/
noncomputable def kMax (h : ℕ) : ℕ :=
  sSup {k : ℕ | partialSumS k ≤ 2 ^ h}

theorem kMax_def (h : ℕ) : kMax h = sSup {k : ℕ | partialSumS k ≤ 2 ^ h} := by rfl

/-- For any bound `m`, `{k : partialSumS k ≤ m}` is nonempty (`0` belongs to it). -/
theorem partialSumS_le_nonempty (m : ℕ) : {k : ℕ | partialSumS k ≤ m}.Nonempty :=
  ⟨0, by simp⟩

/-- For any bound `m`, `{k : partialSumS k ≤ m}` is bounded above by `m`. -/
theorem partialSumS_le_bddAbove (m : ℕ) : BddAbove {k : ℕ | partialSumS k ≤ m} :=
  ⟨m, fun k hk ↦ le_trans (le_partialSumS k) hk⟩

/-- The defining set `{k : partialSumS k ≤ 2 ^ h}` of `kMax h` is nonempty. -/
theorem kMax_set_nonempty (h : ℕ) : {k : ℕ | partialSumS k ≤ 2 ^ h}.Nonempty :=
  partialSumS_le_nonempty (2 ^ h)

/-- The defining set `{k : partialSumS k ≤ 2 ^ h}` of `kMax h` is bounded above. -/
theorem kMax_set_bddAbove (h : ℕ) : BddAbove {k : ℕ | partialSumS k ≤ 2 ^ h} :=
  partialSumS_le_bddAbove (2 ^ h)

/-- General sublevel bound: `partialSumS (sSup {k | partialSumS k ≤ m}) ≤ m`. -/
theorem partialSumS_sSup_le (m : ℕ) : partialSumS (sSup {k : ℕ | partialSumS k ≤ m}) ≤ m :=
  Nat.sSup_mem (partialSumS_le_nonempty m) (partialSumS_le_bddAbove m)

/-- General threshold optimality: `m < partialSumS (sSup {k | partialSumS k ≤ m} + 1)`. -/
theorem lt_partialSumS_sSup_succ (m : ℕ) :
    m < partialSumS (sSup {k : ℕ | partialSumS k ≤ m} + 1) := by
  by_contra hle
  push Not at hle
  have hmem : sSup {k : ℕ | partialSumS k ≤ m} + 1 ≤ sSup {k : ℕ | partialSumS k ≤ m} :=
    le_csSup (partialSumS_le_bddAbove m) hle
  omega

/-- General threshold equivalence: `partialSumS k ≤ m ↔ k ≤ sSup {n | partialSumS n ≤ m}`. -/
theorem partialSumS_le_iff_le_sSup {k m : ℕ} :
    partialSumS k ≤ m ↔ k ≤ sSup {n : ℕ | partialSumS n ≤ m} :=
  ⟨fun hk ↦ le_csSup (partialSumS_le_bddAbove m) hk,
    fun hk ↦ le_trans (partialSumS_mono hk) (partialSumS_sSup_le m)⟩

/-- At `k = kMax h`, the partial sum satisfies `partialSumS (kMax h) ≤ 2 ^ h`. -/
theorem partialSumS_kMax_le (h : ℕ) : partialSumS (kMax h) ≤ 2 ^ h :=
  partialSumS_sSup_le (2 ^ h)

/-- Stepping past `kMax h` exceeds `2 ^ h`: `2 ^ h < partialSumS (kMax h + 1)`. -/
theorem two_pow_lt_partialSumS_kMax_succ (h : ℕ) : 2 ^ h < partialSumS (kMax h + 1) :=
  lt_partialSumS_sSup_succ (2 ^ h)

/-- Equivalence characterizing `kMax h`: `partialSumS k ≤ 2 ^ h ↔ k ≤ kMax h`. -/
theorem partialSumS_le_two_pow_iff {h k : ℕ} : partialSumS k ≤ 2 ^ h ↔ k ≤ kMax h :=
  partialSumS_le_iff_le_sSup

/-- Unique sandwich characterization of `kMax h`. -/
theorem eq_kMax_iff {h k : ℕ} :
    k = kMax h ↔ partialSumS k ≤ 2 ^ h ∧ 2 ^ h < partialSumS (k + 1) := by
  constructor
  · rintro rfl
    exact ⟨partialSumS_kMax_le h, two_pow_lt_partialSumS_kMax_succ h⟩
  · rintro ⟨hle, hgt⟩
    have hk1 : k ≤ kMax h := partialSumS_le_two_pow_iff.mp hle
    have hk2 : ¬ k + 1 ≤ kMax h := fun hge ↦ by
      have hle' := le_trans (partialSumS_mono hge) (partialSumS_kMax_le h)
      omega
    omega

/-- Monotonicity of `kMax`. -/
theorem kMax_mono : Monotone kMax := fun h₁ h₂ hh ↦
  partialSumS_le_two_pow_iff.mp
    (le_trans (partialSumS_kMax_le h₁) (Nat.pow_le_pow_right (by omega) hh))

@[simp]
theorem kMax_zero : kMax 0 = 0 := (eq_kMax_iff.mpr ⟨by simp, by simp⟩).symm

@[simp]
theorem kMax_one : kMax 1 = 0 := (eq_kMax_iff.mpr ⟨by simp, by simp⟩).symm

@[simp]
theorem kMax_two : kMax 2 = 0 := (eq_kMax_iff.mpr ⟨by simp, by simp⟩).symm

/-- Concrete threshold evaluation `k(5) = 8`. -/
theorem kMax_five : kMax 5 = 8 :=
  (eq_kMax_iff.mpr ⟨by rw [partialSumS_eight]; norm_num, by rw [partialSumS_nine]; norm_num⟩).symm

/-! ### Mersenne helpers, companion sequence `μ_i`, and list operations -/

private lemma mersenne_one_eq : mersenne 1 = 1 := by
  rw [mersenne_succ, mersenne_zero]

/-- Two-power lower bound `2 ^ i ≤ mersenne (i + 1)`. -/
theorem two_pow_le_mersenne_succ (i : ℕ) : 2 ^ i ≤ mersenne (i + 1) := by
  have h1 := succ_mersenne i
  have h2 := succ_mersenne (i + 1)
  have h3 := mersenne_succ i
  omega

/-- The length of `listA k` equals `mersenne k`. -/
theorem length_listA_eq_mersenne (k : ℕ) : (listA k).length = mersenne k := by
  have h := succ_mersenne k
  rw [length_listA]
  omega

/-- The auxiliary sequence `μ_i = 3 M_i + 2` (`= 2 ^ (i + 1) + 2 ^ i - 1`). -/
def muNum (i : ℕ) : ℕ :=
  3 * mersenne i + 2

theorem muNum_def (i : ℕ) : muNum i = 3 * mersenne i + 2 := by rfl

@[simp]
theorem muNum_zero : muNum 0 = 2 := by
  rw [muNum, mersenne_zero]

@[simp]
theorem muNum_one : muNum 1 = 5 := by
  rw [muNum, mersenne_one_eq]

/-- Binary-power expression `μ_i = 2 ^ (i + 1) + 2 ^ i - 1`. -/
theorem muNum_eq_two_pow (i : ℕ) : muNum i = 2 ^ (i + 1) + 2 ^ i - 1 := by
  have h1 := succ_mersenne i
  have h2 := succ_mersenne (i + 1)
  have h3 := mersenne_succ i
  rw [muNum]
  omega

/-- Recurrence `μ_{i+1} = 2 μ_i + 1`. -/
theorem muNum_succ (i : ℕ) : muNum (i + 1) = 2 * muNum i + 1 := by
  rw [muNum, mersenne_succ, muNum]
  ring

/-- Difference identity `μ_i - M_i = 2 ^ (i + 1)`. -/
@[simp]
theorem muNum_sub_mersenne (i : ℕ) : muNum i - mersenne i = 2 ^ (i + 1) := by
  have h1 := succ_mersenne i
  have h2 := succ_mersenne (i + 1)
  have h3 := mersenne_succ i
  rw [muNum]
  omega

/-- Lower bound `mersenne i ≤ muNum i`. -/
theorem mersenne_le_muNum (i : ℕ) : mersenne i ≤ muNum i := by
  rw [muNum]
  omega

/-- Strict monotonicity of `muNum`. -/
theorem muNum_strictMono : StrictMono muNum := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [muNum_succ]
  omega

/-- Monotonicity of `muNum`. -/
theorem muNum_mono : Monotone muNum :=
  muNum_strictMono.monotone

@[simp]
theorem muNum_le_iff {i j : ℕ} : muNum i ≤ muNum j ↔ i ≤ j :=
  muNum_strictMono.le_iff_le

@[simp]
theorem muNum_lt_iff {i j : ℕ} : muNum i < muNum j ↔ i < j :=
  muNum_strictMono.lt_iff_lt

/-- Lower bound `5 ≤ muNum i` for `1 ≤ i`. -/
theorem five_le_muNum {i : ℕ} (hi : 1 ≤ i) : 5 ≤ muNum i := by
  have hle : muNum 1 ≤ muNum i := muNum_mono hi
  have h1 : muNum 1 = 5 := muNum_one
  omega

/-- 1-indexed projection `P_k(L)` of a list of natural numbers (returning `0` out of range). -/
def listProj (k : ℕ) (L : List ℕ) : ℕ :=
  L.getD (k - 1) 0

theorem listProj_def (k : ℕ) (L : List ℕ) : listProj k L = L.getD (k - 1) 0 := by rfl

@[simp]
theorem listProj_nil (k : ℕ) : listProj k [] = 0 := by rfl

@[simp]
theorem listProj_one_cons (a : ℕ) (L : List ℕ) : listProj 1 (a :: L) = a := by rfl

/-- For `1 ≤ k ≤ L.length`, `listProj k L` agrees with the `(k - 1)`-th 0-indexed list entry. -/
theorem listProj_eq_getElem {k : ℕ} {L : List ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ L.length) :
    listProj k L = L[k - 1]'(by omega) := by
  rw [listProj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- Sum `σ(L)` of the entries of a list of natural numbers. -/
def listSum (L : List ℕ) : ℕ :=
  L.sum

theorem listSum_def (L : List ℕ) : listSum L = L.sum := by rfl

@[simp]
theorem listSum_nil : listSum [] = 0 := by rfl

@[simp]
theorem listSum_cons (a : ℕ) (L : List ℕ) : listSum (a :: L) = a + listSum L :=
  List.sum_cons

/-- Sum of a singleton list `[a]` is `a`. -/
theorem listSum_singleton (a : ℕ) : listSum [a] = a := by
  simp [listSum]

@[simp]
theorem listSum_append (L₁ L₂ : List ℕ) : listSum (L₁ ++ L₂) = listSum L₁ + listSum L₂ :=
  List.sum_append

@[simp]
theorem listSum_replicate (n a : ℕ) : listSum (List.replicate n a) = n * a := by
  simp [listSum]

/-- Scaling a list by `c` scales `listSum` by `c`. -/
theorem listSum_map_mul (c : ℕ) (L : List ℕ) : listSum (L.map (c * ·)) = c * listSum L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, listSum_cons, ih]
    ring

/-- Sum of `L` expressed as an indexed `Finset.range` sum. -/
theorem listSum_eq_sum_range (L : List ℕ) :
    listSum L = ∑ i ∈ Finset.range L.length, L.getD i 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [listSum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [add_comm]

/-- Left-shift `S(L)` of a list of natural numbers, dropping the head entry. -/
def listShift (L : List ℕ) : List ℕ :=
  L.tail

theorem listShift_def (L : List ℕ) : listShift L = L.tail := by rfl

@[simp]
theorem listShift_nil : listShift [] = [] := by rfl

@[simp]
theorem listShift_cons (a : ℕ) (L : List ℕ) : listShift (a :: L) = L := by rfl

@[simp]
theorem length_listShift (L : List ℕ) : (listShift L).length = L.length - 1 :=
  List.length_tail

/-- Left-shift commutes with `List.map`. -/
theorem listShift_map (f : ℕ → ℕ) (L : List ℕ) : listShift (L.map f) = (listShift L).map f := by
  cases L <;> rfl

/-- Decomposition `σ(L) = P_1(L) + σ(S(L))`. -/
theorem listSum_eq_listProj_one_add_listSum_listShift (L : List ℕ) :
    listSum L = listProj 1 L + listSum (listShift L) := by
  cases L <;> simp

/-- Right zero-padding `Pad_h(L)` of a list `L` to target length `h`. -/
def padRight (h : ℕ) (L : List ℕ) : List ℕ :=
  L ++ List.replicate (h - L.length) 0

theorem padRight_def (h : ℕ) (L : List ℕ) :
    padRight h L = L ++ List.replicate (h - L.length) 0 := by rfl

@[simp]
theorem padRight_zero (L : List ℕ) : padRight 0 L = L := by simp [padRight]

@[simp]
theorem padRight_nil (h : ℕ) : padRight h [] = List.replicate h 0 := by simp [padRight]

@[simp]
theorem padRight_length_self (L : List ℕ) : padRight L.length L = L := by simp [padRight]

/-- Length of `padRight h L` when `L.length ≤ h`. -/
@[simp]
theorem length_padRight_of_le {h : ℕ} {L : List ℕ} (hL : L.length ≤ h) :
    (padRight h L).length = h := by
  rw [padRight, List.length_append, List.length_replicate]
  omega

/-- General length formula for `padRight h L`. -/
theorem length_padRight (h : ℕ) (L : List ℕ) : (padRight h L).length = max h L.length := by
  rw [padRight, List.length_append, List.length_replicate]
  omega

@[simp]
theorem listSum_padRight (h : ℕ) (L : List ℕ) : listSum (padRight h L) = listSum L := by
  simp [padRight]

/-- Zero-default indexing `getD i 0` is invariant under right zero-padding. -/
theorem getD_padRight (h : ℕ) (L : List ℕ) (i : ℕ) : (padRight h L).getD i 0 = L.getD i 0 := by
  rw [padRight, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases lt_or_ge i L.length with hi | hi
  · rw [List.getElem?_append_left hi]
  · rw [List.getElem?_append_right hi, List.getElem?_eq_none hi, Option.getD_none,
      List.getElem?_replicate]
    split_ifs <;> rfl

@[simp]
theorem listProj_padRight (k h : ℕ) (L : List ℕ) : listProj k (padRight h L) = listProj k L :=
  getD_padRight h L (k - 1)

/-- Scaling by `c` commutes with `padRight` since `c * 0 = 0`. -/
theorem map_mul_padRight (c h : ℕ) (L : List ℕ) :
    (padRight h L).map (c * ·) = padRight h (L.map (c * ·)) := by
  simp [padRight, List.map_append, List.map_replicate]

/-- Left-shift satisfies `S(Pad_h(L)) = Pad_{h-1}(S(L))` for all `h` and `L`. -/
theorem listShift_padRight (h : ℕ) (L : List ℕ) :
    listShift (padRight h L) = padRight (h - 1) (listShift L) := by
  cases L with
  | nil =>
    cases h with
    | zero => simp
    | succ m => simp [listShift, padRight, List.replicate_succ]
  | cons a tail =>
    simp only [padRight, List.cons_append, listShift_cons, List.length_cons]
    congr 2
    omega

/-- Indexing into `padRight h L` below `L.length` recovers `L[i]`. -/
theorem getElem_padRight_of_lt {h : ℕ} {L : List ℕ} {i : ℕ} (hi : i < L.length)
    (hi' : i < (padRight h L).length := by rw [length_padRight]; omega) :
    (padRight h L)[i]'hi' = L[i]'hi := by
  simp only [padRight]
  exact List.getElem_append_left hi

/-- Indexing into `padRight h L` at or above `L.length` returns `0`. -/
theorem getElem_padRight_of_le {h : ℕ} {L : List ℕ} {i : ℕ} (hi : L.length ≤ i)
    (hi' : i < (padRight h L).length) :
    (padRight h L)[i]'hi' = 0 := by
  simp only [padRight] at hi' ⊢
  rw [List.getElem_append_right hi, List.getElem_replicate]

/-- Characterization of membership in `padRight h L`. -/
theorem mem_padRight_iff {x h : ℕ} {L : List ℕ} :
    x ∈ padRight h L ↔ x ∈ L ∨ (L.length < h ∧ x = 0) := by
  rw [padRight, List.mem_append, List.mem_replicate]
  constructor
  · rintro (hx | ⟨hne, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨by omega, rfl⟩
  · rintro (hx | ⟨hlt, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨by omega, rfl⟩

end Papers.arxiv_2109_07328
