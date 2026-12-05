module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Maximum-Weight Cyclic Independent Sets and Linear-Time Dynamic Programming

Dynamic programming algorithm for maximum-weight cyclic independent subsets of `Fin n`, modeling
Subsection 2.1 (``) and Remark `` of Ködmön
and Lángi (`arXiv:2101.03061`).

## Main declarations

* `IsCyclicIndep`, `IsLinearIndep`, `cyclicMaxIndepSum`,
  `sum_le_cyclicMaxIndepSum`, `exists_isCyclicIndep_sum_eq_cyclicMaxIndepSum`
* `weightAt`, `dpType1`, `dpType2`, `dpType1_one`,
  `dpType1_two`, `dpType1_three`, `dpType1_eq_max`, `dpType2_two`,
  `dpType2_three`, `dpType2_eq_max`, `dpType1_eq_sup`,
  `dpType2_eq_sup`, `cyclicMaxIndepSum_eq_max_dp`
* `dpPairStep`, `cyclicMaxIndepSumFast`,
  `cyclicMaxIndepSumFast_eq_cyclicMaxIndepSum`, `optimalCyclicIndep`,
  `isCyclicIndep_optimalCyclicIndep`, `sum_optimalCyclicIndep_eq`
* `AreaDecisionTree`, `AreaDecisionTree.solutions`,
  `optimalAreaDecisionTree`, `solutions_optimalAreaDecisionTree`
* `isCyclicIndep_example_five`, `sum_example_five`,
  `cyclicMaxIndepSum_example_five`, `optimalCyclicIndep_example_five`

## Source correspondence

* Subsection 2.1, `` (`IsCyclicIndep`,
  `cyclicMaxIndepSum`, `dpType1`, `dpType2`,
  `cyclicMaxIndepSum_eq_max_dp`, `cyclicMaxIndepSumFast`,
  `optimalCyclicIndep`).
* Subsection 2.1, `` (`AreaDecisionTree`,
  `optimalAreaDecisionTree`, `solutions_optimalAreaDecisionTree`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_03061

/-! ### 1. Cyclic and linear independent sets -/

section IndepDefs
variable {n : ℕ}

/-- A subset `S` of `Fin n` is cyclic independent if it contains no two cyclically consecutive
indices modulo `n`. -/
def IsCyclicIndep (S : Finset (Fin n)) : Prop := ∀ i ∈ S, finRotate n i ∉ S
lemma isCyclicIndep_def (S : Finset (Fin n)) :
    IsCyclicIndep S = ∀ i ∈ S, finRotate n i ∉ S := by rfl
@[simp, grind =] lemma isCyclicIndep_iff {S : Finset (Fin n)} :
    IsCyclicIndep S ↔ ∀ i ∈ S, finRotate n i ∉ S := Iff.rfl

/-- Decidability of `IsCyclicIndep`. -/
instance instDecidablePredIsCyclicIndep : DecidablePred (@IsCyclicIndep n) :=
  fun S ↦ inferInstanceAs (Decidable (∀ i ∈ S, finRotate n i ∉ S))

lemma isCyclicIndep_empty : IsCyclicIndep (∅ : Finset (Fin n)) := by simp

/-- Cyclic independence is downward closed under subset inclusion. -/
lemma isCyclicIndep_subset {S T : Finset (Fin n)} (hT : IsCyclicIndep T) (hST : S ⊆ T) :
    IsCyclicIndep S := fun i hi hrot ↦ hT i (hST hi) (hST hrot)

/-- A subset `S` of `Fin n` is linear independent (without wrap-around) if it contains no two
indices whose `ℕ`-values differ by `1`. -/
def IsLinearIndep (S : Finset (Fin n)) : Prop := ∀ i ∈ S, ∀ j ∈ S, i.val + 1 ≠ j.val
lemma isLinearIndep_def (S : Finset (Fin n)) :
    IsLinearIndep S = ∀ i ∈ S, ∀ j ∈ S, i.val + 1 ≠ j.val := by rfl
@[simp, grind =] lemma isLinearIndep_iff {S : Finset (Fin n)} :
    IsLinearIndep S ↔ ∀ i ∈ S, ∀ j ∈ S, i.val + 1 ≠ j.val := Iff.rfl

/-- Decidability of `IsLinearIndep`. -/
instance instDecidablePredIsLinearIndep : DecidablePred (@IsLinearIndep n) :=
  fun S ↦ inferInstanceAs (Decidable (∀ i ∈ S, ∀ j ∈ S, i.val + 1 ≠ j.val))

lemma isLinearIndep_empty : IsLinearIndep (∅ : Finset (Fin n)) := by simp

/-- Linear independence is downward closed under subset inclusion. -/
lemma isLinearIndep_subset {S T : Finset (Fin n)} (hT : IsLinearIndep T) (hST : S ⊆ T) :
    IsLinearIndep S := fun i hi j hj ↦ hT i (hST hi) j (hST hj)

private lemma finRotate_mk_eq_succ {i : ℕ} (hi : i + 1 < n) :
    finRotate n ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; exact finRotate_of_lt (by omega : i < m)
private lemma finRotate_last_eq_zero (hn : 1 ≤ n) :
    finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simpa using finRotate_last' (n := m)

/-- Every cyclic independent subset of `Fin n` is linear independent. -/
lemma IsCyclicIndep.isLinearIndep {S : Finset (Fin n)} (hS : IsCyclicIndep S) :
    IsLinearIndep S := fun i hi j hj hij ↦ by
  have hrot : finRotate n i = j := by
    conv_lhs => rw [← Fin.eta i i.isLt]
    rw [finRotate_mk_eq_succ (hij ▸ j.isLt)]; exact Fin.ext hij
  exact hS i hi (hrot ▸ hj)

private lemma isCyclicIndep_iff_isLinearIndep (hn : 2 ≤ n) {S : Finset (Fin n)} :
    IsCyclicIndep S ↔ IsLinearIndep S ∧ ¬ (⟨0, by omega⟩ ∈ S ∧ ⟨n - 1, by omega⟩ ∈ S) := by
  refine ⟨fun hS ↦ ⟨hS.isLinearIndep, fun ⟨h0, hlast⟩ ↦
    hS ⟨n - 1, by omega⟩ hlast (finRotate_last_eq_zero (by omega : 1 ≤ n) ▸ h0)⟩, ?_⟩
  rintro ⟨hlin, hwrap⟩ i hi hrot
  by_cases hilt : i.val + 1 < n
  · have hmk : finRotate n i = ⟨i.val + 1, hilt⟩ := by
      conv_lhs => rw [← Fin.eta i i.isLt]
      exact finRotate_mk_eq_succ hilt
    exact hlin i hi (finRotate n i) hrot (by simp [hmk])
  · have hival : i.val = n - 1 := by have := i.isLt; omega
    have hilast : i = ⟨n - 1, by omega⟩ := Fin.ext hival
    rw [hilast] at hi hrot; rw [finRotate_last_eq_zero (by omega)] at hrot
    exact hwrap ⟨hrot, hi⟩

/-- The finite family of all cyclic independent subsets of `Fin n`. -/
def cyclicIndepFinset (n : ℕ) : Finset (Finset (Fin n)) := Finset.univ.filter IsCyclicIndep
@[simp, grind =] lemma mem_cyclicIndepFinset {S : Finset (Fin n)} :
    S ∈ cyclicIndepFinset n ↔ IsCyclicIndep S := by simp [cyclicIndepFinset]
lemma cyclicIndepFinset_nonempty : (cyclicIndepFinset n).Nonempty := ⟨∅, by simp⟩

/-- Maximum weight `∑ i ∈ S, T i` over all cyclic independent subsets `S` of `Fin n`, denoted $A$
in Subsection 2.1. -/
noncomputable def cyclicMaxIndepSum (T : Fin n → ℝ) : ℝ :=
  (cyclicIndepFinset n).sup' cyclicIndepFinset_nonempty (fun S ↦ ∑ i ∈ S, T i)
lemma cyclicMaxIndepSum_def (T : Fin n → ℝ) :
    cyclicMaxIndepSum T =
      (cyclicIndepFinset n).sup' cyclicIndepFinset_nonempty (fun S ↦ ∑ i ∈ S, T i) := by rfl

/-- Every cyclic independent subset has weight sum at most `cyclicMaxIndepSum T`. -/
theorem sum_le_cyclicMaxIndepSum (T : Fin n → ℝ) {S : Finset (Fin n)} (hS : IsCyclicIndep S) :
    ∑ i ∈ S, T i ≤ cyclicMaxIndepSum T :=
  Finset.le_sup' (fun S ↦ ∑ i ∈ S, T i) (mem_cyclicIndepFinset.mpr hS)

/-- There exists a cyclic independent subset achieving `cyclicMaxIndepSum T`. -/
theorem exists_isCyclicIndep_sum_eq_cyclicMaxIndepSum (T : Fin n → ℝ) :
    ∃ S : Finset (Fin n), IsCyclicIndep S ∧ ∑ i ∈ S, T i = cyclicMaxIndepSum T := by
  obtain ⟨S, hSmem, hSeq⟩ :=
    Finset.exists_mem_eq_sup' cyclicIndepFinset_nonempty (fun S ↦ ∑ i ∈ S, T i)
  exact ⟨S, mem_cyclicIndepFinset.mp hSmem, hSeq.symm⟩

private lemma eq_empty_of_isCyclicIndep_le_one {S : Finset (Fin n)} (hn : n ≤ 1)
    (hS : IsCyclicIndep S) : S = ∅ := Finset.ext fun i ↦ by
  simp only [Finset.notMem_empty, iff_false]; intro hi
  have hn1 : n = 1 := by have := i.isLt; omega
  subst hn1; exact hS i hi ((Subsingleton.elim (finRotate 1 i) i).symm ▸ hi)
private lemma cyclicMaxIndepSum_eq_zero_of_le_one {T : Fin n → ℝ} (hn : n ≤ 1) :
    cyclicMaxIndepSum T = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun S hS ↦ by
    rw [eq_empty_of_isCyclicIndep_le_one hn (mem_cyclicIndepFinset.mp hS)]; simp)
    (by simpa using sum_le_cyclicMaxIndepSum T (isCyclicIndep_empty (n := n)))
end IndepDefs

/-! ### 2. Dynamic programming recurrences $A^1_k$ and $A^2_k$ -/

section DPRecurrences
variable {n : ℕ}

/-- Totalized lookup of `T` at index `k : ℕ`, returning `0` when `n ≤ k`. -/
def weightAt (T : Fin n → ℝ) (k : ℕ) : ℝ := if h : k < n then T ⟨k, h⟩ else 0
lemma weightAt_def (T : Fin n → ℝ) (k : ℕ) :
    weightAt T k = if h : k < n then T ⟨k, h⟩ else 0 := by rfl
@[simp, grind =] lemma weightAt_of_lt (T : Fin n → ℝ) {k : ℕ} (h : k < n) :
    weightAt T k = T ⟨k, h⟩ := dite_eq_left h
@[simp, grind =] lemma weightAt_of_ge (T : Fin n → ℝ) {k : ℕ} (h : n ≤ k) :
    weightAt T k = 0 := dite_eq_right (Nat.not_lt.mpr h)

private lemma weightAt_nonneg {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i) (k : ℕ) : 0 ≤ weightAt T k := by
  by_cases h : k < n <;> simp [h, Nat.le_of_not_lt, hT]

/-- Dynamic programming sequence $A^1_k$ for Type 1 subsets (`0 ∈ S`). -/
def dpType1 (T : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0 | 1 => weightAt T 0 | 2 => weightAt T 0 | 3 => weightAt T 0 + weightAt T 2
  | k + 4 => max (dpType1 T (k + 3)) (dpType1 T (k + 2) + weightAt T (k + 3))
lemma dpType1_def (T : Fin n → ℝ) (k : ℕ) :
    dpType1 T k = match k with
      | 0 => 0 | 1 => weightAt T 0 | 2 => weightAt T 0 | 3 => weightAt T 0 + weightAt T 2
      | m + 4 => max (dpType1 T (m + 3)) (dpType1 T (m + 2) + weightAt T (m + 3)) := by
  match k with | 0 | 1 | 2 | 3 | _ + 4 => rfl
@[simp, grind =] lemma dpType1_zero (T : Fin n → ℝ) : dpType1 T 0 = 0 := by rfl
/-- Base case $A^1_1 = T_1$ (`weightAt T 0`). -/
@[simp, grind =] theorem dpType1_one (T : Fin n → ℝ) : dpType1 T 1 = weightAt T 0 := by rfl
/-- Base case $A^1_2 = T_1$ (`weightAt T 0`). -/
@[simp, grind =] theorem dpType1_two (T : Fin n → ℝ) : dpType1 T 2 = weightAt T 0 := by rfl
/-- Base case $A^1_3 = T_1 + T_3$ (`weightAt T 0 + weightAt T 2`). -/
@[simp, grind =] theorem dpType1_three (T : Fin n → ℝ) :
    dpType1 T 3 = weightAt T 0 + weightAt T 2 := by rfl
@[simp, grind =] lemma dpType1_add_four (T : Fin n → ℝ) (k : ℕ) :
    dpType1 T (k + 4) = max (dpType1 T (k + 3)) (dpType1 T (k + 2) + weightAt T (k + 3)) := by rfl

/-- Recurrence $A^1_k = \max(A^1_{k-1}, A^1_{k-2} + T_k)$ for $4 \le k$. -/
theorem dpType1_eq_max (T : Fin n → ℝ) {k : ℕ} (hk : 4 ≤ k) :
    dpType1 T k = max (dpType1 T (k - 1)) (dpType1 T (k - 2) + weightAt T (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩; rfl

/-- Dynamic programming sequence $A^2_k$ for Type 2 subsets (`0 ∉ S`). -/
def dpType2 (T : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0 | 1 => 0 | 2 => weightAt T 1 | 3 => max (weightAt T 1) (weightAt T 2)
  | k + 4 => max (dpType2 T (k + 3)) (dpType2 T (k + 2) + weightAt T (k + 3))
lemma dpType2_def (T : Fin n → ℝ) (k : ℕ) :
    dpType2 T k = match k with
      | 0 => 0 | 1 => 0 | 2 => weightAt T 1 | 3 => max (weightAt T 1) (weightAt T 2)
      | m + 4 => max (dpType2 T (m + 3)) (dpType2 T (m + 2) + weightAt T (m + 3)) := by
  match k with | 0 | 1 | 2 | 3 | _ + 4 => rfl
@[simp, grind =] lemma dpType2_zero (T : Fin n → ℝ) : dpType2 T 0 = 0 := by rfl
@[simp, grind =] lemma dpType2_one (T : Fin n → ℝ) : dpType2 T 1 = 0 := by rfl
/-- Base case $A^2_2 = T_2$ (`weightAt T 1`). -/
@[simp, grind =] theorem dpType2_two (T : Fin n → ℝ) : dpType2 T 2 = weightAt T 1 := by rfl
/-- Base case $A^2_3 = \max(T_2, T_3)$ (`max (weightAt T 1) (weightAt T 2)`). -/
@[simp, grind =] theorem dpType2_three (T : Fin n → ℝ) :
    dpType2 T 3 = max (weightAt T 1) (weightAt T 2) := by rfl
@[simp, grind =] lemma dpType2_add_four (T : Fin n → ℝ) (k : ℕ) :
    dpType2 T (k + 4) = max (dpType2 T (k + 3)) (dpType2 T (k + 2) + weightAt T (k + 3)) := by rfl

/-- Recurrence $A^2_k = \max(A^2_{k-1}, A^2_{k-2} + T_k)$ for $4 \le k$. -/
theorem dpType2_eq_max (T : Fin n → ℝ) {k : ℕ} (hk : 4 ≤ k) :
    dpType2 T k = max (dpType2 T (k - 1)) (dpType2 T (k - 2) + weightAt T (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩; rfl

private lemma dpType1_succ_succ {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i) {k : ℕ} (hk : 1 ≤ k) :
    dpType1 T (k + 2) = max (dpType1 T (k + 1)) (dpType1 T k + weightAt T (k + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  cases m with
  | zero => exact (max_eq_right (le_add_of_nonneg_right (weightAt_nonneg hT 2))).symm
  | succ _ => rfl
private lemma dpType2_succ_succ {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i) (k : ℕ) :
    dpType2 T (k + 2) = max (dpType2 T (k + 1)) (dpType2 T k + weightAt T (k + 1)) := by
  match k with
  | 0 => simp only [dpType2_two, dpType2_one, dpType2_zero, zero_add]
         exact (max_eq_right (weightAt_nonneg hT 1)).symm
  | 1 => simp | _ + 2 => rfl
end DPRecurrences

/-! ### 3. Decision trees, witness reconstruction, and DP optimality -/

section DecisionTreeAndCorrectness
variable {n : ℕ}

/-- Candidate Type 1 subsets on `{0, …, k - 1}`: linear independent subsets containing `0`. -/
def type1Finset (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S ↦ IsLinearIndep S ∧ ⟨0, hn⟩ ∈ S ∧ ∀ i ∈ S, i.val < k
@[simp, grind =] lemma mem_type1Finset {hn : 1 ≤ n} {k : ℕ} {S : Finset (Fin n)} :
    S ∈ type1Finset n hn k ↔ IsLinearIndep S ∧ ⟨0, hn⟩ ∈ S ∧ ∀ i ∈ S, i.val < k := by
  simp [type1Finset]
lemma type1Finset_nonempty {hn : 1 ≤ n} {k : ℕ} (hk : 1 ≤ k) : (type1Finset n hn k).Nonempty :=
  ⟨{⟨0, hn⟩}, mem_type1Finset.mpr ⟨by simp [isLinearIndep_iff], by simp,
    fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hk⟩⟩

/-- Candidate Type 2 subsets on `{0, …, k - 1}`: linear independent subsets avoiding `0`. -/
def type2Finset (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S ↦ IsLinearIndep S ∧ ⟨0, hn⟩ ∉ S ∧ ∀ i ∈ S, i.val < k
@[simp, grind =] lemma mem_type2Finset {hn : 1 ≤ n} {k : ℕ} {S : Finset (Fin n)} :
    S ∈ type2Finset n hn k ↔ IsLinearIndep S ∧ ⟨0, hn⟩ ∉ S ∧ ∀ i ∈ S, i.val < k := by
  simp [type2Finset]
lemma type2Finset_nonempty (hn : 1 ≤ n) (k : ℕ) : (type2Finset n hn k).Nonempty := ⟨∅, by simp⟩

private lemma step_cand_iff {P0 : Finset (Fin n) → Prop}
    (hP0 : ∀ {S : Finset (Fin n)} {m : ℕ} (hm : m + 2 < n), P0 (insert ⟨m + 2, hm⟩ S) ↔ P0 S)
    {m : ℕ} (hm : m + 2 < n) {S : Finset (Fin n)} :
    (IsLinearIndep S ∧ P0 S ∧ ∀ i ∈ S, i.val < m + 3) ↔
      (⟨m + 2, hm⟩ ∉ S ∧ IsLinearIndep S ∧ P0 S ∧ ∀ i ∈ S, i.val < m + 2) ∨
      (∃ S' : Finset (Fin n), (IsLinearIndep S' ∧ P0 S' ∧ ∀ i ∈ S', i.val < m + 1) ∧
        ⟨m + 2, hm⟩ ∉ S' ∧ S = insert ⟨m + 2, hm⟩ S') := by
  constructor
  · rintro ⟨hlin, hp0, hlt⟩
    by_cases hlast : (⟨m + 2, hm⟩ : Fin n) ∈ S
    · refine Or.inr ⟨S.erase ⟨m + 2, hm⟩, ⟨isLinearIndep_subset hlin (Finset.erase_subset _ _),
        by rwa [← hP0 hm, Finset.insert_erase hlast], fun i hi ↦ ?_⟩,
        Finset.notMem_erase _ _, (Finset.insert_erase hlast).symm⟩
      obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi; have hilt := hlt i hiS
      have h1 : i.val ≠ m + 2 := fun h ↦ hne (Fin.ext (by simpa using h))
      have h2 : i.val + 1 ≠ m + 2 := by simpa using hlin i hiS ⟨m + 2, hm⟩ hlast
      omega
    · refine Or.inl ⟨hlast, hlin, hp0, fun i hi ↦ ?_⟩
      have hi3 := hlt i hi
      have hine : i.val ≠ m + 2 := fun h ↦
        hlast ((Fin.ext (show i.val = (⟨m + 2, hm⟩ : Fin n).val from h)) ▸ hi)
      omega
  · rintro (⟨-, hlin, hp0, hlt⟩ | ⟨S', ⟨hlin', hp0', hlt'⟩, -, rfl⟩)
    · exact ⟨hlin, hp0, fun i hi ↦ by have := hlt i hi; omega⟩
    · refine ⟨fun i hi j hj hij ↦ ?_, (hP0 hm).mpr hp0', fun i hi ↦ ?_⟩
      · simp only [Finset.mem_insert] at hi hj
        rcases hi with rfl | hi <;> rcases hj with rfl | hj
        · exact Nat.succ_ne_self _ hij
        · have := hlt' j hj; exact absurd hij (by dsimp; omega)
        · have := hlt' i hi; exact absurd hij (by dsimp; omega)
        · exact hlin' i hi j hj hij
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · dsimp; omega
        · have := hlt' i hi; omega

private lemma eq_singleton_zero_of_type1_le_two {hn : 1 ≤ n} {k : ℕ} (hk : k ≤ 2)
    {S : Finset (Fin n)} (hS : S ∈ type1Finset n hn k) : S = {⟨0, hn⟩} := by
  rcases mem_type1Finset.mp hS with ⟨hlin, h0S, hlt⟩; ext i; simp only [Finset.mem_singleton]
  refine ⟨fun hi ↦ Fin.ext ?_, fun h ↦ h ▸ h0S⟩
  have hik := hlt i hi; have hne1 : i.val ≠ 1 := fun h1 ↦ hlin ⟨0, hn⟩ h0S i hi (by dsimp; omega)
  dsimp; omega

private lemma mem_type2Finset_two_iff {hn : 1 ≤ n} (h1lt : 1 < n) {S : Finset (Fin n)} :
    S ∈ type2Finset n hn 2 ↔ S = ∅ ∨ S = {⟨1, h1lt⟩} := by
  constructor
  · intro hS; rcases mem_type2Finset.mp hS with ⟨-, h0S, hlt⟩
    have h0ne : ∀ i ∈ S, i.val ≠ 0 := fun i hi h ↦
      h0S ((Fin.ext (show i.val = (⟨0, hn⟩ : Fin n).val from h)) ▸ hi)
    by_cases h1S : (⟨1, h1lt⟩ : Fin n) ∈ S
    · right; ext i; simp only [Finset.mem_singleton]
      exact ⟨fun hi ↦ Fin.ext (by have := hlt i hi; have := h0ne i hi; dsimp; omega), (· ▸ h1S)⟩
    · left; ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
      exact h1S ((Fin.ext (show i.val = (⟨1, h1lt⟩ : Fin n).val by
        have := hlt i hi; have := h0ne i hi; dsimp; omega)) ▸ hi)
  · rintro (rfl | rfl)
    · simp
    · exact mem_type2Finset.mpr ⟨by simp [isLinearIndep_iff], by simp [Fin.ext_iff],
        fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; dsimp; omega⟩

/-- Decision tree compactly representing a family of vertex-index subsets of `Fin n` without
enumerating exponentially many branches (``). -/
inductive AreaDecisionTree (n : ℕ) : Type
  /-- Empty-set leaf `{∅}`. -/ | leaf : AreaDecisionTree n
  /-- Include index `i` in every subset represented by `child`. -/
  | include (i : Fin n) (child : AreaDecisionTree n) : AreaDecisionTree n
  /-- Union of two optimal decision subtrees when ties occur. -/
  | branch (left right : AreaDecisionTree n) : AreaDecisionTree n

/-- Family of subsets of `Fin n` represented by an `AreaDecisionTree n`. -/
def AreaDecisionTree.solutions : AreaDecisionTree n → Finset (Finset (Fin n))
  | .leaf => {∅} | .include i child => child.solutions.image (insert i)
  | .branch left right => left.solutions ∪ right.solutions
lemma AreaDecisionTree.solutions_def (t : AreaDecisionTree n) :
    t.solutions = match t with
      | .leaf => {∅} | .include i child => child.solutions.image (insert i)
      | .branch left right => left.solutions ∪ right.solutions := by cases t <;> rfl
@[simp, grind =] lemma AreaDecisionTree.solutions_leaf :
    (AreaDecisionTree.leaf : AreaDecisionTree n).solutions = {∅} := by rfl
@[simp, grind =] lemma AreaDecisionTree.solutions_include (i : Fin n) (c : AreaDecisionTree n) :
    (AreaDecisionTree.include i c).solutions = c.solutions.image (insert i) := by rfl
@[simp, grind =] lemma AreaDecisionTree.solutions_branch (l r : AreaDecisionTree n) :
    (AreaDecisionTree.branch l r).solutions = l.solutions ∪ r.solutions := by rfl

/-- Leftmost optimal subset extracted in linear height from an `AreaDecisionTree n`. -/
def AreaDecisionTree.firstSolution : AreaDecisionTree n → Finset (Fin n)
  | .leaf => ∅ | .include i child => insert i child.firstSolution
  | .branch left _ => left.firstSolution

private lemma AreaDecisionTree.firstSolution_mem_solutions (t : AreaDecisionTree n) :
    t.firstSolution ∈ t.solutions := by
  induction t with
  | leaf => simp [firstSolution]
  | «include» _ child ih => exact Finset.mem_image.mpr ⟨child.firstSolution, ih, rfl⟩
  | branch _ _ ih => exact Finset.mem_union_left _ ih

/-- Tie-preserving decision-tree combination of two candidate branches with values `v₁`, `v₂`. -/
noncomputable def chooseBranchTree (v₁ v₂ : ℝ) (t₁ t₂ : AreaDecisionTree n) : AreaDecisionTree n :=
  if v₁ < v₂ then t₂ else if v₂ < v₁ then t₁ else .branch t₁ t₂

/-- Decision-tree builder for all optimal Type 1 subsets on `{0, …, k - 1}` from `dpType1 T`. -/
noncomputable def type1DecisionTree (T : Fin n → ℝ) (hn : 1 ≤ n) : ℕ → AreaDecisionTree n
  | 0 => .leaf | 1 => .include ⟨0, hn⟩ .leaf | 2 => .include ⟨0, hn⟩ .leaf
  | m + 3 => if h : m + 2 < n then
      chooseBranchTree (dpType1 T (m + 2)) (dpType1 T (m + 1) + T ⟨m + 2, h⟩)
        (type1DecisionTree T hn (m + 2)) (.include ⟨m + 2, h⟩ (type1DecisionTree T hn (m + 1)))
    else .leaf

/-- Decision-tree builder for all optimal Type 2 subsets on `{0, …, k - 1}` from `dpType2 T`. -/
noncomputable def type2DecisionTree (T : Fin n → ℝ) : ℕ → AreaDecisionTree n
  | 0 => .leaf | 1 => .leaf
  | 2 => if h : 1 < n then chooseBranchTree 0 (T ⟨1, h⟩) .leaf (.include ⟨1, h⟩ .leaf) else .leaf
  | m + 3 => if h : m + 2 < n then
      chooseBranchTree (dpType2 T (m + 2)) (dpType2 T (m + 1) + T ⟨m + 2, h⟩)
        (type2DecisionTree T (m + 2)) (.include ⟨m + 2, h⟩ (type2DecisionTree T (m + 1)))
    else .leaf

/-- Decision tree of all optimal cyclic independent subsets of `Fin n` reconstructed from the DP
tables `dpType1 T` and `dpType2 T` (``). -/
noncomputable def optimalAreaDecisionTree (T : Fin n → ℝ) : AreaDecisionTree n :=
  if hn : 2 ≤ n then
    chooseBranchTree (dpType1 T (n - 1)) (dpType2 T n)
      (type1DecisionTree T (by omega) (n - 1)) (type2DecisionTree T n)
  else .leaf
lemma optimalAreaDecisionTree_def (T : Fin n → ℝ) :
    optimalAreaDecisionTree T = if hn : 2 ≤ n then
      chooseBranchTree (dpType1 T (n - 1)) (dpType2 T n)
        (type1DecisionTree T (by omega) (n - 1)) (type2DecisionTree T n)
    else .leaf := by rfl

private lemma mem_solutions_include_leaf {i : Fin n} {S : Finset (Fin n)} :
    S ∈ (AreaDecisionTree.include i .leaf).solutions ↔ S = {i} := by
  simp [AreaDecisionTree.solutions_include, AreaDecisionTree.solutions_leaf]

private lemma chooseBranchTree_iff {P₁ P₂ : Prop} {v₁ v₂ s : ℝ} {t₁ t₂ : AreaDecisionTree n}
    {S : Finset (Fin n)} (hs₁ : P₁ → s ≤ v₁) (hs₂ : P₂ → s ≤ v₂)
    (ht₁ : S ∈ t₁.solutions ↔ P₁ ∧ s = v₁) (ht₂ : S ∈ t₂.solutions ↔ P₂ ∧ s = v₂) :
    S ∈ (chooseBranchTree v₁ v₂ t₁ t₂).solutions ↔ (P₁ ∨ P₂) ∧ s = max v₁ v₂ := by
  rw [chooseBranchTree]; split_ifs with h12 h21
  · rw [ht₂, max_eq_right h12.le]
    exact ⟨fun ⟨h2, hs⟩ ↦ ⟨Or.inr h2, hs⟩,
      fun ⟨hor, hs⟩ ↦ ⟨hor.elim (fun h1 ↦ by linarith [hs₁ h1]) id, hs⟩⟩
  · rw [ht₁, max_eq_left h21.le]
    exact ⟨fun ⟨h1, hs⟩ ↦ ⟨Or.inl h1, hs⟩,
      fun ⟨hor, hs⟩ ↦ ⟨hor.elim id (fun h2 ↦ by linarith [hs₂ h2]), hs⟩⟩
  · have heq : v₁ = v₂ := by linarith
    rw [AreaDecisionTree.solutions_branch, Finset.mem_union, ht₁, ht₂, ← heq, max_self]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, hs⟩ ↦ ⟨Or.inl h1, hs⟩) (fun ⟨h2, hs⟩ ↦ ⟨Or.inr h2, hs⟩),
      fun ⟨hor, hs⟩ ↦ hor.elim (fun h1 ↦ Or.inl ⟨h1, hs⟩) (fun h2 ↦ Or.inr ⟨h2, hs⟩)⟩

private lemma dp_tree_ind {T : Fin n → ℝ} {C : ℕ → Finset (Finset (Fin n))} {dp : ℕ → ℝ}
    {tree : ℕ → AreaDecisionTree n}
    (hbase1 : (∀ S ∈ C 1, ∑ i ∈ S, T i ≤ dp 1) ∧
      ∀ S, S ∈ (tree 1).solutions ↔ S ∈ C 1 ∧ ∑ i ∈ S, T i = dp 1)
    (hbase2 : 2 ≤ n → (∀ S ∈ C 2, ∑ i ∈ S, T i ≤ dp 2) ∧
      ∀ S, S ∈ (tree 2).solutions ↔ S ∈ C 2 ∧ ∑ i ∈ S, T i = dp 2)
    (hstep : ∀ {m} (hm : m + 2 < n) {S}, S ∈ C (m + 3) ↔ (⟨m + 2, hm⟩ ∉ S ∧ S ∈ C (m + 2)) ∨
      (∃ S' ∈ C (m + 1), ⟨m + 2, hm⟩ ∉ S' ∧ S = insert ⟨m + 2, hm⟩ S'))
    (hb : ∀ {k} {S}, S ∈ C k → ∀ i ∈ S, i.val < k)
    (hrec : ∀ {m} (hm : m + 2 < n), dp (m + 3) = max (dp (m + 2)) (dp (m + 1) + T ⟨m + 2, hm⟩))
    (htree : ∀ {m} (hm : m + 2 < n), tree (m + 3) =
      chooseBranchTree (dp (m + 2)) (dp (m + 1) + T ⟨m + 2, hm⟩)
        (tree (m + 2)) (.include ⟨m + 2, hm⟩ (tree (m + 1)))) :
    ∀ k, 1 ≤ k → k ≤ n → (∀ S ∈ C k, ∑ i ∈ S, T i ≤ dp k) ∧
      ∀ S, S ∈ (tree k).solutions ↔ S ∈ C k ∧ ∑ i ∈ S, T i = dp k := by
  intro k hk hkn; induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => omega | 1 => exact hbase1 | 2 => exact hbase2 hkn
    | m + 3 =>
      have hm : m + 2 < n := by omega
      obtain ⟨hub1, hsol1⟩ := ih (m + 2) (by omega) (by omega) (by omega)
      obtain ⟨hub2, hsol2⟩ := ih (m + 1) (by omega) (by omega) (by omega)
      have hb1 : ∀ S ∈ C (m + 2), ⟨m + 2, hm⟩ ∉ S := fun _ hS h ↦ by
        have := hb hS _ h; dsimp at this; omega
      have hb2 : ∀ S ∈ C (m + 1), ⟨m + 2, hm⟩ ∉ S := fun _ hS h ↦ by
        have := hb hS _ h; dsimp at this; omega
      refine ⟨fun S hS ↦ ?_, fun S ↦ ?_⟩
      · rw [hrec hm]
        rcases (hstep hm).mp hS with ⟨-, hSp⟩ | ⟨S', hS'm, hnot, rfl⟩
        · exact (hub1 S hSp).trans (le_max_left _ _)
        · rw [Finset.sum_insert hnot, add_comm]
          linarith [hub2 S' hS'm, le_max_right (dp (m + 2)) (dp (m + 1) + T ⟨m + 2, hm⟩)]
      · have hinc : S ∈ (AreaDecisionTree.include ⟨m + 2, hm⟩ (tree (m + 1))).solutions ↔
            (∃ S' ∈ C (m + 1), ⟨m + 2, hm⟩ ∉ S' ∧ S = insert ⟨m + 2, hm⟩ S') ∧
            ∑ i ∈ S, T i = dp (m + 1) + T ⟨m + 2, hm⟩ := by
          simp only [AreaDecisionTree.solutions_include, Finset.mem_image]; constructor
          · rintro ⟨S', hso, rfl⟩; obtain ⟨hS'm, hS's⟩ := (hsol2 S').mp hso
            exact ⟨⟨S', hS'm, hb2 S' hS'm, rfl⟩,
              by rw [Finset.sum_insert (hb2 S' hS'm), hS's, add_comm]⟩
          · rintro ⟨⟨S', hS'm, hnot, rfl⟩, hsum⟩; rw [Finset.sum_insert hnot, add_comm] at hsum
            exact ⟨S', (hsol2 S').mpr ⟨hS'm, by linarith⟩, rfl⟩
        have hskp : S ∈ (tree (m + 2)).solutions ↔
            (⟨m + 2, hm⟩ ∉ S ∧ S ∈ C (m + 2)) ∧ ∑ i ∈ S, T i = dp (m + 2) := by
          rw [hsol1 S]
          exact ⟨fun ⟨hSm, hs⟩ ↦ ⟨⟨hb1 S hSm, hSm⟩, hs⟩, fun ⟨⟨_, hSm⟩, hs⟩ ↦ ⟨hSm, hs⟩⟩
        rw [htree hm, hstep hm, hrec hm]
        exact chooseBranchTree_iff (fun ⟨_, hSp⟩ ↦ hub1 S hSp)
          (fun ⟨S', hS'm, hnot, heq⟩ ↦ by rw [heq, Finset.sum_insert hnot]; linarith [hub2 S' hS'm])
          hskp hinc

private lemma dpType1_tree_spec {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i) (hn : 1 ≤ n) :
    ∀ k, 1 ≤ k → k ≤ n → (∀ S ∈ type1Finset n hn k, ∑ i ∈ S, T i ≤ dpType1 T k) ∧
      ∀ S, S ∈ (type1DecisionTree T hn k).solutions ↔
        S ∈ type1Finset n hn k ∧ ∑ i ∈ S, T i = dpType1 T k := by
  have hb (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hd : dpType1 T k = T ⟨0, hn⟩)
      (ht : type1DecisionTree T hn k = .include ⟨0, hn⟩ .leaf) :
      (∀ S ∈ type1Finset n hn k, ∑ i ∈ S, T i ≤ dpType1 T k) ∧
        ∀ S, S ∈ (type1DecisionTree T hn k).solutions ↔
          S ∈ type1Finset n hn k ∧ ∑ i ∈ S, T i = dpType1 T k :=
    ⟨fun S hS ↦ by rw [eq_singleton_zero_of_type1_le_two hk2 hS, Finset.sum_singleton, hd],
      fun S ↦ by
        rw [ht, mem_solutions_include_leaf, hd]
        exact ⟨fun h ↦ h ▸ ⟨mem_type1Finset.mpr ⟨by simp [isLinearIndep_iff], by simp,
          fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hk1⟩, Finset.sum_singleton _ _⟩,
          fun ⟨hS, _⟩ ↦ eq_singleton_zero_of_type1_le_two hk2 hS⟩⟩
  exact dp_tree_ind (hb 1 (le_refl 1) (by omega) (by simp [weightAt_of_lt T hn]) rfl)
    (fun _ ↦ hb 2 (by omega) (le_refl 2) (by simp [weightAt_of_lt T hn]) rfl)
    (fun hm ↦ by simp only [mem_type1Finset]
                 exact step_cand_iff (P0 := fun S ↦ ⟨0, hn⟩ ∈ S)
                   (fun {S m'} hm' ↦ ⟨fun h ↦ (Finset.mem_insert.mp h).resolve_left
                     (by simp [Fin.ext_iff]), Finset.mem_insert_of_mem⟩) hm)
    (fun hS ↦ (mem_type1Finset.mp hS).2.2)
    (fun hm ↦ by rw [dpType1_succ_succ hT (by omega), weightAt_of_lt T hm])
    (fun hm ↦ by simp [type1DecisionTree, hm])

private lemma dpType2_tree_spec {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i) (hn : 1 ≤ n) :
    ∀ k, 1 ≤ k → k ≤ n → (∀ S ∈ type2Finset n hn k, ∑ i ∈ S, T i ≤ dpType2 T k) ∧
      ∀ S, S ∈ (type2DecisionTree T k).solutions ↔
        S ∈ type2Finset n hn k ∧ ∑ i ∈ S, T i = dpType2 T k := by
  have hemp : ∀ S ∈ type2Finset n hn 1, S = ∅ := fun S hS ↦ by
    rcases mem_type2Finset.mp hS with ⟨-, h0S, hlt⟩
    ext i; simp only [Finset.notMem_empty, iff_false]
    exact fun hi ↦ h0S (Fin.ext (show i.val = (⟨0, hn⟩ : Fin n).val by
      have := hlt i hi; dsimp; omega) ▸ hi)
  refine dp_tree_ind ⟨fun S hS ↦ by simp [hemp S hS], fun S ↦ ?_⟩
    (fun h2n ↦ ⟨fun S hS ↦ ?_, fun S ↦ ?_⟩)
    (fun hm ↦ by simp only [mem_type2Finset]
                 exact step_cand_iff (P0 := fun S ↦ ⟨0, hn⟩ ∉ S)
                   (fun {S m'} hm' ↦ ⟨fun h h0 ↦ h (Finset.mem_insert_of_mem h0), fun h h0 ↦ by
                     rcases Finset.mem_insert.mp h0 with heq | hmem
                     · exact absurd (congrArg Fin.val heq) (by dsimp; omega)
                     · exact h hmem⟩) hm)
    (fun hS ↦ (mem_type2Finset.mp hS).2.2)
    (fun hm ↦ by rw [dpType2_succ_succ hT _, weightAt_of_lt T hm])
    (fun hm ↦ by simp [type2DecisionTree, hm])
  · simp only [type2DecisionTree, AreaDecisionTree.solutions_leaf, Finset.mem_singleton,
      dpType2_one]
    exact ⟨fun h ↦ h ▸ ⟨by simp, by simp⟩, fun ⟨hS, _⟩ ↦ hemp S hS⟩
  · rcases (mem_type2Finset_two_iff h2n).mp hS with rfl | rfl <;>
      simp [dpType2_two, weightAt_of_lt T h2n, hT]
  · have h1lt : 1 < n := h2n
    rw [type2DecisionTree, dite_eq_left h1lt, dpType2_two, weightAt_of_lt T h1lt,
      mem_type2Finset_two_iff h1lt]
    conv_rhs => rw [← max_eq_right (hT ⟨1, h1lt⟩)]
    exact chooseBranchTree_iff (P₁ := S = ∅) (P₂ := S = {⟨1, h1lt⟩})
      (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      (by simp only [AreaDecisionTree.solutions_leaf, Finset.mem_singleton]
          exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun ⟨h, _⟩ ↦ h⟩)
      (by rw [mem_solutions_include_leaf]
          exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun ⟨h, _⟩ ↦ h⟩)

/-- For `1 ≤ k ≤ n - 1` and nonnegative weights `T`, `dpType1 T k` equals the maximum weight sum
over Type 1 subsets on `{0, …, k - 1}`. -/
theorem dpType1_eq_sup {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i) (hn : 2 ≤ n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    dpType1 T k =
      (type1Finset n (by omega) k).sup' (type1Finset_nonempty hk1) (fun S ↦ ∑ i ∈ S, T i) := by
  obtain ⟨hub, hsol⟩ := dpType1_tree_spec hT (by omega) k hk1 (by omega)
  obtain ⟨hmem, hsum⟩ := (hsol _).mp (AreaDecisionTree.firstSolution_mem_solutions _)
  exact le_antisymm (hsum ▸ Finset.le_sup' (fun S ↦ ∑ i ∈ S, T i) hmem) (Finset.sup'_le _ _ hub)

/-- For `2 ≤ k ≤ n` and nonnegative weights `T`, `dpType2 T k` equals the maximum weight sum over
Type 2 subsets on `{0, …, k - 1}`. -/
theorem dpType2_eq_sup {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i) (hn : 2 ≤ n)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    dpType2 T k =
      (type2Finset n (by omega) k).sup' (type2Finset_nonempty (by omega) k)
        (fun S ↦ ∑ i ∈ S, T i) := by
  obtain ⟨hub, hsol⟩ := dpType2_tree_spec hT (by omega) k (by omega) hkn
  obtain ⟨hmem, hsum⟩ := (hsol _).mp (AreaDecisionTree.firstSolution_mem_solutions _)
  exact le_antisymm (hsum ▸ Finset.le_sup' (fun S ↦ ∑ i ∈ S, T i) hmem) (Finset.sup'_le _ _ hub)

private lemma mem_cyclicIndepFinset_iff_type1_or_type2 (hn : 2 ≤ n) {S : Finset (Fin n)} :
    IsCyclicIndep S ↔ S ∈ type1Finset n (by omega) (n - 1) ∨ S ∈ type2Finset n (by omega) n := by
  rw [isCyclicIndep_iff_isLinearIndep hn, mem_type1Finset, mem_type2Finset]
  constructor
  · rintro ⟨hlin, hwrap⟩
    by_cases h0 : (⟨0, by omega⟩ : Fin n) ∈ S
    · refine Or.inl ⟨hlin, h0, fun i hi ↦ ?_⟩
      have hilt := i.isLt
      have hine : i.val ≠ n - 1 := fun h ↦
        hwrap ⟨h0, (Fin.ext (show i.val = (⟨n - 1, by omega⟩ : Fin n).val from h)) ▸ hi⟩
      omega
    · exact Or.inr ⟨hlin, h0, fun i _ ↦ i.isLt⟩
  · rintro (⟨hlin, h0, hlt⟩ | ⟨hlin, h0, -⟩)
    · exact ⟨hlin, fun hboth ↦ by have hlb := hlt _ hboth.2; dsimp at hlb; omega⟩
    · exact ⟨hlin, fun hboth ↦ h0 hboth.1⟩

/-- Main DP correctness theorem (``): for `2 ≤ n` and nonnegative
weights `T`, the maximum cyclic independent weight sum equals
`max (dpType1 T (n - 1)) (dpType2 T n)`. -/
theorem cyclicMaxIndepSum_eq_max_dp {T : Fin n → ℝ} (hn : 2 ≤ n) (hT : ∀ i, 0 ≤ T i) :
    cyclicMaxIndepSum T = max (dpType1 T (n - 1)) (dpType2 T n) := by
  obtain ⟨hub1, hsol1⟩ := dpType1_tree_spec hT (by omega) (n - 1) (by omega) (by omega)
  obtain ⟨hub2, hsol2⟩ := dpType2_tree_spec hT (by omega) n (by omega) le_rfl
  obtain ⟨hS₁mem, hS₁sum⟩ := (hsol1 _).mp (AreaDecisionTree.firstSolution_mem_solutions _)
  obtain ⟨hS₂mem, hS₂sum⟩ := (hsol2 _).mp (AreaDecisionTree.firstSolution_mem_solutions _)
  refine le_antisymm (Finset.sup'_le _ _ fun S hS ↦ ?_) (max_le
    (hS₁sum ▸ sum_le_cyclicMaxIndepSum T
      ((mem_cyclicIndepFinset_iff_type1_or_type2 hn).mpr (Or.inl hS₁mem)))
    (hS₂sum ▸ sum_le_cyclicMaxIndepSum T
      ((mem_cyclicIndepFinset_iff_type1_or_type2 hn).mpr (Or.inr hS₂mem))))
  exact ((mem_cyclicIndepFinset_iff_type1_or_type2 hn).mp (mem_cyclicIndepFinset.mp hS)).elim
    (fun h1 ↦ (hub1 S h1).trans (le_max_left _ _)) (fun h2 ↦ (hub2 S h2).trans (le_max_right _ _))

/-- Exact characterization of the decision-tree output (``): for
nonnegative weights `T`, `(optimalAreaDecisionTree T).solutions` contains precisely the cyclic
independent subsets of `Fin n` whose weight sum equals `cyclicMaxIndepSum T`. -/
theorem solutions_optimalAreaDecisionTree {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i)
    (S : Finset (Fin n)) :
    S ∈ (optimalAreaDecisionTree T).solutions ↔
      IsCyclicIndep S ∧ ∑ i ∈ S, T i = cyclicMaxIndepSum T := by
  rw [optimalAreaDecisionTree_def]; split_ifs with hn
  · obtain ⟨hub1, hsol1⟩ := dpType1_tree_spec hT (by omega) (n - 1) (by omega) (by omega)
    obtain ⟨hub2, hsol2⟩ := dpType2_tree_spec hT (by omega) n (by omega) le_rfl
    rw [cyclicMaxIndepSum_eq_max_dp hn hT, mem_cyclicIndepFinset_iff_type1_or_type2 hn]
    exact chooseBranchTree_iff (hub1 S) (hub2 S) (hsol1 S) (hsol2 S)
  · have hn1 : n ≤ 1 := by omega
    simp only [AreaDecisionTree.solutions_leaf, Finset.mem_singleton,
      cyclicMaxIndepSum_eq_zero_of_le_one (T := T) hn1]
    exact ⟨fun h ↦ h ▸ ⟨isCyclicIndep_empty, by simp⟩,
      fun ⟨hS, _⟩ ↦ eq_empty_of_isCyclicIndep_le_one hn1 hS⟩

/-- Optimal cyclic independent subset of `Fin n` extracted as the canonical branch of
`optimalAreaDecisionTree T`. -/
noncomputable def optimalCyclicIndep (T : Fin n → ℝ) : Finset (Fin n) :=
  (optimalAreaDecisionTree T).firstSolution
lemma optimalCyclicIndep_def (T : Fin n → ℝ) :
    optimalCyclicIndep T = (optimalAreaDecisionTree T).firstSolution := by rfl

/-- The subset returned by `optimalCyclicIndep T` is cyclic independent for nonnegative weights. -/
theorem isCyclicIndep_optimalCyclicIndep {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i) :
    IsCyclicIndep (optimalCyclicIndep T) :=
  ((solutions_optimalAreaDecisionTree hT _).mp (AreaDecisionTree.firstSolution_mem_solutions _)).1

/-- The subset returned by `optimalCyclicIndep T` achieves `cyclicMaxIndepSum T` for nonnegative
weights. -/
theorem sum_optimalCyclicIndep_eq {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i) :
    ∑ i ∈ optimalCyclicIndep T, T i = cyclicMaxIndepSum T :=
  ((solutions_optimalAreaDecisionTree hT _).mp (AreaDecisionTree.firstSolution_mem_solutions _)).2
end DecisionTreeAndCorrectness

/-! ### 4. Single-pass $O(n)$ iterative evaluation (`cyclicMaxIndepSumFast`) -/

section LinearTimeAlgorithm
variable {n : ℕ}

/-- One $O(1)$ linear-DP transition mapping `(dp(k), dp(k + 1))` to `(dp(k + 1), dp(k + 2))` using
weight `w`. -/
def dpPairStep (state : ℝ × ℝ) (w : ℝ) : ℝ × ℝ := (state.2, max state.2 (state.1 + w))
lemma dpPairStep_def (state : ℝ × ℝ) (w : ℝ) :
    dpPairStep state w = (state.2, max state.2 (state.1 + w)) := by rfl
@[simp, grind =] lemma dpPairStep_fst (s : ℝ × ℝ) (w : ℝ) : (dpPairStep s w).1 = s.2 := by rfl
@[simp, grind =] lemma dpPairStep_snd (s : ℝ × ℝ) (w : ℝ) :
    (dpPairStep s w).2 = max s.2 (s.1 + w) := by rfl

/-- Single-pass iteration computing `(dpType1 T (m + 1), dpType1 T (m + 2))` in `m` steps. -/
def dpType1Iter (T : Fin n → ℝ) : ℕ → ℝ × ℝ
  | 0 => (weightAt T 0, weightAt T 0) | m + 1 => dpPairStep (dpType1Iter T m) (weightAt T (m + 2))
private lemma dpType1Iter_eq {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i) (m : ℕ) :
    dpType1Iter T m = (dpType1 T (m + 1), dpType1 T (m + 2)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [dpType1Iter, ih, dpPairStep, dpType1_succ_succ hT (by omega : 1 ≤ m + 1)]

/-- Single-pass iteration computing `(dpType2 T (m + 1), dpType2 T (m + 2))` in `m` steps. -/
def dpType2Iter (T : Fin n → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, weightAt T 1) | m + 1 => dpPairStep (dpType2Iter T m) (weightAt T (m + 2))
private lemma dpType2Iter_eq {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i) (m : ℕ) :
    dpType2Iter T m = (dpType2 T (m + 1), dpType2 T (m + 2)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [dpType2Iter, ih, dpPairStep, dpType2_succ_succ hT (m + 1)]

/-- Linear-time $O(n)$ algorithm computing `cyclicMaxIndepSum T` via `≤ 2 * n` applications of
`dpPairStep`. -/
def cyclicMaxIndepSumFast (T : Fin n → ℝ) : ℝ :=
  if n ≤ 1 then 0 else max (dpType1Iter T (n - 2)).1 (dpType2Iter T (n - 2)).2
lemma cyclicMaxIndepSumFast_def (T : Fin n → ℝ) :
    cyclicMaxIndepSumFast T =
      if n ≤ 1 then 0 else max (dpType1Iter T (n - 2)).1 (dpType2Iter T (n - 2)).2 := by rfl

/-- Exact agreement between the $O(n)$ iterative algorithm `cyclicMaxIndepSumFast` and
`cyclicMaxIndepSum` for all `n` and nonnegative weights `T`. -/
theorem cyclicMaxIndepSumFast_eq_cyclicMaxIndepSum {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i) :
    cyclicMaxIndepSumFast T = cyclicMaxIndepSum T := by
  rw [cyclicMaxIndepSumFast_def]; split_ifs with hn
  · exact (cyclicMaxIndepSum_eq_zero_of_le_one hn).symm
  · have h1 : n - 2 + 1 = n - 1 := by omega
    have h2 : n - 2 + 2 = n := by omega
    rw [dpType1Iter_eq hT (n - 2), dpType2Iter_eq hT (n - 2), h1, h2,
      cyclicMaxIndepSum_eq_max_dp (by omega) hT]
end LinearTimeAlgorithm

/-! ### 5. Concrete $n = 5$ benchmark -/

section ConcreteWitness
/-- On `n = 5` with weights `![1, 2, 3, 4, 5]`, the subset `{2, 4}` is cyclic independent. -/
theorem isCyclicIndep_example_five : IsCyclicIndep ({2, 4} : Finset (Fin 5)) := by decide

/-- On `n = 5` with weights `![1, 2, 3, 4, 5]`, the subset `{2, 4}` has weight sum `8`. -/
theorem sum_example_five :
    ∑ i ∈ ({2, 4} : Finset (Fin 5)), (![1, 2, 3, 4, 5] : Fin 5 → ℝ) i = 8 := by norm_num

/-- On `n = 5`, `cyclicMaxIndepSum ![1, 2, 3, 4, 5] = 8`. -/
theorem cyclicMaxIndepSum_example_five :
    cyclicMaxIndepSum (![1, 2, 3, 4, 5] : Fin 5 → ℝ) = 8 := by
  have hT : ∀ i : Fin 5, 0 ≤ (![1, 2, 3, 4, 5] : Fin 5 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  rw [cyclicMaxIndepSum_eq_max_dp (by omega) hT]; norm_num [dpType1, dpType2, weightAt]

/-- On `n = 5`, `optimalCyclicIndep ![1, 2, 3, 4, 5] = {2, 4}`. -/
theorem optimalCyclicIndep_example_five :
    optimalCyclicIndep (![1, 2, 3, 4, 5] : Fin 5 → ℝ) = ({2, 4} : Finset (Fin 5)) := by
  norm_num [optimalCyclicIndep, optimalAreaDecisionTree, type1DecisionTree, type2DecisionTree,
    chooseBranchTree, AreaDecisionTree.firstSolution, dpType1, dpType2, weightAt]
  ext i; fin_cases i <;> decide
end ConcreteWitness
end Papers.arxiv_2101_03061
end
