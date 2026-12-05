module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathleen L. Petersen and
   James A. Sellers, "Partitions Associated to Class Groups of Imaginary Quadratic
   Number Fields", arXiv:2111.12031 (v1), https://arxiv.org/abs/2111.12031.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_12031.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Triangular-Number Bijection for Zero-Cyclicity Attainable Partitions

Formalization of the partial-sum recurrence (``) and the triangular-number
bijection (``) from Section 1 and Section 5 of Kathleen L.
Petersen and James A. Sellers, *Partitions Associated to Class Groups of Imaginary Quadratic Number
Fields* (`arXiv:2111.12031v1`):
1. The partial-sum identity `a(2m) = ∑_{r=0}^m z(r)` expressing the attainable partition count
   at `2m` in terms of zero-cyclicity partition counts.
2. Triangular numbers `tᵢ = i(i + 1) / 2` and oblong numbers `2tᵢ = i(i + 1)`, together with
   decidable membership predicates `IsTriangularNumber`, `IsTriangularPartition`, and
   `IsOblongNumber`.
3. The explicit bijection `zeroCyclicityEquivTriangular` between partitions of `2m` with cyclicity
   index `0` and partitions of `m` into triangular numbers, along with the worked examples
   `(8, 5, 1) ↔ (3, 1, 1, 1, 1)`, `(9, 3, 2) ↔ (3, 3, 1)`, and `(m, m) ↔ (1ᵐ)`.

## Main declarations

* **Partial-Sum Recurrence**:
  - `Papers.arxiv_2111_12031.attainableCount_two_mul_succ`,
    `Papers.arxiv_2111_12031.attainableCount_two_mul_eq_sum_range`, and
    `Papers.arxiv_2111_12031.attainableCount_two_mul_eq_sum_Icc`.
* **Triangular and Oblong Numbers**:
  - `Papers.arxiv_2111_12031.triangularNumber`, `Papers.arxiv_2111_12031.oblongNumber`,
    `Papers.arxiv_2111_12031.IsTriangularNumber`,
    `Papers.arxiv_2111_12031.IsTriangularPartition`, and
    `Papers.arxiv_2111_12031.IsOblongNumber`.
* **Bijection with Partitions into Triangular Numbers**:
  - `Papers.arxiv_2111_12031.zeroCyclicityToTriangular`,
    `Papers.arxiv_2111_12031.triangularToZeroCyclicity`,
    `Papers.arxiv_2111_12031.zeroCyclicityEquivTriangular`, and
    `Papers.arxiv_2111_12031.evenZeroCyclicityCount_eq_card_restricted`.
  - Worked examples `Papers.arxiv_2111_12031.example_fourteen_eight_five_one`,
    `Papers.arxiv_2111_12031.example_fourteen_nine_three_two`, and
    `Papers.arxiv_2111_12031.example_triangular_ones_pair`.

## Source correspondence

* Section 5, ``
  (`Papers.arxiv_2111_12031.attainableCount_two_mul_eq_sum_range`,
  `Papers.arxiv_2111_12031.attainableCount_two_mul_eq_sum_Icc`).
* Section 5, Definition of triangular and oblong numbers
  (`Papers.arxiv_2111_12031.triangularNumber`, `Papers.arxiv_2111_12031.oblongNumber`,
  `Papers.arxiv_2111_12031.IsTriangularNumber`,
  `Papers.arxiv_2111_12031.IsTriangularPartition`).
* Section 1 & Section 5, ``
  (`Papers.arxiv_2111_12031.zeroCyclicityToTriangular`,
  `Papers.arxiv_2111_12031.triangularToZeroCyclicity`,
  `Papers.arxiv_2111_12031.zeroCyclicityEquivTriangular`,
  `Papers.arxiv_2111_12031.evenZeroCyclicityCount_eq_card_restricted`).
* Section 5, worked bijection examples
  (`Papers.arxiv_2111_12031.example_fourteen_eight_five_one`,
  `Papers.arxiv_2111_12031.example_fourteen_nine_three_two`,
  `Papers.arxiv_2111_12031.example_triangular_ones_pair`).

## Formalization Notes

* Statement discrepancy (Section 5, definition of triangular numbers in `arXiv:2111.12031v1`):
  the source writes $t_i = i(i+2)/2$ in the definition of triangular numbers, whereas the
  worked example ($t_1 = 1$, $t_2 = 3$), the generating function for $z(n)$, and the main
  generating function for $a(n)$ all use $t_i = i(i+1)/2$ and $2t_i = i(i+1)$
  (`Papers.arxiv_2111_12031.triangularNumber`).
-/

@[expose] public section

namespace Papers.arxiv_2111_12031

open Nat.Partition Finset

/-! ### 1. Partial-sum recurrence for `a(2m)` -/

/-- Step recurrence `a(2(m + 1)) = a(2m) + z(m + 1)`. -/
theorem attainableCount_two_mul_succ (m : ℕ) :
    attainableCount (2 * (m + 1)) = attainableCount (2 * m) + evenZeroCyclicityCount (m + 1) := by
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h1, attainableCount_succ, attainableCount_two_mul_add_one, evenZeroCyclicityCount_def, ← h1]

/-- For every `m : ℕ`, `a(2m) = ∑ r ∈ range (m + 1), z(r)`. -/
theorem attainableCount_two_mul_eq_sum_range (m : ℕ) :
    attainableCount (2 * m) = ∑ r ∈ Finset.range (m + 1), evenZeroCyclicityCount r := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, attainableCount_two_mul_succ]

/-- For every `m : ℕ`, `a(2m) = ∑ r ∈ Icc 0 m, z(r)`. -/
theorem attainableCount_two_mul_eq_sum_Icc (m : ℕ) :
    attainableCount (2 * m) = ∑ r ∈ Finset.Icc 0 m, evenZeroCyclicityCount r := by
  rw [← Nat.range_succ_eq_Icc_zero]
  exact attainableCount_two_mul_eq_sum_range m

/-! ### 2. Triangular and oblong numbers -/

/-- The `i`-th triangular number `tᵢ = i * (i + 1) / 2`. -/
def triangularNumber (i : ℕ) : ℕ :=
  i * (i + 1) / 2

/-- Definitional unfolding of `triangularNumber`. -/
theorem triangularNumber_def (i : ℕ) : triangularNumber i = i * (i + 1) / 2 :=
  rfl

@[simp]
theorem triangularNumber_zero : triangularNumber 0 = 0 :=
  rfl

@[simp]
theorem triangularNumber_one : triangularNumber 1 = 1 :=
  rfl

@[simp]
theorem triangularNumber_two : triangularNumber 2 = 3 :=
  rfl

/-- Twice the `i`-th triangular number equals `i * (i + 1)`. -/
theorem two_mul_triangularNumber (i : ℕ) : 2 * triangularNumber i = i * (i + 1) := by
  rw [triangularNumber_def]
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : (k + k) * (k + k + 1) = 2 * (k * (k + k + 1)) := by ring
    rw [h, Nat.mul_div_cancel_left _ (by decide)]
  · have h : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
    rw [h, Nat.mul_div_cancel_left _ (by decide)]

/-- Successor recurrence `t_{i + 1} = tᵢ + (i + 1)`. -/
theorem triangularNumber_succ (i : ℕ) :
    triangularNumber (i + 1) = triangularNumber i + (i + 1) := by
  have h1 := two_mul_triangularNumber (i + 1)
  have h2 := two_mul_triangularNumber i
  have hmul : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
  omega

/-- `triangularNumber i` is positive if and only if `1 ≤ i`. -/
theorem triangularNumber_pos_iff {i : ℕ} : 0 < triangularNumber i ↔ 1 ≤ i := by
  have h := two_mul_triangularNumber i
  constructor
  · intro hp
    by_contra! h0
    have : i = 0 := by omega
    subst this
    simp at hp
  · intro hi
    have : 2 ≤ i * (i + 1) := by nlinarith
    omega

/-- Every `i : ℕ` satisfies `i ≤ triangularNumber i`. -/
theorem id_le_triangularNumber (i : ℕ) : i ≤ triangularNumber i := by
  have h := two_mul_triangularNumber i
  have : 2 * i ≤ i * (i + 1) := by nlinarith
  omega

/-- `triangularNumber` is strictly increasing on `{i | 1 ≤ i}`. -/
theorem triangularNumber_strictMonoOn : StrictMonoOn triangularNumber {i : ℕ | 1 ≤ i} := by
  intro i hi j hj hij
  have h1 := two_mul_triangularNumber i
  have h2 := two_mul_triangularNumber j
  have hlt : i * (i + 1) < j * (j + 1) := by nlinarith
  omega

/-- For `1 ≤ i` and `1 ≤ j`, `triangularNumber i = triangularNumber j ↔ i = j`. -/
theorem triangularNumber_eq_iff {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    triangularNumber i = triangularNumber j ↔ i = j :=
  triangularNumber_strictMonoOn.injOn.eq_iff hi hj

/-- The `i`-th oblong number `oᵢ = 2 * tᵢ = i * (i + 1)`. -/
def oblongNumber (i : ℕ) : ℕ :=
  2 * triangularNumber i

/-- Definitional unfolding of `oblongNumber`. -/
theorem oblongNumber_def (i : ℕ) : oblongNumber i = 2 * triangularNumber i :=
  rfl

/-- `oblongNumber i = i * (i + 1)`. -/
theorem oblongNumber_eq_mul_succ (i : ℕ) : oblongNumber i = i * (i + 1) :=
  two_mul_triangularNumber i

/-- Predicate asserting that `k : ℕ` is a positive triangular number `tᵢ` (`1 ≤ i`). -/
def IsTriangularNumber (k : ℕ) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ triangularNumber i = k

/-- Definitional unfolding of `IsTriangularNumber`. -/
theorem isTriangularNumber_def (k : ℕ) :
    IsTriangularNumber k ↔ ∃ i : ℕ, 1 ≤ i ∧ triangularNumber i = k :=
  Iff.rfl

@[simp, grind =]
theorem isTriangularNumber_iff (k : ℕ) :
    IsTriangularNumber k ↔ ∃ i : ℕ, 1 ≤ i ∧ triangularNumber i = k :=
  Iff.rfl

/-- For `1 ≤ i`, `triangularNumber i` satisfies `IsTriangularNumber`. -/
theorem isTriangularNumber_triangularNumber {i : ℕ} (hi : 1 ≤ i) :
    IsTriangularNumber (triangularNumber i) :=
  ⟨i, hi, rfl⟩

/-- Every positive triangular number is strictly positive. -/
theorem pos_of_isTriangularNumber {k : ℕ} (hk : IsTriangularNumber k) : 0 < k := by
  obtain ⟨i, hi, rfl⟩ := hk
  exact triangularNumber_pos_iff.mpr hi

/-- Any witness `i ≥ 1` with `triangularNumber i = k` lies in `Finset.Icc 1 k`. -/
theorem exists_mem_Icc_triangularNumber_eq {k : ℕ} (hk : IsTriangularNumber k) :
    ∃ i ∈ Finset.Icc 1 k, triangularNumber i = k := by
  obtain ⟨i, hi, rfl⟩ := hk
  exact ⟨i, Finset.mem_Icc.mpr ⟨hi, id_le_triangularNumber i⟩, rfl⟩

/-- Decidability of `IsTriangularNumber`. -/
instance instDecidablePredIsTriangularNumber : DecidablePred IsTriangularNumber :=
  fun k ↦ decidable_of_iff (∃ i ∈ Finset.Icc 1 k, triangularNumber i = k)
    ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, (Finset.mem_Icc.mp hi).1, h⟩, exists_mem_Icc_triangularNumber_eq⟩

/-- Predicate asserting that every part of `mu : m.Partition` is a positive triangular number. -/
def IsTriangularPartition {m : ℕ} (mu : m.Partition) : Prop :=
  ∀ x ∈ mu.parts, IsTriangularNumber x

/-- Definitional unfolding of `IsTriangularPartition`. -/
theorem isTriangularPartition_def {m : ℕ} (mu : m.Partition) :
    IsTriangularPartition mu ↔ ∀ x ∈ mu.parts, IsTriangularNumber x :=
  Iff.rfl

@[simp, grind =]
theorem isTriangularPartition_iff {m : ℕ} (mu : m.Partition) :
    IsTriangularPartition mu ↔ ∀ x ∈ mu.parts, IsTriangularNumber x :=
  Iff.rfl

/-- Membership in `Nat.Partition.restricted m IsTriangularNumber` is equivalent to
`IsTriangularPartition`. -/
theorem mem_restricted_isTriangularNumber_iff {m : ℕ} (mu : m.Partition) :
    mu ∈ Nat.Partition.restricted m IsTriangularNumber ↔ IsTriangularPartition mu := by
  simp [Nat.Partition.restricted, IsTriangularPartition]

/-- Decidability of `IsTriangularPartition`. -/
instance instDecidablePredIsTriangularPartition (m : ℕ) :
    DecidablePred (IsTriangularPartition (m := m)) :=
  fun mu ↦ decidable_of_iff (mu ∈ Nat.Partition.restricted m IsTriangularNumber)
    (mem_restricted_isTriangularNumber_iff mu)

/-- Predicate asserting that `k : ℕ` is a positive oblong number `i * (i + 1)` (`1 ≤ i`). -/
def IsOblongNumber (k : ℕ) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ oblongNumber i = k

/-- Definitional unfolding of `IsOblongNumber`. -/
theorem isOblongNumber_def (k : ℕ) :
    IsOblongNumber k ↔ ∃ i : ℕ, 1 ≤ i ∧ oblongNumber i = k :=
  Iff.rfl

@[simp, grind =]
theorem isOblongNumber_iff (k : ℕ) :
    IsOblongNumber k ↔ ∃ i : ℕ, 1 ≤ i ∧ oblongNumber i = k :=
  Iff.rfl

/-- `IsOblongNumber k` holds if and only if `k = 2 * t` for a positive triangular number `t`. -/
theorem isOblongNumber_iff_exists_triangular (k : ℕ) :
    IsOblongNumber k ↔ ∃ t : ℕ, IsTriangularNumber t ∧ k = 2 * t := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨triangularNumber i, isTriangularNumber_triangularNumber hi, rfl⟩
  · rintro ⟨t, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- Any witness `i ≥ 1` with `oblongNumber i = k` lies in `Finset.Icc 1 k`. -/
theorem exists_mem_Icc_oblongNumber_eq {k : ℕ} (hk : IsOblongNumber k) :
    ∃ i ∈ Finset.Icc 1 k, oblongNumber i = k := by
  obtain ⟨i, hi, rfl⟩ := hk
  refine ⟨i, Finset.mem_Icc.mpr ⟨hi, ?_⟩, rfl⟩
  rw [oblongNumber_eq_mul_succ]
  nlinarith

/-- Decidability of `IsOblongNumber`. -/
instance instDecidablePredIsOblongNumber : DecidablePred IsOblongNumber :=
  fun k ↦ decidable_of_iff (∃ i ∈ Finset.Icc 1 k, oblongNumber i = k)
    ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, (Finset.mem_Icc.mp hi).1, h⟩, exists_mem_Icc_oblongNumber_eq⟩

/-! ### 3. Bijection between zero-cyclicity partitions of `2m` and triangular partitions of `m` -/

private lemma count_finset_sum_multiset {α ι : Type*} [DecidableEq α] (s : Finset ι)
    (f : ι → Multiset α) (x : α) :
    (∑ i ∈ s, f i).count x = ∑ i ∈ s, (f i).count x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]

private lemma getD_nat_eq_zero {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private lemma sum_Iic_two_mul_add_one (k : ℕ) :
    ∑ j ∈ Finset.Iic k, 2 * (j + 1) = (k + 1) * (k + 2) := by
  rw [← Nat.range_succ_eq_Iic]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma abel_sum_Ico {K : ℕ} (f : ℕ → ℕ) (hf : ∀ j < K, f (j + 1) ≤ f j) (hfK : f K = 0)
    {a : ℕ} (ha : a ≤ K) :
    ∑ i ∈ Finset.Ico a K, (f i - f (i + 1)) = f a := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
  subst hd
  induction d generalizing a with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty] at hfK ⊢
    exact hfK.symm
  | succ k ih =>
    have hlt : a < a + (k + 1) := by omega
    have hrew : a + (k + 1) = (a + 1) + k := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt, hrew,
      ih (a := a + 1) (fun j hj ↦ hf j (by omega)) (by simpa [hrew] using hfK) (by omega)]
    have hle : f (a + 1) ≤ f a := hf a (by omega)
    omega

private lemma abel_weighted_sum {K : ℕ} (c : ℕ → ℕ) :
    ∑ j ∈ Finset.range K, 2 * (j + 1) * (∑ i ∈ Finset.Ico j K, c i) =
      ∑ i ∈ Finset.range K, (i + 1) * (i + 2) * c i := by
  have h1 :
      (∑ j ∈ Finset.range K, 2 * (j + 1) * (∑ i ∈ Finset.Ico j K, c i)) =
        ∑ j ∈ Finset.range K, ∑ i ∈ Finset.Ico j K, 2 * (j + 1) * c i := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  rw [h1]
  have h2 :
      (∑ j ∈ Finset.range K, ∑ i ∈ Finset.Ico j K, 2 * (j + 1) * c i) =
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.Iic i, 2 * (j + 1) * c i := by
    simp_rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico, Finset.mem_Iic] at hp ⊢
        omega)
      (fun p₁ _ p₂ _ h ↦ by
        cases p₁; cases p₂
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Iic] at hq
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
        omega)
      (fun _ _ ↦ rfl)
  rw [h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, sum_Iic_two_mul_add_one]

/-- Successive tail difference `n_{j + 2} - n_{j + 3}` of a partition `lam`. -/
def forwardDiff {n : ℕ} (lam : n.Partition) (j : ℕ) : ℕ :=
  (sortedParts lam).getD (j + 1) 0 - (sortedParts lam).getD (j + 2) 0

private lemma forwardDiff_eq_zero_of_le {n : ℕ} (lam : n.Partition) {j : ℕ}
    (hj : (sortedParts lam).length - 1 ≤ j) :
    forwardDiff lam j = 0 := by
  dsimp only [forwardDiff]
  rw [getD_nat_eq_zero (by omega), getD_nat_eq_zero (by omega)]

private lemma forwardDiff_tail_antitone {n : ℕ} (lam : n.Partition) (j : ℕ) :
    (sortedParts lam).getD (j + 2) 0 ≤ (sortedParts lam).getD (j + 1) 0 := by
  by_cases hj2 : j + 2 < (sortedParts lam).length
  · have hj1 : j + 1 < (sortedParts lam).length := by omega
    let i1 : Fin (sortedParts lam).length := ⟨j + 1, hj1⟩
    let i2 : Fin (sortedParts lam).length := ⟨j + 2, hj2⟩
    have hle : i1 ≤ i2 := Fin.le_def.mpr (Nat.le_succ (j + 1))
    simpa [i1, i2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
      List.getElem?_eq_getElem hj2] using sortedParts_antitone lam hle
  · rw [getD_nat_eq_zero (by omega)]
    exact Nat.zero_le _

/-- Weighted triangular sum identity `∑ j, (n_{j+2} - n_{j+3}) t_{j+1} = m` when `c(lam) = 0`. -/
theorem forwardDiff_sum_parts {m : ℕ} (lam : (2 * m).Partition)
    (hc : cyclicityIndex lam = 0) :
    (∑ j ∈ Finset.range ((sortedParts lam).length - 1),
      Multiset.replicate (forwardDiff lam j) (triangularNumber (j + 1))).sum = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sortedParts_zero]
  have hr_pos : 0 < (sortedParts lam).length :=
    length_sortedParts_pos_iff.mpr (by omega)
  have hsum_raw : (∑ i : Fin (sortedParts lam).length, (sortedParts lam)[i]) = 2 * m :=
    (Fin.sum_univ_getElem (sortedParts lam)).trans (sum_sortedParts lam)
  set r := (sortedParts lam).length
  have hc0 := cyclicityIndex_eq_head_sub_sum lam hr_pos
  rw [hc] at hc0
  have hhead_eq :
      (sortedParts lam)[0] =
        ∑ j ∈ Finset.range (r - 1), (2 * (j + 1) - 1) * (sortedParts lam).getD (j + 1) 0 := by
    have hZ :
        ((sortedParts lam)[0] : ℤ) =
          ∑ i : Fin (r - 1),
            (2 * ((i : ℤ) + 1) - 1) * ((sortedParts lam)[i.1 + 1] : ℤ) := by
      have hsub : ((sortedParts lam)[0] : ℤ) -
          ∑ i : Fin (r - 1), (2 * ((i : ℤ) + 1) - 1) * ((sortedParts lam)[i.1 + 1] : ℤ) = 0 := by
        simpa [r] using hc0.symm
      exact sub_eq_zero.mp hsub
    have hnat :
        (sortedParts lam)[0] =
          ∑ i : Fin (r - 1), (2 * (i.1 + 1) - 1) * (sortedParts lam)[i.1 + 1] := by
      zify
      refine hZ.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hi1 : 1 ≤ 2 * (i.1 + 1) := by omega
      rw [Nat.cast_sub hi1]
      push_cast
      rfl
    rw [hnat, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 + 1 < r := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have htotal : (sortedParts lam)[0] +
      ∑ j ∈ Finset.range (r - 1), (sortedParts lam).getD (j + 1) 0 = 2 * m := by
    have hsum_all : (∑ i : Fin r, (sortedParts lam)[i]) = 2 * m := hsum_raw
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    have hcast : (∑ i : Fin r, (sortedParts lam)[i]) =
        ∑ i : Fin (k + 1), (sortedParts lam)[i.1]'(by omega) :=
      Fintype.sum_equiv (finCongr hk) _ _ fun i ↦ by simp
    rw [hcast, Fin.sum_univ_succ] at hsum_all
    have hk_eq : k = r - 1 := by omega
    subst hk_eq
    rw [← Fin.sum_univ_eq_sum_range]
    refine Eq.trans ?_ hsum_all
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 + 1 < r := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have h2m :
      ∑ j ∈ Finset.range (r - 1), 2 * (j + 1) * (sortedParts lam).getD (j + 1) 0 = 2 * m := by
    have hsum_comb :
        (∑ j ∈ Finset.range (r - 1), (2 * (j + 1) - 1) * (sortedParts lam).getD (j + 1) 0) +
          ∑ j ∈ Finset.range (r - 1), (sortedParts lam).getD (j + 1) 0 =
        ∑ j ∈ Finset.range (r - 1), 2 * (j + 1) * (sortedParts lam).getD (j + 1) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : 1 ≤ 2 * (j + 1) := by omega
      zify [hj1]
      ring
    linarith
  have habel_step : ∀ j ∈ Finset.range (r - 1),
      (sortedParts lam).getD (j + 1) 0 =
        ∑ i ∈ Finset.Ico j (r - 1), forwardDiff lam i := by
    intro j hj
    rw [Finset.mem_range] at hj
    symm
    exact abel_sum_Ico (fun u ↦ (sortedParts lam).getD (u + 1) 0)
      (fun u _ ↦ forwardDiff_tail_antitone lam u)
      (getD_nat_eq_zero (by omega)) (by omega)
  have h2m_abel :
      ∑ i ∈ Finset.range (r - 1), (i + 1) * (i + 2) * forwardDiff lam i = 2 * m := by
    calc
      (∑ i ∈ Finset.range (r - 1), (i + 1) * (i + 2) * forwardDiff lam i)
        = ∑ j ∈ Finset.range (r - 1), 2 * (j + 1) * ∑ i ∈ Finset.Ico j (r - 1), forwardDiff lam i :=
            (abel_weighted_sum (forwardDiff lam)).symm
      _ = ∑ j ∈ Finset.range (r - 1), 2 * (j + 1) * (sortedParts lam).getD (j + 1) 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [habel_step j hj]
      _ = 2 * m := h2m
  rw [Multiset.sum_sum]
  simp only [Multiset.sum_replicate, smul_eq_mul]
  have h2_lhs :
      2 * ∑ j ∈ Finset.range (r - 1), forwardDiff lam j * triangularNumber (j + 1) =
        ∑ i ∈ Finset.range (r - 1), (i + 1) * (i + 2) * forwardDiff lam i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ht := two_mul_triangularNumber (i + 1)
    calc
      2 * (forwardDiff lam i * triangularNumber (i + 1))
        = forwardDiff lam i * (2 * triangularNumber (i + 1)) := by ring
      _ = forwardDiff lam i * ((i + 1) * (i + 2)) := by rw [ht]
      _ = (i + 1) * (i + 2) * forwardDiff lam i := by ring
  omega

/-- Forward map of the bijection (`theorem:triangularbijection`): sends a partition `lam` of `2m`
with `cyclicityIndex lam = 0` to a partition of `m` into triangular numbers. -/
def zeroCyclicityToTriangular {m : ℕ} (lam : (2 * m).Partition) (hc : cyclicityIndex lam = 0) :
    {mu : m.Partition // IsTriangularPartition mu} :=
  ⟨{ parts := ∑ j ∈ Finset.range ((sortedParts lam).length - 1),
        Multiset.replicate (forwardDiff lam j) (triangularNumber (j + 1))
     parts_pos := by
       intro x hx
       rw [Multiset.mem_sum] at hx
       obtain ⟨j, _, hxj⟩ := hx
       rw [Multiset.mem_replicate] at hxj
       rw [hxj.2]
       exact triangularNumber_pos_iff.mpr (by omega)
     parts_sum := forwardDiff_sum_parts lam hc },
   by
     intro x hx
     rw [Multiset.mem_sum] at hx
     obtain ⟨j, _, hxj⟩ := hx
     rw [Multiset.mem_replicate] at hxj
     rw [hxj.2]
     exact isTriangularNumber_triangularNumber (by omega)⟩

private lemma count_zeroCyclicityToTriangular {m : ℕ} (lam : (2 * m).Partition)
    (hc : cyclicityIndex lam = 0) (k : ℕ) :
    (zeroCyclicityToTriangular lam hc).1.parts.count (triangularNumber (k + 1)) =
      forwardDiff lam k := by
  dsimp only [zeroCyclicityToTriangular]
  rw [count_finset_sum_multiset]
  have hterm : ∀ j ∈ Finset.range ((sortedParts lam).length - 1),
      (Multiset.replicate (forwardDiff lam j) (triangularNumber (j + 1))).count
        (triangularNumber (k + 1)) =
      if j = k then forwardDiff lam k else 0 := by
    intro j _
    rw [Multiset.count_replicate]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hne : triangularNumber (j + 1) ≠ triangularNumber (k + 1) := by
        rw [ne_eq, triangularNumber_eq_iff (by omega) (by omega)]
        omega
      simp [hne, hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range] at hk
    exact (forwardDiff_eq_zero_of_le lam (by omega)).symm

/-- Multiplicity of the `(i + 1)`-th triangular number in `mu`. -/
noncomputable def triCoeff {m : ℕ} (mu : m.Partition) (i : ℕ) : ℕ :=
  mu.parts.count (triangularNumber (i + 1))

private lemma triCoeff_eq_zero_of_le {m : ℕ} (mu : m.Partition) {i : ℕ} (hi : m ≤ i) :
    triCoeff mu i = 0 := by
  dsimp only [triCoeff]
  refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
  have hle := Nat.Partition.le_of_mem_parts hmem
  have hid := id_le_triangularNumber (i + 1)
  omega

private lemma parts_eq_sum_triCoeff {m : ℕ} (mu : m.Partition) (hmu : IsTriangularPartition mu)
    {K : ℕ} (hK : m ≤ K) :
    mu.parts =
      ∑ i ∈ Finset.range K, Multiset.replicate (triCoeff mu i) (triangularNumber (i + 1)) := by
  apply Multiset.ext.mpr
  intro x
  by_cases hx : x ∈ mu.parts
  · obtain ⟨t, ht1, rfl⟩ := hmu x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hlt : k < K := by
      have hle : triangularNumber (k + 1) ≤ m := Nat.Partition.le_of_mem_parts hx
      have hid := id_le_triangularNumber (k + 1)
      omega
    rw [count_finset_sum_multiset]
    have hterm : ∀ i ∈ Finset.range K,
        (Multiset.replicate (triCoeff mu i) (triangularNumber (i + 1))).count
          (triangularNumber (k + 1)) =
        if i = k then triCoeff mu k else 0 := by
      intro i _
      rw [Multiset.count_replicate]
      by_cases hik : i = k
      · subst hik
        simp
      · have hne : triangularNumber (i + 1) ≠ triangularNumber (k + 1) := by
          rw [ne_eq, triangularNumber_eq_iff (by omega) (by omega)]
          omega
        simp [hne, hik]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hlt]
    rfl
  · have hzero : mu.parts.count x = 0 := Multiset.count_eq_zero.mpr hx
    rw [hzero, count_finset_sum_multiset]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Multiset.count_replicate]
    split_ifs with heq
    · subst heq
      exact hzero
    · rfl

private lemma sum_triCoeff_mul_triangular {m : ℕ} (mu : m.Partition)
    (hmu : IsTriangularPartition mu) {K : ℕ} (hK : m ≤ K) :
    ∑ i ∈ Finset.range K, triCoeff mu i * triangularNumber (i + 1) = m := by
  have hp := parts_eq_sum_triCoeff mu hmu hK
  have hs := congrArg Multiset.sum hp
  rw [mu.parts_sum, Multiset.sum_sum] at hs
  simp only [Multiset.sum_replicate, smul_eq_mul] at hs
  exact hs.symm

/-- Strict upper bound on the indices `i` with `triCoeff mu i > 0`. -/
noncomputable def triTopBound {m : ℕ} (mu : m.Partition) : ℕ :=
  if h : (Finset.range m).filter (fun i ↦ 0 < triCoeff mu i) = ∅ then 0
  else ((Finset.range m).filter (fun i ↦ 0 < triCoeff mu i)).max'
    (Finset.nonempty_iff_ne_empty.mpr h) + 1

private lemma triCoeff_eq_zero_of_triTopBound_le {m : ℕ} (mu : m.Partition) {i : ℕ}
    (hi : triTopBound mu ≤ i) : triCoeff mu i = 0 := by
  by_cases him : m ≤ i
  · exact triCoeff_eq_zero_of_le mu him
  · dsimp only [triTopBound] at hi
    split_ifs at hi with hemp
    · by_contra! hpos
      have hmem : i ∈ (Finset.range m).filter (fun i ↦ 0 < triCoeff mu i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.pos_of_ne_zero hpos⟩
      rw [hemp] at hmem
      simp at hmem
    · by_contra! hpos
      have hmem : i ∈ (Finset.range m).filter (fun i ↦ 0 < triCoeff mu i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.pos_of_ne_zero hpos⟩
      have hle := Finset.le_max' _ i hmem
      omega

private lemma triTopBound_le {m : ℕ} (mu : m.Partition) : triTopBound mu ≤ m := by
  dsimp only [triTopBound]
  split_ifs with hemp
  · exact Nat.zero_le m
  · have hmem := Finset.max'_mem ((Finset.range m).filter (fun i ↦ 0 < triCoeff mu i))
      (Finset.nonempty_iff_ne_empty.mpr hemp)
    rw [Finset.mem_filter, Finset.mem_range] at hmem
    omega

private lemma triCoeff_pred_triTopBound_pos {m : ℕ} (mu : m.Partition)
    (hmu : IsTriangularPartition mu) (hm : 1 ≤ m) :
    1 ≤ triTopBound mu ∧ 0 < triCoeff mu (triTopBound mu - 1) := by
  have hemp : (Finset.range m).filter (fun i ↦ 0 < triCoeff mu i) ≠ ∅ := by
    intro h0
    have hsum := sum_triCoeff_mul_triangular mu hmu (le_refl m)
    have hall0 : ∀ i ∈ Finset.range m, triCoeff mu i = 0 := by
      intro i hi
      by_contra! hpos
      have hmem : i ∈ (Finset.range m).filter (fun i ↦ 0 < triCoeff mu i) :=
        Finset.mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero hpos⟩
      rw [h0] at hmem
      simp at hmem
    have hsum0 : ∑ i ∈ Finset.range m, triCoeff mu i * triangularNumber (i + 1) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hall0 i hi]
    omega
  dsimp only [triTopBound]
  rw [dite_eq_right hemp]
  have hmem := Finset.max'_mem ((Finset.range m).filter (fun i ↦ 0 < triCoeff mu i))
    (Finset.nonempty_iff_ne_empty.mpr hemp)
  rw [Finset.mem_filter] at hmem
  exact ⟨by omega, by simpa using hmem.2⟩

/-- Reconstructed tail part `n_{j + 2}` from triangular multiplicities. -/
noncomputable def invTailPart {m : ℕ} (mu : m.Partition) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico j (triTopBound mu), triCoeff mu i

/-- Reconstructed leading part `n₁` from triangular multiplicities. -/
noncomputable def invHeadPart {m : ℕ} (mu : m.Partition) : ℕ :=
  ∑ j ∈ Finset.range (triTopBound mu), (2 * j + 1) * invTailPart mu j

private lemma invTailPart_pos {m : ℕ} (mu : m.Partition) (hmu : IsTriangularPartition mu)
    (hm : 1 ≤ m) {j : ℕ} (hj : j < triTopBound mu) :
    0 < invTailPart mu j := by
  obtain ⟨_, hlast⟩ := triCoeff_pred_triTopBound_pos mu hmu hm
  dsimp only [invTailPart]
  have hmem : triTopBound mu - 1 ∈ Finset.Ico j (triTopBound mu) :=
    Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  exact lt_of_lt_of_le hlast
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)

private lemma invTailPart_antitone {m : ℕ} (mu : m.Partition) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    invTailPart mu j₂ ≤ invTailPart mu j₁ := by
  dsimp only [invTailPart]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hj (le_refl _))
    fun _ _ _ ↦ Nat.zero_le _

private lemma invTailPart_le_invHeadPart {m : ℕ} (mu : m.Partition) (hm : 1 ≤ m)
    (hmu : IsTriangularPartition mu) :
    invTailPart mu 0 ≤ invHeadPart mu := by
  obtain ⟨hK1, _⟩ := triCoeff_pred_triTopBound_pos mu hmu hm
  dsimp only [invHeadPart]
  have hmem : 0 ∈ Finset.range (triTopBound mu) := Finset.mem_range.mpr hK1
  have hle := Finset.single_le_sum (f := fun j ↦ (2 * j + 1) * invTailPart mu j)
    (fun _ _ ↦ Nat.zero_le _) hmem
  simpa using hle

/-- Reconstructed decreasing part list of `2m` from a triangular partition `mu` of `m`. -/
noncomputable def invPartList {m : ℕ} (mu : m.Partition) : List ℕ :=
  if m = 0 then []
  else invHeadPart mu :: List.ofFn (fun j : Fin (triTopBound mu) ↦ invTailPart mu j.1)

/-- `invPartList mu` is weakly decreasing whenever `mu` is a triangular partition. -/
theorem invPartList_pairwise {m : ℕ} (mu : m.Partition) (hmu : IsTriangularPartition mu) :
    (invPartList mu).Pairwise (· ≥ ·) := by
  dsimp only [invPartList]
  split_ifs with hm0
  · simp
  · have hm : 1 ≤ m := by omega
    simp only [List.pairwise_cons, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · exact le_trans (invTailPart_antitone mu (Nat.zero_le j.1))
        (invTailPart_le_invHeadPart mu hm hmu)
    · rw [List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hlt
      simp only [List.getElem_ofFn]
      exact invTailPart_antitone mu (by omega)

/-- Every entry of `invPartList mu` is strictly positive whenever `mu` is a triangular partition. -/
theorem invPartList_pos {m : ℕ} (mu : m.Partition) (hmu : IsTriangularPartition mu) :
    ∀ x ∈ invPartList mu, 0 < x := by
  dsimp only [invPartList]
  split_ifs with hm0
  · simp
  · have hm : 1 ≤ m := by omega
    obtain ⟨hK1, _⟩ := triCoeff_pred_triTopBound_pos mu hmu hm
    intro x hx
    simp only [List.mem_cons, List.mem_ofFn] at hx
    rcases hx with rfl | ⟨j, rfl⟩
    · exact lt_of_lt_of_le (invTailPart_pos mu hmu hm hK1) (invTailPart_le_invHeadPart mu hm hmu)
    · exact invTailPart_pos mu hmu hm j.isLt

/-- The entries of `invPartList mu` sum to `2 * m` whenever `mu` is a triangular partition. -/
theorem invPartList_sum {m : ℕ} (mu : m.Partition) (hmu : IsTriangularPartition mu) :
    (invPartList mu).sum = 2 * m := by
  dsimp only [invPartList]
  split_ifs with hm0
  · subst hm0
    simp
  · rw [List.sum_cons, List.sum_ofFn, Fin.sum_univ_eq_sum_range]
    dsimp only [invHeadPart]
    rw [← Finset.sum_add_distrib]
    have hcoeff :
        (∑ j ∈ Finset.range (triTopBound mu),
          ((2 * j + 1) * invTailPart mu j + invTailPart mu j)) =
          ∑ j ∈ Finset.range (triTopBound mu), 2 * (j + 1) * invTailPart mu j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hcoeff]
    dsimp only [invTailPart]
    rw [abel_weighted_sum (triCoeff mu)]
    have hsum_m := sum_triCoeff_mul_triangular mu hmu (le_refl m)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (triTopBound_le mu)
    have hrange : Finset.range m = Finset.range (triTopBound mu + d) :=
      congrArg Finset.range hd
    rw [hrange, Finset.sum_range_add] at hsum_m
    have htail0 :
        ∑ x ∈ Finset.range d,
          triCoeff mu (triTopBound mu + x) * triangularNumber (triTopBound mu + x + 1) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have h0 : triCoeff mu (triTopBound mu + x) = 0 :=
          triCoeff_eq_zero_of_triTopBound_le mu (Nat.le_add_right _ _)
        rw [h0, zero_mul]
    rw [htail0, add_zero] at hsum_m
    have h2 :
        ∑ i ∈ Finset.range (triTopBound mu), (i + 1) * (i + 2) * triCoeff mu i =
          2 * ∑ i ∈ Finset.range (triTopBound mu), triCoeff mu i * triangularNumber (i + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have ht := two_mul_triangularNumber (i + 1)
      calc
        (i + 1) * (i + 2) * triCoeff mu i
          = (2 * triangularNumber (i + 1)) * triCoeff mu i := by rw [← ht]
        _ = 2 * (triCoeff mu i * triangularNumber (i + 1)) := by ring
    omega

/-- Inverse map of the bijection (`theorem:triangularbijection`): sends a partition `mu` of `m`
into triangular numbers to a partition of `2m` with `cyclicityIndex = 0`. -/
noncomputable def triangularToZeroCyclicity {m : ℕ}
    (mu : {mu : m.Partition // IsTriangularPartition mu}) :
    {lam : (2 * m).Partition // cyclicityIndex lam = 0} :=
  ⟨Equiv.cast (congrArg Nat.Partition (invPartList_sum mu.1 mu.2))
      (ofPosList (invPartList mu.1) (invPartList_pos mu.1 mu.2)),
   by
     rw [cyclicityIndex_equivCast (invPartList_sum mu.1 mu.2)]
     rcases Nat.eq_zero_or_pos m with rfl | hm
     · have hsp : sortedParts (ofPosList (invPartList mu.1) (invPartList_pos mu.1 mu.2)) = [] := by
         rw [sortedParts_ofPosList _ (invPartList_pairwise mu.1 mu.2)]
         rfl
       rw [cyclicityIndex_eq_sum_of_sortedParts hsp]
       simp
     · have hm0 : m ≠ 0 := by omega
       have hsp : sortedParts (ofPosList (invPartList mu.1) (invPartList_pos mu.1 mu.2)) =
           invHeadPart mu.1 ::
             List.ofFn (fun j : Fin (triTopBound mu.1) ↦ invTailPart mu.1 j.1) := by
         rw [sortedParts_ofPosList _ (invPartList_pairwise mu.1 mu.2)]
         dsimp only [invPartList]
         exact ite_eq_right hm0
       rw [cyclicityIndex_eq_head_sub_tail hsp]
       dsimp only [invHeadPart]
       rw [← Fin.sum_univ_eq_sum_range]
       have hlen :
           (List.ofFn (fun j : Fin (triTopBound mu.1) ↦ invTailPart mu.1 j.1)).length =
             triTopBound mu.1 := List.length_ofFn
       have htail :
           (∑ i : Fin (List.ofFn (fun j : Fin (triTopBound mu.1) ↦ invTailPart mu.1 j.1)).length,
               (2 * (i : ℤ) + 1) *
                 ((List.ofFn (fun j : Fin (triTopBound mu.1) ↦ invTailPart mu.1 j.1))[i] : ℤ)) =
             ∑ j : Fin (triTopBound mu.1), (2 * (j : ℤ) + 1) * (invTailPart mu.1 j.1 : ℤ) := by
         refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
         simp
       rw [htail]
       push_cast
       exact sub_self _⟩

private lemma forwardDiff_invPartList {m : ℕ} (mu : m.Partition) (hmu : IsTriangularPartition mu)
    (k : ℕ) :
    forwardDiff
      (Equiv.cast (congrArg Nat.Partition (invPartList_sum mu hmu))
        (ofPosList (invPartList mu) (invPartList_pos mu hmu))) k =
      triCoeff mu k := by
  have hsp :
      sortedParts (Equiv.cast (congrArg Nat.Partition (invPartList_sum mu hmu))
        (ofPosList (invPartList mu) (invPartList_pos mu hmu))) = invPartList mu := by
    rw [sortedParts_equivCast (invPartList_sum mu hmu),
      sortedParts_ofPosList _ (invPartList_pairwise mu hmu)]
  dsimp only [forwardDiff]
  rw [hsp]
  by_cases hm0 : m = 0
  · subst hm0
    have hK0 : triTopBound mu = 0 := Nat.eq_zero_of_le_zero (triTopBound_le mu)
    have hzero : triCoeff mu k = 0 := triCoeff_eq_zero_of_triTopBound_le mu (by omega)
    simp [invPartList, hzero]
  · have hlist : invPartList mu =
        invHeadPart mu :: List.ofFn (fun j : Fin (triTopBound mu) ↦ invTailPart mu j.1) := by
      dsimp only [invPartList]
      exact ite_eq_right hm0
    rw [hlist]
    by_cases hk : k < triTopBound mu
    · have hget1 :
          (invHeadPart mu ::
              List.ofFn (fun j : Fin (triTopBound mu) ↦ invTailPart mu j.1)).getD (k + 1) 0 =
            invTailPart mu k := by
        simp [List.getD_eq_getElem?_getD, hk]
      rw [hget1]
      by_cases hk1 : k + 1 < triTopBound mu
      · have hget2 :
            (invHeadPart mu ::
                List.ofFn (fun j : Fin (triTopBound mu) ↦ invTailPart mu j.1)).getD (k + 2) 0 =
              invTailPart mu (k + 1) := by
          simp [List.getD_eq_getElem?_getD, hk1]
        rw [hget2]
        dsimp only [invTailPart]
        rw [Finset.sum_eq_sum_Ico_succ_bot hk]
        omega
      · have hget2 :
            (invHeadPart mu ::
                List.ofFn (fun j : Fin (triTopBound mu) ↦ invTailPart mu j.1)).getD (k + 2) 0 = 0 :=
          getD_nat_eq_zero (by simp; omega)
        rw [hget2]
        have hk_eq : triTopBound mu = k + 1 := by omega
        dsimp only [invTailPart]
        rw [hk_eq, Nat.Ico_succ_singleton, Finset.sum_singleton]
        omega
    · have hget1 :
          (invHeadPart mu ::
              List.ofFn (fun j : Fin (triTopBound mu) ↦ invTailPart mu j.1)).getD (k + 1) 0 = 0 :=
        getD_nat_eq_zero (by simp; omega)
      have hget2 :
          (invHeadPart mu ::
              List.ofFn (fun j : Fin (triTopBound mu) ↦ invTailPart mu j.1)).getD (k + 2) 0 = 0 :=
        getD_nat_eq_zero (by simp; omega)
      rw [hget1, hget2, triCoeff_eq_zero_of_triTopBound_le mu (by omega)]

private lemma triTopBound_zeroCyclicityToTriangular {m : ℕ} (hm : 1 ≤ m)
    (lam : (2 * m).Partition) (hc : cyclicityIndex lam = 0) :
    triTopBound (zeroCyclicityToTriangular lam hc).1 = (sortedParts lam).length - 1 := by
  have hr_ge2 : 2 ≤ (sortedParts lam).length := by
    by_contra! hlt
    have hr_pos : 0 < (sortedParts lam).length := length_sortedParts_pos_iff.mpr (by omega)
    have hr1 : (sortedParts lam).length = 1 := by omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hr1
    have ha_eq : a = 2 * m := by simpa [ha] using sum_sortedParts lam
    have hind : lam = indiscrete (2 * m) :=
      sortedParts_injective (by rw [ha, ha_eq, sortedParts_indiscrete (by omega)])
    rw [hind, cyclicityIndex_indiscrete] at hc
    omega
  have hsum_raw : (∑ i : Fin (sortedParts lam).length, (sortedParts lam)[i]) = 2 * m :=
    (Fin.sum_univ_getElem (sortedParts lam)).trans (sum_sortedParts lam)
  set r := (sortedParts lam).length
  have hlast_pos : 0 < forwardDiff lam (r - 2) := by
    dsimp only [forwardDiff]
    have h1 : (sortedParts lam).getD (r - 2 + 1) 0 = (sortedParts lam)[r - 1] := by
      have hidx : r - 2 + 1 = r - 1 := by omega
      have hlt : r - 1 < r := by omega
      simp [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    have h2 : (sortedParts lam).getD (r - 2 + 2) 0 = 0 :=
      getD_nat_eq_zero (by omega)
    rw [h1, h2]
    have hpos := pos_of_mem_sortedParts (lam := lam) (List.getElem_mem (n := r - 1) (by omega))
    omega
  have hr_le : r - 2 < m := by
    have hlen_le : r ≤ 2 * m := length_sortedParts_le lam
    rcases le_or_gt r 3 with hr3 | hr4
    · rcases eq_or_ne m 1 with rfl | hm2
      · omega
      · omega
    · have hsum_all : (∑ i : Fin r, (sortedParts lam)[i]) = 2 * m := hsum_raw
      have hc0 := cyclicityIndex_eq_head_sub_sum lam (by omega : 0 < r)
      rw [hc] at hc0
      have hpos_i : ∀ i : Fin (r - 1), 1 ≤ (sortedParts lam)[i.1 + 1] := fun i ↦
        pos_of_mem_sortedParts (lam := lam) (List.getElem_mem (by omega))
      have hsum_odd :
          ((r - 1 : ℕ) : ℤ) ^ 2 ≤
            ∑ i : Fin (r - 1), (2 * ((i : ℤ) + 1) - 1) * ((sortedParts lam)[i.1 + 1] : ℤ) := by
        have hstep :
            ∑ i : Fin (r - 1), (2 * ((i : ℤ) + 1) - 1) ≤
              ∑ i : Fin (r - 1), (2 * ((i : ℤ) + 1) - 1) * ((sortedParts lam)[i.1 + 1] : ℤ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : (1 : ℤ) ≤ (sortedParts lam)[i.1 + 1] := by exact_mod_cast hpos_i i
          have h2 : (0 : ℤ) ≤ 2 * ((i : ℤ) + 1) - 1 := by omega
          nlinarith
        have hsq : ∑ i : Fin (r - 1), (2 * ((i : ℤ) + 1) - 1) = ((r - 1 : ℕ) : ℤ) ^ 2 := by
          generalize r - 1 = k
          induction k with
          | zero => simp
          | succ d ih =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
            rw [ih]
            ring
        linarith
      have h0N : (r - 1) ^ 2 ≤ (sortedParts lam)[0] := by
        have h0Z : ((r - 1 : ℕ) : ℤ) ^ 2 ≤ ((sortedParts lam)[0] : ℤ) := by linarith
        exact_mod_cast h0Z
      have hrest : r - 1 ≤ ∑ i : Fin (r - 1), (sortedParts lam)[i.1 + 1] := by
        calc
          r - 1 = ∑ _ : Fin (r - 1), 1 := by simp
          _ ≤ ∑ i : Fin (r - 1), (sortedParts lam)[i.1 + 1] :=
              Finset.sum_le_sum fun i _ ↦ hpos_i i
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hcast : (∑ i : Fin r, (sortedParts lam)[i]) =
          ∑ i : Fin (k + 1), (sortedParts lam)[i.1]'(by omega) :=
        Fintype.sum_equiv (finCongr hk) _ _ fun i ↦ by simp
      rw [hcast, Fin.sum_univ_succ] at hsum_all
      simp only [Fin.val_zero, Fin.val_succ] at hsum_all
      have hk_eq : k = r - 1 := by omega
      subst hk_eq
      have hsum_ge2 : (r - 1) ^ 2 + (r - 1) ≤ 2 * m := by linarith
      have hsq_lin : 3 * (r - 1) ≤ (r - 1) ^ 2 := by nlinarith
      omega
  have hmem : r - 2 ∈
      (Finset.range m).filter (fun i ↦ 0 < triCoeff (zeroCyclicityToTriangular lam hc).1 i) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_le, ?_⟩
    dsimp only [triCoeff]
    rw [count_zeroCyclicityToTriangular]
    exact hlast_pos
  have hemp :
      (Finset.range m).filter (fun i ↦ 0 < triCoeff (zeroCyclicityToTriangular lam hc).1 i) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨r - 2, hmem⟩
  dsimp only [triTopBound]
  rw [dite_eq_right hemp]
  have hmax_ge : r - 2 ≤
      ((Finset.range m).filter (fun i ↦ 0 < triCoeff (zeroCyclicityToTriangular lam hc).1 i)).max'
        (Finset.nonempty_iff_ne_empty.mpr hemp) :=
    Finset.le_max' _ (r - 2) hmem
  have hmax_le :
      ((Finset.range m).filter (fun i ↦ 0 < triCoeff (zeroCyclicityToTriangular lam hc).1 i)).max'
        (Finset.nonempty_iff_ne_empty.mpr hemp) ≤ r - 2 := by
    refine Finset.max'_le _ _ _ fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    dsimp only [triCoeff] at hi
    rw [count_zeroCyclicityToTriangular] at hi
    by_contra! hgt
    have h0 := forwardDiff_eq_zero_of_le lam (by omega : r - 1 ≤ i)
    omega
  omega

/-- **Theorem 2 (`theorem:triangularbijection`)**: for every `m : ℕ` (in particular every
`m ≥ 1`), partitions of `2m` with cyclicity index `0` are in bijective correspondence with
partitions of `m` into triangular numbers. -/
noncomputable def zeroCyclicityEquivTriangular (m : ℕ) :
    {lam : (2 * m).Partition // cyclicityIndex lam = 0} ≃
      {mu : m.Partition // IsTriangularPartition mu} where
  toFun x := zeroCyclicityToTriangular x.1 x.2
  invFun y := triangularToZeroCyclicity y
  left_inv x := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · ext1
      exact @Subsingleton.elim ((2 * 0).Partition)
        (inferInstanceAs (Subsingleton (0 : ℕ).Partition)) _ _
    · ext1
      apply sortedParts_injective
      dsimp only [triangularToZeroCyclicity]
      rw [sortedParts_equivCast (invPartList_sum _ (zeroCyclicityToTriangular x.1 x.2).2),
        sortedParts_ofPosList _ (invPartList_pairwise _ (zeroCyclicityToTriangular x.1 x.2).2)]
      have hm0 : m ≠ 0 := by omega
      have hlist : invPartList (zeroCyclicityToTriangular x.1 x.2).1 =
          invHeadPart (zeroCyclicityToTriangular x.1 x.2).1 ::
            List.ofFn (fun j : Fin (triTopBound (zeroCyclicityToTriangular x.1 x.2).1) ↦
              invTailPart (zeroCyclicityToTriangular x.1 x.2).1 j.1) := by
        dsimp only [invPartList]
        exact ite_eq_right hm0
      rw [hlist]
      have hK := triTopBound_zeroCyclicityToTriangular hm x.1 x.2
      set r := (sortedParts x.1).length
      have htail_eq : ∀ j : ℕ, (hj : j < r - 1) →
          invTailPart (zeroCyclicityToTriangular x.1 x.2).1 j =
            (sortedParts x.1)[j + 1]'(by omega) := by
        intro j hj
        dsimp only [invTailPart, triCoeff]
        simp_rw [count_zeroCyclicityToTriangular, forwardDiff]
        rw [hK]
        have habel := abel_sum_Ico (fun u ↦ (sortedParts x.1).getD (u + 1) 0)
          (fun u _ ↦ forwardDiff_tail_antitone x.1 u)
          (getD_nat_eq_zero (by omega)) (by omega : j ≤ r - 1)
        rw [habel]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j + 1 < r)]
      have hr_pos : 0 < r := length_sortedParts_pos_iff.mpr (by omega)
      have hhead_eq : invHeadPart (zeroCyclicityToTriangular x.1 x.2).1 =
          (sortedParts x.1)[0]'hr_pos := by
        have hc0 := cyclicityIndex_eq_head_sub_sum x.1 hr_pos
        rw [x.2] at hc0
        have hheadZ :
            ((sortedParts x.1)[0]'hr_pos : ℤ) =
              ∑ i : Fin (r - 1),
                (2 * ((i : ℤ) + 1) - 1) * ((sortedParts x.1)[i.1 + 1]'(by omega) : ℤ) := by
          linarith
        have hheadN :
            (sortedParts x.1)[0]'hr_pos =
              ∑ i : Fin (r - 1), (2 * (i.1 + 1) - 1) * (sortedParts x.1)[i.1 + 1]'(by omega) := by
          zify
          refine hheadZ.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
          have hi1 : 1 ≤ 2 * (i.1 + 1) := by omega
          rw [Nat.cast_sub hi1]
          push_cast
          rfl
        dsimp only [invHeadPart]
        rw [hK, ← Fin.sum_univ_eq_sum_range, hheadN]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [htail_eq i.1 i.isLt]
        have hi1 : 1 ≤ 2 * (i.1 + 1) := by omega
        have hcoeff_eq : 2 * (i.1 + 1) - 1 = 2 * i.1 + 1 := by omega
        rw [hcoeff_eq]
      rw [hhead_eq]
      apply List.ext_getElem
      · simp only [List.length_cons, List.length_ofFn, hK]
        omega
      · intro idx h1 h2
        rcases idx with _ | j
        · simp
        · simp only [List.getElem_cons_succ, List.getElem_ofFn]
          exact htail_eq j (by simp [hK] at h1; omega)
  right_inv y := by
    ext1
    apply Nat.Partition.ext
    rw [parts_eq_sum_triCoeff y.1 y.2 (le_refl m)]
    dsimp only [zeroCyclicityToTriangular, triangularToZeroCyclicity]
    simp_rw [forwardDiff_invPartList y.1 y.2]
    have hlen :
        (sortedParts (Equiv.cast (congrArg Nat.Partition (invPartList_sum y.1 y.2))
          (ofPosList (invPartList y.1) (invPartList_pos y.1 y.2)))).length - 1 =
          triTopBound y.1 := by
      rw [sortedParts_equivCast (invPartList_sum y.1 y.2),
        sortedParts_ofPosList _ (invPartList_pairwise y.1 y.2)]
      by_cases hm0 : m = 0
      · subst hm0
        have hK0 : triTopBound y.1 = 0 := Nat.eq_zero_of_le_zero (triTopBound_le y.1)
        simp [invPartList, hK0]
      · dsimp only [invPartList]
        rw [ite_eq_right hm0]
        simp
    rw [hlen]
    have hK_le := triTopBound_le y.1
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hK_le
    have hrange : Finset.range m = Finset.range (triTopBound y.1 + d) :=
      congrArg Finset.range hd
    rw [hrange, Finset.sum_range_add]
    have htail0 :
        ∑ j ∈ Finset.range d,
          Multiset.replicate (triCoeff y.1 (triTopBound y.1 + j))
            (triangularNumber (triTopBound y.1 + j + 1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have h0 : triCoeff y.1 (triTopBound y.1 + j) = 0 :=
          triCoeff_eq_zero_of_triTopBound_le y.1 (Nat.le_add_right _ _)
        simp [h0]
    rw [htail0, add_zero]

/-- `z(m)` equals the number of partitions of `m` into triangular numbers. -/
theorem evenZeroCyclicityCount_eq_card_restricted (m : ℕ) :
    evenZeroCyclicityCount m = (Nat.Partition.restricted m IsTriangularNumber).card := by
  rw [evenZeroCyclicityCount_def, zeroCyclicityCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  have e1 : ↥(Finset.univ.filter fun lam : (2 * m).Partition ↦ cyclicityIndex lam = 0) ≃
      {lam : (2 * m).Partition // cyclicityIndex lam = 0} :=
    Equiv.subtypeEquivRight fun lam ↦ by simp
  have e2 : {mu : m.Partition // IsTriangularPartition mu} ≃
      ↥(Nat.Partition.restricted m IsTriangularNumber) :=
    Equiv.subtypeEquivRight fun mu ↦ (mem_restricted_isTriangularNumber_iff mu).symm
  exact Fintype.card_congr ((e1.trans (zeroCyclicityEquivTriangular m)).trans e2)

/-! ### 4. Worked examples from Section 5 -/

/-- Sample partition `(8, 5, 1)` of `14 = 2 * 7`. -/
def samplePart14_851 : (2 * 7).Partition :=
  ofPosList [8, 5, 1] (by decide)

/-- Sample partition `(3, 3, 1)` of `7`. -/
def samplePart7_331 : (7 : ℕ).Partition :=
  ofPosList [3, 3, 1] (by decide)

/-- Sample partition `(9, 3, 2)` of `14 = 2 * 7`. -/
def samplePart14_932 : (2 * 7).Partition :=
  ofPosList [9, 3, 2] (by decide)

/-- First worked example in Section 5: `(8, 5, 1)` of `14` has cyclicity index `0` and maps under
`zeroCyclicityToTriangular` to `[3, 1, 1, 1, 1]`, the partition `7 = 1 + 1 + 1 + 1 + 3` into
triangular numbers. -/
theorem example_fourteen_eight_five_one :
    have hc : cyclicityIndex samplePart14_851 = 0 := by
      have hsp : sortedParts samplePart14_851 = [8, 5, 1] :=
        sortedParts_ofPosList [8, 5, 1] (by decide) (by decide)
      rw [cyclicityIndex_eq_sum_of_sortedParts hsp]
      decide
    sortedParts (zeroCyclicityToTriangular samplePart14_851 hc).1 = [3, 1, 1, 1, 1] := by
  intro hc
  apply List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ le_antisymm hba hab)
    (pairwise_sortedParts _) (by decide)
  rw [← Multiset.coe_eq_coe, coe_sortedParts]
  have hsp : sortedParts samplePart14_851 = [8, 5, 1] :=
    sortedParts_ofPosList [8, 5, 1] (by decide) (by decide)
  dsimp only [zeroCyclicityToTriangular, forwardDiff]
  rw [hsp]
  decide

/-- Second worked example in Section 5: `7 = 1 + 3 + 3` (`[3, 3, 1]`) maps under
`triangularToZeroCyclicity` to `(9, 3, 2)`, a partition of `14` with cyclicity index `0`. -/
theorem example_fourteen_nine_three_two :
    have htri : IsTriangularPartition samplePart7_331 := by
      intro x hx
      rw [samplePart7_331, parts_ofPosList, Multiset.mem_coe] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
    sortedParts (triangularToZeroCyclicity ⟨samplePart7_331, htri⟩).1 = [9, 3, 2] := by
  intro htri
  have heq :
      (triangularToZeroCyclicity ⟨samplePart7_331, htri⟩).1 =
        ((zeroCyclicityEquivTriangular 7).symm ⟨samplePart7_331, htri⟩).1 := rfl
  have hsp : sortedParts samplePart14_932 = [9, 3, 2] :=
    sortedParts_ofPosList [9, 3, 2] (by decide) (by decide)
  have hlam_c : cyclicityIndex samplePart14_932 = 0 := by
    rw [cyclicityIndex_eq_sum_of_sortedParts hsp]
    decide
  have hfwd : (zeroCyclicityEquivTriangular 7) ⟨samplePart14_932, hlam_c⟩ =
      ⟨samplePart7_331, htri⟩ := by
    ext1
    apply Nat.Partition.ext
    have hmu_parts : samplePart7_331.parts = ([3, 3, 1] : Multiset ℕ) := by
      dsimp only [samplePart7_331]
      rw [parts_ofPosList]
    rw [hmu_parts, ← coe_sortedParts]
    symm
    apply congrArg Multiset.ofList
    symm
    apply List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ le_antisymm hba hab)
      (pairwise_sortedParts _) (by decide)
    rw [← Multiset.coe_eq_coe, coe_sortedParts]
    have hparts : ((zeroCyclicityEquivTriangular 7) ⟨samplePart14_932, hlam_c⟩).1.parts =
        ∑ j ∈ Finset.range ((sortedParts samplePart14_932).length - 1),
          Multiset.replicate (forwardDiff samplePart14_932 j) (triangularNumber (j + 1)) := rfl
    rw [hparts, hsp]
    dsimp only [forwardDiff]
    rw [hsp]
    decide
  rw [heq, ← hfwd, Equiv.symm_apply_apply]
  exact hsp

/-- Third worked example in Section 5: for every `m ≥ 1`, the partition `(1, 1, ..., 1)` of `m`
into triangular numbers corresponds to the partition `(m, m)` of `2m` with cyclicity index `0`. -/
theorem example_triangular_ones_pair {m : ℕ} (hm : 1 ≤ m) :
    have htri : IsTriangularPartition (TauCeti.Nat.Partition.ones m) := by
      intro x hx
      rw [TauCeti.Nat.Partition.ones_parts, Multiset.mem_replicate] at hx
      rw [hx.2]
      exact ⟨1, le_rfl, rfl⟩
    sortedParts (triangularToZeroCyclicity ⟨TauCeti.Nat.Partition.ones m, htri⟩).1 = [m, m] := by
  intro htri
  obtain ⟨lam, hs, _, hc⟩ := exists_sortedParts_pair_cyclicityIndex_eq_zero hm
  have heq :
      (triangularToZeroCyclicity ⟨TauCeti.Nat.Partition.ones m, htri⟩).1 =
        ((zeroCyclicityEquivTriangular m).symm ⟨TauCeti.Nat.Partition.ones m, htri⟩).1 := rfl
  have hfwd :
      (zeroCyclicityEquivTriangular m) ⟨lam, hc⟩ = ⟨TauCeti.Nat.Partition.ones m, htri⟩ := by
    ext1
    apply Nat.Partition.ext
    rw [TauCeti.Nat.Partition.ones_parts]
    have hparts : ((zeroCyclicityEquivTriangular m) ⟨lam, hc⟩).1.parts =
        ∑ j ∈ Finset.range ((sortedParts lam).length - 1),
          Multiset.replicate (forwardDiff lam j) (triangularNumber (j + 1)) := rfl
    rw [hparts, hs]
    have hlen : ([m, m] : List ℕ).length - 1 = 1 := rfl
    rw [hlen, Finset.sum_range_one]
    simp [forwardDiff, List.getD_eq_getElem?_getD, hs]
  rw [heq, ← hfwd, Equiv.symm_apply_apply]
  exact hs

end Papers.arxiv_2111_12031

end
