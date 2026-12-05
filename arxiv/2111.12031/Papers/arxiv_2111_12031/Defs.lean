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

public import TauCeti.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Tactic.Ring

/-!
# Attainable Partitions, Cyclicity Index, and Growth Bounds

Foundational definitions, extremal cyclicity bounds, parity properties, primary and secondary
additions, and counting recurrences for attainable integer partitions associated to class groups
of imaginary quadratic number fields (`arXiv:2111.12031v1`).

## Main declarations

* **Decreasingly Sorted Parts**:
  - `Papers.arxiv_2111_12031.sortedParts`: decreasingly sorted list of parts `(n₁, ..., nᵣ)` of a
    partition `lam : n.Partition`, with `sortedParts_def`, `coe_sortedParts`,
    `length_sortedParts`, `sum_sortedParts`, `sortedParts_injective`, `pairwise_sortedParts`,
    `sortedParts_antitone`, `pos_of_mem_sortedParts`, `sortedParts_zero`,
    `sortedParts_indiscrete`, and `sortedParts_ones`.
  - `Papers.arxiv_2111_12031.ofPosList`: constructor from a list of positive integers, with
    `parts_ofPosList` and `sortedParts_ofPosList`.
* **Cyclicity Index and Attainability**:
  - `Papers.arxiv_2111_12031.cyclicityIndex`: the cyclicity index
    `∑ i, (3 - 2 * (i + 1)) * (sortedParts lam)[i]`, with `cyclicityIndex_def`,
    `cyclicityIndex_eq_sum_fin`, head-tail splitting lemmas, `cyclicityIndex_zero`,
    `cyclicityIndex_indiscrete`, `cyclicityIndex_ones`, `cyclicityIndex_pair`, and
    `cyclicityIndex_triple`.
  - `Papers.arxiv_2111_12031.IsAttainable`: predicate `0 ≤ (cyclicityIndex lam)`, with
  `isAttainable_def`,
    `isAttainable_iff`, and `instDecidablePredIsAttainable`.
  - `Papers.arxiv_2111_12031.attainableCount`, `Papers.arxiv_2111_12031.zeroCyclicityCount`, and
    `Papers.arxiv_2111_12031.evenZeroCyclicityCount`: counting functions `a(n)`, `z₀(n)`, and
    `z(m)`, with
    values at `0`, `1`, `2`.
* **Extremal Bounds and Parity**:
  - `Papers.arxiv_2111_12031.cyclicityIndex_le`,
  `Papers.arxiv_2111_12031.cyclicityIndex_eq_self_iff`,
    `Papers.arxiv_2111_12031.cyclicityIndex_le_sub_two_of_ne_indiscrete`, and
    `Papers.arxiv_2111_12031.one_sub_sq_le_cyclicityIndex`.
  - `Papers.arxiv_2111_12031.cyclicityIndex_mod_two`,
  `Papers.arxiv_2111_12031.even_cyclicityIndex_iff`, and
    `Papers.arxiv_2111_12031.zeroCyclicityCount_two_mul_add_one`.
* **Primary and Secondary Additions & Growth**:
  - `Papers.arxiv_2111_12031.primaryAdd`, `Papers.arxiv_2111_12031.primarySub`,
  `Papers.arxiv_2111_12031.CanSecondaryAdd`,
    and `Papers.arxiv_2111_12031.secondaryAdd`, with `cyclicityIndex_primaryAdd`,
    `primaryAdd_injective`, `isAttainable_primaryAdd`, `cyclicityIndex_secondaryAdd`, and
    `ne_primaryAdd_of_cyclicityIndex_eq_zero`.
  - `Papers.arxiv_2111_12031.zero_le_cyclicityIndex_of_isAttainable`,
    `Papers.arxiv_2111_12031.one_le_cyclicityIndex_of_isAttainable_odd`,
    `Papers.arxiv_2111_12031.exists_isAttainable_cyclicityIndex_eq_zero_even`, and
    `Papers.arxiv_2111_12031.exists_isAttainable_cyclicityIndex_eq_one_odd`.
  - `Papers.arxiv_2111_12031.primaryAddEquivPosCyclicity`,
  `Papers.arxiv_2111_12031.attainableCount_succ`,
    `Papers.arxiv_2111_12031.attainableCount_two_mul_add_one`,
    `Papers.arxiv_2111_12031.exists_primaryAdd_eq_of_isAttainable_two_mul_add_one`, and
    `Papers.arxiv_2111_12031.attainableCount_two_mul_add_one_lt_two_mul_add_two`.

## Source correspondence

* Section 1 & Section 3 (`Papers.arxiv_2111_12031.cyclicityIndex`,
`Papers.arxiv_2111_12031.IsAttainable`,
  `Papers.arxiv_2111_12031.cyclicityIndex_le`,
  `Papers.arxiv_2111_12031.cyclicityIndex_eq_self_iff`,
  `Papers.arxiv_2111_12031.one_sub_sq_le_cyclicityIndex`).
* Section 3, `` (`Papers.arxiv_2111_12031.cyclicityIndex_mod_two`,
  `Papers.arxiv_2111_12031.even_cyclicityIndex_iff`,
  `Papers.arxiv_2111_12031.zeroCyclicityCount_two_mul_add_one`).
* Section 3, `` (`Papers.arxiv_2111_12031.primaryAdd`,
  `Papers.arxiv_2111_12031.CanSecondaryAdd`, `Papers.arxiv_2111_12031.secondaryAdd`,
  `Papers.arxiv_2111_12031.cyclicityIndex_primaryAdd`,
  `Papers.arxiv_2111_12031.cyclicityIndex_secondaryAdd`,
  `Papers.arxiv_2111_12031.ne_primaryAdd_of_cyclicityIndex_eq_zero`).
* Section 3, ``
  (`Papers.arxiv_2111_12031.zero_le_cyclicityIndex_of_isAttainable`,
  `Papers.arxiv_2111_12031.one_le_cyclicityIndex_of_isAttainable_odd`,
  `Papers.arxiv_2111_12031.exists_isAttainable_cyclicityIndex_eq_zero_even`,
  `Papers.arxiv_2111_12031.exists_isAttainable_cyclicityIndex_eq_one_odd`).
* Section 3, ``
(`Papers.arxiv_2111_12031.primaryAddEquivPosCyclicity`,
  `Papers.arxiv_2111_12031.attainableCount_succ`).
* Section 3, ``
(`Papers.arxiv_2111_12031.attainableCount_two_mul_add_one`,
  `Papers.arxiv_2111_12031.exists_primaryAdd_eq_of_isAttainable_two_mul_add_one`).
* Section 3, ``
  (`Papers.arxiv_2111_12031.attainableCount_two_mul_add_one_lt_two_mul_add_two`).

## Formalization Notes

* Statement discrepancy (Section 3, secondary-addition cyclicity formula and primary-addition
  exclusion): the source states $c(\lambda') = c(\lambda) - 1$ for a secondary addition $\lambda''$
  (a typographical prime in place of $\lambda''$), and states without an attainability restriction
  that a partition with $c(\lambda) = 0$ cannot be obtained via a secondary addition. In fact,
  secondary additions satisfy $c(\lambda'') = c(\lambda) - 1$, and a partition with
  $c(\lambda) = 0$ (such as $(4,1,1)$ of $6$, which is the primary addition to $(3,1,1)$ of $5$
  with $c = -1$) can arise as a primary addition to a non-attainable partition or as a secondary
  addition, but cannot arise as a primary addition to an attainable partition
  (`Papers.arxiv_2111_12031.ne_primaryAdd_of_cyclicityIndex_eq_zero`).
* Table discrepancy (Section 3, table of attainable partitions for $n \le 15$): the row for $n = 2$
  lists $(3), (2,1)$ instead of $(2), (1,1)$ (`Papers.arxiv_2111_12031.attainableCount_two`).
-/

@[expose] public section

namespace Papers.arxiv_2111_12031

open Nat.Partition

/-! ### 1. Decreasingly sorted parts -/

/-- The decreasingly sorted list of parts `(n₁, n₂, ..., nᵣ)` of a partition `lam : n.Partition`. -/
def sortedParts {n : ℕ} (lam : n.Partition) : List ℕ :=
  lam.parts.sort (· ≥ ·)

/-- Definitional unfolding of `Nat.Partition.sortedParts`. -/
theorem sortedParts_def {n : ℕ} (lam : n.Partition) :
    (sortedParts lam) = lam.parts.sort (· ≥ ·) :=
  rfl

@[simp]
theorem coe_sortedParts {n : ℕ} (lam : n.Partition) :
    ((sortedParts lam) : Multiset ℕ) = lam.parts :=
  Multiset.sort_eq _ _

@[simp]
theorem length_sortedParts {n : ℕ} (lam : n.Partition) :
    (sortedParts lam).length = lam.parts.card :=
  Multiset.length_sort _

@[simp]
theorem sum_sortedParts {n : ℕ} (lam : n.Partition) :
    (sortedParts lam).sum = n :=
  sum_sort_parts lam

/-- A partition is uniquely determined by its decreasingly sorted list of parts. -/
theorem sortedParts_injective {n : ℕ} : Function.Injective (sortedParts (n := n)) :=
  sort_parts_injective

/-- The list `(sortedParts lam)` is pairwise weakly decreasing. -/
theorem pairwise_sortedParts {n : ℕ} (lam : n.Partition) :
    (sortedParts lam).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

/-- Indexing into `(sortedParts lam)` is antitone. -/
theorem sortedParts_antitone {n : ℕ} (lam : n.Partition) :
    Antitone (fun i : Fin (sortedParts lam).length ↦ (sortedParts lam)[i]) := by
  intro i j hij
  rcases eq_or_lt_of_le (Fin.le_def.mp hij) with heq | hlt
  · have : i = j := Fin.ext heq
    subst this
    exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (pairwise_sortedParts lam)) i j i.isLt j.isLt hlt

/-- Every entry of `(sortedParts lam)` is positive. -/
theorem pos_of_mem_sortedParts {n : ℕ} {lam : n.Partition} {x : ℕ}
    (hx : x ∈ (sortedParts lam)) : 0 < x := by
  have hx' : x ∈ lam.parts := by simpa [← coe_sortedParts] using hx
  exact lam.parts_pos hx'

/-- A partition of `n` has at most `n` parts. -/
theorem length_sortedParts_le {n : ℕ} (lam : n.Partition) :
    (sortedParts lam).length ≤ n := by
  rw [length_sortedParts]
  exact lam.card_parts_le

@[simp]
theorem sortedParts_eq_nil_iff {n : ℕ} {lam : n.Partition} :
    (sortedParts lam) = [] ↔ n = 0 := by
  constructor
  · intro h
    have hsum := (sum_sortedParts lam)
    rw [h, List.sum_nil] at hsum
    exact hsum.symm
  · rintro rfl
    rw [sortedParts_def, partition_zero_parts]
    simp

theorem length_sortedParts_pos_iff {n : ℕ} {lam : n.Partition} :
    0 < (sortedParts lam).length ↔ 0 < n := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, ne_eq, List.length_eq_zero_iff,
    sortedParts_eq_nil_iff]

@[simp]
theorem sortedParts_zero (lam : (0 : ℕ).Partition) :
    (sortedParts lam) = [] :=
  sortedParts_eq_nil_iff.mpr rfl

@[simp]
theorem sortedParts_one (lam : (1 : ℕ).Partition) :
    (sortedParts lam) = [1] := by
  rw [sortedParts_def, partition_one_parts, Multiset.sort_singleton]

@[simp]
theorem sortedParts_indiscrete {n : ℕ} (hn : n ≠ 0) :
    (sortedParts (indiscrete n)) = [n] := by
  rw [sortedParts_def, indiscrete_parts hn, Multiset.sort_singleton]

private theorem sort_ge_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  have hperm : ((l : Multiset ℕ).sort (· ≥ ·)).Perm l := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
  exact hperm.eq_of_pairwise (fun a b _ _ hab hba ↦ le_antisymm hba hab)
    (Multiset.pairwise_sort _ _) hl

private theorem sortedParts_ofSums_eq {n : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) (hsum : (Multiset.ofList l).sum = n) :
    (sortedParts (ofSums n (Multiset.ofList l) hsum)) = l := by
  have hfilt : Multiset.filter (· ≠ 0) (Multiset.ofList l) = Multiset.ofList l :=
    Multiset.filter_eq_self.mpr fun x hx ↦ (hpos x (Multiset.mem_coe.mp hx)).ne'
  rw [sortedParts_def, ofSums_parts, hfilt]
  exact sort_ge_of_pairwise hl

@[simp]
theorem sortedParts_ones (n : ℕ) :
    (sortedParts (TauCeti.Nat.Partition.ones n)) = List.replicate n 1 := by
  rw [sortedParts_def, TauCeti.Nat.Partition.ones_parts, ← Multiset.coe_replicate]
  exact sort_ge_of_pairwise (List.pairwise_replicate.mpr (Or.inr le_rfl))

/-- Construct a partition of `l.sum` from a list `l` of positive integers. -/
def ofPosList (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) : l.sum.Partition where
  parts := (l : Multiset ℕ)
  parts_pos hx := hpos _ (Multiset.mem_coe.mp hx)
  parts_sum := Multiset.sum_coe l

@[simp]
theorem parts_ofPosList (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) :
    (ofPosList l hpos).parts = (l : Multiset ℕ) :=
  rfl

@[simp]
theorem sortedParts_ofPosList (l : List ℕ) (hl : l.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) :
    (sortedParts (ofPosList l hpos)) = l := by
  rw [sortedParts_def, parts_ofPosList]
  exact sort_ge_of_pairwise hl

theorem sortedParts_equivCast {m n : ℕ} (h : m = n) (lam : m.Partition) :
    (sortedParts (Equiv.cast (congrArg Nat.Partition h) lam)) = (sortedParts lam) := by
  subst h
  rfl

/-! ### 2. Cyclicity index -/

/-- The cyclicity index `c(λ) = ∑ᵢ (3 - 2i) nᵢ` of a partition `lam : n.Partition`, indexed
0-based over `(sortedParts lam)`. -/
def cyclicityIndex {n : ℕ} (lam : n.Partition) : ℤ :=
  ∑ i : Fin (sortedParts lam).length,
    (3 - 2 * ((i : ℤ) + 1)) * ((sortedParts lam)[i] : ℤ)

/-- Definitional unfolding of `Nat.Partition.cyclicityIndex`. -/
theorem cyclicityIndex_def {n : ℕ} (lam : n.Partition) :
    (cyclicityIndex lam) =
      ∑ i : Fin (sortedParts lam).length,
        (3 - 2 * ((i : ℤ) + 1)) * ((sortedParts lam)[i] : ℤ) :=
  rfl

/-- Evaluating `(cyclicityIndex lam)` via an explicit list equality `(sortedParts lam) = l`. -/
theorem cyclicityIndex_eq_sum_of_sortedParts {n : ℕ} {lam : n.Partition} {l : List ℕ}
    (h : (sortedParts lam) = l) :
    (cyclicityIndex lam) =
      ∑ i : Fin l.length, (3 - 2 * ((i : ℤ) + 1)) * (l[i] : ℤ) := by
  rw [cyclicityIndex_def]
  refine Fintype.sum_equiv (finCongr (by rw [h])) _ _ fun i ↦ ?_
  simp [h]

/-- Rewriting `(cyclicityIndex lam)` with 0-based weights `1 - 2 * i`. -/
theorem cyclicityIndex_eq_sum_fin {n : ℕ} (lam : n.Partition) :
    (cyclicityIndex lam) =
      ∑ i : Fin (sortedParts lam).length,
        (1 - 2 * (i : ℤ)) * ((sortedParts lam)[i] : ℤ) := by
  rw [cyclicityIndex_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Expressing `(cyclicityIndex lam)` as `n - 2 * ∑ i, i * nᵢ`. -/
theorem cyclicityIndex_eq_sub_two_mul_sum {n : ℕ} (lam : n.Partition) :
    (cyclicityIndex lam) =
      (n : ℤ) - 2 * ∑ i : Fin (sortedParts lam).length, (i : ℤ) * ((sortedParts lam)[i] : ℤ) := by
  rw [cyclicityIndex_eq_sum_fin]
  have hsub : ∀ i : Fin (sortedParts lam).length,
      (1 - 2 * (i : ℤ)) * ((sortedParts lam)[i] : ℤ) =
        ((sortedParts lam)[i] : ℤ) - 2 * ((i : ℤ) * ((sortedParts lam)[i] : ℤ)) := fun i ↦ by ring
  simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum : (∑ i : Fin (sortedParts lam).length, ((sortedParts lam)[i] : ℤ)) = n := by
    have hnat : (∑ i : Fin (sortedParts lam).length, (sortedParts lam)[i]) = n := by
      simp [Fin.sum_univ_getElem]
    exact_mod_cast hnat
  rw [hsum]

/-- Splitting `(cyclicityIndex lam)` into the largest part `n₁` minus the weighted tail sum over
indices `i ≥ 1` (for nonempty partitions). -/
theorem cyclicityIndex_eq_head_sub_sum {n : ℕ} (lam : n.Partition)
    (hr : 0 < (sortedParts lam).length) :
    (cyclicityIndex lam) =
      ((sortedParts lam)[0] : ℤ) -
        ∑ i : Fin ((sortedParts lam).length - 1),
          (2 * ((i : ℤ) + 1) - 1) * ((sortedParts lam)[i.1 + 1] : ℤ) := by
  rw [cyclicityIndex_def]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hcast :
      (∑ i : Fin (sortedParts lam).length,
          (3 - 2 * ((i : ℤ) + 1)) * ((sortedParts lam)[i] : ℤ)) =
        ∑ i : Fin (k + 1),
          (3 - 2 * ((i : ℤ) + 1)) * ((sortedParts lam)[i.1]'(by omega) : ℤ) :=
    Fintype.sum_equiv (finCongr hk) _ _ fun i ↦ by simp
  rw [hcast, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add]
  have h0 : (3 - 2 * 1 : ℤ) * ((sortedParts lam)[0] : ℤ) = (sortedParts lam)[0] := by ring
  rw [h0]
  have hksub : k = (sortedParts lam).length - 1 := by omega
  have htail :
      (∑ x : Fin k,
          (3 - 2 * ((x.succ : ℤ) + 1)) * ((sortedParts lam)[x.succ.1]'(by omega) : ℤ)) =
        - ∑ i : Fin ((sortedParts lam).length - 1),
            (2 * ((i : ℤ) + 1) - 1) * ((sortedParts lam)[i.1 + 1] : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (finCongr hksub) _ _ fun x ↦ ?_
    simp only [finCongr_apply, Fin.val_cast, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  rw [htail, sub_eq_add_neg]

/-- Splitting `(cyclicityIndex lam)` into `n₁` minus the sum over `i : Fin r` with `0 < i`. -/
theorem cyclicityIndex_eq_head_sub_sum_filter {n : ℕ} (lam : n.Partition)
    (hr : 0 < (sortedParts lam).length) :
    (cyclicityIndex lam) =
      ((sortedParts lam)[0] : ℤ) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin (sortedParts lam).length ↦ 0 < (i : ℕ)),
          (2 * (i : ℤ) - 1) * ((sortedParts lam)[i] : ℤ) := by
  rw [cyclicityIndex_eq_head_sub_sum lam hr]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ ⟨i.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro i₁ _ i₂ _ h; ext; simpa [Fin.ext_iff] using h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp only
    omega
  · intro i _
    simp only [Fin.getElem_fin, Nat.cast_add, Nat.cast_one]

/-- Head-tail formula for `(cyclicityIndex lam)` when `(sortedParts lam) = a :: t`. -/
theorem cyclicityIndex_eq_head_sub_tail {n : ℕ} {lam : n.Partition} {a : ℕ} {t : List ℕ}
    (h : (sortedParts lam) = a :: t) :
    (cyclicityIndex lam) =
      (a : ℤ) - ∑ i : Fin t.length, (2 * (i : ℤ) + 1) * (t[i] : ℤ) := by
  have hr : 0 < (sortedParts lam).length := by rw [h]; simp
  rw [cyclicityIndex_eq_head_sub_sum lam hr]
  have hlen : (sortedParts lam).length - 1 = t.length := by rw [h]; simp
  have hhead : (sortedParts lam)[0] = a := by simp [h]
  rw [hhead]
  congr 1
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
  have hget : (sortedParts lam)[i.1 + 1] = t[i.1]'(by omega) := by simp [h]
  rw [hget]
  simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin]
  ring

theorem cyclicityIndex_equivCast {m n : ℕ} (h : m = n) (lam : m.Partition) :
    (cyclicityIndex (Equiv.cast (congrArg Nat.Partition h) lam)) = (cyclicityIndex lam) := by
  subst h
  rfl

/-- Evaluating `cyclicityIndex` on a partition constructed via `ofPosList`. -/
theorem cyclicityIndex_ofPosList (l : List ℕ) (hl : l.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) :
    (cyclicityIndex (ofPosList l hpos)) =
      ∑ i : Fin l.length, (3 - 2 * ((i : ℤ) + 1)) * (l[i] : ℤ) :=
  cyclicityIndex_eq_sum_of_sortedParts (sortedParts_ofPosList l hl hpos)

@[simp]
theorem cyclicityIndex_zero (lam : (0 : ℕ).Partition) :
    (cyclicityIndex lam) = 0 := by
  rw [cyclicityIndex_def]
  simp

@[simp]
theorem cyclicityIndex_indiscrete (n : ℕ) :
    (cyclicityIndex (indiscrete n)) = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [cyclicityIndex_eq_sum_of_sortedParts (sortedParts_indiscrete hn)]
    simp

/-- The cyclicity index of `(1ⁿ)` is `1 - (n - 1)^2` for every `n : ℕ`. -/
theorem cyclicityIndex_ones (n : ℕ) :
    (cyclicityIndex (TauCeti.Nat.Partition.ones n)) = 1 - ((n : ℤ) - 1) ^ 2 := by
  rw [cyclicityIndex_eq_sum_of_sortedParts (sortedParts_ones n)]
  have hsum :
      (∑ i : Fin (List.replicate n (1 : ℕ)).length,
          (3 - 2 * ((i : ℤ) + 1)) * ((List.replicate n (1 : ℕ))[i] : ℤ)) =
        ∑ i : Fin n, (3 - 2 * ((i : ℤ) + 1)) := by
    refine Fintype.sum_equiv (finCongr (List.length_replicate)) _ _ fun i ↦ ?_
    simp
  rw [hsum]
  clear hsum
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [ih]
    ring

/-- The cyclicity index of a two-part partition `(a, b)` with `a ≥ b ≥ 1` is `a - b`. -/
theorem cyclicityIndex_pair {a b : ℕ} (hab : b ≤ a) (hb : 1 ≤ b) :
    (cyclicityIndex (ofPosList [a, b] (by simp; omega))) =
      (a : ℤ) - b := by
  rw [cyclicityIndex_ofPosList _ (by simp [hab])]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two]
  simp
  ring

/-- The cyclicity index of a three-part partition `(a, b, c)` with `a ≥ b ≥ c ≥ 1` is
`a - b - 3c`. -/
theorem cyclicityIndex_triple {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) (hc : 1 ≤ c) :
    (cyclicityIndex (ofPosList [a, b, c] (by simp; omega))) = (a : ℤ) - b - 3 * c := by
  rw [cyclicityIndex_ofPosList _ (by simp [hab, hbc, hbc.trans hab])]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_three]
  simp
  ring

/-! ### 3. Attainability and counting functions -/

/-- A partition `lam` is attainable if its cyclicity index is nonnegative (`c(lam) ≥ 0`). -/
def IsAttainable {n : ℕ} (lam : n.Partition) : Prop :=
  0 ≤ (cyclicityIndex lam)

/-- Definitional unfolding of `Nat.Partition.IsAttainable`. -/
theorem isAttainable_def {n : ℕ} (lam : n.Partition) :
    (IsAttainable lam) ↔ 0 ≤ (cyclicityIndex lam) :=
  Iff.rfl

@[simp, grind =]
theorem isAttainable_iff {n : ℕ} (lam : n.Partition) :
    (IsAttainable lam) ↔ 0 ≤ (cyclicityIndex lam) :=
  Iff.rfl

/-- Decidability of `Nat.Partition.IsAttainable`. -/
instance instDecidablePredIsAttainable (n : ℕ) :
    DecidablePred (IsAttainable (n := n)) :=
  fun lam ↦ decidable_of_iff (0 ≤ (cyclicityIndex lam)) (isAttainable_iff lam).symm

/-- Transporting a partition along an equality preserves attainability. -/
theorem isAttainable_equivCast {m n : ℕ} (h : m = n) (lam : m.Partition) :
    (IsAttainable (Equiv.cast (congrArg Nat.Partition h) lam)) ↔ (IsAttainable lam) := by
  rw [isAttainable_iff, isAttainable_iff, cyclicityIndex_equivCast h lam]

/-- The coarsest partition `(n)` is always attainable. -/
theorem isAttainable_indiscrete (n : ℕ) : (IsAttainable (indiscrete n)) := by
  simp

/-- The number `a(n)` of attainable partitions of `n`, with `a(0) = 1`. -/
noncomputable def attainableCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun lam : n.Partition ↦ (IsAttainable lam)).card

/-- Definitional unfolding of `Nat.Partition.attainableCount`. -/
theorem attainableCount_def (n : ℕ) :
    attainableCount n =
      (Finset.univ.filter fun lam : n.Partition ↦ (IsAttainable lam)).card :=
  rfl

/-- The number `z₀(n)` of partitions of `n` with cyclicity index `0`, with `z₀(0) = 1`. -/
noncomputable def zeroCyclicityCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun lam : n.Partition ↦ (cyclicityIndex lam) = 0).card

/-- Definitional unfolding of `Nat.Partition.zeroCyclicityCount`. -/
theorem zeroCyclicityCount_def (n : ℕ) :
    zeroCyclicityCount n =
      (Finset.univ.filter fun lam : n.Partition ↦ (cyclicityIndex lam) = 0).card :=
  rfl

/-- The number `z(m) = z₀(2m)` of partitions of `2m` with cyclicity index `0`. -/
noncomputable def evenZeroCyclicityCount (m : ℕ) : ℕ :=
  zeroCyclicityCount (2 * m)

/-- Definitional unfolding of `Nat.Partition.evenZeroCyclicityCount`. -/
theorem evenZeroCyclicityCount_def (m : ℕ) :
    evenZeroCyclicityCount m = zeroCyclicityCount (2 * m) :=
  rfl

@[simp]
theorem attainableCount_zero : attainableCount 0 = 1 := by
  rw [attainableCount_def, Finset.filter_true_of_mem]
  · simp
  · intro lam _
    simp

@[simp]
theorem zeroCyclicityCount_zero : zeroCyclicityCount 0 = 1 := by
  rw [zeroCyclicityCount_def, Finset.filter_true_of_mem]
  · simp
  · intro lam _
    simp

@[simp]
theorem evenZeroCyclicityCount_zero : evenZeroCyclicityCount 0 = 1 := by
  rw [evenZeroCyclicityCount_def]
  simp

/-- There is `a(1) = 1` attainable partition of `1`. -/
theorem attainableCount_one : attainableCount 1 = 1 := by
  rw [attainableCount_def, Finset.filter_true_of_mem]
  · simp
  · intro lam _
    rw [Subsingleton.elim lam (indiscrete 1)]
    exact isAttainable_indiscrete 1

private theorem sortedParts_two (lam : (2 : ℕ).Partition) :
    (sortedParts lam) = [2] ∨ (sortedParts lam) = [1, 1] := by
  have hs := (pairwise_sortedParts lam)
  have hp : ∀ x ∈ (sortedParts lam), 0 < x := fun _ hx ↦ pos_of_mem_sortedParts hx
  have hsum := (sum_sortedParts lam)
  generalize (sortedParts lam) = w at hs hp hsum
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  all_goals simp_all
  all_goals omega

/-- There are `a(2) = 2` attainable partitions of `2`, namely `(2)` and `(1, 1)`. -/
theorem attainableCount_two : attainableCount 2 = 2 := by
  have hcard : Fintype.card ((2 : ℕ).Partition) = 2 := by
    let p₁ : (2 : ℕ).Partition := indiscrete 2
    let p₂ : (2 : ℕ).Partition := TauCeti.Nat.Partition.ones 2
    have hne : p₁ ≠ p₂ := by
      intro h
      have hs := congrArg sortedParts h
      simp [p₁, p₂] at hs
    have huniv : (Finset.univ : Finset ((2 : ℕ).Partition)) = {p₁, p₂} := by
      ext lam
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases sortedParts_two lam with h | h
      · left; exact sortedParts_injective (by simpa [p₁] using h)
      · right; exact sortedParts_injective (by simpa [p₂] using h)
    rw [← Finset.card_univ, huniv, Finset.card_pair hne]
  rw [attainableCount_def, Finset.filter_true_of_mem]
  · simpa using hcard
  · intro lam _
    rcases sortedParts_two lam with h | h
    · have : lam = indiscrete 2 := sortedParts_injective (by simpa using h)
      subst this
      exact isAttainable_indiscrete 2
    · have : lam = TauCeti.Nat.Partition.ones 2 := sortedParts_injective (by simpa using h)
      subst this
      rw [isAttainable_iff, cyclicityIndex_ones]
      norm_num

/-- There is `z(1) = 1` partition of `2` with cyclicity index `0`, namely `(1, 1)`. -/
theorem evenZeroCyclicityCount_one : evenZeroCyclicityCount 1 = 1 := by
  rw [evenZeroCyclicityCount_def, Nat.mul_one, zeroCyclicityCount_def]
  have hset :
      (Finset.univ.filter fun lam : (2 : ℕ).Partition ↦ (cyclicityIndex lam) = 0) =
        {TauCeti.Nat.Partition.ones 2} := by
    ext lam
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hc
      rcases sortedParts_two lam with h | h
      · have hlam : lam = indiscrete 2 := sortedParts_injective (by simpa using h)
        rw [hlam, cyclicityIndex_indiscrete] at hc
        norm_num at hc
      · exact sortedParts_injective (by simpa using h)
    · rintro rfl
      rw [cyclicityIndex_ones]
      norm_num
  rw [hset, Finset.card_singleton]

/-! ### 4. Extremal cyclicity bounds and parity -/

/-- Every partition `lam` of `n` satisfies `c(lam) ≤ n`. -/
theorem cyclicityIndex_le {n : ℕ} (lam : n.Partition) :
    (cyclicityIndex lam) ≤ n := by
  rw [cyclicityIndex_eq_sub_two_mul_sum]
  have hnonneg :
      0 ≤ ∑ i : Fin (sortedParts lam).length, (i : ℤ) * ((sortedParts lam)[i] : ℤ) :=
    Finset.sum_nonneg fun i _ ↦ Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  omega

/-- The cyclicity index of `lam : n.Partition` equals `n` if and only if `lam = indiscrete n`. -/
theorem cyclicityIndex_eq_self_iff {n : ℕ} (lam : n.Partition) :
    (cyclicityIndex lam) = n ↔ lam = indiscrete n := by
  constructor
  · intro hc
    rw [cyclicityIndex_eq_sub_two_mul_sum] at hc
    have hsum0 :
        (∑ i : Fin (sortedParts lam).length, (i : ℤ) * ((sortedParts lam)[i] : ℤ)) = 0 := by
      omega
    have hterm :
        ∀ i ∈ (Finset.univ : Finset (Fin (sortedParts lam).length)),
          (i : ℤ) * ((sortedParts lam)[i] : ℤ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)).mp hsum0
    have hlen : (sortedParts lam).length ≤ 1 := by
      by_contra! hgt
      have h1 : ((sortedParts lam)[1] : ℤ) = 0 := by
        simpa [Fin.getElem_fin] using hterm ⟨1, hgt⟩ (Finset.mem_univ _)
      have hpos : (1 : ℤ) ≤ (sortedParts lam)[1] := by
        exact_mod_cast (pos_of_mem_sortedParts (List.getElem_mem hgt))
      omega
    rcases eq_or_ne n 0 with rfl | hn
    · exact Subsingleton.elim lam (indiscrete 0)
    · have hposlen : 0 < (sortedParts lam).length :=
        length_sortedParts_pos_iff.mpr (Nat.pos_of_ne_zero hn)
      have hlen1 : (sortedParts lam).length = 1 := le_antisymm hlen hposlen
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
      have ha_eq : a = n := by
        have hsum := (sum_sortedParts lam)
        simpa [ha] using hsum
      exact sortedParts_injective (by rw [ha, ha_eq, sortedParts_indiscrete hn])
  · rintro rfl
    exact cyclicityIndex_indiscrete n

/-- Any partition `lam ≠ indiscrete n` of `n` satisfies `c(lam) ≤ n - 2`. -/
theorem cyclicityIndex_le_sub_two_of_ne_indiscrete {n : ℕ} {lam : n.Partition}
    (h : lam ≠ indiscrete n) :
    (cyclicityIndex lam) ≤ (n : ℤ) - 2 := by
  have hlen : 2 ≤ (sortedParts lam).length := by
    by_contra! hlt
    rcases eq_or_ne n 0 with rfl | hn
    · exact h (Subsingleton.elim lam (indiscrete 0))
    · have hposlen : 0 < (sortedParts lam).length :=
        length_sortedParts_pos_iff.mpr (Nat.pos_of_ne_zero hn)
      have hlen1 : (sortedParts lam).length = 1 := by omega
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
      have ha_eq : a = n := by simpa [ha] using (sum_sortedParts lam)
      exact h (sortedParts_injective (by rw [ha, ha_eq, sortedParts_indiscrete hn]))
  rw [cyclicityIndex_eq_sub_two_mul_sum]
  have hle_sum : ((sortedParts lam)[1] : ℤ) ≤
      ∑ i : Fin (sortedParts lam).length, (i : ℤ) * ((sortedParts lam)[i] : ℤ) := by
    simpa [Fin.getElem_fin] using
      Finset.single_le_sum (f := fun i : Fin (sortedParts lam).length ↦
        (i : ℤ) * ((sortedParts lam)[i] : ℤ))
        (fun i _ ↦ Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        (Finset.mem_univ (⟨1, hlen⟩ : Fin (sortedParts lam).length))
  have hpos : (1 : ℤ) ≤ (sortedParts lam)[1] := by
    exact_mod_cast (pos_of_mem_sortedParts (List.getElem_mem hlen))
  omega

private theorem two_mul_sum_index_mul_le (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) :
    2 * ∑ i : Fin l.length, (i : ℤ) * (l[i] : ℤ) ≤
      (l.sum : ℤ) * ((l.sum : ℤ) - 1) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 0 < a := hpos a (by simp)
    have ht : ∀ x ∈ t, 0 < x := fun x hx ↦ hpos x (by simp [hx])
    have ih_t := ih ht
    have hcast :
        (∑ i : Fin (a :: t).length, (i : ℤ) * ((a :: t)[i] : ℤ)) =
          ∑ i : Fin (t.length + 1), (i : ℤ) * ((a :: t)[i.1]'(by simp) : ℤ) :=
      Fintype.sum_equiv (finCongr List.length_cons) _ _ fun i ↦ by simp
    rw [hcast, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
    have htail :
        (∑ i : Fin t.length,
            ((i.succ : ℕ) : ℤ) * ((a :: t)[i.succ.1]'(by simp) : ℤ)) =
          (∑ i : Fin t.length, (i : ℤ) * (t[i] : ℤ)) + (t.sum : ℤ) := by
      have h1 : ∀ i : Fin t.length,
          ((i.succ : ℕ) : ℤ) * ((a :: t)[i.succ.1]'(by simp) : ℤ) =
            (i : ℤ) * (t[i] : ℤ) + (t[i] : ℤ) := fun i ↦ by
        simp only [Fin.val_succ, List.getElem_cons_succ, Fin.getElem_fin, Nat.cast_add,
          Nat.cast_one]
        ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      have htsum : (∑ i : Fin t.length, t[i]) = t.sum := by
        simp [Fin.sum_univ_getElem]
      exact_mod_cast htsum
    rw [htail, List.sum_cons, Nat.cast_add]
    have haZ : (1 : ℤ) ≤ a := by omega
    have htZ : (0 : ℤ) ≤ t.sum := Int.natCast_nonneg _
    have hquad : 0 ≤ ((a : ℤ) - 1) * ((a : ℤ) + 2 * (t.sum : ℤ)) :=
      Int.mul_nonneg (by omega) (by omega)
    have hid :
        ((a : ℤ) + t.sum) * ((a : ℤ) + t.sum - 1) =
          (t.sum : ℤ) * ((t.sum : ℤ) - 1) + 2 * (t.sum : ℤ) +
            ((a : ℤ) - 1) * ((a : ℤ) + 2 * (t.sum : ℤ)) := by
      ring
    omega

/-- Every partition `lam` of `n` satisfies `1 - (n - 1)^2 ≤ c(lam)`. -/
theorem one_sub_sq_le_cyclicityIndex (n : ℕ) (lam : n.Partition) :
    1 - ((n : ℤ) - 1) ^ 2 ≤ (cyclicityIndex lam) := by
  have hbound := two_mul_sum_index_mul_le (sortedParts lam) fun _ hx ↦
    pos_of_mem_sortedParts hx
  rw [(sum_sortedParts lam)] at hbound
  rw [cyclicityIndex_eq_sub_two_mul_sum]
  have hid : (1 : ℤ) - ((n : ℤ) - 1) ^ 2 = (n : ℤ) - (n : ℤ) * ((n : ℤ) - 1) := by ring
  omega

/-- For every partition `lam` of `n`, `c(lam) ≡ n [MOD 2]`. -/
theorem cyclicityIndex_mod_two {n : ℕ} (lam : n.Partition) :
    (cyclicityIndex lam) % 2 = (n : ℤ) % 2 := by
  rw [cyclicityIndex_eq_sub_two_mul_sum]
  omega

/-- The cyclicity index of `lam : n.Partition` is even if and only if `n` is even. -/
theorem even_cyclicityIndex_iff {n : ℕ} (lam : n.Partition) :
    Even (cyclicityIndex lam) ↔ Even n := by
  rw [Int.even_iff, cyclicityIndex_mod_two, ← Int.even_iff, Int.even_natCast]

/-- No partition of an odd integer `2m + 1` has cyclicity index `0`. -/
@[simp]
theorem zeroCyclicityCount_two_mul_add_one (m : ℕ) :
    zeroCyclicityCount (2 * m + 1) = 0 := by
  rw [zeroCyclicityCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro lam _ hc
  have heven : Even (cyclicityIndex lam) := by simp [hc]
  rw [even_cyclicityIndex_iff] at heven
  exact Nat.not_even_two_mul_add_one m heven

/-! ### 5. Primary and secondary additions -/

private theorem primaryList_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (match l with | [] => [1] | a :: t => (a + 1) :: t).Pairwise (· ≥ ·) := by
  cases l with
  | nil => simp
  | cons a t =>
    simp only [List.pairwise_cons] at hl ⊢
    exact ⟨fun x hx ↦ le_trans (hl.1 x hx) (Nat.le_succ a), hl.2⟩

private theorem primaryList_pos {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    ∀ x ∈ (match l with | [] => [1] | a :: t => (a + 1) :: t), 0 < x := by
  cases l with
  | nil => simp
  | cons a t =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact hpos x (by simp [hx])

/-- The primary addition to a partition `lam : n.Partition`, obtained by incrementing the largest
part `n₁` by `1` (or returning `(1)` when `n = 0`). -/
def primaryAdd {n : ℕ} (lam : n.Partition) : (n + 1).Partition :=
  ofSums (n + 1)
    (Multiset.ofList (match (sortedParts lam) with
      | [] => [1]
      | a :: t => (a + 1) :: t))
    (by
      rw [Multiset.sum_coe]
      cases h : (sortedParts lam) with
      | nil =>
        have hn : n = 0 := sortedParts_eq_nil_iff.mp h
        subst hn
        simp
      | cons a t =>
        have hsum := (sum_sortedParts lam)
        rw [h, List.sum_cons] at hsum
        simp only [List.sum_cons]
        omega)

/-- The decreasingly sorted parts of `(primaryAdd lam)`. -/
theorem sortedParts_primaryAdd {n : ℕ} (lam : n.Partition) :
    (sortedParts (primaryAdd lam)) =
      match (sortedParts lam) with
      | [] => [1]
      | a :: t => (a + 1) :: t := by
  dsimp only [primaryAdd]
  exact sortedParts_ofSums_eq (primaryList_pairwise (pairwise_sortedParts lam))
    (primaryList_pos fun _ hx ↦ pos_of_mem_sortedParts hx) _

/-- Explicit `sortedParts` of `(primaryAdd lam)` when `(sortedParts lam) = a :: t`. -/
theorem sortedParts_primaryAdd_cons {n : ℕ} {lam : n.Partition} {a : ℕ} {t : List ℕ}
    (h : (sortedParts lam) = a :: t) :
    (sortedParts (primaryAdd lam)) = (a + 1) :: t := by
  rw [sortedParts_primaryAdd, h]

@[simp]
theorem primaryAdd_zero (lam : (0 : ℕ).Partition) :
    (primaryAdd lam) = indiscrete 1 := by
  apply sortedParts_injective
  rw [sortedParts_primaryAdd, sortedParts_zero, sortedParts_indiscrete one_ne_zero]

/-- A primary addition increases the cyclicity index by `1`. -/
@[simp]
theorem cyclicityIndex_primaryAdd {n : ℕ} (lam : n.Partition) :
    (cyclicityIndex (primaryAdd lam)) = (cyclicityIndex lam) + 1 := by
  cases hs : (sortedParts lam) with
  | nil =>
    have hn : n = 0 := sortedParts_eq_nil_iff.mp hs
    subst hn
    simp [primaryAdd_zero]
  | cons a t =>
    have hp : (sortedParts (primaryAdd lam)) = (a + 1) :: t :=
      sortedParts_primaryAdd_cons hs
    rw [cyclicityIndex_eq_head_sub_tail hp, cyclicityIndex_eq_head_sub_tail hs]
    push_cast
    ring

/-- Primary addition is injective on partitions of `n`. -/
theorem primaryAdd_injective (n : ℕ) :
    Function.Injective (primaryAdd (n := n)) := by
  intro lam mu h
  have hs := congrArg sortedParts h
  rw [sortedParts_primaryAdd, sortedParts_primaryAdd] at hs
  cases hlam : (sortedParts lam) with
  | nil =>
    have hn : n = 0 := sortedParts_eq_nil_iff.mp hlam
    subst hn
    exact Subsingleton.elim lam mu
  | cons a t =>
    cases hmu : (sortedParts mu) with
    | nil =>
      have hn : n = 0 := sortedParts_eq_nil_iff.mp hmu
      subst hn
      exact Subsingleton.elim lam mu
    | cons b s =>
      rw [hlam, hmu] at hs
      simp only [List.cons.injEq] at hs
      exact sortedParts_injective (by rw [hlam, hmu, show a = b by omega, hs.2])

/-- A primary addition to an attainable partition is attainable. -/
theorem isAttainable_primaryAdd {n : ℕ} {lam : n.Partition} (h : (IsAttainable lam)) :
    (IsAttainable (primaryAdd lam)) := by
  rw [isAttainable_iff, cyclicityIndex_primaryAdd]
  rw [isAttainable_iff] at h
  omega

/-- A partition `lam` admits a secondary addition if `n ≥ 1` and its first two parts differ
(treating an absent second part as `0`, so length-1 partitions satisfy the condition). -/
def CanSecondaryAdd {n : ℕ} (lam : n.Partition) : Prop :=
  1 ≤ n ∧ (sortedParts lam).getD 0 0 ≠ (sortedParts lam).getD 1 0

/-- Definitional unfolding of `Nat.Partition.CanSecondaryAdd`. -/
theorem canSecondaryAdd_def {n : ℕ} (lam : n.Partition) :
    (CanSecondaryAdd lam) ↔ 1 ≤ n ∧ (sortedParts lam).getD 0 0 ≠ (sortedParts lam).getD 1 0 :=
  Iff.rfl

@[simp, grind =]
theorem canSecondaryAdd_iff {n : ℕ} (lam : n.Partition) :
    (CanSecondaryAdd lam) ↔ 1 ≤ n ∧ (sortedParts lam).getD 0 0 ≠ (sortedParts lam).getD 1 0 :=
  Iff.rfl

/-- Decidability of `Nat.Partition.CanSecondaryAdd`. -/
instance instDecidablePredCanSecondaryAdd (n : ℕ) :
    DecidablePred (CanSecondaryAdd (n := n)) :=
  fun lam ↦ decidable_of_iff
    (1 ≤ n ∧ (sortedParts lam).getD 0 0 ≠ (sortedParts lam).getD 1 0)
    (canSecondaryAdd_iff lam).symm

/-- Every partition of length `1` admits a secondary addition. -/
theorem canSecondaryAdd_of_length_eq_one {n : ℕ} {lam : n.Partition}
    (h : (sortedParts lam).length = 1) : (CanSecondaryAdd lam) := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
  have ha_pos : 0 < a := (pos_of_mem_sortedParts (lam := lam) (by simp [ha]))
  have hn : 1 ≤ n := by
    have hsum := (sum_sortedParts lam)
    rw [ha, List.sum_singleton] at hsum
    omega
  rw [canSecondaryAdd_iff, ha]
  exact ⟨hn, by simpa using ha_pos.ne'⟩

/-- For partitions with at least two parts, `CanSecondaryAdd` means `n₁ ≠ n₂`. -/
theorem canSecondaryAdd_iff_of_two_le {n : ℕ} {lam : n.Partition}
    (h : 2 ≤ (sortedParts lam).length) :
    (CanSecondaryAdd lam) ↔ (sortedParts lam)[0] ≠ (sortedParts lam)[1] := by
  have hn : 1 ≤ n := by
    have := (length_sortedParts_le lam)
    omega
  rw [canSecondaryAdd_iff]
  simp only [hn, true_and, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : 0 < (sortedParts lam).length),
    List.getElem?_eq_getElem (by omega : 1 < (sortedParts lam).length),
    Option.getD_some]

private theorem secondaryList_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) (hne : l.getD 0 0 ≠ l.getD 1 0) :
    (match l with
      | [] => [1]
      | [a] => [a, 1]
      | a :: b :: t => a :: (b + 1) :: t).Pairwise (· ≥ ·) := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hne
  · have ha : 1 ≤ a := hpos a (by simp)
    simp [ha]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hne
    simp only [List.pairwise_cons] at hl
    have hba : b + 1 ≤ a := by
      have := hl.1 b (by simp)
      omega
    simp only [List.pairwise_cons]
    refine ⟨?_, ?_, hl.2.2⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hba
      · exact hl.1 x (by simp [hx])
    · intro x hx
      exact le_trans (hl.2.1 x hx) (Nat.le_succ b)

private theorem secondaryList_pos {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    ∀ x ∈ (match l with
      | [] => [1]
      | [a] => [a, 1]
      | a :: b :: t => a :: (b + 1) :: t), 0 < x := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · rw [hx]; exact hpos a (by simp)
    · rw [hx]; exact zero_lt_one
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with hx | hx | hx
    · rw [hx]; exact hpos a (by simp)
    · rw [hx]; omega
    · exact hpos x (by simp [hx])

/-- The secondary addition to `lam : n.Partition`: when `(CanSecondaryAdd lam)` holds, it increments
the second part `n₂` by `1` (or appends `1` when `lam` has length `1`); otherwise it falls back to
`(primaryAdd lam)`. -/
def secondaryAdd {n : ℕ} (lam : n.Partition) : (n + 1).Partition :=
  if h : (CanSecondaryAdd lam) then
    ofSums (n + 1)
      (Multiset.ofList (match (sortedParts lam) with
        | [] => [1]
        | [a] => [a, 1]
        | a :: b :: t => a :: (b + 1) :: t))
      (by
        have hsum := (sum_sortedParts lam)
        have hn := h.1
        rw [Multiset.sum_coe]
        rcases hs : (sortedParts lam) with _ | ⟨a, _ | ⟨b, t⟩⟩
        · have h0 : n = 0 := sortedParts_eq_nil_iff.mp hs
          omega
        · rw [hs, List.sum_singleton] at hsum
          simp only [List.sum_cons, List.sum_nil]
          omega
        · rw [hs, List.sum_cons, List.sum_cons] at hsum
          simp only [List.sum_cons]
          omega)
  else
    (primaryAdd lam)

private theorem sortedParts_secondaryAdd_of_can {n : ℕ} {lam : n.Partition}
    (h : (CanSecondaryAdd lam)) :
    (sortedParts (secondaryAdd lam)) =
      match (sortedParts lam) with
      | [] => [1]
      | [a] => [a, 1]
      | a :: b :: t => a :: (b + 1) :: t := by
  dsimp only [secondaryAdd]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact sortedParts_ofSums_eq
    (secondaryList_pairwise (pairwise_sortedParts lam)
      (fun _ hx ↦ pos_of_mem_sortedParts hx) h.2)
    (secondaryList_pos fun _ hx ↦ pos_of_mem_sortedParts hx) _

/-- For a length-1 partition of `n`, its secondary addition has sorted parts `[n, 1]`. -/
theorem sortedParts_secondaryAdd_of_length_eq_one {n : ℕ} {lam : n.Partition}
    (hlen : (sortedParts lam).length = 1) :
    (sortedParts (secondaryAdd lam)) = [n, 1] := by
  have hcan : (CanSecondaryAdd lam) := canSecondaryAdd_of_length_eq_one hlen
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  have ha_eq : a = n := by simpa [ha] using (sum_sortedParts lam)
  rw [sortedParts_secondaryAdd_of_can hcan, ha, ha_eq]

private theorem exists_cons_cons_of_two_le {α : Type*} {l : List α} (h : 2 ≤ l.length) :
    ∃ a b t, l = a :: b :: t := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp_all

private theorem getElem_zero_of_eq {α : Type*} {l : List α} {a : α} {t : List α}
    (h : l = a :: t) (h0 : 0 < l.length) : l[0] = a := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem h0, h]
  rfl

private theorem getElem_one_of_eq {α : Type*} {l : List α} {a b : α} {t : List α}
    (h : l = a :: b :: t) (h1 : 1 < l.length) : l[1] = b := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem h1, h]
  rfl

/-- For a partition of length at least `2` satisfying `CanSecondaryAdd`, its secondary addition
increments the second part by `1`. -/
theorem sortedParts_secondaryAdd_of_two_le {n : ℕ} {lam : n.Partition}
    (hcan : (CanSecondaryAdd lam)) (hlen : 2 ≤ (sortedParts lam).length) :
    (sortedParts (secondaryAdd lam)) =
      (sortedParts lam)[0] :: ((sortedParts lam)[1] + 1) :: (sortedParts lam).drop 2 := by
  obtain ⟨a, b, t, h⟩ := exists_cons_cons_of_two_le hlen
  have h0 : (sortedParts lam)[0] = a := getElem_zero_of_eq h (by omega)
  have h1 : (sortedParts lam)[1] = b := getElem_one_of_eq h (by omega)
  have hdrop : (sortedParts lam).drop 2 = t := by rw [h]; rfl
  rw [sortedParts_secondaryAdd_of_can hcan, h0, h1, hdrop, h]

/-- Explicit `sortedParts` of `(secondaryAdd lam)` when `(sortedParts lam) = a :: b :: t` and
`a ≠ b`. -/
theorem sortedParts_secondaryAdd_cons_cons {n : ℕ} {lam : n.Partition} {a b : ℕ}
    {t : List ℕ} (h : (sortedParts lam) = a :: b :: t) (hab : a ≠ b) :
    (sortedParts (secondaryAdd lam)) = a :: (b + 1) :: t := by
  have hlen : 2 ≤ (sortedParts lam).length := by rw [h]; simp
  have hcan : (CanSecondaryAdd lam) := by
    rw [canSecondaryAdd_iff_of_two_le hlen, getElem_zero_of_eq h (by omega),
      getElem_one_of_eq h (by omega)]
    exact hab
  rw [sortedParts_secondaryAdd_of_two_le hcan hlen, getElem_zero_of_eq h (by omega),
    getElem_one_of_eq h (by omega), show (sortedParts lam).drop 2 = t by rw [h]; rfl]

/-- Under `CanSecondaryAdd`, a secondary addition decreases the cyclicity index by `1`. -/
theorem cyclicityIndex_secondaryAdd {n : ℕ} {lam : n.Partition}
    (h : (CanSecondaryAdd lam)) :
    (cyclicityIndex (secondaryAdd lam)) = (cyclicityIndex lam) - 1 := by
  rcases hs : (sortedParts lam) with _ | ⟨a, _ | ⟨b, t⟩⟩
  · have hn : n = 0 := sortedParts_eq_nil_iff.mp hs
    have h1 := h.1
    omega
  · have hlen : (sortedParts lam).length = 1 := by simp [hs]
    have ha : a = n := by simpa [hs] using (sum_sortedParts lam)
    have hsec : (sortedParts (secondaryAdd lam)) = [a, 1] := by
      rw [sortedParts_secondaryAdd_of_length_eq_one hlen, ha]
    have hc1 : (cyclicityIndex lam) = a := by
      rw [cyclicityIndex_eq_head_sub_tail hs]
      simp
    have hc2 : (cyclicityIndex (secondaryAdd lam)) = (a : ℤ) - 1 := by
      rw [cyclicityIndex_eq_head_sub_tail hsec]
      simp
    omega
  · have hab : a ≠ b := by
      have hlen : 2 ≤ (sortedParts lam).length := by rw [hs]; simp
      have hne := (canSecondaryAdd_iff_of_two_le hlen).mp h
      rw [getElem_zero_of_eq hs (by omega), getElem_one_of_eq hs (by omega)] at hne
      exact hne
    have hsec : (sortedParts (secondaryAdd lam)) = a :: (b + 1) :: t :=
      sortedParts_secondaryAdd_cons_cons hs hab
    rw [cyclicityIndex_eq_head_sub_tail hsec, cyclicityIndex_eq_head_sub_tail hs]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, Fin.getElem_fin,
      List.getElem_cons_zero, one_mul, Fin.val_succ, List.getElem_cons_succ, Nat.cast_add,
      Nat.cast_one]
    ring

/-- A partition `lam` of `n + 1` with `c(lam) = 0` cannot be a primary addition to any
attainable partition of `n`. -/
theorem ne_primaryAdd_of_cyclicityIndex_eq_zero {n : ℕ} {lam : (n + 1).Partition}
    (h : (cyclicityIndex lam) = 0) {mu : n.Partition} (hmu : (IsAttainable mu)) :
    lam ≠ (primaryAdd mu) := by
  rintro rfl
  rw [cyclicityIndex_primaryAdd] at h
  rw [isAttainable_iff] at hmu
  omega

/-- Concrete counterexample to the unguarded secondary-addition remark: `(5, 1, 1)` of `7` has
cyclicity index `1`, admits secondary addition, and its secondary addition `(5, 2, 1)` of `8` has
cyclicity index `0`. -/
theorem example_five_two_one_secondaryAdd :
    let lam := ofPosList [5, 1, 1] (by simp)
    cyclicityIndex lam = 1 ∧
      CanSecondaryAdd lam ∧
      sortedParts (secondaryAdd lam) = [5, 2, 1] ∧
      cyclicityIndex (secondaryAdd lam) = 0 := by
  intro lam
  have hs : sortedParts lam = [5, 1, 1] := sortedParts_ofPosList _ (by simp) _
  have hc : cyclicityIndex lam = 1 := by
    dsimp only [lam]
    rw [cyclicityIndex_triple (by omega) (by omega) (by omega)]
    norm_num
  have hcan : CanSecondaryAdd lam := by
    have hlen : 2 ≤ (sortedParts lam).length := by rw [hs]; simp
    rw [canSecondaryAdd_iff_of_two_le hlen, getElem_zero_of_eq hs (by omega),
      getElem_one_of_eq hs (by omega)]
    decide
  have hs_parts : sortedParts (secondaryAdd lam) = [5, 2, 1] :=
    sortedParts_secondaryAdd_cons_cons hs (by decide)
  have hs_c : cyclicityIndex (secondaryAdd lam) = 0 := by
    rw [cyclicityIndex_secondaryAdd hcan, hc]
    norm_num
  exact ⟨hc, hcan, hs_parts, hs_c⟩

/-- Worked example: `(7, 1, 1)` has cyclicity index `3`, its primary addition `(8, 1, 1)` has
cyclicity index `4`, and its secondary addition `(7, 2, 1)` has cyclicity index `2`. -/
theorem example_seven_one_one :
    let lam := ofPosList [7, 1, 1] (by simp)
    (cyclicityIndex lam) = 3 ∧
      (sortedParts (primaryAdd lam)) = [8, 1, 1] ∧
      (cyclicityIndex (primaryAdd lam)) = 4 ∧
      (sortedParts (secondaryAdd lam)) = [7, 2, 1] ∧
      (cyclicityIndex (secondaryAdd lam)) = 2 := by
  intro lam
  have hs : (sortedParts lam) = [7, 1, 1] := sortedParts_ofPosList _ (by simp) _
  have hc : (cyclicityIndex lam) = 3 := by
    dsimp only [lam]
    rw [cyclicityIndex_triple (by omega) (by omega) (by omega)]
    norm_num
  have hp_parts : (sortedParts (primaryAdd lam)) = [8, 1, 1] :=
    sortedParts_primaryAdd_cons hs
  have hp_c : (cyclicityIndex (primaryAdd lam)) = 4 := by
    rw [cyclicityIndex_primaryAdd, hc]
    norm_num
  have hcan : (CanSecondaryAdd lam) := by
    have hlen : 2 ≤ (sortedParts lam).length := by rw [hs]; simp
    rw [canSecondaryAdd_iff_of_two_le hlen, getElem_zero_of_eq hs (by omega),
      getElem_one_of_eq hs (by omega)]
    decide
  have hs_parts : (sortedParts (secondaryAdd lam)) = [7, 2, 1] :=
    sortedParts_secondaryAdd_cons_cons hs (by decide)
  have hs_c : (cyclicityIndex (secondaryAdd lam)) = 2 := by
    rw [cyclicityIndex_secondaryAdd hcan, hc]
    norm_num
  exact ⟨hc, hp_parts, hp_c, hs_parts, hs_c⟩

/-! ### 6. Smallest attainable cyclicity index and growth lemmas -/

/-- An attainable partition has nonnegative cyclicity index. -/
theorem zero_le_cyclicityIndex_of_isAttainable {n : ℕ} {lam : n.Partition}
    (h : (IsAttainable lam)) : 0 ≤ (cyclicityIndex lam) :=
  (isAttainable_iff lam).mp h

/-- An attainable partition of an odd integer `2m + 1` has cyclicity index at least `1`. -/
theorem one_le_cyclicityIndex_of_isAttainable_odd {m : ℕ} {lam : (2 * m + 1).Partition}
    (h : (IsAttainable lam)) : 1 ≤ (cyclicityIndex lam) := by
  have hnonneg : 0 ≤ (cyclicityIndex lam) := zero_le_cyclicityIndex_of_isAttainable h
  have hmod : (cyclicityIndex lam) % 2 = ((2 * m + 1 : ℕ) : ℤ) % 2 := cyclicityIndex_mod_two lam
  omega

/-- Explicit realization `(m, m)` (for `m ≥ 1`) of a partition of `2m` with cyclicity index `0`. -/
theorem exists_sortedParts_pair_cyclicityIndex_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∃ lam : (2 * m).Partition,
      (sortedParts lam) = [m, m] ∧ (IsAttainable lam) ∧ (cyclicityIndex lam) = 0 := by
  let lam : (2 * m).Partition :=
    ofSums (2 * m) (Multiset.ofList [m, m]) (by simp; omega)
  have hs : (sortedParts lam) = [m, m] :=
    sortedParts_ofSums_eq (by simp) (by simp; omega) _
  have hc : (cyclicityIndex lam) = 0 := by
    rw [cyclicityIndex_eq_head_sub_tail hs]
    simp
  exact ⟨lam, hs, (isAttainable_iff lam).mpr (by omega), hc⟩

/-- Every even integer `2m` admits an attainable partition of cyclicity index `0` (namely `(m, m)`
for `m ≥ 1`, and the empty partition for `m = 0`). -/
theorem exists_isAttainable_cyclicityIndex_eq_zero_even (m : ℕ) :
    ∃ lam : (2 * m).Partition, (IsAttainable lam) ∧ (cyclicityIndex lam) = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨indiscrete 0, isAttainable_indiscrete 0, by simp⟩
  · obtain ⟨lam, _, hatt, hc⟩ := exists_sortedParts_pair_cyclicityIndex_eq_zero hm
    exact ⟨lam, hatt, hc⟩

/-- Explicit realization `(m + 1, m)` (for `m ≥ 1`) of a partition of `2m + 1` with cyclicity
index `1`. -/
theorem exists_sortedParts_pair_cyclicityIndex_eq_one {m : ℕ} (hm : 1 ≤ m) :
    ∃ lam : (2 * m + 1).Partition,
      (sortedParts lam) = [m + 1, m] ∧ (IsAttainable lam) ∧ (cyclicityIndex lam) = 1 := by
  let lam : (2 * m + 1).Partition :=
    ofSums (2 * m + 1) (Multiset.ofList [m + 1, m]) (by simp; omega)
  have hs : (sortedParts lam) = [m + 1, m] :=
    sortedParts_ofSums_eq (by simp) (by simp; omega) _
  have hc : (cyclicityIndex lam) = 1 := by
    rw [cyclicityIndex_eq_head_sub_tail hs]
    simp
  exact ⟨lam, hs, (isAttainable_iff lam).mpr (by omega), hc⟩

/-- Every odd integer `2m + 1` admits an attainable partition of cyclicity index `1` (namely
`(m + 1, m)` for `m ≥ 1`, and `(1)` for `m = 0`). -/
theorem exists_isAttainable_cyclicityIndex_eq_one_odd (m : ℕ) :
    ∃ lam : (2 * m + 1).Partition, (IsAttainable lam) ∧ (cyclicityIndex lam) = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨indiscrete 1, isAttainable_indiscrete 1, by simp⟩
  · obtain ⟨lam, _, hatt, hc⟩ := exists_sortedParts_pair_cyclicityIndex_eq_one hm
    exact ⟨lam, hatt, hc⟩

private theorem head_gt_second_of_cyclicityIndex_pos {n : ℕ} {mu : (n + 1).Partition}
    (hpos : 0 < (cyclicityIndex mu)) {a : ℕ} {t : List ℕ} (hs : (sortedParts mu) = a :: t) :
    t.getD 0 0 < a := by
  have hc := cyclicityIndex_eq_head_sub_tail hs
  rw [hc] at hpos
  cases t with
  | nil =>
    have ha : 0 < a := (pos_of_mem_sortedParts (lam := mu) (by simp [hs]))
    simpa using ha
  | cons b t' =>
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    have hsum_ge : (b : ℤ) ≤
        ∑ i : Fin (b :: t').length, (2 * (i : ℤ) + 1) * ((b :: t')[i] : ℤ) := by
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      have h0 : (2 * ((0 : Fin (t'.length + 1)) : ℤ) + 1) *
          ((b :: t')[(0 : Fin (t'.length + 1))] : ℤ) = b := by
        simp
      have hrest : 0 ≤
          ∑ i : Fin t'.length, (2 * ((i.succ : ℕ) : ℤ) + 1) * ((b :: t')[i.succ] : ℤ) :=
        Finset.sum_nonneg fun i _ ↦
          Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
      omega
    omega

private theorem prePrimaryList_pairwise {n : ℕ} {mu : (n + 1).Partition}
    (hpos : 0 < (cyclicityIndex mu)) :
    (match (sortedParts mu) with
      | [] => []
      | [a] => if a ≤ 1 then [] else [a - 1]
      | a :: b :: t => (a - 1) :: b :: t).Pairwise (· ≥ ·) := by
  rcases hs : (sortedParts mu) with _ | ⟨a, _ | ⟨b, t'⟩⟩
  · have h0 : n + 1 = 0 := sortedParts_eq_nil_iff.mp hs
    omega
  · dsimp only
    split_ifs <;> simp
  · have hlt := head_gt_second_of_cyclicityIndex_pos hpos hs
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hlt
    have hpw := (pairwise_sortedParts mu)
    rw [hs, List.pairwise_cons, List.pairwise_cons] at hpw
    simp only [List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, hpw.2.1, hpw.2.2⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have hbx : x ≤ b := hpw.2.1 x hx
      omega

/-- Inverse of primary addition on a partition `mu : (n + 1).Partition` with `c(mu) > 0`,
obtained by decrementing the largest part by `1` (and dropping it if `mu = (1)`). -/
def primarySub {n : ℕ} (mu : (n + 1).Partition) (hpos : 0 < (cyclicityIndex mu)) :
    n.Partition where
  parts := Multiset.ofList (match (sortedParts mu) with
    | [] => []
    | [a] => if a ≤ 1 then [] else [a - 1]
    | a :: b :: t => (a - 1) :: b :: t)
  parts_pos := by
    intro x hx
    rw [Multiset.mem_coe] at hx
    rcases hs : (sortedParts mu) with _ | ⟨a, _ | ⟨b, t'⟩⟩
    · have h0 : n + 1 = 0 := sortedParts_eq_nil_iff.mp hs
      omega
    · rw [hs] at hx
      dsimp only at hx
      split_ifs at hx with ha
      · simp at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        omega
    · rw [hs] at hx
      have hc := cyclicityIndex_eq_head_sub_tail hs
      rw [hc] at hpos
      have hb : 0 < b := (pos_of_mem_sortedParts (lam := mu) (by simp [hs]))
      have hsum_ge : (b : ℤ) ≤
          ∑ i : Fin (b :: t').length, (2 * (i : ℤ) + 1) * ((b :: t')[i] : ℤ) := by
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        have h0 : (2 * ((0 : Fin (t'.length + 1)) : ℤ) + 1) *
            ((b :: t')[(0 : Fin (t'.length + 1))] : ℤ) = b := by
          simp
        have hrest : 0 ≤
            ∑ i : Fin t'.length, (2 * ((i.succ : ℕ) : ℤ) + 1) * ((b :: t')[i.succ] : ℤ) :=
          Finset.sum_nonneg fun i _ ↦ Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
        omega
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · exact hb
      · exact (pos_of_mem_sortedParts (lam := mu) (by simp [hs, hx]))
  parts_sum := by
    have hsum := (sum_sortedParts mu)
    rw [Multiset.sum_coe]
    rcases hs : (sortedParts mu) with _ | ⟨a, _ | ⟨b, t'⟩⟩
    · have h0 : n + 1 = 0 := sortedParts_eq_nil_iff.mp hs
      omega
    · have ha : 0 < a := (pos_of_mem_sortedParts (lam := mu) (by simp [hs]))
      rw [hs, List.sum_singleton] at hsum
      dsimp only
      split_ifs <;> simp <;> omega
    · have ha : 0 < a := (pos_of_mem_sortedParts (lam := mu) (by simp [hs]))
      rw [hs] at hsum
      simp only [List.sum_cons] at hsum ⊢
      omega

/-- The decreasingly sorted parts of `(primarySub mu) hpos`. -/
theorem sortedParts_primarySub {n : ℕ} {mu : (n + 1).Partition}
    (hpos : 0 < (cyclicityIndex mu)) :
    (sortedParts ((primarySub mu) hpos)) =
      match (sortedParts mu) with
      | [] => []
      | [a] => if a ≤ 1 then [] else [a - 1]
      | a :: b :: t => (a - 1) :: b :: t := by
  rw [sortedParts_def]
  exact sort_ge_of_pairwise (prePrimaryList_pairwise hpos)

/-- Applying `primaryAdd` to `(primarySub mu) hpos` recovers `mu`. -/
@[simp]
theorem primaryAdd_primarySub {n : ℕ} {mu : (n + 1).Partition}
    (hpos : 0 < (cyclicityIndex mu)) :
    (primaryAdd ((primarySub mu) hpos)) = mu := by
  apply sortedParts_injective
  rw [sortedParts_primaryAdd, sortedParts_primarySub hpos]
  rcases hs : (sortedParts mu) with _ | ⟨a, _ | ⟨b, t'⟩⟩
  · have h0 : n + 1 = 0 := sortedParts_eq_nil_iff.mp hs
    omega
  · have ha : 0 < a := (pos_of_mem_sortedParts (lam := mu) (by simp [hs]))
    dsimp only
    split_ifs with h1
    · simp [show a = 1 by omega]
    · simp only [List.cons.injEq, and_true]
      omega
  · have ha : 0 < a := (pos_of_mem_sortedParts (lam := mu) (by simp [hs]))
    simp only [List.cons.injEq, and_true]
    omega

/-- The inverse image `(primarySub mu) hpos` of a partition with positive cyclicity index is
attainable. -/
theorem isAttainable_primarySub {n : ℕ} {mu : (n + 1).Partition}
    (hpos : 0 < (cyclicityIndex mu)) :
    (IsAttainable ((primarySub mu) hpos)) := by
  have hc := congrArg cyclicityIndex (primaryAdd_primarySub hpos)
  rw [cyclicityIndex_primaryAdd] at hc
  rw [isAttainable_iff]
  omega

/-- Primary addition restricts to a bijection from attainable partitions of `n` onto partitions of
`n + 1` with positive cyclicity index. -/
def primaryAddEquivPosCyclicity (n : ℕ) :
    {lam : n.Partition // (IsAttainable lam)} ≃
      {mu : (n + 1).Partition // 0 < (cyclicityIndex mu)} where
  toFun lam :=
    ⟨(primaryAdd lam.1), by
      rw [cyclicityIndex_primaryAdd]
      have h := (isAttainable_iff lam.1).mp lam.2
      omega⟩
  invFun mu := ⟨(primarySub mu.1) mu.2, isAttainable_primarySub mu.2⟩
  left_inv lam := by
    ext1
    apply primaryAdd_injective n
    exact primaryAdd_primarySub (by
      dsimp
      rw [cyclicityIndex_primaryAdd]
      have h := (isAttainable_iff lam.1).mp lam.2
      omega)
  right_inv mu := by
    ext1
    exact primaryAdd_primarySub mu.2

@[simp]
theorem primaryAddEquivPosCyclicity_apply_coe (n : ℕ)
    (lam : {lam : n.Partition // (IsAttainable lam)}) :
    (primaryAddEquivPosCyclicity n lam : (n + 1).Partition) = (primaryAdd lam.1) :=
  rfl

/-- Applying `primaryAdd` to the inverse image of `mu` under `primaryAddEquivPosCyclicity n`
recovers `mu`. -/
theorem primaryAdd_primaryAddEquivPosCyclicity_symm (n : ℕ)
    (mu : {mu : (n + 1).Partition // 0 < (cyclicityIndex mu)}) :
    primaryAdd ((primaryAddEquivPosCyclicity n).symm mu).1 = mu.1 := by
  rw [← primaryAddEquivPosCyclicity_apply_coe]
  exact congrArg Subtype.val ((primaryAddEquivPosCyclicity n).apply_symm_apply mu)

/-- For every `n : ℕ`, `a(n + 1) = a(n) + z₀(n + 1)`. -/
theorem attainableCount_succ (n : ℕ) :
    attainableCount (n + 1) = attainableCount n + zeroCyclicityCount (n + 1) := by
  let s₁ := Finset.univ.filter fun mu : (n + 1).Partition ↦ 0 < (cyclicityIndex mu)
  let s₂ := Finset.univ.filter fun mu : (n + 1).Partition ↦ (cyclicityIndex mu) = 0
  have hunion :
      (Finset.univ.filter fun mu : (n + 1).Partition ↦ (IsAttainable mu)) = s₁ ∪ s₂ := by
    ext mu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isAttainable_iff, Finset.mem_union,
      s₁, s₂]
    omega
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro mu h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s₁, s₂] at h1 h2
    omega
  have hs₁ : s₁.card = attainableCount n := by
    rw [attainableCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      ((Equiv.subtypeEquivRight (q := fun mu ↦ 0 < (cyclicityIndex mu)) fun mu ↦ by simp [s₁]).trans
        ((primaryAddEquivPosCyclicity n).symm.trans
          (Equiv.subtypeEquivRight (q := fun lam ↦ lam ∈ Finset.univ.filter IsAttainable)
            fun lam ↦ by simp)))
  rw [attainableCount_def, hunion, Finset.card_union_of_disjoint hdisj, hs₁,
    zeroCyclicityCount_def]

/-- For every `m : ℕ`, `a(2m + 1) = a(2m)`. -/
theorem attainableCount_two_mul_add_one (m : ℕ) :
    attainableCount (2 * m + 1) = attainableCount (2 * m) := by
  rw [attainableCount_succ, zeroCyclicityCount_two_mul_add_one, add_zero]

/-- Every attainable partition of `2m + 1` is the primary addition to an attainable partition of
`2m`. -/
theorem exists_primaryAdd_eq_of_isAttainable_two_mul_add_one {m : ℕ}
    {mu : (2 * m + 1).Partition} (hmu : (IsAttainable mu)) :
    ∃ lam : (2 * m).Partition, (IsAttainable lam) ∧ (primaryAdd lam) = mu := by
  have hpos : 0 < (cyclicityIndex mu) := one_le_cyclicityIndex_of_isAttainable_odd hmu
  let x := (primaryAddEquivPosCyclicity (2 * m)).symm ⟨mu, hpos⟩
  exact ⟨x.1, x.2, primaryAdd_primaryAddEquivPosCyclicity_symm (2 * m) ⟨mu, hpos⟩⟩

/-- For every `m : ℕ`, `a(2m + 1) < a(2m + 2)`. -/
theorem attainableCount_two_mul_add_one_lt_two_mul_add_two (m : ℕ) :
    attainableCount (2 * m + 1) < attainableCount (2 * m + 2) := by
  have hsucc : attainableCount (2 * m + 2) =
      attainableCount (2 * m + 1) + zeroCyclicityCount (2 * m + 2) :=
    attainableCount_succ (2 * m + 1)
  have hpos_z : 0 < zeroCyclicityCount (2 * m + 2) := by
    rw [zeroCyclicityCount_def, Finset.card_pos]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · let lam : (1 : ℕ).Partition := indiscrete 1
      have hcan : (CanSecondaryAdd lam) := canSecondaryAdd_of_length_eq_one (by simp [lam])
      refine ⟨(secondaryAdd lam), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [cyclicityIndex_secondaryAdd hcan]
      simp [lam]
    · obtain ⟨lam, hs, _, hc⟩ := exists_sortedParts_pair_cyclicityIndex_eq_one hm
      have hlen : 2 ≤ (sortedParts lam).length := by rw [hs]; simp
      have hcan : (CanSecondaryAdd lam) :=
        (canSecondaryAdd_iff_of_two_le hlen).mpr (by simp [hs])
      refine ⟨(secondaryAdd lam), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [cyclicityIndex_secondaryAdd hcan, hc]
      norm_num
  omega

end Papers.arxiv_2111_12031
