module

/- Source paper attribution (adapted work):
Hartosh Singh Bal and Gaurav Bhatnagar, "Stanley--Elder--Fine theorems for colored partitions",
arXiv:2102.03486 (submitted 2021-02-05, updated 2021-03-04), https://arxiv.org/abs/2102.03486.
Copyright © 2021 Hartosh Singh Bal and Gaurav Bhatnagar.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import PaperLib.Combinatorics.Overpartition.Basic
public import Papers.arxiv_2102_03486.ColoredAtLeast

/-!
# Overpartition Frequencies and Ancillary Counting Functions

Formalization of the overpartition frequency functions `F_k(n)`, `F_k^d(n)`, `\overline{F}_k(n)`,
at-least-`k` counts `\overline{G}_k(n)`, and ancillary counting functions `\overline{p}_m(n)`,
`O_m(n)`, `O_{\overline{m}}(n)`, `\overline{O}_m(n)`, and `\overline{T}_m(n)` from Section 6
(``, lines 677-766) of Hartosh Singh Bal and Gaurav Bhatnagar,
*Stanley--Elder--Fine theorems for colored partitions* (`arXiv:2102.03486`, revised 2021-03-04).

## Main declarations

- Overpartition frequencies and at-least-`k` counts:
  - `Papers.arxiv_2102_03486.overlineOrdFreq`,
    `Papers.arxiv_2102_03486.overlineDistFreq`,
    `Papers.arxiv_2102_03486.overlineFreq`,
    `Papers.arxiv_2102_03486.overlineFreq_eq_add`,
    `Papers.arxiv_2102_03486.overlineTotalOrdFreq`,
    `Papers.arxiv_2102_03486.overlineTotalDistFreq`,
    `Papers.arxiv_2102_03486.overlineTotalFreq`,
    `Papers.arxiv_2102_03486.overlineTotalAtLeast`,
    `Papers.arxiv_2102_03486.overlineTotalFreq_eq_add`.
- Ancillary overpartition counting functions and recurrences:
  - `Papers.arxiv_2102_03486.overlinePartCount`,
    `Papers.arxiv_2102_03486.overlineUnoverlinedOccurCount`,
    `Papers.arxiv_2102_03486.overlineOverlinedOnlyOccurCount`,
    `Papers.arxiv_2102_03486.overlineOccurCount`,
    `Papers.arxiv_2102_03486.overlineThriceCount`,
    `Papers.arxiv_2102_03486.overlinePartCount_eq_overpartitionCount_sub`,
    `Papers.arxiv_2102_03486.overlineUnoverlinedOccurCount_eq_overpartitionCount_sub`,
    `Papers.arxiv_2102_03486.overlineOccurCount_eq_add`,
    `Papers.arxiv_2102_03486.sum_overlineOccurCount_eq_overlineTotalAtLeast_one`,
    `Papers.arxiv_2102_03486.sum_overlineThriceCount_eq_overlineTotalAtLeast_three`,
    `Papers.arxiv_2102_03486.overlineOverlinedOnlyOccurCount_add_overlineOccurCount`,
    `Papers.arxiv_2102_03486.overlineOccurCount_add_rec`,
    `Papers.arxiv_2102_03486.int_overlineOverlinedOnlyOccurCount_eq_sum`,
    `Papers.arxiv_2102_03486.int_overlineOccurCount_eq_sum`,
    `Papers.arxiv_2102_03486.overlineThriceCount_eq_overlineOccurCount_sub`,
    `Papers.arxiv_2102_03486.overlineThriceCount_eq_add_overlineOverlinedOnly`,
    `Papers.arxiv_2102_03486.int_overlineThriceCount_eq_sum`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.03486`, revised 2021-03-04):
- Section 6 (``, lines 677-766):
  - Overpartition frequencies `F_k(n)`, `F_k^d(n)`, `\overline{F}_k(n)` and at-least counts
    `\overline{G}_k(n)` (`lines 679-685`): `overlineTotalOrdFreq`, `overlineTotalDistFreq`,
    `overlineTotalFreq`, `overlineTotalAtLeast`.
  - `` (`line 707`): `overlinePartCount_eq_overpartitionCount_sub`.
  - Ancillary counts `O_m(n)`, `O_{\overline{m}}(n)`, `\overline{O}_m(n)`, `\overline{T}_m(n)`
    (`lines 709-733`): `overlineUnoverlinedOccurCount_eq_overpartitionCount_sub`,
    `overlineOccurCount_eq_add`, `sum_overlineOccurCount_eq_overlineTotalAtLeast_one`,
    `sum_overlineThriceCount_eq_overlineTotalAtLeast_three`,
    `overlineOverlinedOnlyOccurCount_add_overlineOccurCount`, `overlineOccurCount_add_rec`,
    `int_overlineOverlinedOnlyOccurCount_eq_sum`.
  - `` (`line 744`): `int_overlineOccurCount_eq_sum`.
  - `` (`line 764`): `int_overlineThriceCount_eq_sum`.

## Formalization notes

Minor typographical slips in Section 6 (`arXiv:2102.03486`, revised 2021-03-04):
- Line 729 prints `O_1(n) = p(n - 1)` instead of `\overline{p}(n - 1)`
  (`overlineUnoverlinedOccurCount_eq_overpartitionCount_sub`).
- Line 731 prints `-\overline{p}(n - 4)` without the coefficient `2` (`-2\overline{p}(n - 4)`) in
  the alternating expansion of `O_{\overline{1}}(n)` (`int_overlineOverlinedOnlyOccurCount_eq_sum`).
- Line 738 and line 743 print `((n)` instead of `(n)`.
- Line 752 skips `-\overline{p}(n - 6)` between `\overline{p}(n - 5)` and `-\overline{p}(n - 7)`
  in `\overline{T}_1(n)`; `\eqref{T-m}` at line 764 (`int_overlineThriceCount_eq_sum`) has the
  intended alternating series.
-/

@[expose] public section

namespace Papers.arxiv_2102_03486

/-! ### Private Helpers -/

private lemma replicate_le_of_le_count {α : Type*} [DecidableEq α] {s : Multiset α} {x : α}
    {k : ℕ} (hk : k ≤ s.count x) :
    Multiset.replicate k x ≤ s :=
  Multiset.le_iff_count.mpr fun q ↦ by
    by_cases hq : q = x
    · subst hq; simpa using hk
    · simp [Multiset.count_replicate, Ne.symm hq]

private lemma val_le_parts_of_mem_overpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ Nat.Partition.overpartitions n) : x.2.val ≤ x.1.parts := by
  have hS := Nat.Partition.mem_overpartitions.mp hx
  rw [Nat.Partition.isOverpartition_iff] at hS
  exact (Multiset.le_iff_subset x.2.nodup).mpr fun a ha ↦ Multiset.mem_toFinset.mp (hS ha)

private lemma mem_overlinedOnly_iff_count_eq_one {n m : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ Nat.Partition.overpartitions n) :
    (m ∉ x.1.parts - x.2.val ∧ m ∈ x.2) ↔ x.1.parts.count m = 1 ∧ m ∈ x.2 := by
  have hle := val_le_parts_of_mem_overpartitions hx
  have hsub := congrArg (Multiset.count m) (Multiset.sub_add_cancel hle)
  rw [Multiset.count_add] at hsub
  have hcnt : x.2.val.count m = if m ∈ x.2 then 1 else 0 := by
    by_cases hm : m ∈ x.2
    · rw [ite_eq_left hm]
      have h1 : x.2.val.count m ≤ 1 := Multiset.nodup_iff_count_le_one.mp x.2.nodup m
      have h0 : 0 < x.2.val.count m := Multiset.count_pos.mpr hm
      omega
    · rw [ite_eq_right hm]; exact Multiset.count_eq_zero.mpr hm
  rw [← Multiset.count_pos, not_lt, Nat.le_zero]
  constructor
  · rintro ⟨h0, hm⟩; rw [ite_eq_left hm] at hcnt; refine ⟨by omega, hm⟩
  · rintro ⟨h1, hm⟩; rw [ite_eq_left hm] at hcnt; refine ⟨by omega, hm⟩

private lemma card_filter_overpartitions_eq_subtype {n : ℕ}
    (P : Nat.Partition n × Finset ℕ → Prop) [DecidablePred P] :
    ((Nat.Partition.overpartitions n).filter P).card =
      Fintype.card {x : {x // x ∈ Nat.Partition.overpartitions n} // P x.1} := by
  rw [Finset.card_filter, Fintype.card_subtype, Finset.card_filter]
  exact (Finset.sum_coe_sort (Nat.Partition.overpartitions n)
    (fun x ↦ if P x then 1 else 0)).symm

private lemma sum_overpartitions_filter_count_eq_totalAtLeast {k n : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc 1 n,
        ((Nat.Partition.overpartitions n).filter fun x ↦ k ≤ x.1.parts.count m).card =
      ∑ x ∈ Nat.Partition.overpartitions n, ordAtLeast x.1 k := by
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ordAtLeast_def, ← Finset.card_filter]
  refine Finset.card_bij (fun m _ ↦ m) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have hpos : 0 < x.1.parts.count m := lt_of_lt_of_le hk hm.2
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hpos), hm.2⟩
  · intro m hm; simp only [Finset.mem_filter, Multiset.mem_toFinset] at hm
    exact ⟨m, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨x.1.parts_pos hm.1, x.1.le_of_mem_parts hm.1⟩, hm.2⟩, rfl⟩

/-! ### Overpartition Frequencies and At-Least Counts -/

/-- Frequency of un-overlined part size `k` in an overpartition
`x : Nat.Partition n × Finset ℕ`. -/
def overlineOrdFreq {n : ℕ} (x : Nat.Partition n × Finset ℕ) (k : ℕ) : ℕ :=
  (x.1.parts - x.2.val).count k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.overlineOrdFreq`. -/
theorem overlineOrdFreq_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) (k : ℕ) :
    overlineOrdFreq x k = (x.1.parts - x.2.val).count k := rfl

/-- Frequency of overlined part `\overline{k}` in an overpartition
`x : Nat.Partition n × Finset ℕ`. -/
def overlineDistFreq {n : ℕ} (x : Nat.Partition n × Finset ℕ) (k : ℕ) : ℕ :=
  x.2.val.count k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.overlineDistFreq`. -/
theorem overlineDistFreq_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) (k : ℕ) :
    overlineDistFreq x k = x.2.val.count k := rfl

/-- Combined frequency of part size `k` (counting both `k` and `\overline{k}`) in an
overpartition `x : Nat.Partition n × Finset ℕ`. -/
def overlineFreq {n : ℕ} (x : Nat.Partition n × Finset ℕ) (k : ℕ) : ℕ :=
  x.1.parts.count k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.overlineFreq`. -/
theorem overlineFreq_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) (k : ℕ) :
    overlineFreq x k = x.1.parts.count k := rfl

/-- Splitting the combined part frequency `overlineFreq x k` into un-overlined and overlined
parts for any overpartition `x ∈ Nat.Partition.overpartitions n`. -/
theorem overlineFreq_eq_add {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : x ∈ Nat.Partition.overpartitions n) (k : ℕ) :
    overlineFreq x k = overlineOrdFreq x k + overlineDistFreq x k := by
  rw [overlineFreq_def, overlineOrdFreq_def, overlineDistFreq_def]
  have hle := val_le_parts_of_mem_overpartitions hx
  have hsub := congrArg (Multiset.count k) (Multiset.sub_add_cancel hle)
  simpa [Multiset.count_add] using hsub.symm

/-- Total frequency `F_k(n)` of un-overlined part `k` summed over
`Nat.Partition.overpartitions n`. -/
def overlineTotalOrdFreq (k n : ℕ) : ℕ :=
  ∑ x ∈ Nat.Partition.overpartitions n, overlineOrdFreq x k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.overlineTotalOrdFreq`. -/
theorem overlineTotalOrdFreq_def (k n : ℕ) :
    overlineTotalOrdFreq k n = ∑ x ∈ Nat.Partition.overpartitions n, overlineOrdFreq x k := rfl

/-- Total frequency `F_k^d(n)` of overlined part `\overline{k}` summed over
`Nat.Partition.overpartitions n`. -/
def overlineTotalDistFreq (k n : ℕ) : ℕ :=
  ∑ x ∈ Nat.Partition.overpartitions n, overlineDistFreq x k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.overlineTotalDistFreq`. -/
theorem overlineTotalDistFreq_def (k n : ℕ) :
    overlineTotalDistFreq k n = ∑ x ∈ Nat.Partition.overpartitions n, overlineDistFreq x k := rfl

/-- Combined total frequency `\overline{F}_k(n)` of part size `k` (both `k` and `\overline{k}`)
summed over `Nat.Partition.overpartitions n`. -/
def overlineTotalFreq (k n : ℕ) : ℕ :=
  ∑ x ∈ Nat.Partition.overpartitions n, overlineFreq x k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.overlineTotalFreq`. -/
theorem overlineTotalFreq_def (k n : ℕ) :
    overlineTotalFreq k n = ∑ x ∈ Nat.Partition.overpartitions n, overlineFreq x k := rfl

/-- Total count `\overline{G}_k(n)` of distinct part sizes `m` occurring at least `k` times
(counting both `m` and `\overline{m}`) summed over `Nat.Partition.overpartitions n`. -/
def overlineTotalAtLeast (k n : ℕ) : ℕ :=
  ∑ x ∈ Nat.Partition.overpartitions n, ordAtLeast x.1 k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.overlineTotalAtLeast`. -/
theorem overlineTotalAtLeast_def (k n : ℕ) :
    overlineTotalAtLeast k n = ∑ x ∈ Nat.Partition.overpartitions n, ordAtLeast x.1 k := rfl

/-- At `n = 0`, `overlineTotalOrdFreq k 0 = 0`. -/
@[simp, grind =] theorem overlineTotalOrdFreq_zero_right (k : ℕ) :
    overlineTotalOrdFreq k 0 = 0 := by
  rw [overlineTotalOrdFreq_def]
  exact Finset.sum_eq_zero fun x _ ↦ by
    rw [overlineOrdFreq_def, Subsingleton.elim x.1 default, Nat.Partition.partition_zero_parts,
      Multiset.zero_sub, Multiset.count_zero]

/-- At `n = 0`, `overlineTotalDistFreq k 0 = 0`. -/
@[simp, grind =] theorem overlineTotalDistFreq_zero_right (k : ℕ) :
    overlineTotalDistFreq k 0 = 0 := by
  rw [overlineTotalDistFreq_def]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hle := val_le_parts_of_mem_overpartitions hx
  rw [Subsingleton.elim x.1 default, Nat.Partition.partition_zero_parts, Multiset.le_zero] at hle
  rw [overlineDistFreq_def, hle, Multiset.count_zero]

/-- If `n < k`, then `overlineTotalOrdFreq k n = 0`. -/
theorem overlineTotalOrdFreq_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    overlineTotalOrdFreq k n = 0 := by
  rw [overlineTotalOrdFreq_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [overlineOrdFreq_def, Multiset.count_eq_zero]; intro hmem
  have hle := x.1.le_of_mem_parts (Multiset.mem_of_le (Multiset.sub_le_self _ _) hmem); omega

/-- If `n < k`, then `overlineTotalDistFreq k n = 0`. -/
theorem overlineTotalDistFreq_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    overlineTotalDistFreq k n = 0 := by
  rw [overlineTotalDistFreq_def]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [overlineDistFreq_def, Multiset.count_eq_zero]; intro hmem
  have hle := x.1.le_of_mem_parts (Multiset.mem_of_le (val_le_parts_of_mem_overpartitions hx) hmem)
  omega

/-- At `n = 0`, `overlineTotalFreq k 0 = 0`. -/
@[simp, grind =] theorem overlineTotalFreq_zero_right (k : ℕ) :
    overlineTotalFreq k 0 = 0 := by
  rw [overlineTotalFreq_def]
  exact Finset.sum_eq_zero fun x _ ↦ by
    rw [overlineFreq_def, Subsingleton.elim x.1 default, Nat.Partition.partition_zero_parts,
      Multiset.count_zero]

/-- At `n = 0`, `overlineTotalAtLeast k 0 = 0`. -/
@[simp, grind =] theorem overlineTotalAtLeast_zero_right (k : ℕ) :
    overlineTotalAtLeast k 0 = 0 := by
  rw [overlineTotalAtLeast_def]
  exact Finset.sum_eq_zero fun x _ ↦ by rw [Subsingleton.elim x.1 default, ordAtLeast_zero_n]

/-- Decomposition `\overline{F}_k(n) = F_k(n) + F_k^d(n)`. -/
theorem overlineTotalFreq_eq_add (k n : ℕ) :
    overlineTotalFreq k n = overlineTotalOrdFreq k n + overlineTotalDistFreq k n := by
  rw [overlineTotalFreq_def, overlineTotalOrdFreq_def, overlineTotalDistFreq_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x hx ↦ overlineFreq_eq_add hx k

/-! ### Ancillary Overpartition Counting Functions -/

/-- Ancillary count `\overline{p}_m(n)`: number of overpartitions of `n` containing `m` as an
un-overlined part. -/
def overlinePartCount (m n : ℕ) : ℕ :=
  ((Nat.Partition.overpartitions n).filter fun x ↦ m ∈ x.1.parts - x.2.val).card

/-- Definitional unfolding of `Papers.arxiv_2102_03486.overlinePartCount`. -/
theorem overlinePartCount_def (m n : ℕ) :
    overlinePartCount m n =
      ((Nat.Partition.overpartitions n).filter fun x ↦ m ∈ x.1.parts - x.2.val).card := rfl

/-- Ancillary count `O_m(n)`: number of overpartitions of `n` where the un-overlined part `m`
appears at least once. -/
def overlineUnoverlinedOccurCount (m n : ℕ) : ℕ :=
  ((Nat.Partition.overpartitions n).filter fun x ↦ m ∈ x.1.parts - x.2.val).card

/-- Definitional unfolding of `Papers.arxiv_2102_03486.overlineUnoverlinedOccurCount`. -/
theorem overlineUnoverlinedOccurCount_def (m n : ℕ) :
    overlineUnoverlinedOccurCount m n =
      ((Nat.Partition.overpartitions n).filter fun x ↦ m ∈ x.1.parts - x.2.val).card := rfl

/-- Ancillary count `O_{\overline{m}}(n)`: number of overpartitions of `n` where the un-overlined
part `m` does not appear and `\overline{m}` appears. -/
def overlineOverlinedOnlyOccurCount (m n : ℕ) : ℕ :=
  ((Nat.Partition.overpartitions n).filter fun x ↦ m ∉ x.1.parts - x.2.val ∧ m ∈ x.2).card

/-- Definitional unfolding of `Papers.arxiv_2102_03486.overlineOverlinedOnlyOccurCount`. -/
theorem overlineOverlinedOnlyOccurCount_def (m n : ℕ) :
    overlineOverlinedOnlyOccurCount m n =
      ((Nat.Partition.overpartitions n).filter fun x ↦
        m ∉ x.1.parts - x.2.val ∧ m ∈ x.2).card := rfl

/-- Ancillary count `\overline{O}_m(n)`: number of overpartitions of `n` where the part `m` or
`\overline{m}` appears at least once. -/
def overlineOccurCount (m n : ℕ) : ℕ :=
  ((Nat.Partition.overpartitions n).filter fun x ↦ 1 ≤ x.1.parts.count m).card

/-- Definitional unfolding of `Papers.arxiv_2102_03486.overlineOccurCount`. -/
theorem overlineOccurCount_def (m n : ℕ) :
    overlineOccurCount m n =
      ((Nat.Partition.overpartitions n).filter fun x ↦ 1 ≤ x.1.parts.count m).card := rfl

/-- Ancillary count `\overline{T}_m(n)`: number of overpartitions of `n` where the part `m` or
`\overline{m}` appears at least thrice. -/
def overlineThriceCount (m n : ℕ) : ℕ :=
  ((Nat.Partition.overpartitions n).filter fun x ↦ 3 ≤ x.1.parts.count m).card

/-- Definitional unfolding of `Papers.arxiv_2102_03486.overlineThriceCount`. -/
theorem overlineThriceCount_def (m n : ℕ) :
    overlineThriceCount m n =
      ((Nat.Partition.overpartitions n).filter fun x ↦ 3 ≤ x.1.parts.count m).card := rfl

/-- At `n = 0`, `overlineOccurCount m 0 = 0`. -/
@[simp, grind =] theorem overlineOccurCount_zero_right (m : ℕ) :
    overlineOccurCount m 0 = 0 := by
  rw [overlineOccurCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  rw [Subsingleton.elim x.1 default, Nat.Partition.partition_zero_parts, Multiset.count_zero]
  omega

/-- At `n = 0`, `overlineThriceCount m 0 = 0`. -/
@[simp, grind =] theorem overlineThriceCount_zero_right (m : ℕ) :
    overlineThriceCount m 0 = 0 := by
  rw [overlineThriceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  rw [Subsingleton.elim x.1 default, Nat.Partition.partition_zero_parts, Multiset.count_zero]
  omega

/-- If `n < m`, then `overlineOccurCount m n = 0`. -/
theorem overlineOccurCount_eq_zero_of_lt {m n : ℕ} (h : n < m) :
    overlineOccurCount m n = 0 := by
  rw [overlineOccurCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hcnt; have hle := x.1.le_of_mem_parts (Multiset.count_pos.mp hcnt); omega

/-- If `n < 3 * m`, then `overlineThriceCount m n = 0`. -/
theorem overlineThriceCount_eq_zero_of_lt {m n : ℕ} (h : n < 3 * m) :
    overlineThriceCount m n = 0 := by
  rw [overlineThriceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hcnt
  have hle : Multiset.replicate 3 m ≤ x.1.parts := replicate_le_of_le_count hcnt
  have hsum := congrArg Multiset.sum (Multiset.add_sub_cancel hle)
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, x.1.parts_sum] at hsum; omega

/-- Identity `O_m(n) = \overline{p}_m(n)`. -/
theorem overlineUnoverlinedOccurCount_eq_overlinePartCount (m n : ℕ) :
    overlineUnoverlinedOccurCount m n = overlinePartCount m n := rfl

private def overlineUnoverlinedEquiv {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    {x : {x // x ∈ Nat.Partition.overpartitions n} // m ∈ x.1.1.parts - x.1.2.val} ≃
      {y // y ∈ Nat.Partition.overpartitions (n - m)} where
  toFun x :=
    have hle := val_le_parts_of_mem_overpartitions x.1.2
    have hm_sub : 1 ≤ (x.1.1.1.parts - x.1.1.2.val).count m := Multiset.count_pos.mpr x.2
    have hS_sub : x.1.1.2.val ≤ x.1.1.1.parts.erase m := by
      rw [Multiset.le_iff_count]; intro a
      have ha := Multiset.le_iff_count.mp hle a; rw [Multiset.count_sub] at hm_sub
      by_cases ham : a = m
      · subst ham; rw [Multiset.count_erase_self]; omega
      · rw [Multiset.count_erase_of_ne ham]; exact ha
    let p' : Nat.Partition (n - m) :=
      { parts := x.1.1.1.parts.erase m
        parts_pos := fun ha ↦ x.1.1.1.parts_pos (Multiset.erase_subset m _ ha)
        parts_sum := by
          have hmem : m ∈ x.1.1.1.parts := Multiset.mem_of_le (Multiset.sub_le_self _ _) x.2
          have hcons := congrArg Multiset.sum (Multiset.cons_erase hmem)
          simp only [Multiset.sum_cons, x.1.1.1.parts_sum] at hcons; omega }
    ⟨(p', x.1.1.2), Nat.Partition.mem_overpartitions.mpr (by
      rw [Nat.Partition.isOverpartition_iff]; intro a ha
      exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hS_sub ha))⟩
  invFun y :=
    let p : Nat.Partition n :=
      { parts := m ::ₘ y.1.1.parts
        parts_pos := fun ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ hm)
          (fun h ↦ y.1.1.parts_pos h)
        parts_sum := by simp [y.1.1.parts_sum, hmn] }
    ⟨⟨(p, y.1.2), Nat.Partition.mem_overpartitions.mpr (by
      rw [Nat.Partition.isOverpartition_iff]; intro a ha
      have hS := Nat.Partition.mem_overpartitions.mp y.2
      rw [Nat.Partition.isOverpartition_iff] at hS
      exact Multiset.mem_toFinset.mpr
        (Multiset.mem_cons_of_mem (Multiset.mem_toFinset.mp (hS ha))))⟩,
     by
       dsimp only [p]; have hle := val_le_parts_of_mem_overpartitions y.2
       rw [← Multiset.singleton_add, Multiset.add_sub_assoc hle]
       exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self m))⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; refine Prod.ext (Nat.Partition.ext ?_) rfl
    dsimp only; exact Multiset.cons_erase (Multiset.mem_of_le (Multiset.sub_le_self _ _) x.2)
  right_inv y := by
    apply Subtype.ext; refine Prod.ext (Nat.Partition.ext ?_) rfl
    dsimp only; exact Multiset.erase_cons_head m y.1.1.parts

/-- Recurrence `\eqref{overline1}`: for `1 ≤ m ≤ n`, `\overline{p}_m(n) = \overline{p}(n - m)`.
-/
theorem overlinePartCount_eq_overpartitionCount_sub {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    overlinePartCount m n = Nat.Partition.overpartitionCount (n - m) := by
  rw [overlinePartCount_def, card_filter_overpartitions_eq_subtype,
    Nat.Partition.overpartitionCount_def, ← Fintype.card_coe]
  exact Fintype.card_congr (overlineUnoverlinedEquiv hm hmn)

/-- Identity `O_m(n) = \overline{p}(n - m)` for `1 ≤ m ≤ n`. -/
theorem overlineUnoverlinedOccurCount_eq_overpartitionCount_sub {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) :
    overlineUnoverlinedOccurCount m n = Nat.Partition.overpartitionCount (n - m) :=
  overlinePartCount_eq_overpartitionCount_sub hm hmn

/-- Splitting `\overline{O}_m(n) = O_m(n) + O_{\overline{m}}(n)`. -/
theorem overlineOccurCount_eq_add (m n : ℕ) :
    overlineOccurCount m n =
      overlineUnoverlinedOccurCount m n + overlineOverlinedOnlyOccurCount m n := by
  rw [overlineOccurCount_def, overlineUnoverlinedOccurCount_def,
    overlineOverlinedOnlyOccurCount_def, ← Finset.card_union_of_disjoint]
  · refine congrArg Finset.card ?_; ext x; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, hcnt⟩
      by_cases hm : m ∈ x.1.parts - x.2.val
      · exact Or.inl ⟨hx, hm⟩
      · refine Or.inr ⟨hx, hm, ?_⟩
        have hmem : m ∈ x.1.parts := Multiset.count_pos.mp hcnt
        by_contra hnot
        have h0 : x.2.val.count m = 0 := Multiset.count_eq_zero.mpr hnot
        have hsub : (x.1.parts - x.2.val).count m = x.1.parts.count m := by
          rw [Multiset.count_sub, h0, Nat.sub_zero]
        exact hm (Multiset.count_pos.mp (by omega))
    · rintro (⟨hx, hm⟩ | ⟨hx, _, hm⟩)
      · exact ⟨hx, Multiset.count_pos.mpr (Multiset.mem_of_le (Multiset.sub_le_self _ _) hm)⟩
      · have hS := Nat.Partition.mem_overpartitions.mp hx
        rw [Nat.Partition.isOverpartition_iff] at hS
        exact ⟨hx, Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hS hm))⟩
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2; exact hx2.2.1 hx1.2

/-- Identity `\sum_{m=1}^n \overline{O}_m(n) = \overline{G}_1(n)`. -/
theorem sum_overlineOccurCount_eq_overlineTotalAtLeast_one (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, overlineOccurCount m n = overlineTotalAtLeast 1 n := by
  simp_rw [overlineOccurCount_def]; rw [overlineTotalAtLeast_def]
  exact sum_overpartitions_filter_count_eq_totalAtLeast (le_refl 1)

/-- Identity `\sum_{m=1}^n \overline{T}_m(n) = \overline{G}_3(n)`. -/
theorem sum_overlineThriceCount_eq_overlineTotalAtLeast_three (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, overlineThriceCount m n = overlineTotalAtLeast 3 n := by
  simp_rw [overlineThriceCount_def]; rw [overlineTotalAtLeast_def]
  exact sum_overpartitions_filter_count_eq_totalAtLeast (by decide : 1 ≤ 3)

private def overlineOverlinedOnlyEquiv {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    {x : {x // x ∈ Nat.Partition.overpartitions n} //
        x.1.1.parts.count m = 1 ∧ m ∈ x.1.2} ≃
      {y : {y // y ∈ Nat.Partition.overpartitions (n - m)} // ¬ (1 ≤ y.1.1.parts.count m)} where
  toFun x :=
    let p' : Nat.Partition (n - m) :=
      { parts := x.1.1.1.parts.erase m
        parts_pos := fun ha ↦ x.1.1.1.parts_pos (Multiset.erase_subset m _ ha)
        parts_sum := by
          have hmem : m ∈ x.1.1.1.parts := Multiset.count_pos.mp (by omega)
          have hcons := congrArg Multiset.sum (Multiset.cons_erase hmem)
          simp only [Multiset.sum_cons, x.1.1.1.parts_sum] at hcons; omega }
    ⟨⟨(p', x.1.1.2.erase m), Nat.Partition.mem_overpartitions.mpr (by
      rw [Nat.Partition.isOverpartition_iff]; intro a ha
      have ha' := Finset.mem_erase.mp ha
      have hS := Nat.Partition.mem_overpartitions.mp x.1.2
      rw [Nat.Partition.isOverpartition_iff] at hS
      exact Multiset.mem_toFinset.mpr
        ((Multiset.mem_erase_of_ne ha'.1).mpr (Multiset.mem_toFinset.mp (hS ha'.2))))⟩,
     by dsimp only [p']; rw [Multiset.count_erase_self, x.2.1]; omega⟩
  invFun y :=
    let p : Nat.Partition n :=
      { parts := m ::ₘ y.1.1.1.parts
        parts_pos := fun ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ hm)
          (fun h ↦ y.1.1.1.parts_pos h)
        parts_sum := by simp [y.1.1.1.parts_sum, hmn] }
    ⟨⟨(p, insert m y.1.1.2), Nat.Partition.mem_overpartitions.mpr (by
      rw [Nat.Partition.isOverpartition_iff]; intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact Multiset.mem_toFinset.mpr (Multiset.mem_cons_self a _)
      · have hS := Nat.Partition.mem_overpartitions.mp y.1.2
        rw [Nat.Partition.isOverpartition_iff] at hS
        exact Multiset.mem_toFinset.mpr
          (Multiset.mem_cons_of_mem (Multiset.mem_toFinset.mp (hS ha'))))⟩,
     by
       dsimp only [p]
       have h0 : y.1.1.1.parts.count m = 0 := by have := y.2; omega
       simp [Multiset.count_cons_self, h0]⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; refine Prod.ext (Nat.Partition.ext ?_) ?_
    · dsimp only; exact Multiset.cons_erase (Multiset.count_pos.mp (by omega))
    · dsimp only; exact Finset.insert_erase x.2.2
  right_inv y := by
    apply Subtype.ext; apply Subtype.ext; refine Prod.ext (Nat.Partition.ext ?_) ?_
    · dsimp only; exact Multiset.erase_cons_head m y.1.1.1.parts
    · dsimp only
      have hnot : m ∉ y.1.1.2 := by
        intro hmS; have hS := Nat.Partition.mem_overpartitions.mp y.1.2
        rw [Nat.Partition.isOverpartition_iff] at hS
        exact y.2 (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hS hmS)))
      exact Finset.erase_insert hnot

/-- Relation `O_{\overline{m}}(n) + \overline{O}_m(n - m) = \overline{p}(n - m)` for `1 ≤ m ≤ n`.
-/
theorem overlineOverlinedOnlyOccurCount_add_overlineOccurCount {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) :
    overlineOverlinedOnlyOccurCount m n + overlineOccurCount m (n - m) =
      Nat.Partition.overpartitionCount (n - m) := by
  rw [overlineOverlinedOnlyOccurCount_def, overlineOccurCount_def,
    Nat.Partition.overpartitionCount_def, card_filter_overpartitions_eq_subtype,
    card_filter_overpartitions_eq_subtype]
  have h1 :
      Fintype.card {x : {x // x ∈ Nat.Partition.overpartitions n} //
          m ∉ x.1.1.parts - x.1.2.val ∧ m ∈ x.1.2} =
        Fintype.card {x : {x // x ∈ Nat.Partition.overpartitions n} //
          x.1.1.parts.count m = 1 ∧ m ∈ x.1.2} :=
    Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, (mem_overlinedOnly_iff_count_eq_one x.1.2).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (mem_overlinedOnly_iff_count_eq_one x.1.2).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [h1, Fintype.card_congr (overlineOverlinedOnlyEquiv hm hmn), add_comm,
    Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _), Fintype.card_coe]

/-- Recurrence `\overline{O}_m(n) + \overline{O}_m(n - m) = 2 * \overline{p}(n - m)` for
`1 ≤ m ≤ n`. -/
theorem overlineOccurCount_add_rec {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    overlineOccurCount m n + overlineOccurCount m (n - m) =
      2 * Nat.Partition.overpartitionCount (n - m) := by
  rw [overlineOccurCount_eq_add m n,
    overlineUnoverlinedOccurCount_eq_overpartitionCount_sub hm hmn,
    add_assoc, overlineOverlinedOnlyOccurCount_add_overlineOccurCount hm hmn, two_mul]

/-- Explicit alternating sum `\eqref{O-m}` for `\overline{O}_m(n)` in `ℤ`. -/
theorem int_overlineOccurCount_eq_sum {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (overlineOccurCount m n : ℤ) =
      2 * ∑ j ∈ Finset.Icc 1 (n / m),
        (-1 : ℤ) ^ (j - 1) * (Nat.Partition.overpartitionCount (n - j * m) : ℤ) := by
  rw [sum_rec_alt_eq_sum_Icc hm (overlineOccurCount m)
    (fun r ↦ 2 * Nat.Partition.overpartitionCount r)
    (fun _ hlt ↦ overlineOccurCount_eq_zero_of_lt hlt)
    (fun _ hle ↦ overlineOccurCount_add_rec hm hle) n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring

/-- Explicit alternating sum for `O_{\overline{m}}(n)` in `ℤ` (`main.tex`, line 731):
`O_{\overline{m}}(n) = \overline{p}(n - m) - 2\overline{p}(n - 2m) + 2\overline{p}(n - 3m) - \cdots`
for `1 ≤ m ≤ n`. -/
theorem int_overlineOverlinedOnlyOccurCount_eq_sum {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (overlineOverlinedOnlyOccurCount m n : ℤ) =
      (Nat.Partition.overpartitionCount (n - m) : ℤ) +
        2 * ∑ j ∈ Finset.Icc 2 (n / m),
          (-1 : ℤ) ^ (j - 1) * (Nat.Partition.overpartitionCount (n - j * m) : ℤ) := by
  have hsplit := congrArg (Nat.cast (R := ℤ)) (overlineOccurCount_eq_add m n)
  rw [Nat.cast_add, overlineUnoverlinedOccurCount_eq_overpartitionCount_sub hm hmn,
    int_overlineOccurCount_eq_sum hm n] at hsplit
  have hdiv : 1 ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using hmn)
  have hIcc : Finset.Icc 1 (n / m) = insert 1 (Finset.Icc 2 (n / m)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)] at hsplit
  simp only [Nat.sub_self, pow_zero, one_mul] at hsplit
  linarith

private def overlineThriceEquiv {m n : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    {x : {x // x ∈ Nat.Partition.overpartitions n} // 3 ≤ x.1.1.parts.count m} ≃
      {y : {y // y ∈ Nat.Partition.overpartitions (n - 2 * m)} //
        1 ≤ y.1.1.parts.count m} where
  toFun x :=
    have hrep : Multiset.replicate 2 m ≤ x.1.1.1.parts := replicate_le_of_le_count (by omega)
    let p' : Nat.Partition (n - 2 * m) :=
      { parts := x.1.1.1.parts - Multiset.replicate 2 m
        parts_pos := fun ha ↦
          x.1.1.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
        parts_sum := by
          have hsum := congrArg Multiset.sum (Multiset.add_sub_cancel hrep)
          simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
            x.1.1.1.parts_sum] at hsum; omega }
    ⟨⟨(p', x.1.1.2), Nat.Partition.mem_overpartitions.mpr (by
      rw [Nat.Partition.isOverpartition_iff]; intro a ha
      have ha_sub : a ∈ p'.parts := by
        by_cases ham : a = m
        · subst ham; apply Multiset.count_pos.mp
          change 0 < (x.1.1.1.parts - Multiset.replicate 2 a).count a
          rw [Multiset.count_sub, Multiset.count_replicate_self]; omega
        · have hS := Nat.Partition.mem_overpartitions.mp x.1.2
          rw [Nat.Partition.isOverpartition_iff] at hS
          have hmem : a ∈ x.1.1.1.parts := Multiset.mem_toFinset.mp (hS ha)
          apply Multiset.count_pos.mp
          change 0 < (x.1.1.1.parts - Multiset.replicate 2 m).count a
          rw [Multiset.count_sub, Multiset.count_replicate, ite_eq_right (Ne.symm ham),
            Nat.sub_zero]
          exact Multiset.count_pos.mpr hmem
      exact Multiset.mem_toFinset.mpr ha_sub)⟩,
     by dsimp only [p']; rw [Multiset.count_sub, Multiset.count_replicate_self]; omega⟩
  invFun y :=
    let p : Nat.Partition n :=
      { parts := Multiset.replicate 2 m + y.1.1.1.parts
        parts_pos := fun ha ↦ (Multiset.mem_add.mp ha).elim
          (fun h ↦ by rw [(Multiset.mem_replicate.mp h).2]; exact hm)
          (fun h ↦ y.1.1.1.parts_pos h)
        parts_sum := by
          simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, y.1.1.1.parts_sum]
          omega }
    ⟨⟨(p, y.1.1.2), Nat.Partition.mem_overpartitions.mpr (by
      rw [Nat.Partition.isOverpartition_iff]; intro a ha
      have hS := Nat.Partition.mem_overpartitions.mp y.1.2
      rw [Nat.Partition.isOverpartition_iff] at hS
      exact Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_toFinset.mp (hS ha)))))⟩,
     by dsimp only [p]; rw [Multiset.count_add, Multiset.count_replicate_self]; omega⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; refine Prod.ext (Nat.Partition.ext ?_) rfl
    dsimp only; rw [add_comm]; exact Multiset.sub_add_cancel (replicate_le_of_le_count (by omega))
  right_inv y := by
    apply Subtype.ext; apply Subtype.ext; refine Prod.ext (Nat.Partition.ext ?_) rfl
    dsimp only; exact add_tsub_cancel_left (Multiset.replicate 2 m) y.1.1.1.parts

/-- Direct shift identity `\overline{T}_m(n) = \overline{O}_m(n - 2 * m)` for all `1 ≤ m`, `n`.
-/
theorem overlineThriceCount_eq_overlineOccurCount_sub {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    overlineThriceCount m n = overlineOccurCount m (n - 2 * m) := by
  rcases lt_or_ge n (2 * m) with hlt | h2m
  · have hsub : n - 2 * m = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [overlineThriceCount_eq_zero_of_lt (by omega), hsub, overlineOccurCount_zero_right]
  · rw [overlineThriceCount_def, overlineOccurCount_def,
      card_filter_overpartitions_eq_subtype, card_filter_overpartitions_eq_subtype]
    exact Fintype.card_congr (overlineThriceEquiv hm h2m)

/-- Recurrence `\overline{T}_m(n) = \overline{p}(n - 3 * m) + O_{\overline{m}}(n - 2 * m)` for
`1 ≤ m` and `3 * m ≤ n`. -/
theorem overlineThriceCount_eq_add_overlineOverlinedOnly {m n : ℕ} (hm : 1 ≤ m)
    (h3m : 3 * m ≤ n) :
    overlineThriceCount m n =
      Nat.Partition.overpartitionCount (n - 3 * m) +
        overlineOverlinedOnlyOccurCount m (n - 2 * m) := by
  rw [overlineThriceCount_eq_overlineOccurCount_sub hm n,
    overlineOccurCount_eq_add m (n - 2 * m),
    overlineUnoverlinedOccurCount_eq_overlinePartCount,
    overlinePartCount_eq_overpartitionCount_sub hm (by omega),
    Nat.sub_sub, show 2 * m + m = 3 * m by omega]

/-- Explicit alternating sum `\eqref{T-m}` for `\overline{T}_m(n)` in `ℤ`. -/
theorem int_overlineThriceCount_eq_sum {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (overlineThriceCount m n : ℤ) =
      2 * ∑ j ∈ Finset.Icc 3 (n / m),
        (-1 : ℤ) ^ (j - 3) * (Nat.Partition.overpartitionCount (n - j * m) : ℤ) := by
  rw [overlineThriceCount_eq_overlineOccurCount_sub hm n,
    int_overlineOccurCount_eq_sum hm (n - 2 * m)]
  rcases lt_or_ge n (2 * m) with hlt | h2m
  · have hsub : n - 2 * m = 0 := Nat.sub_eq_zero_of_le hlt.le
    have hdiv : n / m < 3 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
    rw [hsub, Nat.zero_div, Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega)]
    simp
  · refine congrArg (2 * ·) ?_
    have hdiv2 : (n - 2 * m) / m + 2 = n / m := by
      have h := Nat.add_mul_div_right (n - 2 * m) 2 hm
      rw [Nat.sub_add_cancel h2m] at h; exact h.symm
    refine Finset.sum_bij (fun j _ ↦ j + 2) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro _ _ _ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      have h1 : j + 2 - 3 = j - 1 := by omega
      have h2 : n - (j + 2) * m = n - 2 * m - j * m := by
        rw [add_mul, Nat.sub_sub, add_comm (j * m) (2 * m)]
      rw [h1, h2]

end Papers.arxiv_2102_03486
