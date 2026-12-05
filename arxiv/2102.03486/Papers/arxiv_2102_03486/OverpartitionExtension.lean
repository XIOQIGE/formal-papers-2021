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

public import Papers.arxiv_2102_03486.ShiftColor
public import Papers.arxiv_2102_03486.OverpartitionAncillary

/-!
# Overpartition Stanley--Elder--Fine Identity: `\overline{F}_1 = \overline{G}_1 - \overline{G}_3`

Formalization of the second main theorem of Section 6 (``,
lines 677-777) of Hartosh Singh Bal and Gaurav Bhatnagar, *Stanley--Elder--Fine theorems for
colored partitions* (`arXiv:2102.03486`, revised 2021-03-04), built on the `(k + b)`-colored
partition identities in `ShiftColor` and the overpartition frequencies and ancillary counting
functions in `OverpartitionAncillary`:
- Closed-form sum formula for `overlineTotalOrdFreq` (`F_k(n)`) and alternating recurrence/sum
  formula for `overlineTotalDistFreq` (`F_k^d(n)`).
- Explicit formula `\eqref{F1-overpartitions}` for `\overline{F}_1(n)` and the second
  Stanley--Elder--Fine theorem `\overline{F}_1(n) = \overline{G}_1(n) - \overline{G}_3(n)`.
- Concrete non-vacuity witness (`n = 11`) and exact evaluation (`n = 3`).

## Main declarations

- Overpartition frequency formulas (`F_k(n)`, `F_k^d(n)`, `\overline{F}_1(n)`):
  - `Papers.arxiv_2102_03486.overlineTotalOrdFreq_eq_sum`,
    `Papers.arxiv_2102_03486.overlineTotalDistFreq_add_rec`,
    `Papers.arxiv_2102_03486.int_overlineTotalDistFreq_eq_sum`,
    `Papers.arxiv_2102_03486.overlineTotalFreq_one_eq_two_mul_sum`.
- Second theorem of Section 6 (`\overline{F}_1(n) = \overline{G}_1(n) - \overline{G}_3(n)`):
  - `Papers.arxiv_2102_03486.stanleyElderFine_overpartition_one_add`,
    `Papers.arxiv_2102_03486.stanleyElderFine_overpartition_one`.
- Non-vacuity and exact evaluations:
  - `Papers.arxiv_2102_03486.witness_overpartition_eleven`,
    `Papers.arxiv_2102_03486.overpartition_one_three_values`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.03486`, revised 2021-03-04):
- Section 6 (``, lines 677-777):
  - `` (`line 701`):
    `Papers.arxiv_2102_03486.overlineTotalFreq_one_eq_two_mul_sum`.
  - Second theorem (`lines 688-691`):
    `Papers.arxiv_2102_03486.stanleyElderFine_overpartition_one_add`,
    `Papers.arxiv_2102_03486.stanleyElderFine_overpartition_one`.
  - Overpartition witness (`lines 682-683`):
    `Papers.arxiv_2102_03486.witness_overpartition_eleven`.
  - The `(k + b)`-colored remark (`lines 673-675`) is re-exported from `ShiftColor`, and the
    ancillary recurrences (``, ``, ``) are re-exported from
    `OverpartitionAncillary`.

## Formalization notes

Minor typographical slips in the Section 6 prose and proof displays (`arXiv:2102.03486`,
revised 2021-03-04):
- Lines 681 and 686 describe `\overline{F}_1(n) = F_1(n) + F_1^d(n)` informally as "the number of
  overpartitions of `n` with `1` or `\overline{1}` as a part" rather than the total frequency of `1`
  and `\overline{1}` across all overpartitions of `n`; the formula `\overline{F}_k = F_k + F_k^d`
  (line 680) and Theorem (lines 688-691) hold for the total frequency.
- Line 695 prints `\overline{p}(n-2)` twice in `F_1(n)`, and line 697 prints
  `-\overline{p}(n-2)+\overline{p}(n-2)` in `F_1^d(n)`.
- All formal statements in lines 673-777 hold without modification.
-/

@[expose] public section

namespace Papers.arxiv_2102_03486

/-! ### Second Theorem of Section 6: `\overline{F}_1(n) = \overline{G}_1(n) - \overline{G}_3(n)` -/

private lemma overlineTotalOrdFreq_rec {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    overlineTotalOrdFreq k n =
      Nat.Partition.overpartitionCount (n - k) + overlineTotalOrdFreq k (n - k) := by
  have hval : ∀ {m : ℕ} {x : Nat.Partition m × Finset ℕ},
      x ∈ Nat.Partition.overpartitions m → x.2.val ≤ x.1.parts := by
    intro m x hx
    have hS := Nat.Partition.mem_overpartitions.mp hx
    rw [Nat.Partition.isOverpartition_iff] at hS
    exact (Multiset.le_iff_subset x.2.nodup).mpr fun a ha ↦ Multiset.mem_toFinset.mp (hS ha)
  let eqv :
      {x : {x // x ∈ Nat.Partition.overpartitions n} // k ∈ x.1.1.parts - x.1.2.val} ≃
        {y // y ∈ Nat.Partition.overpartitions (n - k)} :=
    { toFun := fun x ↦
        have hle := hval x.1.2
        have hm_sub : 1 ≤ (x.1.1.1.parts - x.1.1.2.val).count k := Multiset.count_pos.mpr x.2
        have hS_sub : x.1.1.2.val ≤ x.1.1.1.parts.erase k := by
          rw [Multiset.le_iff_count]; intro a
          have ha := Multiset.le_iff_count.mp hle a; rw [Multiset.count_sub] at hm_sub
          by_cases hak : a = k
          · subst hak; rw [Multiset.count_erase_self]; omega
          · rw [Multiset.count_erase_of_ne hak]; exact ha
        let p' : Nat.Partition (n - k) :=
          { parts := x.1.1.1.parts.erase k
            parts_pos := fun ha ↦ x.1.1.1.parts_pos (Multiset.erase_subset k _ ha)
            parts_sum := by
              have hmem : k ∈ x.1.1.1.parts := Multiset.mem_of_le (Multiset.sub_le_self _ _) x.2
              have hcons := congrArg Multiset.sum (Multiset.cons_erase hmem)
              simp only [Multiset.sum_cons, x.1.1.1.parts_sum] at hcons; omega }
        ⟨(p', x.1.1.2), Nat.Partition.mem_overpartitions.mpr (by
          rw [Nat.Partition.isOverpartition_iff]; intro a ha
          exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hS_sub ha))⟩
      invFun := fun y ↦
        let p : Nat.Partition n :=
          { parts := k ::ₘ y.1.1.parts
            parts_pos := fun ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ hk)
              (fun h ↦ y.1.1.parts_pos h)
            parts_sum := by simp [y.1.1.parts_sum, hkn] }
        ⟨⟨(p, y.1.2), Nat.Partition.mem_overpartitions.mpr (by
          rw [Nat.Partition.isOverpartition_iff]; intro a ha
          have hS := Nat.Partition.mem_overpartitions.mp y.2
          rw [Nat.Partition.isOverpartition_iff] at hS
          exact Multiset.mem_toFinset.mpr
            (Multiset.mem_cons_of_mem (Multiset.mem_toFinset.mp (hS ha))))⟩,
         by
           dsimp only [p]; have hle := hval y.2
           rw [← Multiset.singleton_add, Multiset.add_sub_assoc hle]
           exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self k))⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext; refine Prod.ext (Nat.Partition.ext ?_) rfl
        dsimp only; exact Multiset.cons_erase (Multiset.mem_of_le (Multiset.sub_le_self _ _) x.2)
      right_inv := fun y ↦ by
        apply Subtype.ext; refine Prod.ext (Nat.Partition.ext ?_) rfl
        dsimp only; exact Multiset.erase_cons_head k y.1.1.parts }
  rw [overlineTotalOrdFreq_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Nat.Partition.overpartitions n)
    (fun x ↦ k ∈ x.1.parts - x.2.val) (fun x ↦ overlineOrdFreq x k)
  rw [← hsplit]
  have h0 : ∑ x ∈ (Nat.Partition.overpartitions n).filter (fun x ↦ ¬ k ∈ x.1.parts - x.2.val),
      overlineOrdFreq x k = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [overlineOrdFreq_def, Multiset.count_eq_zero]; exact (Finset.mem_filter.mp hx).2
  rw [h0, add_zero]
  have hcoe :
      (∑ x ∈ (Nat.Partition.overpartitions n).filter (fun x ↦ k ∈ x.1.parts - x.2.val),
          overlineOrdFreq x k) =
        ∑ x : {x : {x // x ∈ Nat.Partition.overpartitions n} // k ∈ x.1.1.parts - x.1.2.val},
          overlineOrdFreq x.1.1 k := by
    rw [← Finset.sum_coe_sort ((Nat.Partition.overpartitions n).filter
      (fun x ↦ k ∈ x.1.parts - x.2.val))]
    refine Fintype.sum_equiv
      { toFun := fun x ↦ ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
  rw [hcoe]
  refine (Fintype.sum_equiv eqv _
    (fun y ↦ 1 + overlineOrdFreq y.1 k) fun x ↦ ?_).trans ?_
  · rw [overlineOrdFreq_def, overlineOrdFreq_def]
    change Multiset.count k (x.1.1.1.parts - x.1.1.2.val) =
      1 + Multiset.count k (x.1.1.1.parts.erase k - x.1.1.2.val)
    have hle := hval x.1.2
    have hle_k := Multiset.le_iff_count.mp hle k
    have hm_sub : 1 ≤ (x.1.1.1.parts - x.1.1.2.val).count k := Multiset.count_pos.mpr x.2
    rw [Multiset.count_sub] at hm_sub
    rw [Multiset.count_sub, Multiset.count_sub, Multiset.count_erase_self]
    omega
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, mul_one, ← Nat.Partition.overpartitionCount_def,
      Finset.sum_coe_sort (Nat.Partition.overpartitions (n - k)) (fun x ↦ overlineOrdFreq x k),
      ← overlineTotalOrdFreq_def]

/-- Explicit sum formula for `overlineTotalOrdFreq`: for `1 ≤ k`, `overlineTotalOrdFreq k n`
equals `∑ j ∈ Finset.Icc 1 (n / k), Nat.Partition.overpartitionCount (n - j * k)`. -/
theorem overlineTotalOrdFreq_eq_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    overlineTotalOrdFreq k n =
      ∑ j ∈ Finset.Icc 1 (n / k), Nat.Partition.overpartitionCount (n - j * k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n k with hlt | hle
    · simp [overlineTotalOrdFreq_eq_zero_of_lt hlt, Nat.div_eq_of_lt hlt]
    · have hsub_lt : n - k < n := Nat.sub_lt (lt_of_lt_of_le hk hle) hk
      rw [overlineTotalOrdFreq_rec hk hle, ih (n - k) hsub_lt]
      have hdiv_pos : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hle)
      have hdiv_sub : (n - k) / k + 1 = n / k := by
        rw [← Nat.add_div_right (n - k) hk, Nat.sub_add_cancel hle]
      have hIcc : Finset.Icc 1 (n / k) = insert 1 (Finset.Icc 2 (n / k)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), one_mul]
      congr 1; refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro _ _ _ _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; rw [Nat.sub_sub, add_mul, one_mul, add_comm k (j * k)]

private def overlineDistInsertEquiv {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    {x : {x // x ∈ Nat.Partition.overpartitions n} // k ∈ x.1.2} ≃
      {y : {y // y ∈ Nat.Partition.overpartitions (n - k)} // k ∉ y.1.2} where
  toFun x :=
    have hS := Nat.Partition.mem_overpartitions.mp x.1.2
    have hmem : k ∈ x.1.1.1.parts := by
      rw [Nat.Partition.isOverpartition_iff] at hS; exact Multiset.mem_toFinset.mp (hS x.2)
    let p' : Nat.Partition (n - k) :=
      { parts := x.1.1.1.parts.erase k
        parts_pos := fun ha ↦ x.1.1.1.parts_pos (Multiset.erase_subset k _ ha)
        parts_sum := by
          have hcons := congrArg Multiset.sum (Multiset.cons_erase hmem)
          simp only [Multiset.sum_cons, x.1.1.1.parts_sum] at hcons; omega }
    ⟨⟨(p', x.1.1.2.erase k), Nat.Partition.mem_overpartitions.mpr (by
      rw [Nat.Partition.isOverpartition_iff]; intro a ha
      have ha' := Finset.mem_erase.mp ha
      rw [Nat.Partition.isOverpartition_iff] at hS
      exact Multiset.mem_toFinset.mpr
        ((Multiset.mem_erase_of_ne ha'.1).mpr (Multiset.mem_toFinset.mp (hS ha'.2))))⟩,
     Finset.notMem_erase k _⟩
  invFun y :=
    let p : Nat.Partition n :=
      { parts := k ::ₘ y.1.1.1.parts
        parts_pos := fun ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ hk)
          (fun h ↦ y.1.1.1.parts_pos h)
        parts_sum := by simp [y.1.1.1.parts_sum, hkn] }
    ⟨⟨(p, insert k y.1.1.2), Nat.Partition.mem_overpartitions.mpr (by
      rw [Nat.Partition.isOverpartition_iff]; intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact Multiset.mem_toFinset.mpr (Multiset.mem_cons_self a _)
      · have hS := Nat.Partition.mem_overpartitions.mp y.1.2
        rw [Nat.Partition.isOverpartition_iff] at hS
        exact Multiset.mem_toFinset.mpr
          (Multiset.mem_cons_of_mem (Multiset.mem_toFinset.mp (hS ha'))))⟩,
     Finset.mem_insert_self k _⟩
  left_inv x := by
    have hS := Nat.Partition.mem_overpartitions.mp x.1.2
    have hmem : k ∈ x.1.1.1.parts := by
      rw [Nat.Partition.isOverpartition_iff] at hS; exact Multiset.mem_toFinset.mp (hS x.2)
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext (Nat.Partition.ext (Multiset.cons_erase hmem)) (Finset.insert_erase x.2)
  right_inv y := by
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext (Nat.Partition.ext (Multiset.erase_cons_head k _)) (Finset.erase_insert y.2)

private lemma overlineTotalDistFreq_eq_card_subtype (k n : ℕ) :
    overlineTotalDistFreq k n =
      Fintype.card {x : {x // x ∈ Nat.Partition.overpartitions n} // k ∈ x.1.2} := by
  rw [overlineTotalDistFreq_def, Fintype.card_subtype, Finset.card_filter]
  rw [Finset.sum_coe_sort (Nat.Partition.overpartitions n) (fun x ↦ if k ∈ x.2 then 1 else 0)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [overlineDistFreq_def]
  by_cases hm : k ∈ x.2
  · rw [ite_eq_left hm]
    have h1 : x.2.val.count k ≤ 1 := Multiset.nodup_iff_count_le_one.mp x.2.nodup k
    have h0 : 0 < x.2.val.count k := Multiset.count_pos.mpr hm; omega
  · rw [ite_eq_right hm, Multiset.count_eq_zero.mpr hm]

/-- Recurrence for `overlineTotalDistFreq`: for `1 ≤ k ≤ n`,
`overlineTotalDistFreq k n + overlineTotalDistFreq k (n - k)` equals
`Nat.Partition.overpartitionCount (n - k)`. -/
theorem overlineTotalDistFreq_add_rec {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    overlineTotalDistFreq k n + overlineTotalDistFreq k (n - k) =
      Nat.Partition.overpartitionCount (n - k) := by
  rw [overlineTotalDistFreq_eq_card_subtype, overlineTotalDistFreq_eq_card_subtype,
    Fintype.card_congr (overlineDistInsertEquiv hk hkn), add_comm,
    Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _),
    Fintype.card_coe, Nat.Partition.overpartitionCount_def]

/-- Alternating sum formula for `overlineTotalDistFreq` in `ℤ` for all `1 ≤ k`. -/
theorem int_overlineTotalDistFreq_eq_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (overlineTotalDistFreq k n : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n / k),
        (-1 : ℤ) ^ (j - 1) * (Nat.Partition.overpartitionCount (n - j * k) : ℤ) :=
  sum_rec_alt_eq_sum_Icc hk (overlineTotalDistFreq k) Nat.Partition.overpartitionCount
    (fun _ hm ↦ overlineTotalDistFreq_eq_zero_of_lt hm)
    (fun _ hm ↦ overlineTotalDistFreq_add_rec hk hm) n

/-- Explicit formula `\eqref{F1-overpartitions}`:
`\overline{F}_1(n) = 2 * ∑ i ∈ Finset.range ((n + 1) / 2), \overline{p}(n - (2 * i + 1))`. -/
theorem overlineTotalFreq_one_eq_two_mul_sum (n : ℕ) :
    overlineTotalFreq 1 n =
      2 * ∑ i ∈ Finset.range ((n + 1) / 2), Nat.Partition.overpartitionCount (n - (2 * i + 1)) := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [overlineTotalFreq_eq_add, Nat.cast_add, overlineTotalOrdFreq_eq_sum (le_refl 1) n,
    int_overlineTotalDistFreq_eq_sum (le_refl 1) n, Nat.div_one, Nat.cast_sum,
    ← Finset.sum_add_distrib]
  have hterm :
      (∑ j ∈ Finset.Icc 1 n,
          ((Nat.Partition.overpartitionCount (n - j * 1) : ℤ) +
            (-1 : ℤ) ^ (j - 1) * (Nat.Partition.overpartitionCount (n - j * 1) : ℤ))) =
        ∑ j ∈ Finset.Icc 1 n,
          if Odd j then (2 : ℤ) * (Nat.Partition.overpartitionCount (n - j) : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1; rw [mul_one]
    by_cases hodd : Odd j
    · rw [ite_eq_left hodd]; obtain ⟨i, rfl⟩ := hodd
      simp only [Nat.add_sub_cancel, even_two_mul, Even.neg_one_pow]; ring
    · rw [ite_eq_right hodd]
      have hev : Even j := Nat.not_odd_iff_even.mp hodd; obtain ⟨i, rfl⟩ := hev
      have hi : 1 ≤ i := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
      have hodd' : Odd (m + 1 + (m + 1) - 1) := ⟨m, by omega⟩
      rw [hodd'.neg_one_pow]; ring
  rw [hterm, ← Finset.sum_filter, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]; push_cast
  refine Finset.sum_bij (fun j _ ↦ j / 2) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨a, rfl⟩ := hj.2; rw [Finset.mem_range]; omega
  · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
    obtain ⟨a₁, rfl⟩ := hj₁.2; obtain ⟨a₂, rfl⟩ := hj₂.2; omega
  · intro i hi; rw [Finset.mem_range] at hi
    exact ⟨2 * i + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      ⟨i, rfl⟩⟩, by omega⟩
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨a, rfl⟩ := hj.2; rw [show (2 * a + 1) / 2 = a by omega]

private lemma overlineOccur_overlineThrice_step_rel {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    overlineOccurCount m n +
        (if 2 * m ≤ n then 2 * Nat.Partition.overpartitionCount (n - 2 * m) else 0) =
      overlineThriceCount m n + 2 * Nat.Partition.overpartitionCount (n - m) := by
  have h1 := overlineOccurCount_add_rec hm hmn
  rw [overlineThriceCount_eq_overlineOccurCount_sub hm n]
  by_cases h2m : 2 * m ≤ n
  · rw [ite_eq_left h2m]
    have h2 := overlineOccurCount_add_rec hm (by omega : m ≤ n - m)
    rw [Nat.sub_sub, show m + m = 2 * m by omega] at h2; omega
  · rw [ite_eq_right h2m]
    have hsub : n - m < m := by omega
    have hsub2 : n - 2 * m = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [overlineOccurCount_eq_zero_of_lt hsub] at h1
    rw [hsub2, overlineOccurCount_zero_right]; omega

/-- **Second Stanley--Elder--Fine theorem for overpartitions (additive form)**: for all `n : ℕ`,
`\overline{F}_1(n) + \overline{G}_3(n) = \overline{G}_1(n)`. -/
theorem stanleyElderFine_overpartition_one_add (n : ℕ) :
    overlineTotalFreq 1 n + overlineTotalAtLeast 3 n = overlineTotalAtLeast 1 n := by
  rw [← sum_overlineOccurCount_eq_overlineTotalAtLeast_one n,
    ← sum_overlineThriceCount_eq_overlineTotalAtLeast_three n,
    overlineTotalFreq_one_eq_two_mul_sum n]
  have hsum :
      (∑ m ∈ Finset.Icc 1 n, (overlineOccurCount m n +
          if 2 * m ≤ n then 2 * Nat.Partition.overpartitionCount (n - 2 * m) else 0)) =
        ∑ m ∈ Finset.Icc 1 n,
          (overlineThriceCount m n + 2 * Nat.Partition.overpartitionCount (n - m)) :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_Icc] at hm; exact overlineOccur_overlineThrice_step_rel hm.1 hm.2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hsplit :
      (∑ m ∈ Finset.Icc 1 n, 2 * Nat.Partition.overpartitionCount (n - m)) =
        (∑ m ∈ Finset.Icc 1 n,
            if 2 * m ≤ n then 2 * Nat.Partition.overpartitionCount (n - 2 * m) else 0) +
          2 * ∑ i ∈ Finset.range ((n + 1) / 2),
            Nat.Partition.overpartitionCount (n - (2 * i + 1)) := by
    have hpart :
        (∑ m ∈ Finset.Icc 1 n, 2 * Nat.Partition.overpartitionCount (n - m)) =
          (∑ m ∈ (Finset.Icc 1 n).filter Even, 2 * Nat.Partition.overpartitionCount (n - m)) +
            ∑ m ∈ (Finset.Icc 1 n).filter (¬ Even ·),
              2 * Nat.Partition.overpartitionCount (n - m) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) Even]
    rw [hpart]; congr 1
    · rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun m _ ↦ m / 2) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨a, rfl⟩ := hm.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
        obtain ⟨a₁, rfl⟩ := hm₁.2; obtain ⟨a₂, rfl⟩ := hm₂.2; omega
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        exact ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj.2⟩,
          even_two_mul j⟩, by omega⟩
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨a, rfl⟩ := hm.2
        rw [show (a + a) / 2 = a by omega, show 2 * a = a + a by omega]
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ m / 2) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨a, rfl⟩ := Nat.not_even_iff_odd.mp hm.2; rw [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
        obtain ⟨a₁, rfl⟩ := Nat.not_even_iff_odd.mp hm₁.2
        obtain ⟨a₂, rfl⟩ := Nat.not_even_iff_odd.mp hm₂.2; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨2 * i + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Nat.not_even_iff_odd.mpr ⟨i, rfl⟩⟩, by omega⟩
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨a, rfl⟩ := Nat.not_even_iff_odd.mp hm.2
        rw [show (2 * a + 1) / 2 = a by omega]
  rw [hsplit] at hsum; omega

/-- **Second Stanley--Elder--Fine theorem for overpartitions**: for all `n : ℕ`,
`\overline{F}_1(n) = \overline{G}_1(n) - \overline{G}_3(n)`. -/
theorem stanleyElderFine_overpartition_one (n : ℕ) :
    overlineTotalFreq 1 n = overlineTotalAtLeast 1 n - overlineTotalAtLeast 3 n := by
  have h := stanleyElderFine_overpartition_one_add n; omega

/-! ### Concrete Non-Vacuity Witnesses and Exact Evaluations -/

private def witnessPartition11 : Nat.Partition 11 where
  parts := (↑[3, 2, 2, 2, 1, 1] : Multiset ℕ)
  parts_pos := fun {i} hi ↦ by
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hi; omega
  parts_sum := rfl

/-- Concrete witness for the overpartition `3 + 2 + 2 + \overline{2} + 1 + \overline{1}` of `11`
(lines 682-683): part `2` has multiplicity `3`, contributing `1` to `\overline{G}_k(11)` for
`k = 1, 2, 3`. -/
theorem witness_overpartition_eleven :
    ∃ x : Nat.Partition 11 × Finset ℕ, x ∈ Nat.Partition.overpartitions 11 ∧
      x.1.parts.count 2 = 3 ∧
      ordAtLeast x.1 1 = 3 ∧ ordAtLeast x.1 2 = 2 ∧ ordAtLeast x.1 3 = 1 := by
  have hp : witnessPartition11.parts = (↑[3, 2, 2, 2, 1, 1] : Multiset ℕ) := rfl
  have hto : witnessPartition11.parts.toFinset = ({1, 2, 3} : Finset ℕ) := by
    rw [hp]; ext m
    simp only [Multiset.mem_toFinset, Multiset.mem_coe, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hc1 : witnessPartition11.parts.count 1 = 2 := by rw [hp, Multiset.coe_count]; decide
  have hc2 : witnessPartition11.parts.count 2 = 3 := by rw [hp, Multiset.coe_count]; decide
  have hc3 : witnessPartition11.parts.count 3 = 1 := by rw [hp, Multiset.coe_count]; decide
  refine ⟨(witnessPartition11, {1, 2}), ?_, hc2, ?_, ?_, ?_⟩
  · rw [Nat.Partition.mem_overpartitions, Nat.Partition.isOverpartition_iff, hto]
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; omega
  · rw [ordAtLeast_def, hto]
    have hf : ({1, 2, 3} : Finset ℕ).filter (fun m ↦ 1 ≤ witnessPartition11.parts.count m) =
        {1, 2, 3} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl | rfl <;> omega⟩⟩
    rw [hf, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  · rw [ordAtLeast_def, hto]
    have hf : ({1, 2, 3} : Finset ℕ).filter (fun m ↦ 2 ≤ witnessPartition11.parts.count m) =
        {1, 2} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hm⟩ <;> omega
      · rintro (rfl | rfl) <;> exact ⟨by simp, by omega⟩
    rw [hf, Finset.card_pair (by decide)]
  · rw [ordAtLeast_def, hto]
    have hf : ({1, 2, 3} : Finset ℕ).filter (fun m ↦ 3 ≤ witnessPartition11.parts.count m) =
        {2} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hm⟩ <;> omega
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by omega⟩
    rw [hf, Finset.card_singleton]

/-- Exact evaluation of Section 6's second theorem at `n = 3`:
`\overline{F}_1(3) = 10`, `\overline{G}_1(3) = 12`, `\overline{G}_3(3) = 2`. -/
theorem overpartition_one_three_values :
    overlineTotalFreq 1 3 = 10 ∧
      overlineTotalAtLeast 1 3 = 12 ∧
      overlineTotalAtLeast 3 3 = 2 := by
  have hF1 : overlineTotalFreq 1 3 = 10 := by
    rw [overlineTotalFreq_one_eq_two_mul_sum 3]
    have h0 : Nat.Partition.overpartitionCount 0 = 1 := Nat.Partition.overpartitionCount_zero
    have h2 : Nat.Partition.overpartitionCount 2 = 4 := Nat.Partition.overpartitionCount_two
    have hr : Finset.range ((3 + 1) / 2) = {0, 1} := by decide
    rw [hr, Finset.sum_pair (by decide)]; norm_num [h2, h0]
  have hG3 : overlineTotalAtLeast 3 3 = 2 := by
    rw [← sum_overlineThriceCount_eq_overlineTotalAtLeast_three 3]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hT1 : overlineThriceCount 1 3 = 2 := by
      rw [overlineThriceCount_eq_overlineOccurCount_sub (le_refl 1) 3,
        show 3 - 2 * 1 = 1 by omega]
      have hrec := overlineOccurCount_add_rec (le_refl 1) (le_refl 1)
      rw [Nat.sub_self, overlineOccurCount_zero_right, add_zero,
        Nat.Partition.overpartitionCount_zero, mul_one] at hrec
      exact hrec
    have hT2 : overlineThriceCount 2 3 = 0 := overlineThriceCount_eq_zero_of_lt (by omega)
    have hT3 : overlineThriceCount 3 3 = 0 := overlineThriceCount_eq_zero_of_lt (by omega)
    omega
  have hG1 : overlineTotalAtLeast 1 3 = 12 := by
    have hadd := stanleyElderFine_overpartition_one_add 3; omega
  exact ⟨hF1, hG1, hG3⟩

end Papers.arxiv_2102_03486
