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

public import PaperLib.Combinatorics.Enumerative.ColoredPartition

/-!
# Frequency Functions and Recurrence Identities for Colored Partitions

Formalization of Sections 1 and 2 of Hartosh Singh Bal and Gaurav Bhatnagar,
*Stanley--Elder--Fine theorems for colored partitions* (`arXiv:2102.03486`,
submitted 2021-02-05, updated 2021-03-04), together with general step-`k` recurrence
unrolling lemmas.

## Main declarations

- Recurrence unrolling helpers:
  `Papers.arxiv_2102_03486.sum_rec_eq_sum_Icc`,
  `Papers.arxiv_2102_03486.sum_rec_alt_eq_sum_Icc`.
- Ordinary partitions (`Nat.Partition`, Section 1):
  `Papers.arxiv_2102_03486.ordFreq`, `Papers.arxiv_2102_03486.ordTotalFreq`,
  `Papers.arxiv_2102_03486.ordAtLeast`, `Papers.arxiv_2102_03486.ordTotalAtLeast`,
  `Papers.arxiv_2102_03486.ordFreq_sum_mul_eq_weight`,
  `Papers.arxiv_2102_03486.ordTotalFreq_rec`, `Papers.arxiv_2102_03486.ordTotalFreq_eq_sum`,
  `Papers.arxiv_2102_03486.ordTotalAtLeast_eq_sum`,
  `Papers.arxiv_2102_03486.stanleyElderFine_ordinary`,
  `Papers.arxiv_2102_03486.not_stanleyElderFine_ordinary_zero`,
  `Papers.arxiv_2102_03486.examplePartition16`,
  `Papers.arxiv_2102_03486.examplePartition16_freqs`.
- Colored partition generating series and frequencies (`Combinatorics.ColoredPartition`,
  Sections 1--2):
  `Papers.arxiv_2102_03486.coloredPartitionSeries`,
  `Papers.arxiv_2102_03486.coloredPartitionSeries_eq_weightedPartitionSeries`,
  `Papers.arxiv_2102_03486.hasProd_coloredPartitionSeries`,
  `Papers.arxiv_2102_03486.tprod_coloredPartitionSeries`,
  `Papers.arxiv_2102_03486.coloredPartFreq`, `Papers.arxiv_2102_03486.coloredSizeFreq`,
  `Papers.arxiv_2102_03486.coloredSizeFreq_sum_mul_eq_weight`,
  `Papers.arxiv_2102_03486.coloredTotalPartFreq`,
  `Papers.arxiv_2102_03486.coloredTotalFreq`, `Papers.arxiv_2102_03486.succ_mul_choose_pred`,
  `Papers.arxiv_2102_03486.coloredTotalPartFreq_rec`,
  `Papers.arxiv_2102_03486.coloredTotalPartFreq_eq_sum`,
  `Papers.arxiv_2102_03486.coloredTotalFreq_rec`,
  `Papers.arxiv_2102_03486.coloredTotalFreq_eq_mul_sum`.

## Source correspondence

Source file: `main.tex`
(`arXiv:2102.03486`, submitted 2021-02-05, updated 2021-03-04):
- Section 1 (`lines 255-357`): `` (`ordFreq_sum_mul_eq_weight`,
  `examplePartition16`, `examplePartition16_freqs`), `F_k(n) = p(n - k) + F_k(n - k)`
  (`ordTotalFreq_rec`), `` (`ordTotalFreq_eq_sum`), ``
  (`ordTotalAtLeast_eq_sum`), `` (`stanleyElderFine_ordinary`,
  `not_stanleyElderFine_ordinary_zero`), generating product `line 347`
  (`coloredPartitionSeries`, `hasProd_coloredPartitionSeries`, `tprod_coloredPartitionSeries`).
- Section 2 (`lines 359-428`): weight identity `lines 374-377`
  (`coloredSizeFreq_sum_mul_eq_weight`), binomial identity `line 418` (`succ_mul_choose_pred`),
  `` (`coloredTotalFreq_rec`), ``,
  `` (`coloredTotalFreq_eq_mul_sum`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03486

open Combinatorics PowerSeries
open scoped PowerSeries PowerSeries.WithPiTopology

/-- Unrolls an additive step-`k` recurrence `F m = F (m - k) + G (m - k)` (`k ≤ m`) with zero
initial conditions `F m = 0` (`m < k`) into `F n = ∑ j ∈ Finset.Icc 1 (n / k), G (n - j * k)`. -/
theorem sum_rec_eq_sum_Icc {k : ℕ} (hk : 1 ≤ k) (F G : ℕ → ℕ)
    (hzero : ∀ m, m < k → F m = 0)
    (hrec : ∀ m, k ≤ m → F m = F (m - k) + G (m - k)) (n : ℕ) :
    F n = ∑ j ∈ Finset.Icc 1 (n / k), G (n - j * k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n k with hlt | hle
    · simp [hzero n hlt, Nat.div_eq_of_lt hlt]
    · rw [hrec n hle, ih (n - k) (Nat.sub_lt (lt_of_lt_of_le hk hle) hk)]
      have hdiv_pos : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hle)
      have hdiv_sub : (n - k) / k + 1 = n / k := by
        rw [← Nat.add_div_right (n - k) hk, Nat.sub_add_cancel hle]
      have hIcc : Finset.Icc 1 (n / k) = insert 1 (Finset.Icc 2 (n / k)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), one_mul]
      have hshift : (∑ j ∈ Finset.Icc 1 ((n - k) / k), G (n - k - j * k)) =
          ∑ j ∈ Finset.Icc 2 (n / k), G (n - j * k) := by
        refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro _ _ _ _ h; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; rw [Nat.sub_sub, add_mul, one_mul, add_comm]
      rw [hshift, add_comm]

/-- Unrolls an alternating step-`k` recurrence `F m + F (m - k) = G (m - k)` (`k ≤ m`) with zero
initial conditions `F m = 0` (`m < k`) into the signed sum
`(F n : ℤ) = ∑ j ∈ Finset.Icc 1 (n / k), (-1 : ℤ) ^ (j - 1) * (G (n - j * k) : ℤ)`. -/
theorem sum_rec_alt_eq_sum_Icc {k : ℕ} (hk : 1 ≤ k) (F G : ℕ → ℕ)
    (hzero : ∀ m, m < k → F m = 0)
    (hrec : ∀ m, k ≤ m → F m + F (m - k) = G (m - k)) (n : ℕ) :
    (F n : ℤ) = ∑ j ∈ Finset.Icc 1 (n / k), (-1 : ℤ) ^ (j - 1) * (G (n - j * k) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n k with hlt | hle
    · simp [hzero n hlt, Nat.div_eq_of_lt hlt]
    · have hstep : (F n : ℤ) = (G (n - k) : ℤ) - (F (n - k) : ℤ) := by
        have h := congrArg (Nat.cast (R := ℤ)) (hrec n hle)
        push_cast at h; linarith
      rw [hstep, ih (n - k) (Nat.sub_lt (lt_of_lt_of_le hk hle) hk)]
      have hdiv_pos : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hle)
      have hdiv_sub : (n - k) / k + 1 = n / k := by
        rw [← Nat.add_div_right (n - k) hk, Nat.sub_add_cancel hle]
      have hIcc : Finset.Icc 1 (n / k) = insert 1 (Finset.Icc 2 (n / k)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hshift :
          (∑ j ∈ Finset.Icc 1 ((n - k) / k), (-1 : ℤ) ^ (j - 1) * (G (n - k - j * k) : ℤ)) =
            -(∑ j ∈ Finset.Icc 2 (n / k), (-1 : ℤ) ^ (j - 1) * (G (n - j * k) : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro _ _ _ _ h; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [Finset.mem_Icc] at hj
          have hpow : (-1 : ℤ) ^ (j + 1 - 1) = -((-1 : ℤ) ^ (j - 1)) := by
            have hj1 : j + 1 - 1 = (j - 1) + 1 := by omega
            rw [hj1, pow_succ, mul_neg_one]
          rw [hpow, Nat.sub_sub, add_mul, one_mul, add_comm (j * k) k]; ring
      rw [hshift]
      simp [sub_eq_add_neg]

private lemma replicate_le_of_le_count {α : Type*} [DecidableEq α] {s : Multiset α} {x : α}
    {k : ℕ} (hk : k ≤ s.count x) :
    Multiset.replicate k x ≤ s :=
  Multiset.le_iff_count.mpr fun q ↦ by
    by_cases hq : q = x
    · subst hq; simpa using hk
    · simp [Multiset.count_replicate, Ne.symm hq]

private lemma count_map_fst_eq_count_zero {s : Multiset (ℕ × ℕ)} (hs : ∀ p ∈ s, p.2 = 0)
    (m : ℕ) : (s.map Prod.fst).count m = s.count (m, 0) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a.2 = 0 := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp)
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih']
    rcases a with ⟨a1, a2⟩
    dsimp only at ha
    subst ha
    simp [Prod.ext_iff]

/-! ### Section 1: Ordinary Integer Partitions -/

/-- Frequency of part size `k` in an ordinary integer partition `p : Nat.Partition n`. -/
def ordFreq {n : ℕ} (p : Nat.Partition n) (k : ℕ) : ℕ :=
  p.parts.count k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.ordFreq`. -/
theorem ordFreq_def {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    ordFreq p k = p.parts.count k := rfl

/-- Every partition of `0` has zero frequency at every part size `k`. -/
@[simp, grind =] theorem ordFreq_zero (p : Nat.Partition 0) (k : ℕ) :
    ordFreq p k = 0 := by simp [ordFreq_def]

/-- Part size `0` has zero frequency in every ordinary integer partition. -/
@[simp, grind =] theorem ordFreq_zero_right {n : ℕ} (p : Nat.Partition n) :
    ordFreq p 0 = 0 := by simp [ordFreq_def]

/-- If `n < k`, then `k` occurs `0` times in any partition of `n`. -/
theorem ordFreq_eq_zero_of_lt {n k : ℕ} (p : Nat.Partition n) (h : n < k) :
    ordFreq p k = 0 := by
  rw [ordFreq_def, Multiset.count_eq_zero]
  exact fun hmem ↦ absurd (p.le_of_mem_parts hmem) (not_le_of_gt h)

/-- Total frequency `F_k(n)` of part size `k` summed over all ordinary integer partitions of `n`. -/
def ordTotalFreq (k n : ℕ) : ℕ :=
  ∑ p : Nat.Partition n, ordFreq p k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.ordTotalFreq`. -/
theorem ordTotalFreq_def (k n : ℕ) :
    ordTotalFreq k n = ∑ p : Nat.Partition n, ordFreq p k := rfl

/-- Total frequency at `n = 0` vanishes. -/
@[simp, grind =] theorem ordTotalFreq_zero_right (k : ℕ) :
    ordTotalFreq k 0 = 0 := by simp [ordTotalFreq_def]

/-- Total frequency of part size `0` vanishes. -/
@[simp, grind =] theorem ordTotalFreq_zero_left (n : ℕ) :
    ordTotalFreq 0 n = 0 := by simp [ordTotalFreq_def]

/-- If `n < k`, then `ordTotalFreq k n = 0`. -/
theorem ordTotalFreq_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    ordTotalFreq k n = 0 :=
  Finset.sum_eq_zero fun p _ ↦ ordFreq_eq_zero_of_lt p h

/-- Number `g_k(p)` of distinct part sizes appearing at least `k` times in `p : Nat.Partition n`. -/
def ordAtLeast {n : ℕ} (p : Nat.Partition n) (k : ℕ) : ℕ :=
  (p.parts.toFinset.filter fun m ↦ k ≤ p.parts.count m).card

/-- Definitional unfolding of `Papers.arxiv_2102_03486.ordAtLeast`. -/
theorem ordAtLeast_def {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    ordAtLeast p k = (p.parts.toFinset.filter fun m ↦ k ≤ p.parts.count m).card := rfl

/-- At `k = 0`, `ordAtLeast p 0` counts all distinct part sizes of `p`. -/
@[simp, grind =] theorem ordAtLeast_zero_right {n : ℕ} (p : Nat.Partition n) :
    ordAtLeast p 0 = p.parts.toFinset.card := by simp [ordAtLeast_def]

/-- Every partition of `0` has `ordAtLeast p k = 0`. -/
@[simp, grind =] theorem ordAtLeast_zero_n (p : Nat.Partition 0) (k : ℕ) :
    ordAtLeast p k = 0 := by simp [ordAtLeast_def]

/-- If `n < k`, no part size of `p : Nat.Partition n` can appear `k` times. -/
theorem ordAtLeast_eq_zero_of_lt {n k : ℕ} (p : Nat.Partition n) (h : n < k) :
    ordAtLeast p k = 0 := by
  rw [ordAtLeast_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm
  rw [Multiset.mem_toFinset] at hm
  have hle : p.parts.count m ≤ p.parts.card := Multiset.count_le_card m p.parts
  have hcard : p.parts.card ≤ n := p.card_parts_le
  omega

/-- Total count `G_k(n)` of part sizes appearing at least `k` times across all partitions of `n`. -/
def ordTotalAtLeast (k n : ℕ) : ℕ :=
  ∑ p : Nat.Partition n, ordAtLeast p k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.ordTotalAtLeast`. -/
theorem ordTotalAtLeast_def (k n : ℕ) :
    ordTotalAtLeast k n = ∑ p : Nat.Partition n, ordAtLeast p k := rfl

/-- At `n = 0`, `ordTotalAtLeast k 0 = 0`. -/
@[simp, grind =] theorem ordTotalAtLeast_zero_right (k : ℕ) :
    ordTotalAtLeast k 0 = 0 := by simp [ordTotalAtLeast_def]

/-- If `n < k`, then `ordTotalAtLeast k n = 0`. -/
theorem ordTotalAtLeast_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    ordTotalAtLeast k n = 0 :=
  Finset.sum_eq_zero fun p _ ↦ ordAtLeast_eq_zero_of_lt p h

/-- Insertion-erasure recurrence for `ordTotalFreq`: for `1 ≤ k ≤ n`,
`ordTotalFreq k n = Fintype.card (Nat.Partition (n - k)) + ordTotalFreq k (n - k)`. -/
theorem ordTotalFreq_rec {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ordTotalFreq k n = Fintype.card (Nat.Partition (n - k)) + ordTotalFreq k (n - k) := by
  rw [ordTotalFreq_def, ordTotalFreq_def]
  have hpart := (Fintype.sum_subtype_add_sum_subtype
    (fun p : Nat.Partition n ↦ k ∈ p.parts) (fun p ↦ ordFreq p k)).symm
  have hzero : ∑ p : {p : Nat.Partition n // k ∉ p.parts}, ordFreq p.1 k = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [ordFreq_def, Multiset.count_eq_zero.mpr p.2]
  rw [hzero, add_zero] at hpart
  rw [hpart, Fintype.sum_equiv (Nat.Partition.partitionWithPartEquiv hk hkn) _
    (fun q ↦ 1 + ordFreq q k) fun p ↦ ?_]
  · simp [Finset.sum_add_distrib]
  · rw [ordFreq_def, ordFreq_def, Nat.Partition.partitionWithPartEquiv_apply_parts]
    have hcons := congrArg (fun s : Multiset ℕ ↦ s.count k) (Multiset.cons_erase p.2)
    simp only [Multiset.count_cons_self] at hcons
    omega

/-- Explicit sum representation for `ordTotalFreq`: for `1 ≤ k`,
`ordTotalFreq k n = ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (Nat.Partition (n - j * k))`. -/
theorem ordTotalFreq_eq_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ordTotalFreq k n =
      ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (Nat.Partition (n - j * k)) :=
  sum_rec_eq_sum_Icc hk (ordTotalFreq k) (fun m ↦ Fintype.card (Nat.Partition m))
    (fun _ hm ↦ ordTotalFreq_eq_zero_of_lt hm)
    (fun m hm ↦ by rw [ordTotalFreq_rec hk hm, add_comm]) n

private def ordPartitionInsertRepEquiv {n m k : ℕ} (hm : 1 ≤ m) (hmk : m * k ≤ n) :
    {p : Nat.Partition n // k ≤ p.parts.count m} ≃ Nat.Partition (n - m * k) where
  toFun p :=
    { parts := p.1.parts - Multiset.replicate k m
      parts_pos := fun hx ↦ p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
      parts_sum := by
        have hle : Multiset.replicate k m ≤ p.1.parts := replicate_le_of_le_count p.2
        have hsum := congrArg Multiset.sum (Multiset.add_sub_cancel hle)
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
          p.1.parts_sum, mul_comm k m] at hsum
        omega }
  invFun q :=
    ⟨{ parts := Multiset.replicate k m + q.parts
       parts_pos := fun hx ↦ (Multiset.mem_add.mp hx).elim
         (fun h ↦ by rw [(Multiset.mem_replicate.mp h).2]; exact hm) q.parts_pos
       parts_sum := by
         simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum]
         rw [mul_comm, Nat.add_sub_of_le hmk] },
     by simp⟩
  left_inv p := by
    ext1; ext1; dsimp only; rw [Multiset.add_comm]
    exact Multiset.add_sub_cancel (replicate_le_of_le_count p.2)
  right_inv q := by
    ext1; dsimp only
    exact add_tsub_cancel_left (Multiset.replicate k m) q.parts

private lemma ordAtLeast_eq_sum_Icc {n : ℕ} (p : Nat.Partition n) {k : ℕ} (hk : 1 ≤ k) :
    ordAtLeast p k =
      ∑ m ∈ Finset.Icc 1 (n / k), if k ≤ p.parts.count m then 1 else 0 := by
  rw [ordAtLeast_def, ← Finset.card_filter]
  refine Finset.card_bij (fun m _ ↦ m) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro m hm
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.parts_pos hm.1, ?_⟩, hm.2⟩
    refine (Nat.le_div_iff_mul_le hk).mpr ?_
    have hle : Multiset.replicate (p.parts.count m) m ≤ p.parts := replicate_le_of_le_count le_rfl
    have hsum := congrArg Multiset.sum (Multiset.add_sub_cancel hle)
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
    have hmul : p.parts.count m * m ≤ n := by omega
    calc m * k = k * m := mul_comm m k
      _ ≤ p.parts.count m * m := Nat.mul_le_mul_right m hm.2
      _ ≤ n := hmul
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have hpos : 0 < p.parts.count m := lt_of_lt_of_le hk hm.2
    exact ⟨m, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hpos), hm.2⟩,
      rfl⟩

/-- Explicit sum representation for `ordTotalAtLeast`: for `1 ≤ k`,
`ordTotalAtLeast k n = ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (Nat.Partition (n - j * k))`. -/
theorem ordTotalAtLeast_eq_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ordTotalAtLeast k n =
      ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (Nat.Partition (n - j * k)) := by
  rw [ordTotalAtLeast_def]
  simp_rw [ordAtLeast_eq_sum_Icc _ hk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [← Finset.card_filter, ← Fintype.card_subtype]
  exact Fintype.card_congr (ordPartitionInsertRepEquiv hm.1 ((Nat.le_div_iff_mul_le hk).mp hm.2))

/-- Weight identity (``): for every integer partition `p : Nat.Partition n`,
`∑ k ∈ Finset.Icc 1 n, k * ordFreq p k = n`. -/
theorem ordFreq_sum_mul_eq_weight {n : ℕ} (p : Nat.Partition n) :
    ∑ k ∈ Finset.Icc 1 n, k * ordFreq p k = n := by
  calc ∑ k ∈ Finset.Icc 1 n, k * ordFreq p k
      = ∑ k ∈ Finset.Icc 1 n, p.parts.count k * k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [ordFreq_def, mul_comm]
    _ = ∑ k ∈ p.parts.toFinset, p.parts.count k * k := by
        refine (Finset.sum_subset (fun k hk ↦ ?_) fun k _ hk ↦ ?_).symm
        · have hk' := Multiset.mem_toFinset.mp hk
          exact Finset.mem_Icc.mpr ⟨p.parts_pos hk', p.le_of_mem_parts hk'⟩
        · rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hk), zero_mul]
    _ = p.parts.sum := by
        simp_rw [← smul_eq_mul]; exact (Finset.sum_multiset_count p.parts).symm
    _ = n := p.parts_sum

/-- Example partition `4 + 3 + 3 + 2 + 1 + 1 + 1 + 1` of `16` (`lines 282-283`). -/
def examplePartition16 : Nat.Partition 16 where
  parts := {4, 3, 3, 2, 1, 1, 1, 1}
  parts_pos := by decide
  parts_sum := by decide

/-- Frequency check for `4 + 3 + 3 + 2 + 1 + 1 + 1 + 1` (`lines 282-283`):
`f_1 = 4, f_2 = 1, f_3 = 2, f_4 = 1`, and weight sum identity equals `16`. -/
theorem examplePartition16_freqs :
    ordFreq examplePartition16 1 = 4 ∧ ordFreq examplePartition16 2 = 1 ∧
      ordFreq examplePartition16 3 = 2 ∧ ordFreq examplePartition16 4 = 1 ∧
      ∑ k ∈ Finset.Icc 1 16, k * ordFreq examplePartition16 k = 16 :=
  ⟨by decide, by decide, by decide, by decide, ordFreq_sum_mul_eq_weight examplePartition16⟩

/-- **Stanley--Elder--Fine theorem for ordinary integer partitions**: for all `1 ≤ k` and `n`,
the total frequency `ordTotalFreq k n` equals `ordTotalAtLeast k n`. -/
theorem stanleyElderFine_ordinary {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ordTotalFreq k n = ordTotalAtLeast k n := by
  rw [ordTotalFreq_eq_sum hk n, ordTotalAtLeast_eq_sum hk n]

/-- Sharpness witness for `1 ≤ k` in `stanleyElderFine_ordinary`: at `k = 0` and `n = 1`,
`ordTotalFreq 0 1 = 0` whereas `ordTotalAtLeast 0 1 ≥ 1`. -/
theorem not_stanleyElderFine_ordinary_zero :
    ordTotalFreq 0 1 ≠ ordTotalAtLeast 0 1 := by
  have hfreq : ordTotalFreq 0 1 = 0 := ordTotalFreq_zero_left 1
  have hterm : 1 ≤ ordAtLeast (Nat.Partition.indiscrete 1) 0 := by
    rw [ordAtLeast_zero_right, Finset.one_le_card, Multiset.toFinset_nonempty]
    intro hemp
    have hsum := (Nat.Partition.indiscrete 1).parts_sum
    rw [hemp, Multiset.sum_zero] at hsum; omega
  have hle : ordAtLeast (Nat.Partition.indiscrete 1) 0 ≤ ordTotalAtLeast 0 1 :=
    Finset.single_le_sum (f := fun p : Nat.Partition 1 ↦ ordAtLeast p 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Nat.Partition.indiscrete 1))
  omega

/-- Formal generating series $\sum_{n = 0}^\infty h(n) X^n \in R\llbracket X \rrbracket$ of
`α`-colored partitions (`main.tex` line 347). -/
noncomputable def coloredPartitionSeries (R : Type*) [Semiring R] (α : ℕ → ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (weightedPartitionCount α n : R)

/-- Definitional unfolding of `Papers.arxiv_2102_03486.coloredPartitionSeries`. -/
theorem coloredPartitionSeries_def (R : Type*) [Semiring R] (α : ℕ → ℕ) :
    coloredPartitionSeries R α = PowerSeries.mk fun n ↦ (weightedPartitionCount α n : R) := rfl

/-- The `n`-th coefficient of `coloredPartitionSeries R α` is `weightedPartitionCount α n`. -/
@[simp, grind =] theorem coeff_coloredPartitionSeries (R : Type*) [Semiring R]
    (α : ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (coloredPartitionSeries R α) = (weightedPartitionCount α n : R) :=
  PowerSeries.coeff_mk n _

/-- Identification of `coloredPartitionSeries R α` with `PowerSeries.weightedPartitionSeries R α`.
-/
theorem coloredPartitionSeries_eq_weightedPartitionSeries (R : Type*) [Semiring R]
    (α : ℕ → ℕ) :
    coloredPartitionSeries R α = PowerSeries.weightedPartitionSeries R α := rfl

/-- Euler product formula $\prod_{k = 1}^\infty (1 - X^k)^{-b_k}$ for `coloredPartitionSeries`
(`main.tex` line 347) in `PowerSeries.WithPiTopology` (`HasProd` form). -/
theorem hasProd_coloredPartitionSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    (α : ℕ → ℕ) :
    HasProd
      (fun m : ℕ ↦
        (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) : R⟦X⟧))
      (coloredPartitionSeries R α) := by
  rw [coloredPartitionSeries_eq_weightedPartitionSeries]
  exact PowerSeries.hasProd_weightedPartitionSeries (R := R) α

/-- Euler product formula $\prod_{k = 1}^\infty (1 - X^k)^{-b_k}$ for `coloredPartitionSeries`
(`main.tex` line 347) over any Hausdorff topological commutative ring `R` (`tprod` form). -/
theorem tprod_coloredPartitionSeries {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (α : ℕ → ℕ) :
    coloredPartitionSeries R α =
      ∏' m : ℕ,
        (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) : R⟦X⟧) :=
  (hasProd_coloredPartitionSeries (R := R) α).tprod_eq.symm

/-! ### Section 2: Colored Partition Frequencies -/

/-- Frequency of a single colored part `(k, c)` in a colored partition
`Λ : ColoredPartition α n`. -/
def coloredPartFreq {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (k c : ℕ) : ℕ :=
  Λ.parts.count (k, c)

/-- Definitional unfolding of `Papers.arxiv_2102_03486.coloredPartFreq`. -/
theorem coloredPartFreq_def {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (k c : ℕ) :
    coloredPartFreq Λ k c = Λ.parts.count (k, c) := rfl

/-- Every colored partition of `0` has zero frequency at every `(k, c)`. -/
@[simp, grind =] theorem coloredPartFreq_zero_n {α : ℕ → ℕ} (Λ : ColoredPartition α 0)
    (k c : ℕ) : coloredPartFreq Λ k c = 0 := by
  rw [coloredPartFreq_def, ColoredPartition.eq_empty Λ, ColoredPartition.empty_parts,
    Multiset.count_zero]

/-- Part size `0` has zero frequency in every colored partition. -/
@[simp, grind =] theorem coloredPartFreq_zero_k {α : ℕ → ℕ} {n : ℕ}
    (Λ : ColoredPartition α n) (c : ℕ) : coloredPartFreq Λ 0 c = 0 := by
  rw [coloredPartFreq_def, Multiset.count_eq_zero]
  exact fun hmem ↦ absurd (Λ.parts_pos hmem) (Nat.lt_irrefl 0)

/-- Colors `c ≥ α k` do not occur in `Λ : ColoredPartition α n`. -/
theorem coloredPartFreq_eq_zero_of_ge {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n)
    {k c : ℕ} (hc : α k ≤ c) : coloredPartFreq Λ k c = 0 := by
  rw [coloredPartFreq_def, Multiset.count_eq_zero]
  intro hmem
  have hlt : c < α k := Λ.parts_color hmem
  omega

/-- If `n < k`, then `(k, c)` occurs `0` times in `Λ : ColoredPartition α n`. -/
theorem coloredPartFreq_eq_zero_of_lt {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n)
    {k c : ℕ} (h : n < k) : coloredPartFreq Λ k c = 0 := by
  rw [coloredPartFreq_def, Multiset.count_eq_zero]
  intro hmem
  have hle : k ≤ n := Λ.le_of_mem_parts hmem
  omega

/-- Total frequency `f_k(Λ)` of part size `k` across all colors `c < α k` in `Λ`. -/
def coloredSizeFreq {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (k : ℕ) : ℕ :=
  ∑ c ∈ Finset.range (α k), Λ.parts.count (k, c)

/-- Definitional unfolding of `Papers.arxiv_2102_03486.coloredSizeFreq`. -/
theorem coloredSizeFreq_def {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (k : ℕ) :
    coloredSizeFreq Λ k = ∑ c ∈ Finset.range (α k), Λ.parts.count (k, c) := rfl

/-- Sum-of-part-frequencies form of `coloredSizeFreq`. -/
theorem coloredSizeFreq_eq_sum_coloredPartFreq {α : ℕ → ℕ} {n : ℕ}
    (Λ : ColoredPartition α n) (k : ℕ) :
    coloredSizeFreq Λ k = ∑ c ∈ Finset.range (α k), coloredPartFreq Λ k c := rfl

private lemma card_filter_fst_eq_sum_count {s : Multiset (ℕ × ℕ)} {α : ℕ → ℕ}
    (hs : ∀ p ∈ s, p.2 < α p.1) (k : ℕ) :
    (s.filter fun p ↦ p.1 = k).card = ∑ c ∈ Finset.range (α k), s.count (k, c) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a.2 < α a.1 := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp)
    rw [Multiset.filter_cons]
    by_cases hak : a.1 = k
    · simp only [hak, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, ih']
      rcases a with ⟨k', c'⟩
      dsimp only at hak ha
      subst hak
      have hc : c' ∈ Finset.range (α k') := Finset.mem_range.mpr ha
      rw [← Finset.add_sum_erase (Finset.range (α k'))
        (fun c ↦ (Multiset.cons (k', c') s).count (k', c)) hc,
        ← Finset.add_sum_erase (Finset.range (α k')) (fun c ↦ s.count (k', c)) hc]
      simp only [Multiset.count_cons_self]
      have hrest : ∑ c ∈ (Finset.range (α k')).erase c',
          (Multiset.cons (k', c') s).count (k', c) =
          ∑ c ∈ (Finset.range (α k')).erase c', s.count (k', c) := by
        refine Finset.sum_congr rfl fun c hc' ↦ ?_
        have hne : (k', c') ≠ (k', c) := fun heq ↦
          (Finset.mem_erase.mp hc').1 (Prod.mk.inj heq).2.symm
        rw [Multiset.count_cons_of_ne hne.symm]
      rw [hrest]; omega
    · simp only [hak, ↓reduceIte, zero_add]
      rw [ih']
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hne : (k, c) ≠ a := fun heq ↦ hak (congrArg Prod.fst heq).symm
      rw [Multiset.count_cons_of_ne hne]

/-- Filtered-multiset characterization of `coloredSizeFreq`: counts all pairs in `Λ.parts` with
first coordinate `k`. -/
theorem coloredSizeFreq_eq_card_filter {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (k : ℕ) :
    coloredSizeFreq Λ k = (Λ.parts.filter fun p ↦ p.1 = k).card := by
  rw [coloredSizeFreq_def]
  exact (card_filter_fst_eq_sum_count (fun p hp ↦ Λ.parts_color hp) k).symm

/-- Weight identity for colored partitions: for every `Λ : ColoredPartition α n`,
`∑ k ∈ Finset.Icc 1 n, k * coloredSizeFreq Λ k = n`. -/
theorem coloredSizeFreq_sum_mul_eq_weight {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) :
    ∑ k ∈ Finset.Icc 1 n, k * coloredSizeFreq Λ k = n := by
  have hcnt : ∀ k, coloredSizeFreq Λ k = (Λ.parts.map Prod.fst).count k := fun k ↦ by
    rw [coloredSizeFreq_eq_card_filter, Multiset.count_map]
    congr 1; exact Multiset.filter_congr fun _ _ ↦ eq_comm
  calc ∑ k ∈ Finset.Icc 1 n, k * coloredSizeFreq Λ k
      = ∑ k ∈ Finset.Icc 1 n, (Λ.parts.map Prod.fst).count k * k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hcnt, mul_comm]
    _ = ∑ k ∈ (Λ.parts.map Prod.fst).toFinset, (Λ.parts.map Prod.fst).count k * k := by
        refine (Finset.sum_subset (fun k hk ↦ ?_) fun k _ hk ↦ ?_).symm
        · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hk)
          exact Finset.mem_Icc.mpr ⟨Λ.parts_pos hp, Λ.le_of_mem_parts hp⟩
        · rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hk), zero_mul]
    _ = (Λ.parts.map Prod.fst).sum := by
        simp_rw [← smul_eq_mul]; exact (Finset.sum_multiset_count (Λ.parts.map Prod.fst)).symm
    _ = n := Λ.parts_sum

/-- Every colored partition of `0` has `coloredSizeFreq Λ k = 0`. -/
@[simp, grind =] theorem coloredSizeFreq_zero_n {α : ℕ → ℕ} (Λ : ColoredPartition α 0)
    (k : ℕ) : coloredSizeFreq Λ k = 0 := by
  rw [coloredSizeFreq_def, ColoredPartition.eq_empty Λ, ColoredPartition.empty_parts]; simp

/-- Part size `0` has `coloredSizeFreq Λ 0 = 0`. -/
@[simp, grind =] theorem coloredSizeFreq_zero_k {α : ℕ → ℕ} {n : ℕ}
    (Λ : ColoredPartition α n) : coloredSizeFreq Λ 0 = 0 := by
  rw [coloredSizeFreq_def]
  exact Finset.sum_eq_zero fun c _ ↦ by simpa [coloredPartFreq_def] using coloredPartFreq_zero_k Λ c

/-- If `n < k`, then `coloredSizeFreq Λ k = 0`. -/
theorem coloredSizeFreq_eq_zero_of_lt {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n)
    {k : ℕ} (h : n < k) : coloredSizeFreq Λ k = 0 := by
  rw [coloredSizeFreq_def]
  exact Finset.sum_eq_zero fun c _ ↦ by
    simpa [coloredPartFreq_def] using coloredPartFreq_eq_zero_of_lt Λ h

/-- Congruence of `coloredSizeFreq`: colored partitions with identical `.parts` multisets have the
same size-`k` frequency regardless of the ambient color bounds `α, β`. -/
theorem coloredSizeFreq_congr {α β : ℕ → ℕ} {n₁ n₂ : ℕ}
    {Λ₁ : ColoredPartition α n₁} {Λ₂ : ColoredPartition β n₂}
    (h : Λ₁.parts = Λ₂.parts) (k : ℕ) :
    coloredSizeFreq Λ₁ k = coloredSizeFreq Λ₂ k := by
  rw [coloredSizeFreq_eq_card_filter, coloredSizeFreq_eq_card_filter, h]

/-- Bridge between `coloredSizeFreq` for `α = fun _ ↦ 1` and `ordFreq` along
`coloredPartitionConstOneEquiv`. -/
theorem coloredSizeFreq_constOneEquiv {n : ℕ} (Λ : ColoredPartition (fun _ ↦ 1) n) (k : ℕ) :
    coloredSizeFreq Λ k = ordFreq (coloredPartitionConstOneEquiv n Λ) k := by
  rw [coloredSizeFreq_def, Finset.range_one, Finset.sum_singleton, ordFreq_def,
    coloredPartitionConstOneEquiv_apply_parts]
  exact (count_map_fst_eq_count_zero (fun p hp ↦ Nat.lt_one_iff.mp (Λ.parts_color hp)) k).symm

/-- Total frequency of colored part `(k, c)` summed over all `Λ : ColoredPartition α n`. -/
noncomputable def coloredTotalPartFreq (α : ℕ → ℕ) (k c n : ℕ) : ℕ :=
  ∑ Λ : ColoredPartition α n, coloredPartFreq Λ k c

/-- Definitional unfolding of `Papers.arxiv_2102_03486.coloredTotalPartFreq`. -/
theorem coloredTotalPartFreq_def (α : ℕ → ℕ) (k c n : ℕ) :
    coloredTotalPartFreq α k c n = ∑ Λ : ColoredPartition α n, coloredPartFreq Λ k c := rfl

/-- At `n = 0`, `coloredTotalPartFreq α k c 0 = 0`. -/
@[simp, grind =] theorem coloredTotalPartFreq_zero_right (α : ℕ → ℕ) (k c : ℕ) :
    coloredTotalPartFreq α k c 0 = 0 := by simp [coloredTotalPartFreq_def]

/-- At `k = 0`, `coloredTotalPartFreq α 0 c n = 0`. -/
@[simp, grind =] theorem coloredTotalPartFreq_zero_left (α : ℕ → ℕ) (c n : ℕ) :
    coloredTotalPartFreq α 0 c n = 0 := by simp [coloredTotalPartFreq_def]

/-- If `n < k`, then `coloredTotalPartFreq α k c n = 0`. -/
theorem coloredTotalPartFreq_eq_zero_of_lt {α : ℕ → ℕ} {k c n : ℕ} (h : n < k) :
    coloredTotalPartFreq α k c n = 0 :=
  Finset.sum_eq_zero fun Λ _ ↦ coloredPartFreq_eq_zero_of_lt Λ h

/-- If `α k ≤ c`, then `coloredTotalPartFreq α k c n = 0`. -/
theorem coloredTotalPartFreq_eq_zero_of_ge {α : ℕ → ℕ} {k c : ℕ} (hc : α k ≤ c) (n : ℕ) :
    coloredTotalPartFreq α k c n = 0 :=
  Finset.sum_eq_zero fun Λ _ ↦ coloredPartFreq_eq_zero_of_ge Λ hc

private def coloredInsertOneEquiv (α : ℕ → ℕ) {n k c : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc : c < α k) :
    {Λ : ColoredPartition α n // (k, c) ∈ Λ.parts} ≃ ColoredPartition α (n - k) where
  toFun Λ := Λ.1.erasePart k c Λ.2
  invFun Λ' := ⟨(Λ'.insertPart k c hk hc).cast (Nat.sub_add_cancel hkn), by simp⟩
  left_inv Λ := by ext1; ext1; simp [Multiset.cons_erase Λ.2]
  right_inv _ := by ext1; simp [Multiset.erase_cons_head]

/-- Recurrence for `coloredTotalPartFreq`: for `1 ≤ k ≤ n` and `c < α k`,
`coloredTotalPartFreq α k c n = coloredTotalPartFreq α k c (n - k) +`
`weightedPartitionCount α (n - k)`. -/
theorem coloredTotalPartFreq_rec (α : ℕ → ℕ) {k c n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc : c < α k) :
    coloredTotalPartFreq α k c n =
      coloredTotalPartFreq α k c (n - k) + weightedPartitionCount α (n - k) := by
  rw [coloredTotalPartFreq_def, coloredTotalPartFreq_def]
  have hpart := (Fintype.sum_subtype_add_sum_subtype
    (fun Λ : ColoredPartition α n ↦ (k, c) ∈ Λ.parts)
    (fun Λ ↦ coloredPartFreq Λ k c)).symm
  have hzero : ∑ Λ : {Λ : ColoredPartition α n // (k, c) ∉ Λ.parts},
      coloredPartFreq Λ.1 k c = 0 :=
    Finset.sum_eq_zero fun Λ _ ↦ by
      rw [coloredPartFreq_def, Multiset.count_eq_zero.mpr Λ.2]
  rw [hzero, add_zero] at hpart
  rw [hpart, Fintype.sum_equiv (coloredInsertOneEquiv α hk hkn hc) _
    (fun Λ' ↦ coloredPartFreq Λ' k c + 1) fun Λ ↦ ?_]
  · simp [Finset.sum_add_distrib, card_coloredPartition]
  · rw [coloredPartFreq_def, coloredPartFreq_def]
    change Λ.1.parts.count (k, c) = (Λ.1.erasePart k c Λ.2).parts.count (k, c) + 1
    rw [ColoredPartition.erasePart_parts]
    have hcons := congrArg (fun s : Multiset (ℕ × ℕ) ↦ s.count (k, c)) (Multiset.cons_erase Λ.2)
    simp only [Multiset.count_cons_self] at hcons
    omega

/-- Explicit sum formula for `coloredTotalPartFreq`: for `1 ≤ k` and `c < α k`,
`coloredTotalPartFreq α k c n = ∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount α (n - j * k)`.
-/
theorem coloredTotalPartFreq_eq_sum (α : ℕ → ℕ) {k c : ℕ} (hk : 1 ≤ k) (hc : c < α k)
    (n : ℕ) :
    coloredTotalPartFreq α k c n =
      ∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount α (n - j * k) :=
  sum_rec_eq_sum_Icc hk (coloredTotalPartFreq α k c) (weightedPartitionCount α)
    (fun _ hm ↦ coloredTotalPartFreq_eq_zero_of_lt hm)
    (fun _ hm ↦ coloredTotalPartFreq_rec α hk hm hc) n

/-- Total frequency `F_k(n)` of part size `k` across all colors, summed over all `α`-colored
partitions of `n`. -/
noncomputable def coloredTotalFreq (α : ℕ → ℕ) (k n : ℕ) : ℕ :=
  ∑ Λ : ColoredPartition α n, coloredSizeFreq Λ k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.coloredTotalFreq`. -/
theorem coloredTotalFreq_def (α : ℕ → ℕ) (k n : ℕ) :
    coloredTotalFreq α k n = ∑ Λ : ColoredPartition α n, coloredSizeFreq Λ k := rfl

/-- Decomposition of `coloredTotalFreq` as the sum of `coloredTotalPartFreq` over all colors
`c < α k`. -/
theorem coloredTotalFreq_eq_sum_coloredTotalPartFreq (α : ℕ → ℕ) (k n : ℕ) :
    coloredTotalFreq α k n = ∑ c ∈ Finset.range (α k), coloredTotalPartFreq α k c n :=
  Finset.sum_comm

/-- At `n = 0`, `coloredTotalFreq α k 0 = 0`. -/
@[simp, grind =] theorem coloredTotalFreq_zero_right (α : ℕ → ℕ) (k : ℕ) :
    coloredTotalFreq α k 0 = 0 := by simp [coloredTotalFreq_def]

/-- At `k = 0`, `coloredTotalFreq α 0 n = 0`. -/
@[simp, grind =] theorem coloredTotalFreq_zero_left (α : ℕ → ℕ) (n : ℕ) :
    coloredTotalFreq α 0 n = 0 := by simp [coloredTotalFreq_def]

/-- If `n < k`, then `coloredTotalFreq α k n = 0`. -/
theorem coloredTotalFreq_eq_zero_of_lt {α : ℕ → ℕ} {k n : ℕ} (h : n < k) :
    coloredTotalFreq α k n = 0 :=
  Finset.sum_eq_zero fun Λ _ ↦ coloredSizeFreq_eq_zero_of_lt Λ h

private def coloredPartitionCongr {α β : ℕ → ℕ} {n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → α m = β m) :
    ColoredPartition α n ≃ ColoredPartition β n where
  toFun Λ :=
    { parts := Λ.parts, parts_pos := Λ.parts_pos, parts_sum := Λ.parts_sum
      parts_color := fun hp ↦ by
        rw [← h _ (Λ.parts_pos hp) (Λ.le_of_mem_parts hp)]; exact Λ.parts_color hp }
  invFun Λ :=
    { parts := Λ.parts, parts_pos := Λ.parts_pos, parts_sum := Λ.parts_sum
      parts_color := fun hp ↦ by
        rw [h _ (Λ.parts_pos hp) (Λ.le_of_mem_parts hp)]; exact Λ.parts_color hp }
  left_inv _ := by ext1; rfl
  right_inv _ := by ext1; rfl

/-- Congruence of `coloredTotalFreq`: depends only on `α m` for `1 ≤ m ≤ n`. -/
theorem coloredTotalFreq_congr {α β : ℕ → ℕ} {k n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → α m = β m) :
    coloredTotalFreq α k n = coloredTotalFreq β k n :=
  Fintype.sum_equiv (coloredPartitionCongr h) _ _ fun Λ ↦
    coloredSizeFreq_congr (Λ₁ := Λ) (Λ₂ := coloredPartitionCongr h Λ) rfl k

/-- Bridge to ordinary partitions: at `α = fun _ ↦ 1`, `coloredTotalFreq` equals
`ordTotalFreq`. -/
theorem coloredTotalFreq_const_one (k n : ℕ) :
    coloredTotalFreq (fun _ ↦ 1) k n = ordTotalFreq k n :=
  Fintype.sum_equiv (coloredPartitionConstOneEquiv n) _ _ fun Λ ↦
    coloredSizeFreq_constOneEquiv Λ k

/-- Elementary binomial identity for `1 ≤ k`:
`(n + 1) * (n + k).choose (k - 1)` equals
`k * (n + k - 1).choose (k - 1) + n * (n + k - 1).choose (k - 1)`. -/
theorem succ_mul_choose_pred (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (n + 1) * (n + k).choose (k - 1) =
      k * (n + k - 1).choose (k - 1) + n * (n + k - 1).choose (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have h1 := Nat.choose_mul_succ_eq (n + m) m
  rw [show n + m + 1 - m = n + 1 by omega] at h1
  rw [show n + (m + 1) - 1 = n + m by omega, ← add_assoc n m 1]
  calc (n + 1) * (n + m + 1).choose m
      = (n + m + 1).choose m * (n + 1) := mul_comm _ _
    _ = (n + m).choose m * (n + m + 1) := h1.symm
    _ = (m + 1) * (n + m).choose m + n * (n + m).choose m := by ring

/-- Key recurrence for colored partition frequencies: for `1 ≤ k ≤ n`,
`coloredTotalFreq α k n = coloredTotalFreq α k (n - k) + α k * weightedPartitionCount α (n - k)`.
-/
theorem coloredTotalFreq_rec (α : ℕ → ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    coloredTotalFreq α k n =
      coloredTotalFreq α k (n - k) + α k * weightedPartitionCount α (n - k) := by
  rw [coloredTotalFreq_eq_sum_coloredTotalPartFreq, coloredTotalFreq_eq_sum_coloredTotalPartFreq]
  calc ∑ c ∈ Finset.range (α k), coloredTotalPartFreq α k c n
      = ∑ c ∈ Finset.range (α k),
          (coloredTotalPartFreq α k c (n - k) + weightedPartitionCount α (n - k)) :=
        Finset.sum_congr rfl fun c hc ↦ coloredTotalPartFreq_rec α hk hkn (Finset.mem_range.mp hc)
    _ = (∑ c ∈ Finset.range (α k), coloredTotalPartFreq α k c (n - k)) +
          α k * weightedPartitionCount α (n - k) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- General sum formula for colored partition frequencies: for `1 ≤ k`,
`coloredTotalFreq α k n = α k * ∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount α (n - j * k)`.
-/
theorem coloredTotalFreq_eq_mul_sum (α : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    coloredTotalFreq α k n =
      α k * ∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount α (n - j * k) := by
  rw [sum_rec_eq_sum_Icc hk (coloredTotalFreq α k) (fun m ↦ α k * weightedPartitionCount α m)
    (fun _ hm ↦ coloredTotalFreq_eq_zero_of_lt hm)
    (fun m hm ↦ coloredTotalFreq_rec α hk hm) n, ← Finset.mul_sum]

end Papers.arxiv_2102_03486
