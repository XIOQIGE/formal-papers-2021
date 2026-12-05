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

public import Papers.arxiv_2102_03486.ColoredAtLeast

/-!
# `(k + b)`-Colored Partitions

Formalization of the `(k + b)`-colored partition remark (`main.tex`, lines 673-675) in Section 6 of
Hartosh Singh Bal and Gaurav Bhatnagar, *Stanley--Elder--Fine theorems for colored partitions*
(`arXiv:2102.03486`, revised 2021-03-04):
- Component frequencies and at-least-`k` counts `shiftColorId*` (`0 ≤ c < m`) and `shiftColorConst*`
  (`m ≤ c < m + b`) for `(· + b)`-colored partitions `ColoredPartition (fun m ↦ m + b) n`.
- Mix-and-match Stanley--Elder--Fine identities combining the Section 5 identity on the `m`-colored
  component with the Section 3 identity on the `b`-colored component.

## Main declarations

- Component counts and frequencies:
  `Papers.arxiv_2102_03486.shiftColorIdSizeFreq`,
  `Papers.arxiv_2102_03486.shiftColorConstSizeFreq`,
  `Papers.arxiv_2102_03486.shiftColorIdTotalFreq`,
  `Papers.arxiv_2102_03486.shiftColorConstTotalFreq`,
  `Papers.arxiv_2102_03486.shiftColorIdAtLeast`,
  `Papers.arxiv_2102_03486.shiftColorConstAtLeast`,
  `Papers.arxiv_2102_03486.shiftColorIdTotalAtLeast`,
  `Papers.arxiv_2102_03486.shiftColorConstTotalAtLeast`.
- Component decompositions and Stanley--Elder--Fine identities:
  `Papers.arxiv_2102_03486.coloredTotalFreq_add_const_eq_split`,
  `Papers.arxiv_2102_03486.coloredTotalAtLeast_add_const_eq_split`,
  `Papers.arxiv_2102_03486.shiftColorIdTotalFreq_eq_mul_sub`,
  `Papers.arxiv_2102_03486.shiftColorConstTotalFreq_eq_atLeast`,
  `Papers.arxiv_2102_03486.coloredTotalFreq_add_const_eq_mix`,
  `Papers.arxiv_2102_03486.coloredTotalAtLeast_add_const_sub_rec`,
  `Papers.arxiv_2102_03486.coloredTotalFreq_add_const_eq_mul_sub`,
  `Papers.arxiv_2102_03486.shiftColor_one_one_two_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.03486`, revised 2021-03-04):
- Section 6 (``, Remark on `(k + b)`-colored partitions, lines 673-675):
  `shiftColorIdTotalFreq_eq_mul_sub`, `shiftColorConstTotalFreq_eq_atLeast`,
  `coloredTotalFreq_add_const_eq_mix`, `coloredTotalFreq_add_const_eq_mul_sub`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03486

open Combinatorics

private lemma replicate_le_of_le_count {α : Type*} [DecidableEq α] {s : Multiset α} {x : α}
    {k : ℕ} (hk : k ≤ s.count x) :
    Multiset.replicate k x ≤ s :=
  Multiset.le_iff_count.mpr fun q ↦ by
    by_cases hq : q = x
    · subst hq; simpa using hk
    · simp [Multiset.count_replicate, Ne.symm hq]

/-! ### Remark on `(k + b)`-Colored Partitions -/

/-- Frequency of part size `k` in the first `k` colors (`0 ≤ c < k`) inside a
`(· + b)`-colored partition `Λ : ColoredPartition (fun m ↦ m + b) n`. -/
def shiftColorIdSizeFreq (b : ℕ) {n : ℕ} (Λ : ColoredPartition (fun m ↦ m + b) n)
    (k : ℕ) : ℕ :=
  ∑ c ∈ Finset.range k, Λ.parts.count (k, c)

/-- Definitional unfolding of `shiftColorIdSizeFreq`. -/
theorem shiftColorIdSizeFreq_def (b : ℕ) {n : ℕ} (Λ : ColoredPartition (fun m ↦ m + b) n)
    (k : ℕ) :
    shiftColorIdSizeFreq b Λ k = ∑ c ∈ Finset.range k, Λ.parts.count (k, c) := rfl

/-- Frequency of part size `k` in the constant `b` extra colors (`k ≤ c < k + b`) inside a
`(· + b)`-colored partition `Λ : ColoredPartition (fun m ↦ m + b) n`. -/
def shiftColorConstSizeFreq (b : ℕ) {n : ℕ} (Λ : ColoredPartition (fun m ↦ m + b) n)
    (k : ℕ) : ℕ :=
  ∑ c ∈ Finset.Ico k (k + b), Λ.parts.count (k, c)

/-- Definitional unfolding of `shiftColorConstSizeFreq`. -/
theorem shiftColorConstSizeFreq_def (b : ℕ) {n : ℕ} (Λ : ColoredPartition (fun m ↦ m + b) n)
    (k : ℕ) :
    shiftColorConstSizeFreq b Λ k = ∑ c ∈ Finset.Ico k (k + b), Λ.parts.count (k, c) := rfl

/-- Total frequency `F_k^{(1)}(n)` of `k` in the `m`-colored component (`0 ≤ c < k`) summed
over all `(· + b)`-colored partitions of `n`. -/
noncomputable def shiftColorIdTotalFreq (b k n : ℕ) : ℕ :=
  ∑ Λ : ColoredPartition (fun m ↦ m + b) n, shiftColorIdSizeFreq b Λ k

/-- Definitional unfolding of `shiftColorIdTotalFreq`. -/
theorem shiftColorIdTotalFreq_def (b k n : ℕ) :
    shiftColorIdTotalFreq b k n =
      ∑ Λ : ColoredPartition (fun m ↦ m + b) n, shiftColorIdSizeFreq b Λ k := rfl

/-- Total frequency `F_k^{(2)}(n)` of `k` in the `b`-colored component (`k ≤ c < k + b`) summed
over all `(· + b)`-colored partitions of `n`. -/
noncomputable def shiftColorConstTotalFreq (b k n : ℕ) : ℕ :=
  ∑ Λ : ColoredPartition (fun m ↦ m + b) n, shiftColorConstSizeFreq b Λ k

/-- Definitional unfolding of `shiftColorConstTotalFreq`. -/
theorem shiftColorConstTotalFreq_def (b k n : ℕ) :
    shiftColorConstTotalFreq b k n =
      ∑ Λ : ColoredPartition (fun m ↦ m + b) n, shiftColorConstSizeFreq b Λ k := rfl

/-- Number `g_k^{(1)}(Λ)` of distinct colored parts `(m, c)` with `c < m` appearing at least
`k` times in `Λ : ColoredPartition (fun m ↦ m + b) n`. -/
def shiftColorIdAtLeast (b : ℕ) {n : ℕ} (Λ : ColoredPartition (fun m ↦ m + b) n)
    (k : ℕ) : ℕ :=
  (Λ.parts.toFinset.filter fun p ↦ p.2 < p.1 ∧ k ≤ Λ.parts.count p).card

/-- Definitional unfolding of `shiftColorIdAtLeast`. -/
theorem shiftColorIdAtLeast_def (b : ℕ) {n : ℕ} (Λ : ColoredPartition (fun m ↦ m + b) n)
    (k : ℕ) :
    shiftColorIdAtLeast b Λ k =
      (Λ.parts.toFinset.filter fun p ↦ p.2 < p.1 ∧ k ≤ Λ.parts.count p).card := rfl

/-- Number `g_k^{(2)}(Λ)` of distinct colored parts `(m, c)` with `m ≤ c` appearing at least
`k` times in `Λ : ColoredPartition (fun m ↦ m + b) n`. -/
def shiftColorConstAtLeast (b : ℕ) {n : ℕ} (Λ : ColoredPartition (fun m ↦ m + b) n)
    (k : ℕ) : ℕ :=
  (Λ.parts.toFinset.filter fun p ↦ p.1 ≤ p.2 ∧ k ≤ Λ.parts.count p).card

/-- Definitional unfolding of `shiftColorConstAtLeast`. -/
theorem shiftColorConstAtLeast_def (b : ℕ) {n : ℕ} (Λ : ColoredPartition (fun m ↦ m + b) n)
    (k : ℕ) :
    shiftColorConstAtLeast b Λ k =
      (Λ.parts.toFinset.filter fun p ↦ p.1 ≤ p.2 ∧ k ≤ Λ.parts.count p).card := rfl

/-- Total at-least-`k` count `G_k^{(1)}(n)` for colors `c < m` across all `(· + b)`-colored
partitions of `n`. -/
noncomputable def shiftColorIdTotalAtLeast (b k n : ℕ) : ℕ :=
  ∑ Λ : ColoredPartition (fun m ↦ m + b) n, shiftColorIdAtLeast b Λ k

/-- Definitional unfolding of `shiftColorIdTotalAtLeast`. -/
theorem shiftColorIdTotalAtLeast_def (b k n : ℕ) :
    shiftColorIdTotalAtLeast b k n =
      ∑ Λ : ColoredPartition (fun m ↦ m + b) n, shiftColorIdAtLeast b Λ k := rfl

/-- Total at-least-`k` count `G_k^{(2)}(n)` for colors `m ≤ c < m + b` across all
`(· + b)`-colored partitions of `n`. -/
noncomputable def shiftColorConstTotalAtLeast (b k n : ℕ) : ℕ :=
  ∑ Λ : ColoredPartition (fun m ↦ m + b) n, shiftColorConstAtLeast b Λ k

/-- Definitional unfolding of `shiftColorConstTotalAtLeast`. -/
theorem shiftColorConstTotalAtLeast_def (b k n : ℕ) :
    shiftColorConstTotalAtLeast b k n =
      ∑ Λ : ColoredPartition (fun m ↦ m + b) n, shiftColorConstAtLeast b Λ k := rfl

/-- If `n < k`, then `shiftColorIdTotalAtLeast b k n = 0`. -/
theorem shiftColorIdTotalAtLeast_eq_zero_of_lt {b k n : ℕ} (h : n < k) :
    shiftColorIdTotalAtLeast b k n = 0 := by
  rw [shiftColorIdTotalAtLeast_def]
  refine Finset.sum_eq_zero fun Λ _ ↦ ?_
  rw [shiftColorIdAtLeast_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hmem
  have hle := coloredAtLeast_eq_zero_of_lt Λ h
  rw [coloredAtLeast_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hle
  exact hle hp hmem.2

/-- Splitting `coloredTotalFreq (fun m ↦ m + b) k n` into `shiftColorIdTotalFreq` and
`shiftColorConstTotalFreq`. -/
theorem coloredTotalFreq_add_const_eq_split (b k n : ℕ) :
    coloredTotalFreq (fun m ↦ m + b) k n =
      shiftColorIdTotalFreq b k n + shiftColorConstTotalFreq b k n := by
  rw [coloredTotalFreq_def, shiftColorIdTotalFreq_def, shiftColorConstTotalFreq_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  rw [coloredSizeFreq_def, shiftColorIdSizeFreq_def, shiftColorConstSizeFreq_def,
    Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) (Nat.le_add_right k b)]

/-- Splitting `coloredTotalAtLeast (fun m ↦ m + b) k n` into `shiftColorIdTotalAtLeast` and
`shiftColorConstTotalAtLeast`. -/
theorem coloredTotalAtLeast_add_const_eq_split (b k n : ℕ) :
    coloredTotalAtLeast (fun m ↦ m + b) k n =
      shiftColorIdTotalAtLeast b k n + shiftColorConstTotalAtLeast b k n := by
  rw [coloredTotalAtLeast_def, shiftColorIdTotalAtLeast_def, shiftColorConstTotalAtLeast_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  rw [coloredAtLeast_def, shiftColorIdAtLeast_def, shiftColorConstAtLeast_def,
    ← Finset.card_union_of_disjoint]
  · refine congrArg Finset.card ?_; ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp, hk⟩
      rcases lt_or_ge p.2 p.1 with hlt | hle
      · exact Or.inl ⟨hp, hlt, hk⟩
      · exact Or.inr ⟨hp, hle, hk⟩
    · rintro (⟨hp, _, hk⟩ | ⟨hp, _, hk⟩) <;> exact ⟨hp, hk⟩
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2; omega

private lemma shiftColor_count_sum_eq_mul_sum {b k n : ℕ} (hk : 1 ≤ k)
    (s : Finset ℕ) (hs : ∀ c ∈ s, c < k + b) :
    (∑ Λ : ColoredPartition (fun m ↦ m + b) n, ∑ c ∈ s, Λ.parts.count (k, c)) =
      s.card * ∑ j ∈ Finset.Icc 1 (n / k),
        weightedPartitionCount (fun m ↦ m + b) (n - j * k) := by
  rw [Finset.sum_comm]
  have hterm : ∀ c ∈ s,
      (∑ Λ : ColoredPartition (fun m ↦ m + b) n, Λ.parts.count (k, c)) =
        ∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount (fun m ↦ m + b) (n - j * k) := by
    intro c hc
    simpa [coloredTotalPartFreq_def, coloredPartFreq_def] using
      coloredTotalPartFreq_eq_sum (fun m ↦ m + b) hk (hs c hc) n
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Explicit sum formula for `shiftColorIdTotalFreq`: for `1 ≤ k`,
`shiftColorIdTotalFreq b k n` equals
`k * ∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount (fun m ↦ m + b) (n - j * k)`. -/
theorem shiftColorIdTotalFreq_eq_mul_sum (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    shiftColorIdTotalFreq b k n =
      k * ∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount (fun m ↦ m + b) (n - j * k) := by
  rw [shiftColorIdTotalFreq_def]; simp_rw [shiftColorIdSizeFreq_def]
  rw [shiftColor_count_sum_eq_mul_sum hk (Finset.range k) fun c hc ↦
    (Finset.mem_range.mp hc).trans_le (Nat.le_add_right k b), Finset.card_range]

/-- Explicit sum formula for `shiftColorConstTotalFreq`: for `1 ≤ k`,
`shiftColorConstTotalFreq b k n` equals
`b * ∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount (fun m ↦ m + b) (n - j * k)`. -/
theorem shiftColorConstTotalFreq_eq_mul_sum (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    shiftColorConstTotalFreq b k n =
      b * ∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount (fun m ↦ m + b) (n - j * k) := by
  rw [shiftColorConstTotalFreq_def]; simp_rw [shiftColorConstSizeFreq_def]
  rw [shiftColor_count_sum_eq_mul_sum hk (Finset.Ico k (k + b)) fun c hc ↦
    (Finset.mem_Ico.mp hc).2, Nat.card_Ico, Nat.add_sub_cancel_left]

private lemma card_bij_filter_shiftColor {b n : ℕ} (Λ : ColoredPartition (fun m ↦ m + b) n)
    {k : ℕ} (hk : 1 ≤ k) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (Λ.parts.toFinset.filter fun p ↦ P p ∧ k ≤ Λ.parts.count p).card =
      ∑ m ∈ Finset.Icc 1 (n / k), ∑ c ∈ Finset.range (m + b),
        if P (m, c) ∧ k ≤ Λ.parts.count (m, c) then 1 else 0 := by
  have hsigma :
      (∑ m ∈ Finset.Icc 1 (n / k), ∑ c ∈ Finset.range (m + b),
          if P (m, c) ∧ k ≤ Λ.parts.count (m, c) then 1 else 0) =
        (((Finset.Icc 1 (n / k)).sigma fun m ↦ Finset.range (m + b)).filter
          fun p ↦ P (p.1, p.2) ∧ k ≤ Λ.parts.count (p.1, p.2)).card := by
    simp_rw [Finset.card_filter, Finset.sum_sigma']
  rw [hsigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp
    have hmul : Λ.parts.count p * p.1 ≤ n := by
      have hle : Multiset.replicate (Λ.parts.count p) p ≤ Λ.parts :=
        replicate_le_of_le_count le_rfl
      have hsum := congrArg (fun s : Multiset (ℕ × ℕ) ↦ (s.map Prod.fst).sum)
        (Multiset.add_sub_cancel hle)
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, smul_eq_mul, Λ.parts_sum] at hsum
      omega
    have hdiv : p.1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr <| by
      calc p.1 * k = k * p.1 := mul_comm p.1 k
        _ ≤ Λ.parts.count p * p.1 := Nat.mul_le_mul_right p.1 hp.2.2
        _ ≤ n := hmul
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Λ.parts_pos hp.1, hdiv⟩,
        Finset.mem_range.mpr (Λ.parts_color hp.1)⟩, hp.2⟩
  · intro _ _ _ _ heq; exact Prod.ext (congrArg Sigma.fst heq) (congrArg Sigma.snd heq)
  · rintro ⟨m, c⟩ hm
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hm
    have hpos : 0 < Λ.parts.count (m, c) := lt_of_lt_of_le hk hm.2.2
    exact ⟨(m, c), Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hpos), hm.2⟩, rfl⟩

private lemma shiftColor_atLeast_split_sum {b n : ℕ} {k : ℕ} (hk : 1 ≤ k)
    (P : ℕ × ℕ → Prop) [DecidablePred P] (w : ℕ → ℕ)
    (hw : ∀ m ∈ Finset.Icc 1 (n / k),
      (∑ c ∈ Finset.range (m + b), if P (m, c) then (1 : ℕ) else 0) = w m) :
    (∑ Λ : ColoredPartition (fun m ↦ m + b) n,
        (Λ.parts.toFinset.filter fun p ↦ P p ∧ k ≤ Λ.parts.count p).card) =
      ∑ m ∈ Finset.Icc 1 (n / k),
        w m * weightedPartitionCount (fun m ↦ m + b) (n - m * k) := by
  simp_rw [fun Λ ↦ card_bij_filter_shiftColor Λ hk P]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_Icc.mp hm
  have hmk : m * k ≤ n := (Nat.le_div_iff_mul_le hk).mp hm'.2
  rw [Finset.sum_comm]
  have hinner : (∑ c ∈ Finset.range (m + b), ∑ Λ : ColoredPartition (fun m ↦ m + b) n,
      if P (m, c) ∧ k ≤ Λ.parts.count (m, c) then 1 else 0) =
      ∑ c ∈ Finset.range (m + b),
        (if P (m, c) then 1 else 0) * weightedPartitionCount (fun m ↦ m + b) (n - m * k) := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_; rw [Finset.mem_range] at hc
    by_cases hpc : P (m, c)
    · simp only [hpc, true_and, ite_true, one_mul]
      rw [← Finset.card_filter, ← Fintype.card_subtype,
        Fintype.card_congr (coloredPartitionInsertRepEquiv (fun m ↦ m + b) hm'.1 hk hc hmk),
        card_coloredPartition]
    · simp [hpc]
  rw [hinner, ← Finset.sum_mul, hw m hm]

/-- Explicit sum formula for `shiftColorIdTotalAtLeast`: for `1 ≤ k`,
`shiftColorIdTotalAtLeast b k n` equals
`∑ m ∈ Finset.Icc 1 (n / k), m * weightedPartitionCount (fun m ↦ m + b) (n - m * k)`. -/
theorem shiftColorIdTotalAtLeast_eq_sum (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    shiftColorIdTotalAtLeast b k n =
      ∑ m ∈ Finset.Icc 1 (n / k), m * weightedPartitionCount (fun m ↦ m + b) (n - m * k) := by
  rw [shiftColorIdTotalAtLeast_def]; simp_rw [shiftColorIdAtLeast_def]
  refine shiftColor_atLeast_split_sum hk (fun p ↦ p.2 < p.1) (fun m ↦ m) fun m _ ↦ ?_
  rw [← Finset.card_filter]
  have hfilt : (Finset.range (m + b)).filter (fun c ↦ c < m) = Finset.range m := by
    ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.card_range]

/-- Explicit sum formula for `shiftColorConstTotalAtLeast`: for `1 ≤ k`,
`shiftColorConstTotalAtLeast b k n` equals
`∑ m ∈ Finset.Icc 1 (n / k), b * weightedPartitionCount (fun m ↦ m + b) (n - m * k)`. -/
theorem shiftColorConstTotalAtLeast_eq_sum (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    shiftColorConstTotalAtLeast b k n =
      ∑ m ∈ Finset.Icc 1 (n / k), b * weightedPartitionCount (fun m ↦ m + b) (n - m * k) := by
  rw [shiftColorConstTotalAtLeast_def]; simp_rw [shiftColorConstAtLeast_def]
  refine shiftColor_atLeast_split_sum hk (fun p ↦ p.1 ≤ p.2) (fun _ ↦ b) fun m _ ↦ ?_
  rw [← Finset.card_filter]
  have hfilt : (Finset.range (m + b)).filter (fun c ↦ m ≤ c) = Finset.Ico m (m + b) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilt, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Telescoping recurrence for `shiftColorIdTotalAtLeast`: for `1 ≤ k`,
`shiftColorIdTotalAtLeast b k n` equals
`(∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount (fun m ↦ m + b) (n - j * k)) +`
`shiftColorIdTotalAtLeast b k (n - k)`. -/
theorem shiftColorIdTotalAtLeast_eq_sum_add (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    shiftColorIdTotalAtLeast b k n =
      (∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount (fun m ↦ m + b) (n - j * k)) +
        shiftColorIdTotalAtLeast b k (n - k) := by
  rw [shiftColorIdTotalAtLeast_eq_sum b hk n, shiftColorIdTotalAtLeast_eq_sum b hk (n - k)]
  rcases lt_or_ge n k with hlt | hle
  · simp [Nat.div_eq_of_lt hlt, Nat.sub_eq_zero_of_le hlt.le]
  · have h1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hle)
    have hdiv_sub : (n - k) / k + 1 = n / k := by
      rw [← Nat.add_div_right (n - k) hk, Nat.sub_add_cancel hle]
    have hshift :
        (∑ m ∈ Finset.Icc 1 ((n - k) / k),
            m * weightedPartitionCount (fun m ↦ m + b) (n - k - m * k)) =
          ∑ m ∈ Finset.Icc 2 (n / k),
            (m - 1) * weightedPartitionCount (fun m ↦ m + b) (n - m * k) := by
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro _ _ _ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m _; rw [Nat.add_sub_cancel, Nat.sub_sub, add_mul, one_mul, add_comm k (m * k)]
    have hIcc : Finset.Icc 1 (n / k) = insert 1 (Finset.Icc 2 (n / k)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hshift, hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), one_mul]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_Icc] at hm
    calc m * weightedPartitionCount (fun m ↦ m + b) (n - m * k)
        = (1 + (m - 1)) * weightedPartitionCount (fun m ↦ m + b) (n - m * k) := by
          rw [Nat.add_sub_of_le (by omega : 1 ≤ m)]
      _ = weightedPartitionCount (fun m ↦ m + b) (n - m * k) +
            (m - 1) * weightedPartitionCount (fun m ↦ m + b) (n - m * k) := by ring

/-- Subtraction-free Section 5 relation for the `m`-colored part of `(· + b)`-colored partitions:
`shiftColorIdTotalFreq b k n + k * shiftColorIdTotalAtLeast b k (n - k) =`
`k * shiftColorIdTotalAtLeast b k n`. -/
theorem shiftColorIdTotalFreq_add_mul_atLeast (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    shiftColorIdTotalFreq b k n + k * shiftColorIdTotalAtLeast b k (n - k) =
      k * shiftColorIdTotalAtLeast b k n := by
  rw [shiftColorIdTotalFreq_eq_mul_sum b hk n, shiftColorIdTotalAtLeast_eq_sum_add b hk n,
    mul_add]

/-- Section 5 Stanley--Elder--Fine relation for the `m`-colored part of `(· + b)`-colored
partitions: `shiftColorIdTotalFreq b k n` equals
`k * (shiftColorIdTotalAtLeast b k n - shiftColorIdTotalAtLeast b k (n - k))`. -/
theorem shiftColorIdTotalFreq_eq_mul_sub (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    shiftColorIdTotalFreq b k n =
      k * (shiftColorIdTotalAtLeast b k n - shiftColorIdTotalAtLeast b k (n - k)) := by
  have h := shiftColorIdTotalAtLeast_eq_sum_add b hk n
  have hsub : shiftColorIdTotalAtLeast b k n - shiftColorIdTotalAtLeast b k (n - k) =
      ∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount (fun m ↦ m + b) (n - j * k) := by
    omega
  rw [hsub, shiftColorIdTotalFreq_eq_mul_sum b hk n]

/-- Section 3 Stanley--Elder--Fine relation for the `b`-colored part of `(· + b)`-colored
partitions: `shiftColorConstTotalFreq b k n = shiftColorConstTotalAtLeast b k n`. -/
theorem shiftColorConstTotalFreq_eq_atLeast (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    shiftColorConstTotalFreq b k n = shiftColorConstTotalAtLeast b k n := by
  rw [shiftColorConstTotalFreq_eq_mul_sum b hk n, shiftColorConstTotalAtLeast_eq_sum b hk n,
    Finset.mul_sum]

/-- Mix-and-match Stanley--Elder--Fine formula for `(k + b)`-colored partitions (Remark, lines
673-675): `F_k(n) = k * (G_k^{(1)}(n) - G_k^{(1)}(n - k)) + G_k^{(2)}(n)`. -/
theorem coloredTotalFreq_add_const_eq_mix (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    coloredTotalFreq (fun m ↦ m + b) k n =
      k * (shiftColorIdTotalAtLeast b k n - shiftColorIdTotalAtLeast b k (n - k)) +
        shiftColorConstTotalAtLeast b k n := by
  rw [coloredTotalFreq_add_const_eq_split, shiftColorIdTotalFreq_eq_mul_sub b hk n,
    shiftColorConstTotalFreq_eq_atLeast b hk n]

/-- Combined difference formula for `coloredTotalAtLeast (fun m ↦ m + b)` (Remark, lines
673-675): `G_k(n) - G_k(n - k)` equals
`(if k ≤ n then b * weightedPartitionCount (fun m ↦ m + b) (n - k) else 0) +`
`∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount (fun m ↦ m + b) (n - j * k)`. -/
theorem coloredTotalAtLeast_add_const_sub_rec (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    coloredTotalAtLeast (fun m ↦ m + b) k n - coloredTotalAtLeast (fun m ↦ m + b) k (n - k) =
      (if k ≤ n then b * weightedPartitionCount (fun m ↦ m + b) (n - k) else 0) +
        ∑ j ∈ Finset.Icc 1 (n / k), weightedPartitionCount (fun m ↦ m + b) (n - j * k) := by
  rw [coloredTotalAtLeast_add_const_eq_split b k n,
    coloredTotalAtLeast_add_const_eq_split b k (n - k)]
  have hid := shiftColorIdTotalAtLeast_eq_sum_add b hk n
  have hconst_n := shiftColorConstTotalAtLeast_eq_sum b hk n
  have hconst_sub := shiftColorConstTotalAtLeast_eq_sum b hk (n - k)
  rcases lt_or_ge n k with hlt | hle
  · have hdiv : n / k = 0 := Nat.div_eq_of_lt hlt
    have hsub0 : n - k = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [ite_eq_right (not_le_of_gt hlt), zero_add, hdiv, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty, hsub0, shiftColorIdTotalAtLeast_eq_zero_of_lt (by omega), hconst_n,
      shiftColorConstTotalAtLeast_eq_sum b hk 0]
    simp [hdiv]
  · rw [ite_eq_left hle]
    have h1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hle)
    have hdiv_sub : (n - k) / k + 1 = n / k := by
      rw [← Nat.add_div_right (n - k) hk, Nat.sub_add_cancel hle]
    have hshift :
        (∑ m ∈ Finset.Icc 1 ((n - k) / k),
            b * weightedPartitionCount (fun m ↦ m + b) (n - k - m * k)) =
          ∑ m ∈ Finset.Icc 2 (n / k),
            b * weightedPartitionCount (fun m ↦ m + b) (n - m * k) := by
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro _ _ _ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m _; rw [Nat.sub_sub, add_mul, one_mul, add_comm k (m * k)]
    have hIcc : Finset.Icc 1 (n / k) = insert 1 (Finset.Icc 2 (n / k)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hconst_diff : shiftColorConstTotalAtLeast b k n =
        b * weightedPartitionCount (fun m ↦ m + b) (n - k) +
          shiftColorConstTotalAtLeast b k (n - k) := by
      rw [hconst_n, hconst_sub, hshift, hIcc, Finset.sum_insert (by simp), one_mul]
    omega

/-- Combined Stanley--Elder--Fine relation directly on `ColoredPartition (fun m ↦ m + b) n`:
`F_k(n) = (k + b) * (G_k(n) - G_k(n - k) -`
`(if k ≤ n then b * weightedPartitionCount (fun m ↦ m + b) (n - k) else 0))`. -/
theorem coloredTotalFreq_add_const_eq_mul_sub (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    coloredTotalFreq (fun m ↦ m + b) k n =
      (k + b) * (coloredTotalAtLeast (fun m ↦ m + b) k n -
        coloredTotalAtLeast (fun m ↦ m + b) k (n - k) -
        (if k ≤ n then b * weightedPartitionCount (fun m ↦ m + b) (n - k) else 0)) := by
  rw [coloredTotalAtLeast_add_const_sub_rec b hk n, Nat.add_sub_cancel_left]
  exact coloredTotalFreq_eq_mul_sum (fun m ↦ m + b) hk n

/-- Non-vacuity witness for the `(k + b)`-colored remark (`b = 1, k = 1, n = 2`):
`F_1^{(1)}(2) = 3`, `F_1^{(2)}(2) = G_1^{(2)}(2) = 3`, `G_1^{(1)}(2) = 4`, and `F_1(2) = 6`. -/
theorem shiftColor_one_one_two_witness :
    shiftColorIdTotalFreq 1 1 2 = 3 ∧
      shiftColorConstTotalFreq 1 1 2 = 3 ∧
      shiftColorIdTotalAtLeast 1 1 2 = 4 ∧
      shiftColorConstTotalAtLeast 1 1 2 = 3 ∧
      coloredTotalFreq (fun m ↦ m + 1) 1 2 = 6 := by
  have hp0 : weightedPartitionCount (fun m ↦ m + 1) 0 = 1 := weightedPartitionCount_zero _
  have hp1 : weightedPartitionCount (fun m ↦ m + 1) 1 = 2 := weightedPartitionCount_one _
  have hIcc12 : Finset.Icc 1 (2 / 1) = {1, 2} := by decide
  have hIdF : shiftColorIdTotalFreq 1 1 2 = 3 := by
    rw [shiftColorIdTotalFreq_eq_mul_sum 1 (le_refl 1) 2, hIcc12, Finset.sum_pair (by decide),
      one_mul, two_mul, show 2 - 1 = 1 by decide, show 2 - (1 + 1) = 0 by decide, hp0, hp1]
  have hConstF : shiftColorConstTotalFreq 1 1 2 = 3 := by
    rw [shiftColorConstTotalFreq_eq_mul_sum 1 (le_refl 1) 2, hIcc12, Finset.sum_pair (by decide),
      one_mul, two_mul, show 2 - 1 = 1 by decide, show 2 - (1 + 1) = 0 by decide, hp0, hp1]
  have hIdG : shiftColorIdTotalAtLeast 1 1 2 = 4 := by
    rw [shiftColorIdTotalAtLeast_eq_sum 1 (le_refl 1) 2, hIcc12, Finset.sum_pair (by decide),
      one_mul, two_mul, show 2 - 1 = 1 by decide, show 2 - (1 + 1) = 0 by decide, hp0, hp1]
    norm_num
  have hConstG : shiftColorConstTotalAtLeast 1 1 2 = 3 := by
    rw [← shiftColorConstTotalFreq_eq_atLeast 1 (le_refl 1) 2, hConstF]
  have hTot : coloredTotalFreq (fun m ↦ m + 1) 1 2 = 6 := by
    rw [coloredTotalFreq_add_const_eq_split, hIdF, hConstF]
  exact ⟨hIdF, hConstF, hIdG, hConstG, hTot⟩

end Papers.arxiv_2102_03486
