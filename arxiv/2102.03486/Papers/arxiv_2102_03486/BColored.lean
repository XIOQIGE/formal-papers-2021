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
# Constant-$b$-Colored Partitions, Stanley--Elder--Fine, and Andrews--Merca Theorems

Formalization of Section 3 (``) of Hartosh Singh Bal and Gaurav Bhatnagar,
*Stanley--Elder--Fine theorems for colored partitions* (`arXiv:2102.03486`, revised 2021-03-04),
covering $b$-colored partitions where every part size comes in $b$ colors.

## Main declarations

- $b$-colored counts, frequencies, and at-least-$k$ occurrences:
  - `Papers.arxiv_2102_03486.bColoredCount`,
    `Papers.arxiv_2102_03486.bColoredTotalFreq`,
    `Papers.arxiv_2102_03486.bColoredTotalAtLeast`.
  - `Papers.arxiv_2102_03486.bColoredTotalFreq_eq_sum`,
    `Papers.arxiv_2102_03486.bColoredTotalAtLeast_eq_sum`,
    `Papers.arxiv_2102_03486.stanleyElderFine_bColored`,
    `Papers.arxiv_2102_03486.stanleyElderFine_bColored_one`.
- Sum of parts divisible by $k$ counted without multiplicity ($H_k(n)$):
  - `Papers.arxiv_2102_03486.ordDivSum`,
    `Papers.arxiv_2102_03486.ordTotalDivSum`,
    `Papers.arxiv_2102_03486.coloredDivSum`,
    `Papers.arxiv_2102_03486.coloredTotalDivSum`,
    `Papers.arxiv_2102_03486.bColoredTotalDivSum`.
  - `Papers.arxiv_2102_03486.coloredTotalDivSum_eq_sum`,
    `Papers.arxiv_2102_03486.bColoredTotalDivSum_eq_sum`,
    `Papers.arxiv_2102_03486.ordTotalDivSum_eq_sum`.
- Andrews--Merca theorem for $b$-colored and ordinary partitions:
  - `Papers.arxiv_2102_03486.andrewsMerca_bColored_add`,
    `Papers.arxiv_2102_03486.andrewsMerca_bColored`,
    `Papers.arxiv_2102_03486.intCast_andrewsMerca_bColored`,
    `Papers.arxiv_2102_03486.andrewsMerca_ordinary_add`,
    `Papers.arxiv_2102_03486.andrewsMerca_ordinary`.
- Concrete evaluation and non-vacuity witnesses:
  - `Papers.arxiv_2102_03486.exampleOrdPartition30`,
    `Papers.arxiv_2102_03486.exampleTwoColoredPartition30`,
    `Papers.arxiv_2102_03486.bColored_nonvacuity_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.03486`, revised 2021-03-04):
- Section 3 (`lines 429-496`, ``):
  - `` (`line 435`):
    `Papers.arxiv_2102_03486.bColoredTotalFreq_eq_sum`,
    `Papers.arxiv_2102_03486.bColoredTotalFreq_eq_mul_sum`.
  - `` (`lines 444-448`):
    `Papers.arxiv_2102_03486.stanleyElderFine_bColored`,
    `Papers.arxiv_2102_03486.bColoredTotalAtLeast_one_left`.
  - Example for $H_3(30)$ (`lines 471-473`):
    `Papers.arxiv_2102_03486.ordDivSum_exampleOrdPartition30`,
    `Papers.arxiv_2102_03486.coloredDivSum_exampleTwoColoredPartition30`.
  - Andrews--Merca theorem for $b$-colored partitions (`lines 474-478`):
    `Papers.arxiv_2102_03486.andrewsMerca_bColored_add`,
    `Papers.arxiv_2102_03486.andrewsMerca_bColored`,
    `Papers.arxiv_2102_03486.intCast_andrewsMerca_bColored`,
    `Papers.arxiv_2102_03486.andrewsMerca_ordinary`.
  - `` (`line 482`):
    `Papers.arxiv_2102_03486.bColoredTotalDivSum_eq_sum`,
    `Papers.arxiv_2102_03486.coloredTotalDivSum_eq_sum`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03486

open Combinatorics

/-! ### Constant-`b` colored partition counts, frequencies, and Stanley--Elder--Fine -/

/-- Number `h(n)` of `b`-colored partitions of `n`, where every positive part size comes in
`b` colors. -/
noncomputable def bColoredCount (b n : ℕ) : ℕ :=
  weightedPartitionCount (fun _ ↦ b) n

/-- Definitional unfolding of `Papers.arxiv_2102_03486.bColoredCount`. -/
theorem bColoredCount_def (b n : ℕ) :
    bColoredCount b n = weightedPartitionCount (fun _ ↦ b) n :=
  rfl

/-- At `n = 0`, `bColoredCount b 0 = 1`. -/
@[simp, grind =] theorem bColoredCount_zero (b : ℕ) :
    bColoredCount b 0 = 1 :=
  weightedPartitionCount_zero (fun _ ↦ b)

/-- At `n = 1`, `bColoredCount b 1 = b`. -/
@[simp, grind =] theorem bColoredCount_one (b : ℕ) :
    bColoredCount b 1 = b :=
  weightedPartitionCount_one (fun _ ↦ b)

/-- At `b = 0`, `bColoredCount 0 n` equals `1` if `n = 0` and `0` otherwise. -/
@[simp, grind =] theorem bColoredCount_zero_b (n : ℕ) :
    bColoredCount 0 n = if n = 0 then 1 else 0 :=
  weightedPartitionCount_zero_fun n

/-- Bridge to ordinary partitions: `bColoredCount 1 n = Fintype.card (Nat.Partition n)`. -/
theorem bColoredCount_const_one (n : ℕ) :
    bColoredCount 1 n = Fintype.card (Nat.Partition n) :=
  weightedPartitionCount_const_one n

/-- When `1 ≤ b`, `bColoredCount b` is monotone in `n`. -/
theorem bColoredCount_mono_n {b : ℕ} (hb : 1 ≤ b) : Monotone (bColoredCount b) :=
  monotone_weightedPartitionCount_of_one_le hb

/-- `bColoredCount b n` is monotone in the color count `b`. -/
theorem bColoredCount_mono_b (n : ℕ) : Monotone (fun b ↦ bColoredCount b n) :=
  fun _ _ hab ↦ weightedPartitionCount_mono fun _ _ _ ↦ hab

/-- When `1 ≤ b`, every `bColoredCount b n` is strictly positive. -/
theorem bColoredCount_pos {b : ℕ} (hb : 1 ≤ b) (n : ℕ) : 0 < bColoredCount b n :=
  weightedPartitionCount_pos hb n

/-- Total frequency `F_k(n)` of part size `k` summed over all `b`-colored partitions of `n`. -/
noncomputable def bColoredTotalFreq (b k n : ℕ) : ℕ :=
  coloredTotalFreq (fun _ ↦ b) k n

/-- Definitional unfolding of `Papers.arxiv_2102_03486.bColoredTotalFreq`. -/
theorem bColoredTotalFreq_def (b k n : ℕ) :
    bColoredTotalFreq b k n = coloredTotalFreq (fun _ ↦ b) k n :=
  rfl

/-- At `b = 0`, `bColoredTotalFreq 0 k n = 0`. -/
@[simp, grind =] theorem bColoredTotalFreq_zero_b (k n : ℕ) :
    bColoredTotalFreq 0 k n = 0 := by
  rw [bColoredTotalFreq_def, coloredTotalFreq_eq_sum_coloredTotalPartFreq]
  simp

/-- At `k = 0`, `bColoredTotalFreq b 0 n = 0`. -/
@[simp, grind =] theorem bColoredTotalFreq_zero_k (b n : ℕ) :
    bColoredTotalFreq b 0 n = 0 :=
  coloredTotalFreq_zero_left (fun _ ↦ b) n

/-- At `n = 0`, `bColoredTotalFreq b k 0 = 0`. -/
@[simp, grind =] theorem bColoredTotalFreq_zero_n (b k : ℕ) :
    bColoredTotalFreq b k 0 = 0 :=
  coloredTotalFreq_zero_right (fun _ ↦ b) k

/-- If `n < k`, then `bColoredTotalFreq b k n = 0`. -/
theorem bColoredTotalFreq_eq_zero_of_lt {b k n : ℕ} (h : n < k) :
    bColoredTotalFreq b k n = 0 :=
  coloredTotalFreq_eq_zero_of_lt h

/-- Bridge to ordinary partitions: at `b = 1`, `bColoredTotalFreq 1 k n = ordTotalFreq k n`. -/
theorem bColoredTotalFreq_one (k n : ℕ) :
    bColoredTotalFreq 1 k n = ordTotalFreq k n :=
  coloredTotalFreq_const_one k n

/-- Recurrence for `bColoredTotalFreq`: for `1 ≤ k ≤ n`,
`bColoredTotalFreq b k n = bColoredTotalFreq b k (n - k) + b * bColoredCount b (n - k)`. -/
theorem bColoredTotalFreq_rec (b : ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    bColoredTotalFreq b k n =
      bColoredTotalFreq b k (n - k) + b * bColoredCount b (n - k) :=
  coloredTotalFreq_rec (fun _ ↦ b) hk hkn

/-- Sum formula for `bColoredTotalFreq` (factored form): for `1 ≤ k`,
`bColoredTotalFreq b k n = b * ∑ j ∈ Finset.Icc 1 (n / k), bColoredCount b (n - j * k)`. -/
theorem bColoredTotalFreq_eq_mul_sum (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bColoredTotalFreq b k n =
      b * ∑ j ∈ Finset.Icc 1 (n / k), bColoredCount b (n - j * k) :=
  coloredTotalFreq_eq_mul_sum (fun _ ↦ b) hk n

/-- Sum formula for `bColoredTotalFreq`: for `1 ≤ k`,
`bColoredTotalFreq b k n = ∑ j ∈ Finset.Icc 1 (n / k), b * bColoredCount b (n - j * k)`. -/
theorem bColoredTotalFreq_eq_sum (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bColoredTotalFreq b k n =
      ∑ j ∈ Finset.Icc 1 (n / k), b * bColoredCount b (n - j * k) := by
  rw [bColoredTotalFreq_eq_mul_sum b hk n, Finset.mul_sum]

/-- Total count `G_k(n)` of colored parts occurring at least `k` times across all `b`-colored
partitions of `n`. -/
noncomputable def bColoredTotalAtLeast (b k n : ℕ) : ℕ :=
  coloredTotalAtLeast (fun _ ↦ b) k n

/-- Definitional unfolding of `Papers.arxiv_2102_03486.bColoredTotalAtLeast`. -/
theorem bColoredTotalAtLeast_def (b k n : ℕ) :
    bColoredTotalAtLeast b k n = coloredTotalAtLeast (fun _ ↦ b) k n :=
  rfl

/-- At `b = 0`, `bColoredTotalAtLeast 0 k n = 0`. -/
@[simp, grind =] theorem bColoredTotalAtLeast_zero_b (k n : ℕ) :
    bColoredTotalAtLeast 0 k n = 0 := by
  rw [bColoredTotalAtLeast_def, coloredTotalAtLeast_def]
  refine Finset.sum_eq_zero fun Λ _ ↦ ?_
  rw [coloredAtLeast_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  rw [Multiset.mem_toFinset] at hp
  exact absurd (Λ.parts_color hp) (Nat.not_lt_zero _)

/-- At `n = 0`, `bColoredTotalAtLeast b k 0 = 0`. -/
@[simp, grind =] theorem bColoredTotalAtLeast_zero_n (b k : ℕ) :
    bColoredTotalAtLeast b k 0 = 0 :=
  coloredTotalAtLeast_zero_right (fun _ ↦ b) k

/-- If `n < k`, then `bColoredTotalAtLeast b k n = 0`. -/
theorem bColoredTotalAtLeast_eq_zero_of_lt {b k n : ℕ} (h : n < k) :
    bColoredTotalAtLeast b k n = 0 :=
  coloredTotalAtLeast_eq_zero_of_lt h

/-- Bridge to ordinary partitions: at `b = 1`, `bColoredTotalAtLeast 1 k n = ordTotalAtLeast k n`.
-/
theorem bColoredTotalAtLeast_one (k n : ℕ) :
    bColoredTotalAtLeast 1 k n = ordTotalAtLeast k n :=
  coloredTotalAtLeast_const_one k n

/-- Sum formula for `bColoredTotalAtLeast`: for `1 ≤ k`,
`bColoredTotalAtLeast b k n = ∑ j ∈ Finset.Icc 1 (n / k), b * bColoredCount b (n - j * k)`. -/
theorem bColoredTotalAtLeast_eq_sum (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bColoredTotalAtLeast b k n =
      ∑ j ∈ Finset.Icc 1 (n / k), b * bColoredCount b (n - j * k) :=
  coloredTotalAtLeast_eq_sum (fun _ ↦ b) hk n

/-- Factored sum formula for `bColoredTotalAtLeast`: for `1 ≤ k`,
`bColoredTotalAtLeast b k n = b * ∑ j ∈ Finset.Icc 1 (n / k), bColoredCount b (n - j * k)`. -/
theorem bColoredTotalAtLeast_eq_mul_sum (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bColoredTotalAtLeast b k n =
      b * ∑ j ∈ Finset.Icc 1 (n / k), bColoredCount b (n - j * k) := by
  rw [bColoredTotalAtLeast_eq_sum b hk n, Finset.mul_sum]

/-- At `k = 1`, `bColoredTotalAtLeast b 1 n = ∑ r ∈ Finset.Icc 1 n, b * bColoredCount b (n - r)`.
-/
theorem bColoredTotalAtLeast_one_left (b n : ℕ) :
    bColoredTotalAtLeast b 1 n =
      ∑ r ∈ Finset.Icc 1 n, b * bColoredCount b (n - r) := by
  simpa using bColoredTotalAtLeast_eq_sum b le_rfl n

/-- **Stanley--Elder--Fine theorem for `b`-colored partitions**: for all `b`, `1 ≤ k`, and `n`,
the total frequency `bColoredTotalFreq b k n` equals `bColoredTotalAtLeast b k n`. -/
theorem stanleyElderFine_bColored (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bColoredTotalFreq b k n = bColoredTotalAtLeast b k n := by
  rw [bColoredTotalFreq_eq_sum b hk n, bColoredTotalAtLeast_eq_sum b hk n]

/-- Bridge specialization of `stanleyElderFine_bColored` at `b = 1` to ordinary integer partitions.
-/
theorem stanleyElderFine_bColored_one {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bColoredTotalFreq 1 k n = ordTotalAtLeast k n := by
  rw [stanleyElderFine_bColored 1 hk n, bColoredTotalAtLeast_one]

/-! ### Sum of parts divisible by `k` counted without multiplicity -/

/-- Sum of distinct part sizes divisible by `k` in an ordinary integer partition `p`, counted
without multiplicity. -/
def ordDivSum {n : ℕ} (p : Nat.Partition n) (k : ℕ) : ℕ :=
  ∑ m ∈ p.parts.toFinset, if k ∣ m then m else 0

/-- Definitional unfolding of `Papers.arxiv_2102_03486.ordDivSum`. -/
theorem ordDivSum_def {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    ordDivSum p k = ∑ m ∈ p.parts.toFinset, if k ∣ m then m else 0 :=
  rfl

/-- Every partition of `0` has `ordDivSum p k = 0`. -/
@[simp, grind =] theorem ordDivSum_zero_n (p : Nat.Partition 0) (k : ℕ) :
    ordDivSum p k = 0 := by
  simp [ordDivSum_def]

/-- At `k = 0`, `ordDivSum p 0 = 0` because every part of `p` is positive. -/
@[simp, grind =] theorem ordDivSum_zero_k {n : ℕ} (p : Nat.Partition n) :
    ordDivSum p 0 = 0 := by
  rw [ordDivSum_def]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Multiset.mem_toFinset] at hm
  have hpos := p.parts_pos hm
  simp [zero_dvd_iff, Nat.ne_of_gt hpos]

/-- If `n < k`, then `ordDivSum p k = 0`. -/
theorem ordDivSum_eq_zero_of_lt {n k : ℕ} (p : Nat.Partition n) (h : n < k) :
    ordDivSum p k = 0 := by
  rw [ordDivSum_def]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Multiset.mem_toFinset] at hm
  have hpos := p.parts_pos hm
  have hle := p.le_of_mem_parts hm
  rw [ite_eq_right_iff]
  intro hdvd
  have hk_le : k ≤ m := Nat.le_of_dvd hpos hdvd
  omega

/-- Total sum `H_k(n)` of distinct part sizes divisible by `k`, counted without multiplicity,
across all ordinary integer partitions of `n`. -/
def ordTotalDivSum (k n : ℕ) : ℕ :=
  ∑ p : Nat.Partition n, ordDivSum p k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.ordTotalDivSum`. -/
theorem ordTotalDivSum_def (k n : ℕ) :
    ordTotalDivSum k n = ∑ p : Nat.Partition n, ordDivSum p k :=
  rfl

/-- At `n = 0`, `ordTotalDivSum k 0 = 0`. -/
@[simp, grind =] theorem ordTotalDivSum_zero_right (k : ℕ) :
    ordTotalDivSum k 0 = 0 := by
  simp [ordTotalDivSum_def]

/-- At `k = 0`, `ordTotalDivSum 0 n = 0`. -/
@[simp, grind =] theorem ordTotalDivSum_zero_left (n : ℕ) :
    ordTotalDivSum 0 n = 0 := by
  simp [ordTotalDivSum_def]

/-- If `n < k`, then `ordTotalDivSum k n = 0`. -/
theorem ordTotalDivSum_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    ordTotalDivSum k n = 0 := by
  rw [ordTotalDivSum_def]
  exact Finset.sum_eq_zero fun p _ ↦ ordDivSum_eq_zero_of_lt p h

/-- Sum of colored parts `(m, c)` with `k ∣ m` in `Λ : ColoredPartition α n`, counted without
multiplicity (each distinct `(size, color)` pair in `Λ.parts.toFinset` contributes `size`). -/
def coloredDivSum {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (k : ℕ) : ℕ :=
  ∑ p ∈ Λ.parts.toFinset, if k ∣ p.1 then p.1 else 0

/-- Definitional unfolding of `Papers.arxiv_2102_03486.coloredDivSum`. -/
theorem coloredDivSum_def {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (k : ℕ) :
    coloredDivSum Λ k = ∑ p ∈ Λ.parts.toFinset, if k ∣ p.1 then p.1 else 0 :=
  rfl

/-- Every colored partition of `0` has `coloredDivSum Λ k = 0`. -/
@[simp, grind =] theorem coloredDivSum_zero_n {α : ℕ → ℕ} (Λ : ColoredPartition α 0) (k : ℕ) :
    coloredDivSum Λ k = 0 := by
  rw [coloredDivSum_def, ColoredPartition.eq_empty Λ, ColoredPartition.empty_parts]
  simp

/-- At `k = 0`, `coloredDivSum Λ 0 = 0` because every part size is positive. -/
@[simp, grind =] theorem coloredDivSum_zero_k {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) :
    coloredDivSum Λ 0 = 0 := by
  rw [coloredDivSum_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Multiset.mem_toFinset] at hp
  have hpos := Λ.parts_pos hp
  simp [zero_dvd_iff, Nat.ne_of_gt hpos]

/-- If `n < k`, then `coloredDivSum Λ k = 0`. -/
theorem coloredDivSum_eq_zero_of_lt {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n)
    {k : ℕ} (h : n < k) : coloredDivSum Λ k = 0 := by
  rw [coloredDivSum_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Multiset.mem_toFinset] at hp
  have hpos := Λ.parts_pos hp
  have hle := Λ.le_of_mem_parts hp
  rw [ite_eq_right_iff]
  intro hdvd
  have hk_le : k ≤ p.1 := Nat.le_of_dvd hpos hdvd
  omega

/-- Bridge between `coloredDivSum` for `α = fun _ ↦ 1` and `ordDivSum` along
`coloredPartitionConstOneEquiv`. -/
theorem coloredDivSum_constOneEquiv {n : ℕ} (Λ : ColoredPartition (fun _ ↦ 1) n) (k : ℕ) :
    coloredDivSum Λ k = ordDivSum (coloredPartitionConstOneEquiv n Λ) k := by
  rw [coloredDivSum_def, ordDivSum_def, coloredPartitionConstOneEquiv_apply_parts]
  have hzero : ∀ p ∈ Λ.parts, p.2 = 0 := fun p hp ↦ Nat.lt_one_iff.mp (Λ.parts_color hp)
  refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rw [Multiset.mem_toFinset] at hp ⊢
    exact Multiset.mem_map_of_mem Prod.fst hp
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Multiset.mem_toFinset] at hp₁ hp₂
    exact Prod.ext heq ((hzero p₁ hp₁).trans (hzero p₂ hp₂).symm)
  · intro m hm
    rw [Multiset.mem_toFinset, Multiset.mem_map] at hm
    obtain ⟨p, hp_mem, hp1⟩ := hm
    have hp0 : p.2 = 0 := hzero p hp_mem
    have hm_mem : (m, 0) ∈ Λ.parts := by
      have hp_eq : p = (m, 0) := Prod.ext hp1 hp0
      rwa [← hp_eq]
    exact ⟨(m, 0), Multiset.mem_toFinset.mpr hm_mem, rfl⟩

/-- Range-sum decomposition of `coloredDivSum` for `1 ≤ k`, summing over multiples `r * k` with
`r ∈ Finset.Icc 1 (n / k)` and colors `c ∈ Finset.range (α (r * k))`. -/
theorem coloredDivSum_eq_sum_range {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n)
    {k : ℕ} (hk : 1 ≤ k) :
    coloredDivSum Λ k =
      ∑ r ∈ Finset.Icc 1 (n / k), ∑ c ∈ Finset.range (α (r * k)),
        if (r * k, c) ∈ Λ.parts then r * k else 0 := by
  rw [coloredDivSum_def]
  have hsigma :
      (∑ r ∈ Finset.Icc 1 (n / k), ∑ c ∈ Finset.range (α (r * k)),
          if (r * k, c) ∈ Λ.parts then r * k else 0) =
        ∑ p ∈ ((Finset.Icc 1 (n / k)).sigma fun r ↦ Finset.range (α (r * k))).filter
          fun p ↦ (p.1 * k, p.2) ∈ Λ.parts, p.1 * k := by
    simp_rw [Finset.sum_filter, Finset.sum_sigma']
  rw [hsigma]
  have hfilter :
      (∑ p ∈ Λ.parts.toFinset, if k ∣ p.1 then p.1 else 0) =
        ∑ p ∈ Λ.parts.toFinset.filter (fun p ↦ k ∣ p.1), p.1 := by
    rw [Finset.sum_filter]
  rw [hfilter]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 / k, p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp
    have hpos : 0 < p.1 := Λ.parts_pos hp.1
    have hle : p.1 ≤ n := Λ.le_of_mem_parts hp.1
    have hmul : p.1 / k * k = p.1 := Nat.div_mul_cancel hp.2
    have hr1 : 1 ≤ p.1 / k := Nat.div_pos (Nat.le_of_dvd hpos hp.2) hk
    have hr2 : p.1 / k ≤ n / k := Nat.div_le_div_right hle
    have hc : p.2 < α (p.1 / k * k) := by simpa [hmul] using Λ.parts_color hp.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hr2⟩,
      Finset.mem_range.mpr hc⟩, ?_⟩
    simpa [hmul] using hp.1
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp₁ hp₂
    have h1 : p₁.1 / k = p₂.1 / k := congrArg Sigma.fst heq
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd heq
    have hmul1 : p₁.1 / k * k = p₁.1 := Nat.div_mul_cancel hp₁.2
    have hmul2 : p₂.1 / k * k = p₂.1 := Nat.div_mul_cancel hp₂.2
    exact Prod.ext (by rw [← hmul1, ← hmul2, h1]) h2
  · rintro ⟨r, c⟩ hm
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hm
    refine ⟨(r * k, c), Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hm.2,
      dvd_mul_left k r⟩, ?_⟩
    ext <;> simp [Nat.mul_div_cancel r hk]
  · intro p hp
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp
    exact (Nat.div_mul_cancel hp.2).symm

/-- Total sum `H_k(n)` of parts divisible by `k`, counted without multiplicity, summed over all
`α`-colored partitions of `n`. -/
noncomputable def coloredTotalDivSum (α : ℕ → ℕ) (k n : ℕ) : ℕ :=
  ∑ Λ : ColoredPartition α n, coloredDivSum Λ k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.coloredTotalDivSum`. -/
theorem coloredTotalDivSum_def (α : ℕ → ℕ) (k n : ℕ) :
    coloredTotalDivSum α k n = ∑ Λ : ColoredPartition α n, coloredDivSum Λ k :=
  rfl

/-- At `n = 0`, `coloredTotalDivSum α k 0 = 0`. -/
@[simp, grind =] theorem coloredTotalDivSum_zero_right (α : ℕ → ℕ) (k : ℕ) :
    coloredTotalDivSum α k 0 = 0 := by
  simp [coloredTotalDivSum_def]

/-- At `k = 0`, `coloredTotalDivSum α 0 n = 0`. -/
@[simp, grind =] theorem coloredTotalDivSum_zero_left (α : ℕ → ℕ) (n : ℕ) :
    coloredTotalDivSum α 0 n = 0 := by
  simp [coloredTotalDivSum_def]

/-- If `n < k`, then `coloredTotalDivSum α k n = 0`. -/
theorem coloredTotalDivSum_eq_zero_of_lt {α : ℕ → ℕ} {k n : ℕ} (h : n < k) :
    coloredTotalDivSum α k n = 0 := by
  rw [coloredTotalDivSum_def]
  exact Finset.sum_eq_zero fun Λ _ ↦ coloredDivSum_eq_zero_of_lt Λ h

/-- Bridge to ordinary partitions: at `α = fun _ ↦ 1`, `coloredTotalDivSum` equals
`ordTotalDivSum`. -/
theorem coloredTotalDivSum_const_one (k n : ℕ) :
    coloredTotalDivSum (fun _ ↦ 1) k n = ordTotalDivSum k n := by
  rw [coloredTotalDivSum_def, ordTotalDivSum_def]
  exact Fintype.sum_equiv (coloredPartitionConstOneEquiv n) _ _ fun Λ ↦
    coloredDivSum_constOneEquiv Λ k

/-- General sum formula for `coloredTotalDivSum`: for every `α : ℕ → ℕ`, `1 ≤ k`, and `n : ℕ`,
`coloredTotalDivSum α k n` equals
`∑ r ∈ Finset.Icc 1 (n / k), α (r * k) * (r * k) * weightedPartitionCount α (n - r * k)`. -/
theorem coloredTotalDivSum_eq_sum (α : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    coloredTotalDivSum α k n =
      ∑ r ∈ Finset.Icc 1 (n / k),
        α (r * k) * (r * k) * weightedPartitionCount α (n - r * k) := by
  rw [coloredTotalDivSum_def]
  simp_rw [coloredDivSum_eq_sum_range _ hk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  have hrk_pos : 1 ≤ r * k := Nat.mul_pos hr.1 hk
  have hrk_le : r * k ≤ n := (Nat.le_div_iff_mul_le hk).mp hr.2
  rw [Finset.sum_comm]
  calc (∑ c ∈ Finset.range (α (r * k)), ∑ Λ : ColoredPartition α n,
          if (r * k, c) ∈ Λ.parts then r * k else 0)
      = ∑ c ∈ Finset.range (α (r * k)),
          Fintype.card {Λ : ColoredPartition α n // 1 ≤ Λ.parts.count (r * k, c)} * (r * k) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hif : ∀ Λ : ColoredPartition α n,
            (if (r * k, c) ∈ Λ.parts then r * k else 0) =
              (if 1 ≤ Λ.parts.count (r * k, c) then 1 else 0) * (r * k) := fun Λ ↦ by
          by_cases hmem : (r * k, c) ∈ Λ.parts
          · have hcnt : 1 ≤ Λ.parts.count (r * k, c) := Multiset.count_pos.mpr hmem
            rw [ite_eq_left hmem, ite_eq_left hcnt, one_mul]
          · have hcnt : ¬ 1 ≤ Λ.parts.count (r * k, c) := by
              rw [not_le, Nat.lt_one_iff]
              exact Multiset.count_eq_zero.mpr hmem
            rw [ite_eq_right hmem, ite_eq_right hcnt, zero_mul]
        simp_rw [hif, ← Finset.sum_mul, ← Finset.card_filter, ← Fintype.card_subtype]
    _ = ∑ c ∈ Finset.range (α (r * k)),
          weightedPartitionCount α (n - r * k) * (r * k) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [Finset.mem_range] at hc
        have heq := Fintype.card_congr
          (coloredPartitionInsertRepEquiv α hrk_pos le_rfl hc (by simpa using hrk_le))
        rw [card_coloredPartition] at heq
        simp [heq]
    _ = α (r * k) * (r * k) * weightedPartitionCount α (n - r * k) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

/-- Explicit sum formula for `ordTotalDivSum`: for `1 ≤ k`,
`ordTotalDivSum k n = ∑ r ∈ Finset.Icc 1 (n / k), r * k * Fintype.card (Nat.Partition (n - r * k))`.
-/
theorem ordTotalDivSum_eq_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ordTotalDivSum k n =
      ∑ r ∈ Finset.Icc 1 (n / k), r * k * Fintype.card (Nat.Partition (n - r * k)) := by
  rw [← coloredTotalDivSum_const_one, coloredTotalDivSum_eq_sum (fun _ ↦ 1) hk n]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [one_mul, weightedPartitionCount_const_one]

/-- Total sum `H_k(n)` of parts divisible by `k`, counted without multiplicity, across all
`b`-colored partitions of `n`. -/
noncomputable def bColoredTotalDivSum (b k n : ℕ) : ℕ :=
  coloredTotalDivSum (fun _ ↦ b) k n

/-- Definitional unfolding of `Papers.arxiv_2102_03486.bColoredTotalDivSum`. -/
theorem bColoredTotalDivSum_def (b k n : ℕ) :
    bColoredTotalDivSum b k n = coloredTotalDivSum (fun _ ↦ b) k n :=
  rfl

/-- At `b = 0`, `bColoredTotalDivSum 0 k n = 0`. -/
@[simp, grind =] theorem bColoredTotalDivSum_zero_b (k n : ℕ) :
    bColoredTotalDivSum 0 k n = 0 := by
  rw [bColoredTotalDivSum_def, coloredTotalDivSum_def]
  refine Finset.sum_eq_zero fun Λ _ ↦ ?_
  rw [coloredDivSum_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Multiset.mem_toFinset] at hp
  exact absurd (Λ.parts_color hp) (Nat.not_lt_zero _)

/-- At `k = 0`, `bColoredTotalDivSum b 0 n = 0`. -/
@[simp, grind =] theorem bColoredTotalDivSum_zero_k (b n : ℕ) :
    bColoredTotalDivSum b 0 n = 0 :=
  coloredTotalDivSum_zero_left (fun _ ↦ b) n

/-- At `n = 0`, `bColoredTotalDivSum b k 0 = 0`. -/
@[simp, grind =] theorem bColoredTotalDivSum_zero_n (b k : ℕ) :
    bColoredTotalDivSum b k 0 = 0 :=
  coloredTotalDivSum_zero_right (fun _ ↦ b) k

/-- If `n < k`, then `bColoredTotalDivSum b k n = 0`. -/
theorem bColoredTotalDivSum_eq_zero_of_lt {b k n : ℕ} (h : n < k) :
    bColoredTotalDivSum b k n = 0 :=
  coloredTotalDivSum_eq_zero_of_lt h

/-- Bridge to ordinary partitions: at `b = 1`, `bColoredTotalDivSum 1 k n = ordTotalDivSum k n`. -/
theorem bColoredTotalDivSum_one (k n : ℕ) :
    bColoredTotalDivSum 1 k n = ordTotalDivSum k n :=
  coloredTotalDivSum_const_one k n

/-- Explicit sum representation for `bColoredTotalDivSum`: for `1 ≤ k`,
`bColoredTotalDivSum b k n = ∑ r ∈ Finset.Icc 1 (n / k), r * b * k * bColoredCount b (n - r * k)`.
-/
theorem bColoredTotalDivSum_eq_sum (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bColoredTotalDivSum b k n =
      ∑ r ∈ Finset.Icc 1 (n / k), r * b * k * bColoredCount b (n - r * k) := by
  rw [bColoredTotalDivSum_def, coloredTotalDivSum_eq_sum (fun _ ↦ b) hk n]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [bColoredCount_def]
  ring

/-! ### Andrews--Merca theorem for `b`-colored and ordinary partitions -/

private lemma sum_Icc_shift_mul (f : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ r ∈ Finset.Icc 1 (n / k), r * f (n - r * k) =
      (∑ r ∈ Finset.Icc 1 (n / k), f (n - r * k)) +
        ∑ r ∈ Finset.Icc 1 ((n - k) / k), r * f (n - k - r * k) := by
  rcases lt_or_ge n k with hlt | hle
  · have hdiv1 : n / k = 0 := Nat.div_eq_of_lt hlt
    have hsub : n - k = 0 := Nat.sub_eq_zero_of_le hlt.le
    have hdiv2 : (n - k) / k = 0 := by rw [hsub, Nat.zero_div]
    simp [hdiv1, hdiv2]
  · have hdiv_sub : (n - k) / k + 1 = n / k := by
      rw [← Nat.add_div_right (n - k) hk, Nat.sub_add_cancel hle]
    have hshift :
        (∑ r ∈ Finset.Icc 1 ((n - k) / k), r * f (n - k - r * k)) =
          ∑ r ∈ Finset.Icc 2 (n / k), (r - 1) * f (n - r * k) := by
      refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
      · intro _ _ _ _ h; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r _
        rw [Nat.add_sub_cancel, Nat.sub_sub, add_mul, one_mul, add_comm]
    have hIcc : Finset.Icc 1 (n / k) = insert 1 (Finset.Icc 2 (n / k)) := by
      have hdiv_pos : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hle)
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hshift, hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), one_mul]
    have hsplit :
        (∑ r ∈ Finset.Icc 2 (n / k), r * f (n - r * k)) =
          (∑ r ∈ Finset.Icc 2 (n / k), f (n - r * k)) +
            ∑ r ∈ Finset.Icc 2 (n / k), (r - 1) * f (n - r * k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      calc r * f (n - r * k) = (1 + (r - 1)) * f (n - r * k) := by rw [Nat.add_sub_of_le (by omega)]
        _ = f (n - r * k) + (r - 1) * f (n - r * k) := by ring
    rw [hsplit]
    ring

/-- **Andrews--Merca theorem for `b`-colored partitions** (additive form): for all `b`, `k`, and
`n`, `k * bColoredTotalFreq b k n + bColoredTotalDivSum b k (n - k) = bColoredTotalDivSum b k n`.
-/
theorem andrewsMerca_bColored_add (b k n : ℕ) :
    k * bColoredTotalFreq b k n + bColoredTotalDivSum b k (n - k) =
      bColoredTotalDivSum b k n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [bColoredTotalDivSum_eq_sum b hk n, bColoredTotalDivSum_eq_sum b hk (n - k),
      bColoredTotalFreq_eq_sum b hk n]
    have h1 :
        (∑ r ∈ Finset.Icc 1 (n / k), r * b * k * bColoredCount b (n - r * k)) =
          (b * k) * ∑ r ∈ Finset.Icc 1 (n / k), r * bColoredCount b (n - r * k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have h2 :
        (∑ r ∈ Finset.Icc 1 ((n - k) / k), r * b * k * bColoredCount b (n - k - r * k)) =
          (b * k) * ∑ r ∈ Finset.Icc 1 ((n - k) / k), r * bColoredCount b (n - k - r * k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have h3 :
        k * (∑ j ∈ Finset.Icc 1 (n / k), b * bColoredCount b (n - j * k)) =
          (b * k) * ∑ j ∈ Finset.Icc 1 (n / k), bColoredCount b (n - j * k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, h3, sum_Icc_shift_mul (bColoredCount b) hk n, mul_add]

/-- Monotonicity step for `bColoredTotalDivSum`: `bColoredTotalDivSum b k (n - k)` never exceeds
`bColoredTotalDivSum b k n`. -/
theorem bColoredTotalDivSum_sub_le (b k n : ℕ) :
    bColoredTotalDivSum b k (n - k) ≤ bColoredTotalDivSum b k n := by
  rw [← andrewsMerca_bColored_add b k n]
  exact Nat.le_add_left _ _

/-- **Andrews--Merca theorem for `b`-colored partitions**: for all `b`, `k`, and `n`,
`k * bColoredTotalFreq b k n = bColoredTotalDivSum b k n - bColoredTotalDivSum b k (n - k)`. -/
theorem andrewsMerca_bColored (b k n : ℕ) :
    k * bColoredTotalFreq b k n =
      bColoredTotalDivSum b k n - bColoredTotalDivSum b k (n - k) :=
  (Nat.sub_eq_of_eq_add (andrewsMerca_bColored_add b k n).symm).symm

/-- Integer-cast form of `andrewsMerca_bColored`:
`(k : ℤ) * bColoredTotalFreq b k n =`
`(bColoredTotalDivSum b k n : ℤ) - (bColoredTotalDivSum b k (n - k) : ℤ)`. -/
theorem intCast_andrewsMerca_bColored (b k n : ℕ) :
    (k : ℤ) * bColoredTotalFreq b k n =
      (bColoredTotalDivSum b k n : ℤ) - (bColoredTotalDivSum b k (n - k) : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (andrewsMerca_bColored_add b k n)
  push_cast at h
  omega

/-- **Andrews--Merca theorem for ordinary integer partitions** (additive form): for all `k` and
`n`, `k * ordTotalFreq k n + ordTotalDivSum k (n - k) = ordTotalDivSum k n`. -/
theorem andrewsMerca_ordinary_add (k n : ℕ) :
    k * ordTotalFreq k n + ordTotalDivSum k (n - k) = ordTotalDivSum k n := by
  simpa [bColoredTotalFreq_one, bColoredTotalDivSum_one] using andrewsMerca_bColored_add 1 k n

/-- Monotonicity step for `ordTotalDivSum`: `ordTotalDivSum k (n - k) ≤ ordTotalDivSum k n`. -/
theorem ordTotalDivSum_sub_le (k n : ℕ) :
    ordTotalDivSum k (n - k) ≤ ordTotalDivSum k n := by
  rw [← andrewsMerca_ordinary_add k n]
  exact Nat.le_add_left _ _

/-- **Andrews--Merca theorem for ordinary integer partitions**: for all `k` and `n`,
`k * ordTotalFreq k n = ordTotalDivSum k n - ordTotalDivSum k (n - k)`. -/
theorem andrewsMerca_ordinary (k n : ℕ) :
    k * ordTotalFreq k n = ordTotalDivSum k n - ordTotalDivSum k (n - k) :=
  (Nat.sub_eq_of_eq_add (andrewsMerca_ordinary_add k n).symm).symm

/-! ### Concrete example and non-vacuity witnesses -/

/-- The ordinary partition `3 + 3 + 6 + 6 + 6 + 6` of `30`. -/
def exampleOrdPartition30 : Nat.Partition 30 where
  parts := {3, 3, 6, 6, 6, 6}
  parts_pos := by simp
  parts_sum := by decide

/-- In `exampleOrdPartition30` (`3 + 3 + 6 + 6 + 6 + 6`), the sum of parts divisible by `3`
counted without multiplicity is `3 + 6 = 9`. -/
theorem ordDivSum_exampleOrdPartition30 :
    ordDivSum exampleOrdPartition30 3 = 9 := by
  decide

/-- The `2`-colored partition `3₀ + 3₁ + 6₀ + 6₀ + 6₀ + 6₁` of `30` (using `0`-indexed colors
`0, 1 < 2`). -/
def exampleTwoColoredPartition30 : ColoredPartition (fun _ ↦ 2) 30 where
  parts := {(3, 0), (3, 1), (6, 0), (6, 0), (6, 0), (6, 1)}
  parts_pos := by simp
  parts_color := by simp
  parts_sum := by decide

/-- In `exampleTwoColoredPartition30` (`3₀ + 3₁ + 6₀ + 6₀ + 6₀ + 6₁`), the sum of colored parts
divisible by `3` counted without multiplicity is `3 + 3 + 6 + 6 = 18`. -/
theorem coloredDivSum_exampleTwoColoredPartition30 :
    coloredDivSum exampleTwoColoredPartition30 3 = 18 := by
  decide

/-- Concrete evaluation at `b = 2, n = 4`: `bColoredCount 2 4 = 20`. -/
theorem bColoredCount_two_four : bColoredCount 2 4 = 20 := by
  rw [bColoredCount_def, ← weightedPartitionCompute_eq]
  decide

/-- Concrete evaluation at `b = 2, k = 2, n = 4`: `bColoredTotalFreq 2 2 4 = 12`. -/
theorem bColoredTotalFreq_two_two_four : bColoredTotalFreq 2 2 4 = 12 := by
  rw [bColoredTotalFreq_eq_sum 2 (by decide) 4]
  have hc2 : bColoredCount 2 2 = 5 := by
    rw [bColoredCount_def, ← weightedPartitionCompute_eq]; decide
  have hc0 : bColoredCount 2 0 = 1 := bColoredCount_zero 2
  norm_num [Finset.sum_Icc_succ_top, hc2, hc0]

/-- Concrete evaluation at `b = 2, k = 2, n = 4`: `bColoredTotalAtLeast 2 2 4 = 12`. -/
theorem bColoredTotalAtLeast_two_two_four : bColoredTotalAtLeast 2 2 4 = 12 := by
  rw [← stanleyElderFine_bColored 2 (by decide) 4, bColoredTotalFreq_two_two_four]

/-- Concrete evaluation at `b = 2, k = 2, n = 4`: `bColoredTotalDivSum 2 2 4 = 28` and
`bColoredTotalDivSum 2 2 2 = 4`. -/
theorem bColoredTotalDivSum_two_two_four_and_two :
    bColoredTotalDivSum 2 2 4 = 28 ∧ bColoredTotalDivSum 2 2 2 = 4 := by
  have hc2 : bColoredCount 2 2 = 5 := by
    rw [bColoredCount_def, ← weightedPartitionCompute_eq]; decide
  have hc0 : bColoredCount 2 0 = 1 := bColoredCount_zero 2
  refine ⟨?_, ?_⟩
  · rw [bColoredTotalDivSum_eq_sum 2 (by decide) 4]
    norm_num [Finset.sum_Icc_succ_top, hc2, hc0]
  · rw [bColoredTotalDivSum_eq_sum 2 (by decide) 2]
    norm_num [Finset.sum_Icc_succ_top, hc0]

/-- Bundled non-vacuity and sanity witness for Section 3: verifies the paper's `n = 30` examples
for `H_3(30)` (`9` for `b = 1` and `18` for `b = 2`), nontriviality `bColoredCount 2 4 = 20`,
Stanley--Elder--Fine equality `F_2(4) = G_2(4) = 12`, and Andrews--Merca identity
`2 * F_2(4) = 24 = 28 - 4 = H_2(4) - H_2(2)`. -/
theorem bColored_nonvacuity_witness :
    ordDivSum exampleOrdPartition30 3 = 9 ∧
      coloredDivSum exampleTwoColoredPartition30 3 = 18 ∧
      bColoredCount 2 4 = 20 ∧
      bColoredTotalFreq 2 2 4 = 12 ∧
      bColoredTotalAtLeast 2 2 4 = 12 ∧
      bColoredTotalDivSum 2 2 4 = 28 ∧
      bColoredTotalDivSum 2 2 2 = 4 ∧
      2 * bColoredTotalFreq 2 2 4 = bColoredTotalDivSum 2 2 4 - bColoredTotalDivSum 2 2 2 :=
  ⟨ordDivSum_exampleOrdPartition30,
   coloredDivSum_exampleTwoColoredPartition30,
   bColoredCount_two_four,
   bColoredTotalFreq_two_two_four,
   bColoredTotalAtLeast_two_two_four,
   bColoredTotalDivSum_two_two_four_and_two.1,
   bColoredTotalDivSum_two_two_four_and_two.2,
   andrewsMerca_bColored 2 2 4⟩

end Papers.arxiv_2102_03486
