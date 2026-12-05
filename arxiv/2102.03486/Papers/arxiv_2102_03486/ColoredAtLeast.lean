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

public import Papers.arxiv_2102_03486.Frequency

/-!
# General Colored At-Least-`k` Occurrences

Formalization of the general at-least-`k` occurrence counting functions `g_k(Λ)` and `G_k(n)` for
`α`-colored partitions and their master insertion-erasure bijection from Section 3 of Hartosh
Singh Bal and Gaurav Bhatnagar, *Stanley--Elder--Fine theorems for colored partitions*
(`arXiv:2102.03486`, submitted 2021-02-05, updated 2021-03-04).

## Main declarations

- Individual colored partition at-least-`k` count (`g_k(Λ)`):
  `Papers.arxiv_2102_03486.coloredAtLeast`,
  `Papers.arxiv_2102_03486.coloredAtLeast_def`,
  `Papers.arxiv_2102_03486.coloredAtLeast_zero_n`,
  `Papers.arxiv_2102_03486.coloredAtLeast_zero_right`,
  `Papers.arxiv_2102_03486.coloredAtLeast_eq_zero_of_lt`,
  `Papers.arxiv_2102_03486.coloredAtLeast_eq_sum_range`,
  `Papers.arxiv_2102_03486.coloredAtLeast_constOneEquiv`,
  `Papers.arxiv_2102_03486.coloredAtLeast_congr`.
- Total colored partition at-least-`k` count (`G_k(n)`):
  `Papers.arxiv_2102_03486.coloredTotalAtLeast`,
  `Papers.arxiv_2102_03486.coloredTotalAtLeast_def`,
  `Papers.arxiv_2102_03486.coloredTotalAtLeast_zero_right`,
  `Papers.arxiv_2102_03486.coloredTotalAtLeast_eq_zero_of_lt`,
  `Papers.arxiv_2102_03486.coloredTotalAtLeast_congr`,
  `Papers.arxiv_2102_03486.coloredTotalAtLeast_const_one`.
- Insertion-erasure bijection and master sum identity:
  `Papers.arxiv_2102_03486.coloredPartitionInsertRepEquiv`,
  `Papers.arxiv_2102_03486.coloredPartitionInsertRepEquiv_apply_parts`,
  `Papers.arxiv_2102_03486.coloredPartitionInsertRepEquiv_symm_apply_parts`,
  `Papers.arxiv_2102_03486.coloredTotalAtLeast_eq_sum`.

## Source correspondence

Source file: `main.tex`
(`arXiv:2102.03486`, submitted 2021-02-05, updated 2021-03-04):
- Section 3: general at-least-`k` counts `g_k(Λ)` and `G_k(n)` (`coloredAtLeast`,
  `coloredTotalAtLeast`) and the master insertion-erasure identity (`coloredTotalAtLeast_eq_sum`).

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

private lemma count_mul_fst_le {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (p : ℕ × ℕ) :
    Λ.parts.count p * p.1 ≤ n := by
  have hle : Multiset.replicate (Λ.parts.count p) p ≤ Λ.parts :=
    replicate_le_of_le_count le_rfl
  have hsum := congrArg (fun s : Multiset (ℕ × ℕ) ↦ (s.map Prod.fst).sum)
    (Multiset.add_sub_cancel hle)
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    smul_eq_mul, Λ.parts_sum] at hsum
  omega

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

/-! ### General Colored At-Least-`k` Occurrences -/

/-- Number `g_k(Λ)` of colored parts `(m, c)` occurring at least `k` times in `Λ`. -/
def coloredAtLeast {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (k : ℕ) : ℕ :=
  (Λ.parts.toFinset.filter fun p ↦ k ≤ Λ.parts.count p).card

/-- Definitional unfolding of `Papers.arxiv_2102_03486.coloredAtLeast`. -/
theorem coloredAtLeast_def {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (k : ℕ) :
    coloredAtLeast Λ k = (Λ.parts.toFinset.filter fun p ↦ k ≤ Λ.parts.count p).card :=
  rfl

/-- Every colored partition of `0` has `coloredAtLeast Λ k = 0`. -/
@[simp, grind =] theorem coloredAtLeast_zero_n {α : ℕ → ℕ} (Λ : ColoredPartition α 0)
    (k : ℕ) : coloredAtLeast Λ k = 0 := by
  rw [coloredAtLeast_def, ColoredPartition.eq_empty Λ, ColoredPartition.empty_parts]
  simp

/-- At `k = 0`, `coloredAtLeast Λ 0` counts all distinct colored parts in `Λ.parts`. -/
@[simp, grind =] theorem coloredAtLeast_zero_right {α : ℕ → ℕ} {n : ℕ}
    (Λ : ColoredPartition α n) : coloredAtLeast Λ 0 = Λ.parts.toFinset.card := by
  simp [coloredAtLeast_def]

/-- If `n < k`, no colored part of `Λ : ColoredPartition α n` can appear `k` times. -/
theorem coloredAtLeast_eq_zero_of_lt {α : ℕ → ℕ} {n k : ℕ} (Λ : ColoredPartition α n)
    (h : n < k) : coloredAtLeast Λ k = 0 := by
  rw [coloredAtLeast_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  rw [Multiset.mem_toFinset] at hp
  have hmul := count_mul_fst_le Λ p
  have hpos := Λ.parts_pos hp
  have hcnt : Λ.parts.count p ≤ n := (Nat.le_mul_of_pos_right _ hpos).trans hmul
  omega

/-- Range-sum decomposition of `coloredAtLeast` for `1 ≤ k`, summing over part sizes
`m ∈ Finset.Icc 1 (n / k)` and colors `c ∈ Finset.range (α m)`. -/
theorem coloredAtLeast_eq_sum_range {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n)
    {k : ℕ} (hk : 1 ≤ k) :
    coloredAtLeast Λ k =
      ∑ m ∈ Finset.Icc 1 (n / k), ∑ c ∈ Finset.range (α m),
        if k ≤ Λ.parts.count (m, c) then 1 else 0 := by
  rw [coloredAtLeast_def]
  have hsigma :
      (∑ m ∈ Finset.Icc 1 (n / k), ∑ c ∈ Finset.range (α m),
          if k ≤ Λ.parts.count (m, c) then 1 else 0) =
        (((Finset.Icc 1 (n / k)).sigma fun m ↦ Finset.range (α m)).filter
          fun p ↦ k ≤ Λ.parts.count (p.1, p.2)).card := by
    simp_rw [Finset.card_filter, Finset.sum_sigma']
  rw [hsigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp
    have hmul := count_mul_fst_le Λ p
    have hdiv : p.1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr <| by
      calc p.1 * k = k * p.1 := mul_comm p.1 k
        _ ≤ Λ.parts.count p * p.1 := Nat.mul_le_mul_right p.1 hp.2
        _ ≤ n := hmul
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Λ.parts_pos hp.1, hdiv⟩,
        Finset.mem_range.mpr (Λ.parts_color hp.1)⟩, hp.2⟩
  · intro p₁ _ p₂ _ heq
    have h1 := congrArg Sigma.fst heq
    have h2 := congrArg Sigma.snd heq
    exact Prod.ext h1 h2
  · rintro ⟨m, c⟩ hm
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hm
    have hpos : 0 < Λ.parts.count (m, c) := lt_of_lt_of_le hk hm.2
    exact ⟨(m, c), Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hpos), hm.2⟩, rfl⟩

/-- Bridge between `coloredAtLeast` for `α = fun _ ↦ 1` and `ordAtLeast` along
`coloredPartitionConstOneEquiv`. -/
theorem coloredAtLeast_constOneEquiv {n : ℕ} (Λ : ColoredPartition (fun _ ↦ 1) n) (k : ℕ) :
    coloredAtLeast Λ k = ordAtLeast (coloredPartitionConstOneEquiv n Λ) k := by
  rw [coloredAtLeast_def, ordAtLeast_def, coloredPartitionConstOneEquiv_apply_parts]
  have hzero : ∀ p ∈ Λ.parts, p.2 = 0 := fun p hp ↦ Nat.lt_one_iff.mp (Λ.parts_color hp)
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp ⊢
    have hp0 : p.2 = 0 := hzero p hp.1
    refine ⟨Multiset.mem_map_of_mem Prod.fst hp.1, ?_⟩
    rw [count_map_fst_eq_count_zero hzero p.1]
    simpa [← hp0] using hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp₁ hp₂
    exact Prod.ext heq ((hzero p₁ hp₁.1).trans (hzero p₂ hp₂.1).symm)
  · intro m hm
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_map] at hm
    obtain ⟨⟨p, hp_mem, hp1⟩, hm_cnt⟩ := hm
    have hp0 : p.2 = 0 := hzero p hp_mem
    have hm_mem : (m, 0) ∈ Λ.parts := by
      have hp_eq : p = (m, 0) := Prod.ext hp1 hp0
      rwa [← hp_eq]
    rw [count_map_fst_eq_count_zero hzero m] at hm_cnt
    exact ⟨(m, 0), Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hm_mem, hm_cnt⟩, rfl⟩

/-- Congruence of `coloredAtLeast`: colored partitions with identical `.parts` multisets have the
same count of parts occurring at least `k` times regardless of the ambient color bounds `α, β`. -/
theorem coloredAtLeast_congr {α β : ℕ → ℕ} {n₁ n₂ : ℕ}
    {Λ₁ : ColoredPartition α n₁} {Λ₂ : ColoredPartition β n₂}
    (h : Λ₁.parts = Λ₂.parts) (k : ℕ) :
    coloredAtLeast Λ₁ k = coloredAtLeast Λ₂ k := by
  rw [coloredAtLeast_def, coloredAtLeast_def, h]

/-- Total count `G_k(n)` of colored parts occurring at least `k` times across all `α`-colored
partitions of `n`. -/
noncomputable def coloredTotalAtLeast (α : ℕ → ℕ) (k n : ℕ) : ℕ :=
  ∑ Λ : ColoredPartition α n, coloredAtLeast Λ k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.coloredTotalAtLeast`. -/
theorem coloredTotalAtLeast_def (α : ℕ → ℕ) (k n : ℕ) :
    coloredTotalAtLeast α k n = ∑ Λ : ColoredPartition α n, coloredAtLeast Λ k :=
  rfl

/-- At `n = 0`, `coloredTotalAtLeast α k 0 = 0`. -/
@[simp, grind =] theorem coloredTotalAtLeast_zero_right (α : ℕ → ℕ) (k : ℕ) :
    coloredTotalAtLeast α k 0 = 0 := by
  simp [coloredTotalAtLeast_def]

/-- If `n < k`, then `coloredTotalAtLeast α k n = 0`. -/
theorem coloredTotalAtLeast_eq_zero_of_lt {α : ℕ → ℕ} {k n : ℕ} (h : n < k) :
    coloredTotalAtLeast α k n = 0 := by
  rw [coloredTotalAtLeast_def]
  exact Finset.sum_eq_zero fun Λ _ ↦ coloredAtLeast_eq_zero_of_lt Λ h

/-- Congruence of `coloredTotalAtLeast`: depends only on `α m` for `1 ≤ m ≤ n`. -/
theorem coloredTotalAtLeast_congr {α β : ℕ → ℕ} {k n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → α m = β m) :
    coloredTotalAtLeast α k n = coloredTotalAtLeast β k n :=
  Fintype.sum_equiv (coloredPartitionCongr h) _ _ fun Λ ↦
    coloredAtLeast_congr (Λ₁ := Λ) (Λ₂ := coloredPartitionCongr h Λ) rfl k

/-- Bridge to ordinary partitions: at `α = fun _ ↦ 1`, `coloredTotalAtLeast` equals
`ordTotalAtLeast`. -/
theorem coloredTotalAtLeast_const_one (k n : ℕ) :
    coloredTotalAtLeast (fun _ ↦ 1) k n = ordTotalAtLeast k n :=
  Fintype.sum_equiv (coloredPartitionConstOneEquiv n) _ _ fun Λ ↦
    coloredAtLeast_constOneEquiv Λ k

/-- Master insertion-erasure equivalence: for `1 ≤ m`, `1 ≤ k`, `c < α m`, and `m * k ≤ n`,
`α`-colored partitions of `n` in which `(m, c)` occurs at least `k` times correspond bijectively
to `α`-colored partitions of `n - m * k` via erasing/inserting `k` copies of `(m, c)`. -/
def coloredPartitionInsertRepEquiv (α : ℕ → ℕ) {n m k c : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hc : c < α m) (hmk : m * k ≤ n) :
    {Λ : ColoredPartition α n // k ≤ Λ.parts.count (m, c)} ≃
      ColoredPartition α (n - m * k) where
  toFun Λ :=
    { parts := Λ.1.parts - Multiset.replicate k (m, c)
      parts_pos hp := Λ.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self ..) hp)
      parts_color hp := Λ.1.parts_color (Multiset.mem_of_le (Multiset.sub_le_self ..) hp)
      parts_sum := by
        have hle : Multiset.replicate k (m, c) ≤ Λ.1.parts := replicate_le_of_le_count Λ.2
        have hsum := congrArg (fun s : Multiset (ℕ × ℕ) ↦ (s.map Prod.fst).sum)
          (Multiset.add_sub_cancel hle)
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
          Multiset.sum_replicate, smul_eq_mul, Λ.1.parts_sum, mul_comm k m] at hsum
        omega }
  invFun Λ' :=
    ⟨{ parts := Multiset.replicate k (m, c) + Λ'.parts
       parts_pos hp := (Multiset.mem_add.mp hp).elim
         (fun h ↦ by rw [(Multiset.mem_replicate.mp h).2]; exact hm) Λ'.parts_pos
       parts_color hp := (Multiset.mem_add.mp hp).elim
         (fun h ↦ by rw [(Multiset.mem_replicate.mp h).2]; exact hc) Λ'.parts_color
       parts_sum := by
         simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
           Multiset.sum_replicate, smul_eq_mul, Λ'.parts_sum]
         rw [mul_comm, Nat.add_sub_of_le hmk] },
     by
       dsimp only
       let s : Multiset (ℕ × ℕ) := Λ'.parts
       change k ≤ (Multiset.replicate k (m, c) + s).count (m, c)
       rw [← Nat.sub_add_cancel hk, Multiset.replicate_succ, Multiset.cons_add,
         Multiset.count_cons_self]
       simp⟩
  left_inv Λ := by
    ext1; ext1; dsimp only; rw [Multiset.add_comm]
    exact Multiset.add_sub_cancel (replicate_le_of_le_count Λ.2)
  right_inv Λ' := by
    ext1; dsimp only
    exact add_tsub_cancel_left (Multiset.replicate k (m, c)) Λ'.parts

/-- Parts multiset of the image under `coloredPartitionInsertRepEquiv`. -/
@[simp] theorem coloredPartitionInsertRepEquiv_apply_parts (α : ℕ → ℕ) {n m k c : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hc : c < α m) (hmk : m * k ≤ n)
    (Λ : {Λ : ColoredPartition α n // k ≤ Λ.parts.count (m, c)}) :
    (coloredPartitionInsertRepEquiv α hm hk hc hmk Λ).parts =
      Λ.1.parts - Multiset.replicate k (m, c) :=
  rfl

/-- Parts multiset of the image under `(coloredPartitionInsertRepEquiv ...).symm`. -/
@[simp] theorem coloredPartitionInsertRepEquiv_symm_apply_parts (α : ℕ → ℕ) {n m k c : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hc : c < α m) (hmk : m * k ≤ n)
    (Λ' : ColoredPartition α (n - m * k)) :
    ((coloredPartitionInsertRepEquiv α hm hk hc hmk).symm Λ').1.parts =
      Multiset.replicate k (m, c) + Λ'.parts :=
  rfl

/-- Master sum formula for colored at-least-`k` occurrences: for every `α : ℕ → ℕ`, `1 ≤ k`,
and `n : ℕ`, `coloredTotalAtLeast α k n` equals
`∑ m ∈ Finset.Icc 1 (n / k), α m * weightedPartitionCount α (n - m * k)`. -/
theorem coloredTotalAtLeast_eq_sum (α : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    coloredTotalAtLeast α k n =
      ∑ m ∈ Finset.Icc 1 (n / k), α m * weightedPartitionCount α (n - m * k) := by
  rw [coloredTotalAtLeast_def]
  simp_rw [coloredAtLeast_eq_sum_range _ hk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hmk : m * k ≤ n := (Nat.le_div_iff_mul_le hk).mp hm.2
  rw [Finset.sum_comm]
  calc (∑ c ∈ Finset.range (α m), ∑ Λ : ColoredPartition α n,
          if k ≤ Λ.parts.count (m, c) then 1 else 0)
      = ∑ c ∈ Finset.range (α m),
          Fintype.card {Λ : ColoredPartition α n // k ≤ Λ.parts.count (m, c)} := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Fintype.card_subtype, Finset.card_filter]
    _ = ∑ c ∈ Finset.range (α m), weightedPartitionCount α (n - m * k) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [Finset.mem_range] at hc
        rw [Fintype.card_congr (coloredPartitionInsertRepEquiv α hm.1 hk hc hmk),
          card_coloredPartition]
    _ = α m * weightedPartitionCount α (n - m * k) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end Papers.arxiv_2102_03486
