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

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Odd-Part and Distinct-Part Colored Partition Counts and Generating Series

Formalization of the counting functions, $b = 1$ bridges, formal infinite product identities, and
the $b$-colored extension of Euler's odd-equals-distinct theorem from Section 4 (``)
of Hartosh Singh Bal and Gaurav Bhatnagar, *Stanley--Elder--Fine theorems for colored partitions*
(`arXiv:2102.03486`, revised 2021-03-04).

## Main declarations

- $b$-colored odd-part partitions and counts (`Combinatorics.ColoredPartition`):
  - `Papers.arxiv_2102_03486.oddColorBounds`,
    `Papers.arxiv_2102_03486.odd_of_mem_oddColorBounds`,
    `Papers.arxiv_2102_03486.bOddCount`.
- $b$-colored distinct-part partitions and counts (`Combinatorics.ColoredPartition`):
  - `Papers.arxiv_2102_03486.IsDistinctColored`,
    `Papers.arxiv_2102_03486.distinctColoredPartitions`,
    `Papers.arxiv_2102_03486.bDistinctCount`.
- Specializations and bridges at $b = 1$ (`Nat.Partition.odds`, `Nat.Partition.distincts`):
  - `Papers.arxiv_2102_03486.bOddOneEquiv`,
    `Papers.arxiv_2102_03486.bOddCount_one`,
    `Papers.arxiv_2102_03486.distinctColoredOneEquiv`,
    `Papers.arxiv_2102_03486.bDistinctCount_one`.
- Formal generating series, infinite products, and $b$-colored Euler ODD=DISTINCT:
  - `Papers.arxiv_2102_03486.distinctColoredSeries`,
    `Papers.arxiv_2102_03486.coeff_distinctColoredSeries_eq_coeff_prod`,
    `Papers.arxiv_2102_03486.hasProd_distinctColoredSeries`,
    `Papers.arxiv_2102_03486.distinctColoredSeries_eq_tprod`,
    `Papers.arxiv_2102_03486.distinctColoredSeries_const_eq_pow_one`,
    `Papers.arxiv_2102_03486.weightedPartitionSeries_oddColorBounds_eq_pow_one`.
  - Generating series equality, odd product, and $b$-colored Euler ODD=DISTINCT:
  `Papers.arxiv_2102_03486.distinctColoredSeries_const_eq_weightedPartitionSeries_oddColorBounds`
    together with `Papers.arxiv_2102_03486.hasProd_weightedPartitionSeries_oddColorBounds`,
    `Papers.arxiv_2102_03486.tprod_one_add_X_pow_eq_tprod_inv_one_sub_X_pow_odd`, and
    `Papers.arxiv_2102_03486.bDistinctCount_eq_bOddCount`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.03486`, revised 2021-03-04):
- Section 4 (``, `lines 497-501`):
  - Infinite product (`line 500`):
    `Papers.arxiv_2102_03486.tprod_one_add_X_pow_eq_tprod_inv_one_sub_X_pow_odd`.
  - $b$-colored Euler ODD=DISTINCT (`lines 498-500`):
    `Papers.arxiv_2102_03486.bDistinctCount_eq_bOddCount`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03486

open Combinatorics
open scoped PowerSeries PowerSeries.WithPiTopology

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

private lemma sigma_pair_inj {α : ℕ → ℕ} {N : ℕ} :
    Function.Injective (fun p : (k : Fin N) × Fin (α (k.val + 1)) ↦ (p.1.val + 1, p.2.val)) := by
  intro p₁ p₂ hp
  obtain ⟨h1, h2⟩ := Prod.mk.inj hp
  have hk : p₁.1 = p₂.1 := Fin.ext (by omega)
  cases p₁; cases p₂
  simp only at hk
  subst hk
  exact congrArg (Sigma.mk _) (Fin.ext h2)

/-! ### Part 1: b-Colored Odd-Part Partitions -/

/-- Color multiplicity sequence restricting parts to odd sizes with `b` colors each. -/
def oddColorBounds (b m : ℕ) : ℕ :=
  if Odd m then b else 0

/-- Definitional unfolding of `Papers.arxiv_2102_03486.oddColorBounds`. -/
theorem oddColorBounds_def (b m : ℕ) :
    oddColorBounds b m = if Odd m then b else 0 :=
  rfl

/-- At `m = 0`, `oddColorBounds b 0 = 0`. -/
@[simp, grind =] theorem oddColorBounds_zero (b : ℕ) :
    oddColorBounds b 0 = 0 := by
  simp [oddColorBounds_def]

/-- At `b = 0`, `oddColorBounds 0 m = 0`. -/
@[simp, grind =] theorem oddColorBounds_zero_left (m : ℕ) :
    oddColorBounds 0 m = 0 := by
  simp [oddColorBounds_def]

/-- On odd numbers `2 * j + 1`, `oddColorBounds b (2 * j + 1) = b`. -/
@[simp, grind =] theorem oddColorBounds_two_mul_add_one (b j : ℕ) :
    oddColorBounds b (2 * j + 1) = b := by
  simp [oddColorBounds_def]

/-- On even numbers `2 * j`, `oddColorBounds b (2 * j) = 0`. -/
@[simp, grind =] theorem oddColorBounds_two_mul (b j : ℕ) :
    oddColorBounds b (2 * j) = 0 := by
  simp [oddColorBounds_def]

/-- Evaluation of `oddColorBounds b m` when `Odd m`. -/
theorem oddColorBounds_of_odd {b m : ℕ} (hm : Odd m) :
    oddColorBounds b m = b := by
  rw [oddColorBounds_def, ite_eq_left hm]

/-- Evaluation of `oddColorBounds b m` when `Even m`. -/
theorem oddColorBounds_of_even {b m : ℕ} (hm : Even m) :
    oddColorBounds b m = 0 := by
  rw [oddColorBounds_def, ite_eq_right (Nat.not_odd_iff_even.mpr hm)]

/-- Every part occurring in a colored partition with bounds `oddColorBounds b` has odd size. -/
theorem odd_of_mem_oddColorBounds {b n : ℕ} {Λ : ColoredPartition (oddColorBounds b) n}
    {p : ℕ × ℕ} (hp : p ∈ Λ.parts) : Odd p.1 := by
  have hc := Λ.parts_color hp
  rw [oddColorBounds_def] at hc
  by_contra hnot
  rw [ite_eq_right hnot] at hc
  exact Nat.not_lt_zero p.2 hc

/-- Number `h(n)` of `b`-colored partitions of `n` into odd parts. -/
noncomputable def bOddCount (b n : ℕ) : ℕ :=
  weightedPartitionCount (oddColorBounds b) n

/-- Definitional unfolding of `Papers.arxiv_2102_03486.bOddCount`. -/
theorem bOddCount_def (b n : ℕ) :
    bOddCount b n = weightedPartitionCount (oddColorBounds b) n :=
  rfl

/-- At `n = 0`, `bOddCount b 0 = 1`. -/
@[simp, grind =] theorem bOddCount_zero_right (b : ℕ) :
    bOddCount b 0 = 1 := by
  rw [bOddCount_def, weightedPartitionCount_zero]

/-- At `b = 0`, `bOddCount 0 n` is `1` at `n = 0` and `0` otherwise. -/
@[simp, grind =] theorem bOddCount_zero_left (n : ℕ) :
    bOddCount 0 n = if n = 0 then 1 else 0 := by
  rw [bOddCount_def, weightedPartitionCount_congr (β := fun _ ↦ 0) (fun _ _ _ ↦ by simp),
    weightedPartitionCount_zero_fun]

/-- At `n = 1`, `bOddCount b 1 = b`. -/
@[simp, grind =] theorem bOddCount_one_right (b : ℕ) :
    bOddCount b 1 = b := by
  rw [bOddCount_def, weightedPartitionCount_one, oddColorBounds_of_odd odd_one]

/-! ### Part 2: b-Colored Distinct-Part Partitions -/

/-- Predicate asserting that all colored parts in `Λ : ColoredPartition α n` are distinct
(differently colored parts of the same size are considered distinct). -/
def IsDistinctColored {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) : Prop :=
  Λ.parts.Nodup

/-- Definitional unfolding of `Papers.arxiv_2102_03486.IsDistinctColored`. -/
theorem isDistinctColored_def {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) :
    IsDistinctColored Λ = Λ.parts.Nodup :=
  rfl

/-- Equivalence characterization of `IsDistinctColored`. -/
@[simp, grind =] theorem isDistinctColored_iff {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) :
    IsDistinctColored Λ ↔ Λ.parts.Nodup :=
  Iff.rfl

/-- Decidability of `IsDistinctColored`. -/
instance instDecidablePredIsDistinctColored (α : ℕ → ℕ) (n : ℕ) :
    DecidablePred (IsDistinctColored (α := α) (n := n)) :=
  fun Λ ↦ inferInstanceAs (Decidable Λ.parts.Nodup)

/-- The empty colored partition of `0` has distinct parts. -/
theorem isDistinctColored_empty (α : ℕ → ℕ) :
    IsDistinctColored (ColoredPartition.empty α) := by
  simp [isDistinctColored_iff]

/-- Finite set of all `α`-colored partitions of `n` into distinct colored parts. -/
noncomputable def distinctColoredPartitions (α : ℕ → ℕ) (n : ℕ) : Finset (ColoredPartition α n) :=
  Finset.univ.filter (fun Λ ↦ Λ.parts.Nodup)

/-- Definitional unfolding of `Papers.arxiv_2102_03486.distinctColoredPartitions`. -/
theorem distinctColoredPartitions_def (α : ℕ → ℕ) (n : ℕ) :
    distinctColoredPartitions α n =
      Finset.univ.filter (fun Λ : ColoredPartition α n ↦ Λ.parts.Nodup) :=
  rfl

/-- Membership characterization for `distinctColoredPartitions`. -/
@[simp, grind =] theorem mem_distinctColoredPartitions {α : ℕ → ℕ} {n : ℕ}
    {Λ : ColoredPartition α n} :
    Λ ∈ distinctColoredPartitions α n ↔ Λ.parts.Nodup := by
  simp [distinctColoredPartitions_def]

/-- Membership characterization for `distinctColoredPartitions` via `IsDistinctColored`. -/
theorem mem_distinctColoredPartitions_iff {α : ℕ → ℕ} {n : ℕ}
    {Λ : ColoredPartition α n} :
    Λ ∈ distinctColoredPartitions α n ↔ IsDistinctColored Λ := by
  rw [mem_distinctColoredPartitions, isDistinctColored_iff]

/-- At `n = 0`, `distinctColoredPartitions α 0` is the singleton `{ColoredPartition.empty α}`. -/
@[simp, grind =] theorem distinctColoredPartitions_zero (α : ℕ → ℕ) :
    distinctColoredPartitions α 0 = {ColoredPartition.empty α} := by
  ext Λ
  rw [mem_distinctColoredPartitions, Finset.mem_singleton]
  constructor
  · intro _; exact ColoredPartition.eq_empty Λ
  · intro h; subst h; simp

/-- Number of `b`-colored partitions of `n` into distinct colored parts. -/
noncomputable def bDistinctCount (b n : ℕ) : ℕ :=
  (distinctColoredPartitions (fun _ ↦ b) n).card

/-- Definitional unfolding of `Papers.arxiv_2102_03486.bDistinctCount`. -/
theorem bDistinctCount_def (b n : ℕ) :
    bDistinctCount b n = (distinctColoredPartitions (fun _ ↦ b) n).card :=
  rfl

/-- At `n = 0`, `bDistinctCount b 0 = 1`. -/
@[simp, grind =] theorem bDistinctCount_zero_right (b : ℕ) :
    bDistinctCount b 0 = 1 := by
  simp [bDistinctCount_def]

/-- At `b = 0`, `bDistinctCount 0 n` is `1` at `n = 0` and `0` otherwise. -/
@[simp, grind =] theorem bDistinctCount_zero_left (n : ℕ) :
    bDistinctCount 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ k =>
    rw [bDistinctCount_def, ite_eq_right (Nat.succ_ne_zero k), distinctColoredPartitions_def,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro Λ _
    exfalso
    have hsum := Λ.parts_sum
    have hnil : Λ.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun p hp ↦
      Nat.not_lt_zero p.2 (Λ.parts_color hp)
    rw [hnil, Multiset.map_zero, Multiset.sum_zero] at hsum
    omega

/-! ### Part 3: Bridges at b = 1, Generating Products, and b-Colored Euler ODD=DISTINCT -/

/-- Canonical equivalence between `1`-colored odd-part partitions
`ColoredPartition (oddColorBounds 1) n` and ordinary odd-part integer partitions
`Nat.Partition.odds n`. -/
def bOddOneEquiv (n : ℕ) :
    ColoredPartition (oddColorBounds 1) n ≃ Nat.Partition.odds n where
  toFun Λ :=
    ⟨{ parts := Λ.parts.map Prod.fst
       parts_pos := fun hm ↦ by
         obtain ⟨_, hp, rfl⟩ := Multiset.mem_map.mp hm
         exact Λ.parts_pos hp
       parts_sum := Λ.parts_sum },
     by
       simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
         Finset.mem_univ, true_and]
       intro i hi
       obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hi
       exact Nat.not_even_iff_odd.mpr (odd_of_mem_oddColorBounds hp)⟩
  invFun p :=
    { parts := p.1.parts.map (·, 0)
      parts_pos := fun hm ↦ by
        obtain ⟨_, hk, rfl⟩ := Multiset.mem_map.mp hm
        exact p.1.parts_pos hk
      parts_color := fun hp ↦ by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hp
        have hodd : Odd i := by
          have hp' := p.2
          simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
            Finset.mem_univ, true_and] at hp'
          exact Nat.not_even_iff_odd.mp (hp' i hi)
        rw [oddColorBounds_of_odd hodd]
        exact zero_lt_one
      parts_sum := by simp [p.1.parts_sum] }
  left_inv Λ := by
    ext1
    change (Λ.parts.map Prod.fst).map (·, 0) = Λ.parts
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' Λ.parts]
    refine Multiset.map_congr rfl fun p hp ↦ ?_
    have h0 : p.2 = 0 := by
      have hc := Λ.parts_color hp
      rw [oddColorBounds_of_odd (odd_of_mem_oddColorBounds hp)] at hc
      exact Nat.lt_one_iff.mp hc
    exact Prod.ext rfl h0.symm
  right_inv p := by
    ext1; ext1
    change (p.1.parts.map (·, 0)).map Prod.fst = p.1.parts
    rw [Multiset.map_map]
    simp

@[simp] theorem bOddOneEquiv_apply_parts (n : ℕ) (Λ : ColoredPartition (oddColorBounds 1) n) :
    (bOddOneEquiv n Λ).1.parts = Λ.parts.map Prod.fst :=
  rfl

@[simp] theorem bOddOneEquiv_symm_apply_parts (n : ℕ) (p : Nat.Partition.odds n) :
    ((bOddOneEquiv n).symm p).parts = p.1.parts.map (·, 0) :=
  rfl

/-- Bridge at `b = 1`: `bOddCount 1 n = (Nat.Partition.odds n).card`. -/
theorem bOddCount_one (n : ℕ) :
    bOddCount 1 n = (Nat.Partition.odds n).card := by
  rw [bOddCount_def, ← card_coloredPartition, ← Fintype.card_coe]
  exact Fintype.card_congr (bOddOneEquiv n)

/-- Canonical equivalence between `1`-colored distinct-part partitions
`distinctColoredPartitions (fun _ ↦ 1) n` and ordinary distinct-part integer partitions
`Nat.Partition.distincts n`. -/
def distinctColoredOneEquiv (n : ℕ) :
    distinctColoredPartitions (fun _ ↦ 1) n ≃ Nat.Partition.distincts n where
  toFun Λ :=
    ⟨coloredPartitionConstOneEquiv n Λ.1, by
      simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
        coloredPartitionConstOneEquiv_apply_parts]
      have hnodup : Λ.1.parts.Nodup := mem_distinctColoredPartitions.mp Λ.2
      refine (Multiset.nodup_map_iff_of_inj_on ?_).mpr hnodup
      intro p hp q hq hpq
      have hp0 : p.2 = 0 := Nat.lt_one_iff.mp (Λ.1.parts_color hp)
      have hq0 : q.2 = 0 := Nat.lt_one_iff.mp (Λ.1.parts_color hq)
      exact Prod.ext hpq (hp0.trans hq0.symm)⟩
  invFun p :=
    ⟨(coloredPartitionConstOneEquiv n).symm p.1, by
      rw [mem_distinctColoredPartitions, coloredPartitionConstOneEquiv_symm_apply_parts]
      have hnodup : p.1.parts.Nodup := by
        simpa [Nat.Partition.distincts] using p.2
      exact hnodup.map fun _ _ h ↦ (Prod.mk.inj h).1⟩
  left_inv Λ := Subtype.ext ((coloredPartitionConstOneEquiv n).left_inv Λ.1)
  right_inv p := Subtype.ext ((coloredPartitionConstOneEquiv n).right_inv p.1)

@[simp] theorem distinctColoredOneEquiv_apply_parts (n : ℕ)
    (Λ : distinctColoredPartitions (fun _ ↦ 1) n) :
    (distinctColoredOneEquiv n Λ).1.parts = Λ.1.parts.map Prod.fst :=
  rfl

@[simp] theorem distinctColoredOneEquiv_symm_apply_parts (n : ℕ)
    (p : Nat.Partition.distincts n) :
    ((distinctColoredOneEquiv n).symm p).1.parts = p.1.parts.map (·, 0) :=
  rfl

/-- Bridge at `b = 1`: `bDistinctCount 1 n = (Nat.Partition.distincts n).card`. -/
theorem bDistinctCount_one (n : ℕ) :
    bDistinctCount 1 n = (Nat.Partition.distincts n).card := by
  rw [bDistinctCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (distinctColoredOneEquiv n)

/-- Formal generating series $\sum_{n \ge 0} d_\alpha(n) X^n$ of `α`-colored partitions with
distinct colored parts over any semiring `R`. -/
noncomputable def distinctColoredSeries (R : Type*) [Semiring R] (α : ℕ → ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((distinctColoredPartitions α n).card : R)

/-- Definitional unfolding of `Papers.arxiv_2102_03486.distinctColoredSeries`. -/
theorem distinctColoredSeries_def (R : Type*) [Semiring R] (α : ℕ → ℕ) :
    distinctColoredSeries R α =
      PowerSeries.mk fun n ↦ ((distinctColoredPartitions α n).card : R) :=
  rfl

/-- The `n`-th coefficient of `distinctColoredSeries R α` equals
`((distinctColoredPartitions α n).card : R)`. -/
@[simp, grind =] theorem coeff_distinctColoredSeries (R : Type*) [Semiring R] (α : ℕ → ℕ)
    (n : ℕ) :
    PowerSeries.coeff n (distinctColoredSeries R α) =
      ((distinctColoredPartitions α n).card : R) :=
  PowerSeries.coeff_mk n _

/-- At constant color bound `fun _ ↦ b`, the `n`-th coefficient of `distinctColoredSeries` is
`bDistinctCount b n`. -/
theorem coeff_distinctColoredSeries_const (R : Type*) [Semiring R] (b n : ℕ) :
    PowerSeries.coeff n (distinctColoredSeries R (fun _ ↦ b)) = (bDistinctCount b n : R) := by
  rw [coeff_distinctColoredSeries, bDistinctCount_def]

/-- The constant coefficient of `distinctColoredSeries R α` is `1`. -/
@[simp, grind =] theorem constantCoeff_distinctColoredSeries (R : Type*) [Semiring R]
    (α : ℕ → ℕ) :
    PowerSeries.constantCoeff (distinctColoredSeries R α) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_distinctColoredSeries,
    distinctColoredPartitions_zero, Finset.card_singleton, Nat.cast_one]

private noncomputable def distinctColoredEquivSubsets (α : ℕ → ℕ) {n N : ℕ} (hn : n ≤ N) :
    distinctColoredPartitions α n ≃
      {t : Finset ((k : Fin N) × Fin (α (k.val + 1))) // ∑ p ∈ t, (p.1.val + 1) = n} where
  toFun Λ :=
    let t : Finset ((k : Fin N) × Fin (α (k.val + 1))) :=
      Finset.univ.filter fun p ↦ (p.1.val + 1, p.2.val) ∈ Λ.1.parts
    have hmap : t.val.map (fun p ↦ (p.1.val + 1, p.2.val)) = Λ.1.parts := by
      refine (Multiset.Nodup.ext (t.nodup.map sigma_pair_inj)
        (mem_distinctColoredPartitions.mp Λ.2)).mpr fun q ↦ ?_
      rw [Multiset.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp hp).2
      · intro hq
        have h1 := Λ.1.parts_pos hq
        have hN : q.1 ≤ N := (Λ.1.le_of_mem_parts hq).trans hn
        let p : (k : Fin N) × Fin (α (k.val + 1)) :=
          ⟨⟨q.1 - 1, by omega⟩, ⟨q.2, by simpa [Nat.sub_add_cancel h1] using Λ.1.parts_color hq⟩⟩
        have hpq : (p.1.val + 1, p.2.val) = q := Prod.ext (Nat.sub_add_cancel h1) rfl
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq.symm ▸ hq⟩, hpq⟩
    ⟨t, by
      have hsum := congrArg (fun s : Multiset (ℕ × ℕ) ↦ (s.map Prod.fst).sum) hmap
      rw [Multiset.map_map, Λ.1.parts_sum] at hsum
      exact hsum⟩
  invFun t :=
    ⟨{ parts := t.1.val.map fun p ↦ (p.1.val + 1, p.2.val)
       parts_pos := fun hp ↦ by
         obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hp
         exact Nat.succ_pos _
       parts_color := fun hp ↦ by
         obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hp
         exact p.2.isLt
       parts_sum := by
         rw [Multiset.map_map]
         exact t.2 },
     mem_distinctColoredPartitions.mpr (t.1.nodup.map sigma_pair_inj)⟩
  left_inv Λ := by
    ext1; ext1
    change (Finset.univ.filter fun p : (k : Fin N) × Fin (α (k.val + 1)) ↦
      (p.1.val + 1, p.2.val) ∈ Λ.1.parts).val.map (fun p ↦ (p.1.val + 1, p.2.val)) = Λ.1.parts
    refine (Multiset.Nodup.ext (Finset.nodup _ |>.map sigma_pair_inj)
      (mem_distinctColoredPartitions.mp Λ.2)).mpr fun q ↦ ?_
    rw [Multiset.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2
    · intro hq
      have h1 := Λ.1.parts_pos hq
      have hN : q.1 ≤ N := (Λ.1.le_of_mem_parts hq).trans hn
      let p : (k : Fin N) × Fin (α (k.val + 1)) :=
        ⟨⟨q.1 - 1, by omega⟩, ⟨q.2, by simpa [Nat.sub_add_cancel h1] using Λ.1.parts_color hq⟩⟩
      have hpq : (p.1.val + 1, p.2.val) = q := Prod.ext (Nat.sub_add_cancel h1) rfl
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq.symm ▸ hq⟩, hpq⟩
  right_inv t := by
    ext1; ext p₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_map, Finset.mem_val]
    exact ⟨fun ⟨p, hp, h⟩ ↦ sigma_pair_inj h ▸ hp, fun hp ↦ ⟨p₀, hp, rfl⟩⟩

/-- Finite-cutoff product expansion for `distinctColoredSeries`: for `n ≤ N`, the `n`-th
coefficient of `distinctColoredSeries R α` equals the `n`-th coefficient of
`∏ m ∈ Finset.range N, (1 + X ^ (m + 1)) ^ α (m + 1)`. -/
theorem coeff_distinctColoredSeries_eq_coeff_prod (R : Type*) [CommSemiring R] (α : ℕ → ℕ)
    {n N : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (distinctColoredSeries R α) =
      PowerSeries.coeff n
        (∏ m ∈ Finset.range N, (1 + (PowerSeries.X : R⟦X⟧) ^ (m + 1)) ^ α (m + 1)) := by
  let ι := (k : Fin N) × Fin (α (k.val + 1))
  have hprod :
      (∏ m ∈ Finset.range N, (1 + (PowerSeries.X : R⟦X⟧) ^ (m + 1)) ^ α (m + 1)) =
        ∑ t : Finset ι, (PowerSeries.X : R⟦X⟧) ^ (∑ p ∈ t, (p.1.val + 1)) := by
    calc (∏ m ∈ Finset.range N, (1 + (PowerSeries.X : R⟦X⟧) ^ (m + 1)) ^ α (m + 1))
        = ∏ k : Fin N, ∏ _ : Fin (α (k.val + 1)),
            (1 + (PowerSeries.X : R⟦X⟧) ^ (k.val + 1)) := by
          rw [← Fin.prod_univ_eq_prod_range
            (fun m ↦ (1 + (PowerSeries.X : R⟦X⟧) ^ (m + 1)) ^ α (m + 1))]
          exact Fintype.prod_congr _ _ fun k ↦ by simp
      _ = ∏ p : ι, (1 + (PowerSeries.X : R⟦X⟧) ^ (p.1.val + 1)) :=
          (Fintype.prod_sigma (fun p : ι ↦ (1 + (PowerSeries.X : R⟦X⟧) ^ (p.1.val + 1)))).symm
      _ = ∑ t ∈ (Finset.univ : Finset ι).powerset,
            ∏ p ∈ t, (PowerSeries.X : R⟦X⟧) ^ (p.1.val + 1) :=
          Finset.prod_one_add Finset.univ
      _ = ∑ t : Finset ι, (PowerSeries.X : R⟦X⟧) ^ (∑ p ∈ t, (p.1.val + 1)) := by
          rw [Finset.powerset_univ]
          exact Finset.sum_congr rfl fun t _ ↦ Finset.prod_pow_eq_pow_sum t _ _
  rw [hprod, map_sum, coeff_distinctColoredSeries]
  simp_rw [PowerSeries.coeff_X_pow]
  have hfilter :
      (∑ t : Finset ι, if n = ∑ p ∈ t, (p.1.val + 1) then (1 : R) else 0) =
        ((Finset.univ.filter fun t : Finset ι ↦ ∑ p ∈ t, (p.1.val + 1) = n).card : R) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : ∑ p ∈ t, (p.1.val + 1) = n
    · rw [ite_eq_left ht.symm, ite_eq_left ht, Nat.cast_one]
    · rw [ite_eq_right (Ne.symm ht), ite_eq_right ht, Nat.cast_zero]
  have hcard :
      (Finset.univ.filter fun t : Finset ι ↦ ∑ p ∈ t, (p.1.val + 1) = n).card =
        (distinctColoredPartitions α n).card := by
    rw [Finset.card_filter, Finset.sum_boole, ← Fintype.card_subtype, ← Fintype.card_coe]
    exact (Fintype.card_congr (distinctColoredEquivSubsets α hn)).symm
  rw [hfilter, hcard]

/-- Infinite product formula (`HasProd` form) for `distinctColoredSeries` over any topological
commutative ring `R`. -/
theorem hasProd_distinctColoredSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    (α : ℕ → ℕ) :
    HasProd (fun m : ℕ ↦ (1 + (PowerSeries.X : R⟦X⟧) ^ (m + 1)) ^ α (m + 1))
      (distinctColoredSeries R α) := by
  have hprod := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun m : ℕ ↦ (1 + (PowerSeries.X : R⟦X⟧) ^ (m + 1)) ^ α (m + 1))
    Finset.range fun n m hm ↦ by
      have hle : n + 1 ≤ m + 1 := by rw [Finset.mem_range] at hm; omega
      have hdvd := sub_dvd_pow_sub_pow (1 + (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1 (α (m + 1))
      rw [add_sub_cancel_left, one_pow] at hdvd
      exact (pow_dvd_pow (PowerSeries.X : R⟦X⟧) hle).trans hdvd
  have heq :
      PowerSeries.mk (fun n ↦
        PowerSeries.coeff n
          (∏ m ∈ Finset.range n, (1 + (PowerSeries.X : R⟦X⟧) ^ (m + 1)) ^ α (m + 1))) =
        distinctColoredSeries R α := by
    ext n
    rw [PowerSeries.coeff_mk, ← coeff_distinctColoredSeries_eq_coeff_prod R α le_rfl]
  rwa [heq] at hprod

/-- Infinite product formula (`tprod` form) for `distinctColoredSeries` over any Hausdorff
topological commutative ring `R`. -/
theorem distinctColoredSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (α : ℕ → ℕ) :
    distinctColoredSeries R α =
      ∏' m : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (m + 1)) ^ α (m + 1) :=
  (hasProd_distinctColoredSeries R α).tprod_eq.symm

/-- Taking `b`-fold powers of `distinctColoredSeries R (fun _ ↦ 1)` yields
`distinctColoredSeries R (fun _ ↦ b)` over every commutative ring `R`. -/
theorem distinctColoredSeries_const_eq_pow_one (R : Type*) [CommRing R] (b : ℕ) :
    distinctColoredSeries R (fun _ ↦ b) = (distinctColoredSeries R (fun _ ↦ 1)) ^ b := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have h1 := (hasProd_distinctColoredSeries R (fun _ ↦ 1)).pow b
  simp only [pow_one] at h1
  exact (hasProd_distinctColoredSeries R (fun _ ↦ b)).unique h1

/-- Taking `b`-fold powers of `weightedPartitionSeries R (oddColorBounds 1)` yields
`weightedPartitionSeries R (oddColorBounds b)` over every commutative ring `R`. -/
theorem weightedPartitionSeries_oddColorBounds_eq_pow_one (R : Type*) [CommRing R] (b : ℕ) :
    PowerSeries.weightedPartitionSeries R (oddColorBounds b) =
      (PowerSeries.weightedPartitionSeries R (oddColorBounds 1)) ^ b := by
  induction b with
  | zero =>
    ext n
    rw [PowerSeries.coeff_weightedPartitionSeries, pow_zero, PowerSeries.coeff_one]
    rw [← bOddCount_def, bOddCount_zero_left]
    split_ifs <;> simp
  | succ b ih =>
    have hadd : oddColorBounds (b + 1) = fun m ↦ oddColorBounds b m + oddColorBounds 1 m := by
      ext m
      by_cases hm : Odd m
      · simp [oddColorBounds_of_odd hm]
      · simp [oddColorBounds_of_even (Nat.not_odd_iff_even.mp hm)]
    rw [hadd, PowerSeries.weightedPartitionSeries_add, ih, pow_succ]

/-- At `b = 1`, `distinctColoredSeries R (fun _ ↦ 1)` equals
`PowerSeries.weightedPartitionSeries R (oddColorBounds 1)` by Euler's partition theorem. -/
theorem distinctColoredSeries_const_one_eq_weightedPartitionSeries_oddColorBounds_one
    (R : Type*) [CommRing R] :
    distinctColoredSeries R (fun _ ↦ 1) =
      PowerSeries.weightedPartitionSeries R (oddColorBounds 1) := by
  ext n
  rw [coeff_distinctColoredSeries_const, PowerSeries.coeff_weightedPartitionSeries,
    ← bOddCount_def, bDistinctCount_one, bOddCount_one, Nat.Partition.card_odds_eq_card_distincts]

/-- For every `b : ℕ` and commutative ring `R`, the `b`-colored distinct-part generating series
equals the `b`-colored odd-part generating series. -/
theorem distinctColoredSeries_const_eq_weightedPartitionSeries_oddColorBounds
    (R : Type*) [CommRing R] (b : ℕ) :
    distinctColoredSeries R (fun _ ↦ b) =
      PowerSeries.weightedPartitionSeries R (oddColorBounds b) := by
  rw [distinctColoredSeries_const_eq_pow_one,
    weightedPartitionSeries_oddColorBounds_eq_pow_one,
    distinctColoredSeries_const_one_eq_weightedPartitionSeries_oddColorBounds_one]

/-- Infinite product over odd part sizes (`2 * k + 1`) for the `b`-colored odd-part generating
series (`HasProd` form). -/
theorem hasProd_weightedPartitionSeries_oddColorBounds (R : Type*) [CommRing R]
    [TopologicalSpace R] (b : ℕ) :
    HasProd
      (fun k : ℕ ↦
        (((PowerSeries.oneSubXPowUnit R (2 * k + 1) (Nat.succ_ne_zero (2 * k)))⁻¹ ^ b :
          R⟦X⟧ˣ) : R⟦X⟧))
      (PowerSeries.weightedPartitionSeries R (oddColorBounds b)) := by
  have hbase := PowerSeries.hasProd_weightedPartitionSeries (R := R) (oddColorBounds b)
  let g : ℕ → R⟦X⟧ := fun m ↦
    (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ oddColorBounds b (m + 1) :
      R⟦X⟧ˣ) : R⟦X⟧)
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp only at h; omega
  have hsupp : ∀ m ∉ Set.range (fun k : ℕ ↦ 2 * k), g m = 1 := by
    intro m hm
    have hnot : ¬ Odd (m + 1) := by
      intro ⟨t, ht⟩
      exact hm ⟨t, by dsimp only; omega⟩
    dsimp only [g]
    rw [oddColorBounds_of_even (Nat.not_odd_iff_even.mp hnot), pow_zero, Units.val_one]
  refine ((hinj.hasProd_iff hsupp).mpr hbase).congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply, g]
  rw [oddColorBounds_of_odd ⟨k, rfl⟩]

/-- Formal generating-function product identity over any Hausdorff topological commutative ring `R`:
`∏' k : ℕ, (1 + X ^ (k + 1)) ^ b = ∏' k : ℕ, (1 - X ^ (2 * k + 1))⁻¹ ^ b`. -/
theorem tprod_one_add_X_pow_eq_tprod_inv_one_sub_X_pow_odd (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (b : ℕ) :
    (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)) ^ b) =
      ∏' k : ℕ,
        (((PowerSeries.oneSubXPowUnit R (2 * k + 1) (Nat.succ_ne_zero (2 * k)))⁻¹ ^ b :
          R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [(hasProd_distinctColoredSeries R (fun _ ↦ b)).tprod_eq,
    (hasProd_weightedPartitionSeries_oddColorBounds R b).tprod_eq,
    distinctColoredSeries_const_eq_weightedPartitionSeries_oddColorBounds R b]

/-- **$b$-colored extension of Euler's ODD=DISTINCT theorem**: for all `b, n : ℕ`, the number of
`b`-colored partitions of `n` into distinct colored parts equals the number of `b`-colored
partitions of `n` into odd parts. -/
theorem bDistinctCount_eq_bOddCount (b n : ℕ) :
    bDistinctCount b n = bOddCount b n := by
  refine Nat.cast_injective (R := ℤ) ?_
  have hcoeff := congrArg (PowerSeries.coeff n)
    (distinctColoredSeries_const_eq_weightedPartitionSeries_oddColorBounds ℤ b)
  rwa [coeff_distinctColoredSeries_const, PowerSeries.coeff_weightedPartitionSeries,
    ← bOddCount_def] at hcoeff

/-- At `n = 1`, `bDistinctCount b 1 = b`. -/
@[simp, grind =] theorem bDistinctCount_one_right (b : ℕ) :
    bDistinctCount b 1 = b := by
  rw [bDistinctCount_eq_bOddCount, bOddCount_one_right]

end Papers.arxiv_2102_03486
