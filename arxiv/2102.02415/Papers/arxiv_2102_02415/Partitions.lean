/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Jahanbani, L. Shahbazi, S. M. Sheikholeslami, R. Rasi, and J. Rodríguez, "New upper bounds for
the forgotten index among bicyclic graphs", arXiv:2102.02415 (v1),
https://arxiv.org/abs/2102.02415. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Bounded Partitions, Dominant Sequences, and Cubic-Excess Maximization (`arXiv:2102.02415v1`)

This module formalizes the bounded integer-partition and integer dominant-sequence definitions and
strict cubic-excess maximization theory from Section 2 of A. Jahanbani, L. Shahbazi,
S. M. Sheikholeslami, R. Rasi, and J. Rodríguez, *New upper bounds for the forgotten index among
bicyclic graphs* (`arXiv:2102.02415v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.02415».IsBoundedPartition`,
  `Papers.«arxiv-2102.02415».isBoundedPartition_def`,
  `Papers.«arxiv-2102.02415».isBoundedPartition_iff`: predicate asserting that all parts of
  `p : n.Partition` lie in `{1, ..., M}`.
- `Papers.«arxiv-2102.02415».dominantPartition`,
  `Papers.«arxiv-2102.02415».dominantPartition_def`,
  `Papers.«arxiv-2102.02415».dominantPartition_parts`,
  `Papers.«arxiv-2102.02415».IsDominantPartition`,
  `Papers.«arxiv-2102.02415».isDominantPartition_def`,
  `Papers.«arxiv-2102.02415».isDominantPartition_iff`: canonical `M`-dominant partition of `n`
  (with `n / M` parts equal to `M` and at most one positive remainder `n % M < M`) and its
  characterization among `M`-partitions.
- `Papers.«arxiv-2102.02415».shiftedCubeExcess`,
  `Papers.«arxiv-2102.02415».shiftedCubeExcess_def`,
  `Papers.«arxiv-2102.02415».shiftedCubeExcess_dominantPartition`,
  `Papers.«arxiv-2102.02415».shiftedCubeExcess_lt_of_ne_dominant`,
  `Papers.«arxiv-2102.02415».shiftedCubeExcess_le_dominantPartition`,
  `Papers.«arxiv-2102.02415».shiftedCubeExcess_eq_dominantPartition_iff`: strict superadditivity
  of `x ↦ (x + 1)^3 - 1` implies that over all `M`-partitions `p : n.Partition`,
  `shiftedCubeExcess p` is uniquely maximized by `dominantPartition M n hM`.

## Source correspondence

- `main.tex` (`arXiv:2102.02415v1`):
  - Section 2, `Δ`-partition and `Δ`-dominant sequence definitions (`main.tex` lines 150–153):
    `IsBoundedPartition`, `dominantPartition`, `IsDominantPartition`, `isDominantPartition_iff`.
  - Section 2, partition maximization underlying Corollary 1 (`main.tex`
    lines 176–181): `shiftedCubeExcess_lt_of_ne_dominant`,
    `shiftedCubeExcess_le_dominantPartition`, `shiftedCubeExcess_eq_dominantPartition_iff`.

## Formalization notes

None in the pure partition theory; see `README.md` (`## Formalization Notes`, item 1) for the
graph-realizability discrepancy in Eqs. (2)–(4) and Corollary 1, formalized in
`Papers.«arxiv-2102.02415».DegreeExcess`.
-/

public section

namespace Papers.arxiv_2102_02415

/-! ### 1. Bounded Partitions and Dominant Sequences -/

section DominantPartitions

/-- A partition `p : n.Partition` is an `M`-partition if every part is at most `M`. -/
def IsBoundedPartition (M : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  ∀ x ∈ p.parts, x ≤ M

theorem isBoundedPartition_def (M : ℕ) {n : ℕ} (p : n.Partition) :
    IsBoundedPartition M p ↔ ∀ x ∈ p.parts, x ≤ M := by
  rfl

@[simp, grind =]
theorem isBoundedPartition_iff (M : ℕ) {n : ℕ} (p : n.Partition) :
    IsBoundedPartition M p ↔ ∀ x ∈ p.parts, x ≤ M := by
  rfl

/-- Adding a single remainder part `n % M` (when positive) to `n / M` copies of `M` produces
the canonical `M`-dominant partition of `n` for `1 ≤ M`. -/
def dominantPartition (M n : ℕ) (_hM : 1 ≤ M) : n.Partition :=
  Nat.Partition.ofSums n
    (Multiset.replicate (n / M) M + if n % M = 0 then 0 else {n % M})
    (by
      split_ifs with hrem
      · simp only [add_zero, Multiset.sum_replicate, smul_eq_mul]
        have hdiv := Nat.div_add_mod n M
        rw [hrem, add_zero, mul_comm] at hdiv
        exact hdiv
      · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Multiset.sum_singleton]
        have hdiv := Nat.div_add_mod n M
        rw [mul_comm]
        exact hdiv)

theorem dominantPartition_def (M n : ℕ) (hM : 1 ≤ M) :
    dominantPartition M n hM = Nat.Partition.ofSums n
      (Multiset.replicate (n / M) M + if n % M = 0 then 0 else {n % M})
      (by
        split_ifs with hrem
        · simp only [add_zero, Multiset.sum_replicate, smul_eq_mul]
          have hdiv := Nat.div_add_mod n M
          rw [hrem, add_zero, mul_comm] at hdiv
          exact hdiv
        · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Multiset.sum_singleton]
          have hdiv := Nat.div_add_mod n M
          rw [mul_comm]
          exact hdiv) := by
  rfl

@[simp]
theorem dominantPartition_parts (M n : ℕ) (hM : 1 ≤ M) :
    (dominantPartition M n hM).parts =
      Multiset.replicate (n / M) M + if n % M = 0 then 0 else {n % M} := by
  rw [dominantPartition_def, Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  intro x hx
  rcases Multiset.mem_add.mp hx with hrep | hrem
  · rw [Multiset.eq_of_mem_replicate hrep]; omega
  · split_ifs at hrem with h0
    · simp at hrem
    · simp only [Multiset.mem_singleton] at hrem
      subst hrem
      exact h0

/-- The canonical `M`-dominant partition of `n` is an `M`-partition. -/
theorem dominantPartition_isBoundedPartition (M n : ℕ) (hM : 1 ≤ M) :
    IsBoundedPartition M (dominantPartition M n hM) := by
  intro x hx
  rw [dominantPartition_parts] at hx
  rcases Multiset.mem_add.mp hx with hrep | hrem
  · rw [Multiset.eq_of_mem_replicate hrep]
  · split_ifs at hrem with h0
    · simp at hrem
    · simp only [Multiset.mem_singleton] at hrem
      subst hrem
      exact (Nat.mod_lt n hM).le

/-- The canonical `M`-dominant partition of `n` contains exactly `n / M` parts equal to `M`. -/
theorem count_dominantPartition_self (M n : ℕ) (hM : 1 ≤ M) :
    (dominantPartition M n hM).parts.count M = n / M := by
  rw [dominantPartition_parts, Multiset.count_add, Multiset.count_replicate_self]
  split_ifs with h0
  · simp
  · have hlt : n % M < M := Nat.mod_lt n hM
    simp [hlt.ne']

/-- A partition `p : n.Partition` is an integer `M`-dominant sequence if it is an `M`-partition
maximizing the multiplicity of `M` among all `M`-partitions of `n` and having at most one
remainder part strictly less than `M`. -/
def IsDominantPartition (M : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  IsBoundedPartition M p ∧
    (∀ q : n.Partition, IsBoundedPartition M q → q.parts.count M ≤ p.parts.count M) ∧
    (Multiset.card (p.parts.filter (· < M)) ≤ 1)

theorem isDominantPartition_def (M : ℕ) {n : ℕ} (p : n.Partition) :
    IsDominantPartition M p ↔
      IsBoundedPartition M p ∧
        (∀ q : n.Partition, IsBoundedPartition M q → q.parts.count M ≤ p.parts.count M) ∧
        (Multiset.card (p.parts.filter (· < M)) ≤ 1) := by
  rfl

private lemma count_self_le_div {M n : ℕ} (hM : 1 ≤ M) {p : n.Partition} :
    p.parts.count M ≤ n / M := by
  have hrep : Multiset.replicate (p.parts.count M) M ≤ p.parts :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
  have hmul : p.parts.count M * M ≤ n := by omega
  exact (Nat.le_div_iff_mul_le hM).mpr hmul

private lemma multiset_filter_eq_replicate_count (m : Multiset ℕ) (a : ℕ) :
    m.filter (· = a) = Multiset.replicate (m.count a) a := by
  ext x
  by_cases hxa : x = a
  · subst hxa; simp
  · rw [Multiset.count_replicate]
    split_ifs with hax
    · exact absurd hax.symm hxa
    · rw [Multiset.count_eq_zero]
      intro hm
      exact hxa (Multiset.mem_filter.mp hm).2

/-- For `1 ≤ M`, a partition `p : n.Partition` is `M`-dominant if and only if
`p = dominantPartition M n hM`. -/
@[simp, grind =]
theorem isDominantPartition_iff {M n : ℕ} (hM : 1 ≤ M) (p : n.Partition) :
    IsDominantPartition M p ↔ p = dominantPartition M n hM := by
  constructor
  · rintro ⟨hp_bdd, hp_max, hp_card⟩
    have hcnt : p.parts.count M = n / M :=
      le_antisymm (count_self_le_div hM)
        ((count_dominantPartition_self M n hM).symm.trans_le
          (hp_max _ (dominantPartition_isBoundedPartition M n hM)))
    have hsplit : p.parts = p.parts.filter (· = M) + p.parts.filter (· < M) := by
      have hpart := (Multiset.filter_add_not (· = M) p.parts).symm
      have hlt : p.parts.filter (fun x ↦ ¬ x = M) = p.parts.filter (· < M) := by
        refine Multiset.filter_congr fun x hx ↦ ?_
        have hle := hp_bdd x hx
        omega
      rwa [hlt] at hpart
    have hM_eq : p.parts.filter (· = M) = Multiset.replicate (n / M) M := by
      rw [multiset_filter_eq_replicate_count, hcnt]
    set r := p.parts.filter (· < M)
    have hr_sum : r.sum = n % M := by
      have hs := congrArg Multiset.sum hsplit
      rw [hM_eq, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hs
      have hdiv := Nat.div_add_mod n M
      have hdiv_eq : n / M * M + n % M = M * (n / M) + n % M := by ring
      omega
    have hr_pos : ∀ x ∈ r, 0 < x := fun x hx ↦
      p.parts_pos (Multiset.mem_of_mem_filter hx)
    have hr_eq : r = if n % M = 0 then 0 else {n % M} := by
      split_ifs with h0
      · rw [Multiset.eq_zero_iff_forall_notMem]
        intro x hx
        have hxpos := hr_pos x hx
        have hle := Multiset.single_le_sum (fun y _ ↦ Nat.zero_le y) x hx
        omega
      · have hr_ne0 : r ≠ 0 := fun hzero ↦ h0 (by simpa [hzero] using hr_sum.symm)
        have hcard1 : Multiset.card r = 1 := by
          have hpos : 0 < Multiset.card r := Multiset.card_pos.mpr hr_ne0
          omega
        obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hcard1
        have hxsum : x = n % M := by simpa [hx] using hr_sum
        rw [hx, hxsum]
    exact Nat.Partition.ext (by rw [hsplit, hM_eq, hr_eq, dominantPartition_parts])
  · rintro rfl
    refine ⟨dominantPartition_isBoundedPartition M n hM, fun q _ ↦ ?_, ?_⟩
    · rw [count_dominantPartition_self]
      exact count_self_le_div hM
    · rw [dominantPartition_parts, Multiset.filter_add]
      have hfilt1 : (Multiset.replicate (n / M) M).filter (· < M) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro x hx
        rw [Multiset.eq_of_mem_replicate hx]
        omega
      rw [hfilt1, zero_add]
      split_ifs with h0
      · simp
      · exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq
          (Multiset.card_singleton _)

end DominantPartitions

/-! ### 2. Shifted Cubic Excess and Strict Maximization over Bounded Partitions -/

section ExcessMaximization

/-- The shifted cubic excess `(x + 1)^3 - 1 = x^3 + 3x^2 + 3x` summed over all parts of
`p : n.Partition`. -/
def shiftedCubeExcess {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.map fun x ↦ (x + 1) ^ 3 - 1).sum

theorem shiftedCubeExcess_def {n : ℕ} (p : n.Partition) :
    shiftedCubeExcess p = (p.parts.map fun x ↦ (x + 1) ^ 3 - 1).sum := by
  rfl

/-- Closed-form evaluation of `shiftedCubeExcess` on `dominantPartition M m hM`. -/
theorem shiftedCubeExcess_dominantPartition (M m : ℕ) (hM : 1 ≤ M) :
    shiftedCubeExcess (dominantPartition M m hM) =
      (m / M) * ((M + 1) ^ 3 - 1) + ((m % M + 1) ^ 3 - 1) := by
  rw [shiftedCubeExcess_def, dominantPartition_parts, Multiset.map_add, Multiset.sum_add,
    Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
  split_ifs with h0
  · simp [h0]
  · simp

private lemma shifted_cube_step_strict {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((a + 1) ^ 3 - 1) + ((b + 1) ^ 3 - 1) < ((a + b + 1) ^ 3 - 1) := by
  have h1 : 1 ≤ (a + 1) ^ 3 := Nat.one_le_pow 3 (a + 1) (by omega)
  have h2 : 1 ≤ (b + 1) ^ 3 := Nat.one_le_pow 3 (b + 1) (by omega)
  have h3 : 1 ≤ (a + b + 1) ^ 3 := Nat.one_le_pow 3 (a + b + 1) (by omega)
  zify [h1, h2, h3]
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  have hid : ((a : ℤ) + b + 1) ^ 3 - 1 - (((a : ℤ) + 1) ^ 3 - 1 + ((b : ℤ) + 1) ^ 3 - 1) =
      3 * (a : ℤ) * b * ((a : ℤ) + b + 2) := by ring
  have hpos : 0 < 3 * (a : ℤ) * b * ((a : ℤ) + b + 2) := by positivity
  linarith

private lemma shifted_cube_split_strict {M a b : ℕ} (haM : a < M) (hbM : b < M) (hab : M < a + b) :
    ((a + 1) ^ 3 - 1) + ((b + 1) ^ 3 - 1) < ((M + 1) ^ 3 - 1) + ((a + b - M + 1) ^ 3 - 1) := by
  have h1 : 1 ≤ (a + 1) ^ 3 := Nat.one_le_pow 3 (a + 1) (by omega)
  have h2 : 1 ≤ (b + 1) ^ 3 := Nat.one_le_pow 3 (b + 1) (by omega)
  have h3 : 1 ≤ (M + 1) ^ 3 := Nat.one_le_pow 3 (M + 1) (by omega)
  have h4 : 1 ≤ (a + b - M + 1) ^ 3 := Nat.one_le_pow 3 (a + b - M + 1) (by omega)
  have habM : M ≤ a + b := hab.le
  zify [h1, h2, h3, h4, habM]
  have hdiff1 : (0 : ℤ) < (M : ℤ) - a := by omega
  have hdiff2 : (0 : ℤ) < (M : ℤ) - b := by omega
  have hpos3 : (0 : ℤ) < (a : ℤ) + b + 2 := by positivity
  have hid : ((M : ℤ) + 1) ^ 3 - 1 + (((a : ℤ) + b - M) + 1) ^ 3 - 1 -
      (((a : ℤ) + 1) ^ 3 - 1 + ((b : ℤ) + 1) ^ 3 - 1) =
      3 * ((M : ℤ) - a) * ((M : ℤ) - b) * ((a : ℤ) + b + 2) := by ring
  have hprod : 0 < 3 * ((M : ℤ) - a) * ((M : ℤ) - b) * ((a : ℤ) + b + 2) := by positivity
  linarith

private lemma two_le_card_filter_lt_of_ne_dominant {M n : ℕ} (hM : 1 ≤ M) {p : n.Partition}
    (hp_bdd : IsBoundedPartition M p) (hp_ne : p ≠ dominantPartition M n hM) :
    2 ≤ Multiset.card (p.parts.filter (· < M)) := by
  by_contra! hm_lt2
  have hcard1 : Multiset.card (p.parts.filter (· < M)) ≤ 1 := by omega
  have hsplit : p.parts = p.parts.filter (· = M) + p.parts.filter (· < M) := by
    have hpart := (Multiset.filter_add_not (· = M) p.parts).symm
    have hlt : p.parts.filter (fun x ↦ ¬ x = M) = p.parts.filter (· < M) := by
      refine Multiset.filter_congr fun x hx ↦ ?_
      have hle := hp_bdd x hx
      omega
    rwa [hlt] at hpart
  have hM_eq : p.parts.filter (· = M) = Multiset.replicate (p.parts.count M) M :=
    multiset_filter_eq_replicate_count p.parts M
  set r := p.parts.filter (· < M)
  have hlt_sum : r.sum < M := by
    rcases Nat.eq_zero_or_pos (Multiset.card r) with hc0 | hc1
    · rw [Multiset.card_eq_zero.mp hc0]; simp; omega
    · have hc_eq : Multiset.card r = 1 := by omega
      obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hc_eq
      have hx_mem : x ∈ r := by rw [hx]; simp
      have hx_lt : x < M := (Multiset.mem_filter.mp hx_mem).2
      simpa [hx] using hx_lt
  have hcnt_eq : p.parts.count M = n / M := by
    have hs := congrArg Multiset.sum hsplit
    rw [hM_eq, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hs
    have hdiv := Nat.div_add_mod n M
    have hle_cnt : p.parts.count M ≤ n / M := count_self_le_div hM
    by_contra hne_cnt
    have hlt_cnt : p.parts.count M + 1 ≤ n / M := by omega
    have hmul : (p.parts.count M + 1) * M ≤ (n / M) * M :=
      Nat.mul_le_mul_right M hlt_cnt
    rw [Nat.add_mul, one_mul] at hmul
    have hmul_comm : n / M * M = M * (n / M) := mul_comm _ _
    omega
  have hp_dom : IsDominantPartition M p := by
    refine ⟨hp_bdd, fun q _ ↦ ?_, hcard1⟩
    rw [hcnt_eq]
    exact count_self_le_div hM
  exact hp_ne ((isDominantPartition_iff hM p).mp hp_dom)

private lemma exists_two_lt_parts {M n : ℕ} {p : n.Partition}
    (hcard : 2 ≤ Multiset.card (p.parts.filter (· < M))) :
    ∃ a b : ℕ, a < M ∧ b < M ∧ ({a, b} : Multiset ℕ) ≤ p.parts := by
  set r := p.parts.filter (· < M)
  have hr_ne0 : r ≠ 0 := Multiset.card_pos.mp (by omega)
  obtain ⟨a, ha_mem⟩ := Multiset.exists_mem_of_ne_zero hr_ne0
  obtain ⟨r₁, hr₁⟩ := Multiset.exists_cons_of_mem ha_mem
  have hr₁_ne0 : r₁ ≠ 0 := by
    have hc : Multiset.card (a ::ₘ r₁) = Multiset.card r := congrArg Multiset.card hr₁.symm
    rw [Multiset.card_cons] at hc
    exact Multiset.card_pos.mp (by omega)
  obtain ⟨b, hb_mem⟩ := Multiset.exists_mem_of_ne_zero hr₁_ne0
  obtain ⟨r₂, hr₂⟩ := Multiset.exists_cons_of_mem hb_mem
  have ha_lt : a < M := (Multiset.mem_filter.mp ha_mem).2
  have hb_mem_r : b ∈ r := hr₁ ▸ Multiset.mem_cons_of_mem hb_mem
  have hb_lt : b < M := (Multiset.mem_filter.mp hb_mem_r).2
  have hle_r : ({a, b} : Multiset ℕ) ≤ r := by
    rw [hr₁, hr₂]
    change a ::ₘ b ::ₘ 0 ≤ a ::ₘ b ::ₘ r₂
    exact Multiset.cons_le_cons a (Multiset.cons_le_cons b (Multiset.zero_le r₂))
  exact ⟨a, b, ha_lt, hb_lt, hle_r.trans (Multiset.filter_le _ _)⟩

/-- Every `M`-partition `p : n.Partition` (`1 ≤ M`) distinct from `dominantPartition M n hM` has
strictly smaller `shiftedCubeExcess`. -/
theorem shiftedCubeExcess_lt_of_ne_dominant {M n : ℕ} (hM : 1 ≤ M) {p : n.Partition}
    (hp_bdd : IsBoundedPartition M p) (hp_ne : p ≠ dominantPartition M n hM) :
    shiftedCubeExcess p < shiftedCubeExcess (dominantPartition M n hM) := by
  suffices h : ∀ m : ℕ, ∀ {q : n.Partition},
      IsBoundedPartition M q → q ≠ dominantPartition M n hM →
      Multiset.card (q.parts.filter (· < M)) = m →
      shiftedCubeExcess q < shiftedCubeExcess (dominantPartition M n hM) from
    h _ hp_bdd hp_ne rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro q hq_bdd hq_ne hm_card
    have hm_ge2 : 2 ≤ Multiset.card (q.parts.filter (· < M)) :=
      two_le_card_filter_lt_of_ne_dominant hM hq_bdd hq_ne
    obtain ⟨a, b, ha_lt, hb_lt, hle_pair⟩ := exists_two_lt_parts hm_ge2
    have ha_mem : a ∈ q.parts := Multiset.mem_of_le hle_pair (by simp)
    have hb_mem : b ∈ q.parts := Multiset.mem_of_le hle_pair (by simp)
    have ha_pos : 1 ≤ a := q.parts_pos ha_mem
    have hb_pos : 1 ≤ b := q.parts_pos hb_mem
    set rest := q.parts - ({a, b} : Multiset ℕ)
    have hq_eq : q.parts = rest + ({a, b} : Multiset ℕ) :=
      (Multiset.sub_add_cancel hle_pair).symm
    have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx ↦
      q.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    have hrest_bdd : ∀ x ∈ rest, x ≤ M := fun x hx ↦
      hq_bdd x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    have hrest_sum : rest.sum + (a + b) = n := by
      have hs := congrArg Multiset.sum hq_eq
      rw [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
        q.parts_sum] at hs
      linarith
    have hrest_card : Multiset.card (rest.filter (· < M)) + 2 = m := by
      have hf := congrArg (Multiset.filter (· < M)) hq_eq
      have hpair_flt : ({a, b} : Multiset ℕ).filter (· < M) = {a, b} := by
        rw [Multiset.filter_eq_self]
        intro x hx
        rcases (by simpa using hx : x = a ∨ x = b) with rfl | rfl <;> assumption
      rw [Multiset.filter_add, hpair_flt] at hf
      have hc := congrArg Multiset.card hf
      rw [Multiset.card_add, hm_card] at hc
      have hpair_card : Multiset.card ({a, b} : Multiset ℕ) = 2 := by simp
      omega
    rcases le_or_gt (a + b) M with hab_le | hab_gt
    · have hq'_pos : ∀ {x}, x ∈ rest + {a + b} → 0 < x := fun {x} hx ↦ by
        rcases Multiset.mem_add.mp hx with hr | hs
        · exact hrest_pos x hr
        · rw [Multiset.mem_singleton.mp hs]; omega
      let q' : n.Partition :=
        { parts := rest + {a + b}
          parts_pos := hq'_pos
          parts_sum := by simpa [Multiset.sum_add] using hrest_sum }
      have hq'_parts : q'.parts = rest + {a + b} := rfl
      have hq'_bdd : IsBoundedPartition M q' := fun x hx ↦ by
        rw [hq'_parts] at hx
        rcases Multiset.mem_add.mp hx with hr | hs
        · exact hrest_bdd x hr
        · rw [Multiset.mem_singleton.mp hs]; exact hab_le
      have hq'_lt_excess : shiftedCubeExcess q < shiftedCubeExcess q' := by
        rw [shiftedCubeExcess_def, shiftedCubeExcess_def, hq_eq, hq'_parts]
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.insert_eq_cons, Multiset.map_cons,
          Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
        have hstep := shifted_cube_step_strict ha_pos hb_pos
        omega
      have hq'_card : Multiset.card (q'.parts.filter (· < M)) < m := by
        rw [hq'_parts, Multiset.filter_add, Multiset.card_add]
        have h1 : Multiset.card (({a + b} : Multiset ℕ).filter (· < M)) ≤ 1 :=
          (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (Multiset.card_singleton _)
        omega
      rcases eq_or_ne q' (dominantPartition M n hM) with hq'_eq | hq'_ne
      · rwa [hq'_eq] at hq'_lt_excess
      · exact hq'_lt_excess.trans (ih _ hq'_card hq'_bdd hq'_ne rfl)
    · have hq'_pos : ∀ {x}, x ∈ rest + {M, a + b - M} → 0 < x := fun {x} hx ↦ by
        rcases Multiset.mem_add.mp hx with hr | hs
        · exact hrest_pos x hr
        · rcases (by simpa using hs : x = M ∨ x = a + b - M) with rfl | rfl <;> omega
      let q' : n.Partition :=
        { parts := rest + {M, a + b - M}
          parts_pos := hq'_pos
          parts_sum := by
            rw [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons,
              Multiset.sum_singleton]
            omega }
      have hq'_parts : q'.parts = rest + {M, a + b - M} := rfl
      have hq'_bdd : IsBoundedPartition M q' := fun x hx ↦ by
        rw [hq'_parts] at hx
        rcases Multiset.mem_add.mp hx with hr | hs
        · exact hrest_bdd x hr
        · rcases (by simpa using hs : x = M ∨ x = a + b - M) with rfl | rfl <;> omega
      have hq'_lt_excess : shiftedCubeExcess q < shiftedCubeExcess q' := by
        rw [shiftedCubeExcess_def, shiftedCubeExcess_def, hq_eq, hq'_parts]
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.insert_eq_cons, Multiset.map_cons,
          Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
        have hstep := shifted_cube_split_strict ha_lt hb_lt hab_gt
        omega
      have hq'_card : Multiset.card (q'.parts.filter (· < M)) < m := by
        rw [hq'_parts, Multiset.filter_add, Multiset.card_add]
        have hlt_rem : a + b - M < M := by omega
        have hpair2 : ({M, a + b - M} : Multiset ℕ).filter (· < M) = {a + b - M} := by
          rw [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
          simp [hlt_rem]
        rw [hpair2]
        simp only [Multiset.card_singleton]
        omega
      rcases eq_or_ne q' (dominantPartition M n hM) with hq'_eq | hq'_ne
      · rwa [hq'_eq] at hq'_lt_excess
      · exact hq'_lt_excess.trans (ih _ hq'_card hq'_bdd hq'_ne rfl)

/-- Among all `M`-partitions `p : n.Partition` (`1 ≤ M`), `shiftedCubeExcess p` is bounded above by
`shiftedCubeExcess (dominantPartition M n hM)`. -/
theorem shiftedCubeExcess_le_dominantPartition {M n : ℕ} (hM : 1 ≤ M) {p : n.Partition}
    (hp : IsBoundedPartition M p) :
    shiftedCubeExcess p ≤ shiftedCubeExcess (dominantPartition M n hM) := by
  rcases eq_or_ne p (dominantPartition M n hM) with rfl | hne
  · exact le_rfl
  · exact (shiftedCubeExcess_lt_of_ne_dominant hM hp hne).le

/-- Among all `M`-partitions `p : n.Partition` (`1 ≤ M`), `shiftedCubeExcess p` attains its maximum
`shiftedCubeExcess (dominantPartition M n hM)` if and only if `p` is `M`-dominant. -/
theorem shiftedCubeExcess_eq_dominantPartition_iff {M n : ℕ} (hM : 1 ≤ M) {p : n.Partition}
    (hp : IsBoundedPartition M p) :
    shiftedCubeExcess p = shiftedCubeExcess (dominantPartition M n hM) ↔
      IsDominantPartition M p := by
  rw [isDominantPartition_iff hM]
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  exact (shiftedCubeExcess_lt_of_ne_dominant hM hp hne).ne heq

end ExcessMaximization

end Papers.arxiv_2102_02415
