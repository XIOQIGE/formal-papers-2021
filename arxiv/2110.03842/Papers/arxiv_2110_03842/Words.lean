module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Encoding Words $\mathcal{C}_{n,k}$ and $\mathcal{H}_{n,k}$ for Tree-Child Networks

This module formalizes the word classes $\mathcal{C}_{n,k}$ (`CWord n k`) and $\mathcal{H}_{n,k}$
(`HWord n k`), their prefix-ordering properties, the Lemma 1 bijection
$\mathcal{H}_{n,k} \simeq \mathcal{C}_{n,0} \times \binom{\{1,\ldots,n\}}{k}$, Examples 1 and 2,
the Section 2 running example, and ordered $k$-tuples without repetition
$\{1,\ldots,n\}^{\underline{k}}$ (`KTuple n k`) from Michael Fuchs, Hexuan Liu, and Guan-Ru Yu,
*"A Short Note on the Exact Counting of Tree-Child Networks"* (`arXiv:2110.03842v1`).

## Main declarations

- `IsCWord`, `CWord`, `isCWord_zero_iff`: Definition 2 word class $\mathcal{C}_{n,k}$.
- `IsHWord`, `HWord`, `hWordZeroEquivCWordZero`, `exampleWord52`, `exampleHWord52`: Definition 4
  word subclass $\mathcal{H}_{n,k}$ and Example 1.
- `KTuple`, `KTuple.retLeaves`, `KTuple.treeLeaves`, `card_kTuple`: ordered $k$-tuples without
  repetition $\{1, \ldots, n\}^{\underline{k}}$ and their descending-factorial cardinality.
- `eraseThird`, `thirdPredecessors`, `insertThird`, `hWordEquivCWordZeroProdPowersetCard`:
  Lemma 1 bijection, Example 2 (`hWordEquiv_exampleHWord52`), and Section 2 running example.
- `count_append_singleton_of_ne`, `count_append_singleton_self`: list-count lemmas under
  single-letter insertion used across prefix-occurrence inductive arguments.

## Source correspondence

- `bij-OTCs.tex`: Definition 2 (lines 69–71), Definition 4 &
  Example 1 (lines 96–102), $k$-tuples (lines 104–110), Lemma 1 & Example 2 (lines 119–182).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_03842

open Finset Function
open scoped Nat

/-! ### Section 1: The Word Class $\mathcal{C}_{n,k}$ (`IsCWord`, `CWord`) -/

/-- The length of any list over a finite type equals the sum of its element occurrence counts. -/
theorem list_length_eq_sum_count {α : Type*} [Fintype α] [DecidableEq α] (l : List α) :
    l.length = ∑ a : α, l.count a := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.length_cons, ih]; simp only [List.count_cons, beq_iff_eq]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ x]; simp

/-- If `p <+: w` has `p.count a = 0 < w.count a`, some `p' <+: w` has `p <+: p'` and count `1`. -/
theorem exists_prefix_count_eq_one {α : Type*} [DecidableEq α] {p w : List α} {a : α}
    (hpw : p <+: w) (hp0 : p.count a = 0) (hw : 0 < w.count a) :
    ∃ p' : List α, p <+: p' ∧ p' <+: w ∧ p'.count a = 1 := by
  obtain ⟨s, rfl⟩ := hpw
  induction s generalizing p with
  | nil => simp only [List.append_nil] at hw; omega
  | cons x t ih =>
    by_cases hxa : x = a
    · subst hxa
      exact ⟨p ++ [x], ⟨[x], rfl⟩, ⟨t, by simp [List.append_assoc]⟩,
        by rw [List.count_append, hp0, List.count_singleton_self]⟩
    · have hp1 : (p ++ [x]).count a = 0 := by
        rw [List.count_append, hp0, zero_add, List.count_eq_zero.mpr (by simp [Ne.symm hxa])]
      obtain ⟨p', hpp', hp'w, hp'1⟩ :=
        ih (p := p ++ [x]) hp1 (by simpa [List.append_assoc] using hw)
      exact ⟨p', List.IsPrefix.trans ⟨[x], rfl⟩ hpp',
        by simpa [List.append_assoc] using hp'w, hp'1⟩

/-- Definition 2 of `arXiv:2110.03842v1`: a word `w : List (Fin n)` belongs to $\mathcal{C}_{n,k}$
(`IsCWord n k w`) if `k` letters occur `3` times, `n - k` letters occur `2` times, and in every
prefix `p <+: w`, for all `i < j`, either `p.count i = 0` or `p.count j ≤ p.count i`. -/
def IsCWord (n k : ℕ) (w : List (Fin n)) : Prop :=
  (Finset.univ.filter fun a : Fin n ↦ w.count a = 3).card = k ∧
    (Finset.univ.filter fun a : Fin n ↦ w.count a = 2).card = n - k ∧
    ∀ p : List (Fin n), p <+: w → ∀ i j : Fin n, i < j → p.count i = 0 ∨ p.count j ≤ p.count i

/-- Definitional unfolding of `IsCWord`. -/
lemma isCWord_def (n k : ℕ) (w : List (Fin n)) : IsCWord n k w =
    ((Finset.univ.filter fun a : Fin n ↦ w.count a = 3).card = k ∧
      (Finset.univ.filter fun a : Fin n ↦ w.count a = 2).card = n - k ∧
      ∀ p : List (Fin n), p <+: w →
        ∀ i j : Fin n, i < j → p.count i = 0 ∨ p.count j ≤ p.count i) := rfl

/-- Decidability of `IsCWord n k w` via the finite list of prefixes `w.inits`. -/
instance instDecidablePredIsCWord (n k : ℕ) : DecidablePred (IsCWord n k) := fun w ↦
  decidable_of_iff
    ((Finset.univ.filter fun a : Fin n ↦ w.count a = 3).card = k ∧
      (Finset.univ.filter fun a : Fin n ↦ w.count a = 2).card = n - k ∧
      ∀ p ∈ w.inits, ∀ i j : Fin n, i < j → p.count i = 0 ∨ p.count j ≤ p.count i)
    (by simp only [isCWord_def, List.mem_inits])

namespace IsCWord

variable {n k : ℕ} {w : List (Fin n)}

/-- If `IsCWord n k w` holds, then `k ≤ n`. -/
theorem le (hw : IsCWord n k w) : k ≤ n := by
  rw [← hw.1]; exact (Finset.card_le_univ _).trans (by simp)

/-- The sets of letters occurring `3` times and `2` times in `w` are disjoint. -/
private lemma disjoint_filter_count : Disjoint (Finset.univ.filter fun a : Fin n ↦ w.count a = 3)
    (Finset.univ.filter fun a : Fin n ↦ w.count a = 2) := by
  rw [Finset.disjoint_filter]; intro a _ h3 h2; omega

/-- Every letter `a : Fin n` occurs either `3` times or `2` times in `w ∈ C_{n,k}`. -/
theorem count_eq_three_or_two (hw : IsCWord n k w) (a : Fin n) :
    w.count a = 3 ∨ w.count a = 2 := by
  let S₃ := Finset.univ.filter fun x : Fin n ↦ w.count x = 3
  let S₂ := Finset.univ.filter fun x : Fin n ↦ w.count x = 2
  have hcard : (S₃ ∪ S₂).card = (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_union_of_disjoint disjoint_filter_count, hw.1, hw.2.1,
      Nat.add_sub_of_le hw.le, Finset.card_univ, Fintype.card_fin]
  have hunion : S₃ ∪ S₂ = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
  rcases Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ a) with h3 | h2
  · exact Or.inl (Finset.mem_filter.mp h3).2
  · exact Or.inr (Finset.mem_filter.mp h2).2

/-- Every letter in `Fin n` occurs at least twice in `w ∈ C_{n,k}`. -/
theorem two_le_count (hw : IsCWord n k w) (a : Fin n) : 2 ≤ w.count a := by
  rcases hw.count_eq_three_or_two a with h3 | h2 <;> omega

/-- Every letter in `Fin n` occurs at most `3` times in `w ∈ C_{n,k}`. -/
theorem count_le_three (hw : IsCWord n k w) (a : Fin n) : w.count a ≤ 3 := by
  rcases hw.count_eq_three_or_two a with h3 | h2 <;> omega

/-- Every letter in `Fin n` has positive count in `w ∈ C_{n,k}`. -/
theorem count_pos (hw : IsCWord n k w) (a : Fin n) : 0 < w.count a := by
  have := hw.two_le_count a; omega

/-- In the full word `w`, letter counts are antitone: `i ≤ j → w.count j ≤ w.count i`. -/
theorem count_antitone (hw : IsCWord n k w) {i j : Fin n} (hij : i ≤ j) :
    w.count j ≤ w.count i := by
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact (hw.2.2 w List.prefix_rfl i j hlt).resolve_left (hw.count_pos i).ne'
  · exact le_rfl

/-- Section 2 (line 119): the letters that occur three times in `w ∈ C_{n,k}` are `i.1 < k`. -/
theorem count_eq_three_iff (hw : IsCWord n k w) (i : Fin n) : w.count i = 3 ↔ i.1 < k := by
  let S₃ := Finset.univ.filter fun a : Fin n ↦ w.count a = 3
  constructor
  · intro hi3
    have hsub : Finset.Iic i ⊆ S₃ := fun a ha ↦ by
      rw [Finset.mem_filter]
      have := hw.count_antitone (Finset.mem_Iic.mp ha); have := hw.count_le_three a
      exact ⟨Finset.mem_univ a, by omega⟩
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iic, hw.1] at hcard; omega
  · intro hik; by_contra hnot3
    have hi2 : w.count i = 2 := (hw.count_eq_three_or_two i).resolve_left hnot3
    have hsub : S₃ ⊆ Finset.Iio i := fun a ha ↦ by
      rw [Finset.mem_Iio]; by_contra hnotlt
      have := hw.count_antitone (not_lt.mp hnotlt); have := (Finset.mem_filter.mp ha).2; omega
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iio, hw.1] at hcard; omega

/-- The letters that occur twice in `w ∈ C_{n,k}` are the letters with `k ≤ i.1`. -/
theorem count_eq_two_iff (hw : IsCWord n k w) (i : Fin n) : w.count i = 2 ↔ k ≤ i.1 := by
  rcases hw.count_eq_three_or_two i with h3 | h2
  · have := (hw.count_eq_three_iff i).mp h3; omega
  · have : ¬ i.1 < k := fun hk ↦ by have := (hw.count_eq_three_iff i).mpr hk; omega
    omega

/-- Every word `w` satisfying `IsCWord n k w` has length `2 * n + k`. -/
theorem length_eq (hw : IsCWord n k w) : w.length = 2 * n + k := by
  rw [list_length_eq_sum_count]
  let S₃ := Finset.univ.filter fun a : Fin n ↦ w.count a = 3
  let S₂ := Finset.univ.filter fun a : Fin n ↦ w.count a = 2
  have hunion : S₃ ∪ S₂ = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_union_of_disjoint disjoint_filter_count, hw.1, hw.2.1,
      Nat.add_sub_of_le hw.le, Finset.card_univ, Fintype.card_fin]
  rw [← hunion, Finset.sum_union disjoint_filter_count,
    Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2,
    Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hw.1, hw.2.1]
  have := hw.le; omega

/-- Second-occurrence ordering in $\mathcal{C}_{n,k}$: for `p <+: w` and `i < j`,
`2 ≤ p.count j → 2 ≤ p.count i`. -/
theorem two_le_count_prefix_of_lt (hw : IsCWord n k w) {p : List (Fin n)} (hp : p <+: w)
    {i j : Fin n} (hij : i < j) (hj : 2 ≤ p.count j) : 2 ≤ p.count i := by
  rcases hw.2.2 p hp i j hij with hp0 | hle
  · obtain ⟨p', hpp', hp'w, hp'1⟩ := exists_prefix_count_eq_one hp hp0 (hw.count_pos i)
    have hj' : 2 ≤ p'.count j := hj.trans (hpp'.count_le j)
    rcases hw.2.2 p' hp'w i j hij with h0' | hle' <;> omega
  · exact hj.trans hle

/-- Third-occurrence ordering in $\mathcal{C}_{n,k}$: `3 ≤ p.count j → 3 ≤ p.count i`. -/
theorem three_le_count_prefix_of_lt (hw : IsCWord n k w) {p : List (Fin n)} (hp : p <+: w)
    {i j : Fin n} (hij : i < j) (hj : 3 ≤ p.count j) : 3 ≤ p.count i := by
  have hi2 : 2 ≤ p.count i := hw.two_le_count_prefix_of_lt hp hij (by omega)
  rcases hw.2.2 p hp i j hij with hp0 | hle <;> omega

end IsCWord

/-- Characterization of $\mathcal{C}_{n,0}$ (`IsCWord n 0 w`). -/
theorem isCWord_zero_iff {n : ℕ} {w : List (Fin n)} : IsCWord n 0 w ↔
    (∀ i : Fin n, w.count i = 2) ∧ ∀ p : List (Fin n), p <+: w →
      ∀ i j : Fin n, i < j → p.count j = 2 → p.count i = 2 := by
  constructor
  · intro hw
    refine ⟨fun i ↦ (hw.count_eq_two_iff i).mpr (Nat.zero_le _), fun p hp i j hij hj2 ↦ ?_⟩
    have := hw.two_le_count_prefix_of_lt hp hij hj2.ge
    have := (hp.count_le i).trans ((hw.count_eq_two_iff i).mpr (Nat.zero_le _)).le; omega
  · rintro ⟨hcount, hord⟩
    refine ⟨?_, ?_, fun p hp i j hij ↦ ?_⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro a _; rw [hcount a]; decide
    · have : (Finset.univ.filter fun a : Fin n ↦ w.count a = 2) = Finset.univ := by
        ext a; simp [hcount a]
      rw [this, Finset.card_univ, Fintype.card_fin, Nat.sub_zero]
    · by_cases hi0 : p.count i = 0
      · exact Or.inl hi0
      · right
        have hj_le : p.count j ≤ 2 := (hp.count_le j).trans (hcount j).le
        rcases eq_or_lt_of_le hj_le with hj2 | hj1
        · rw [hj2, hord p hp i j hij hj2]
        · omega

/-- The finite type $\mathcal{C}_{n,k}$ of words satisfying Definition 2 (`IsCWord n k`). -/
abbrev CWord (n k : ℕ) : Type := {w : List (Fin n) // IsCWord n k w}

namespace CWord

/-- Equivalence between `CWord n k` and functions `Fin (2 * n + k) → Fin n` in `IsCWord n k`. -/
def equivFinFunSubtype (n k : ℕ) :
    CWord n k ≃ {f : Fin (2 * n + k) → Fin n // IsCWord n k (List.ofFn f)} where
  toFun w := ⟨fun i ↦ w.1[i.1]'(by rw [w.2.length_eq]; exact i.2), by
    have : List.ofFn (fun i : Fin (2 * n + k) ↦
        w.1[i.1]'(by rw [w.2.length_eq]; exact i.2)) = w.1 :=
      List.ext_getElem (by simp [w.2.length_eq]) fun i hi₁ hi₂ ↦ by simp
    rw [this]; exact w.2⟩
  invFun f := ⟨List.ofFn f.1, f.2⟩
  left_inv w := by ext1; exact List.ext_getElem (by simp [w.2.length_eq]) fun i hi₁ hi₂ ↦ by simp
  right_inv f := by ext i; simp

/-- Finite type instance on `CWord n k` ($\mathcal{C}_{n,k}$). -/
instance instFintype (n k : ℕ) : Fintype (CWord n k) :=
  Fintype.ofEquiv _ (equivFinFunSubtype n k).symm

end CWord

/-! ### Section 2: The Word Subclass $\mathcal{H}_{n,k}$ (`IsHWord`, `HWord`) and Example 1 -/

/-- Definition 4 of `arXiv:2110.03842v1`: `w : List (Fin n)` belongs to $\mathcal{H}_{n,k}$
(`IsHWord n k w`) if `IsCWord n k w` holds and every letter immediately preceding the third
occurrence of any letter `b` is the second occurrence of that preceding letter `a`. -/
def IsHWord (n k : ℕ) (w : List (Fin n)) : Prop := IsCWord n k w ∧
  ∀ (p : List (Fin n)) (a b : Fin n), p ++ [a, b] <+: w →
    (p ++ [a, b]).count b = 3 → (p ++ [a]).count a = 2

/-- Definitional unfolding of `IsHWord`. -/
lemma isHWord_def (n k : ℕ) (w : List (Fin n)) : IsHWord n k w = (IsCWord n k w ∧
    ∀ (p : List (Fin n)) (a b : Fin n), p ++ [a, b] <+: w →
      (p ++ [a, b]).count b = 3 → (p ++ [a]).count a = 2) := rfl

/-- Decidability of `IsHWord n k w` via `w.inits`. -/
instance instDecidablePredIsHWord (n k : ℕ) : DecidablePred (IsHWord n k) := fun w ↦
  decidable_of_iff
    (IsCWord n k w ∧
      ∀ p ∈ w.inits, ∀ a : Fin n, ∀ b : Fin n, p ++ [a, b] <+: w →
        (p ++ [a, b]).count b = 3 → (p ++ [a]).count a = 2)
    (by
      rw [isHWord_def]
      refine and_congr_right' ⟨fun h p a b hp hb ↦ ?_, fun h p _ a b hp hb ↦ h p a b hp hb⟩
      exact h p ((List.mem_inits (s := p) (t := w)).mpr (List.IsPrefix.trans ⟨[a, b], rfl⟩ hp))
        a b hp hb)

/-- When `k = 0`, `IsHWord n 0 w` is equivalent to `IsCWord n 0 w`. -/
@[simp] theorem isHWord_zero_iff {n : ℕ} {w : List (Fin n)} : IsHWord n 0 w ↔ IsCWord n 0 w := by
  refine ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, fun p a b hp hb ↦ ?_⟩⟩
  have := (hp.count_le b).trans ((hw.count_eq_two_iff b).mpr (Nat.zero_le _)).le; omega

/-- The finite type $\mathcal{H}_{n,k}$ of words satisfying Definition 4 (`IsHWord n k`). -/
abbrev HWord (n k : ℕ) : Type := {w : List (Fin n) // IsHWord n k w}

namespace HWord

/-- Forget the predecessor condition to obtain the underlying `CWord n k`. -/
def toCWord {n k : ℕ} (w : HWord n k) : CWord n k := ⟨w.1, w.2.1⟩

/-- Embedding of `HWord n k` ($\mathcal{H}_{n,k}$) into `CWord n k` ($\mathcal{C}_{n,k}$). -/
def subtypeEquiv (n k : ℕ) : HWord n k ≃ {w : CWord n k // IsHWord n k w.1} where
  toFun w := ⟨⟨w.1, w.2.1⟩, w.2⟩
  invFun w := ⟨w.1.1, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance on `HWord n k` ($\mathcal{H}_{n,k}$). -/
instance instFintype (n k : ℕ) : Fintype (HWord n k) :=
  Fintype.ofEquiv _ (subtypeEquiv n k).symm

end HWord

/-- When `k = 0`, $\mathcal{H}_{n,0}$ and $\mathcal{C}_{n,0}$ coincide: `HWord n 0 ≃ CWord n 0`. -/
def hWordZeroEquivCWordZero (n : ℕ) : HWord n 0 ≃ CWord n 0 where
  toFun w := ⟨w.1, w.2.1⟩
  invFun w := ⟨w.1, isHWord_zero_iff.mpr w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Example 1 of `arXiv:2110.03842v1` (lines 100–102): $ebadacbacdeb$ on $\mathrm{Fin}\ 5$. -/
def exampleWord52 : List (Fin 5) := [4, 1, 0, 3, 0, 2, 1, 0, 2, 3, 4, 1]

/-- Example 1 of `arXiv:2110.03842v1`: the word $ebadacbacdeb$ belongs to $\mathcal{H}_{5,2}$. -/
theorem isHWord_exampleWord52 : IsHWord 5 2 exampleWord52 := by decide

/-- The word $ebadacbacdeb$ as an element of `HWord 5 2` ($\mathcal{H}_{5,2}$). -/
def exampleHWord52 : HWord 5 2 := ⟨exampleWord52, isHWord_exampleWord52⟩

/-! ### Section 3: Ordered $k$-Tuples Without Repetition (`KTuple n k`) -/

/-- Ordered $k$-tuples without repetition $\{1, \dots, n\}^{\underline{k}}$ (Section 1). -/
abbrev KTuple (n k : ℕ) : Type := Fin k ↪ Finset.Icc 1 n

namespace KTuple

variable {n k : ℕ}

/-- Unique instance on `KTuple n 0` (the empty $0$-tuple). -/
scoped instance instUniqueZero (n : ℕ) : Unique (KTuple n 0) where
  default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  uniq t := by ext i; exact i.elim0

/-- The `k`-element finset of reticulation leaf labels appearing in `t : KTuple n k`. -/
def retLeaves (t : KTuple n k) : Finset (Finset.Icc 1 n) := Finset.univ.map t

/-- Definitional unfolding of `KTuple.retLeaves`. -/
lemma retLeaves_def (t : KTuple n k) : t.retLeaves = Finset.univ.map t := rfl

/-- Characterization of membership in `t.retLeaves`. -/
@[simp] theorem mem_retLeaves {t : KTuple n k} {x : Finset.Icc 1 n} :
    x ∈ t.retLeaves ↔ ∃ i : Fin k, t i = x := by simp [retLeaves]

/-- The finset `t.retLeaves` has cardinality `k`. -/
@[simp] theorem card_retLeaves (t : KTuple n k) : t.retLeaves.card = k := by simp [retLeaves]

/-- The complementary finset of tree leaf labels in `Finset.Icc 1 n` not appearing in `t`. -/
def treeLeaves (t : KTuple n k) : Finset (Finset.Icc 1 n) := Finset.univ \ t.retLeaves

/-- Definitional unfolding of `KTuple.treeLeaves`. -/
lemma treeLeaves_def (t : KTuple n k) : t.treeLeaves = Finset.univ \ t.retLeaves := rfl

/-- Characterization of membership in `t.treeLeaves`. -/
@[simp] theorem mem_treeLeaves {t : KTuple n k} {x : Finset.Icc 1 n} :
    x ∈ t.treeLeaves ↔ x ∉ t.retLeaves := by simp [treeLeaves]

/-- `t.retLeaves` and `t.treeLeaves` are disjoint. -/
theorem disjoint_retLeaves_treeLeaves (t : KTuple n k) :
    Disjoint t.retLeaves t.treeLeaves := disjoint_sdiff

/-- `t.retLeaves` and `t.treeLeaves` partition `Finset.univ`. -/
@[simp] theorem retLeaves_union_treeLeaves (t : KTuple n k) :
    t.retLeaves ∪ t.treeLeaves = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- For any `t : KTuple n k`, we have `k ≤ n`. -/
theorem le (t : KTuple n k) : k ≤ n := by
  have hcard : t.retLeaves.card ≤ (Finset.univ : Finset (Finset.Icc 1 n)).card :=
    Finset.card_le_univ _
  rw [card_retLeaves, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
    Nat.add_sub_cancel_right] at hcard; exact hcard

/-- The finset `t.treeLeaves` has cardinality `n - k`. -/
@[simp] theorem card_treeLeaves (t : KTuple n k) : t.treeLeaves.card = n - k := by
  rw [treeLeaves, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_coe, Nat.card_Icc, card_retLeaves, Nat.add_sub_cancel_right]

end KTuple

/-- Cardinality of `KTuple n k`: $n^{\underline{k}} = n! / (n-k)!$ (`n.descFactorial k`). -/
theorem card_kTuple (n k : ℕ) : Fintype.card (KTuple n k) = n.descFactorial k := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, Nat.card_Icc,
    Nat.add_sub_cancel_right]

/-! ### Section 4: Lemma 1 ($\mathcal{H}_{n,k} \simeq \mathcal{C}_{n,0} \times \binom{[n]}{k}$) -/

private theorem count_singleton_of_ne {α : Type*} [DecidableEq α] {a x : α} (h : a ≠ x) :
    ([x] : List α).count a = 0 := List.count_eq_zero.mpr (by simp [h])

/-- Appending `[x]` does not change the count of `a` when `a ≠ x`. -/
theorem count_append_singleton_of_ne {α : Type*} [DecidableEq α]
    (l : List α) {a x : α} (h : a ≠ x) : (l ++ [x]).count a = l.count a := by
  rw [List.count_append, count_singleton_of_ne h, add_zero]

/-- Appending `[a]` increments the count of `a` by `1`. -/
theorem count_append_singleton_self {α : Type*} [DecidableEq α]
    (l : List α) (a : α) : (l ++ [a]).count a = l.count a + 1 := by
  rw [List.count_append, List.count_singleton_self]

/-- If `p₁ <+: w` and `p₂ <+: w` with `p₁.length ≤ p₂.length`, then `p₁ <+: p₂`. -/
theorem prefix_of_prefix_length_le {α : Type*} {w p₁ p₂ : List α}
    (h₁ : p₁ <+: w) (h₂ : p₂ <+: w) (hlen : p₁.length ≤ p₂.length) : p₁ <+: p₂ := by
  induction p₁ generalizing p₂ w with
  | nil => exact List.nil_prefix
  | cons x t₁ ih =>
    rcases p₂ with _ | ⟨y, t₂⟩
    · simp at hlen
    · rcases w with _ | ⟨z, tw⟩
      · simp at h₁
      · rw [List.cons_prefix_cons] at h₁ h₂ ⊢
        exact ⟨h₁.1.trans h₂.1.symm, ih h₁.2 h₂.2 (by simpa using hlen)⟩

/-- In any list `w`, at most one prefix `p ++ [a] <+: w` has a given `(p ++ [a]).count a`. -/
theorem prefix_singleton_unique_of_count_eq {α : Type*} [DecidableEq α] {w p₁ p₂ : List α} {a : α}
    (h₁ : p₁ ++ [a] <+: w) (h₂ : p₂ ++ [a] <+: w)
    (hc : (p₁ ++ [a]).count a = (p₂ ++ [a]).count a) : p₁ = p₂ := by
  have hp₁ : p₁ <+: w := List.IsPrefix.trans ⟨[a], rfl⟩ h₁
  have hp₂ : p₂ <+: w := List.IsPrefix.trans ⟨[a], rfl⟩ h₂
  rcases lt_trichotomy p₁.length p₂.length with hlt | heq | hgt
  · have hcnt := (prefix_of_prefix_length_le h₁ hp₂ (by simp; omega)).count_le a
    rw [count_append_singleton_self, count_append_singleton_self] at hc
    rw [count_append_singleton_self] at hcnt; omega
  · exact (prefix_of_prefix_length_le hp₁ hp₂ heq.le).eq_of_length heq
  · have hcnt := (prefix_of_prefix_length_le h₂ hp₁ (by simp; omega)).count_le a
    rw [count_append_singleton_self, count_append_singleton_self] at hc
    rw [count_append_singleton_self] at hcnt; omega

/-- If `1 ≤ m` and `m ≤ w.count a`, some prefix `p ++ [a] <+: w` has `(p ++ [a]).count a = m`. -/
theorem exists_prefix_singleton_count_eq {α : Type*} [DecidableEq α]
    {w : List α} {a : α} {m : ℕ} (hm1 : 1 ≤ m) (hmw : m ≤ w.count a) :
    ∃ p : List α, p ++ [a] <+: w ∧ (p ++ [a]).count a = m := by
  induction w using List.reverseRecOn with
  | nil => simp at hmw; omega
  | append_singleton p x ih =>
    by_cases hmw' : m ≤ p.count a
    · obtain ⟨q, hqp, hqc⟩ := ih hmw'
      exact ⟨q, List.IsPrefix.trans hqp ⟨[x], rfl⟩, hqc⟩
    · have hxa : x = a := by
        by_contra hne; rw [count_append_singleton_of_ne p (Ne.symm hne)] at hmw; omega
      subst hxa; rw [count_append_singleton_self] at hmw
      exact ⟨p, List.prefix_rfl, by rw [count_append_singleton_self]; omega⟩

/-- Auxiliary function scanning `xs` with prefix `seen` and dropping `x` once `seen.count x = 2`. -/
def eraseThirdAux {n : ℕ} (seen : List (Fin n)) : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs =>
    if seen.count x = 2 then eraseThirdAux seen xs else x :: eraseThirdAux (seen ++ [x]) xs

/-- Erase the third (and any higher) occurrences of all letters in `w : List (Fin n)`. -/
def eraseThird {n : ℕ} (w : List (Fin n)) : List (Fin n) := eraseThirdAux [] w

/-- `eraseThirdAux` splits across list concatenation `p₁ ++ p₂`. -/
theorem eraseThirdAux_append {n : ℕ} (seen p₁ p₂ : List (Fin n)) :
    eraseThirdAux seen (p₁ ++ p₂) =
      eraseThirdAux seen p₁ ++ eraseThirdAux (seen ++ eraseThirdAux seen p₁) p₂ := by
  induction p₁ generalizing seen with
  | nil => simp [eraseThirdAux]
  | cons x p₁' ih =>
    simp only [List.cons_append, eraseThirdAux]
    split_ifs with h2
    · exact ih seen
    · simp [ih (seen ++ [x]), List.append_assoc]

/-- Count of `a` in `seen ++ eraseThirdAux seen xs` when `∀ b, seen.count b ≤ 2`. -/
theorem count_seen_append_eraseThirdAux {n : ℕ} (seen xs : List (Fin n))
    (hseen : ∀ b : Fin n, seen.count b ≤ 2) (a : Fin n) :
    (seen ++ eraseThirdAux seen xs).count a = min 2 ((seen ++ xs).count a) := by
  induction xs generalizing seen with
  | nil => simp only [eraseThirdAux, List.append_nil, right_eq_inf]; exact hseen a
  | cons x rest ih =>
    simp only [eraseThirdAux]; split_ifs with hx2
    · rw [ih seen hseen]
      by_cases hax : a = x
      · subst hax
        have h1 : 2 ≤ (seen ++ rest).count a := by rw [List.count_append, hx2]; omega
        have h2 : 2 ≤ (seen ++ a :: rest).count a := by
          rw [List.count_append, List.count_cons_self, hx2]; omega
        omega
      · simp [List.count_append, Ne.symm hax]
    · have hseen' : ∀ b : Fin n, (seen ++ [x]).count b ≤ 2 := fun b ↦ by
        by_cases hbx : b = x
        · subst hbx; have := hseen b; rw [count_append_singleton_self]; omega
        · rw [count_append_singleton_of_ne seen hbx]; exact hseen b
      have hassoc : seen ++ x :: eraseThirdAux (seen ++ [x]) rest =
          (seen ++ [x]) ++ eraseThirdAux (seen ++ [x]) rest := by simp [List.append_assoc]
      rw [hassoc, ih (seen ++ [x]) hseen']; simp [List.append_assoc]

/-- In `eraseThird w`, the count of any letter `a` is `min 2 (w.count a)`. -/
@[simp] theorem count_eraseThird {n : ℕ} (w : List (Fin n)) (a : Fin n) :
    (eraseThird w).count a = min 2 (w.count a) := by
  simpa [eraseThird] using count_seen_append_eraseThirdAux [] w (by simp) a

/-- Every prefix `p₀` of `seen ++ eraseThirdAux seen xs` extending `seen` comes from a prefix `p`
of `p_seen ++ xs`. -/
theorem exists_prefix_of_prefix_eraseThirdAux {n : ℕ}
    (p_seen seen xs : List (Fin n)) (hinv : ∀ a : Fin n, seen.count a = min 2 (p_seen.count a))
    {p₀ : List (Fin n)} (hp₀ : p₀ <+: seen ++ eraseThirdAux seen xs) (hseen : seen <+: p₀) :
    ∃ p : List (Fin n), p <+: p_seen ++ xs ∧ ∀ a : Fin n, p₀.count a = min 2 (p.count a) := by
  induction xs generalizing p_seen seen with
  | nil =>
    simp only [eraseThirdAux, List.append_nil] at hp₀ ⊢
    have heq : p₀ = seen := hp₀.eq_of_length (hp₀.length_le.antisymm hseen.length_le)
    exact ⟨p_seen, List.prefix_rfl, fun a ↦ heq ▸ hinv a⟩
  | cons x rest ih =>
    simp only [eraseThirdAux] at hp₀; split_ifs at hp₀ with hx2
    · have hinv' : ∀ a : Fin n, seen.count a = min 2 ((p_seen ++ [x]).count a) := fun a ↦ by
        by_cases hax : a = x
        · subst hax; have := hinv a; rw [hx2, count_append_singleton_self]; omega
        · rw [hinv a, count_append_singleton_of_ne p_seen hax]
      obtain ⟨p, hp, hcnt⟩ := ih (p_seen ++ [x]) seen hinv' hp₀ hseen
      exact ⟨p, by simpa [List.append_assoc] using hp, hcnt⟩
    · have hassoc : seen ++ x :: eraseThirdAux (seen ++ [x]) rest =
          (seen ++ [x]) ++ eraseThirdAux (seen ++ [x]) rest := by simp [List.append_assoc]
      rw [hassoc] at hp₀; by_cases hlen : p₀.length ≤ seen.length
      · have heq : p₀ = seen := (hseen.eq_of_length (hseen.length_le.antisymm hlen)).symm
        exact ⟨p_seen, ⟨x :: rest, rfl⟩, fun a ↦ heq ▸ hinv a⟩
      · have hseen' : seen ++ [x] <+: p₀ :=
          prefix_of_prefix_length_le ⟨eraseThirdAux (seen ++ [x]) rest, rfl⟩ hp₀ (by simp; omega)
        have hinv' : ∀ a : Fin n, (seen ++ [x]).count a = min 2 ((p_seen ++ [x]).count a) :=
          fun a ↦ by
            by_cases hax : a = x
            · subst hax; have := hinv a
              rw [count_append_singleton_self, count_append_singleton_self, hinv a]; omega
            · rw [count_append_singleton_of_ne seen hax, count_append_singleton_of_ne p_seen hax,
                hinv a]
        obtain ⟨p, hp, hcnt⟩ := ih (p_seen ++ [x]) (seen ++ [x]) hinv' hp₀ hseen'
        exact ⟨p, by simpa [List.append_assoc] using hp, hcnt⟩

/-- Every prefix `p₀ <+: eraseThird w` comes from a prefix `p <+: w` with `min 2` counts. -/
theorem exists_prefix_of_prefix_eraseThird {n : ℕ} {w p₀ : List (Fin n)}
    (hp₀ : p₀ <+: eraseThird w) :
    ∃ p : List (Fin n), p <+: w ∧ ∀ a : Fin n, p₀.count a = min 2 (p.count a) := by
  simpa using exists_prefix_of_prefix_eraseThirdAux [] [] w (by simp) hp₀ List.nil_prefix

/-- Lemma 1 forward word property: if `w ∈ C_{n,k}`, then `eraseThird w ∈ C_{n,0}`. -/
theorem IsCWord.isCWord_zero_eraseThird {n k : ℕ} {w : List (Fin n)} (hw : IsCWord n k w) :
    IsCWord n 0 (eraseThird w) := by
  rw [isCWord_zero_iff]
  refine ⟨fun i ↦ by rw [count_eraseThird]; have := hw.two_le_count i; omega,
    fun p₀ hp₀ i j hij hj2 ↦ ?_⟩
  obtain ⟨p, hpw, hcnt⟩ := exists_prefix_of_prefix_eraseThird hp₀
  have hi : 2 ≤ p.count i := hw.two_le_count_prefix_of_lt hpw hij (by have := hcnt j; omega)
  have := hcnt i; omega

/-- Rank `(A.filter (· < a)).card` of `a : Fin n` in `A : Finset (Fin n)`. -/
def thirdLetterOf {n : ℕ} (A : Finset (Fin n)) (a : Fin n) : Fin n :=
  ⟨(A.filter (· < a)).card,
    (Finset.card_le_card (s := A.filter (· < a)) (t := Finset.Iio a) fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_Iio] at hx ⊢; exact hx.2).trans_lt
      (by rw [Fin.card_Iio]; exact a.2)⟩

/-- The underlying natural number of `thirdLetterOf A a` is `(A.filter (· < a)).card`. -/
@[simp] theorem val_thirdLetterOf {n : ℕ} (A : Finset (Fin n)) (a : Fin n) :
    (thirdLetterOf A a).1 = (A.filter (· < a)).card := rfl

/-- For every `A : Finset (Fin n)` and `a : Fin n`, `thirdLetterOf A a ≤ a`. -/
theorem thirdLetterOf_le {n : ℕ} (A : Finset (Fin n)) (a : Fin n) : thirdLetterOf A a ≤ a := by
  change (A.filter (· < a)).card ≤ a.1; rw [← Fin.card_Iio a]
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Iio] at hx ⊢; exact hx.2

/-- If `a₁ ∈ A` and `a₁ < a₂`, then `thirdLetterOf A a₁ < thirdLetterOf A a₂`. -/
theorem thirdLetterOf_lt_of_lt {n : ℕ} {A : Finset (Fin n)} {a₁ a₂ : Fin n}
    (ha₁ : a₁ ∈ A) (hlt : a₁ < a₂) : thirdLetterOf A a₁ < thirdLetterOf A a₂ := by
  change (A.filter (· < a₁)).card < (A.filter (· < a₂)).card
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
  · have := hsub (Finset.mem_filter.mpr ⟨ha₁, hlt⟩); simp at this

/-- `thirdLetterOf A` is injective on `A`. -/
theorem thirdLetterOf_injOn {n : ℕ} (A : Finset (Fin n)) : Set.InjOn (thirdLetterOf A) A := by
  intro a₁ ha₁ a₂ ha₂ heq
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exact absurd (thirdLetterOf_lt_of_lt ha₁ hlt) (by simp [heq])
  · rfl
  · exact absurd (thirdLetterOf_lt_of_lt ha₂ hgt) (by simp [heq])

/-- For any `a ∈ A`, `(thirdLetterOf A a).1 < A.card`. -/
theorem val_thirdLetterOf_lt_card {n : ℕ} {A : Finset (Fin n)} {a : Fin n} (ha : a ∈ A) :
    (thirdLetterOf A a).1 < A.card := by
  rw [val_thirdLetterOf]
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
  have := hsub ha; simp at this

/-- The image of `A` under `thirdLetterOf A` is `{b : Fin n | b.1 < A.card}`. -/
theorem image_thirdLetterOf {n : ℕ} (A : Finset (Fin n)) :
    A.image (thirdLetterOf A) = Finset.univ.filter (fun b : Fin n ↦ b.1 < A.card) := by
  refine Finset.eq_of_subset_of_card_le (fun b hb ↦ ?_) ?_
  · rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, val_thirdLetterOf_lt_card ha⟩
  · rw [Finset.card_image_of_injOn (thirdLetterOf_injOn A)]
    have hle : (Finset.univ.filter (fun b : Fin n ↦ b.1 < A.card)).card ≤
        (Finset.range A.card).card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun b hb ↦ ?_) (fun b₁ _ b₂ _ ↦ Fin.ext)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hb ⊢; exact hb
    simpa using hle

/-- A letter `b : Fin n` is `thirdLetterOf A a` for some `a ∈ A` iff `b.1 < A.card`. -/
theorem exists_thirdLetterOf_eq_iff {n : ℕ} (A : Finset (Fin n)) (b : Fin n) :
    (∃ a ∈ A, thirdLetterOf A a = b) ↔ b.1 < A.card := by
  rw [← Finset.mem_image, image_thirdLetterOf, Finset.mem_filter]; simp

/-- Computable decision procedure for whether `a : Fin n` immediately precedes the third
occurrence of some letter in `w`. -/
def decidableExistsThirdPred {n : ℕ} (w : List (Fin n)) (a : Fin n) :
    Decidable (∃ p : List (Fin n), ∃ x : Fin n, p ++ [a, x] <+: w ∧ (p ++ [a, x]).count x = 3) :=
  decidable_of_iff
    (∃ p ∈ w.inits, ∃ x : Fin n, p ++ [a, x] <+: w ∧ (p ++ [a, x]).count x = 3)
    ⟨fun ⟨p, _, x, hp, hx⟩ ↦ ⟨p, x, hp, hx⟩, fun ⟨p, x, hp, hx⟩ ↦
      ⟨p, (List.mem_inits (s := p) (t := w)).mpr (List.IsPrefix.trans ⟨[a, x], rfl⟩ hp), x,
        hp, hx⟩⟩

/-- Finset of letters immediately preceding a third occurrence in `w` (Lemma 1, line 127). -/
def thirdPredecessors {n : ℕ} (w : List (Fin n)) : Finset (Fin n) :=
  @Finset.filter (Fin n)
    (fun a : Fin n ↦ ∃ p : List (Fin n), ∃ x : Fin n, p ++ [a, x] <+: w ∧ (p ++ [a, x]).count x = 3)
    (decidableExistsThirdPred w) Finset.univ

/-- Characterization of membership in `thirdPredecessors w`. -/
@[simp] theorem mem_thirdPredecessors {n : ℕ} {w : List (Fin n)} {a : Fin n} :
    a ∈ thirdPredecessors w ↔
      ∃ p : List (Fin n), ∃ x : Fin n, p ++ [a, x] <+: w ∧ (p ++ [a, x]).count x = 3 := by
  unfold thirdPredecessors
  rw [@Finset.mem_filter _ _ (decidableExistsThirdPred w)]
  simp

/-- Auxiliary scanner inserting `thirdLetterOf A a` after the second occurrence of each `a ∈ A`. -/
def insertThirdAux {n : ℕ} (A : Finset (Fin n)) (seen : List (Fin n)) :
    List (Fin n) → List (Fin n)
  | [] => []
  | a :: xs =>
    if seen.count a = 1 ∧ a ∈ A then a :: thirdLetterOf A a :: insertThirdAux A (seen ++ [a]) xs
    else a :: insertThirdAux A (seen ++ [a]) xs

/-- Insert `thirdLetterOf A a` after the second occurrence of each `a ∈ A` in `w₀`. -/
def insertThird {n : ℕ} (A : Finset (Fin n)) (w₀ : List (Fin n)) : List (Fin n) :=
  insertThirdAux A [] w₀

/-- `insertThirdAux` splits across list concatenation `s₁ ++ s₂`. -/
theorem insertThirdAux_append {n : ℕ} (A : Finset (Fin n)) (seen s₁ s₂ : List (Fin n)) :
    insertThirdAux A seen (s₁ ++ s₂) =
      insertThirdAux A seen s₁ ++ insertThirdAux A (seen ++ s₁) s₂ := by
  induction s₁ generalizing seen with
  | nil => simp [insertThirdAux]
  | cons a s₁' ih =>
    simp only [List.cons_append, insertThirdAux]
    split_ifs <;> simp [ih (seen ++ [a]), List.append_assoc]

/-- `insertThird` on `p₀ ++ s` equals `insertThird A p₀ ++ insertThirdAux A p₀ s`. -/
theorem insertThird_append {n : ℕ} (A : Finset (Fin n)) (p₀ s : List (Fin n)) :
    insertThird A (p₀ ++ s) = insertThird A p₀ ++ insertThirdAux A p₀ s := by
  simpa [insertThird] using insertThirdAux_append A [] p₀ s

/-- Right-inverse helper: `eraseThirdAux seen (insertThirdAux A seen xs) = xs`. -/
theorem IsCWord.eraseThirdAux_insertThirdAux {n : ℕ} {seen xs : List (Fin n)}
    (hw₀ : IsCWord n 0 (seen ++ xs)) (A : Finset (Fin n)) :
    eraseThirdAux seen (insertThirdAux A seen xs) = xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons a rest ih =>
    have hcount_a : (seen ++ a :: rest).count a = 2 := (isCWord_zero_iff.mp hw₀).1 a
    have hseen_a : seen.count a ≠ 2 := by
      rw [List.count_append, List.count_cons_self] at hcount_a; omega
    have hw₀' : IsCWord n 0 ((seen ++ [a]) ++ rest) := by simpa [List.append_assoc] using hw₀
    simp only [insertThirdAux]; split_ifs with hcond
    · simp only [eraseThirdAux, hseen_a, ↓reduceIte]
      have hb2 : (seen ++ [a]).count (thirdLetterOf A a) = 2 := by
        have ha2 : (seen ++ [a]).count a = 2 := by rw [count_append_singleton_self, hcond.1]
        rcases lt_or_eq_of_le (thirdLetterOf_le A a) with hlt | heq
        · exact (isCWord_zero_iff.mp hw₀').2 (seen ++ [a]) ⟨rest, rfl⟩ _ a hlt ha2
        · rw [heq]; exact ha2
      simp only [hb2, ↓reduceIte, ih hw₀']
    · simp only [eraseThirdAux, hseen_a, ↓reduceIte, ih hw₀']

/-- Erasing the third occurrences from `insertThird A w₀` recovers `w₀` for `w₀ ∈ C_{n,0}`. -/
@[simp] theorem IsCWord.eraseThird_insertThird {n : ℕ} {w₀ : List (Fin n)}
    (hw₀ : IsCWord n 0 w₀) (A : Finset (Fin n)) : eraseThird (insertThird A w₀) = w₀ :=
  hw₀.eraseThirdAux_insertThirdAux (seen := []) A

/-- If `p₀ <+: w₀ ∈ C_{n,0}` has `p₀.count a = 1` and `p₀.count z = 2`, `thirdLetterOf A z ≠ a`. -/
theorem IsCWord.thirdLetterOf_ne_of_count_eq_one {n : ℕ} {w₀ p₀ : List (Fin n)}
    (hw₀ : IsCWord n 0 w₀) (hp₀ : p₀ <+: w₀) (A : Finset (Fin n))
    {a z : Fin n} (ha1 : p₀.count a = 1) (hz2 : p₀.count z = 2) : thirdLetterOf A z ≠ a := by
  intro heq
  rcases lt_or_eq_of_le (heq ▸ thirdLetterOf_le A z) with hlt | rfl
  · have := (isCWord_zero_iff.mp hw₀).2 p₀ hp₀ a z hlt hz2; omega
  · omega

/-- Letter-count formula for `insertThird A p₀` on any prefix `p₀ <+: w₀` of `w₀ ∈ C_{n,0}`. -/
theorem IsCWord.count_insertThird_prefix {n : ℕ} {w₀ p₀ : List (Fin n)}
    (hw₀ : IsCWord n 0 w₀) (hp₀ : p₀ <+: w₀) (A : Finset (Fin n)) (b : Fin n) :
    (insertThird A p₀).count b =
      p₀.count b + if ∃ a ∈ A, p₀.count a = 2 ∧ thirdLetterOf A a = b then 1 else 0 := by
  induction p₀ using List.reverseRecOn with
  | nil => simp [insertThird, insertThirdAux]
  | append_singleton r a ih =>
    have hr : r <+: w₀ := List.IsPrefix.trans ⟨[a], rfl⟩ hp₀
    rw [insertThird_append, List.count_append, ih hr]; dsimp only [insertThirdAux]
    by_cases hcond : r.count a = 1 ∧ a ∈ A
    · rw [ite_eq_left hcond]; rcases hcond with ⟨hra1, haA⟩
      have hpair : ([a, thirdLetterOf A a] : List (Fin n)).count b =
          ([a] : List (Fin n)).count b + ([thirdLetterOf A a] : List (Fin n)).count b := by
        rw [← List.singleton_append, List.count_append]
      rw [hpair, List.count_append]; by_cases hab : thirdLetterOf A a = b
      · have hnot_old : ¬ ∃ x ∈ A, r.count x = 2 ∧ thirdLetterOf A x = b := by
          rintro ⟨x, hxA, hx2, hxb⟩
          have := thirdLetterOf_injOn A hxA haA (hxb.trans hab.symm); subst this; omega
        have hnew : ∃ x ∈ A, (r ++ [a]).count x = 2 ∧ thirdLetterOf A x = b :=
          ⟨a, haA, by rw [count_append_singleton_self, hra1], hab⟩
        rw [ite_eq_right hnot_old, ite_eq_left hnew, hab, List.count_singleton_self]; omega
      · rw [count_singleton_of_ne (Ne.symm hab)]
        have heq_ex : (∃ x ∈ A, (r ++ [a]).count x = 2 ∧ thirdLetterOf A x = b) ↔
            (∃ x ∈ A, r.count x = 2 ∧ thirdLetterOf A x = b) := by
          refine exists_congr fun x ↦ and_congr_right fun _ ↦ and_congr_left fun hxb ↦ ?_
          rw [count_append_singleton_of_ne r (fun h : x = a ↦ hab (h ▸ hxb))]
        by_cases hex : ∃ x ∈ A, r.count x = 2 ∧ thirdLetterOf A x = b
        · rw [ite_eq_left hex, ite_eq_left (heq_ex.mpr hex)]; omega
        · rw [ite_eq_right hex, ite_eq_right (mt heq_ex.mp hex)]; omega
    · rw [ite_eq_right hcond, List.count_append]
      have hra_le : (r ++ [a]).count a ≤ 2 :=
        (hp₀.count_le a).trans ((isCWord_zero_iff.mp hw₀).1 a).le
      have heq_ex : (∃ x ∈ A, (r ++ [a]).count x = 2 ∧ thirdLetterOf A x = b) ↔
          (∃ x ∈ A, r.count x = 2 ∧ thirdLetterOf A x = b) := by
        refine exists_congr fun x ↦ and_congr_right fun hxA ↦ and_congr_left fun _ ↦ ?_
        by_cases hxa : x = a
        · subst hxa; have : r.count x ≠ 1 := fun h1 ↦ hcond ⟨h1, hxA⟩
          rw [count_append_singleton_self] at hra_le ⊢; omega
        · rw [count_append_singleton_of_ne r hxa]
      by_cases hex : ∃ x ∈ A, r.count x = 2 ∧ thirdLetterOf A x = b
      · rw [ite_eq_left hex, ite_eq_left (heq_ex.mpr hex)]; omega
      · rw [ite_eq_right hex, ite_eq_right (mt heq_ex.mp hex)]; omega

/-- Full-word letter counts of `insertThird A w₀` for `w₀` in $\mathcal{C}_{n,0}$. -/
theorem IsCWord.count_insertThird {n : ℕ} {w₀ : List (Fin n)}
    (hw₀ : IsCWord n 0 w₀) (A : Finset (Fin n)) (b : Fin n) :
    (insertThird A w₀).count b = 2 + if b.1 < A.card then 1 else 0 := by
  rw [hw₀.count_insertThird_prefix List.prefix_rfl A b, (isCWord_zero_iff.mp hw₀).1 b]
  have hiff : (∃ a ∈ A, w₀.count a = 2 ∧ thirdLetterOf A a = b) ↔ b.1 < A.card := by
    rw [← exists_thirdLetterOf_eq_iff]
    exact exists_congr fun a ↦ and_congr_right fun _ ↦ by simp [(isCWord_zero_iff.mp hw₀).1 a]
  by_cases hb : b.1 < A.card
  · rw [ite_eq_left hb, ite_eq_left (hiff.mpr hb)]
  · rw [ite_eq_right hb, ite_eq_right (mt hiff.mp hb)]

/-- Prefixes `q <+: insertThird A p₀`: either `insertThird A r` or `insertThird A r ++ [a]`. -/
theorem prefix_insertThird_cases {n : ℕ} (A : Finset (Fin n)) {p₀ q : List (Fin n)}
    (hq : q <+: insertThird A p₀) :
    (∃ r : List (Fin n), r <+: p₀ ∧ q = insertThird A r) ∨ ∃ (r : List (Fin n)) (a : Fin n),
      r ++ [a] <+: p₀ ∧ r.count a = 1 ∧ a ∈ A ∧ q = insertThird A r ++ [a] := by
  induction p₀ using List.reverseRecOn with
  | nil =>
    simp only [insertThird, insertThirdAux, List.prefix_nil] at hq
    exact Or.inl ⟨[], List.nil_prefix, hq⟩
  | append_singleton r a ih =>
    have hq0 : q <+: insertThird A (r ++ [a]) := hq
    have hfull : insertThird A (r ++ [a]) = insertThird A r ++ insertThirdAux A r [a] :=
      insertThird_append A r [a]
    by_cases hlen : q.length ≤ (insertThird A r).length
    · rcases ih (prefix_of_prefix_length_le hq (hfull ▸ ⟨insertThirdAux A r [a], rfl⟩) hlen) with
        ⟨r', hr', rfl⟩ | ⟨r', a', hr', hc, ha', rfl⟩
      · exact Or.inl ⟨r', List.IsPrefix.trans hr' ⟨[a], rfl⟩, rfl⟩
      · exact Or.inr ⟨r', a', List.IsPrefix.trans hr' ⟨[a], rfl⟩, hc, ha', rfl⟩
    · rw [hfull] at hq; dsimp only [insertThirdAux] at hq
      by_cases hcond : r.count a = 1 ∧ a ∈ A
      · rw [ite_eq_left hcond] at hq
        have hq_le : q.length ≤ (insertThird A r).length + 2 := by simpa using hq.length_le
        by_cases hlen1 : q.length = (insertThird A r).length + 1
        · have hsub : q <+: insertThird A r ++ [a] :=
            prefix_of_prefix_length_le hq ⟨[thirdLetterOf A a], by simp [List.append_assoc]⟩
              (by simp [hlen1])
          exact Or.inr ⟨r, a, List.prefix_rfl, hcond.1, hcond.2,
            hsub.eq_of_length (by simp [hlen1])⟩
        · have hlen2 : q.length = (insertThird A (r ++ [a])).length := by
            rw [hfull]; dsimp only [insertThirdAux]; rw [ite_eq_left hcond]; simp; omega
          exact Or.inl ⟨r ++ [a], List.prefix_rfl, hq0.eq_of_length hlen2⟩
      · rw [ite_eq_right hcond] at hq
        have hq_le : q.length ≤ (insertThird A r).length + 1 := by simpa using hq.length_le
        have hlen1 : q.length = (insertThird A (r ++ [a])).length := by
          rw [hfull]; dsimp only [insertThirdAux]; rw [ite_eq_right hcond]; simp; omega
        exact Or.inl ⟨r ++ [a], List.prefix_rfl, hq0.eq_of_length hlen1⟩

/-- If `r ++ [a] <+: w₀ ∈ C_{n,0}` with `r.count a = 1`, `(insertThird A r ++ [a]).count a = 2`. -/
theorem IsCWord.count_insertThird_append_singleton_eq_two {n : ℕ} {w₀ r : List (Fin n)}
    (hw₀ : IsCWord n 0 w₀) (A : Finset (Fin n)) {a : Fin n}
    (hra : r ++ [a] <+: w₀) (hra1 : r.count a = 1) : (insertThird A r ++ [a]).count a = 2 := by
  have hr : r <+: w₀ := List.IsPrefix.trans ⟨[a], rfl⟩ hra
  rw [count_append_singleton_self, hw₀.count_insertThird_prefix hr A a, hra1, ite_eq_right]
  rintro ⟨z, _, hz2, hza⟩; exact hw₀.thirdLetterOf_ne_of_count_eq_one hr A hra1 hz2 hza

/-- Characterization of `p ++ [x, y] <+: insertThird A w₀` with `(p ++ [x, y]).count y = 3`. -/
theorem IsCWord.prefix_pair_count_eq_three_insertThird_iff {n : ℕ} {w₀ p : List (Fin n)}
    (hw₀ : IsCWord n 0 w₀) (A : Finset (Fin n)) (x y : Fin n) :
    (p ++ [x, y] <+: insertThird A w₀ ∧ (p ++ [x, y]).count y = 3) ↔
      ∃ r : List (Fin n), r ++ [x] <+: w₀ ∧ r.count x = 1 ∧ x ∈ A ∧
        p = insertThird A r ∧ y = thirdLetterOf A x := by
  constructor
  · rintro ⟨hp, hy3⟩
    rcases prefix_insertThird_cases A hp with ⟨r₁, hr₁, heq⟩ | ⟨r, a, hra, hra1, haA, heq⟩
    · rcases r₁.eq_nil_or_concat with rfl | ⟨r, a, rfl⟩
      · simp [insertThird, insertThirdAux] at heq
      · rw [List.concat_eq_append] at hr₁ heq
        have hfull : insertThird A (r ++ [a]) = insertThird A r ++ insertThirdAux A r [a] :=
          insertThird_append A r [a]
        by_cases hcond : r.count a = 1 ∧ a ∈ A
        · rw [hfull] at heq; dsimp only [insertThirdAux] at heq; rw [ite_eq_left hcond] at heq
          have heq' : (p ++ [x]) ++ [y] = (insertThird A r ++ [a]) ++ [thirdLetterOf A a] := by
            simpa [List.append_assoc] using heq
          obtain ⟨hpx, hy_eq⟩ := List.append_inj' heq' rfl
          obtain ⟨rfl, hx_eq⟩ := List.append_inj' hpx rfl
          simp only [List.singleton_inj] at hy_eq hx_eq; subst hx_eq hy_eq
          exact ⟨r, hr₁, hcond.1, hcond.2, rfl, rfl⟩
        · have heq' : (p ++ [x]) ++ [y] = insertThird A r ++ [a] := by
            rw [hfull] at heq; dsimp only [insertThirdAux] at heq; rw [ite_eq_right hcond] at heq
            simpa [List.append_assoc] using heq
          obtain ⟨_, hy_eq⟩ := List.append_inj' heq' rfl
          simp only [List.singleton_inj] at hy_eq; subst hy_eq
          rw [heq, hw₀.count_insertThird_prefix hr₁ A y] at hy3
          have hle : (r ++ [y]).count y ≤ 2 :=
            (hr₁.count_le y).trans ((isCWord_zero_iff.mp hw₀).1 y).le
          have hy2 : (r ++ [y]).count y = 2 := by split_ifs at hy3 <;> omega
          have hry1 : r.count y = 1 := by rw [count_append_singleton_self] at hy2; omega
          have hyA : y ∉ A := fun h ↦ hcond ⟨hry1, h⟩
          have hex : ∃ z ∈ A, (r ++ [y]).count z = 2 ∧ thirdLetterOf A z = y := by
            by_contra hnot; rw [ite_eq_right hnot] at hy3; omega
          rcases hex with ⟨z, hzA, hz2, hzy⟩
          rw [count_append_singleton_of_ne r (fun h : z = y ↦ hyA (h ▸ hzA))] at hz2
          exact (hw₀.thirdLetterOf_ne_of_count_eq_one
            (List.IsPrefix.trans ⟨[y], rfl⟩ hr₁) A hry1 hz2 hzy).elim
    · have heq' : (p ++ [x]) ++ [y] = insertThird A r ++ [a] := by
        simpa [List.append_assoc] using heq
      obtain ⟨_, hy_eq⟩ := List.append_inj' heq' rfl
      simp only [List.singleton_inj] at hy_eq; subst hy_eq
      rw [heq, hw₀.count_insertThird_append_singleton_eq_two A hra hra1] at hy3; omega
  · rintro ⟨r, hrx, hrx1, hxA, rfl, rfl⟩
    have hfull : insertThird A r ++ [x, thirdLetterOf A x] = insertThird A (r ++ [x]) := by
      rw [insertThird_append]; dsimp only [insertThirdAux]; rw [ite_eq_left ⟨hrx1, hxA⟩]
    rw [hfull]; obtain ⟨s, hs⟩ := show r ++ [x] <+: w₀ from hrx
    refine ⟨by rw [← hs, insertThird_append A (r ++ [x]) s]; exact ⟨_, rfl⟩, ?_⟩
    rw [hw₀.count_insertThird_prefix hrx A (thirdLetterOf A x)]
    have hrx2 : (r ++ [x]).count x = 2 := by rw [count_append_singleton_self, hrx1]
    have hb2 : (r ++ [x]).count (thirdLetterOf A x) = 2 := by
      rcases lt_or_eq_of_le (thirdLetterOf_le A x) with hlt | heq
      · exact (isCWord_zero_iff.mp hw₀).2 (r ++ [x]) hrx _ x hlt hrx2
      · rw [heq]; exact hrx2
    rw [hb2, ite_eq_left ⟨x, hxA, hrx2, rfl⟩]

/-- Extracting `thirdPredecessors` from `insertThird A w₀` recovers `A` for `w₀ ∈ C_{n,0}`. -/
@[simp] theorem IsCWord.thirdPredecessors_insertThird {n : ℕ} {w₀ : List (Fin n)}
    (hw₀ : IsCWord n 0 w₀) (A : Finset (Fin n)) : thirdPredecessors (insertThird A w₀) = A := by
  ext x; rw [mem_thirdPredecessors]; simp_rw [hw₀.prefix_pair_count_eq_three_insertThird_iff A x]
  refine ⟨fun ⟨_, _, _, _, _, hxA, _, _⟩ ↦ hxA, fun hxA ↦ ?_⟩
  have h2 : 2 ≤ w₀.count x := by rw [(isCWord_zero_iff.mp hw₀).1 x]
  obtain ⟨r, hrx, hrx2⟩ := exists_prefix_singleton_count_eq (by decide : 1 ≤ 2) h2
  have hrx1 : r.count x = 1 := by rw [count_append_singleton_self] at hrx2; omega
  exact ⟨insertThird A r, thirdLetterOf A x, r, hrx, hrx1, hxA, rfl, rfl⟩

/-- Lemma 1 inverse word property: for `w₀ ∈ C_{n,0}`, `IsHWord n A.card (insertThird A w₀)`. -/
theorem IsCWord.isHWord_insertThird {n : ℕ} {w₀ : List (Fin n)}
    (hw₀ : IsCWord n 0 w₀) (A : Finset (Fin n)) : IsHWord n A.card (insertThird A w₀) := by
  have h3 : (Finset.univ.filter fun b : Fin n ↦ (insertThird A w₀).count b = 3).card = A.card := by
    have : (Finset.univ.filter fun b : Fin n ↦ (insertThird A w₀).count b = 3) =
        A.image (thirdLetterOf A) := by
      rw [image_thirdLetterOf]; ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw₀.count_insertThird A b]
      split_ifs with hb <;> omega
    rw [this, Finset.card_image_of_injOn (thirdLetterOf_injOn A)]
  refine ⟨⟨h3, ?_, fun q hq i j hij ↦ ?_⟩, fun p x y hp hy3 ↦ ?_⟩
  · have hunion : (Finset.univ.filter fun b : Fin n ↦ (insertThird A w₀).count b = 3) ∪
        (Finset.univ.filter fun b : Fin n ↦ (insertThird A w₀).count b = 2) = Finset.univ := by
      ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        hw₀.count_insertThird A b]; split_ifs <;> omega
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint IsCWord.disjoint_filter_count, h3, Finset.card_univ,
      Fintype.card_fin] at hcard; omega
  · have hform : ∃ r₀ r₁ : List (Fin n), r₀ <+: r₁ ∧ r₁ <+: w₀ ∧
        ∀ b : Fin n, q.count b =
          r₁.count b + if ∃ a ∈ A, r₀.count a = 2 ∧ thirdLetterOf A a = b then 1 else 0 := by
      rcases prefix_insertThird_cases A hq with ⟨r, hr, rfl⟩ | ⟨r, a, hra, _, _, rfl⟩
      · exact ⟨r, r, List.prefix_rfl, hr, fun b ↦ hw₀.count_insertThird_prefix hr A b⟩
      · refine ⟨r, r ++ [a], ⟨[a], rfl⟩, hra, fun b ↦ ?_⟩
        rw [List.count_append, List.count_append,
          hw₀.count_insertThird_prefix (List.IsPrefix.trans ⟨[a], rfl⟩ hra) A b]; omega
    rcases hform with ⟨r₀, r₁, hr₀₁, hr₁, hcnt⟩
    have hr₀ : r₀ <+: w₀ := List.IsPrefix.trans hr₀₁ hr₁; by_cases hqi : q.count i = 0
    · exact Or.inl hqi
    · right
      have hr₁i : r₁.count i ≠ 0 := fun h0 ↦ by
        have hnot : ¬ ∃ a ∈ A, r₀.count a = 2 ∧ thirdLetterOf A a = i := by
          rintro ⟨a, _, ha2, hai⟩
          have hi2 : r₀.count i = 2 := by
            rcases lt_or_eq_of_le (hai ▸ thirdLetterOf_le A a) with hlt | heq
            · exact (isCWord_zero_iff.mp hw₀).2 r₀ hr₀ i a hlt ha2
            · rw [heq]; exact ha2
          have := hr₀₁.count_le i; omega
        have := hcnt i; rw [h0, ite_eq_right hnot] at this; exact hqi this
      have hle₁ : r₁.count j ≤ r₁.count i := (hw₀.2.2 r₁ hr₁ i j hij).resolve_left hr₁i
      rw [hcnt j, hcnt i]; by_cases hexj : ∃ a ∈ A, r₀.count a = 2 ∧ thirdLetterOf A a = j
      · rcases hexj with ⟨a₂, ha₂A, ha₂2, ha₂j⟩
        have hi_lt : i.1 < (A.filter (· < a₂)).card := by rw [← val_thirdLetterOf, ha₂j]; exact hij
        obtain ⟨a₁, ha₁_mem, ha₁i⟩ := (exists_thirdLetterOf_eq_iff (A.filter (· < a₂)) i).mpr hi_lt
        have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp ha₁_mem).1
        have ha₁_lt : a₁ < a₂ := (Finset.mem_filter.mp ha₁_mem).2
        have hfilter_eq : (A.filter (· < a₂)).filter (· < a₁) = A.filter (· < a₁) := by
          ext z; simp only [Finset.mem_filter]
          exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ha₁_lt⟩, h.2⟩⟩
        have hthird_eq : thirdLetterOf A a₁ = i := by
          ext; rw [← ha₁i, val_thirdLetterOf, val_thirdLetterOf, hfilter_eq]
        have hexi : ∃ a ∈ A, r₀.count a = 2 ∧ thirdLetterOf A a = i :=
          ⟨a₁, ha₁A, (isCWord_zero_iff.mp hw₀).2 r₀ hr₀ a₁ a₂ ha₁_lt ha₂2, hthird_eq⟩
        rw [ite_eq_left ⟨a₂, ha₂A, ha₂2, ha₂j⟩, ite_eq_left hexi]; omega
      · rw [ite_eq_right hexj]; split_ifs <;> omega
  · obtain ⟨r, hrx, hrx1, _, rfl, _⟩ :=
      (hw₀.prefix_pair_count_eq_three_insertThird_iff A x y).mp ⟨hp, hy3⟩
    exact hw₀.count_insertThird_append_singleton_eq_two A hrx hrx1

namespace IsHWord

variable {n k : ℕ} {w : List (Fin n)}

/-- In an `HWord`, third occurrences at `p₁.length < p₂.length` satisfy `a₁ < a₂` and `x₁ < x₂`. -/
theorem lt_of_prefix_pair_count_eq_three_length_lt (hw : IsHWord n k w)
    {p₁ p₂ : List (Fin n)} {a₁ x₁ a₂ x₂ : Fin n}
    (hp₁ : p₁ ++ [a₁, x₁] <+: w) (hx₁ : (p₁ ++ [a₁, x₁]).count x₁ = 3)
    (hp₂ : p₂ ++ [a₂, x₂] <+: w) (hx₂ : (p₂ ++ [a₂, x₂]).count x₂ = 3)
    (hlen : p₁.length < p₂.length) : a₁ < a₂ ∧ x₁ < x₂ := by
  have ha₁2 : (p₁ ++ [a₁]).count a₁ = 2 := hw.2 p₁ a₁ x₁ hp₁ hx₁
  have ha₂2 : (p₂ ++ [a₂]).count a₂ = 2 := hw.2 p₂ a₂ x₂ hp₂ hx₂
  have hp₂_a₂ : p₂ ++ [a₂] <+: w := List.IsPrefix.trans ⟨[x₂], by simp [List.append_assoc]⟩ hp₂
  have hp₂_w : p₂ <+: w := List.IsPrefix.trans ⟨[a₂], rfl⟩ hp₂_a₂
  have hp₁_a₁ : p₁ ++ [a₁] <+: w := List.IsPrefix.trans ⟨[x₁], by simp [List.append_assoc]⟩ hp₁
  have hsub₁ : p₁ ++ [a₁] <+: p₂ := prefix_of_prefix_length_le hp₁_a₁ hp₂_w (by simp; omega)
  have hsub₂ : p₁ ++ [a₁, x₁] <+: p₂ ++ [a₂] :=
    prefix_of_prefix_length_le hp₁ hp₂_a₂ (by simp; omega)
  refine ⟨?_, ?_⟩
  · by_contra hnot
    have ha₁_ge : 2 ≤ p₂.count a₁ := ha₁2.symm.le.trans (hsub₁.count_le a₁)
    have ha₂_cnt : p₂.count a₂ = 1 := by rw [count_append_singleton_self] at ha₂2; omega
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hlt | rfl
    · have := hw.1.two_le_count_prefix_of_lt hp₂_w hlt ha₁_ge; omega
    · omega
  · by_contra hnot
    have hx₁_ge : 3 ≤ (p₂ ++ [a₂]).count x₁ := hx₁.symm.le.trans (hsub₂.count_le x₁)
    have hx₂_cnt : (p₂ ++ [a₂]).count x₂ = 2 := by
      have : p₂ ++ [a₂, x₂] = (p₂ ++ [a₂]) ++ [x₂] := by simp [List.append_assoc]
      rw [this, count_append_singleton_self] at hx₂; omega
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hlt | rfl
    · have := hw.1.three_le_count_prefix_of_lt hp₂_a₂ hlt hx₁_ge; omega
    · omega

/-- In an `HWord`, the third-occurrence predecessor relation is order-isomorphic and unique. -/
theorem eq_of_prefix_pair_count_eq_three (hw : IsHWord n k w)
    {p₁ p₂ : List (Fin n)} {a₁ x₁ a₂ x₂ : Fin n}
    (hp₁ : p₁ ++ [a₁, x₁] <+: w) (hx₁ : (p₁ ++ [a₁, x₁]).count x₁ = 3)
    (hp₂ : p₂ ++ [a₂, x₂] <+: w) (hx₂ : (p₂ ++ [a₂, x₂]).count x₂ = 3) :
    (a₁ = a₂ ↔ x₁ = x₂) ∧ (a₁ < a₂ ↔ x₁ < x₂) ∧ (a₁ = a₂ → p₁ = p₂) := by
  rcases lt_trichotomy p₁.length p₂.length with hlt | heq | hgt
  · obtain ⟨ha, hx⟩ := hw.lt_of_prefix_pair_count_eq_three_length_lt hp₁ hx₁ hp₂ hx₂ hlt
    refine ⟨⟨fun h ↦ (ne_of_lt ha h).elim, fun h ↦ (ne_of_lt hx h).elim⟩,
      ⟨fun _ ↦ hx, fun _ ↦ ha⟩, fun h ↦ (ne_of_lt ha h).elim⟩
  · have hp₁_w : p₁ <+: w := List.IsPrefix.trans ⟨[a₁, x₁], rfl⟩ hp₁
    have hp₂_w : p₂ <+: w := List.IsPrefix.trans ⟨[a₂, x₂], rfl⟩ hp₂
    have hp_eq : p₁ = p₂ := (prefix_of_prefix_length_le hp₁_w hp₂_w heq.le).eq_of_length heq
    subst hp_eq
    have hpair_eq : p₁ ++ [a₁, x₁] = p₁ ++ [a₂, x₂] :=
      (prefix_of_prefix_length_le hp₁ hp₂ (by simp)).eq_of_length (by simp)
    have hax : [a₁, x₁] = [a₂, x₂] := List.append_cancel_left hpair_eq
    simp only [List.cons.injEq, and_true] at hax; rcases hax with ⟨rfl, rfl⟩; simp
  · obtain ⟨ha, hx⟩ := hw.lt_of_prefix_pair_count_eq_three_length_lt hp₂ hx₂ hp₁ hx₁ hgt
    refine ⟨⟨fun h ↦ (ne_of_gt ha h).elim, fun h ↦ (ne_of_gt hx h).elim⟩,
      ⟨fun h ↦ (lt_asymm ha h).elim, fun h ↦ (lt_asymm hx h).elim⟩,
      fun h ↦ (ne_of_gt ha h).elim⟩

/-- In an `HWord`, `x : Fin n` has a third occurrence preceded by some `a` iff `x.1 < k`. -/
theorem exists_prefix_pair_count_eq_three_iff (hw : IsHWord n k w) (x : Fin n) :
    (∃ (p : List (Fin n)) (a : Fin n), p ++ [a, x] <+: w ∧ (p ++ [a, x]).count x = 3) ↔
      x.1 < k := by
  rw [← hw.1.count_eq_three_iff x]
  refine ⟨fun ⟨p, a, hp, hx3⟩ ↦ by have := hp.count_le x; have := hw.1.count_le_three x; omega,
    fun hx3 ↦ ?_⟩
  obtain ⟨q, hq, hq3⟩ := exists_prefix_singleton_count_eq (by decide : 1 ≤ 3) hx3.ge
  rcases q.eq_nil_or_concat with rfl | ⟨p, a, rfl⟩
  · simp at hq3
  · rw [List.concat_eq_append] at hq hq3
    exact ⟨p, a, by simpa [List.append_assoc] using hq, by simpa [List.append_assoc] using hq3⟩

/-- At the third occurrence `p ++ [a, x] <+: w`, `thirdLetterOf (thirdPredecessors w) a = x`. -/
theorem thirdLetterOf_thirdPredecessors_eq (hw : IsHWord n k w)
    {p : List (Fin n)} {a x : Fin n} (hp : p ++ [a, x] <+: w) (hx3 : (p ++ [a, x]).count x = 3) :
    thirdLetterOf (thirdPredecessors w) a = x := by
  ext; rw [val_thirdLetterOf, ← Fin.card_Iio x]
  refine Finset.card_bij
    (fun a' ha' ↦ (mem_thirdPredecessors.mp (Finset.mem_filter.mp ha').1).choose_spec.choose)
    (fun a' ha' ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun x' hx' ↦ ?_)
  · have hspec := (mem_thirdPredecessors.mp (Finset.mem_filter.mp ha').1).choose_spec.choose_spec
    exact Finset.mem_Iio.mpr ((hw.eq_of_prefix_pair_count_eq_three hspec.1 hspec.2 hp hx3).2.1.mp
      (Finset.mem_filter.mp ha').2)
  · have hspec₁ := (mem_thirdPredecessors.mp (Finset.mem_filter.mp ha₁).1).choose_spec.choose_spec
    have hspec₂ := (mem_thirdPredecessors.mp (Finset.mem_filter.mp ha₂).1).choose_spec.choose_spec
    exact (hw.eq_of_prefix_pair_count_eq_three hspec₁.1 hspec₁.2 hspec₂.1 hspec₂.2).1.mpr heq
  · have hx'_lt : x' < x := Finset.mem_Iio.mp hx'
    have hx_lt_k : x.1 < k := (hw.exists_prefix_pair_count_eq_three_iff x).mp ⟨p, a, hp, hx3⟩
    obtain ⟨p', a', hp', hx'3⟩ :=
      (hw.exists_prefix_pair_count_eq_three_iff x').mpr (lt_trans hx'_lt hx_lt_k)
    have ha'_mem : a' ∈ thirdPredecessors w := mem_thirdPredecessors.mpr ⟨p', x', hp', hx'3⟩
    have hspec := (mem_thirdPredecessors.mp ha'_mem).choose_spec.choose_spec
    exact ⟨a', Finset.mem_filter.mpr ⟨ha'_mem,
      (hw.eq_of_prefix_pair_count_eq_three hp' hx'3 hp hx3).2.1.mpr hx'_lt⟩,
      (hw.eq_of_prefix_pair_count_eq_three hspec.1 hspec.2 hp' hx'3).1.mp rfl⟩

/-- For any word `w` satisfying `IsHWord n k w`, `thirdPredecessors w` has cardinality `k`. -/
theorem card_thirdPredecessors (hw : IsHWord n k w) : (thirdPredecessors w).card = k := by
  rw [← hw.1.1]
  refine Finset.card_bij (fun a ha ↦ (mem_thirdPredecessors.mp ha).choose_spec.choose)
    (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun x hx ↦ ?_)
  · have hspec := (mem_thirdPredecessors.mp ha).choose_spec.choose_spec
    have := hspec.1.count_le (mem_thirdPredecessors.mp ha).choose_spec.choose
    have := hw.1.count_le_three (mem_thirdPredecessors.mp ha).choose_spec.choose
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · have hspec₁ := (mem_thirdPredecessors.mp ha₁).choose_spec.choose_spec
    have hspec₂ := (mem_thirdPredecessors.mp ha₂).choose_spec.choose_spec
    exact (hw.eq_of_prefix_pair_count_eq_three hspec₁.1 hspec₁.2 hspec₂.1 hspec₂.2).1.mpr heq
  · have hx_lt_k : x.1 < k := (hw.1.count_eq_three_iff x).mp (Finset.mem_filter.mp hx).2
    obtain ⟨p, a, hp, hpx3⟩ := (hw.exists_prefix_pair_count_eq_three_iff x).mpr hx_lt_k
    have ha : a ∈ thirdPredecessors w := mem_thirdPredecessors.mpr ⟨p, x, hp, hpx3⟩
    have hspec := (mem_thirdPredecessors.mp ha).choose_spec.choose_spec
    exact ⟨a, ha, (hw.eq_of_prefix_pair_count_eq_three hspec.1 hspec.2 hp hpx3).1.mp rfl⟩

/-- Left-inverse helper for `insertThirdAux` and `eraseThirdAux`. -/
theorem insertThirdAux_eraseThirdAux (hw : IsHWord n k w) :
    ∀ (m : ℕ) (p_seen seen xs : List (Fin n)), xs.length = m → w = p_seen ++ xs →
      seen = eraseThird p_seen →
      (∀ (y : Fin n) (rest : List (Fin n)), xs = y :: rest → seen.count y ≠ 2) →
      insertThirdAux (thirdPredecessors w) seen (eraseThirdAux seen xs) = xs := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p_seen seen xs hlen hw_eq hseen_eq hno_lead
    rcases xs with _ | ⟨a, rest⟩
    · rfl
    · have ha_ne2 : seen.count a ≠ 2 := hno_lead a rest rfl
      have hseen_cnt : ∀ b : Fin n, seen.count b = min 2 (p_seen.count b) :=
        fun b ↦ by rw [hseen_eq, count_eraseThird]
      have hseen_a_eq : seen ++ [a] = eraseThird (p_seen ++ [a]) := by
        rw [eraseThird, eraseThirdAux_append, ← eraseThird, ← hseen_eq]
        simp [eraseThirdAux, ha_ne2]
      by_cases hnext : ∃ (x : Fin n) (rest' : List (Fin n)),
          rest = x :: rest' ∧ (seen ++ [a]).count x = 2
      · rcases hnext with ⟨x, rest', rfl, hx2⟩
        have hpx_prefix : p_seen ++ [a, x] <+: w := by
          rw [hw_eq]; exact ⟨rest', by simp [List.append_assoc]⟩
        have hpx3 : (p_seen ++ [a, x]).count x = 3 := by
          have hmin : (seen ++ [a]).count x = min 2 ((p_seen ++ [a]).count x) := by
            rw [hseen_a_eq, count_eraseThird]
          have hle3 : (p_seen ++ [a, x]).count x ≤ 3 :=
            (hpx_prefix.count_le x).trans (hw.1.count_le_three x)
          have : p_seen ++ [a, x] = (p_seen ++ [a]) ++ [x] := by simp [List.append_assoc]
          rw [this, count_append_singleton_self] at hle3 ⊢; omega
        have hpa2 : (p_seen ++ [a]).count a = 2 := hw.2 p_seen a x hpx_prefix hpx3
        have hseen_a1 : seen.count a = 1 := by
          rw [count_append_singleton_self] at hpa2; rw [hseen_cnt a]; omega
        have ha_mem : a ∈ thirdPredecessors w :=
          mem_thirdPredecessors.mpr ⟨p_seen, x, hpx_prefix, hpx3⟩
        have hthird_x : thirdLetterOf (thirdPredecessors w) a = x :=
          hw.thirdLetterOf_thirdPredecessors_eq hpx_prefix hpx3
        have hseen_ax_eq : seen ++ [a] = eraseThird (p_seen ++ [a, x]) := by
          have : p_seen ++ [a, x] = (p_seen ++ [a]) ++ [x] := by simp [List.append_assoc]
          rw [this, eraseThird, eraseThirdAux_append, ← eraseThird, ← hseen_a_eq]
          simp [eraseThirdAux, hx2]
        have hno_lead' : ∀ (y : Fin n) (rest'' : List (Fin n)),
            rest' = y :: rest'' → (seen ++ [a]).count y ≠ 2 := by
          rintro y rest'' rfl hy2
          have hpy_prefix : (p_seen ++ [a]) ++ [x, y] <+: w := by
            rw [hw_eq]; exact ⟨rest'', by simp [List.append_assoc]⟩
          have hpy3 : ((p_seen ++ [a]) ++ [x, y]).count y = 3 := by
            have hmin : (seen ++ [a]).count y = min 2 ((p_seen ++ [a, x]).count y) := by
              rw [hseen_ax_eq, count_eraseThird]
            have hle3 : ((p_seen ++ [a]) ++ [x, y]).count y ≤ 3 :=
              (hpy_prefix.count_le y).trans (hw.1.count_le_three y)
            have : (p_seen ++ [a]) ++ [x, y] = (p_seen ++ [a, x]) ++ [y] := by
              simp [List.append_assoc]
            rw [this, count_append_singleton_self] at hle3 ⊢; omega
          have hx2_bad : ((p_seen ++ [a]) ++ [x]).count x = 2 :=
            hw.2 (p_seen ++ [a]) x y hpy_prefix hpy3
          have : (p_seen ++ [a]) ++ [x] = p_seen ++ [a, x] := by simp [List.append_assoc]
          rw [this] at hx2_bad; omega
        simp only [eraseThirdAux, ha_ne2, ↓reduceIte, hx2]
        simp only [insertThirdAux, hseen_a1, ha_mem, and_self, ↓reduceIte, hthird_x]; congr 2
        exact ih rest'.length (by simp [← hlen]; omega) (p_seen ++ [a, x]) (seen ++ [a]) rest' rfl
          (by simpa [List.append_assoc] using hw_eq) hseen_ax_eq hno_lead'
      · have hnot_cond : ¬ (seen.count a = 1 ∧ a ∈ thirdPredecessors w) := by
          rintro ⟨hseen_a1, ha_mem⟩
          obtain ⟨p, x, hp, hx3⟩ := mem_thirdPredecessors.mp ha_mem
          have hpa2 : (p ++ [a]).count a = 2 := hw.2 p a x hp hx3
          have hpa2' : (p_seen ++ [a]).count a = 2 := by
            rw [hseen_cnt a] at hseen_a1; rw [count_append_singleton_self]; omega
          have hp_a : p ++ [a] <+: w := List.IsPrefix.trans ⟨[x], by simp [List.append_assoc]⟩ hp
          have hp_seen_a : p_seen ++ [a] <+: w := by
            rw [hw_eq]; exact ⟨rest, by simp [List.append_assoc]⟩
          have hp_eq : p_seen = p :=
            prefix_singleton_unique_of_count_eq hp_seen_a hp_a (hpa2'.trans hpa2.symm)
          subst hp_eq; obtain ⟨rest', hrest'⟩ := hp
          have hrest_eq : rest = x :: rest' := List.append_cancel_left (by
            calc (p_seen ++ [a]) ++ rest = w := by simpa [List.append_assoc] using hw_eq.symm
              _ = (p_seen ++ [a, x]) ++ rest' := hrest'.symm
              _ = (p_seen ++ [a]) ++ (x :: rest') := by simp [List.append_assoc])
          have hx2 : (seen ++ [a]).count x = 2 := by
            rw [hseen_a_eq, count_eraseThird]
            have : p_seen ++ [a, x] = (p_seen ++ [a]) ++ [x] := by simp [List.append_assoc]
            rw [this, count_append_singleton_self] at hx3; omega
          exact hnext ⟨x, rest', hrest_eq, hx2⟩
        simp only [eraseThirdAux, ha_ne2, ↓reduceIte, insertThirdAux, hnot_cond]; congr 1
        exact ih rest.length (by simp [← hlen]) (p_seen ++ [a]) (seen ++ [a]) rest rfl
          (by simpa [List.append_assoc] using hw_eq) hseen_a_eq
          (fun y rest' hrest hy2 ↦ hnext ⟨y, rest', hrest, hy2⟩)

/-- Left-inverse property of Lemma 1: `insertThird (thirdPredecessors w) (eraseThird w) = w`. -/
theorem insertThird_eraseThird (hw : IsHWord n k w) :
    insertThird (thirdPredecessors w) (eraseThird w) = w :=
  hw.insertThirdAux_eraseThirdAux w.length [] [] w rfl rfl rfl (by simp)

end IsHWord

/-- **Lemma 1** of `arXiv:2110.03842v1` (``, lines 123–128):
$\mathcal{H}_{n,k} \simeq \mathcal{C}_{n,0} \times \binom{\{1,\ldots,n\}}{k}$. -/
def hWordEquivCWordZeroProdPowersetCard (n k : ℕ) :
    HWord n k ≃ CWord n 0 × {A : Finset (Fin n) // A.card = k} where
  toFun w := (⟨eraseThird w.1, w.2.1.isCWord_zero_eraseThird⟩,
    ⟨thirdPredecessors w.1, w.2.card_thirdPredecessors⟩)
  invFun p := ⟨insertThird p.2.1 p.1.1,
    by rcases p with ⟨w₀, A, rfl⟩; exact w₀.2.isHWord_insertThird A⟩
  left_inv w := by ext1; exact w.2.insertThird_eraseThird
  right_inv p := by
    rcases p with ⟨w₀, A, hA⟩; ext1 <;> ext1
    · exact w₀.2.eraseThird_insertThird A
    · exact w₀.2.thirdPredecessors_insertThird A

/-- First projection of `hWordEquivCWordZeroProdPowersetCard`: `eraseThird w.1`. -/
@[simp] theorem hWordEquivCWordZeroProdPowersetCard_fst_coe {n k : ℕ} (w : HWord n k) :
    ((hWordEquivCWordZeroProdPowersetCard n k w).1 : List (Fin n)) = eraseThird w.1 := rfl

/-- Second projection of `hWordEquivCWordZeroProdPowersetCard`: `thirdPredecessors w.1`. -/
@[simp] theorem hWordEquivCWordZeroProdPowersetCard_snd_coe {n k : ℕ} (w : HWord n k) :
    ((hWordEquivCWordZeroProdPowersetCard n k w).2 : Finset (Fin n)) = thirdPredecessors w.1 := rfl

/-- Inverse of `hWordEquivCWordZeroProdPowersetCard`: `insertThird p.2.1 p.1.1`. -/
@[simp] theorem hWordEquivCWordZeroProdPowersetCard_symm_coe {n k : ℕ}
    (p : CWord n 0 × {A : Finset (Fin n) // A.card = k}) :
    ((hWordEquivCWordZeroProdPowersetCard n k).symm p : List (Fin n)) =
      insertThird p.2.1 p.1.1 := rfl

/-- Example 2 of `arXiv:2110.03842v1` (lines 131–133): $ebadacbcde \in \mathcal{C}_{5,0}$. -/
def exampleWord50 : List (Fin 5) := [4, 1, 0, 3, 0, 2, 1, 2, 3, 4]
/-- Example 2 of `arXiv:2110.03842v1`: `exampleWord50` belongs to $\mathcal{C}_{5,0}$. -/
theorem isCWord_exampleWord50 : IsCWord 5 0 exampleWord50 := by decide
/-- Example 2 of `arXiv:2110.03842v1`: $\{b, e\} = \{1, 4\} \subseteq \mathrm{Fin}\ 5$. -/
def exampleSet52 : Finset (Fin 5) := {1, 4}

/-- Example 2 verification: under Lemma 1, `exampleHWord52` maps to `(exampleWord50, {1, 4})`. -/
theorem hWordEquiv_exampleHWord52 :
    ((hWordEquivCWordZeroProdPowersetCard 5 2 exampleHWord52).1 : List (Fin 5)) = exampleWord50 ∧
      ((hWordEquivCWordZeroProdPowersetCard 5 2 exampleHWord52).2 : Finset (Fin 5)) =
        exampleSet52 := by decide

/-- Section 2 running example (lines 166–182): $\omega = cadfabbcdeef \in \mathcal{C}_{6,0}$. -/
def exampleWord60 : List (Fin 6) := [2, 0, 3, 5, 0, 1, 1, 2, 3, 4, 4, 5]
/-- The running example word $\omega = cadfabbcdeef$ belongs to $\mathcal{C}_{6,0}$. -/
theorem isCWord_exampleWord60 : IsCWord 6 0 exampleWord60 := by decide
/-- Section 2 running example (line 166): $A = \{b, d\} = \{1, 3\} \subseteq \mathrm{Fin}\ 6$. -/
def exampleSet62 : Finset (Fin 6) := {1, 3}
/-- Section 2 running example (lines 166–180): $cadfabbacdbeef \in \mathcal{H}_{6,2}$. -/
def exampleWord62 : List (Fin 6) := [2, 0, 3, 5, 0, 1, 1, 0, 2, 3, 1, 4, 4, 5]
/-- The running example word $cadfabbacdbeef$ belongs to $\mathcal{H}_{6,2}$. -/
theorem isHWord_exampleWord62 : IsHWord 6 2 exampleWord62 := by decide
/-- The word $cadfabbacdbeef$ as an element of `HWord 6 2` ($\mathcal{H}_{6,2}$). -/
def exampleHWord62 : HWord 6 2 := ⟨exampleWord62, isHWord_exampleWord62⟩

/-- Section 2 running example verification: `exampleHWord62` maps to `(exampleWord60, {1, 3})`. -/
theorem hWordEquiv_exampleHWord62 :
    ((hWordEquivCWordZeroProdPowersetCard 6 2 exampleHWord62).1 : List (Fin 6)) = exampleWord60 ∧
      ((hWordEquivCWordZeroProdPowersetCard 6 2 exampleHWord62).2 : Finset (Fin 6)) =
        exampleSet62 := by decide

end Papers.arxiv_2110_03842
