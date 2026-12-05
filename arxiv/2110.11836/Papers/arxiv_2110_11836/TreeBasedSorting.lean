module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blelloch, Magdalen Dobson, "The
   Geometry of Tree-Based Sorting", arXiv:2110.11836, https://arxiv.org/abs/2110.11836. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11836.Arboral

import Mathlib.Tactic.Linarith

/-!
# Tree-Based Sorting: BST Mergesort, BT Partition Sort, and Duality

This module formalizes Section 3 (`sec: sorting`, `main.tex:302-508`) and Theorem 1
(`thm: dualoffline`, `main.tex:228-230`) of Blelloch and Dobson,
*The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`).

## Main definitions

* `IsBlockBoundary`, `BSTMerge`, `BSTMergesortSlice`, `BSTMergesort` (`def: bstmerge`,
  `def: bstmergesort`): BST mergesort over binary search trees with top-tree access cost.
* `arboralMerge`, `arboralMergesort`: Algorithm 1 (`algo: arboralmerge`) transforming any
  BST mergesort into an offline arborally satisfied set.
* `BTPartition`, `BTPartitionSortSlice`, `BTPartitionSort` (`def: btpartition`,
  `def: btpartitionsort`): binary-tree partition sort ordered by input time order.
* `TreeBasedSort`: unified sum type covering BST mergesort and BT partition sort.

## Main results

* `arboralMergesort_correct` (`lem: arboralcorrectness`): Algorithm 1 produces an arborally
  satisfied point set doubly congruent to the output BST of size at most `n + 3 * cost`.
* `thm_offlinealg` (`thm: offlinealg`): any BST mergesort on `π` (`n ≥ 2`) implies
  `optBSTCost t₀ π ≤ 136 * cost`.
* `lem_btpartition` (`lem: btpartition`): exact 1-to-1 cost-preserving duality between
  BT partition sort on `π` and BST mergesort on `π⁻¹`.
* `thm_offlineps` (`thm: offlineps`): any BT partition sort on `π` (`n ≥ 2`) implies
  `optBSTCost t₀ π ≤ 136 * cost`.
* `thm_dualoffline` (`thm: dualoffline`): unified bound for any tree-based sorting algorithm.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

/-! ### Block boundaries and BST mergesort -/

section BSTMergesort

/-- A key `x` is an (interior) *block boundary* (`main.tex:310`) between disjoint key sets
`K_A` and `K_B` if it is immediately adjacent in the sorted order of `K_A ∪ K_B` to a key
from the opposite set. -/
@[expose] def IsBlockBoundary {α : Type*} [LinearOrder α] (K_A K_B : Finset α) (x : α) : Prop :=
  (x ∈ K_A ∧ ∃ y ∈ K_B,
    (x < y ∧ ∀ z ∈ K_A ∪ K_B, ¬(x < z ∧ z < y)) ∨
    (y < x ∧ ∀ z ∈ K_A ∪ K_B, ¬(y < z ∧ z < x))) ∨
  (x ∈ K_B ∧ ∃ y ∈ K_A,
    (x < y ∧ ∀ z ∈ K_A ∪ K_B, ¬(x < z ∧ z < y)) ∨
    (y < x ∧ ∀ z ∈ K_A ∪ K_B, ¬(y < z ∧ z < x)))

/-- Between any key `x ∈ K_A` and any key `y ∈ K_B` (disjoint), there exist adjacent block
boundaries `a ∈ K_A` and `b ∈ K_B` lying in `[min x y, max x y]`. -/
theorem exists_blockBoundary_between {α : Type*} [LinearOrder α] {K_A K_B : Finset α}
    (hdisj : Disjoint K_A K_B) {x y : α} (hx : x ∈ K_A) (hy : y ∈ K_B) :
    ∃ a ∈ K_A, ∃ b ∈ K_B,
      IsBlockBoundary K_A K_B a ∧ IsBlockBoundary K_A K_B b ∧
      min x y ≤ a ∧ a ≤ max x y ∧ min x y ≤ b ∧ b ≤ max x y := by
  -- Strong induction on the number of keys of `K_A ∪ K_B` strictly between `x` and `y`.
  let between (u v : α) : Finset α := (K_A ∪ K_B).filter fun z => min u v < z ∧ z < max u v
  suffices h : ∀ k u v, u ∈ K_A → v ∈ K_B → (between u v).card ≤ k →
      ∃ a ∈ K_A, ∃ b ∈ K_B,
        IsBlockBoundary K_A K_B a ∧ IsBlockBoundary K_A K_B b ∧
        min u v ≤ a ∧ a ≤ max u v ∧ min u v ≤ b ∧ b ≤ max u v from
    h (between x y).card x y hx hy le_rfl
  intro k
  induction k with
  | zero =>
    intro u v hu hv hk
    have hemp : between u v = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hno : ∀ z ∈ K_A ∪ K_B, ¬(min u v < z ∧ z < max u v) := by
      intro z hz hbet
      have : z ∈ between u v := Finset.mem_filter.mpr ⟨hz, hbet⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hv)
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hno' : ∀ z ∈ K_A ∪ K_B, ¬(u < z ∧ z < v) := by
        simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hno
      refine ⟨u, hu, v, hv, Or.inl ⟨hu, v, hv, Or.inl ⟨hlt, hno'⟩⟩,
        Or.inr ⟨hv, u, hu, Or.inr ⟨hlt, hno'⟩⟩,
        min_le_left _ _, le_max_left _ _, min_le_right _ _, le_max_right _ _⟩
    · have hno' : ∀ z ∈ K_A ∪ K_B, ¬(v < z ∧ z < u) := by
        simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hno
      refine ⟨u, hu, v, hv, Or.inl ⟨hu, v, hv, Or.inr ⟨hgt, hno'⟩⟩,
        Or.inr ⟨hv, u, hu, Or.inl ⟨hgt, hno'⟩⟩,
        min_le_left _ _, le_max_left _ _, min_le_right _ _, le_max_right _ _⟩
  | succ k ih =>
    intro u v hu hv hk
    by_cases hne : (between u v).Nonempty
    · obtain ⟨z, hz⟩ := hne
      obtain ⟨hzU, hz_lo, hz_hi⟩ := Finset.mem_filter.mp hz
      rcases Finset.mem_union.mp hzU with hzA | hzB
      · have hsub : between z v ⊂ between u v := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro w hw
            obtain ⟨hwU, hw1, hw2⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨hwU,
              lt_of_le_of_lt (le_min hz_lo.le (min_le_right u v)) hw1,
              lt_of_lt_of_le hw2 (max_le hz_hi.le (le_max_right u v))⟩
          · intro heq
            have hz' := Finset.mem_filter.mp (heq.symm ▸ hz : z ∈ between z v)
            rcases le_total z v with h | h
            · rw [min_eq_left h] at hz'; exact lt_irrefl z hz'.2.1
            · rw [max_eq_left h] at hz'; exact lt_irrefl z hz'.2.2
        have hlt := Finset.card_lt_card hsub
        obtain ⟨a, haA, b, hbB, hba, hbb, ha1, ha2, hb1, hb2⟩ := ih z v hzA hv (by omega)
        exact ⟨a, haA, b, hbB, hba, hbb,
          (le_min hz_lo.le (min_le_right u v)).trans ha1,
          ha2.trans (max_le hz_hi.le (le_max_right u v)),
          (le_min hz_lo.le (min_le_right u v)).trans hb1,
          hb2.trans (max_le hz_hi.le (le_max_right u v))⟩
      · have hsub : between u z ⊂ between u v := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro w hw
            obtain ⟨hwU, hw1, hw2⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨hwU,
              lt_of_le_of_lt (le_min (min_le_left u v) hz_lo.le) hw1,
              lt_of_lt_of_le hw2 (max_le (le_max_left u v) hz_hi.le)⟩
          · intro heq
            have hz' := Finset.mem_filter.mp (heq.symm ▸ hz : z ∈ between u z)
            rcases le_total u z with h | h
            · rw [max_eq_right h] at hz'; exact lt_irrefl z hz'.2.2
            · rw [min_eq_right h] at hz'; exact lt_irrefl z hz'.2.1
        have hlt := Finset.card_lt_card hsub
        obtain ⟨a, haA, b, hbB, hba, hbb, ha1, ha2, hb1, hb2⟩ := ih u z hu hzB (by omega)
        exact ⟨a, haA, b, hbB, hba, hbb,
          (le_min (min_le_left u v) hz_lo.le).trans ha1,
          ha2.trans (max_le (le_max_left u v) hz_hi.le),
          (le_min (min_le_left u v) hz_lo.le).trans hb1,
          hb2.trans (max_le (le_max_left u v) hz_hi.le)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ih u v hu hv (by rw [hne]; simp)

/-- Definition `def: bstmerge` (`main.tex:312-314`): a BST merge of two disjoint ordered BSTs
`tA` and `tB` into an ordered BST `t` via top trees `topA`, `topB`, and `top = topA ∪ topB`
preserving all unchanged hanging subtrees and containing every block boundary. -/
structure BSTMerge {α : Type*} [LinearOrder α] (tA tB t : BinaryTree α) where
  /-- Top tree accessed in `tA`. -/
  topA : Finset α
  /-- Top tree accessed in `tB`. -/
  topB : Finset α
  /-- Top tree in the merged output `t`. -/
  top : Finset α
  /-- `tA` is an ordered BST. -/
  orderedA : Ordered tA
  /-- `tB` is an ordered BST. -/
  orderedB : Ordered tB
  /-- `t` is an ordered BST. -/
  orderedT : Ordered t
  /-- Keys of `tA` and `tB` are disjoint. -/
  disjointAB : Disjoint (elements tA) (elements tB)
  /-- `t` contains the union of keys of `tA` and `tB`. -/
  elements_eq : elements t = elements tA ∪ elements tB
  /-- `topA` is a top tree of `tA`. -/
  isTopA : IsTopTree tA topA
  /-- `topB` is a top tree of `tB`. -/
  isTopB : IsTopTree tB topB
  /-- `top` is a top tree of `t`. -/
  isTopT : IsTopTree t top
  /-- The output top tree equals `topA ∪ topB`. -/
  top_eq : top = topA ∪ topB
  /-- Hanging subtrees below `top` in `t` match the unchanged hanging subtrees of `tA`, `tB`. -/
  hanging_eq : (hangingSubtrees t top).toFinset =
    (hangingSubtrees tA topA).toFinset ∪ (hangingSubtrees tB topB).toFinset
  /-- `top` contains all block boundaries between `tA` and `tB`. -/
  boundaries_mem : ∀ x, IsBlockBoundary (elements tA) (elements tB) x → x ∈ top

/-- Number of accesses used by a BST merge: `|τ|` (`main.tex:313`). -/
@[expose] def BSTMerge.cost {α : Type*} [LinearOrder α] {tA tB t : BinaryTree α}
    (m : BSTMerge tA tB t) : ℕ :=
  m.top.card

/-- Merging two non-empty disjoint BSTs requires at least 2 accesses (at least one block boundary
in each tree). -/
theorem BSTMerge.two_le_cost {α : Type*} [LinearOrder α] {tA tB t : BinaryTree α}
    (m : BSTMerge tA tB t) (hA : (elements tA).Nonempty) (hB : (elements tB).Nonempty) :
    2 ≤ m.cost := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  obtain ⟨a, haA, b, hbB, hba, hbb, _, _, _, _⟩ :=
    exists_blockBoundary_between m.disjointAB hx hy
  have ha : a ∈ m.top := m.boundaries_mem a hba
  have hb : b ∈ m.top := m.boundaries_mem b hbb
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp m.disjointAB haA (h ▸ hbB)
  have hsub : ({a, b} : Finset α) ⊆ m.top := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
  exact hcard ▸ Finset.card_le_card hsub

/-- Construct a `BSTMerge` directly from a `TopTreeTransform [tA, tB] [t] K`. -/
def BSTMerge.ofTopTreeTransform {α : Type*} [LinearOrder α] {tA tB t : BinaryTree α}
    {K : Finset α} (hT : TopTreeTransform [tA, tB] [t] K)
    (hdisj : Disjoint (elements tA) (elements tB))
    (hKsub : K ⊆ elements t)
    (hbd : ∀ x, IsBlockBoundary (elements tA) (elements tB) x → x ∈ K) :
    BSTMerge tA tB t where
  topA := K ∩ elements tA
  topB := K ∩ elements tB
  top := K
  orderedA := hT.1 tA (by simp)
  orderedB := hT.1 tB (by simp)
  orderedT := hT.2.1 t (by simp)
  disjointAB := hdisj
  elements_eq := by
    have he := hT.2.2.2.2.1
    simp only [forestElements_cons, forestElements_nil, Finset.union_empty] at he
    exact he.symm
  isTopA := hT.2.2.1 tA (by simp)
  isTopB := hT.2.2.1 tB (by simp)
  isTopT := by
    have := hT.2.2.2.1 t (by simp)
    rwa [Finset.inter_eq_left.mpr hKsub] at this
  top_eq := by
    have he := hT.2.2.2.2.1
    simp only [forestElements_cons, forestElements_nil, Finset.union_empty] at he
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hxK
      have hxT : x ∈ elements tA ∪ elements tB := he ▸ hKsub hxK
      rcases Finset.mem_union.mp hxT with hxA | hxB
      · exact Or.inl ⟨hxK, hxA⟩
      · exact Or.inr ⟨hxK, hxB⟩
    · rintro (⟨hxK, _⟩ | ⟨hxK, _⟩) <;> exact hxK
  hanging_eq := by
    have hh := hT.2.2.2.2.2
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.toFinset_append] at hh
    rw [hangingSubtrees_inter_elements, hangingSubtrees_inter_elements]
    exact hh.symm
  boundaries_mem := hbd

theorem BSTMerge.cost_ofTopTreeTransform {α : Type*} [LinearOrder α] {tA tB t : BinaryTree α}
    {K : Finset α} (hT : TopTreeTransform [tA, tB] [t] K)
    (hdisj : Disjoint (elements tA) (elements tB))
    (hKsub : K ⊆ elements t)
    (hbd : ∀ x, IsBlockBoundary (elements tA) (elements tB) x → x ∈ K) :
    (BSTMerge.ofTopTreeTransform hT hdisj hKsub hbd).cost = K.card := by
  rfl

/-- Definition `def: bstmergesort` (`main.tex:316`): a BST mergesort execution over a contiguous
input slice `[lo, lo + len)` of a permutation `π : Equiv.Perm (Fin n)`. -/
inductive BSTMergesortSlice {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (lo len : ℕ) → BinaryTree ℕ → Type _
  | single (lo : ℕ) (hlo : lo < n) :
      BSTMergesortSlice π lo 1 (.node (π ⟨lo, hlo⟩).val .nil .nil)
  | merge {lo len₁ len₂ : ℕ} {tA tB t : BinaryTree ℕ}
      (h1 : 0 < len₁) (h2 : 0 < len₂)
      (left : BSTMergesortSlice π lo len₁ tA)
      (right : BSTMergesortSlice π (lo + len₁) len₂ tB)
      (step : BSTMerge tA tB t) :
      BSTMergesortSlice π lo (len₁ + len₂) t

/-- Full BST mergesort execution sorting a permutation `π : Equiv.Perm (Fin n)`. -/
abbrev BSTMergesort {n : ℕ} (π : Equiv.Perm (Fin n)) (t : BinaryTree ℕ) : Type _ :=
  BSTMergesortSlice π 0 n t

/-- Total access cost of a BST mergesort: sum of accesses across all merges (`main.tex:316`). -/
@[expose] def BSTMergesortSlice.cost {n : ℕ} {π : Equiv.Perm (Fin n)} :
    {lo len : ℕ} → {t : BinaryTree ℕ} → BSTMergesortSlice π lo len t → ℕ
  | _, _, _, .single _ _ => 0
  | _, _, _, .merge _ _ l r step => l.cost + r.cost + step.cost

@[simp] theorem BSTMergesortSlice.cost_single {n : ℕ} {π : Equiv.Perm (Fin n)}
    (lo : ℕ) (hlo : lo < n) : (BSTMergesortSlice.single (π := π) lo hlo).cost = 0 := rfl

@[simp] theorem BSTMergesortSlice.cost_merge {n : ℕ} {π : Equiv.Perm (Fin n)}
    {lo len₁ len₂ : ℕ} {tA tB t : BinaryTree ℕ} (h1 : 0 < len₁) (h2 : 0 < len₂)
    (l : BSTMergesortSlice π lo len₁ tA) (r : BSTMergesortSlice π (lo + len₁) len₂ tB)
    (step : BSTMerge tA tB t) :
    (BSTMergesortSlice.merge h1 h2 l r step).cost = l.cost + r.cost + step.cost := rfl

/-- The keys in the output BST of a `BSTMergesortSlice π lo len t` are precisely the image of
`π` on `[lo, lo + len)`. -/
theorem BSTMergesortSlice.elements_eq {n : ℕ} {π : Equiv.Perm (Fin n)}
    {lo len : ℕ} {t : BinaryTree ℕ} (m : BSTMergesortSlice π lo len t) :
    lo + len ≤ n ∧
    elements t = (Finset.univ.filter fun i : Fin n => lo ≤ i.val ∧ i.val < lo + len).image
      (fun i => (π i).val) := by
  induction m with
  | single lo hlo =>
    refine ⟨by omega, ?_⟩
    ext y
    simp only [elements, Finset.union_empty, Finset.mem_insert, Finset.notMem_empty, or_false,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl; exact ⟨⟨lo, hlo⟩, ⟨le_rfl, by simp⟩, rfl⟩
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      have : i = ⟨lo, hlo⟩ := Fin.ext (by dsimp; omega)
      rw [this]
  | merge h1 h2 l r step ihl ihr =>
    obtain ⟨hl_le, hl_el⟩ := ihl
    obtain ⟨hr_le, hr_el⟩ := ihr
    refine ⟨by omega, ?_⟩
    rw [step.elements_eq, hl_el, hr_el, ← Finset.image_union]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- The output BST of a `BSTMergesortSlice` is ordered and non-empty. -/
theorem BSTMergesortSlice.ordered_and_nonempty {n : ℕ} {π : Equiv.Perm (Fin n)}
    {lo len : ℕ} {t : BinaryTree ℕ} (m : BSTMergesortSlice π lo len t) :
    Ordered t ∧ (elements t).Nonempty := by
  induction m with
  | single lo hlo =>
    exact ⟨⟨trivial, trivial, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim⟩, ⟨(π ⟨lo, hlo⟩).val, by simp [elements]⟩⟩
  | merge _ _ _ _ step ihl _ =>
    exact ⟨step.orderedT, by
      obtain ⟨x, hx⟩ := ihl.2
      exact ⟨x, step.elements_eq ▸ Finset.mem_union_left _ hx⟩⟩

/-- Lower bound on the cost of any BST mergesort slice: `2 * (len - 1) ≤ m.cost`. -/
theorem BSTMergesortSlice.two_mul_pred_le_cost {n : ℕ} {π : Equiv.Perm (Fin n)}
    {lo len : ℕ} {t : BinaryTree ℕ} (m : BSTMergesortSlice π lo len t) :
    2 * (len - 1) ≤ m.cost := by
  induction m with
  | single _ _ => simp [cost]
  | merge h1 h2 l r step ihl ihr =>
    simp only [cost]
    have hstep := step.two_le_cost l.ordered_and_nonempty.2 r.ordered_and_nonempty.2
    omega

end BSTMergesort

/-! ### Algorithm 1 (`arboralMerge`), `lem: arboralcorrectness`, and `thm: offlinealg` -/

section ArborealMergesort

/-- Algorithm 1 (`algo: arboralmerge`, `main.tex:329-349`): combine two arborally satisfied
sets `A` (on `[xL, xM]`) and `B` (on `[xM + 1, xR]`) by adding all merge-accessed keys `S`
along the left (`xL`), middle (`xM`), and right (`xR`) columns. -/
def arboralMerge (xL xM xR : ℕ) (A B : Finset (ℕ × ℕ)) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  A ∪ B ∪ (S.image fun y => (xL, y)) ∪ (S.image fun y => (xM, y)) ∪ (S.image fun y => (xR, y))

/-- Arboreal mergesort (`main.tex:351-355`): recursively applies Algorithm 1 along the
recursion tree of a BST mergesort execution. -/
def arboralMergesort {n : ℕ} {π : Equiv.Perm (Fin n)} :
    {lo len : ℕ} → {t : BinaryTree ℕ} → BSTMergesortSlice π lo len t → Finset (ℕ × ℕ)
  | _, _, _, .single lo hlo => {(lo, (π ⟨lo, hlo⟩).val)}
  | _, _, _, .merge (lo := lo) (len₁ := len₁) (len₂ := len₂) _ _ l r step =>
      arboralMerge lo (lo + len₁ - 1) (lo + len₁ + len₂ - 1)
        (arboralMergesort l) (arboralMergesort r) step.top

private theorem arboralMerge_correct {xL xM xR : ℕ} (hLM : xL ≤ xM) (hMR : xM + 1 ≤ xR)
    {A B : Finset (ℕ × ℕ)} {tA tB t : BinaryTree ℕ}
    (hA : IsArborallySatisfied A) (hB : IsArborallySatisfied B)
    (hDCA : IsDoublyCongruent xL xM A tA) (hDCB : IsDoublyCongruent (xM + 1) xR B tB)
    (step : BSTMerge tA tB t) :
    let D := arboralMerge xL xM xR A B step.top
    IsArborallySatisfied D ∧
    IsDoublyCongruent xL xR D t ∧
    D.card ≤ A.card + B.card + 3 * step.cost := by
  intro D
  set CL := step.top.image fun y => (xL, y)
  set CM := step.top.image fun y => (xM, y)
  set CR := step.top.image fun y => (xR, y)
  set C := CL ∪ CM ∪ CR
  have hD_eq : D = A ∪ B ∪ C := by
    simp only [D, arboralMerge, C, CL, CM, CR, Finset.union_assoc]
  have hA_sub : A ⊆ D := by
    rw [hD_eq]; intro p hp; exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  have hB_sub : B ⊆ D := by
    rw [hD_eq]; intro p hp; exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
  have hCL_sub : CL ⊆ D := by
    rw [hD_eq]; intro p hp
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have hCM_sub : CM ⊆ D := by
    rw [hD_eq]; intro p hp
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
  have hCR_sub : CR ⊆ D := by
    rw [hD_eq]; intro p hp
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hp)
  -- Helper: any point in C has `p.1 ∈ {xL, xM, xR}` and `p.2 ∈ step.top`.
  have mem_C_iff : ∀ p : ℕ × ℕ, p ∈ C ↔ (p.1 = xL ∨ p.1 = xM ∨ p.1 = xR) ∧ p.2 ∈ step.top := by
    intro ⟨x, y⟩
    simp only [C, CL, CM, CR, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ((⟨y', hy', rfl, rfl⟩ | ⟨y', hy', rfl, rfl⟩) | ⟨y', hy', rfl, rfl⟩)
      · exact ⟨Or.inl rfl, hy'⟩
      · exact ⟨Or.inr (Or.inl rfl), hy'⟩
      · exact ⟨Or.inr (Or.inr rfl), hy'⟩
    · rintro ⟨rfl | rfl | rfl, hy⟩
      · exact Or.inl (Or.inl ⟨y, hy, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨y, hy, rfl, rfl⟩)
      · exact Or.inr ⟨y, hy, rfl, rfl⟩
  -- Helper for (p ∈ A, q ∈ C):
  have handleAC : ∀ p ∈ A, ∀ q ∈ C, p.1 ≠ q.1 → p.2 ≠ q.2 →
      ∃ r ∈ D, r ≠ p ∧ r ≠ q ∧ inRect p q r := by
    intro p hp q hq hne1 hne2
    obtain ⟨hqx, hqy⟩ := (mem_C_iff q).mp hq
    rw [step.top_eq, Finset.mem_union] at hqy
    rcases hqy with hqA | hqB
    · -- `q.2 ∈ step.topA`: apply Observation 1 to `A`, `tA`, `step.topA`, and column `q.1`!
      have hcol_side : q.1 ≤ xL ∨ xM ≤ q.1 := by
        rcases hqx with h | h | h <;> omega
      have hsat := observation hA hDCA step.isTopA hcol_side
      have hq_in : q ∈ A ∪ step.topA.image (fun y => (q.1, y)) :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q.2, hqA, Prod.ext rfl rfl⟩)
      obtain ⟨r, hr, hrp, hrq, hrect⟩ :=
        hsat p (Finset.mem_union_left _ hp) q hq_in hne1 hne2
      refine ⟨r, ?_, hrp, hrq, hrect⟩
      rcases Finset.mem_union.mp hr with hrA | hrC
      · exact hA_sub hrA
      · obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hrC
        have hyT : y ∈ step.top := step.top_eq ▸ Finset.mem_union_left _ hyA
        rw [hD_eq]
        exact Finset.mem_union_right _ ((mem_C_iff (q.1, y)).mpr ⟨hqx, hyT⟩)
    · -- `q.2 ∈ step.topB`: use block boundary `a ∈ step.topA` between `p.2` and `q.2`!
      have hp_el : p.2 ∈ elements tA := by
        rw [hDCA.1.keys_eq]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hq_el : q.2 ∈ elements tB := step.isTopB.subset hqB
      obtain ⟨a, haA, _, _, hba, _, ha1, ha2, _, _⟩ :=
        exists_blockBoundary_between step.disjointAB hp_el hq_el
      have haT : a ∈ step.top := step.boundaries_mem a hba
      have ha_ne_q2 : a ≠ q.2 := fun h => Finset.disjoint_left.mp step.disjointAB haA (h ▸ hq_el)
      refine ⟨(q.1, a),
        by rw [hD_eq]; exact Finset.mem_union_right _ ((mem_C_iff _).mpr ⟨hqx, haT⟩),
        fun h => hne1 (congrArg Prod.fst h).symm,
        fun h => ha_ne_q2 (congrArg Prod.snd h),
        ⟨min_le_right _ _, le_max_right _ _, ha1, ha2⟩⟩
  -- Helper for (p ∈ B, q ∈ C):
  have handleBC : ∀ p ∈ B, ∀ q ∈ C, p.1 ≠ q.1 → p.2 ≠ q.2 →
      ∃ r ∈ D, r ≠ p ∧ r ≠ q ∧ inRect p q r := by
    intro p hp q hq hne1 hne2
    obtain ⟨hqx, hqy⟩ := (mem_C_iff q).mp hq
    rw [step.top_eq, Finset.mem_union] at hqy
    rcases hqy with hqA | hqB
    · have hp_el : p.2 ∈ elements tB := by
        rw [hDCB.1.keys_eq]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hq_el : q.2 ∈ elements tA := step.isTopA.subset hqA
      obtain ⟨_, _, b, hbB, _, hbb, _, _, hb1, hb2⟩ :=
        exists_blockBoundary_between step.disjointAB hq_el hp_el
      have hbT : b ∈ step.top := step.boundaries_mem b hbb
      have hb_ne_q2 : b ≠ q.2 := fun h => Finset.disjoint_left.mp step.disjointAB hq_el (h ▸ hbB)
      refine ⟨(q.1, b),
        by rw [hD_eq]; exact Finset.mem_union_right _ ((mem_C_iff _).mpr ⟨hqx, hbT⟩),
        fun h => hne1 (congrArg Prod.fst h).symm,
        fun h => hb_ne_q2 (congrArg Prod.snd h),
        ⟨min_le_right _ _, le_max_right _ _, by simpa [min_comm] using hb1,
          by simpa [max_comm] using hb2⟩⟩
    · have hcol_side : q.1 ≤ xM + 1 ∨ xR ≤ q.1 := by
        rcases hqx with h | h | h <;> omega
      have hsat := observation hB hDCB step.isTopB hcol_side
      have hq_in : q ∈ B ∪ step.topB.image (fun y => (q.1, y)) :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q.2, hqB, Prod.ext rfl rfl⟩)
      obtain ⟨r, hr, hrp, hrq, hrect⟩ :=
        hsat p (Finset.mem_union_left _ hp) q hq_in hne1 hne2
      refine ⟨r, ?_, hrp, hrq, hrect⟩
      rcases Finset.mem_union.mp hr with hrB | hrC
      · exact hB_sub hrB
      · obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hrC
        have hyT : y ∈ step.top := step.top_eq ▸ Finset.mem_union_right _ hyB
        rw [hD_eq]
        exact Finset.mem_union_right _ ((mem_C_iff (q.1, y)).mpr ⟨hqx, hyT⟩)
  -- Helper for (p ∈ A, q ∈ B):
  have handleAB : ∀ p ∈ A, ∀ q ∈ B,
      ∃ r ∈ D, r ≠ p ∧ r ≠ q ∧ inRect p q r := by
    intro p hp q hq
    have hp_x := hDCA.1.in_band p hp
    have hq_x := hDCB.1.in_band q hq
    have hp_el : p.2 ∈ elements tA := by
      rw [hDCA.1.keys_eq]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hq_el : q.2 ∈ elements tB := by
      rw [hDCB.1.keys_eq]; exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
    obtain ⟨_, _, b, hbB, _, hbb, _, _, hb1, hb2⟩ :=
      exists_blockBoundary_between step.disjointAB hp_el hq_el
    have hbT : b ∈ step.top := step.boundaries_mem b hbb
    have hb_ne_p2 : b ≠ p.2 := fun h => Finset.disjoint_left.mp step.disjointAB hp_el (h ▸ hbB)
    refine ⟨(xM, b), hCM_sub (Finset.mem_image_of_mem _ hbT),
      fun h => hb_ne_p2 (congrArg Prod.snd h),
      fun h => by have := congrArg Prod.fst h; dsimp only at this; omega,
      ⟨?_, ?_, hb1, hb2⟩⟩ <;> dsimp only <;> omega
  -- 1. Arboral satisfaction of D:
  have hsatD : IsArborallySatisfied D := by
    intro p hp q hq hne1 hne2
    rw [hD_eq] at hp hq
    rcases Finset.mem_union.mp hp with hpAB | hpC
    · rcases Finset.mem_union.mp hpAB with hpA | hpB
      · rcases Finset.mem_union.mp hq with hqAB | hqC
        · rcases Finset.mem_union.mp hqAB with hqA | hqB
          · obtain ⟨r, hr, hrp, hrq, hrect⟩ := hA p hpA q hqA hne1 hne2
            exact ⟨r, hA_sub hr, hrp, hrq, hrect⟩
          · exact handleAB p hpA q hqB
        · exact handleAC p hpA q hqC hne1 hne2
      · rcases Finset.mem_union.mp hq with hqAB | hqC
        · rcases Finset.mem_union.mp hqAB with hqA | hqB
          · obtain ⟨r, hr, hrq, hrp, hrect⟩ := handleAB q hqA p hpB
            exact ⟨r, hr, hrp, hrq, ⟨by simpa [min_comm] using hrect.1,
              by simpa [max_comm] using hrect.2.1, by simpa [min_comm] using hrect.2.2.1,
              by simpa [max_comm] using hrect.2.2.2⟩⟩
          · obtain ⟨r, hr, hrp, hrq, hrect⟩ := hB p hpB q hqB hne1 hne2
            exact ⟨r, hB_sub hr, hrp, hrq, hrect⟩
        · exact handleBC p hpB q hqC hne1 hne2
    · rcases Finset.mem_union.mp hq with hqAB | hqC
      · rcases Finset.mem_union.mp hqAB with hqA | hqB
        · obtain ⟨r, hr, hrq, hrp, hrect⟩ := handleAC q hqA p hpC hne1.symm hne2.symm
          exact ⟨r, hr, hrp, hrq, ⟨by simpa [min_comm] using hrect.1,
            by simpa [max_comm] using hrect.2.1, by simpa [min_comm] using hrect.2.2.1,
            by simpa [max_comm] using hrect.2.2.2⟩⟩
        · obtain ⟨r, hr, hrq, hrp, hrect⟩ := handleBC q hqB p hpC hne1.symm hne2.symm
          exact ⟨r, hr, hrp, hrq, ⟨by simpa [min_comm] using hrect.1,
            by simpa [max_comm] using hrect.2.1, by simpa [min_comm] using hrect.2.2.1,
            by simpa [max_comm] using hrect.2.2.2⟩⟩
      · obtain ⟨hpx, _⟩ := (mem_C_iff p).mp hpC
        obtain ⟨_, hqy⟩ := (mem_C_iff q).mp hqC
        refine ⟨(p.1, q.2),
          by rw [hD_eq]; exact Finset.mem_union_right _ ((mem_C_iff _).mpr ⟨hpx, hqy⟩),
          fun h => hne2 (by have := congrArg Prod.snd h; exact this.symm),
          fun h => hne1 (by have := congrArg Prod.fst h; exact this),
          ⟨min_le_left _ _, le_max_left _ _, min_le_right _ _, le_max_right _ _⟩⟩
  -- 2. Double congruence of D with `t`:
  have hbandD : ∀ p ∈ D, xL ≤ p.1 ∧ p.1 ≤ xR := by
    intro p hp
    rw [hD_eq] at hp
    rcases Finset.mem_union.mp hp with hpAB | hpC
    · rcases Finset.mem_union.mp hpAB with hpA | hpB
      · have := hDCA.1.in_band p hpA; omega
      · have := hDCB.1.in_band p hpB; omega
    · obtain ⟨hpx, _⟩ := (mem_C_iff p).mp hpC
      rcases hpx with h | h | h <;> omega
  have hkeysD : elements t = keysOf D := by
    ext y
    rw [step.elements_eq, Finset.mem_union, hDCA.1.keys_eq, hDCB.1.keys_eq,
      mem_keysOf, mem_keysOf, mem_keysOf]
    constructor
    · rintro (⟨p, hpA, rfl⟩ | ⟨p, hpB, rfl⟩)
      · exact ⟨p, hA_sub hpA, rfl⟩
      · exact ⟨p, hB_sub hpB, rfl⟩
    · rintro ⟨p, hpD, rfl⟩
      rw [hD_eq] at hpD
      rcases Finset.mem_union.mp hpD with hpAB | hpC
      · rcases Finset.mem_union.mp hpAB with hpA | hpB
        · exact Or.inl ⟨p, hpA, rfl⟩
        · exact Or.inr ⟨p, hpB, rfl⟩
      · obtain ⟨_, hyT⟩ := (mem_C_iff p).mp hpC
        have hy_el : p.2 ∈ elements tA ∪ elements tB := step.elements_eq ▸ step.isTopT.subset hyT
        rcases Finset.mem_union.mp hy_el with hyA | hyB
        · rw [hDCA.1.keys_eq, mem_keysOf] at hyA
          exact Or.inl hyA
        · rw [hDCB.1.keys_eq, mem_keysOf] at hyB
          exact Or.inr hyB
  -- Row projections for keys not in `step.top`:
  have row_eq_A : ∀ y ∈ elements tA, y ∉ step.top →
      ∀ x, (x, y) ∈ D ↔ (x, y) ∈ A := by
    intro y hyA hyT x
    rw [hD_eq, Finset.mem_union, Finset.mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact h
      · have hyB : y ∈ elements tB := by
          rw [hDCB.1.keys_eq, mem_keysOf]; exact ⟨(x, y), h, rfl⟩
        exact (Finset.disjoint_left.mp step.disjointAB hyA hyB).elim
      · exact (hyT ((mem_C_iff (x, y)).mp h).2).elim
    · intro h; exact Or.inl (Or.inl h)
  have row_eq_B : ∀ y ∈ elements tB, y ∉ step.top →
      ∀ x, (x, y) ∈ D ↔ (x, y) ∈ B := by
    intro y hyB hyT x
    rw [hD_eq, Finset.mem_union, Finset.mem_union]
    constructor
    · rintro ((h | h) | h)
      · have hyA : y ∈ elements tA := by
          rw [hDCA.1.keys_eq, mem_keysOf]; exact ⟨(x, y), h, rfl⟩
        exact (Finset.disjoint_left.mp step.disjointAB hyA hyB).elim
      · exact h
      · exact (hyT ((mem_C_iff (x, y)).mp h).2).elim
    · intro h; exact Or.inl (Or.inr h)
  have hleft_heap : ∀ a b, IsAncestor t a b → leftPriority xL D a ≤ leftPriority xL D b := by
    intro a b hab
    by_cases ha : a ∈ step.top
    · have hmem : (xL, a) ∈ D := hCL_sub (Finset.mem_image_of_mem _ ha)
      have hmin_le : minX D a ≤ xL := minX_le hmem
      rw [leftPriority_eq_zero_of_minX_le hmin_le]
      exact Nat.zero_le _
    · obtain ⟨s, hs, has, hbs, habs⟩ := isAncestor_mem_hangingSubtrees step.orderedT
        (by rw [Finset.inter_eq_left.mpr step.isTopT.subset]; exact step.isTopT) hab ha
      have hs_ab : s ∈ (hangingSubtrees tA step.topA).toFinset ∪
          (hangingSubtrees tB step.topB).toFinset := by
        rw [← step.hanging_eq, List.mem_toFinset]; exact hs
      have hb : b ∉ step.top := fun hbT =>
        ha (step.isTopT.ancestor_mem a b hab hbT)
      rcases Finset.mem_union.mp hs_ab with hsA | hsB
      · rw [List.mem_toFinset] at hsA
        have haA : a ∈ elements tA := elements_subset_of_mem_hangingSubtrees hsA has
        have hbA : b ∈ elements tA := elements_subset_of_mem_hangingSubtrees hsA hbs
        exact leftPriority_le_of_eq_minX (minX_eq_of_row (row_eq_A a haA ha))
          (minX_eq_of_row (row_eq_A b hbA hb))
          (hDCA.1.treap.minHeap a b (isAncestor_of_mem_hangingSubtrees hsA habs))
      · rw [List.mem_toFinset] at hsB
        have haB : a ∈ elements tB := elements_subset_of_mem_hangingSubtrees hsB has
        have hbB : b ∈ elements tB := elements_subset_of_mem_hangingSubtrees hsB hbs
        exact leftPriority_le_of_shift (by omega)
          (minX_eq_of_row (row_eq_B a haB ha)) (minX_eq_of_row (row_eq_B b hbB hb))
          (hDCB.1.in_band _ (minX_mem (hDCB.1.keys_eq ▸ haB))).1
          (hDCB.1.in_band _ (minX_mem (hDCB.1.keys_eq ▸ hbB))).1
          (hDCB.1.treap.minHeap a b (isAncestor_of_mem_hangingSubtrees hsB habs))
  have hright_heap : ∀ a b, IsAncestor t a b → rightPriority xR D a ≤ rightPriority xR D b := by
    intro a b hab
    by_cases ha : a ∈ step.top
    · have hmem : (xR, a) ∈ D := hCR_sub (Finset.mem_image_of_mem _ ha)
      have hmax_ge : xR ≤ maxX D a := le_maxX hmem
      rw [rightPriority_eq_zero_of_le_maxX hmax_ge]
      exact Nat.zero_le _
    · obtain ⟨s, hs, has, hbs, habs⟩ := isAncestor_mem_hangingSubtrees step.orderedT
        (by rw [Finset.inter_eq_left.mpr step.isTopT.subset]; exact step.isTopT) hab ha
      have hs_ab : s ∈ (hangingSubtrees tA step.topA).toFinset ∪
          (hangingSubtrees tB step.topB).toFinset := by
        rw [← step.hanging_eq, List.mem_toFinset]; exact hs
      have hb : b ∉ step.top := fun hbT =>
        ha (step.isTopT.ancestor_mem a b hab hbT)
      rcases Finset.mem_union.mp hs_ab with hsA | hsB
      · rw [List.mem_toFinset] at hsA
        have haA : a ∈ elements tA := elements_subset_of_mem_hangingSubtrees hsA has
        have hbA : b ∈ elements tA := elements_subset_of_mem_hangingSubtrees hsA hbs
        exact rightPriority_le_of_shift (by omega)
          (maxX_eq_of_row (row_eq_A a haA ha)) (maxX_eq_of_row (row_eq_A b hbA hb))
          (hDCA.2.in_band _ (maxX_mem (hDCA.2.keys_eq ▸ haA))).2
          (hDCA.2.in_band _ (maxX_mem (hDCA.2.keys_eq ▸ hbA))).2
          (hDCA.2.treap.minHeap a b (isAncestor_of_mem_hangingSubtrees hsA habs))
      · rw [List.mem_toFinset] at hsB
        have haB : a ∈ elements tB := elements_subset_of_mem_hangingSubtrees hsB has
        have hbB : b ∈ elements tB := elements_subset_of_mem_hangingSubtrees hsB hbs
        exact rightPriority_le_of_eq_maxX (maxX_eq_of_row (row_eq_B a haB ha))
          (maxX_eq_of_row (row_eq_B b hbB hb))
          (hDCB.2.treap.minHeap a b (isAncestor_of_mem_hangingSubtrees hsB habs))
  -- 3. Cardinality bound:
  have hcardD : D.card ≤ A.card + B.card + 3 * step.cost := by
    have h1 := Finset.card_union_le (A ∪ B ∪ CL ∪ CM) CR
    have h2 := Finset.card_union_le (A ∪ B ∪ CL) CM
    have h3 := Finset.card_union_le (A ∪ B) CL
    have h4 := Finset.card_union_le A B
    have hcL : CL.card ≤ step.top.card := Finset.card_image_le
    have hcM : CM.card ≤ step.top.card := Finset.card_image_le
    have hcR : CR.card ≤ step.top.card := Finset.card_image_le
    change (A ∪ B ∪ CL ∪ CM ∪ CR).card ≤ A.card + B.card + 3 * step.top.card
    omega
  exact ⟨hsatD, ⟨⟨hbandD, hkeysD, ⟨step.orderedT, hleft_heap⟩⟩,
    ⟨hbandD, hkeysD, ⟨step.orderedT, hright_heap⟩⟩⟩, hcardD⟩

/-- Lemma `lem: arboralcorrectness` (`main.tex:413-454`): Algorithm 1 (`arboralMergesort`)
produces an arborally satisfied point set doubly congruent to the output BST `t`, containing all
points of the input slice, with cardinality at most `len + 3 * m.cost`. -/
theorem arboralMergesort_correct {n : ℕ} {π : Equiv.Perm (Fin n)}
    {lo len : ℕ} {t : BinaryTree ℕ} (m : BSTMergesortSlice π lo len t) :
    IsArborallySatisfied (arboralMergesort m) ∧
    IsDoublyCongruent lo (lo + len - 1) (arboralMergesort m) t ∧
    (∀ i : Fin n, lo ≤ i.val → i.val < lo + len → (i.val, (π i).val) ∈ arboralMergesort m) ∧
    (arboralMergesort m).card ≤ len + 3 * m.cost := by
  induction m with
  | single lo hlo =>
    have hband : ∀ p ∈ ({(lo, (π ⟨lo, hlo⟩).val)} : Finset (ℕ × ℕ)),
        lo ≤ p.1 ∧ p.1 ≤ lo + 1 - 1 := by
      intro p hp; simp only [Finset.mem_singleton] at hp; subst hp; omega
    have hkeys : elements (.node (π ⟨lo, hlo⟩).val .nil .nil) =
        keysOf {(lo, (π ⟨lo, hlo⟩).val)} := by
      rw [keysOf_singleton]; simp [elements]
    have hord : Ordered (.node (π ⟨lo, hlo⟩).val .nil .nil) :=
      ⟨trivial, trivial, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    have hheap : ∀ pri : ℕ → ℕ, ∀ a b,
        IsAncestor (.node (π ⟨lo, hlo⟩).val .nil .nil) a b → pri a ≤ pri b := by
      intro pri a b hab
      rw [isAncestor_node] at hab
      rcases hab with ⟨rfl, hb⟩ | h | h
      · simp only [elements, Finset.union_empty, Finset.mem_insert, Finset.notMem_empty,
          or_false] at hb
        rw [hb]
      · exact ((isAncestor_nil _ _).mp h).elim
      · exact ((isAncestor_nil _ _).mp h).elim
    refine ⟨isArborallySatisfied_singleton _,
      ⟨⟨hband, hkeys, ⟨hord, hheap _⟩⟩, ⟨hband, hkeys, ⟨hord, hheap _⟩⟩⟩, ?_, ?_⟩
    · intro i h1 h2
      have : i = ⟨lo, hlo⟩ := Fin.ext (by dsimp; omega)
      subst this; simp [arboralMergesort]
    · simp [arboralMergesort, BSTMergesortSlice.cost]
  | @merge lo len₁ len₂ tA tB t' h1 h2 l r step ihl ihr =>
    obtain ⟨hsatL, hDCL, hmemL, hcardL⟩ := ihl
    obtain ⟨hsatR, hDCR, hmemR, hcardR⟩ := ihr
    have hDCR' : IsDoublyCongruent ((lo + len₁ - 1) + 1) (lo + (len₁ + len₂) - 1)
        (arboralMergesort r) tB := by
      rwa [show (lo + len₁ - 1) + 1 = lo + len₁ by omega,
        show lo + (len₁ + len₂) - 1 = lo + len₁ + len₂ - 1 by omega]
    obtain ⟨hsat, hDC, hcard⟩ :=
      arboralMerge_correct (by omega : lo ≤ lo + len₁ - 1)
        (by omega : (lo + len₁ - 1) + 1 ≤ lo + (len₁ + len₂) - 1)
        hsatL hsatR hDCL hDCR' step
    have heq_ar : arboralMergesort (.merge h1 h2 l r step) =
        arboralMerge lo (lo + len₁ - 1) (lo + (len₁ + len₂) - 1)
          (arboralMergesort l) (arboralMergesort r) step.top := by
      simp [arboralMergesort, Nat.add_assoc]
    rw [heq_ar]
    refine ⟨hsat, hDC, ?_, ?_⟩
    · intro i hi1 hi2
      by_cases hi : i.val < lo + len₁
      · have := hmemL i hi1 hi
        unfold arboralMerge
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ this)))
      · have := hmemR i (by omega) (by omega)
        unfold arboralMerge
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ this)))
    · simp only [BSTMergesortSlice.cost]
      omega

/-- Build an `OfflineArboralSat π` from any `BSTMergesort π t` (`n ≥ 1`). -/
def offlineArboralSatOfBSTMergesort {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin n)}
    {t : BinaryTree ℕ} (m : BSTMergesort π t) : OfflineArboralSat π where
  points := arboralMergesort m
  contains_graph := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact (arboralMergesort_correct m).2.2.1 i (Nat.zero_le _) (by simp)
  in_grid := by
    intro p hp
    have hDC := (arboralMergesort_correct m).2.1.1
    have hband := hDC.in_band p hp
    have hp2 : p.2 ∈ elements t := by
      rw [hDC.keys_eq]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hel := (m.elements_eq).2
    rw [hel] at hp2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp2
    exact ⟨by omega, hi ▸ (π i).isLt⟩
  satisfied := (arboralMergesort_correct m).1

/-- Theorem `thm: offlinealg` (`main.tex:319-321, 458-460`): any BST mergesort sorting a
permutation `π` (`n ≥ 2`) with `m.cost` accesses implies `optBSTCost t₀ π ≤ 136 * m.cost` for
any initial ordered BST `t₀` on `Fin n`. -/
theorem thm_offlinealg {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    (t₀ : BinaryTree (Fin n)) (ht₀ : Ordered t₀) (ht₀_el : elements t₀ = Finset.univ)
    {t : BinaryTree ℕ} (m : BSTMergesort π t) :
    optBSTCost t₀ π ≤ 136 * m.cost := by
  let A := offlineArboralSatOfBSTMergesort (by omega) m
  have hdem := demaine_bst_of_arboral (by omega) π t₀ ht₀ ht₀_el A
  have hcard : A.points.card ≤ n + 3 * m.cost := (arboralMergesort_correct m).2.2.2
  have hn_le : n ≤ m.cost := by
    have := m.two_mul_pred_le_cost
    omega
  omega

end ArborealMergesort

/-! ### BT Partition Sort, Duality (`lem: btpartition`), `thm: offlineps`, and `thm: dualoffline` -/

section PartitionSort

/-- Map the keys of a `BinaryTree ℕ` through a permutation's inverse `k ↦ (π⁻¹ k).val`
(returning `k` unchanged for out-of-range keys). -/
def mapPermInv {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  if h : k < n then (π⁻¹ ⟨k, h⟩).val else k

theorem mapPermInv_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    mapPermInv π k < n := by
  simp only [mapPermInv, hk, ↓reduceDIte]
  exact (π⁻¹ ⟨k, hk⟩).isLt

theorem mapPermInv_inv {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    mapPermInv π⁻¹ (mapPermInv π k) = k := by
  simp only [mapPermInv, hk, ↓reduceDIte, (π⁻¹ ⟨k, hk⟩).isLt, inv_inv, Fin.eta]
  exact congrArg Fin.val (π.apply_symm_apply ⟨k, hk⟩)

theorem mapPermInv_injOn {n : ℕ} (π : Equiv.Perm (Fin n)) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : mapPermInv π a = mapPermInv π b) : a = b := by
  have := congrArg (mapPermInv π⁻¹) h
  rwa [mapPermInv_inv π ha, mapPermInv_inv π hb] at this

private theorem elements_map_binaryTree {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (t : BinaryTree α) :
    elements (t.map f) = (elements t).image f := by
  induction t with
  | nil => simp [BinaryTree.map, elements]
  | node a l r ihl ihr =>
    simp [BinaryTree.map, elements, ihl, ihr, Finset.image_insert, Finset.image_union]

private theorem map_map_binaryTree_id {α : Type*} {f g : α → α} {t : BinaryTree α}
    (h : ∀ x ∈ inOrder t, g (f x) = x) : (t.map f).map g = t := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    simp only [BinaryTree.map, BinaryTree.node.injEq]
    refine ⟨h a (by simp), ihl fun x hx => h x (by simp [hx]),
      ihr fun x hx => h x (by simp [hx])⟩

private theorem isAncestor_map_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} {t : BinaryTree α}
    (hinj : ∀ x ∈ elements t, ∀ y ∈ elements t, f x = f y → x = y)
    {a b : α} (ha : a ∈ elements t) (hb : b ∈ elements t) :
    IsAncestor (t.map f) (f a) (f b) ↔ IsAncestor t a b := by
  induction t with
  | nil => simp [elements] at ha
  | node x l r ihl ihr =>
    simp only [BinaryTree.map, isAncestor_node]
    constructor
    · rintro (⟨hfx, _⟩ | hl | hr)
      · have hax : a = x := hinj a ha x (by simp) hfx
        exact Or.inl ⟨hax, hb⟩
      · have hal : a ∈ elements l := by
          obtain ⟨a', ha'l, hfa⟩ := Finset.mem_image.mp (elements_map_binaryTree f l ▸ hl.mem_left)
          have := hinj a ha a' (mem_elements_node.mpr (Or.inr (Or.inl ha'l))) hfa.symm
          exact this ▸ ha'l
        have hbl : b ∈ elements l := by
          obtain ⟨b', hb'l, hfb⟩ := Finset.mem_image.mp (elements_map_binaryTree f l ▸ hl.mem_right)
          have := hinj b hb b' (mem_elements_node.mpr (Or.inr (Or.inl hb'l))) hfb.symm
          exact this ▸ hb'l
        exact Or.inr (Or.inl ((ihl (fun u hu v hv =>
          hinj u (mem_elements_node.mpr (Or.inr (Or.inl hu)))
            v (mem_elements_node.mpr (Or.inr (Or.inl hv)))) hal hbl).mp hl))
      · have har : a ∈ elements r := by
          obtain ⟨a', ha'r, hfa⟩ := Finset.mem_image.mp (elements_map_binaryTree f r ▸ hr.mem_left)
          have := hinj a ha a' (mem_elements_node.mpr (Or.inr (Or.inr ha'r))) hfa.symm
          exact this ▸ ha'r
        have hbr : b ∈ elements r := by
          obtain ⟨b', hb'r, hfb⟩ := Finset.mem_image.mp (elements_map_binaryTree f r ▸ hr.mem_right)
          have := hinj b hb b' (mem_elements_node.mpr (Or.inr (Or.inr hb'r))) hfb.symm
          exact this ▸ hb'r
        exact Or.inr (Or.inr ((ihr (fun u hu v hv =>
          hinj u (mem_elements_node.mpr (Or.inr (Or.inr hu)))
            v (mem_elements_node.mpr (Or.inr (Or.inr hv)))) har hbr).mp hr))
    · rintro (⟨rfl, _⟩ | hl | hr)
      · refine Or.inl ⟨rfl, ?_⟩
        change f b ∈ elements ((BinaryTree.node a l r).map f)
        rw [elements_map_binaryTree]
        exact Finset.mem_image_of_mem f hb
      · exact Or.inr (Or.inl ((ihl (fun u hu v hv =>
          hinj u (mem_elements_node.mpr (Or.inr (Or.inl hu)))
            v (mem_elements_node.mpr (Or.inr (Or.inl hv)))) hl.mem_left hl.mem_right).mpr hl))
      · exact Or.inr (Or.inr ((ihr (fun u hu v hv =>
          hinj u (mem_elements_node.mpr (Or.inr (Or.inr hu)))
            v (mem_elements_node.mpr (Or.inr (Or.inr hv)))) hr.mem_left hr.mem_right).mpr hr))

private theorem isTopTree_map_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} {t : BinaryTree α} {τ : Finset α}
    (hinj : ∀ x ∈ elements t, ∀ y ∈ elements t, f x = f y → x = y)
    (hsub : τ ⊆ elements t) :
    IsTopTree (t.map f) (τ.image f) ↔ IsTopTree t τ := by
  constructor
  · intro h
    refine ⟨hsub, fun a b hab hb => ?_⟩
    have hfa : f a ∈ τ.image f :=
      h.ancestor_mem (f a) (f b)
        ((isAncestor_map_iff hinj hab.mem_left hab.mem_right).mpr hab)
        (Finset.mem_image_of_mem f hb)
    obtain ⟨a', ha'τ, hfa'⟩ := Finset.mem_image.mp hfa
    have := hinj a hab.mem_left a' (hsub ha'τ) hfa'.symm
    exact this ▸ ha'τ
  · intro h
    refine ⟨by rw [elements_map_binaryTree]; exact Finset.image_subset_image h.subset,
      fun fa fb hab hfb => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (elements_map_binaryTree f t ▸ hab.mem_left)
    obtain ⟨b, hbτ, rfl⟩ := Finset.mem_image.mp hfb
    have hab' := (isAncestor_map_iff hinj ha (h.subset hbτ)).mp hab
    exact Finset.mem_image_of_mem f (h.ancestor_mem a b hab' hbτ)

private theorem hangingSubtrees_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} {t : BinaryTree α} {τ : Finset α}
    (hinj : ∀ x ∈ elements t, ∀ y ∈ elements t, f x = f y → x = y)
    (hsub : τ ⊆ elements t) :
    hangingSubtrees (t.map f) (τ.image f) = (hangingSubtrees t τ).map (BinaryTree.map f) := by
  induction t generalizing τ with
  | nil => simp [BinaryTree.map, hangingSubtrees_nil]
  | node a l r ihl ihr =>
    simp only [BinaryTree.map, hangingSubtrees_node]
    have ha_iff : f a ∈ τ.image f ↔ a ∈ τ := by
      constructor
      · intro h
        obtain ⟨a', ha', hfa⟩ := Finset.mem_image.mp h
        have := hinj a (by simp) a' (hsub ha') hfa.symm
        exact this ▸ ha'
      · exact Finset.mem_image_of_mem f
    by_cases ha : a ∈ τ
    · have hfa : f a ∈ τ.image f := ha_iff.mpr ha
      simp only [ha, hfa, ↓reduceIte, List.map_append]
      have hl_congr : hangingSubtrees (l.map f) (τ.image f) =
          hangingSubtrees (l.map f) ((τ ∩ elements l).image f) := by
        refine hangingSubtrees_congr fun y hy => ?_
        obtain ⟨x, hxl, rfl⟩ := Finset.mem_image.mp (elements_map_binaryTree f l ▸ hy)
        constructor
        · intro h
          obtain ⟨x', hx'τ, hfx⟩ := Finset.mem_image.mp h
          have hx_eq := hinj x (mem_elements_node.mpr (Or.inr (Or.inl hxl))) x' (hsub hx'τ) hfx.symm
          exact Finset.mem_image_of_mem f (Finset.mem_inter.mpr ⟨hx_eq ▸ hx'τ, hxl⟩)
        · intro h
          exact Finset.image_subset_image (s₁ := τ ∩ elements l) (s₂ := τ)
            Finset.inter_subset_left h
      have hr_congr : hangingSubtrees (r.map f) (τ.image f) =
          hangingSubtrees (r.map f) ((τ ∩ elements r).image f) := by
        refine hangingSubtrees_congr fun y hy => ?_
        obtain ⟨x, hxr, rfl⟩ := Finset.mem_image.mp (elements_map_binaryTree f r ▸ hy)
        constructor
        · intro h
          obtain ⟨x', hx'τ, hfx⟩ := Finset.mem_image.mp h
          have hx_eq := hinj x (mem_elements_node.mpr (Or.inr (Or.inr hxr))) x' (hsub hx'τ) hfx.symm
          exact Finset.mem_image_of_mem f (Finset.mem_inter.mpr ⟨hx_eq ▸ hx'τ, hxr⟩)
        · intro h
          exact Finset.image_subset_image (s₁ := τ ∩ elements r) (s₂ := τ)
            Finset.inter_subset_left h
      rw [hl_congr, hr_congr,
        ihl (fun u hu v hv => hinj u (mem_elements_node.mpr (Or.inr (Or.inl hu)))
          v (mem_elements_node.mpr (Or.inr (Or.inl hv)))) Finset.inter_subset_right,
        ihr (fun u hu v hv => hinj u (mem_elements_node.mpr (Or.inr (Or.inr hu)))
          v (mem_elements_node.mpr (Or.inr (Or.inr hv)))) Finset.inter_subset_right,
        hangingSubtrees_inter_elements, hangingSubtrees_inter_elements]
    · have hfa : f a ∉ τ.image f := fun h => ha (ha_iff.mp h)
      simp [ha, hfa, BinaryTree.map]

/-- A binary tree `t` is ordered by the input (time) order of permutation `π` (`main.tex:464, 471`):
all keys lie in `[0, n)` and mapping keys via `π⁻¹` yields an ordered BST. -/
def TimeOrdered {n : ℕ} (π : Equiv.Perm (Fin n)) (t : BinaryTree ℕ) : Prop :=
  (∀ x ∈ elements t, x < n) ∧ Ordered (t.map (mapPermInv π))

/-- A key `x` is a time-order block boundary between disjoint sets `K_A, K_B ⊆ [0, n)` under `π`
if its input position `π⁻¹(x)` is a block boundary between `π⁻¹(K_A)` and `π⁻¹(K_B)`. -/
def IsTimeBlockBoundary {n : ℕ} (π : Equiv.Perm (Fin n)) (K_A K_B : Finset ℕ) (x : ℕ) : Prop :=
  IsBlockBoundary (K_A.image (mapPermInv π)) (K_B.image (mapPermInv π)) (mapPermInv π x)

/-- Definition `def: btpartition` (`main.tex:470-474`): a BT partition takes a binary tree `t`
ordered by input order of `π`, accesses a top tree `top`, and splits `t` into two non-empty
binary trees `tA, tB` with disjoint keys, preserving left-to-right input ordering, unchanged
hanging subtrees, and containing all time-order block boundaries. -/
structure BTPartition {n : ℕ} (π : Equiv.Perm (Fin n)) (t tA tB : BinaryTree ℕ) where
  /-- Top tree accessed in `t`. -/
  top : Finset ℕ
  /-- Top tree in `tA`. -/
  topA : Finset ℕ
  /-- Top tree in `tB`. -/
  topB : Finset ℕ
  /-- `t` is ordered by input time order of `π`. -/
  timeOrderedT : TimeOrdered π t
  /-- `tA` is ordered by input time order of `π` (subsequence of left-to-right order of `t`). -/
  timeOrderedA : TimeOrdered π tA
  /-- `tB` is ordered by input time order of `π` (subsequence of left-to-right order of `t`). -/
  timeOrderedB : TimeOrdered π tB
  /-- Both partitions are non-empty (`main.tex:472`). -/
  nonemptyA : (elements tA).Nonempty
  /-- Both partitions are non-empty (`main.tex:472`). -/
  nonemptyB : (elements tB).Nonempty
  /-- `tA` and `tB` have disjoint keys. -/
  disjointAB : Disjoint (elements tA) (elements tB)
  /-- `tA` and `tB` partition the keys of `t`. -/
  elements_eq : elements t = elements tA ∪ elements tB
  /-- `top` is a top tree of `t`. -/
  isTopT : IsTopTree t top
  /-- `topA` is a top tree of `tA`. -/
  isTopA : IsTopTree tA topA
  /-- `topB` is a top tree of `tB`. -/
  isTopB : IsTopTree tB topB
  /-- `top = topA ∪ topB`. -/
  top_eq : top = topA ∪ topB
  /-- Unchanged hanging subtrees of `t` appear unchanged in `tA` or `tB`. -/
  hanging_eq : (hangingSubtrees t top).toFinset =
    (hangingSubtrees tA topA).toFinset ∪ (hangingSubtrees tB topB).toFinset
  /-- `top` contains the block boundaries of the partitioned output. -/
  boundaries_mem : ∀ x ∈ elements t, IsTimeBlockBoundary π (elements tA) (elements tB) x → x ∈ top

/-- Number of accesses used by a BT partition: `|τ|` (`main.tex:473`). -/
@[expose] def BTPartition.cost {n : ℕ} {π : Equiv.Perm (Fin n)} {t tA tB : BinaryTree ℕ}
    (p : BTPartition π t tA tB) : ℕ :=
  p.top.card

/-- Definition `def: btpartitionsort` (`main.tex:476-479`): a BT partition sort execution on a
key-interval `[klo, klo + klen)` recursively partitions a BT `t` into keys `< klo + klen₁` and
keys `≥ klo + klen₁` until size 1. -/
inductive BTPartitionSortSlice {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (klo klen : ℕ) → BinaryTree ℕ → Type _
  | single (klo : ℕ) (hklo : klo < n) :
      BTPartitionSortSlice π klo 1 (.node klo .nil .nil)
  | partition {klo klen₁ klen₂ : ℕ} {t tA tB : BinaryTree ℕ}
      (h1 : 0 < klen₁) (h2 : 0 < klen₂)
      (step : BTPartition π t tA tB)
      (left : BTPartitionSortSlice π klo klen₁ tA)
      (right : BTPartitionSortSlice π (klo + klen₁) klen₂ tB) :
      BTPartitionSortSlice π klo (klen₁ + klen₂) t

/-- Full BT partition sort execution sorting a permutation `π : Equiv.Perm (Fin n)` starting
from a BT `t` ordered by input order of `π`. -/
abbrev BTPartitionSort {n : ℕ} (π : Equiv.Perm (Fin n)) (t : BinaryTree ℕ) : Type _ :=
  BTPartitionSortSlice π 0 n t

/-- Total access cost of a BT partition sort: sum of accesses across all partitions. -/
@[expose] def BTPartitionSortSlice.cost {n : ℕ} {π : Equiv.Perm (Fin n)} :
    {klo klen : ℕ} → {t : BinaryTree ℕ} → BTPartitionSortSlice π klo klen t → ℕ
  | _, _, _, .single _ _ => 0
  | _, _, _, .partition _ _ step l r => step.cost + l.cost + r.cost

/-- Dualizing a single `BTPartition π t tA tB` by mapping keys via `π⁻¹` produces a `BSTMerge`
of `tA.map (mapPermInv π)` and `tB.map (mapPermInv π)` into `t.map (mapPermInv π)` with
identical access cost. -/
def BTPartition.toBSTMerge {n : ℕ} {π : Equiv.Perm (Fin n)} {t tA tB : BinaryTree ℕ}
    (p : BTPartition π t tA tB) :
    BSTMerge (tA.map (mapPermInv π)) (tB.map (mapPermInv π)) (t.map (mapPermInv π)) where
  topA := p.topA.image (mapPermInv π)
  topB := p.topB.image (mapPermInv π)
  top := p.top.image (mapPermInv π)
  orderedA := p.timeOrderedA.2
  orderedB := p.timeOrderedB.2
  orderedT := p.timeOrderedT.2
  disjointAB := by
    rw [elements_map_binaryTree, elements_map_binaryTree]
    refine Finset.disjoint_left.mpr fun y hyA hyB => ?_
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hyA
    obtain ⟨b, hbB, hfab⟩ := Finset.mem_image.mp hyB
    have heq := mapPermInv_injOn π (p.timeOrderedA.1 a haA) (p.timeOrderedB.1 b hbB) hfab.symm
    exact Finset.disjoint_left.mp p.disjointAB haA (heq ▸ hbB)
  elements_eq := by
    rw [elements_map_binaryTree, elements_map_binaryTree, elements_map_binaryTree,
      p.elements_eq, Finset.image_union]
  isTopA := (isTopTree_map_iff (fun x hx y hy =>
    mapPermInv_injOn π (p.timeOrderedA.1 x hx) (p.timeOrderedA.1 y hy))
    p.isTopA.subset).mpr p.isTopA
  isTopB := (isTopTree_map_iff (fun x hx y hy =>
    mapPermInv_injOn π (p.timeOrderedB.1 x hx) (p.timeOrderedB.1 y hy))
    p.isTopB.subset).mpr p.isTopB
  isTopT := (isTopTree_map_iff (fun x hx y hy =>
    mapPermInv_injOn π (p.timeOrderedT.1 x hx) (p.timeOrderedT.1 y hy))
    p.isTopT.subset).mpr p.isTopT
  top_eq := by rw [p.top_eq, Finset.image_union]
  hanging_eq := by
    rw [hangingSubtrees_map (fun x hx y hy =>
      mapPermInv_injOn π (p.timeOrderedT.1 x hx) (p.timeOrderedT.1 y hy)) p.isTopT.subset,
      hangingSubtrees_map (fun x hx y hy =>
        mapPermInv_injOn π (p.timeOrderedA.1 x hx) (p.timeOrderedA.1 y hy)) p.isTopA.subset,
      hangingSubtrees_map (fun x hx y hy =>
        mapPermInv_injOn π (p.timeOrderedB.1 x hx) (p.timeOrderedB.1 y hy)) p.isTopB.subset]
    ext s
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_union]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' :
          u ∈ (hangingSubtrees tA p.topA).toFinset ∪ (hangingSubtrees tB p.topB).toFinset := by
        rw [← p.hanging_eq, List.mem_toFinset]; exact hu
      rcases Finset.mem_union.mp hu' with huA | huB
      · exact Or.inl ⟨u, List.mem_toFinset.mp huA, rfl⟩
      · exact Or.inr ⟨u, List.mem_toFinset.mp huB, rfl⟩
    · rintro (⟨u, huA, rfl⟩ | ⟨u, huB, rfl⟩)
      · have huT : u ∈ (hangingSubtrees t p.top).toFinset := by
          rw [p.hanging_eq]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr huA)
        exact ⟨u, List.mem_toFinset.mp huT, rfl⟩
      · have huT : u ∈ (hangingSubtrees t p.top).toFinset := by
          rw [p.hanging_eq]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr huB)
        exact ⟨u, List.mem_toFinset.mp huT, rfl⟩
  boundaries_mem := by
    intro y hy
    rw [elements_map_binaryTree, elements_map_binaryTree] at hy
    have hyU : y ∈ (elements tA).image (mapPermInv π) ∪ (elements tB).image (mapPermInv π) := by
      rcases hy with ⟨h, _⟩ | ⟨h, _⟩
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    rw [← Finset.image_union, ← p.elements_eq] at hyU
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hyU
    exact Finset.mem_image_of_mem _ (p.boundaries_mem x hxT hy)

theorem BTPartition.toBSTMerge_cost {n : ℕ} {π : Equiv.Perm (Fin n)} {t tA tB : BinaryTree ℕ}
    (p : BTPartition π t tA tB) : p.toBSTMerge.cost = p.cost := by
  simp only [BSTMerge.cost, BTPartition.cost, BTPartition.toBSTMerge]
  exact Finset.card_image_of_injOn fun a ha b hb =>
    mapPermInv_injOn π (p.timeOrderedT.1 a (p.isTopT.subset ha))
      (p.timeOrderedT.1 b (p.isTopT.subset hb))

private theorem BSTMergesortSlice.cost_cast {n : ℕ} {π : Equiv.Perm (Fin n)}
    {lo len : ℕ} {t₁ t₂ : BinaryTree ℕ} (h : t₁ = t₂)
    (m : BSTMergesortSlice π lo len t₁) :
    (h ▸ m).cost = m.cost := by
  subst h; rfl

private theorem BTPartitionSortSlice.cost_cast {n : ℕ} {π : Equiv.Perm (Fin n)}
    {klo klen : ℕ} {t₁ t₂ : BinaryTree ℕ} (h : t₁ = t₂)
    (p : BTPartitionSortSlice π klo klen t₁) :
    (h ▸ p).cost = p.cost := by
  subst h; rfl

private theorem BTPartitionSortSlice.cost_cast_perm {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)}
    (h : π₁ = π₂) {klo klen : ℕ} {t : BinaryTree ℕ} (p : BTPartitionSortSlice π₁ klo klen t) :
    (h ▸ p).cost = p.cost := by
  subst h; rfl

private theorem OfflineArboralSat.points_cast {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)}
    (h : π₁ = π₂) (A : OfflineArboralSat π₁) :
    (h ▸ A : OfflineArboralSat π₂).points = A.points := by
  subst h; rfl

/-- Forward duality: every `BTPartitionSortSlice π klo klen t` maps to a
`BSTMergesortSlice π⁻¹ klo klen (t.map (mapPermInv π))` of identical cost. -/
def BTPartitionSortSlice.toBSTMergesortInv {n : ℕ} {π : Equiv.Perm (Fin n)} :
    {klo klen : ℕ} → {t : BinaryTree ℕ} → BTPartitionSortSlice π klo klen t →
    BSTMergesortSlice π⁻¹ klo klen (t.map (mapPermInv π))
  | _, _, _, .single klo hklo =>
      have heq : BinaryTree.node (π⁻¹ ⟨klo, hklo⟩).val .nil .nil =
          (BinaryTree.node klo .nil .nil).map (mapPermInv π) := by
        simp [BinaryTree.map, mapPermInv, hklo]
      heq ▸ .single klo hklo
  | _, _, _, .partition h1 h2 step l r =>
      .merge h1 h2 l.toBSTMergesortInv r.toBSTMergesortInv step.toBSTMerge

theorem BTPartitionSortSlice.toBSTMergesortInv_cost {n : ℕ} {π : Equiv.Perm (Fin n)}
    {klo klen : ℕ} {t : BinaryTree ℕ} (p : BTPartitionSortSlice π klo klen t) :
    p.toBSTMergesortInv.cost = p.cost := by
  induction p with
  | single _ _ =>
    simp only [toBSTMergesortInv, BSTMergesortSlice.cost_cast, BSTMergesortSlice.cost,
      BTPartitionSortSlice.cost]
  | partition h1 h2 step l r ihl ihr =>
    simp only [toBSTMergesortInv, BSTMergesortSlice.cost, BTPartitionSortSlice.cost,
      ihl, ihr, step.toBSTMerge_cost]
    omega

/-- Reverse duality for a single merge step: mapping keys via `π⁻¹` turns any `BSTMerge` on
keys `< n` into a `BTPartition` for `π⁻¹` with identical access cost. -/
def BSTMerge.toBTPartitionInv {n : ℕ} (π : Equiv.Perm (Fin n)) {tA tB t : BinaryTree ℕ}
    (m : BSTMerge tA tB t) (hA : (elements tA).Nonempty) (hB : (elements tB).Nonempty)
    (hlt : ∀ x ∈ elements t, x < n) :
    BTPartition π⁻¹ (t.map (mapPermInv π)) (tA.map (mapPermInv π)) (tB.map (mapPermInv π)) where
  top := m.top.image (mapPermInv π)
  topA := m.topA.image (mapPermInv π)
  topB := m.topB.image (mapPermInv π)
  timeOrderedT := by
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (elements_map_binaryTree (mapPermInv π) t ▸ hx)
      exact mapPermInv_lt π (hlt k hk)
    · have hid : (t.map (mapPermInv π)).map (mapPermInv π⁻¹) = t :=
        map_map_binaryTree_id fun x hx => mapPermInv_inv π (hlt x (mem_inOrder.mp hx))
      rw [hid]; exact m.orderedT
  timeOrderedA := by
    have hltA : ∀ x ∈ elements tA, x < n := fun x hx =>
      hlt x (m.elements_eq ▸ Finset.mem_union_left _ hx)
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (elements_map_binaryTree (mapPermInv π) tA ▸ hx)
      exact mapPermInv_lt π (hltA k hk)
    · have hid : (tA.map (mapPermInv π)).map (mapPermInv π⁻¹) = tA :=
        map_map_binaryTree_id fun x hx => mapPermInv_inv π (hltA x (mem_inOrder.mp hx))
      rw [hid]; exact m.orderedA
  timeOrderedB := by
    have hltB : ∀ x ∈ elements tB, x < n := fun x hx =>
      hlt x (m.elements_eq ▸ Finset.mem_union_right _ hx)
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (elements_map_binaryTree (mapPermInv π) tB ▸ hx)
      exact mapPermInv_lt π (hltB k hk)
    · have hid : (tB.map (mapPermInv π)).map (mapPermInv π⁻¹) = tB :=
        map_map_binaryTree_id fun x hx => mapPermInv_inv π (hltB x (mem_inOrder.mp hx))
      rw [hid]; exact m.orderedB
  nonemptyA := by
    rw [elements_map_binaryTree]; exact hA.image _
  nonemptyB := by
    rw [elements_map_binaryTree]; exact hB.image _
  disjointAB := by
    have hltA : ∀ x ∈ elements tA, x < n := fun x hx =>
      hlt x (m.elements_eq ▸ Finset.mem_union_left _ hx)
    have hltB : ∀ x ∈ elements tB, x < n := fun x hx =>
      hlt x (m.elements_eq ▸ Finset.mem_union_right _ hx)
    rw [elements_map_binaryTree, elements_map_binaryTree]
    refine Finset.disjoint_left.mpr fun y hyA hyB => ?_
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hyA
    obtain ⟨b, hbB, hfab⟩ := Finset.mem_image.mp hyB
    have heq := mapPermInv_injOn π (hltA a haA) (hltB b hbB) hfab.symm
    exact Finset.disjoint_left.mp m.disjointAB haA (heq ▸ hbB)
  elements_eq := by
    rw [elements_map_binaryTree, elements_map_binaryTree, elements_map_binaryTree,
      m.elements_eq, Finset.image_union]
  isTopT := (isTopTree_map_iff (fun x hx y hy =>
    mapPermInv_injOn π (hlt x hx) (hlt y hy)) m.isTopT.subset).mpr m.isTopT
  isTopA := (isTopTree_map_iff (fun x hx y hy =>
    mapPermInv_injOn π (hlt x (m.elements_eq ▸ Finset.mem_union_left _ hx))
      (hlt y (m.elements_eq ▸ Finset.mem_union_left _ hy))) m.isTopA.subset).mpr m.isTopA
  isTopB := (isTopTree_map_iff (fun x hx y hy =>
    mapPermInv_injOn π (hlt x (m.elements_eq ▸ Finset.mem_union_right _ hx))
      (hlt y (m.elements_eq ▸ Finset.mem_union_right _ hy))) m.isTopB.subset).mpr m.isTopB
  top_eq := by rw [m.top_eq, Finset.image_union]
  hanging_eq := by
    have hltA : ∀ x ∈ elements tA, x < n := fun x hx =>
      hlt x (m.elements_eq ▸ Finset.mem_union_left _ hx)
    have hltB : ∀ x ∈ elements tB, x < n := fun x hx =>
      hlt x (m.elements_eq ▸ Finset.mem_union_right _ hx)
    rw [hangingSubtrees_map (fun x hx y hy =>
      mapPermInv_injOn π (hlt x hx) (hlt y hy)) m.isTopT.subset,
      hangingSubtrees_map (fun x hx y hy =>
        mapPermInv_injOn π (hltA x hx) (hltA y hy)) m.isTopA.subset,
      hangingSubtrees_map (fun x hx y hy =>
        mapPermInv_injOn π (hltB x hx) (hltB y hy)) m.isTopB.subset]
    ext s
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_union]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' :
          u ∈ (hangingSubtrees tA m.topA).toFinset ∪ (hangingSubtrees tB m.topB).toFinset := by
        rw [← m.hanging_eq, List.mem_toFinset]; exact hu
      rcases Finset.mem_union.mp hu' with huA | huB
      · exact Or.inl ⟨u, List.mem_toFinset.mp huA, rfl⟩
      · exact Or.inr ⟨u, List.mem_toFinset.mp huB, rfl⟩
    · rintro (⟨u, huA, rfl⟩ | ⟨u, huB, rfl⟩)
      · have huT : u ∈ (hangingSubtrees t m.top).toFinset := by
          rw [m.hanging_eq]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr huA)
        exact ⟨u, List.mem_toFinset.mp huT, rfl⟩
      · have huT : u ∈ (hangingSubtrees t m.top).toFinset := by
          rw [m.hanging_eq]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr huB)
        exact ⟨u, List.mem_toFinset.mp huT, rfl⟩
  boundaries_mem := by
    intro y hy hbd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (elements_map_binaryTree (mapPermInv π) t ▸ hy)
    have hltA : ∀ x ∈ elements tA, x < n := fun x hx =>
      hlt x (m.elements_eq ▸ Finset.mem_union_left _ hx)
    have hltB : ∀ x ∈ elements tB, x < n := fun x hx =>
      hlt x (m.elements_eq ▸ Finset.mem_union_right _ hx)
    have himA : (elements (tA.map (mapPermInv π))).image (mapPermInv π⁻¹) = elements tA := by
      rw [elements_map_binaryTree, Finset.image_image]
      ext z; simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [mapPermInv_inv π (hltA a ha)]
      · intro hz; exact ⟨z, hz, mapPermInv_inv π (hltA z hz)⟩
    have himB : (elements (tB.map (mapPermInv π))).image (mapPermInv π⁻¹) = elements tB := by
      rw [elements_map_binaryTree, Finset.image_image]
      ext z; simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨b, hb, rfl⟩; rwa [mapPermInv_inv π (hltB b hb)]
      · intro hz; exact ⟨z, hz, mapPermInv_inv π (hltB z hz)⟩
    unfold IsTimeBlockBoundary at hbd
    rw [himA, himB, mapPermInv_inv π (hlt k hk)] at hbd
    exact Finset.mem_image_of_mem _ (m.boundaries_mem k hbd)

theorem BSTMerge.toBTPartitionInv_cost {n : ℕ} (π : Equiv.Perm (Fin n)) {tA tB t : BinaryTree ℕ}
    (m : BSTMerge tA tB t) (hA : (elements tA).Nonempty) (hB : (elements tB).Nonempty)
    (hlt : ∀ x ∈ elements t, x < n) :
    (m.toBTPartitionInv π hA hB hlt).cost = m.cost := by
  simp only [BTPartition.cost, BSTMerge.cost, BSTMerge.toBTPartitionInv]
  exact Finset.card_image_of_injOn fun a ha b hb =>
    mapPermInv_injOn π (hlt a (m.isTopT.subset ha)) (hlt b (m.isTopT.subset hb))

/-- Reverse duality: every `BSTMergesortSlice π lo len t` maps to a
`BTPartitionSortSlice π⁻¹ lo len (t.map (mapPermInv π))` of identical cost. -/
def BSTMergesortSlice.toBTPartitionSortInv {n : ℕ} {π : Equiv.Perm (Fin n)} :
    {lo len : ℕ} → {t : BinaryTree ℕ} → BSTMergesortSlice π lo len t →
    BTPartitionSortSlice π⁻¹ lo len (t.map (mapPermInv π))
  | _, _, _, .single lo hlo =>
      have heq : BinaryTree.node lo .nil .nil =
          (BinaryTree.node (π ⟨lo, hlo⟩).val .nil .nil).map (mapPermInv π) := by
        simp [BinaryTree.map, mapPermInv, (π ⟨lo, hlo⟩).isLt]
      heq ▸ .single lo hlo
  | _, _, _, .merge h1 h2 l r step =>
      have hlt : ∀ x ∈ elements _, x < n := by
        intro x hx
        rw [(BSTMergesortSlice.merge h1 h2 l r step).elements_eq.2] at hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact (π i).isLt
      .partition h1 h2
        (step.toBTPartitionInv π l.ordered_and_nonempty.2 r.ordered_and_nonempty.2 hlt)
        l.toBTPartitionSortInv r.toBTPartitionSortInv

theorem BSTMergesortSlice.toBTPartitionSortInv_cost {n : ℕ} {π : Equiv.Perm (Fin n)}
    {lo len : ℕ} {t : BinaryTree ℕ} (m : BSTMergesortSlice π lo len t) :
    m.toBTPartitionSortInv.cost = m.cost := by
  induction m with
  | single _ _ =>
    simp only [toBTPartitionSortInv, BTPartitionSortSlice.cost_cast, BSTMergesortSlice.cost,
      BTPartitionSortSlice.cost]
  | merge h1 h2 l r step ihl ihr =>
    simp only [toBTPartitionSortInv, BSTMergesortSlice.cost, BTPartitionSortSlice.cost,
      ihl, ihr, step.toBTPartitionInv_cost]
    omega

/-- Lemma `lem: btpartition` (`main.tex:489-492`): for any permutation `π`, there is a 1-to-1
cost-preserving correspondence between BT partition sorts of `π` and BST mergesorts of `π⁻¹`. -/
theorem lem_btpartition {n : ℕ} (π : Equiv.Perm (Fin n)) (c : ℕ) :
    (∃ t, ∃ p : BTPartitionSort π t, p.cost = c) ↔
      (∃ t', ∃ m : BSTMergesort π⁻¹ t', m.cost = c) := by
  constructor
  · rintro ⟨t, p, rfl⟩
    exact ⟨t.map (mapPermInv π), p.toBSTMergesortInv, p.toBSTMergesortInv_cost⟩
  · rintro ⟨t', m, rfl⟩
    exact ⟨t'.map (mapPermInv π⁻¹), inv_inv π ▸ m.toBTPartitionSortInv, by
      rw [BTPartitionSortSlice.cost_cast_perm (inv_inv π), m.toBTPartitionSortInv_cost]⟩

/-- Theorem `thm: offlineps` (`main.tex:483-485, 501-505`): any BT partition sort sorting a
permutation `π` (`n ≥ 2`) with `p.cost` accesses implies `optBSTCost t₀ π ≤ 136 * p.cost`
for any initial ordered BST `t₀` on `Fin n`. -/
theorem thm_offlineps {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    (t₀ : BinaryTree (Fin n)) (ht₀ : Ordered t₀) (ht₀_el : elements t₀ = Finset.univ)
    {t : BinaryTree ℕ} (p : BTPartitionSort π t) :
    optBSTCost t₀ π ≤ 136 * p.cost := by
  let m := p.toBSTMergesortInv
  let A_inv : OfflineArboralSat π⁻¹ := offlineArboralSatOfBSTMergesort (by omega) m
  let A_rot : OfflineArboralSat (π⁻¹)⁻¹ := A_inv.transpose
  let A : OfflineArboralSat π := inv_inv π ▸ A_rot
  have hdem := demaine_bst_of_arboral (by omega) π t₀ ht₀ ht₀_el A
  have hcard_rot : A.points.card = A_inv.points.card := by
    rw [OfflineArboralSat.points_cast (inv_inv π) A_rot]
    exact A_inv.card_transpose
  have hcard : A_inv.points.card ≤ n + 3 * m.cost := (arboralMergesort_correct m).2.2.2
  have hn_le : n ≤ m.cost := by
    have := m.two_mul_pred_le_cost
    omega
  have hm_cost : m.cost = p.cost := p.toBSTMergesortInv_cost
  omega

/-- A tree-based sorting algorithm (`main.tex:222, 228-230`): either a BST mergesort or a
BT partition sort sorting permutation `π`. -/
inductive TreeBasedSort {n : ℕ} (π : Equiv.Perm (Fin n)) : Type _
  | mergesort {t : BinaryTree ℕ} (m : BSTMergesort π t) : TreeBasedSort π
  | partitionSort {t : BinaryTree ℕ} (p : BTPartitionSort π t) : TreeBasedSort π

/-- Number of tree accesses performed by a tree-based sorting algorithm. -/
@[expose] def TreeBasedSort.cost {n : ℕ} {π : Equiv.Perm (Fin n)} : TreeBasedSort π → ℕ
  | .mergesort m => m.cost
  | .partitionSort p => p.cost

/-- Theorem `thm: dualoffline` (`main.tex:228-230, 506`): for any tree-based sorting algorithm
`A` (BST mergesort or BT partition sort) sorting a permutation `π` (`n ≥ 2`), the optimal
offline BST cost satisfies `optBSTCost t₀ π ≤ 136 * A.cost` from any initial BST `t₀`. -/
theorem thm_dualoffline {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    (t₀ : BinaryTree (Fin n)) (ht₀ : Ordered t₀) (ht₀_el : elements t₀ = Finset.univ)
    (A : TreeBasedSort π) :
    optBSTCost t₀ π ≤ 136 * A.cost := by
  cases A with
  | mergesort m => exact thm_offlinealg hn π t₀ ht₀ ht₀_el m
  | partitionSort p => exact thm_offlineps hn π t₀ ht₀ ht₀_el p

end PartitionSort

end Papers.arxiv_2110_11836
