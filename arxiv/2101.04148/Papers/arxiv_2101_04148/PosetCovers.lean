module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl, "Convex
   $(0,1)$-Matrices and Their Epitopes", arXiv:2101.04148 (v1),
   https://arxiv.org/abs/2101.04148. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04148.Defs
public import Papers.arxiv_2101_04148.Polyominoes
public import Papers.arxiv_2101_04148.PosetLattice
import Mathlib.Tactic.FinCases

/-!
# Covering Relations, Four-Directional Essential Sets, and Chain Lengths

Formalization under standard Lean axioms of Section 5 (`\ref{sec:poset}`, `\ref{th:all}`,
`\ref{ex:bigess}`) of Richard A. Brualdi and Geir Dahl, *Convex $(0,1)$-Matrices and Their
Epitopes* (`arXiv:2101.04148v1`).

## Source correspondence & formalization notes

Corresponds to Section 5 of `arXiv:2101.04148v1`. Formalization notes: two connectivity hypotheses
left implicit in the source prose are made explicit here:
* `essentialSet A = ∅ ↔ A 0 0 = 1` holds for polyominoes but not for general disconnected convex
  matrices (`P_{(1,3,2)}`).
* `\ref{th:all}`, single-entry `+1` upward covers, and maximal chains of length `m * n` through
  every element hold for polyominoes (and for general convex matrices in the `+1`-cover
  characterization `covBy_addOne_iff`), whereas the unrestricted statements do not hold in general,
  as witnessed by $O_{1,3}$ (zero-line case) and $P_{(2,4,1,3)}$, $P_{(3,1,4,2)}$ (zero-line-free
  generalized polyominoes), with explicit top-level negated literal theorems provided below.
-/

public section

namespace Papers.arxiv_2101_04148

open Finset
open scoped Matrix

variable {m n : ℕ}

/-! ### 1. Single-entry `1` updates and four-directional essential sets -/

/-- Set the entry of `A` at position `p = (i, j)` to `1`. -/
def setEntryOne (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    Matrix (Fin m) (Fin n) ℕ := setEntry A p 1
lemma setEntryOne_def (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    setEntryOne A p = setEntry A p 1 := by unfold setEntryOne; rfl
@[simp, grind =] lemma setEntryOne_apply (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n)
    (i : Fin m) (j : Fin n) : setEntryOne A p i j = if (i, j) = p then 1 else A i j := by
  rw [setEntryOne_def, setEntry_apply]
lemma isZeroOneValued_setEntryOne {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    (p : Fin m × Fin n) : (setEntryOne A p).IsZeroOneValued :=
  isZeroOneValued_setEntry hA p (Or.inr rfl)
lemma onesCount_setEntryOne_of_eq_zero {A : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n}
    (hp : A p.1 p.2 = 0) : onesCount (setEntryOne A p) = onesCount A + 1 := by
  rw [setEntryOne_def]; exact onesCount_setEntry_one_of_eq_zero hp
private lemma le_setEntryOne {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    (p : Fin m × Fin n) (i : Fin m) (j : Fin n) : A i j ≤ setEntryOne A p i j := by
  rw [setEntryOne_apply]; split_ifs; exacts [entry_le_one hA i j, le_rfl]

private lemma flipCols_setEntryOne (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    flipCols (setEntryOne A p) = setEntryOne (flipCols A) (p.1, p.2.rev) := by
  ext i j; simp [flipCols_apply, Prod.ext_iff, Fin.rev_eq_iff]
private lemma flipRows_setEntryOne (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    flipRows (setEntryOne A p) = setEntryOne (flipRows A) (p.1.rev, p.2) := by
  ext i j; simp [flipRows_apply, Prod.ext_iff, Fin.rev_eq_iff]
private lemma flipBoth_setEntryOne (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    flipBoth (setEntryOne A p) = setEntryOne (flipBoth A) (p.1.rev, p.2.rev) := by
  ext i j; simp [flipBoth_apply, Prod.ext_iff, Fin.rev_eq_iff]

/-- The southwest essential set of `A`. -/
def swEssentialSet (A : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m × Fin n) :=
  (essentialSet (flipCols A)).image fun p ↦ (p.1, p.2.rev)
/-- The northeast essential set of `A`. -/
def neEssentialSet (A : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m × Fin n) :=
  (essentialSet (flipRows A)).image fun p ↦ (p.1.rev, p.2)
/-- The northwest essential set of `A`. -/
def nwEssentialSet (A : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m × Fin n) :=
  (essentialSet (flipBoth A)).image fun p ↦ (p.1.rev, p.2.rev)
/-- The union $\mathcal{E}(A)$ of the four directional essential sets (SE, SW, NE, NW). -/
def fourEssentialSet (A : Matrix (Fin m) (Fin n) ℕ) : Finset (Fin m × Fin n) :=
  essentialSet A ∪ swEssentialSet A ∪ neEssentialSet A ∪ nwEssentialSet A

lemma swEssentialSet_def (A : Matrix (Fin m) (Fin n) ℕ) :
    swEssentialSet A = (essentialSet (flipCols A)).image fun p ↦ (p.1, p.2.rev) := by
  unfold swEssentialSet; rfl
lemma neEssentialSet_def (A : Matrix (Fin m) (Fin n) ℕ) :
    neEssentialSet A = (essentialSet (flipRows A)).image fun p ↦ (p.1.rev, p.2) := by
  unfold neEssentialSet; rfl
lemma nwEssentialSet_def (A : Matrix (Fin m) (Fin n) ℕ) :
    nwEssentialSet A = (essentialSet (flipBoth A)).image fun p ↦ (p.1.rev, p.2.rev) := by
  unfold nwEssentialSet; rfl
lemma fourEssentialSet_def (A : Matrix (Fin m) (Fin n) ℕ) :
    fourEssentialSet A = essentialSet A ∪ swEssentialSet A ∪
      neEssentialSet A ∪ nwEssentialSet A := by unfold fourEssentialSet; rfl

private lemma mem_inv_image_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (f : α → α) (g : β → β) (hf : ∀ x, f (f x) = x)
    (hg : ∀ y, g (g y) = y) {p : α × β} :
    p ∈ S.image (fun q ↦ (f q.1, g q.2)) ↔ (f p.1, g p.2) ∈ S := by
  simp only [mem_image, Prod.ext_iff]
  exact ⟨fun ⟨_, h, h1, h2⟩ ↦ by rwa [← h1, ← h2, hf, hg], fun h ↦ ⟨_, h, hf _, hg _⟩⟩

@[simp, grind =] lemma mem_swEssentialSet_iff {A : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n} :
    p ∈ swEssentialSet A ↔ inEssentialSet (flipCols A) (p.1, p.2.rev) := by
  rw [swEssentialSet_def, mem_inv_image_iff _ (fun x ↦ x) Fin.rev (fun _ ↦ rfl) Fin.rev_rev,
    mem_essentialSet_iff]
@[simp, grind =] lemma mem_neEssentialSet_iff {A : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n} :
    p ∈ neEssentialSet A ↔ inEssentialSet (flipRows A) (p.1.rev, p.2) := by
  rw [neEssentialSet_def, mem_inv_image_iff _ Fin.rev (fun y ↦ y) Fin.rev_rev (fun _ ↦ rfl),
    mem_essentialSet_iff]
@[simp, grind =] lemma mem_nwEssentialSet_iff {A : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n} :
    p ∈ nwEssentialSet A ↔ inEssentialSet (flipBoth A) (p.1.rev, p.2.rev) := by
  rw [nwEssentialSet_def, mem_inv_image_iff _ Fin.rev Fin.rev Fin.rev_rev Fin.rev_rev,
    mem_essentialSet_iff]
lemma mem_fourEssentialSet_iff_mem {A : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n} :
    p ∈ fourEssentialSet A ↔
      p ∈ essentialSet A ∨ p ∈ swEssentialSet A ∨ p ∈ neEssentialSet A ∨ p ∈ nwEssentialSet A := by
  simp only [fourEssentialSet_def, mem_union, or_assoc]
@[simp, grind =] lemma mem_fourEssentialSet_iff {A : Matrix (Fin m) (Fin n) ℕ}
    {p : Fin m × Fin n} :
    p ∈ fourEssentialSet A ↔
      inEssentialSet A p ∨ inEssentialSet (flipCols A) (p.1, p.2.rev) ∨
        inEssentialSet (flipRows A) (p.1.rev, p.2) ∨
        inEssentialSet (flipBoth A) (p.1.rev, p.2.rev) := by
  simp only [mem_fourEssentialSet_iff_mem, mem_essentialSet_iff, mem_swEssentialSet_iff,
    mem_neEssentialSet_iff, mem_nwEssentialSet_iff]

private lemma forall_le_rev_iff {k : ℕ} (P : Fin k → Prop) (x : Fin k) :
    (∀ y ≤ x.rev, P y.rev) ↔ ∀ y ≥ x, P y :=
  ⟨fun h y hy ↦ by simpa using h y.rev (Fin.rev_le_rev.mpr hy),
   fun h y hy ↦ by simpa using h y.rev (Fin.le_rev_iff.mp hy)⟩

lemma inDiagram_flipCols_iff {A : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n} :
    inDiagram (flipCols A) (p.1, p.2.rev) ↔
      (∀ j' ≥ p.2, A p.1 j' ≠ 1) ∧ ∀ i' ≤ p.1, A i' p.2 ≠ 1 := by
  simpa [inDiagram_iff, flipCols_apply] using
    and_congr (forall_le_rev_iff (fun j' ↦ A p.1 j' ≠ 1) p.2) Iff.rfl
lemma inDiagram_flipRows_iff {A : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n} :
    inDiagram (flipRows A) (p.1.rev, p.2) ↔
      (∀ j' ≤ p.2, A p.1 j' ≠ 1) ∧ ∀ i' ≥ p.1, A i' p.2 ≠ 1 := by
  simpa [inDiagram_iff, flipRows_apply] using
    and_congr Iff.rfl (forall_le_rev_iff (fun i' ↦ A i' p.2 ≠ 1) p.1)
lemma inDiagram_flipBoth_iff {A : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n} :
    inDiagram (flipBoth A) (p.1.rev, p.2.rev) ↔
      (∀ j' ≥ p.2, A p.1 j' ≠ 1) ∧ ∀ i' ≥ p.1, A i' p.2 ≠ 1 := by
  simpa [inDiagram_iff, flipBoth_apply] using
    and_congr (forall_le_rev_iff (fun j' ↦ A p.1 j' ≠ 1) p.2)
      (forall_le_rev_iff (fun i' ↦ A i' p.2 ≠ 1) p.1)

lemma eq_zero_of_mem_fourEssentialSet {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    {p : Fin m × Fin n} (hp : p ∈ fourEssentialSet A) : A p.1 p.2 = 0 := by
  rcases mem_fourEssentialSet_iff.mp hp with h | h | h | h <;>
    exact eq_zero_of_ne_one hA (by simpa using ne_one_of_inDiagram h.1)

/-- Every `0`-entry of a convex matrix lies in at least one of the four directional diagrams. -/
theorem exists_inDiagram_of_eq_zero {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    {p : Fin m × Fin n} (hp : A p.1 p.2 = 0) :
    inDiagram A p ∨ inDiagram (flipCols A) (p.1, p.2.rev) ∨
      inDiagram (flipRows A) (p.1.rev, p.2) ∨ inDiagram (flipBoth A) (p.1.rev, p.2.rev) := by
  rw [inDiagram_iff, inDiagram_flipCols_iff, inDiagram_flipRows_iff, inDiagram_flipBoth_iff]
  have hE (hW : ¬ ∀ j' ≤ p.2, A p.1 j' ≠ 1) : ∀ j' ≥ p.2, A p.1 j' ≠ 1 := fun j' hj' h1 ↦ by
    push Not at hW; obtain ⟨j₁, hj₁, h1'⟩ := hW
    have := hA.row_eq_one_of_le_of_le p.1 hj₁ hj' h1' h1; omega
  have hS (hN : ¬ ∀ i' ≤ p.1, A i' p.2 ≠ 1) : ∀ i' ≥ p.1, A i' p.2 ≠ 1 := fun i' hi' h1 ↦ by
    push Not at hN; obtain ⟨i₁, hi₁, h1'⟩ := hN
    have := hA.col_eq_one_of_le_of_le p.2 hi₁ hi' h1' h1; omega
  by_cases hW : ∀ j' ≤ p.2, A p.1 j' ≠ 1 <;> by_cases hN : ∀ i' ≤ p.1, A i' p.2 ≠ 1
  exacts [Or.inl ⟨hW, hN⟩, Or.inr (Or.inr (Or.inl ⟨hW, hS hN⟩)),
    Or.inr (Or.inl ⟨hE hW, hN⟩), Or.inr (Or.inr (Or.inr ⟨hE hW, hS hN⟩))]

private lemma exists_one_in_row {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hno : HasNoZeroLines A) (i : Fin m) : ∃ j : Fin n, A i j = 1 := by
  obtain ⟨j, hj⟩ := card_pos.mp (rowSum_eq_card_filter hzo i ▸ hno.1 i)
  exact ⟨j, (mem_filter.mp hj).2⟩
private lemma exists_one_in_col {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hno : HasNoZeroLines A) (j : Fin n) : ∃ i : Fin m, A i j = 1 := by
  obtain ⟨i, hi⟩ := card_pos.mp (colSum_eq_card_filter hzo j ▸ hno.2 j)
  exact ⟨i, (mem_filter.mp hi).2⟩
private lemma row_not_both {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hno : HasNoZeroLines A) {i : Fin m} {j : Fin n}
    (h1 : ∀ j' ≤ j, A i j' ≠ 1) (h2 : ∀ j' ≥ j, A i j' ≠ 1) : False :=
  let ⟨j', hj'⟩ := exists_one_in_row hzo hno i
  (le_total j' j).elim (fun h ↦ h1 j' h hj') (fun h ↦ h2 j' h hj')
private lemma col_not_both {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hno : HasNoZeroLines A) {i : Fin m} {j : Fin n}
    (h1 : ∀ i' ≤ i, A i' j ≠ 1) (h2 : ∀ i' ≥ i, A i' j ≠ 1) : False :=
  let ⟨i', hi'⟩ := exists_one_in_col hzo hno j
  (le_total i' i).elim (fun h ↦ h1 i' h hi') (fun h ↦ h2 i' h hi')

/-- When `A` is `{0, 1}`-valued with no zero lines, the four directional essential sets are
pairwise disjoint, so `(fourEssentialSet A).card` is the sum of their cardinalities. -/
theorem HasNoZeroLines.card_fourEssentialSet_eq {A : Matrix (Fin m) (Fin n) ℕ}
    (hzo : A.IsZeroOneValued) (hno : HasNoZeroLines A) :
    (fourEssentialSet A).card = (essentialSet A).card + (swEssentialSet A).card +
      (neEssentialSet A).card + (nwEssentialSet A).card := by
  have eSE {p} (h : p ∈ essentialSet A) := (mem_essentialSet_iff.mp h).1
  have eSW {p} (h : p ∈ swEssentialSet A) :=
    inDiagram_flipCols_iff.mp (mem_swEssentialSet_iff.mp h).1
  have eNE {p} (h : p ∈ neEssentialSet A) :=
    inDiagram_flipRows_iff.mp (mem_neEssentialSet_iff.mp h).1
  have eNW {p} (h : p ∈ nwEssentialSet A) :=
    inDiagram_flipBoth_iff.mp (mem_nwEssentialSet_iff.mp h).1
  rw [fourEssentialSet_def,
    card_union_of_disjoint (disjoint_left.mpr fun p h123 h4 ↦ (mem_union.mp h123).elim
      (fun h12 ↦ (mem_union.mp h12).elim (fun h1 ↦ row_not_both hzo hno (eSE h1).1 (eNW h4).1)
        fun h2 ↦ col_not_both hzo hno (eSW h2).2 (eNW h4).2)
      fun h3 ↦ row_not_both hzo hno (eNE h3).1 (eNW h4).1),
    card_union_of_disjoint (disjoint_left.mpr fun p h12 h3 ↦ (mem_union.mp h12).elim
      (fun h1 ↦ col_not_both hzo hno (eSE h1).2 (eNE h3).2)
      fun h2 ↦ row_not_both hzo hno (eNE h3).1 (eSW h2).1),
    card_union_of_disjoint (disjoint_left.mpr fun p h1 h2 ↦
      row_not_both hzo hno (eSE h1).1 (eSW h2).1)]

private lemma fin_zero_rev {k : ℕ} (hk : 0 < k) :
    (⟨0, hk⟩ : Fin k).rev = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := Fin.ext (by simp)

/-- If `essentialSet A = ∅` (with `0 < m, 0 < n`), then the SE-opposite corner `(0, 0)` is `1`. -/
theorem essentialSet_eq_empty_imp_zero_zero_eq_one {A : Matrix (Fin m) (Fin n) ℕ}
    (hemp : essentialSet A = ∅) (hm : 0 < m) (hn : 0 < n) : A ⟨0, hm⟩ ⟨0, hn⟩ = 1 := by
  by_contra hne
  obtain ⟨u, hu, hmax⟩ := exists_max_image (diagram A) (fun p ↦ p.1.1 + p.2.1)
    ⟨(⟨0, hm⟩, ⟨0, hn⟩), mem_diagram_iff.mpr
      ⟨fun _ hj ↦ (Fin.ext (Nat.eq_zero_of_le_zero hj) : _ = ⟨0, hn⟩) ▸ hne,
       fun _ hi ↦ (Fin.ext (Nat.eq_zero_of_le_zero hi) : _ = ⟨0, hm⟩) ▸ hne⟩⟩
  exact absurd (hemp ▸ mem_essentialSet_iff.mpr ⟨mem_diagram_iff.mp hu,
    fun _ h ↦ by have := hmax _ (mem_diagram_iff.mpr h); dsimp at this; omega,
    fun _ h ↦ by have := hmax _ (mem_diagram_iff.mpr h); dsimp at this; omega⟩) (notMem_empty u)

/-- In a polyomino `A` (`0 < m, 0 < n`), `essentialSet A = ∅ ↔ A 0 0 = 1`. -/
theorem polyomino_essentialSet_eq_empty_iff_zero_zero_eq_one {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsPolyomino A) (hm : 0 < m) (hn : 0 < n) :
    essentialSet A = ∅ ↔ A ⟨0, hm⟩ ⟨0, hn⟩ = 1 := by
  rw [polyomino_essentialSet_eq_empty_iff_isSESource hA hm hn]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h00 ↦ ⟨_, polyomino_isSESource_of_zero_zero_eq_one hA hm hn h00⟩⟩
  have hs00 := hs.eq_zero_zero_of_hasNoZeroLines hA.1.isZeroOneValued hA.2.2.1
  exact (Fin.ext hs00.1 : s.1 = ⟨0, hm⟩) ▸ (Fin.ext hs00.2 : s.2 = ⟨0, hn⟩) ▸ hs.1

/-- In a polyomino `A` (`0 < m, 0 < n`), `swEssentialSet A = ∅ ↔ A 0 (n - 1) = 1`. -/
theorem polyomino_swEssentialSet_eq_empty_iff_zero_last_eq_one {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsPolyomino A) (hm : 0 < m) (hn : 0 < n) :
    swEssentialSet A = ∅ ↔ A ⟨0, hm⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1 := by
  simpa [swEssentialSet_def, flipCols_apply, fin_zero_rev hn] using
    polyomino_essentialSet_eq_empty_iff_zero_zero_eq_one
      ((isPolyomino_flipCols_iff A).mpr hA) hm hn

/-- In a polyomino `A` (`0 < m, 0 < n`), `neEssentialSet A = ∅ ↔ A (m - 1) 0 = 1`. -/
theorem polyomino_neEssentialSet_eq_empty_iff_last_zero_eq_one {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsPolyomino A) (hm : 0 < m) (hn : 0 < n) :
    neEssentialSet A = ∅ ↔ A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨0, hn⟩ = 1 := by
  simpa [neEssentialSet_def, flipRows_apply, fin_zero_rev hm] using
    polyomino_essentialSet_eq_empty_iff_zero_zero_eq_one
      ((isPolyomino_flipRows_iff A).mpr hA) hm hn

/-- In a polyomino `A` (`0 < m, 0 < n`), `nwEssentialSet A = ∅ ↔ A (m - 1) (n - 1) = 1`. -/
theorem polyomino_nwEssentialSet_eq_empty_iff_last_last_eq_one {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsPolyomino A) (hm : 0 < m) (hn : 0 < n) :
    nwEssentialSet A = ∅ ↔
      A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1 := by
  simpa [nwEssentialSet_def, flipBoth_apply, fin_zero_rev hm, fin_zero_rev hn] using
    polyomino_essentialSet_eq_empty_iff_zero_zero_eq_one
      ((isPolyomino_flipBoth_iff A).mpr hA) hm hn

/-- Without connectivity, `A 0 0 = 1` does not imply `essentialSet A = ∅` (`P_{(1,3,2)}`). -/
theorem convex_zero_zero_eq_one_not_essentialSet_empty :
    let P : Matrix (Fin 3) (Fin 3) ℕ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
    IsGenPolyomino P ∧ P 0 0 = 1 ∧ essentialSet P ≠ ∅ := by
  intro P; refine ⟨⟨by decide, by decide⟩, rfl, fun h ↦ ?_⟩
  have h11 : (1, 1) ∈ essentialSet P := by decide
  simp [h] at h11

private lemma eq_allOnes_of_fourCorners {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    (hm : 0 < m) (hn : 0 < n) (h00 : A ⟨0, hm⟩ ⟨0, hn⟩ = 1)
    (h0n : A ⟨0, hm⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1)
    (hm0 : A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨0, hn⟩ = 1)
    (hmn : A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1) :
    A = allOnes m n := Matrix.ext fun i j ↦ by
  have hr0 := hA.row_eq_one_of_le_of_le ⟨0, hm⟩ (Fin.le_def.mpr (Nat.zero_le _))
    (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.2)) h00 h0n
  have hrm := hA.row_eq_one_of_le_of_le _ (Fin.le_def.mpr (Nat.zero_le _))
    (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.2)) hm0 hmn
  rw [allOnes_apply]; exact hA.col_eq_one_of_le_of_le j
    (Fin.le_def.mpr (Nat.zero_le _)) (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2)) hr0 hrm

/-- For `0 < m, 0 < n` and convex `A`, `fourEssentialSet A = ∅` iff all four corners are `1`. -/
theorem fourEssentialSet_eq_empty_iff_corners {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsConvex A) (hm : 0 < m) (hn : 0 < n) :
    fourEssentialSet A = ∅ ↔
      A ⟨0, hm⟩ ⟨0, hn⟩ = 1 ∧ A ⟨0, hm⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1 ∧
      A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨0, hn⟩ = 1 ∧
      A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1 := by
  refine ⟨fun hemp ↦ ?_, fun ⟨h00, h0n, hm0, hmn⟩ ↦ eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_⟩
  · simp only [fourEssentialSet_def, union_eq_empty, swEssentialSet_def, neEssentialSet_def,
      nwEssentialSet_def, image_eq_empty] at hemp
    have f := @essentialSet_eq_empty_imp_zero_zero_eq_one m n
    exact ⟨f hemp.1.1.1 hm hn,
      by simpa [flipCols_apply, fin_zero_rev hn] using f hemp.1.1.2 hm hn,
      by simpa [flipRows_apply, fin_zero_rev hm] using f hemp.1.2 hm hn,
      by simpa [flipBoth_apply, fin_zero_rev hm, fin_zero_rev hn] using f hemp.2 hm hn⟩
  · have h0 := eq_zero_of_mem_fourEssentialSet hA.isZeroOneValued hp
    rw [eq_allOnes_of_fourCorners hA hm hn h00 h0n hm0 hmn, allOnes_apply] at h0; omega

/-- For any convex matrix `A` (for all `m, n`), `fourEssentialSet A = ∅ ↔ A = allOnes m n`. -/
theorem fourEssentialSet_eq_empty_iff_eq_allOnes {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsConvex A) : fourEssentialSet A = ∅ ↔ A = allOnes m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ ↦ Matrix.ext fun i ↦ i.elim0,
      fun _ ↦ eq_empty_iff_forall_notMem.mpr fun p _ ↦ p.1.elim0⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ ↦ Matrix.ext fun _ j ↦ j.elim0,
      fun _ ↦ eq_empty_iff_forall_notMem.mpr fun p _ ↦ p.2.elim0⟩
  rw [fourEssentialSet_eq_empty_iff_corners hA hm hn]
  exact ⟨fun ⟨a, b, c, d⟩ ↦ eq_allOnes_of_fourCorners hA hm hn a b c d, fun h ↦ by simp [h]⟩

/-- In `ConvexMatrix m n`, `fourEssentialSet C.val = ∅ ↔ C = ⊤`. -/
theorem fourEssentialSet_eq_empty_iff_eq_top (C : ConvexMatrix m n) :
    fourEssentialSet C.val = ∅ ↔ C = ⊤ := by
  rw [fourEssentialSet_eq_empty_iff_eq_allOnes C.isConvex, ConvexMatrix.ext_iff,
    ConvexMatrix.top_val]

/-! ### 2. General `+1`-cover characterization (`covBy_addOne_iff`) -/

private lemma setEntryOne_transpose (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    (setEntryOne A p)ᵀ = setEntryOne Aᵀ (p.2, p.1) := by ext j i; simp [Prod.ext_iff, and_comm]

private lemma isRowConvex_setEntryOne_iff {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsRowConvex A)
    {p : Fin m × Fin n} (hp : A p.1 p.2 = 0) :
    IsRowConvex (setEntryOne A p) ↔
      rowSupport A p.1 = ∅ ∨
        (0 < p.2.1 ∧ A p.1 ⟨p.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2.2⟩ = 1) ∨
        (∃ h : p.2.1 + 1 < n, A p.1 ⟨p.2.1 + 1, h⟩ = 1) := by
  constructor
  · intro hB; by_cases hrow : rowSupport A p.1 = ∅; · exact Or.inl hrow
    right; obtain ⟨j', hj'⟩ := nonempty_iff_ne_empty.mpr hrow; rw [mem_rowSupport] at hj'
    rcases lt_or_gt_of_ne (fun h ↦ by rw [h] at hj'; omega : j' ≠ p.2) with hlt | hgt
    · let q : Fin n := ⟨p.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2.2⟩
      have hj'1 : setEntryOne A p p.1 j' = 1 := by
        simp [Prod.ext_iff, hlt.ne, hj']
      have h1 := hB.eq_one_of_le_of_le p.1 (j₁ := j') (j₂ := q) (j₃ := p.2)
        (Fin.le_def.mpr (Nat.le_sub_one_of_lt hlt)) (Fin.le_def.mpr (Nat.sub_le _ _))
        hj'1 (by simp)
      have hq : q ≠ p.2 := Fin.ne_of_val_ne (by dsimp [q]; omega)
      exact Or.inl ⟨by omega, by simpa [Prod.ext_iff, hq] using h1⟩
    · have hjlt : p.2.1 + 1 < n := Nat.lt_of_le_of_lt hgt j'.2; let q : Fin n := ⟨p.2.1 + 1, hjlt⟩
      have hj'1 : setEntryOne A p p.1 j' = 1 := by
        simp [Prod.ext_iff, hgt.ne', hj']
      have h1 := hB.eq_one_of_le_of_le p.1 (j₁ := p.2) (j₂ := q) (j₃ := j')
        (Fin.le_def.mpr (Nat.le_succ _)) (Fin.le_def.mpr hgt) (by simp) hj'1
      have hq : q ≠ p.2 := Fin.ne_of_val_ne (by dsimp [q]; omega)
      exact Or.inr ⟨hjlt, by simpa [Prod.ext_iff, hq] using h1⟩
  · intro hrow
    refine isRowConvex_mk (isZeroOneValued_setEntryOne hA.isZeroOneValued p)
      fun i j₁ j₂ j₃ h12 h23 h1 h3 ↦ ?_
    by_cases hi : i = p.1
    swap; · simp only [setEntryOne_apply, Prod.ext_iff, hi, false_and, ↓reduceIte] at h1 h3 ⊢
            exact hA.eq_one_of_le_of_le i h12 h23 h1 h3
    subst hi; by_cases hj2 : j₂ = p.2; · simp [hj2]
    have hmem {j} (hj : setEntryOne A p p.1 j = 1) : j = p.2 ∨ A p.1 j = 1 := by
      simp only [setEntryOne_apply, Prod.ext_iff, true_and] at hj
      by_cases h : j = p.2 <;> simp_all
    rw [setEntryOne_apply, ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h).2 hj2]
    rcases hmem h1 with rfl | ha1 <;> rcases hmem h3 with rfl | ha3
    · exact absurd (le_antisymm h23 h12) hj2
    · rcases hrow with h0 | ⟨_, hl⟩ | ⟨hr_lt, hr⟩
      · exact absurd (mem_rowSupport.mpr ha3) (by simp [h0])
      · have := hA.eq_one_of_le_of_le p.1 (Fin.le_def.mpr (Nat.sub_le _ _))
          (h12.trans h23) hl ha3; omega
      · exact hA.eq_one_of_le_of_le p.1 (j₁ := ⟨p.2.1 + 1, hr_lt⟩)
          (Fin.le_def.mpr (Fin.lt_def.mp (lt_of_le_of_ne h12 (Ne.symm hj2)))) h23 hr ha3
    · rcases hrow with h0 | ⟨_, hl⟩ | ⟨hr_lt, hr⟩
      · exact absurd (mem_rowSupport.mpr ha1) (by simp [h0])
      · exact hA.eq_one_of_le_of_le p.1 h12
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt (lt_of_le_of_ne h23 (Fin.val_ne_of_ne hj2)))) ha1 hl
      · have := hA.eq_one_of_le_of_le p.1 (h12.trans h23)
          (Fin.le_def.mpr (Nat.le_succ _)) ha1 hr; omega
    · exact hA.eq_one_of_le_of_le p.1 h12 h23 ha1 ha3

/-- Flipping a `0`-entry `p` of a convex matrix `A` to `1` preserves convexity iff `p` is
adjacent to the existing `1`-intervals in both its row and its column (or the line is zero). -/
theorem isConvex_setEntryOne_iff {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    {p : Fin m × Fin n} (hp : A p.1 p.2 = 0) :
    IsConvex (setEntryOne A p) ↔
      (rowSupport A p.1 = ∅ ∨
        (0 < p.2.1 ∧ A p.1 ⟨p.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2.2⟩ = 1) ∨
        (∃ h : p.2.1 + 1 < n, A p.1 ⟨p.2.1 + 1, h⟩ = 1)) ∧
      (colSupport A p.2 = ∅ ∨
        (0 < p.1.1 ∧ A ⟨p.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.2⟩ p.2 = 1) ∨
        (∃ h : p.1.1 + 1 < m, A ⟨p.1.1 + 1, h⟩ p.2 = 1)) := by
  have hcol : colSupport A p.2 = rowSupport Aᵀ p.2 := by
    ext i; simp [mem_colSupport, mem_rowSupport]
  rw [isConvex_iff, isRowConvex_setEntryOne_iff hA.1 hp, ← isRowConvex_transpose_iff,
    setEntryOne_transpose, isRowConvex_setEntryOne_iff ((isRowConvex_transpose_iff A).mpr hA.2)
      (by simpa using hp), hcol]
  rfl

/-- General `+1`-cover characterization in `ConvexMatrix m n`: `C ⋖ C'` with
`onesCount C'.val = onesCount C.val + 1` iff `C'` flips one `0`-entry of `C` to `1` adjacent to
the existing `1`-intervals in its row and column. -/
theorem covBy_addOne_iff (C C' : ConvexMatrix m n) :
    C ⋖ C' ∧ onesCount C'.val = onesCount C.val + 1 ↔
      ∃ p : Fin m × Fin n, C.val p.1 p.2 = 0 ∧ C'.val = setEntryOne C.val p ∧
        (rowSupport C.val p.1 = ∅ ∨
          (0 < p.2.1 ∧ C.val p.1 ⟨p.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2.2⟩ = 1) ∨
          (∃ h : p.2.1 + 1 < n, C.val p.1 ⟨p.2.1 + 1, h⟩ = 1)) ∧
        (colSupport C.val p.2 = ∅ ∨
          (0 < p.1.1 ∧ C.val ⟨p.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.2⟩ p.2 = 1) ∨
          (∃ h : p.1.1 + 1 < m, C.val ⟨p.1.1 + 1, h⟩ p.2 = 1)) := by
  constructor
  · rintro ⟨hcov, hcard⟩
    obtain ⟨_, i, j, h0, h1⟩ := (ConvexMatrix.lt_iff_exists C C').mp hcov.lt
    have hle : ∀ r c, setEntryOne C.val (i, j) r c ≤ C'.val r c := fun r c ↦ by
      simp only [setEntryOne_apply]; split_ifs with hrc
      exacts [(Prod.mk.inj hrc).1 ▸ (Prod.mk.inj hrc).2 ▸ h1.ge, hcov.le r c]
    have heq : C'.val = setEntryOne C.val (i, j) := by_contra fun hne ↦ by
      have hlt := onesCount_lt_of_isZeroOneValued C'.isConvex.isZeroOneValued hle (Ne.symm hne)
      rw [onesCount_setEntryOne_of_eq_zero h0, hcard] at hlt; omega
    exact ⟨(i, j), h0, heq, (isConvex_setEntryOne_iff C.isConvex h0).mp (heq ▸ C'.isConvex)⟩
  · rintro ⟨p, hp0, heq, _⟩
    have hcard : onesCount C'.val = onesCount C.val + 1 := by
      rw [heq, onesCount_setEntryOne_of_eq_zero hp0]
    exact ⟨covBy_of_onesCount_eq_succ
      (fun i j ↦ heq ▸ le_setEntryOne C.isConvex.isZeroOneValued p i j) hcard, hcard⟩

/-! ### 3. Theorem `\ref{th:all}` under the polyomino hypothesis -/

private lemma hasNoZeroLines_of_le {A B : Matrix (Fin m) (Fin n) ℕ}
    (hle : ∀ i j, A i j ≤ B i j) (hA : HasNoZeroLines A) : HasNoZeroLines B :=
  ⟨fun i ↦ lt_of_lt_of_le (hA.1 i) (sum_le_sum fun j _ ↦ hle i j),
   fun j ↦ lt_of_lt_of_le (hA.2 j) (sum_le_sum fun i _ ↦ hle i j)⟩
private lemma rookAdj_symm_path {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : Relation.ReflTransGen (rookAdj A) p q) : Relation.ReflTransGen (rookAdj A) q p :=
  h.rec Relation.ReflTransGen.refl fun _ hs ih ↦ Relation.ReflTransGen.head (rookAdj_symm hs) ih

private lemma isPolyomino_setEntryOne_of_mem_essentialSet {A : Matrix (Fin m) (Fin n) ℕ}
    (hP : IsPolyomino A) {p : Fin m × Fin n} (hp : p ∈ essentialSet A) :
    A p.1 p.2 = 0 ∧ IsPolyomino (setEntryOne A p) := by
  have hess := mem_essentialSet_iff.mp hp
  have hp0 : A p.1 p.2 = 0 := eq_zero_of_inDiagram hP.1.isZeroOneValued hess.1
  have hrow1 : ∃ h : p.2.1 + 1 < n, A p.1 ⟨p.2.1 + 1, h⟩ = 1 :=
    let ⟨j', hj'⟩ := exists_one_in_row hP.1.isZeroOneValued hP.2.2.1 p.1
    have hj : p.2.1 + 1 < n := Nat.lt_of_le_of_lt (not_le.mp fun hle ↦ hess.1.1 j' hle hj') j'.2
    ⟨hj, polyomino_eq_one_right_of_inDiagram hP hess.1 hj (hess.2.2 hj)⟩
  have hcol1 : ∃ h : p.1.1 + 1 < m, A ⟨p.1.1 + 1, h⟩ p.2 = 1 :=
    let ⟨i', hi'⟩ := exists_one_in_col hP.1.isZeroOneValued hP.2.2.1 p.2
    have hi : p.1.1 + 1 < m := Nat.lt_of_le_of_lt (not_le.mp fun hle ↦ hess.1.2 i' hle hi') i'.2
    ⟨hi, polyomino_eq_one_below_of_inDiagram hP hess.1 hi (hess.2.1 hi)⟩
  have hconv := (isConvex_setEntryOne_iff hP.1 hp0).mpr
    ⟨Or.inr (Or.inr hrow1), Or.inr (Or.inr hcol1)⟩
  obtain ⟨hj, hq1⟩ := hrow1; let q : Fin m × Fin n := (p.1, ⟨p.2.1 + 1, hj⟩)
  have hqp : q ≠ p := mt (congrArg fun x : Fin m × Fin n ↦ x.2.1) (by dsimp [q]; omega)
  have hadj : rookAdj (setEntryOne A p) p q :=
    ⟨by simp, by simpa [hqp] using hq1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  have htoq : ∀ x : Fin m × Fin n, setEntryOne A p x.1 x.2 = 1 →
      Relation.ReflTransGen (rookAdj (setEntryOne A p)) x q := fun x hx ↦ by
    by_cases hxp : x = p
    · subst hxp; exact Relation.ReflTransGen.single hadj
    · exact (hP.2.2.2 x q (by simpa [hxp] using hx) hq1).rec Relation.ReflTransGen.refl
        fun _ hs ih ↦ ih.tail ⟨by simp [hs.1], by simp [hs.2.1], hs.2.2⟩
  exact ⟨hp0, hconv, hconv.isZeroOneValued,
    hasNoZeroLines_of_le (le_setEntryOne hP.1.isZeroOneValued p) hP.2.2.1,
    fun x y hx hy ↦ (htoq x hx).trans (rookAdj_symm_path (htoq y hy))⟩

/-- Flipping any `p ∈ fourEssentialSet A` of a polyomino `A` to `1` yields a polyomino. -/
theorem isPolyomino_setEntryOne_of_mem_fourEssentialSet {A : Matrix (Fin m) (Fin n) ℕ}
    (hP : IsPolyomino A) {p : Fin m × Fin n} (hp : p ∈ fourEssentialSet A) :
    A p.1 p.2 = 0 ∧ IsPolyomino (setEntryOne A p) := by
  rcases mem_fourEssentialSet_iff_mem.mp hp with h | h | h | h
  · exact isPolyomino_setEntryOne_of_mem_essentialSet hP h
  · obtain ⟨h0, hP'⟩ := isPolyomino_setEntryOne_of_mem_essentialSet
      ((isPolyomino_flipCols_iff A).mpr hP) (mem_essentialSet_iff.mpr (mem_swEssentialSet_iff.mp h))
    exact ⟨by simpa using h0, (isPolyomino_flipCols_iff _).mp (flipCols_setEntryOne A p ▸ hP')⟩
  · obtain ⟨h0, hP'⟩ := isPolyomino_setEntryOne_of_mem_essentialSet
      ((isPolyomino_flipRows_iff A).mpr hP) (mem_essentialSet_iff.mpr (mem_neEssentialSet_iff.mp h))
    exact ⟨by simpa using h0, (isPolyomino_flipRows_iff _).mp (flipRows_setEntryOne A p ▸ hP')⟩
  · obtain ⟨h0, hP'⟩ := isPolyomino_setEntryOne_of_mem_essentialSet
      ((isPolyomino_flipBoth_iff A).mpr hP) (mem_essentialSet_iff.mpr (mem_nwEssentialSet_iff.mp h))
    exact ⟨by simpa using h0, (isPolyomino_flipBoth_iff _).mp (flipBoth_setEntryOne A p ▸ hP')⟩

private lemma exists_mem_essentialSet_of_le_of_inDiagram {A B : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsGenPolyomino A) (hB : IsConvex B) (hle : ∀ r c, A r c ≤ B r c) {q₀ : Fin m × Fin n}
    (hq0 : inDiagram A q₀) (hq0' : B q₀.1 q₀.2 = 1) :
    ∃ p ∈ essentialSet A, B p.1 p.2 = 1 := by
  obtain ⟨p, hpS, hmax⟩ := ((diagram A).filter fun q ↦ B q.1 q.2 = 1).exists_max_image
    (fun q ↦ q.1.1 + q.2.1) ⟨q₀, mem_filter.mpr ⟨mem_diagram_iff.mpr hq0, hq0'⟩⟩
  rw [mem_filter, mem_diagram_iff] at hpS
  have eq1 {r c} (h1 : A r c = 1) : B r c = 1 := by
    have := h1 ▸ hle r c; have := entry_le_one hB.isZeroOneValued r c; omega
  refine ⟨p, mem_essentialSet_iff.mpr ⟨hpS.1, fun hi hd ↦ ?_, fun hj hd ↦ ?_⟩, hpS.2⟩
  · obtain ⟨i₂, hi₂⟩ := exists_one_in_col hA.1.isZeroOneValued hA.2 p.2
    have hlt : ⟨p.1.1 + 1, hi⟩ < i₂ := not_le.mp fun h' ↦ hd.2 i₂ h' hi₂
    have := hmax _ (mem_filter.mpr ⟨mem_diagram_iff.mpr hd, hB.col_eq_one_of_le_of_le p.2
      (Fin.le_def.mpr (Nat.le_succ _)) hlt.le hpS.2 (eq1 hi₂)⟩); dsimp at this; omega
  · obtain ⟨j₂, hj₂⟩ := exists_one_in_row hA.1.isZeroOneValued hA.2 p.1
    have hlt : ⟨p.2.1 + 1, hj⟩ < j₂ := not_le.mp fun h' ↦ hd.1 j₂ h' hj₂
    have := hmax _ (mem_filter.mpr ⟨mem_diagram_iff.mpr hd, hB.row_eq_one_of_le_of_le p.1
      (Fin.le_def.mpr (Nat.le_succ _)) hlt.le hpS.2 (eq1 hj₂)⟩); dsimp at this; omega

/-- If `C < C'` and `C` is a generalized polyomino, then `C'` has a `1` in
`fourEssentialSet C.val`. -/
theorem genPolyomino_exists_mem_fourEssentialSet_of_lt {C C' : ConvexMatrix m n}
    (hG : IsGenPolyomino C.val) (hlt : C < C') :
    ∃ p ∈ fourEssentialSet C.val, C'.val p.1 p.2 = 1 := by
  obtain ⟨_, i, j, h0, h1⟩ := (ConvexMatrix.lt_iff_exists C C').mp hlt
  rcases exists_inDiagram_of_eq_zero C.isConvex (p := (i, j)) h0 with h | h | h | h
  · obtain ⟨p, hp, hp1⟩ := exists_mem_essentialSet_of_le_of_inDiagram hG C'.isConvex hlt.le h h1
    exact ⟨p, mem_fourEssentialSet_iff_mem.mpr (Or.inl hp), hp1⟩
  · obtain ⟨p, hp, hp1⟩ := exists_mem_essentialSet_of_le_of_inDiagram
      ((isGenPolyomino_flipCols_iff _).mpr hG) ((isConvex_flipCols_iff _).mpr C'.isConvex)
      (fun r c ↦ hlt.le r c.rev) h (by simpa using h1)
    exact ⟨(p.1, p.2.rev), by simp [mem_essentialSet_iff.mp hp], by simpa using hp1⟩
  · obtain ⟨p, hp, hp1⟩ := exists_mem_essentialSet_of_le_of_inDiagram
      ((isGenPolyomino_flipRows_iff _).mpr hG) ((isConvex_flipRows_iff _).mpr C'.isConvex)
      (fun r c ↦ hlt.le r.rev c) h (by simpa using h1)
    exact ⟨(p.1.rev, p.2), by simp [mem_essentialSet_iff.mp hp], by simpa using hp1⟩
  · obtain ⟨p, hp, hp1⟩ := exists_mem_essentialSet_of_le_of_inDiagram
      ((isGenPolyomino_flipBoth_iff _).mpr hG) ((isConvex_flipBoth_iff _).mpr C'.isConvex)
      (fun r c ↦ hlt.le r.rev c.rev) h (by simpa using h1)
    exact ⟨(p.1.rev, p.2.rev), by simp [mem_essentialSet_iff.mp hp], by simpa using hp1⟩

/-- **Theorem `\ref{th:all}` (for polyominoes):** if `IsPolyomino C.val`, then
`C ⋖ C'` in `ConvexMatrix m n` iff `C'` flips one entry in `fourEssentialSet C.val` to `1`. -/
theorem polyomino_covBy_iff_mem_fourEssentialSet {C : ConvexMatrix m n} (hP : IsPolyomino C.val)
    (C' : ConvexMatrix m n) :
    C ⋖ C' ↔ ∃ p ∈ fourEssentialSet C.val, C'.val = setEntryOne C.val p := by
  constructor
  · intro hcov
    obtain ⟨p, hp, hp1⟩ := genPolyomino_exists_mem_fourEssentialSet_of_lt hP.isGenPolyomino hcov.lt
    obtain ⟨hp0, hP'⟩ := isPolyomino_setEntryOne_of_mem_fourEssentialSet hP hp
    let M : ConvexMatrix m n := ⟨setEntryOne C.val p, hP'.1⟩
    have hCM : C < M := (ConvexMatrix.lt_iff_exists C M).mpr
      ⟨le_setEntryOne C.isConvex.isZeroOneValued p, p.1, p.2, hp0, by simp [M]⟩
    have hMC' : M ≤ C' := fun i j ↦ by
      simp only [M, setEntryOne_apply]; split_ifs with hij
      exacts [(Prod.mk.inj hij).1 ▸ (Prod.mk.inj hij).2 ▸ hp1.ge, hcov.le i j]
    exact (eq_or_lt_of_le hMC').elim (fun h ↦ ⟨p, hp, congrArg ConvexMatrix.val h.symm⟩)
      fun h ↦ absurd h (hcov.2 hCM)
  · rintro ⟨p, hp, heq⟩
    exact covBy_of_onesCount_eq_succ
      (fun i j ↦ heq ▸ le_setEntryOne C.isConvex.isZeroOneValued p i j)
      (by rw [heq, onesCount_setEntryOne_of_eq_zero
        (eq_zero_of_mem_fourEssentialSet C.isConvex.isZeroOneValued hp)])

/-- **Theorem `\ref{th:all}` (cover count for polyominoes):** for any polyomino `C`, the number of
convex matrices covering `C` in `ConvexMatrix m n` equals `(fourEssentialSet C.val).card`. -/
theorem polyomino_card_covers_eq {C : ConvexMatrix m n} (hP : IsPolyomino C.val) :
    (univ.filter fun C' : ConvexMatrix m n ↦ C ⋖ C').card = (fourEssentialSet C.val).card := by
  symm; refine card_bij (fun p hp ↦ ⟨setEntryOne C.val p,
      (isPolyomino_setEntryOne_of_mem_fourEssentialSet hP hp).2.1⟩)
    (fun p hp ↦ mem_filter.mpr ⟨mem_univ _,
      (polyomino_covBy_iff_mem_fourEssentialSet hP _).mpr ⟨p, hp, rfl⟩⟩)
    (fun p₁ _ p₂ hp₂ heq ↦ ?_) (fun C' hC' ↦ ?_)
  · have hp20 := eq_zero_of_mem_fourEssentialSet C.isConvex.isZeroOneValued hp₂
    have hval := congrArg (fun M : ConvexMatrix m n ↦ M.val p₂.1 p₂.2) heq
    simp only [setEntryOne_apply, ↓reduceIte] at hval
    split_ifs at hval with h12 <;> [exact h12.symm; omega]
  · obtain ⟨p, hp, heq⟩ :=
      (polyomino_covBy_iff_mem_fourEssentialSet hP C').mp (mem_filter.mp hC').2
    exact ⟨p, hp, ConvexMatrix.ext heq.symm⟩

/-! ### 4. Example `\ref{ex:bigess}` -/

/-- The `6 × 6` convex matrix `C` from Example `\ref{ex:bigess}`. -/
def exBigEssC : ConvexMatrix 6 6 :=
  ⟨Matrix.of ![![0, 0, 0, 1, 1, 1], ![0, 0, 1, 1, 1, 0], ![0, 0, 1, 1, 0, 0],
    ![0, 1, 1, 1, 0, 0], ![1, 1, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0]], by decide⟩
lemma exBigEssC_val : exBigEssC.val = Matrix.of ![![0, 0, 0, 1, 1, 1], ![0, 0, 1, 1, 1, 0],
    ![0, 0, 1, 1, 0, 0], ![0, 1, 1, 1, 0, 0], ![1, 1, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0]] := by unfold exBigEssC; rfl

private lemma exBigEssC_isSWSource : IsSWSource exBigEssC.val (0, 5) := by
  rw [isSWSource_def]; refine ⟨by decide, fun p hp ↦ ?_⟩
  have hstep : ∀ i j : Fin 6, flipCols exBigEssC.val i j = 1 → (i = 0 ∧ j = 0) ∨
      (0 < i.1 ∧ flipCols exBigEssC.val ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ j = 1) ∨
      (0 < j.1 ∧ flipCols exBigEssC.val i ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ = 1) :=
    by intro i j; fin_cases i <;> fin_cases j <;> decide
  suffices ∀ k (q : Fin 6 × Fin 6), q.1.1 + q.2.1 = k → flipCols exBigEssC.val q.1 q.2 = 1 →
      Relation.ReflTransGen (seStep (flipCols exBigEssC.val)) (0, 0) q from this _ p rfl hp
  intro k; induction k with
  | zero => intro q hk _; exact (Prod.ext (Fin.ext (by dsimp; omega))
      (Fin.ext (by dsimp; omega)) : q = (0, 0)) ▸ Relation.ReflTransGen.refl
  | succ k ih =>
    intro q hk hq; rcases hstep q.1 q.2 hq with ⟨h0, h1⟩ | ⟨hi, hB'⟩ | ⟨hj, hB'⟩
    · simp [h0, h1] at hk
    · exact (ih (⟨q.1.1 - 1, by omega⟩, q.2) (by dsimp; omega) hB').tail
        ⟨hB', hq, Or.inr ⟨rfl, by dsimp; omega⟩⟩
    · exact (ih (q.1, ⟨q.2.1 - 1, by omega⟩) (by dsimp; omega) hB').tail
        ⟨hB', hq, Or.inl ⟨rfl, by dsimp; omega⟩⟩

/-- `exBigEssC` is a polyomino. -/
theorem exBigEssC_isPolyomino : IsPolyomino exBigEssC.val :=
  ⟨exBigEssC.isConvex,
    exBigEssC_isSWSource.isRookConnected exBigEssC.isConvex.isZeroOneValued (by decide)⟩
theorem exBigEssC_essentialSet :
    essentialSet exBigEssC.val = {(0, 2), (2, 1), (3, 0)} := by decide
theorem exBigEssC_swEssentialSet : swEssentialSet exBigEssC.val = ∅ := by decide
theorem exBigEssC_neEssentialSet : neEssentialSet exBigEssC.val = {(5, 1)} := by decide
theorem exBigEssC_nwEssentialSet :
    nwEssentialSet exBigEssC.val = {(1, 5), (2, 4), (4, 3)} := by decide
theorem exBigEssC_fourEssentialSet_card : (fourEssentialSet exBigEssC.val).card = 7 := by decide

/-- In `\ref{ex:bigess}`, the positions `p` where a `1` can be inserted
(`exBigEssC.val p.1 p.2 = 0`) while preserving convexity are precisely those in
`fourEssentialSet exBigEssC.val`. -/
theorem exBigEssC_isConvex_setEntryOne_iff (p : Fin 6 × Fin 6) :
    exBigEssC.val p.1 p.2 = 0 ∧ IsConvex (setEntryOne exBigEssC.val p) ↔
      p ∈ fourEssentialSet exBigEssC.val := by
  rcases p with ⟨i, j⟩
  constructor
  · rintro ⟨hp0, hconv⟩
    rw [isConvex_setEntryOne_iff exBigEssC.isConvex hp0] at hconv
    fin_cases i <;> fin_cases j <;> revert hp0 hconv <;> decide
  · intro hp
    have hp0 : exBigEssC.val i j = 0 :=
      eq_zero_of_mem_fourEssentialSet exBigEssC.isConvex.isZeroOneValued hp
    refine ⟨hp0, (isConvex_setEntryOne_iff exBigEssC.isConvex hp0).mpr ?_⟩
    fin_cases i <;> fin_cases j <;> revert hp <;> decide

/-- In `\ref{ex:bigess}`, the covers of `exBigEssC` are exactly the `7` matrices obtained by
flipping one entry in `fourEssentialSet exBigEssC.val` to `1`. -/
theorem exBigEssC_covBy_iff (C' : ConvexMatrix 6 6) :
    exBigEssC ⋖ C' ↔ ∃ p ∈ fourEssentialSet exBigEssC.val, C'.val = setEntryOne exBigEssC.val p :=
  polyomino_covBy_iff_mem_fourEssentialSet exBigEssC_isPolyomino C'
theorem exBigEssC_card_covers :
    (univ.filter fun C' : ConvexMatrix 6 6 ↦ exBigEssC ⋖ C').card = 7 := by
  rw [polyomino_card_covers_eq exBigEssC_isPolyomino, exBigEssC_fourEssentialSet_card]

/-! ### 5. Upward chains to `⊤` and maximal chain length `m * n` -/

private lemma eq_top_of_onesCount_eq {C : ConvexMatrix m n} (h : onesCount C.val = m * n) : C = ⊤ :=
  by_contra fun hne ↦ by
    have hlt := onesCount_lt_of_lt (lt_of_le_of_ne (le_top : C ≤ ⊤) hne)
    rw [ConvexMatrix.top_val, onesCount_allOnes] at hlt; omega

/-- Any polyomino `C ≠ ⊤` has an upward polyomino cover `C ⋖ C'` with `onesCount` + `1`. -/
theorem polyomino_exists_covBy_upward {C : ConvexMatrix m n} (hP : IsPolyomino C.val)
    (hne : C ≠ ⊤) :
    ∃ C' : ConvexMatrix m n,
      IsPolyomino C'.val ∧ C ⋖ C' ∧ onesCount C'.val = onesCount C.val + 1 := by
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr ((fourEssentialSet_eq_empty_iff_eq_top C).not.mpr hne)
  obtain ⟨hp0, hP'⟩ := isPolyomino_setEntryOne_of_mem_fourEssentialSet hP hp
  exact ⟨⟨setEntryOne C.val p, hP'.1⟩, hP',
    (polyomino_covBy_iff_mem_fourEssentialSet hP _).mpr ⟨p, hp, rfl⟩,
    onesCount_setEntryOne_of_eq_zero hp0⟩

/-- Every polyomino `C` has an ascending `CovBy`-chain to `⊤` of length
`m * n - onesCount C.val`. -/
theorem polyomino_exists_covBy_chain_to_top {C : ConvexMatrix m n} (hP : IsPolyomino C.val) :
    ∃ f : ℕ → ConvexMatrix m n, f 0 = C ∧ f (m * n - onesCount C.val) = ⊤ ∧
      ∀ k < m * n - onesCount C.val, f k ⋖ f (k + 1) := by
  obtain ⟨d, hd⟩ : ∃ d, m * n - onesCount C.val = d := ⟨_, rfl⟩
  rw [hd]; induction d generalizing C with
  | zero =>
    have hcard : onesCount C.val = m * n := by have := onesCount_le C.val; omega
    exact ⟨fun _ ↦ ⊤, (eq_top_of_onesCount_eq hcard).symm, rfl, fun _ hk ↦ by simp at hk⟩
  | succ d ih =>
    have hne : C ≠ ⊤ := fun h ↦ by
      rw [h, ConvexMatrix.top_val, onesCount_allOnes, Nat.sub_self] at hd; simp at hd
    obtain ⟨C', hP', hcov, hcard⟩ := polyomino_exists_covBy_upward hP hne
    obtain ⟨g, hg0, hgd, hstep⟩ := ih hP' (by omega)
    exact ⟨fun | 0 => C | j + 1 => g j, rfl, hgd,
      fun | 0, _ => by simpa [hg0] using hcov | j + 1, hj => hstep j (by omega)⟩

/-- Every polyomino `C` belongs to a maximal `CovBy`-chain from `⊥` to `⊤` of length `m * n`. -/
theorem polyomino_mem_maximal_covBy_chain {C : ConvexMatrix m n} (hP : IsPolyomino C.val) :
    ∃ f : ℕ → ConvexMatrix m n, f 0 = ⊥ ∧ f (onesCount C.val) = C ∧ f (m * n) = ⊤ ∧
      ∀ k < m * n, f k ⋖ f (k + 1) := by
  obtain ⟨g, hg0, hgc, hgstep⟩ := exists_covBy_chain_from_bot C
  obtain ⟨h, hh0, hht, hhstep⟩ := polyomino_exists_covBy_chain_to_top hP
  let f : ℕ → ConvexMatrix m n := fun k ↦
    if k ≤ onesCount C.val then g k else h (k - onesCount C.val)
  refine ⟨f, by simp [f, hg0], by simp [f, hgc], ?_, fun k hk ↦ ?_⟩
  · dsimp only [f]; by_cases hc : m * n ≤ onesCount C.val
    · have heq := le_antisymm (onesCount_le C.val) hc
      rw [ite_eq_left_iff.mpr (by omega), ← heq, hgc, eq_top_of_onesCount_eq heq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), hht]
  · rcases lt_trichotomy k (onesCount C.val) with hlt | rfl | hgt
    · dsimp only [f]
      rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      exact hgstep k hlt
    · dsimp only [f]
      rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        hgc, Nat.add_sub_cancel_left, ← hh0]
      exact hhstep 0 (by omega)
    · dsimp only [f]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        show k + 1 - onesCount C.val = k - onesCount C.val + 1 by omega]
      exact hhstep (k - onesCount C.val) (by omega)

/-- For all `m, n : ℕ`, `ConvexMatrix m n` has a maximal `CovBy`-chain from `⊥` to `⊤` of
length `m * n` (containing `m * n + 1` matrices). -/
theorem exists_maximal_covBy_chain_length_mn (m n : ℕ) :
    ∃ f : ℕ → ConvexMatrix m n,
      f 0 = ⊥ ∧ f (m * n) = ⊤ ∧ ∀ k < m * n, f k ⋖ f (k + 1) := by
  simpa only [ConvexMatrix.top_val, onesCount_allOnes] using
    exists_covBy_chain_from_bot (⊤ : ConvexMatrix m n)

/-! ### 6. Counterexamples to unrestricted `\ref{th:all}` and Section 5 upward steps -/

/-- `O_{1,3} = ⊥ : ConvexMatrix 1 3` has `|(fourEssentialSet 0)| = 2` yet `3` covers (`[[0,1,0]]`
covers `O_{1,3}` without lying in `fourEssentialSet 0`), witnessing that the unrestricted
statement of `\ref{th:all}` does not hold in general. -/
theorem th_all_zeroRow_counterexample :
    let Cmid : ConvexMatrix 1 3 := ⟨!![0, 1, 0], by decide⟩
    (fourEssentialSet (0 : Matrix (Fin 1) (Fin 3) ℕ)).card = 2 ∧
      (univ.filter fun C' : ConvexMatrix 1 3 ↦ (⊥ : ConvexMatrix 1 3) ⋖ C').card = 3 ∧
      (⊥ : ConvexMatrix 1 3) ⋖ Cmid ∧
      ¬ ∃ p ∈ fourEssentialSet (0 : Matrix (Fin 1) (Fin 3) ℕ),
        Cmid.val = setEntryOne 0 p := by
  intro Cmid
  let C0 : ConvexMatrix 1 3 := ⟨!![1, 0, 0], by decide⟩
  let C2 : ConvexMatrix 1 3 := ⟨!![0, 0, 1], by decide⟩
  have hcov (A : ConvexMatrix 1 3) (h : onesCount A.val = 1) : (⊥ : ConvexMatrix 1 3) ⋖ A :=
    covBy_of_onesCount_eq_succ bot_le (by simpa using h)
  have h0 := hcov C0 (by decide); have h1 := hcov Cmid (by decide); have h2 := hcov C2 (by decide)
  have hfilt : (univ.filter fun C' : ConvexMatrix 1 3 ↦ (⊥ : ConvexMatrix 1 3) ⋖ C') =
      {C0, Cmid, C2} := by
    ext C'; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun hc ↦ ?_, fun h ↦ h.elim (· ▸ h0) fun h' ↦ h'.elim (· ▸ h1) (· ▸ h2)⟩
    have eq_of (A : ConvexMatrix 1 3) (hA : (⊥ : ConvexMatrix 1 3) ⋖ A) (h : A ≤ C') : C' = A :=
      (eq_or_lt_of_le h).elim Eq.symm fun hlt ↦ absurd hlt (hc.2 hA.lt)
    by_cases a0 : C'.val 0 0 = 1
    · exact Or.inl (eq_of C0 h0 fun i x ↦ by fin_cases i; fin_cases x <;> simp [C0, a0])
    by_cases a1 : C'.val 0 1 = 1
    · exact Or.inr (Or.inl (eq_of Cmid h1 fun i x ↦ by
        fin_cases i; fin_cases x <;> simp [Cmid, a1]))
    by_cases a2 : C'.val 0 2 = 1
    · exact Or.inr (Or.inr (eq_of C2 h2 fun i x ↦ by fin_cases i; fin_cases x <;> simp [C2, a2]))
    exact absurd (ConvexMatrix.ext (Matrix.ext fun i x ↦ by
      fin_cases i; fin_cases x <;> exact eq_zero_of_ne_one C'.isConvex.isZeroOneValued ‹_›))
      hc.lt.ne'
  refine ⟨by decide, ?_, h1, ?_⟩
  · simp [hfilt, mt (congrArg ConvexMatrix.val) (by decide : C0.val ≠ Cmid.val),
      mt (congrArg ConvexMatrix.val) (by decide : C0.val ≠ C2.val),
      mt (congrArg ConvexMatrix.val) (by decide : Cmid.val ≠ C2.val)]
  · rintro ⟨⟨i, j⟩, hp, heq⟩; revert hp heq; fin_cases i; fin_cases j <;> decide

/-- Permutation `(2, 4, 1, 3)` (`0 ↦ 1, 1 ↦ 3, 2 ↦ 0, 3 ↦ 2`). -/
def perm2413 : Equiv.Perm (Fin 4) := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
/-- The `4 × 4` permutation matrix $P_{(2,4,1,3)}$ as a `ConvexMatrix 4 4`. -/
def exPerm2413 : ConvexMatrix 4 4 := ⟨perm2413.permMatrix ℕ, isConvex_permMatrix perm2413⟩
/-- Permutation `(3, 1, 4, 2)` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 3, 3 ↦ 1`), inverse to `perm2413`. -/
def perm3142 : Equiv.Perm (Fin 4) := perm2413⁻¹
/-- The `4 × 4` permutation matrix $P_{(3,1,4,2)}$ as a `ConvexMatrix 4 4`. -/
def exPerm3142 : ConvexMatrix 4 4 := ⟨perm3142.permMatrix ℕ, isConvex_permMatrix perm3142⟩

private lemma perm_counterexample_of {P : ConvexMatrix 4 4} {p₀ : Fin 4 × Fin 4}
    (hgen : IsGenPolyomino P.val) (h8 : (fourEssentialSet P.val).card = 8)
    (hp0 : p₀ ∈ fourEssentialSet P.val) (h4 : onesCount P.val = 4) (hlt_top : P < ⊤)
    (hno : ∀ p : Fin 4 × Fin 4, P.val p.1 p.2 = 0 → ¬ IsConvex (setEntryOne P.val p)) :
    IsGenPolyomino P.val ∧ (fourEssentialSet P.val).card = 8 ∧
      p₀ ∈ fourEssentialSet P.val ∧
      (∀ p ∈ fourEssentialSet P.val, ¬ IsConvex (setEntryOne P.val p)) ∧
      (¬ ∃ C' : ConvexMatrix 4 4, P < C' ∧ onesCount C'.val = 5) ∧
      (∃ C' : ConvexMatrix 4 4, P ⋖ C' ∧ onesCount P.val + 1 < onesCount C'.val) ∧
      (∀ (k : ℕ) (f : ℕ → ConvexMatrix 4 4), f 0 = ⊥ → f k = ⊤ →
        (∃ j ≤ k, f j = P) → (∀ i < k, f i ⋖ f (i + 1)) → k < 16) := by
  have hno5 : ¬ ∃ C' : ConvexMatrix 4 4, P < C' ∧ onesCount C'.val = 5 := fun ⟨C', hlt, h5⟩ ↦
    let ⟨p, hp0', heq, _⟩ :=
      (covBy_addOne_iff P C').mp ⟨covBy_of_onesCount_eq_succ hlt.le (by omega), by omega⟩
    hno p hp0' (heq ▸ C'.isConvex)
  refine ⟨hgen, h8, hp0,
    fun p hp ↦ hno p (eq_zero_of_mem_fourEssentialSet P.isConvex.isZeroOneValued hp), hno5, ?_,
    fun k f _ hfk ⟨j, hjle, hfj⟩ hfstep ↦ ?_⟩
  · obtain ⟨C', hC'S, hmin⟩ := (univ.filter fun X : ConvexMatrix 4 4 ↦ P < X).exists_min_image
      (fun X ↦ onesCount X.val) ⟨⊤, mem_filter.mpr ⟨mem_univ _, hlt_top⟩⟩
    have hltC' := (mem_filter.mp hC'S).2; have := onesCount_lt_of_lt hltC'
    exact ⟨C', ⟨hltC', fun X hPX hXC' ↦ by
      have := onesCount_lt_of_lt hXC'; have := hmin X (mem_filter.mpr ⟨mem_univ _, hPX⟩)
      omega⟩, by have : onesCount C'.val ≠ 5 := fun h5 ↦ hno5 ⟨C', hltC', h5⟩; omega⟩
  · have hjl : j < k := lt_of_le_of_ne hjle fun hjk ↦ absurd (hfj ▸ hjk ▸ hfk) hlt_top.ne
    have hstep : ∀ t ≤ k, (if j < t then t + 1 else t) ≤ onesCount (f t).val := fun t ↦ by
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht; have hlt := onesCount_lt_of_lt (hfstep t (by omega)).lt
        have := ih (by omega); rcases lt_trichotomy t j with htj | rfl | hjt
        · rw [ite_eq_right_iff.mpr (by omega)]; rw [ite_eq_right_iff.mpr (by omega)] at this; omega
        · rw [ite_eq_left_iff.mpr (by omega)]; rw [ite_eq_right_iff.mpr (by omega)] at this
          have hne5 : onesCount (f (t + 1)).val ≠ 5 :=
            fun h5 ↦ hno5 ⟨f (t + 1), hfj ▸ (hfstep t (by omega)).lt, h5⟩
          rw [hfj] at hlt this; omega
        · rw [ite_eq_left_iff.mpr (by omega)]; rw [ite_eq_left_iff.mpr (by omega)] at this; omega
    have := hstep k le_rfl; rw [ite_eq_left_iff.mpr (by omega)] at this
    rw [hfk, ConvexMatrix.top_val, onesCount_allOnes] at this; omega

/-- Counterexample $P_{(2,4,1,3)}$ (`exPerm2413`): zero-line-free generalized polyomino with
`|(fourEssentialSet P)| = 8` where no `0`-entry yields a convex matrix on flipping to `1`,
witnessing that the unrestricted `\ref{th:all}` and Section 5 `+1`-cover / chain-length claims
do not hold in general. -/
theorem th_all_perm_2413_counterexample :
    IsGenPolyomino exPerm2413.val ∧ (fourEssentialSet exPerm2413.val).card = 8 ∧
      (1, 0) ∈ fourEssentialSet exPerm2413.val ∧
      (∀ p ∈ fourEssentialSet exPerm2413.val, ¬ IsConvex (setEntryOne exPerm2413.val p)) ∧
      (¬ ∃ C' : ConvexMatrix 4 4, exPerm2413 < C' ∧ onesCount C'.val = 5) ∧
      (∃ C' : ConvexMatrix 4 4, exPerm2413 ⋖ C' ∧
        onesCount exPerm2413.val + 1 < onesCount C'.val) ∧
      (∀ (k : ℕ) (f : ℕ → ConvexMatrix 4 4), f 0 = ⊥ → f k = ⊤ →
        (∃ j ≤ k, f j = exPerm2413) → (∀ i < k, f i ⋖ f (i + 1)) → k < 16) :=
  perm_counterexample_of ⟨exPerm2413.isConvex, by decide⟩ (by decide) (by decide) (by decide)
    (by decide) fun ⟨i, j⟩ hp0 hconv ↦ by
      fin_cases i <;> fin_cases j <;> revert hp0 hconv <;> decide

/-- Counterexample $P_{(3,1,4,2)}$ (`exPerm3142`): symmetric zero-line-free generalized polyomino
with `|(fourEssentialSet P)| = 8` where no `0`-entry yields a convex matrix on flipping to `1`,
witnessing that the unrestricted `\ref{th:all}` and Section 5 `+1`-cover / chain-length claims
do not hold in general. -/
theorem th_all_perm_3142_counterexample :
    IsGenPolyomino exPerm3142.val ∧ (fourEssentialSet exPerm3142.val).card = 8 ∧
      (0, 1) ∈ fourEssentialSet exPerm3142.val ∧
      (∀ p ∈ fourEssentialSet exPerm3142.val, ¬ IsConvex (setEntryOne exPerm3142.val p)) ∧
      (¬ ∃ C' : ConvexMatrix 4 4, exPerm3142 < C' ∧ onesCount C'.val = 5) ∧
      (∃ C' : ConvexMatrix 4 4, exPerm3142 ⋖ C' ∧
        onesCount exPerm3142.val + 1 < onesCount C'.val) ∧
      (∀ (k : ℕ) (f : ℕ → ConvexMatrix 4 4), f 0 = ⊥ → f k = ⊤ →
        (∃ j ≤ k, f j = exPerm3142) → (∀ i < k, f i ⋖ f (i + 1)) → k < 16) :=
  perm_counterexample_of ⟨exPerm3142.isConvex, by decide⟩ (by decide) (by decide) (by decide)
    (by decide) fun ⟨i, j⟩ hp0 hconv ↦ by
      fin_cases i <;> fin_cases j <;> revert hp0 hconv <;> decide

/-- The `O_{1,3}` counterexample has a zero row (`¬ HasNoZeroLines`), whereas `exPerm2413` and
`exPerm3142` are zero-line-free (`HasNoZeroLines`). -/
theorem th_all_counterexamples_zeroLine_dichotomy :
    ¬ HasNoZeroLines (⊥ : ConvexMatrix 1 3).val ∧
      HasNoZeroLines exPerm2413.val ∧ HasNoZeroLines exPerm3142.val :=
  ⟨by decide, th_all_perm_2413_counterexample.1.2, th_all_perm_3142_counterexample.1.2⟩

/-- Explicit negation of the unrestricted cover characterization in `\ref{th:all}`, witnessed by
the zero-line counterexample `O_{1,3} = ⊥ : ConvexMatrix 1 3`. -/
theorem not_th_all_literal :
    ¬ ∀ (m n : ℕ) (C C' : ConvexMatrix m n),
      C ⋖ C' ↔ ∃ p ∈ fourEssentialSet C.val, C'.val = setEntryOne C.val p := by
  intro h
  obtain ⟨_, _, hcov, hno⟩ := th_all_zeroRow_counterexample
  exact hno ((h 1 3 ⊥ _).mp hcov)

/-- Explicit negation of the unrestricted cover-count formula in `\ref{th:all}`, witnessed by
`O_{1,3} = ⊥ : ConvexMatrix 1 3` (`3` covers vs `|(fourEssentialSet 0)| = 2`). -/
theorem not_th_all_card_literal :
    ¬ ∀ (m n : ℕ) (C : ConvexMatrix m n),
      (univ.filter fun C' : ConvexMatrix m n ↦ C ⋖ C').card =
        (fourEssentialSet C.val).card := by
  intro h
  obtain ⟨h2, h3, _, _⟩ := th_all_zeroRow_counterexample
  have heq := h 1 3 ⊥
  rw [ConvexMatrix.bot_val, h2, h3] at heq
  omega

/-- Explicit negation of `\ref{th:all}` even when restricted to zero-line-free generalized
polyominoes (`IsGenPolyomino`), witnessed by `exPerm2413`. -/
theorem not_th_all_genPolyomino_literal :
    ¬ ∀ (m n : ℕ) (C C' : ConvexMatrix m n), IsGenPolyomino C.val →
      (C ⋖ C' ↔ ∃ p ∈ fourEssentialSet C.val, C'.val = setEntryOne C.val p) := by
  intro h
  obtain ⟨hgen, _, _, hnoConv, _, ⟨C', hcov, _⟩, _⟩ := th_all_perm_2413_counterexample
  obtain ⟨p, hp, heq⟩ := (h 4 4 exPerm2413 C' hgen).mp hcov
  exact hnoConv p hp (heq ▸ C'.isConvex)

/-- Explicit negation of the unrestricted Section 5 upward `+1`-cover claim, witnessed by the
zero-line-free generalized polyomino `exPerm2413`. -/
theorem not_forall_covBy_upward_addOne :
    ¬ ∀ (m n : ℕ) (C : ConvexMatrix m n), C ≠ ⊤ →
      ∃ C' : ConvexMatrix m n, C ⋖ C' ∧ onesCount C'.val = onesCount C.val + 1 := by
  intro h
  have hne : exPerm2413 ≠ ⊤ := by
    intro heq
    have hc := congrArg (fun X : ConvexMatrix 4 4 ↦ onesCount X.val) heq
    rw [ConvexMatrix.top_val, onesCount_allOnes] at hc
    have h4 : onesCount exPerm2413.val = 4 := by decide
    omega
  obtain ⟨C', hcov, hcard⟩ := h 4 4 exPerm2413 hne
  have h4 : onesCount exPerm2413.val = 4 := by decide
  exact th_all_perm_2413_counterexample.2.2.2.2.1 ⟨C', hcov.lt, by omega⟩

/-- Explicit negation of the unrestricted Section 5 claim that every `C : ConvexMatrix m n` belongs
to a maximal `CovBy`-chain from `⊥` to `⊤` of length `m * n`, witnessed by `exPerm3142`. -/
theorem not_forall_mem_maximal_chain_length_mn :
    ¬ ∀ (m n : ℕ) (C : ConvexMatrix m n),
      ∃ f : ℕ → ConvexMatrix m n,
        f 0 = ⊥ ∧ f (m * n) = ⊤ ∧ (∃ j ≤ m * n, f j = C) ∧ ∀ i < m * n, f i ⋖ f (i + 1) := by
  intro h
  obtain ⟨f, h0, htop, hmem, hstep⟩ := h 4 4 exPerm3142
  have hlt := th_all_perm_3142_counterexample.2.2.2.2.2.2 16 f h0 htop hmem hstep
  omega

private lemma exists_covBy_chain_to_top (C : ConvexMatrix m n) :
    ∃ k : ℕ, ∃ f : ℕ → ConvexMatrix m n,
      f 0 = C ∧ f k = ⊤ ∧ ∀ i < k, f i ⋖ f (i + 1) := by
  obtain ⟨d, hd⟩ : ∃ d, m * n - onesCount C.val = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing C with
  | ind d ih =>
    by_cases htop : C = ⊤
    · exact ⟨0, fun _ ↦ ⊤, htop.symm, rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    · have hlt : C < ⊤ := lt_of_le_of_ne le_top htop
      obtain ⟨C', hC'S, hmin⟩ := (univ.filter fun X : ConvexMatrix m n ↦ C < X).exists_min_image
        (fun X ↦ onesCount X.val) ⟨⊤, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩
      have hltC' := (mem_filter.mp hC'S).2
      have hcov : C ⋖ C' := ⟨hltC', fun X hCX hXC' ↦ by
        have := onesCount_lt_of_lt hXC'
        have := hmin X (mem_filter.mpr ⟨mem_univ _, hCX⟩)
        omega⟩
      have hinc : onesCount C.val < onesCount C'.val := onesCount_lt_of_lt hltC'
      have hle_mn : onesCount C.val < m * n := by
        have := onesCount_lt_of_lt hlt
        rwa [ConvexMatrix.top_val, onesCount_allOnes] at this
      have hd' : m * n - onesCount C'.val < d := by omega
      obtain ⟨k', g, hg0, hgk, hgstep⟩ := ih _ hd' C' rfl
      refine ⟨k' + 1, fun | 0 => C | i + 1 => g i, rfl, hgk, fun i hi ↦ ?_⟩
      cases i with
      | zero => simpa [hg0] using hcov
      | succ i => exact hgstep i (Nat.succ_lt_succ_iff.mp hi)

/-- Explicit negation of the unrestricted Section 5 claim that every saturated `CovBy`-chain from
`⊥` to `⊤` has length `m * n`, witnessed by splicing a saturated chain through `exPerm3142`. -/
theorem not_forall_covBy_chain_length_eq_mn :
    ¬ ∀ (m n k : ℕ) (f : ℕ → ConvexMatrix m n),
      f 0 = ⊥ → f k = ⊤ → (∀ i < k, f i ⋖ f (i + 1)) → k = m * n := by
  intro h
  obtain ⟨g, hg0, hgp, hgstep⟩ := exists_covBy_chain_from_bot exPerm3142
  obtain ⟨k', h', hh0, hhtop, hhstep⟩ := exists_covBy_chain_to_top exPerm3142
  let c₁ := onesCount exPerm3142.val
  let f : ℕ → ConvexMatrix 4 4 := fun i ↦ if i ≤ c₁ then g i else h' (i - c₁)
  have hf0 : f 0 = ⊥ := by simp [f, hg0]
  have hf_mid : f c₁ = exPerm3142 := by simp [f, c₁, hgp]
  have hf_top : f (c₁ + k') = ⊤ := by
    dsimp only [f]
    rcases Nat.eq_zero_or_pos k' with hk0 | hkpos
    · rw [hk0, Nat.add_zero, ite_eq_left_iff.mpr (by omega), hgp]
      rw [hk0] at hhtop; exact hh0.symm.trans hhtop
    · rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel_left, hhtop]
  have hf_step : ∀ i < c₁ + k', f i ⋖ f (i + 1) := fun i hi ↦ by
    rcases lt_trichotomy i c₁ with hlt | rfl | hgt
    · dsimp only [f]
      rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      exact hgstep i hlt
    · dsimp only [f]
      rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        hgp, Nat.add_sub_cancel_left, ← hh0]
      exact hhstep 0 (by omega)
    · dsimp only [f]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        show i + 1 - c₁ = i - c₁ + 1 by omega]
      exact hhstep (i - c₁) (by omega)
  have hlt := th_all_perm_3142_counterexample.2.2.2.2.2.2 (c₁ + k') f hf0 hf_top
    ⟨c₁, Nat.le_add_right c₁ k', hf_mid⟩ hf_step
  have heq := h 4 4 (c₁ + k') f hf0 hf_top hf_step
  omega

end Papers.arxiv_2101_04148
