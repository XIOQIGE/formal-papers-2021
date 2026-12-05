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

public import Papers.arxiv_2110_11836.BSTModel
public import Mathlib.Data.Finset.Max
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Tactic.Linarith

/-!
# Arborally Satisfied Point Sets, Treaps, Double Congruence, and Demaine's Simulation

This module formalizes the geometric BST framework from Section 2 (`def: arborallysatisfiedset`,
`def: arboralalg`, `main.tex:283-300`) and Section 3 (`def: treap`, `def: congruence`,
`observation`, `main.tex:379-410`) of Blelloch and Dobson,
*The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`), together with an unconditional proof
under standard Lean axioms of Demaine et al.'s geometric-to-BST simulation theorem.

## Main definitions

* `inRect`, `IsArborallySatisfied`, `transposePoints`: arborally satisfied point sets in the
  plane (`def: arborallysatisfiedset`) and their 90° transpose invariance.
* `permGraph`, `OfflineArboralSat`, `OnlineArboralSat`: offline and online arboral satisfaction
  of a permutation (`def: arboralalg`).
* `IsTreap`, `leftPriority`, `rightPriority`, `IsLeftCongruent`, `IsRightCongruent`,
  `IsDoublyCongruent`: treaps (`def: treap`), left/right priorities (`main.tex:385-387`), and
  congruence (`def: congruence`).

## Main results

* `isArborallySatisfied_transpose`: arboral satisfaction is invariant under 90° transposition.
* `observation_addColumn_right`, `observation_addColumn_left`, `observation` (`observation`):
  adding a top tree along or one past the left/right boundary preserves arboral satisfaction.
* `demaine_bst_of_arboral`: every arborally satisfied superset `P` of a permutation `π` induces
  an offline BST execution from any initial BST `t₀` of cost at most `34 * P.card`.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

/-! ### Arborally satisfied point sets -/

section ArboralSets

/-- Closed axis-aligned rectangle spanned by points `p` and `q` in `ℕ × ℕ`. -/
@[expose] def inRect (p q r : ℕ × ℕ) : Prop :=
  min p.1 q.1 ≤ r.1 ∧ r.1 ≤ max p.1 q.1 ∧ min p.2 q.2 ≤ r.2 ∧ r.2 ≤ max p.2 q.2

/-- Definition `def: arborallysatisfiedset` (`main.tex:287-289`): a point set `P` in the plane
is *arborally satisfied* if for every two points `p, q ∈ P` not on the same horizontal or
vertical line, the closed rectangle spanned by `p` and `q` contains a third point of `P`. -/
@[expose] def IsArborallySatisfied (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p.1 ≠ q.1 → p.2 ≠ q.2 → ∃ r ∈ P, r ≠ p ∧ r ≠ q ∧ inRect p q r

theorem isArborallySatisfied_empty : IsArborallySatisfied ∅ := by
  intro p hp; exact (Finset.notMem_empty _ hp).elim

theorem isArborallySatisfied_singleton (p : ℕ × ℕ) : IsArborallySatisfied {p} := by
  intro a ha b hb hne _
  simp only [Finset.mem_singleton] at ha hb
  subst ha; subst hb
  exact (hne rfl).elim

/-- Transpose (90° reflection across the diagonal) of a point set in `ℕ × ℕ`. -/
def transposePoints (P : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  P.image Prod.swap

theorem card_transposePoints (P : Finset (ℕ × ℕ)) : (transposePoints P).card = P.card :=
  Finset.card_image_of_injective P Prod.swap_injective

/-- Arboral satisfaction is invariant under 90° transposition (`main.tex:501`). -/
theorem isArborallySatisfied_transpose {P : Finset (ℕ × ℕ)} (hP : IsArborallySatisfied P) :
    IsArborallySatisfied (transposePoints P) := by
  intro p hp q hq hne1 hne2
  obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r₀, hr₀, hrp, hrq, hrect⟩ := hP p₀ hp₀ q₀ hq₀ hne2 hne1
  refine ⟨Prod.swap r₀, Finset.mem_image_of_mem _ hr₀, ?_, ?_, ?_⟩
  · intro h; exact hrp (Prod.swap_injective h)
  · intro h; exact hrq (Prod.swap_injective h)
  · exact ⟨hrect.2.2.1, hrect.2.2.2, hrect.1, hrect.2.1⟩

/-- The geometric point set `{(i, π(i)) | i < n}` of a permutation `π : Equiv.Perm (Fin n)`. -/
@[expose] def permGraph {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  Finset.univ.image fun i : Fin n => (i.val, (π i).val)

theorem card_permGraph {n : ℕ} (π : Equiv.Perm (Fin n)) : (permGraph π).card = n := by
  unfold permGraph
  rw [Finset.card_image_of_injective _ (fun i j hij => Fin.ext (Prod.mk.inj hij).1),
    Finset.card_univ, Fintype.card_fin]

theorem mem_permGraph {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} :
    (i.val, (π i).val) ∈ permGraph π :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem transpose_permGraph {n : ℕ} (π : Equiv.Perm (Fin n)) :
    transposePoints (permGraph π) = permGraph π⁻¹ := by
  ext ⟨x, y⟩
  simp only [transposePoints, permGraph, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨i, rfl, rfl⟩, rfl, rfl⟩
    refine ⟨π i, rfl, ?_⟩
    simp
  · rintro ⟨j, rfl, rfl⟩
    exact ⟨((π⁻¹ j).val, j.val), ⟨π⁻¹ j, by simp⟩, by simp⟩

/-- Definition `def: arboralalg` (`main.tex:295-297`): an offline arboral satisfaction of a
permutation `π` is an arborally satisfied subset of `[0, n) × [0, n)` containing `permGraph π`. -/
structure OfflineArboralSat {n : ℕ} (π : Equiv.Perm (Fin n)) where
  /-- The arborally satisfied point set in the `n × n` grid. -/
  points : Finset (ℕ × ℕ)
  /-- All original permutation points are present. -/
  contains_graph : permGraph π ⊆ points
  /-- Every point lies in the `n × n` grid. -/
  in_grid : ∀ p ∈ points, p.1 < n ∧ p.2 < n
  /-- The point set is arborally satisfied. -/
  satisfied : IsArborallySatisfied points

/-- Definition `def: arboralalg` (`main.tex:295-297`): an online arboral satisfaction of `π`
produces an arborally satisfied prefix at every time step `t ≤ n`. -/
structure OnlineArboralSat {n : ℕ} (π : Equiv.Perm (Fin n)) extends OfflineArboralSat π where
  /-- Every time prefix `{p ∈ points | p.1 < t}` is itself arborally satisfied. -/
  prefix_satisfied : ∀ t ≤ n, IsArborallySatisfied (points.filter fun p => p.1 < t)

/-- Transposing an offline arboral satisfaction of `π` yields one of `π⁻¹` of equal size. -/
def OfflineArboralSat.transpose {n : ℕ} {π : Equiv.Perm (Fin n)}
    (A : OfflineArboralSat π) : OfflineArboralSat π⁻¹ where
  points := transposePoints A.points
  contains_graph := by
    rw [← transpose_permGraph]
    exact Finset.image_subset_image A.contains_graph
  in_grid := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(A.in_grid q hq).2, (A.in_grid q hq).1⟩
  satisfied := isArborallySatisfied_transpose A.satisfied

theorem OfflineArboralSat.card_transpose {n : ℕ} {π : Equiv.Perm (Fin n)}
    (A : OfflineArboralSat π) : A.transpose.points.card = A.points.card :=
  card_transposePoints A.points

end ArboralSets

/-! ### Treaps, left/right priorities, double congruence, and Observation 1 -/

section TreapsAndCongruence

/-- Definition `def: treap` (`main.tex:379-381`): a *treap* over keys with priorities `pri` is
an ordered BST that is simultaneously a min-heap with respect to `pri` (ties arbitrary). -/
structure IsTreap {α : Type*} [LinearOrder α] (pri : α → ℕ) (t : BinaryTree α) : Prop where
  /-- Underlying tree is a valid BST. -/
  ordered : Ordered t
  /-- Every ancestor has priority less than or equal to every descendant. -/
  minHeap : ∀ a b, IsAncestor t a b → pri a ≤ pri b

/-- Every finite key set with an arbitrary priority function admits a valid treap. -/
theorem exists_treap_of_finset {α : Type*} [LinearOrder α] (pri : α → ℕ) (S : Finset α) :
    ∃ t : BinaryTree α, elements t = S ∧ IsTreap pri t := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨a, ha, hmin⟩ := S.exists_min_image pri hne
      set SL := S.filter (· < a)
      set SR := S.filter (a < ·)
      have hSL_lt : SL.card < n := by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
        intro h; have : a ∈ SL := h ▸ ha; simp [SL] at this
      have hSR_lt : SR.card < n := by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
        intro h; have : a ∈ SR := h ▸ ha; simp [SR] at this
      obtain ⟨l, hel, hl⟩ := ih SL.card hSL_lt SL rfl
      obtain ⟨r, her, hr⟩ := ih SR.card hSR_lt SR rfl
      refine ⟨.node a l r, ?_, ?_, ?_⟩
      · ext x
        simp only [mem_elements_node, hel, her, SL, SR, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
        · intro hx
          rcases lt_trichotomy x a with hlt | rfl | hgt
          · exact Or.inr (Or.inl ⟨hx, hlt⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hx, hgt⟩)
      · refine ⟨hl.ordered, hr.ordered, fun x hx => ?_, fun x hx => ?_⟩
        · rw [hel] at hx; exact (Finset.mem_filter.mp hx).2
        · rw [her] at hx; exact (Finset.mem_filter.mp hx).2
      · intro x y hxy
        rw [isAncestor_node] at hxy
        rcases hxy with ⟨rfl, hy⟩ | hxy | hxy
        · refine hmin y ?_
          rcases mem_elements_node.mp hy with rfl | hyl | hyr
          · exact ha
          · rw [hel] at hyl; exact (Finset.mem_filter.mp hyl).1
          · rw [her] at hyr; exact (Finset.mem_filter.mp hyr).1
        · exact hl.minHeap x y hxy
        · exact hr.minHeap x y hxy
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨.nil, rfl, ⟨trivial, fun _ _ h => ((isAncestor_nil _ _).mp h).elim⟩⟩

/-- Set of `y`-coordinates (keys) present in a point set `A`. -/
@[expose] def keysOf (A : Finset (ℕ × ℕ)) : Finset ℕ :=
  A.image Prod.snd

theorem mem_keysOf {A : Finset (ℕ × ℕ)} {y : ℕ} :
    y ∈ keysOf A ↔ ∃ p ∈ A, p.2 = y :=
  Finset.mem_image

@[simp] theorem keysOf_singleton (x y : ℕ) : keysOf {(x, y)} = {y} := by
  simp [keysOf]

/-- Minimum `x`-coordinate of key `y` in point set `A` (0 if `y ∉ keysOf A`). -/
@[expose] def minX (A : Finset (ℕ × ℕ)) (y : ℕ) : ℕ :=
  if h : (A.filter fun p => p.2 = y).Nonempty then
    ((A.filter fun p => p.2 = y).image Prod.fst).min' (h.image _)
  else 0

/-- Maximum `x`-coordinate of key `y` in point set `A` (0 if `y ∉ keysOf A`). -/
@[expose] def maxX (A : Finset (ℕ × ℕ)) (y : ℕ) : ℕ :=
  if h : (A.filter fun p => p.2 = y).Nonempty then
    ((A.filter fun p => p.2 = y).image Prod.fst).max' (h.image _)
  else 0

theorem minX_eq_of_row {X Y : Finset (ℕ × ℕ)} {y : ℕ}
    (hrow : ∀ x, (x, y) ∈ X ↔ (x, y) ∈ Y) : minX X y = minX Y y := by
  have hfilt : X.filter (fun p => p.2 = y) = Y.filter (fun p => p.2 = y) := by
    ext ⟨x, y'⟩; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, heq⟩ => ⟨heq ▸ (hrow x).mp (heq ▸ hx), heq⟩,
      fun ⟨hy, heq⟩ => ⟨heq ▸ (hrow x).mpr (heq ▸ hy), heq⟩⟩
  unfold minX; simp only [hfilt]

theorem maxX_eq_of_row {X Y : Finset (ℕ × ℕ)} {y : ℕ}
    (hrow : ∀ x, (x, y) ∈ X ↔ (x, y) ∈ Y) : maxX X y = maxX Y y := by
  have hfilt : X.filter (fun p => p.2 = y) = Y.filter (fun p => p.2 = y) := by
    ext ⟨x, y'⟩; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, heq⟩ => ⟨heq ▸ (hrow x).mp (heq ▸ hx), heq⟩,
      fun ⟨hy, heq⟩ => ⟨heq ▸ (hrow x).mpr (heq ▸ hy), heq⟩⟩
  unfold maxX; simp only [hfilt]

theorem minX_mem {A : Finset (ℕ × ℕ)} {y : ℕ} (hy : y ∈ keysOf A) :
    (minX A y, y) ∈ A := by
  obtain ⟨⟨x, y'⟩, hxy, hy'⟩ := Finset.mem_image.mp hy
  dsimp only at hy'; subst hy'
  have hne : (A.filter fun p => p.2 = y').Nonempty := ⟨(x, y'), Finset.mem_filter.mpr ⟨hxy, rfl⟩⟩
  simp only [minX, hne, ↓reduceDIte]
  have hm := Finset.min'_mem ((A.filter fun p => p.2 = y').image Prod.fst) (hne.image _)
  obtain ⟨⟨x₀, y₀⟩, hp₀, hx₀⟩ := Finset.mem_image.mp hm
  obtain ⟨hpA, hy₀⟩ := Finset.mem_filter.mp hp₀
  dsimp only at hx₀ hy₀
  rw [← hx₀, ← hy₀]
  exact hpA

theorem minX_le {A : Finset (ℕ × ℕ)} {x y : ℕ} (h : (x, y) ∈ A) : minX A y ≤ x := by
  have hne : (A.filter fun p => p.2 = y).Nonempty := ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩⟩
  simp only [minX, hne, ↓reduceDIte]
  exact Finset.min'_le ((A.filter fun p => p.2 = y).image Prod.fst) x
    (Finset.mem_image_of_mem Prod.fst ((Finset.mem_filter (p := fun p : ℕ × ℕ => p.2 = y)).mpr
      ⟨h, rfl⟩))

theorem maxX_mem {A : Finset (ℕ × ℕ)} {y : ℕ} (hy : y ∈ keysOf A) :
    (maxX A y, y) ∈ A := by
  obtain ⟨⟨x, y'⟩, hxy, hy'⟩ := Finset.mem_image.mp hy
  dsimp only at hy'; subst hy'
  have hne : (A.filter fun p => p.2 = y').Nonempty := ⟨(x, y'), Finset.mem_filter.mpr ⟨hxy, rfl⟩⟩
  simp only [maxX, hne, ↓reduceDIte]
  have hm := Finset.max'_mem ((A.filter fun p => p.2 = y').image Prod.fst) (hne.image _)
  obtain ⟨⟨x₀, y₀⟩, hp₀, hx₀⟩ := Finset.mem_image.mp hm
  obtain ⟨hpA, hy₀⟩ := Finset.mem_filter.mp hp₀
  dsimp only at hx₀ hy₀
  rw [← hx₀, ← hy₀]
  exact hpA

theorem le_maxX {A : Finset (ℕ × ℕ)} {x y : ℕ} (h : (x, y) ∈ A) : x ≤ maxX A y := by
  have hne : (A.filter fun p => p.2 = y).Nonempty := ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩⟩
  simp only [maxX, hne, ↓reduceDIte]
  exact Finset.le_max' ((A.filter fun p => p.2 = y).image Prod.fst) x
    (Finset.mem_image_of_mem Prod.fst ((Finset.mem_filter (p := fun p : ℕ × ℕ => p.2 = y)).mpr
      ⟨h, rfl⟩))

/-- Left priority (`main.tex:385-387`): distance from the left boundary `xL` to the first point
in row `y` (closer has smaller / higher priority). -/
@[expose] def leftPriority (xL : ℕ) (A : Finset (ℕ × ℕ)) (y : ℕ) : ℕ :=
  minX A y - xL

/-- Right priority (`main.tex:385-387`): distance from the right boundary `xR` to the last point
in row `y` (closer has smaller / higher priority). -/
@[expose] def rightPriority (xR : ℕ) (A : Finset (ℕ × ℕ)) (y : ℕ) : ℕ :=
  xR - maxX A y

theorem leftPriority_eq_zero_of_minX_le {xL : ℕ} {A : Finset (ℕ × ℕ)} {y : ℕ}
    (h : minX A y ≤ xL) : leftPriority xL A y = 0 := by
  unfold leftPriority; omega

theorem leftPriority_le_of_eq_minX {xL : ℕ} {D A : Finset (ℕ × ℕ)} {a b : ℕ}
    (ha : minX D a = minX A a) (hb : minX D b = minX A b)
    (h : leftPriority xL A a ≤ leftPriority xL A b) :
    leftPriority xL D a ≤ leftPriority xL D b := by
  unfold leftPriority at h ⊢; omega

theorem leftPriority_le_of_shift {xL xB : ℕ} {D B : Finset (ℕ × ℕ)} {a b : ℕ}
    (hx : xL ≤ xB) (ha : minX D a = minX B a) (hb : minX D b = minX B b)
    (ha_ge : xB ≤ minX B a) (hb_ge : xB ≤ minX B b)
    (h : leftPriority xB B a ≤ leftPriority xB B b) :
    leftPriority xL D a ≤ leftPriority xL D b := by
  unfold leftPriority at h ⊢; omega

theorem rightPriority_eq_zero_of_le_maxX {xR : ℕ} {A : Finset (ℕ × ℕ)} {y : ℕ}
    (h : xR ≤ maxX A y) : rightPriority xR A y = 0 := by
  unfold rightPriority; omega

theorem rightPriority_le_of_eq_maxX {xR : ℕ} {D B : Finset (ℕ × ℕ)} {a b : ℕ}
    (ha : maxX D a = maxX B a) (hb : maxX D b = maxX B b)
    (h : rightPriority xR B a ≤ rightPriority xR B b) :
    rightPriority xR D a ≤ rightPriority xR D b := by
  unfold rightPriority at h ⊢; omega

theorem rightPriority_le_of_shift {xA xR : ℕ} {D A : Finset (ℕ × ℕ)} {a b : ℕ}
    (hx : xA ≤ xR) (ha : maxX D a = maxX A a) (hb : maxX D b = maxX A b)
    (ha_le : maxX A a ≤ xA) (hb_le : maxX A b ≤ xA)
    (h : rightPriority xA A a ≤ rightPriority xA A b) :
    rightPriority xR D a ≤ rightPriority xR D b := by
  unfold rightPriority at h ⊢; omega

/-- Definition `def: congruence` (`main.tex:391-393`): BST `t` is *left congruent* with `A`
(on horizontal band `[xL, xR]`) if `t` is a valid binary resolution of the left multi-treap of
`A` (equivalently, a treap with respect to `leftPriority xL A`). -/
structure IsLeftCongruent (xL xR : ℕ) (A : Finset (ℕ × ℕ)) (t : BinaryTree ℕ) : Prop where
  /-- All points of `A` lie in horizontal columns `[xL, xR]`. -/
  in_band : ∀ p ∈ A, xL ≤ p.1 ∧ p.1 ≤ xR
  /-- The keys of `t` are exactly the rows of `A`. -/
  keys_eq : elements t = keysOf A
  /-- `t` is a treap with respect to `leftPriority xL A`. -/
  treap : IsTreap (leftPriority xL A) t

/-- Definition `def: congruence` (`main.tex:391-393`): BST `t` is *right congruent* with `A`
(on horizontal band `[xL, xR]`) if `t` is a treap with respect to `rightPriority xR A`. -/
structure IsRightCongruent (xL xR : ℕ) (A : Finset (ℕ × ℕ)) (t : BinaryTree ℕ) : Prop where
  /-- All points of `A` lie in horizontal columns `[xL, xR]`. -/
  in_band : ∀ p ∈ A, xL ≤ p.1 ∧ p.1 ≤ xR
  /-- The keys of `t` are exactly the rows of `A`. -/
  keys_eq : elements t = keysOf A
  /-- `t` is a treap with respect to `rightPriority xR A`. -/
  treap : IsTreap (rightPriority xR A) t

/-- Definition `def: congruence` (`main.tex:391-393`): BST `t` is *doubly congruent* with `A`
if it is both left and right congruent with `A`. -/
@[expose] def IsDoublyCongruent (xL xR : ℕ) (A : Finset (ℕ × ℕ)) (t : BinaryTree ℕ) : Prop :=
  IsLeftCongruent xL xR A t ∧ IsRightCongruent xL xR A t

/-- Observation `observation` (`main.tex:401-409`), right side: adding accesses to any top tree
`τ` of `t` along or to the right of the right boundary `xR` preserves arboral satisfaction. -/
theorem observation_addColumn_right {xL xR x₀ : ℕ} {A : Finset (ℕ × ℕ)} {t : BinaryTree ℕ}
    {τ : Finset ℕ} (hA : IsArborallySatisfied A) (hR : IsRightCongruent xL xR A t)
    (hτ : IsTopTree t τ) (hx₀ : xR ≤ x₀) :
    IsArborallySatisfied (A ∪ τ.image fun y => (x₀, y)) := by
  set C : Finset (ℕ × ℕ) := τ.image fun y => (x₀, y)
  have handlePair : ∀ p ∈ A, ∀ q ∈ C, p.1 ≠ q.1 → p.2 ≠ q.2 →
      ∃ r ∈ A ∪ C, r ≠ p ∧ r ≠ q ∧ inRect p q r := by
    intro p hp q hq hne1 hne2
    obtain ⟨y₂, hy₂τ, rfl⟩ := Finset.mem_image.mp hq
    have hp_le : p.1 ≤ x₀ := (hR.in_band p hp).2.trans hx₀
    have hp_lt : p.1 < x₀ := lt_of_le_of_ne hp_le hne1
    have hy₁t : p.2 ∈ elements t := by
      rw [hR.keys_eq]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hy₂t : y₂ ∈ elements t := hτ.subset hy₂τ
    obtain ⟨c, _, _, hcy₁, hcy₂, hmin, hmax⟩ := lca_spec hR.treap.ordered hy₁t hy₂t
    have hcτ : c ∈ τ := hτ.ancestor_mem c y₂ hcy₂ hy₂τ
    by_cases hcy₂_eq : c = y₂
    · subst hcy₂_eq
      -- `c = y₂` is an ancestor of `p.2` in `t`, so `maxX A p.2 ≤ maxX A c`.
      have hpri : rightPriority xR A c ≤ rightPriority xR A p.2 :=
        hR.treap.minHeap c p.2 hcy₁
      have hmc_mem : (maxX A c, c) ∈ A := maxX_mem (hR.keys_eq ▸ hy₂t)
      have hmp_mem : (maxX A p.2, p.2) ∈ A := maxX_mem (hR.keys_eq ▸ hy₁t)
      have hmc_le : maxX A c ≤ xR := (hR.in_band _ hmc_mem).2
      have hmp_le : maxX A p.2 ≤ xR := (hR.in_band _ hmp_mem).2
      have hmax_le : maxX A p.2 ≤ maxX A c := by
        unfold rightPriority at hpri; omega
      have hp1_le : p.1 ≤ maxX A c := (le_maxX hp).trans hmax_le
      by_cases hlt : maxX A c < x₀
      · refine ⟨(maxX A c, c), Finset.mem_union_left _ hmc_mem, ?_, ?_, ?_⟩
        · intro h; exact hne2 (congrArg Prod.snd h).symm
        · intro h; exact hlt.ne (congrArg Prod.fst h)
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
      · have heq : maxX A c = x₀ := by omega
        have hqA : (x₀, c) ∈ A := heq ▸ hmc_mem
        obtain ⟨r, hrA, hrp, hrq, hrect⟩ := hA p hp (x₀, c) hqA hne1 hne2
        exact ⟨r, Finset.mem_union_left _ hrA, hrp, hrq, hrect⟩
    · refine ⟨(x₀, c), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hcτ), ?_, ?_, ?_⟩
      · intro h; exact hne1 (congrArg Prod.fst h).symm
      · intro h; exact hcy₂_eq (congrArg Prod.snd h)
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  intro p hp q hq hne1 hne2
  rcases Finset.mem_union.mp hp with hpA | hpC <;>
    rcases Finset.mem_union.mp hq with hqA | hqC
  · obtain ⟨r, hr, hrp, hrq, hrect⟩ := hA p hpA q hqA hne1 hne2
    exact ⟨r, Finset.mem_union_left _ hr, hrp, hrq, hrect⟩
  · exact handlePair p hpA q hqC hne1 hne2
  · obtain ⟨r, hr, hrq, hrp, hrect⟩ := handlePair q hqA p hpC hne1.symm hne2.symm
    refine ⟨r, hr, hrp, hrq, ?_⟩
    exact ⟨by simpa [min_comm] using hrect.1, by simpa [max_comm] using hrect.2.1,
      by simpa [min_comm] using hrect.2.2.1, by simpa [max_comm] using hrect.2.2.2⟩
  · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpC
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hqC
    exact (hne1 rfl).elim

/-- Observation `observation` (`main.tex:401-409`), left side: adding accesses to any top tree
`τ` of `t` along or to the left of the left boundary `xL` preserves arboral satisfaction. -/
theorem observation_addColumn_left {xL xR x₀ : ℕ} {A : Finset (ℕ × ℕ)} {t : BinaryTree ℕ}
    {τ : Finset ℕ} (hA : IsArborallySatisfied A) (hL : IsLeftCongruent xL xR A t)
    (hτ : IsTopTree t τ) (hx₀ : x₀ ≤ xL) :
    IsArborallySatisfied (A ∪ τ.image fun y => (x₀, y)) := by
  set C : Finset (ℕ × ℕ) := τ.image fun y => (x₀, y)
  have handlePair : ∀ p ∈ A, ∀ q ∈ C, p.1 ≠ q.1 → p.2 ≠ q.2 →
      ∃ r ∈ A ∪ C, r ≠ p ∧ r ≠ q ∧ inRect p q r := by
    intro p hp q hq hne1 hne2
    obtain ⟨y₂, hy₂τ, rfl⟩ := Finset.mem_image.mp hq
    have hx₀_le : x₀ ≤ p.1 := hx₀.trans (hL.in_band p hp).1
    have hx₀_lt : x₀ < p.1 := lt_of_le_of_ne hx₀_le hne1.symm
    have hy₁t : p.2 ∈ elements t := by
      rw [hL.keys_eq]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hy₂t : y₂ ∈ elements t := hτ.subset hy₂τ
    obtain ⟨c, _, _, hcy₁, hcy₂, hmin, hmax⟩ := lca_spec hL.treap.ordered hy₁t hy₂t
    have hcτ : c ∈ τ := hτ.ancestor_mem c y₂ hcy₂ hy₂τ
    by_cases hcy₂_eq : c = y₂
    · subst hcy₂_eq
      have hpri : leftPriority xL A c ≤ leftPriority xL A p.2 :=
        hL.treap.minHeap c p.2 hcy₁
      have hmc_mem : (minX A c, c) ∈ A := minX_mem (hL.keys_eq ▸ hy₂t)
      have hmp_mem : (minX A p.2, p.2) ∈ A := minX_mem (hL.keys_eq ▸ hy₁t)
      have hmc_ge : xL ≤ minX A c := (hL.in_band _ hmc_mem).1
      have hmp_ge : xL ≤ minX A p.2 := (hL.in_band _ hmp_mem).1
      have hmin_le : minX A c ≤ minX A p.2 := by
        unfold leftPriority at hpri; omega
      have hle_p1 : minX A c ≤ p.1 := hmin_le.trans (minX_le hp)
      by_cases hlt : x₀ < minX A c
      · refine ⟨(minX A c, c), Finset.mem_union_left _ hmc_mem, ?_, ?_, ?_⟩
        · intro h; exact hne2 (congrArg Prod.snd h).symm
        · intro h; exact hlt.ne' (congrArg Prod.fst h)
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
      · have heq : minX A c = x₀ := by omega
        have hqA : (x₀, c) ∈ A := heq ▸ hmc_mem
        obtain ⟨r, hrA, hrp, hrq, hrect⟩ := hA p hp (x₀, c) hqA hne1 hne2
        exact ⟨r, Finset.mem_union_left _ hrA, hrp, hrq, hrect⟩
    · refine ⟨(x₀, c), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hcτ), ?_, ?_, ?_⟩
      · intro h; exact hne1 (congrArg Prod.fst h).symm
      · intro h; exact hcy₂_eq (congrArg Prod.snd h)
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  intro p hp q hq hne1 hne2
  rcases Finset.mem_union.mp hp with hpA | hpC <;>
    rcases Finset.mem_union.mp hq with hqA | hqC
  · obtain ⟨r, hr, hrp, hrq, hrect⟩ := hA p hpA q hqA hne1 hne2
    exact ⟨r, Finset.mem_union_left _ hr, hrp, hrq, hrect⟩
  · exact handlePair p hpA q hqC hne1 hne2
  · obtain ⟨r, hr, hrq, hrp, hrect⟩ := handlePair q hqA p hpC hne1.symm hne2.symm
    refine ⟨r, hr, hrp, hrq, ?_⟩
    exact ⟨by simpa [min_comm] using hrect.1, by simpa [max_comm] using hrect.2.1,
      by simpa [min_comm] using hrect.2.2.1, by simpa [max_comm] using hrect.2.2.2⟩
  · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpC
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hqC
    exact (hne1 rfl).elim

/-- Observation `observation` (`main.tex:401-403`): given an arborally satisfied set `A` on
columns `[xL, xR]` doubly congruent with `t`, adding a top tree `τ` of `t` at any column
`x₀ ≤ xL` or `x₀ ≥ xR` (in particular `xL - 1`, `xL`, `xR`, or `xR + 1`) yields an arborally
satisfied set. -/
theorem observation {xL xR x₀ : ℕ} {A : Finset (ℕ × ℕ)} {t : BinaryTree ℕ} {τ : Finset ℕ}
    (hA : IsArborallySatisfied A) (hDC : IsDoublyCongruent xL xR A t)
    (hτ : IsTopTree t τ) (hx₀ : x₀ ≤ xL ∨ xR ≤ x₀) :
    IsArborallySatisfied (A ∪ τ.image fun y => (x₀, y)) :=
  hx₀.elim (observation_addColumn_left hA hDC.1 hτ) (observation_addColumn_right hA hDC.2 hτ)

end TreapsAndCongruence

/-! ### Unconditional proof of Demaine et al.'s geometric-to-BST simulation theorem -/

section DemaineSimulation

/-- Keys accessed in column `t` of point set `P` inside `Fin n`. -/
private def colKeys (P : Finset (ℕ × ℕ)) (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun y => (t, y.val) ∈ P

/-- Next access time `≥ t` of key `y` in `P` within `[0, n)`, or `n` if never accessed again. -/
private def nextAccess (P : Finset (ℕ × ℕ)) (n t : ℕ) (y : Fin n) : ℕ :=
  let S := (Finset.range n).filter fun s => t ≤ s ∧ (s, y.val) ∈ P
  if h : S.Nonempty then S.min' h else n

private theorem nextAccess_le_n (P : Finset (ℕ × ℕ)) (n t : ℕ) (y : Fin n) :
    nextAccess P n t y ≤ n := by
  unfold nextAccess
  dsimp only
  split_ifs with h
  · exact (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).le
  · exact le_rfl

private theorem nextAccess_ge (P : Finset (ℕ × ℕ)) (n t : ℕ) (ht : t ≤ n) (y : Fin n) :
    t ≤ nextAccess P n t y := by
  unfold nextAccess
  dsimp only
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1
  · exact ht

private theorem nextAccess_mem_of_lt {P : Finset (ℕ × ℕ)} {n t : ℕ} {y : Fin n}
    (h : nextAccess P n t y < n) : (nextAccess P n t y, y.val) ∈ P := by
  unfold nextAccess at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with hne
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.2
  · exact (lt_irrefl _ h).elim

private theorem nextAccess_le_of_mem {P : Finset (ℕ × ℕ)} {n t s : ℕ} {y : Fin n}
    (hs : s < n) (hts : t ≤ s) (hmem : (s, y.val) ∈ P) : nextAccess P n t y ≤ s := by
  unfold nextAccess
  dsimp only
  have hmemS : s ∈ (Finset.range n).filter fun s => t ≤ s ∧ (s, y.val) ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hts, hmem⟩
  have hne : ((Finset.range n).filter fun s => t ≤ s ∧ (s, y.val) ∈ P).Nonempty := ⟨s, hmemS⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ s hmemS

private theorem nextAccess_eq_t_iff {P : Finset (ℕ × ℕ)} {n t : ℕ} (ht : t < n) (y : Fin n) :
    nextAccess P n t y = t ↔ y ∈ colKeys P n t := by
  simp only [colKeys, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro heq
    have hlt : nextAccess P n t y < n := by omega
    simpa [heq] using nextAccess_mem_of_lt hlt
  · intro hmem
    exact le_antisymm (nextAccess_le_of_mem ht le_rfl hmem) (nextAccess_ge P n t ht.le y)

private theorem nextAccess_succ_eq_of_notMem {P : Finset (ℕ × ℕ)} {n t : ℕ} {y : Fin n}
    (hy : y ∉ colKeys P n t) : nextAccess P n (t + 1) y = nextAccess P n t y := by
  have hy' : (t, y.val) ∉ P := by simpa [colKeys] using hy
  have hfilt : ((Finset.range n).filter fun s => t + 1 ≤ s ∧ (s, y.val) ∈ P) =
      ((Finset.range n).filter fun s => t ≤ s ∧ (s, y.val) ∈ P) := by
    ext s
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hs, hts, hm⟩; exact ⟨hs, by omega, hm⟩
    · rintro ⟨hs, hts, hm⟩
      refine ⟨hs, ?_, hm⟩
      by_cases hst : s = t
      · subst hst; exact (hy' hm).elim
      · omega
  unfold nextAccess
  simp only [hfilt]

/-- Key Demaine et al. (2009) boundary-priority lemma: if `U` is a non-empty interval of keys
disjoint from column `t` bounded on the right by `w ∈ colKeys P n t`, then `w`'s next access
time after `t` is at most the minimum next access time of `U` after `t`. -/
private theorem boundary_nextAccess_le_right {P : Finset (ℕ × ℕ)} {n t : ℕ}
    (hP : IsArborallySatisfied P) (ht : t < n)
    {U : Finset (Fin n)} {w : Fin n} (hw : w ∈ colKeys P n t)
    (hdisj : Disjoint U (colKeys P n t))
    (hU_lt : ∀ z ∈ U, z < w)
    (hU_conv : ∀ z ∈ U, ∀ y : Fin n, z < y → y < w → y ∈ U) :
    ∀ z ∈ U, nextAccess P n (t + 1) w ≤ nextAccess P n (t + 1) z := by
  intro z₀ hz₀
  have hne : U.Nonempty := ⟨z₀, hz₀⟩
  obtain ⟨r₀, hr₀U, hr₀min⟩ := U.exists_min_image (nextAccess P n (t + 1)) hne
  set t₁ := nextAccess P n (t + 1) r₀
  suffices h : nextAccess P n (t + 1) w ≤ t₁ from h.trans (hr₀min z₀ hz₀)
  by_cases ht₁ : t₁ < n
  · set M := U.filter fun u => nextAccess P n (t + 1) u = t₁
    have hMne : M.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀U, rfl⟩⟩
    set r := M.max' hMne
    have hrM : r ∈ M := Finset.max'_mem M hMne
    obtain ⟨hrU, hrt₁⟩ := Finset.mem_filter.mp hrM
    have hr_mem : (t₁, r.val) ∈ P := hrt₁ ▸ nextAccess_mem_of_lt (hrt₁.symm ▸ ht₁)
    have hw_mem : (t, w.val) ∈ P := (Finset.mem_filter.mp hw).2
    have ht_lt_t₁ : t < t₁ := by
      have := nextAccess_ge P n (t + 1) ht r₀
      omega
    have hr_lt_w : r.val < w.val := hU_lt r hrU
    obtain ⟨q, hqP, hqr, hqw, hrect⟩ :=
      hP (t, w.val) hw_mem (t₁, r.val) hr_mem ht_lt_t₁.ne hr_lt_w.ne'
    have hq1_lo : t ≤ q.1 := by simpa [inRect, min_eq_left ht_lt_t₁.le] using hrect.1
    have hq1_hi : q.1 ≤ t₁ := by simpa [inRect, max_eq_right ht_lt_t₁.le] using hrect.2.1
    have hq2_lo : r.val ≤ q.2 := by simpa [inRect, min_eq_right hr_lt_w.le] using hrect.2.2.1
    have hq2_hi : q.2 ≤ w.val := by simpa [inRect, max_eq_left hr_lt_w.le] using hrect.2.2.2
    have hq2_lt : q.2 < n := lt_of_le_of_lt hq2_hi w.isLt
    let y : Fin n := ⟨q.2, hq2_lt⟩
    by_cases hyw : y = w
    · have hq1_ne_t : q.1 ≠ t := by
        intro h
        apply hqr
        exact Prod.ext h (congrArg Fin.val hyw)
      have hq_mem : (q.1, w.val) ∈ P := by
        have : q = (q.1, w.val) := Prod.ext rfl (congrArg Fin.val hyw)
        exact this ▸ hqP
      exact (nextAccess_le_of_mem (lt_of_le_of_lt hq1_hi ht₁) (by omega) hq_mem).trans hq1_hi
    · have hy_lt_w : y < w := show y.val < w.val from
        lt_of_le_of_ne hq2_hi (fun h => hyw (Fin.ext h))
      have hyU : y ∈ U := by
        by_cases hyr : r = y
        · exact hyr ▸ hrU
        · exact hU_conv r hrU y
            (show r.val < y.val from lt_of_le_of_ne hq2_lo (fun h => hyr (Fin.ext h))) hy_lt_w
      have hq1_ne_t : q.1 ≠ t := by
        intro h
        have hycol : y ∈ colKeys P n t := by
          simp only [colKeys, Finset.mem_filter, Finset.mem_univ, true_and]
          have : q = (t, y.val) := Prod.ext h rfl
          exact this ▸ hqP
        exact Finset.disjoint_left.mp hdisj hyU hycol
      have hny_le : nextAccess P n (t + 1) y ≤ q.1 :=
        nextAccess_le_of_mem (lt_of_le_of_lt hq1_hi ht₁) (by omega) (by exact hqP)
      have hny_ge : t₁ ≤ nextAccess P n (t + 1) y := hr₀min y hyU
      have hny_eq : nextAccess P n (t + 1) y = t₁ := le_antisymm (hny_le.trans hq1_hi) hny_ge
      have hq1_eq : q.1 = t₁ := le_antisymm hq1_hi (hny_ge.trans hny_le)
      have hyM : y ∈ M := Finset.mem_filter.mpr ⟨hyU, hny_eq⟩
      have hy_le_r : y ≤ r := Finset.le_max' M y hyM
      have hy_eq_r : y.val = r.val := le_antisymm hy_le_r hq2_lo
      exact (hqw (Prod.ext hq1_eq hy_eq_r)).elim
  · have ht₁_eq : t₁ = n := le_antisymm (nextAccess_le_n P n (t + 1) r₀) (le_of_not_gt ht₁)
    rw [ht₁_eq]
    exact nextAccess_le_n P n (t + 1) w

/-- Symmetric left-boundary version of `boundary_nextAccess_le_right`. -/
private theorem boundary_nextAccess_le_left {P : Finset (ℕ × ℕ)} {n t : ℕ}
    (hP : IsArborallySatisfied P) (ht : t < n)
    {U : Finset (Fin n)} {w : Fin n} (hw : w ∈ colKeys P n t)
    (hdisj : Disjoint U (colKeys P n t))
    (hU_gt : ∀ z ∈ U, w < z)
    (hU_conv : ∀ z ∈ U, ∀ y : Fin n, w < y → y < z → y ∈ U) :
    ∀ z ∈ U, nextAccess P n (t + 1) w ≤ nextAccess P n (t + 1) z := by
  intro z₀ hz₀
  have hne : U.Nonempty := ⟨z₀, hz₀⟩
  obtain ⟨r₀, hr₀U, hr₀min⟩ := U.exists_min_image (nextAccess P n (t + 1)) hne
  set t₁ := nextAccess P n (t + 1) r₀
  suffices h : nextAccess P n (t + 1) w ≤ t₁ from h.trans (hr₀min z₀ hz₀)
  by_cases ht₁ : t₁ < n
  · set M := U.filter fun u => nextAccess P n (t + 1) u = t₁
    have hMne : M.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀U, rfl⟩⟩
    set r := M.min' hMne
    have hrM : r ∈ M := Finset.min'_mem M hMne
    obtain ⟨hrU, hrt₁⟩ := Finset.mem_filter.mp hrM
    have hr_mem : (t₁, r.val) ∈ P := hrt₁ ▸ nextAccess_mem_of_lt (hrt₁.symm ▸ ht₁)
    have hw_mem : (t, w.val) ∈ P := (Finset.mem_filter.mp hw).2
    have ht_lt_t₁ : t < t₁ := by
      have := nextAccess_ge P n (t + 1) ht r₀; omega
    have hw_lt_r : w.val < r.val := hU_gt r hrU
    obtain ⟨q, hqP, hqw, hqr, hrect⟩ :=
      hP (t, w.val) hw_mem (t₁, r.val) hr_mem ht_lt_t₁.ne hw_lt_r.ne
    have hq1_lo : t ≤ q.1 := by simpa [inRect, min_eq_left ht_lt_t₁.le] using hrect.1
    have hq1_hi : q.1 ≤ t₁ := by simpa [inRect, max_eq_right ht_lt_t₁.le] using hrect.2.1
    have hq2_lo : w.val ≤ q.2 := by simpa [inRect, min_eq_left hw_lt_r.le] using hrect.2.2.1
    have hq2_hi : q.2 ≤ r.val := by simpa [inRect, max_eq_right hw_lt_r.le] using hrect.2.2.2
    have hq2_lt : q.2 < n := lt_of_le_of_lt hq2_hi r.isLt
    let y : Fin n := ⟨q.2, hq2_lt⟩
    by_cases hyw : y = w
    · have hq1_ne_t : q.1 ≠ t := by
        intro h; exact hqw (Prod.ext h (congrArg Fin.val hyw))
      have hq_mem : (q.1, w.val) ∈ P := by
        have : q = (q.1, w.val) := Prod.ext rfl (congrArg Fin.val hyw)
        exact this ▸ hqP
      exact (nextAccess_le_of_mem (lt_of_le_of_lt hq1_hi ht₁) (by omega) hq_mem).trans hq1_hi
    · have hw_lt_y : w < y := show w.val < y.val from
        lt_of_le_of_ne hq2_lo (fun h => hyw (Fin.ext h.symm))
      have hyU : y ∈ U := by
        by_cases hyr : y = r
        · exact hyr ▸ hrU
        · exact hU_conv r hrU y hw_lt_y
            (show y.val < r.val from lt_of_le_of_ne hq2_hi (fun h => hyr (Fin.ext h)))
      have hq1_ne_t : q.1 ≠ t := by
        intro h
        have hycol : y ∈ colKeys P n t := by
          simp only [colKeys, Finset.mem_filter, Finset.mem_univ, true_and]
          have : q = (t, y.val) := Prod.ext h rfl
          exact this ▸ hqP
        exact Finset.disjoint_left.mp hdisj hyU hycol
      have hny_le : nextAccess P n (t + 1) y ≤ q.1 :=
        nextAccess_le_of_mem (lt_of_le_of_lt hq1_hi ht₁) (by omega) hqP
      have hny_ge : t₁ ≤ nextAccess P n (t + 1) y := hr₀min y hyU
      have hny_eq : nextAccess P n (t + 1) y = t₁ := le_antisymm (hny_le.trans hq1_hi) hny_ge
      have hq1_eq : q.1 = t₁ := le_antisymm hq1_hi (hny_ge.trans hny_le)
      have hyM : y ∈ M := Finset.mem_filter.mpr ⟨hyU, hny_eq⟩
      have hr_le_y : r ≤ y := Finset.min'_le M y hyM
      have hy_eq_r : y.val = r.val := le_antisymm hq2_hi hr_le_y
      exact (hqr (Prod.ext hq1_eq hy_eq_r)).elim
  · have ht₁_eq : t₁ = n := le_antisymm (nextAccess_le_n P n (t + 1) r₀) (le_of_not_gt ht₁)
    rw [ht₁_eq]
    exact nextAccess_le_n P n (t + 1) w

/-- In an ordered BST `T` with elements `Finset.univ` and top tree `S`, every hanging subtree
`h ∈ hangingSubtrees T S` is order-convex with respect to `S` (no key outside `elements h`
can lie strictly between two keys of `elements h`, and no key of `S` lies inside `elements h`). -/
private theorem hangingSubtree_interval_props {α : Type*} [LinearOrder α]
    {T : BinaryTree α} {S : Finset α} (hT : Ordered T) (hS : IsTopTree T S) :
    ∀ h ∈ hangingSubtrees T S,
      ∀ x ∈ elements h, ∀ y ∈ elements T,
        (∀ s ∈ S, (x < s ↔ y < s) ∧ (s < x ↔ s < y)) → y ∈ elements h := by
  induction T generalizing S with
  | nil => intro h hm; simp [hangingSubtrees_nil] at hm
  | node a l r ihl ihr =>
    intro h hm x hx y hy hsame
    rw [hangingSubtrees_node] at hm
    split_ifs at hm with ha
    · have hSl : IsTopTree l (S ∩ elements l) := hS.left
      have hSr : IsTopTree r (S ∩ elements r) := hS.right
      have hsame_a := hsame a ha
      rcases List.mem_append.mp hm with hml | hmr
      · have hxl : x ∈ elements l := elements_subset_of_mem_hangingSubtrees hml hx
        have hxa : x < a := hT.2.2.1 x hxl
        have hya : y < a := hsame_a.1.mp hxa
        have hyl : y ∈ elements l := by
          rcases mem_elements_node.mp hy with rfl | hyl | hyr
          · exact (lt_irrefl _ hya).elim
          · exact hyl
          · exact (lt_asymm hya (hT.2.2.2 _ hyr)).elim
        rw [← hangingSubtrees_inter_elements] at hml
        exact ihl hT.1 hSl h hml x hx y hyl fun s hs => hsame s (Finset.mem_inter.mp hs).1
      · have hxr : x ∈ elements r := elements_subset_of_mem_hangingSubtrees hmr hx
        have hax : a < x := hT.2.2.2 x hxr
        have hay : a < y := hsame_a.2.mp hax
        have hyr : y ∈ elements r := by
          rcases mem_elements_node.mp hy with rfl | hyl | hyr
          · exact (lt_irrefl _ hay).elim
          · exact (lt_asymm hay (hT.2.2.1 _ hyl)).elim
          · exact hyr
        rw [← hangingSubtrees_inter_elements] at hmr
        exact ihr hT.2.1 hSr h hmr x hx y hyr fun s hs => hsame s (Finset.mem_inter.mp hs).1
    · simp only [List.mem_singleton] at hm
      exact hm ▸ hy

/-- Every key outside a hanging subtree of an ordered BST lies strictly to one side of it. -/
private theorem hangingSubtree_side_of_notMem {α : Type*} [LinearOrder α]
    {T : BinaryTree α} {S : Finset α} (hT : Ordered T)
    {h' : BinaryTree α} (hm' : h' ∈ hangingSubtrees T S)
    {s' : α} (hs' : s' ∈ elements T) (hs'not : s' ∉ elements h') :
    (∀ z ∈ elements h', z < s') ∨ (∀ z ∈ elements h', s' < z) := by
  induction T with
  | nil => simp [hangingSubtrees_nil] at hm'
  | node r lt rt ihl ihr =>
    rw [hangingSubtrees_node] at hm'
    split_ifs at hm'
    · rcases List.mem_append.mp hm' with hml | hmr
      · rcases mem_elements_node.mp hs' with rfl | hsl | hsr
        · exact Or.inl fun z hz => hT.2.2.1 z (elements_subset_of_mem_hangingSubtrees hml hz)
        · exact ihl hT.1 hml hsl
        · exact Or.inl fun z hz =>
            (hT.2.2.1 z (elements_subset_of_mem_hangingSubtrees hml hz)).trans (hT.2.2.2 s' hsr)
      · rcases mem_elements_node.mp hs' with rfl | hsl | hsr
        · exact Or.inr fun z hz => hT.2.2.2 z (elements_subset_of_mem_hangingSubtrees hmr hz)
        · exact Or.inr fun z hz =>
            (hT.2.2.1 s' hsl).trans (hT.2.2.2 z (elements_subset_of_mem_hangingSubtrees hmr hz))
        · exact ihr hT.2.1 hmr hsr
    · simp only [List.mem_singleton] at hm'
      exact (hs'not (hm' ▸ hs')).elim

/-- Construct a replacement treap on top-tree keys `S` (with priorities `pri`) preserving a
family of hanging subtrees `H` in their exact key intervals. -/
private theorem exists_rebuilt_treap {n : ℕ} (pri : Fin n → ℕ)
    (T : BinaryTree (Fin n)) (S : Finset (Fin n))
    (hT : Ordered T) (hTel : elements T = Finset.univ) (hS : IsTopTree T S)
    (hH_pri : ∀ h ∈ hangingSubtrees T S, IsTreap pri h)
    (hbound_R : ∀ h ∈ hangingSubtrees T S, ∀ w ∈ S,
      (∀ z ∈ elements h, z < w) →
      (∀ z ∈ elements h, ∀ s ∈ S, ¬(z < s ∧ s < w)) →
      ∀ z ∈ elements h, pri w ≤ pri z)
    (hbound_L : ∀ h ∈ hangingSubtrees T S, ∀ w ∈ S,
      (∀ z ∈ elements h, w < z) →
      (∀ z ∈ elements h, ∀ s ∈ S, ¬(w < s ∧ s < z)) →
      ∀ z ∈ elements h, pri w ≤ pri z) :
    ∃ T' : BinaryTree (Fin n),
      elements T' = Finset.univ ∧
      IsTopTree T' S ∧
      (hangingSubtrees T' S).toFinset = (hangingSubtrees T S).toFinset ∧
      IsTreap pri T' := by
  -- Build by strong induction on the subset `K ⊆ S` inside an open interval `(lo?, hi?)`!
  -- Predicate for keys in `(lo?, hi?)`:
  let inInt (lo? hi? : Option (Fin n)) (x : Fin n) : Prop :=
    (∀ a, lo? = some a → a < x) ∧ (∀ b, hi? = some b → x < b)
  have build : ∀ (k : ℕ) (lo? hi? : Option (Fin n)),
      (∀ a, lo? = some a → a ∈ S) →
      (∀ b, hi? = some b → b ∈ S) →
      (∀ a b, lo? = some a → hi? = some b → a < b) →
      (S.filter fun x => inInt lo? hi? x).card ≤ k →
      ∃ U : BinaryTree (Fin n),
        (∀ x, x ∈ elements U ↔ inInt lo? hi? x) ∧
        Ordered U ∧
        IsTopTree U (S.filter fun x => inInt lo? hi? x) ∧
        (∀ h, h ∈ hangingSubtrees U S ↔
          h ∈ hangingSubtrees T S ∧ ∀ x ∈ elements h, inInt lo? hi? x) ∧
        IsTreap pri U ∧
        (∀ a, lo? = some a → (∀ s ∈ S, ¬(a < s ∧ ∀ b, hi? = some b → s < b)) →
          ∀ x ∈ elements U, pri a ≤ pri x) ∧
        (∀ b, hi? = some b → (∀ s ∈ S, ¬((∀ a, lo? = some a → a < s) ∧ s < b)) →
          ∀ x ∈ elements U, pri b ≤ pri x) := by
    intro k
    induction k with
    | zero =>
      intro lo? hi? hloS hhiS hlo_lt hk
      have hKempty : S.filter (fun x => inInt lo? hi? x) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      have hnoS : ∀ s ∈ S, ¬ inInt lo? hi? s := by
        intro s hs hI
        have : s ∈ S.filter (fun x => inInt lo? hi? x) := Finset.mem_filter.mpr ⟨hs, hI⟩
        rw [hKempty] at this; exact Finset.notMem_empty _ this
      -- Either no element of `Fin n` is in `(lo?, hi?)`, or there is a unique hanging subtree `h`!
      by_cases hex : ∃ x : Fin n, inInt lo? hi? x
      · obtain ⟨x₀, hx₀⟩ := hex
        have hx₀_notS : x₀ ∉ S := fun hs => hnoS x₀ hs hx₀
        obtain ⟨h, hh, hx₀h⟩ :=
          exists_mem_hangingSubtrees_of_notMem (hTel.symm ▸ Finset.mem_univ x₀) hx₀_notS
        have hdisj_h : Disjoint (elements h) S :=
          disjoint_of_mem_hangingSubtrees (by rwa [Finset.inter_eq_left.mpr hS.subset]) hh
        have hel_h : ∀ x, x ∈ elements h ↔ inInt lo? hi? x := by
          intro x
          constructor
          · intro hxh
            -- Every key of `h` lies on the same side of every `s ∈ S` as `x₀`!
            have hsame : ∀ s ∈ S, (x₀ < s ↔ x < s) ∧ (s < x₀ ↔ s < x) := by
              intro s hs
              have hs_not : s ∉ elements h := Finset.disjoint_right.mp hdisj_h hs
              have hside :=
                hangingSubtree_side_of_notMem hT hh (hTel.symm ▸ Finset.mem_univ s) hs_not
              rcases hside with hlt | hgt
              · exact ⟨⟨fun _ => hlt x hxh, fun _ => hlt x₀ hx₀h⟩,
                  ⟨fun h1 => (lt_asymm h1 (hlt x₀ hx₀h)).elim,
                   fun h1 => (lt_asymm h1 (hlt x hxh)).elim⟩⟩
              · exact ⟨⟨fun h1 => (lt_asymm h1 (hgt x₀ hx₀h)).elim,
                  fun h1 => (lt_asymm h1 (hgt x hxh)).elim⟩,
                  ⟨fun _ => hgt x hxh, fun _ => hgt x₀ hx₀h⟩⟩
            exact ⟨fun a ha => (hsame a (hloS a ha)).2.mp (hx₀.1 a ha),
                   fun b hb => (hsame b (hhiS b hb)).1.mp (hx₀.2 b hb)⟩
          · intro hIx
            refine hangingSubtree_interval_props hT hS h hh x₀ hx₀h x
              (hTel.symm ▸ Finset.mem_univ x) ?_
            intro s hs
            -- Since `s ∉ inInt lo? hi?`, either `s ≤ lo` or `hi ≤ s`!
            have hnot := hnoS s hs
            unfold inInt at hnot hx₀ hIx
            push Not at hnot
            by_cases h1 : ∃ a, lo? = some a ∧ s ≤ a
            · obtain ⟨a, ha, hsa⟩ := h1
              have hax₀ := hx₀.1 a ha
              have hax := hIx.1 a ha
              exact ⟨⟨fun h => (lt_asymm h (hsa.trans_lt hax₀)).elim,
                fun h => (lt_asymm h (hsa.trans_lt hax)).elim⟩,
                ⟨fun _ => hsa.trans_lt hax, fun _ => hsa.trans_lt hax₀⟩⟩
            · push Not at h1
              have hlo_lt_s : ∀ a, lo? = some a → a < s := h1
              obtain ⟨b, hb, hbs⟩ := hnot hlo_lt_s
              have hx₀b := hx₀.2 b hb
              have hxb := hIx.2 b hb
              exact ⟨⟨fun _ => hxb.trans_le hbs, fun _ => hx₀b.trans_le hbs⟩,
                ⟨fun h => (lt_asymm h (hx₀b.trans_le hbs)).elim,
                 fun h => (lt_asymm h (hxb.trans_le hbs)).elim⟩⟩
        have hh_hang : hangingSubtrees h S = [h] := by
          cases hh_eq : h with
          | nil => exact (ne_nil_of_mem_hangingSubtrees hh hh_eq).elim
          | node a l r =>
            have ha : a ∉ S := fun haS =>
              Finset.disjoint_left.mp hdisj_h (by simp [hh_eq]) haS
            simp [hangingSubtrees_node, ha]
        refine ⟨h, hel_h, ordered_of_mem_hangingSubtrees hT hh,
          by rw [hKempty]; exact isTopTree_empty h, ?_, hH_pri h hh, ?_, ?_⟩
        · intro h'
          rw [hh_hang, List.mem_singleton]
          constructor
          · rintro rfl; exact ⟨hh, fun x hx => (hel_h x).mp hx⟩
          · rintro ⟨hh', hI'⟩
            -- Both `h` and `h'` are hanging subtrees of `T` containing `x₀`, so `h' = h`!
            have hne' : h' ≠ .nil := ne_nil_of_mem_hangingSubtrees hh'
            cases h'_eq : h' with
            | nil => exact (hne' h'_eq).elim
            | node r' l' r'' =>
              have hr'_in_h : r' ∈ elements h := (hel_h r').mpr (hI' r' (by simp [h'_eq]))
              -- Unique hanging subtree containing `r'` in `T`:
              have huniq : ∀ (t : BinaryTree (Fin n)), Ordered t →
                  ∀ h₁ ∈ hangingSubtrees t S, ∀ h₂ ∈ hangingSubtrees t S,
                    (∃ z, z ∈ elements h₁ ∧ z ∈ elements h₂) → h₁ = h₂ := by
                intro t
                induction t with
                | nil => intro _ _ hm; simp [hangingSubtrees_nil] at hm
                | node a l r ihl ihr =>
                  intro ho' h₁ hm₁ h₂ hm₂ ⟨z, hz₁, hz₂⟩
                  rw [hangingSubtrees_node] at hm₁ hm₂
                  split_ifs at hm₁ hm₂
                  · rcases List.mem_append.mp hm₁ with h1l | h1r <;>
                      rcases List.mem_append.mp hm₂ with h2l | h2r
                    · exact ihl ho'.1 h₁ h1l h₂ h2l ⟨z, hz₁, hz₂⟩
                    · exact (lt_asymm
                        (ho'.2.2.1 z (elements_subset_of_mem_hangingSubtrees h1l hz₁))
                        (ho'.2.2.2 z (elements_subset_of_mem_hangingSubtrees h2r hz₂))).elim
                    · exact (lt_asymm
                        (ho'.2.2.1 z (elements_subset_of_mem_hangingSubtrees h2l hz₂))
                        (ho'.2.2.2 z (elements_subset_of_mem_hangingSubtrees h1r hz₁))).elim
                    · exact ihr ho'.2.1 h₁ h1r h₂ h2r ⟨z, hz₁, hz₂⟩
                  · simp only [List.mem_singleton] at hm₁ hm₂; rw [hm₁, hm₂]
              rw [← h'_eq]
              exact huniq T hT h' hh' h hh ⟨r', by simp [h'_eq], hr'_in_h⟩
        · intro a ha _ x hx
          refine hbound_L h hh a (hloS a ha)
            (fun z hz => ((hel_h z).mp hz).1 a ha)
            (fun z hz s hs ⟨has, hsz⟩ => hnoS s hs
              ⟨fun a' ha' => by
                have : a' = a := Option.some.inj (ha'.symm.trans ha)
                exact this ▸ has,
               fun b hb => hsz.trans (((hel_h z).mp hz).2 b hb)⟩)
            x hx
        · intro b hb _ x hx
          refine hbound_R h hh b (hhiS b hb)
            (fun z hz => ((hel_h z).mp hz).2 b hb)
            (fun z hz s hs ⟨hzs, hsb⟩ => hnoS s hs
              ⟨fun a ha => (((hel_h z).mp hz).1 a ha).trans hzs,
               fun b' hb' => by
                have : b' = b := Option.some.inj (hb'.symm.trans hb)
                exact this ▸ hsb⟩)
            x hx
      · -- Empty interval: return `.nil`!
        push Not at hex
        refine ⟨.nil, fun x => by simp [elements, hex x], trivial,
          by rw [hKempty]; exact isTopTree_empty .nil, ?_,
          ⟨trivial, fun _ _ h => ((isAncestor_nil _ _).mp h).elim⟩,
          fun _ _ _ x hx => by simp [elements] at hx,
          fun _ _ _ x hx => by simp [elements] at hx⟩
        intro h'
        simp only [hangingSubtrees_nil, List.not_mem_nil, false_iff, not_and]
        intro hh' hI'
        cases h'_eq : h' with
        | nil => exact ne_nil_of_mem_hangingSubtrees hh' h'_eq
        | node r' _ _ => exact hex r' (hI' r' (by simp [h'_eq]))
    | succ k ih =>
      intro lo? hi? hloS hhiS hlo_lt hk
      set K := S.filter fun x => inInt lo? hi? x
      by_cases hKne : K.Nonempty
      · obtain ⟨a, haK, hamin⟩ := K.exists_min_image pri hKne
        obtain ⟨haS, haI⟩ := Finset.mem_filter.mp haK
        have hKL_lt : (S.filter fun x => inInt lo? (some a) x).card ≤ k := by
          have hss : (S.filter fun x => inInt lo? (some a) x) ⊂ K := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro x hx
              obtain ⟨hxS, hxl, hxa⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hxS, hxl, fun b hb => (hxa a rfl).trans (haI.2 b hb)⟩
            · intro heq
              have : a ∈ S.filter (fun x => inInt lo? (some a) x) := heq.symm ▸ haK
              exact lt_irrefl _ ((Finset.mem_filter.mp this).2.2 a rfl)
          have := Finset.card_lt_card hss
          omega
        have hKR_lt : (S.filter fun x => inInt (some a) hi? x).card ≤ k := by
          have hss : (S.filter fun x => inInt (some a) hi? x) ⊂ K := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro x hx
              obtain ⟨hxS, hax, hxr⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hxS, fun c hc => (haI.1 c hc).trans (hax a rfl), hxr⟩
            · intro heq
              have : a ∈ S.filter (fun x => inInt (some a) hi? x) := heq.symm ▸ haK
              exact lt_irrefl _ ((Finset.mem_filter.mp this).2.1 a rfl)
          have := Finset.card_lt_card hss
          omega
        obtain ⟨L, hLel, hLo, hLtop, hLhang, hLtreap, _, _⟩ :=
          ih lo? (some a) hloS (fun b hb => (Option.some.inj hb) ▸ haS)
            (fun c b hc hb => (Option.some.inj hb) ▸ haI.1 c hc) hKL_lt
        obtain ⟨R, hRel, hRo, hRtop, hRhang, hRtreap, _, _⟩ :=
          ih (some a) hi? (fun c hc => (Option.some.inj hc) ▸ haS) hhiS
            (fun c b hc hb => (Option.some.inj hc) ▸ haI.2 b hb) hKR_lt
        have hel_node : ∀ x, x ∈ elements (.node a L R) ↔ inInt lo? hi? x := by
          intro x
          simp only [mem_elements_node, hLel, hRel]
          constructor
          · rintro (rfl | ⟨hxl, hxa⟩ | ⟨hax, hxr⟩)
            · exact haI
            · exact ⟨hxl, fun b hb => (hxa a rfl).trans (haI.2 b hb)⟩
            · exact ⟨fun c hc => (haI.1 c hc).trans (hax a rfl), hxr⟩
          · intro ⟨hxl, hxr⟩
            rcases lt_trichotomy x a with hlt | rfl | hgt
            · exact Or.inr (Or.inl ⟨hxl, fun b hb => (Option.some.inj hb) ▸ hlt⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨fun c hc => (Option.some.inj hc) ▸ hgt, hxr⟩)
        have ho_node : Ordered (.node a L R) :=
          ⟨hLo, hRo, fun x hx => ((hLel x).mp hx).2 a rfl, fun x hx => ((hRel x).mp hx).1 a rfl⟩
        have htop_node : IsTopTree (.node a L R) K := by
          refine ⟨fun x hx => (hel_node x).mpr (Finset.mem_filter.mp hx).2, fun x y hxy hyK => ?_⟩
          rw [isAncestor_node] at hxy
          rcases hxy with ⟨rfl, _⟩ | hxy | hxy
          · exact haK
          · have hyL : y ∈ S.filter (fun z => inInt lo? (some a) z) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyK).1, (hLel y).mp hxy.mem_right⟩
            have hxL := hLtop.ancestor_mem x y hxy hyL
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxL).1,
              (hel_node x).mp (mem_elements_node.mpr (Or.inr (Or.inl hxy.mem_left)))⟩
          · have hyR : y ∈ S.filter (fun z => inInt (some a) hi? z) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyK).1, (hRel y).mp hxy.mem_right⟩
            have hxR := hRtop.ancestor_mem x y hxy hyR
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxR).1,
              (hel_node x).mp (mem_elements_node.mpr (Or.inr (Or.inr hxy.mem_left)))⟩
        have hhang_node : ∀ h, h ∈ hangingSubtrees (.node a L R) S ↔
            h ∈ hangingSubtrees T S ∧ ∀ x ∈ elements h, inInt lo? hi? x := by
          intro h
          simp only [hangingSubtrees_node, haS, ↓reduceIte, List.mem_append, hLhang, hRhang]
          constructor
          · rintro (⟨hh, hI⟩ | ⟨hh, hI⟩)
            · exact ⟨hh, fun x hx =>
                ⟨(hI x hx).1, fun b hb => ((hI x hx).2 a rfl).trans (haI.2 b hb)⟩⟩
            · exact ⟨hh, fun x hx =>
                ⟨fun c hc => (haI.1 c hc).trans ((hI x hx).1 a rfl), (hI x hx).2⟩⟩
          · rintro ⟨hh, hI⟩
            have hdisj_h : Disjoint (elements h) S :=
              disjoint_of_mem_hangingSubtrees (by rwa [Finset.inter_eq_left.mpr hS.subset]) hh
            have hside := hangingSubtree_side_of_notMem hT hh
              (hTel.symm ▸ Finset.mem_univ a) (Finset.disjoint_right.mp hdisj_h haS)
            rcases hside with hlt | hgt
            · exact Or.inl ⟨hh, fun x hx =>
                ⟨(hI x hx).1, fun b hb => (Option.some.inj hb) ▸ hlt x hx⟩⟩
            · exact Or.inr ⟨hh, fun x hx =>
                ⟨fun c hc => (Option.some.inj hc) ▸ hgt x hx, (hI x hx).2⟩⟩
        -- Prove `∀ x ∈ elements (.node a L R), pri a ≤ pri x`:
        have hpri_root : ∀ x ∈ elements (.node a L R), pri a ≤ pri x := by
          intro x hx
          by_cases hxS : x ∈ S
          · exact hamin x (Finset.mem_filter.mpr ⟨hxS, (hel_node x).mp hx⟩)
          · obtain ⟨h, hhU, hxh⟩ := exists_mem_hangingSubtrees_of_notMem hx hxS
            obtain ⟨hhT, hIh⟩ := (hhang_node h).mp hhU
            have hdisj_h : Disjoint (elements h) S :=
              disjoint_of_mem_hangingSubtrees (by rwa [Finset.inter_eq_left.mpr hS.subset]) hhT
            by_cases hxa : x < a
            · have hall_lt_a : ∀ z ∈ elements h, z < a := by
                intro z hz
                simp only [hangingSubtrees_node, haS, ↓reduceIte, List.mem_append] at hhU
                rcases hhU with hhL | hhR
                · exact ((hLel z).mp (elements_subset_of_mem_hangingSubtrees hhL hz)).2 a rfl
                · have hax : a < x :=
                    ((hRel x).mp (elements_subset_of_mem_hangingSubtrees hhR hxh)).1 a rfl
                  exact (lt_asymm hxa hax).elim
              set W := K.filter fun w => ∀ z ∈ elements h, z < w
              have hWne : W.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haK, hall_lt_a⟩⟩
              set w := W.min' hWne
              obtain ⟨hwK, hw_gt⟩ := Finset.mem_filter.mp (Finset.min'_mem W hWne)
              obtain ⟨hwS, hwI⟩ := Finset.mem_filter.mp hwK
              have hno_between : ∀ z ∈ elements h, ∀ s ∈ S, ¬(z < s ∧ s < w) := by
                intro z hz s hs ⟨hzs, hsw⟩
                have hsK : s ∈ K := Finset.mem_filter.mpr ⟨hs,
                  fun c hc => ((hIh z hz).1 c hc).trans hzs,
                  fun b hb => hsw.trans (hwI.2 b hb)⟩
                have hs_gt : ∀ z' ∈ elements h, z' < s := by
                  rcases hangingSubtree_side_of_notMem hT hhT
                      (hTel.symm ▸ Finset.mem_univ s)
                      (Finset.disjoint_right.mp hdisj_h hs) with hlt | hgt
                  · exact hlt
                  · exact (lt_asymm hzs (hgt z hz)).elim
                have hw_le_s : w ≤ s := Finset.min'_le W s (Finset.mem_filter.mpr ⟨hsK, hs_gt⟩)
                exact not_le_of_gt hsw hw_le_s
              exact (hamin w hwK).trans (hbound_R h hhT w hwS hw_gt hno_between x hxh)
            · have hax : a < x := lt_of_le_of_ne (le_of_not_gt hxa) (fun h => hxS (h ▸ haS))
              have hall_gt_a : ∀ z ∈ elements h, a < z := by
                intro z hz
                simp only [hangingSubtrees_node, haS, ↓reduceIte, List.mem_append] at hhU
                rcases hhU with hhL | hhR
                · have hxa' : x < a :=
                    ((hLel x).mp (elements_subset_of_mem_hangingSubtrees hhL hxh)).2 a rfl
                  exact (lt_asymm hax hxa').elim
                · exact ((hRel z).mp (elements_subset_of_mem_hangingSubtrees hhR hz)).1 a rfl
              set W := K.filter fun w => ∀ z ∈ elements h, w < z
              have hWne : W.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haK, hall_gt_a⟩⟩
              set w := W.max' hWne
              obtain ⟨hwK, hw_lt⟩ := Finset.mem_filter.mp (Finset.max'_mem W hWne)
              obtain ⟨hwS, hwI⟩ := Finset.mem_filter.mp hwK
              have hno_between : ∀ z ∈ elements h, ∀ s ∈ S, ¬(w < s ∧ s < z) := by
                intro z hz s hs ⟨hws, hsz⟩
                have hsK : s ∈ K := Finset.mem_filter.mpr ⟨hs,
                  fun c hc => (hwI.1 c hc).trans hws,
                  fun b hb => hsz.trans ((hIh z hz).2 b hb)⟩
                have hs_lt : ∀ z' ∈ elements h, s < z' := by
                  rcases hangingSubtree_side_of_notMem hT hhT
                      (hTel.symm ▸ Finset.mem_univ s)
                      (Finset.disjoint_right.mp hdisj_h hs) with hlt | hgt
                  · exact (lt_asymm hsz (hlt z hz)).elim
                  · exact hgt
                have hs_le_w : s ≤ w := Finset.le_max' W s (Finset.mem_filter.mpr ⟨hsK, hs_lt⟩)
                exact not_le_of_gt hws hs_le_w
              exact (hamin w hwK).trans (hbound_L h hhT w hwS hw_lt hno_between x hxh)
        refine ⟨.node a L R, hel_node, ho_node, htop_node, hhang_node, ⟨ho_node, ?_⟩, ?_, ?_⟩
        · intro x y hxy
          rw [isAncestor_node] at hxy
          rcases hxy with ⟨rfl, hy⟩ | hxy | hxy
          · exact hpri_root y hy
          · exact hLtreap.minHeap x y hxy
          · exact hRtreap.minHeap x y hxy
        · intro c hc hno
          exact (hno a haS ⟨haI.1 c hc, haI.2⟩).elim
        · intro b hb hno
          exact (hno a haS ⟨haI.1, haI.2 b hb⟩).elim
      · rw [Finset.not_nonempty_iff_eq_empty] at hKne
        exact ih lo? hi? hloS hhiS hlo_lt
          (by rw [show S.filter (fun x => inInt lo? hi? x) = ∅ from hKne]; simp)
  obtain ⟨T', hT'el, _, hT'top, hT'hang, hT'treap, _, _⟩ :=
    build S.card none none (by simp) (by simp) (by simp)
      (by
        have : S.filter (fun x => inInt none none x) = S := by
          ext x; simp [inInt]
        rw [this])
  have hS_eq : S.filter (fun x => inInt none none x) = S := by ext x; simp [inInt]
  refine ⟨T', by ext x; simp [hT'el, inInt], hS_eq ▸ hT'top, ?_, hT'treap⟩
  ext h
  simp [hT'hang, inInt]

/-- Single step of Demaine's simulation: given a treap `T_t` for `nextAccess P n t` on `Fin n`,
there exists a treap `T_{t+1}` for `nextAccess P n (t + 1)` sharing the top tree `colKeys P n t`
and its hanging subtrees, hence reachable via a `BSTSearch` visiting `π t` of cost
`≤ 16 * (colKeys P n t).card + 1`. -/
private theorem demaine_step {n : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsArborallySatisfied P)
    (t : ℕ) (ht : t < n) (x : Fin n) (hx : x ∈ colKeys P n t)
    (T : BinaryTree (Fin n)) (hTel : elements T = Finset.univ)
    (hT : IsTreap (nextAccess P n t) T) :
    ∃ (T' : BinaryTree (Fin n)) (s : BSTSearch (Fin n) T T' x),
      elements T' = Finset.univ ∧
      IsTreap (nextAccess P n (t + 1)) T' ∧
      s.cost ≤ 16 * (colKeys P n t).card + 1 := by
  set S := colKeys P n t
  have hS_top : IsTopTree T S := by
    refine ⟨by rw [hTel]; exact Finset.subset_univ _, fun a b hab hb => ?_⟩
    have hpb : nextAccess P n t b = t := (nextAccess_eq_t_iff ht b).mpr hb
    have hpa_le : nextAccess P n t a ≤ t := (hT.minHeap a b hab).trans hpb.le
    have hpa_ge : t ≤ nextAccess P n t a := nextAccess_ge P n t ht.le a
    exact (nextAccess_eq_t_iff ht a).mp (le_antisymm hpa_le hpa_ge)
  have hH_pri : ∀ h ∈ hangingSubtrees T S, IsTreap (nextAccess P n (t + 1)) h := by
    intro h hh
    have hdisj : Disjoint (elements h) S :=
      disjoint_of_mem_hangingSubtrees (by rwa [Finset.inter_eq_left.mpr hS_top.subset]) hh
    refine ⟨ordered_of_mem_hangingSubtrees hT.ordered hh, fun a b hab => ?_⟩
    have ha_not : a ∉ S := Finset.disjoint_left.mp hdisj hab.mem_left
    have hb_not : b ∉ S := Finset.disjoint_left.mp hdisj hab.mem_right
    rw [nextAccess_succ_eq_of_notMem ha_not, nextAccess_succ_eq_of_notMem hb_not]
    exact hT.minHeap a b (isAncestor_of_mem_hangingSubtrees hh hab)
  have hbound_R : ∀ h ∈ hangingSubtrees T S, ∀ w ∈ S,
      (∀ z ∈ elements h, z < w) →
      (∀ z ∈ elements h, ∀ s ∈ S, ¬(z < s ∧ s < w)) →
      ∀ z ∈ elements h, nextAccess P n (t + 1) w ≤ nextAccess P n (t + 1) z := by
    intro h hh w hw hlt hno
    have hdisj : Disjoint (elements h) S :=
      disjoint_of_mem_hangingSubtrees (by rwa [Finset.inter_eq_left.mpr hS_top.subset]) hh
    refine boundary_nextAccess_le_right hP ht hw hdisj hlt ?_
    intro z hz y hzy hyw
    refine hangingSubtree_interval_props hT.ordered hS_top h hh z hz y
      (hTel.symm ▸ Finset.mem_univ y) ?_
    intro s hs
    have hnot_between : ¬(z < s ∧ s < w) := hno z hz s hs
    by_cases hzs : z < s
    · have hws : w ≤ s := le_of_not_gt fun hsw => hnot_between ⟨hzs, hsw⟩
      have hys : y < s := hyw.trans_le hws
      exact ⟨⟨fun _ => hys, fun _ => hzs⟩,
        ⟨fun h => (lt_asymm h hzs).elim, fun h => (lt_asymm h hys).elim⟩⟩
    · have hsz : s ≤ z := le_of_not_gt hzs
      have hs_ne : s ≠ z := fun h => Finset.disjoint_left.mp hdisj hz (h ▸ hs)
      have hsz' : s < z := lt_of_le_of_ne hsz hs_ne
      have hsy : s < y := hsz'.trans hzy
      exact ⟨⟨fun h => (lt_asymm h hsz').elim, fun h => (lt_asymm h hsy).elim⟩,
        ⟨fun _ => hsy, fun _ => hsz'⟩⟩
  have hbound_L : ∀ h ∈ hangingSubtrees T S, ∀ w ∈ S,
      (∀ z ∈ elements h, w < z) →
      (∀ z ∈ elements h, ∀ s ∈ S, ¬(w < s ∧ s < z)) →
      ∀ z ∈ elements h, nextAccess P n (t + 1) w ≤ nextAccess P n (t + 1) z := by
    intro h hh w hw hgt hno
    have hdisj : Disjoint (elements h) S :=
      disjoint_of_mem_hangingSubtrees (by rwa [Finset.inter_eq_left.mpr hS_top.subset]) hh
    refine boundary_nextAccess_le_left hP ht hw hdisj hgt ?_
    intro z hz y hwy hyz
    refine hangingSubtree_interval_props hT.ordered hS_top h hh z hz y
      (hTel.symm ▸ Finset.mem_univ y) ?_
    intro s hs
    have hnot_between : ¬(w < s ∧ s < z) := hno z hz s hs
    by_cases hsz : s < z
    · have hsw : s ≤ w := le_of_not_gt fun hws => hnot_between ⟨hws, hsz⟩
      have hsy : s < y := hsw.trans_lt hwy
      exact ⟨⟨fun h => (lt_asymm h hsz).elim, fun h => (lt_asymm h hsy).elim⟩,
        ⟨fun _ => hsy, fun _ => hsz⟩⟩
    · have hzs : z ≤ s := le_of_not_gt hsz
      have hs_ne : z ≠ s := fun h => Finset.disjoint_left.mp hdisj hz (h ▸ hs)
      have hzs' : z < s := lt_of_le_of_ne hzs hs_ne
      have hys : y < s := hyz.trans hzs'
      exact ⟨⟨fun _ => hys, fun _ => hzs'⟩,
        ⟨fun h => (lt_asymm h hzs').elim, fun h => (lt_asymm h hys).elim⟩⟩
  obtain ⟨T', hT'el, hS_top', hH', hT'⟩ :=
    exists_rebuilt_treap (nextAccess P n (t + 1)) T S hT.ordered hTel hS_top
      hH_pri hbound_R hbound_L
  obtain ⟨s, hcost⟩ :=
    exists_topTree_reconfig hT.ordered hT'.ordered hS_top hS_top' ⟨x, hx⟩ hH'.symm hx
  exact ⟨T', s, hT'el, hT', hcost⟩

/-- Build the suffix BST execution from step `t` to `n` starting at a `nextAccess P n t` treap. -/
private theorem demaine_suffix_exec {n : ℕ} {π : Equiv.Perm (Fin n)}
    (A : OfflineArboralSat π) :
    ∀ (k t : ℕ), t + k = n → ∀ (T : BinaryTree (Fin n)),
      elements T = Finset.univ →
      IsTreap (nextAccess A.points n t) T →
      ∃ (T_end : BinaryTree (Fin n))
        (e : BSTExecution (Fin n) T ((List.ofFn π).drop t) T_end),
        e.cost ≤ 17 * (A.points.filter fun p => t ≤ p.1).card := by
  intro k
  induction k with
  | zero =>
    intro t hkt T _ _
    have hdrop : (List.ofFn π).drop t = [] := by
      rw [List.drop_eq_nil_iff, List.length_ofFn]; omega
    rw [hdrop]
    exact ⟨T, .nil T, Nat.zero_le _⟩
  | succ k ih =>
    intro t hkt T hTel hT
    have ht : t < n := by omega
    have hdrop : (List.ofFn π).drop t = π ⟨t, ht⟩ :: (List.ofFn π).drop (t + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [ht]), List.getElem_ofFn]
    have hx : π ⟨t, ht⟩ ∈ colKeys A.points n t := by
      simp only [colKeys, Finset.mem_filter, Finset.mem_univ, true_and]
      exact A.contains_graph (mem_permGraph (i := ⟨t, ht⟩))
    obtain ⟨T₁, s, hT₁el, hT₁, hscost⟩ := demaine_step A.satisfied t ht (π ⟨t, ht⟩) hx T hTel hT
    obtain ⟨T_end, rest, hrest⟩ := ih (t + 1) (by omega) T₁ hT₁el hT₁
    rw [hdrop]
    refine ⟨T_end, .cons s rest, ?_⟩
    rw [BSTExecution.cost_cons]
    have hcard_col : (colKeys A.points n t).card = (A.points.filter fun p => p.1 = t).card := by
      have hinj : Function.Injective (fun y : Fin n => (t, y.val)) :=
        fun a b h => Fin.ext (Prod.mk.inj h).2
      rw [← Finset.card_image_of_injective (colKeys A.points n t) hinj]
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_image, colKeys, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq]
      constructor
      · rintro ⟨z, hz, rfl, rfl⟩; exact ⟨hz, rfl⟩
      · rintro ⟨hp, rfl⟩; exact ⟨⟨y, (A.in_grid _ hp).2⟩, hp, rfl, rfl⟩
    have hsplit : (A.points.filter fun p => t ≤ p.1).card =
        (A.points.filter fun p => p.1 = t).card +
        (A.points.filter fun p => t + 1 ≤ p.1).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext p
        by_cases hp : p ∈ A.points
        · simp only [Finset.mem_union, Finset.mem_filter, hp, true_and]; omega
        · simp [hp]
      · rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2; omega
    have hpos_col : 1 ≤ (colKeys A.points n t).card := Finset.card_pos.mpr ⟨_, hx⟩
    omega

/-- Unconditional proof of Demaine et al.'s geometric-to-BST simulation theorem (`main.tex:299`):
for every `n ≥ 1`, permutation `π : Equiv.Perm (Fin n)`, initial ordered BST `t₀` on `Fin n`,
and offline arboral satisfaction `A` of `π`, there exists an offline BST execution serving `π`
from `t₀` with cost at most `34 * A.points.card`, so `optBSTCost t₀ π ≤ 34 * A.points.card`. -/
theorem demaine_bst_of_arboral {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n))
    (t₀ : BinaryTree (Fin n)) (ht₀ : Ordered t₀) (ht₀_el : elements t₀ = Finset.univ)
    (A : OfflineArboralSat π) :
    optBSTCost t₀ π ≤ 34 * A.points.card := by
  have ht0 : 0 < n := hn
  obtain ⟨T₁, hT₁el, hT₁⟩ := exists_treap_of_finset (nextAccess A.points n 1) Finset.univ
  have hfirst_el : elements t₀ = elements T₁ := ht₀_el.trans hT₁el.symm
  obtain ⟨s₀, hs₀⟩ :=
    exists_full_reconfig ht₀ hT₁.ordered hfirst_el (ht₀_el.symm ▸ Finset.mem_univ (π ⟨0, ht0⟩))
  obtain ⟨T_end, rest, hrest⟩ := demaine_suffix_exec A (n - 1) 1 (by omega) T₁ hT₁el hT₁
  have hseq : permAccessSeq π = π ⟨0, ht0⟩ :: (List.ofFn π).drop 1 :=
    permAccessSeq_cons_drop ht0 π
  have hle : optBSTCost t₀ π ≤ (BSTExecution.cons s₀ rest).cost := by
    have he := optBSTCost_le (t₀ := t₀) (π := π) (hseq.symm ▸ BSTExecution.cons s₀ rest)
    rwa [BSTExecution.cost_cast hseq.symm] at he
  have hcard_n : n ≤ A.points.card := by
    calc n = (permGraph π).card := (card_permGraph π).symm
      _ ≤ A.points.card := Finset.card_le_card A.contains_graph
  have hfilt_le : (A.points.filter fun p => 1 ≤ p.1).card ≤ A.points.card :=
    Finset.card_filter_le _ _
  have ht₀_card : (elements t₀).card = n := by rw [ht₀_el, Finset.card_univ, Fintype.card_fin]
  rw [BSTExecution.cost_cons] at hle
  rw [ht₀_card] at hs₀
  omega

end DemaineSimulation

end Papers.arxiv_2110_11836
