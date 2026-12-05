module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "Ban–Linial's Conjecture
   and treelike snarks", arXiv:2102.07667, https://arxiv.org/abs/2102.07667, DOI:
   https://doi.org/10.1002/jgt.22837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.InternalPartition.MonochromaticBisection
public import Papers.arxiv_2102_07667.HalinGraph
public import Papers.arxiv_2102_07667.Multipole

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Tactic.FinCases

/-!
# Treelike Snarks from Cubic Halin Graphs

This module constructs treelike snarks from cubic Halin graphs and proves their defining
graph-theoretic properties from Jean Paul Zerafa, *"Ban–Linial's Conjecture and treelike snarks"*,
`arXiv:2102.07667` (`Manuscript.tex`, Section 1, line 51, and Section 2, lines 79–87), under
standard Lean axioms:

1. **Vertex set and construction** (`Manuscript.tex`, lines 79–84): `TreelikeVert H`,
   `CubicHalinGraph.treelikeSnark`, order `12 * #InternalVert + 22` (`34` in the windmill base
   case), and consecutive $4$-poles / betweenness (`PoleBetween`, `AreConsecutivePoles`,
   `LeafBetweenPoles`).
2. **Snark properties** (`Manuscript.tex`, lines 51, 79): connectedness
   (`connected_treelikeSnark`), $3$-regularity (`isRegularOfDegree_treelikeSnark`), bridgelessness
   (`isBridgeless_treelikeSnark`), and non-$3$-edge-colourability / Class II
   (`not_colorable_lineGraph_three_treelikeSnark`, via the Petersen $4$-pole boundary-pair theorem
   from `Multipole.lean`).
3. **Snark and treelike snark predicates**: `IsSnark`, `IsTreelikeSnark`,
   `IsTreelikeSnark.isSnark`, and `IsTreelikeSnark.isEmpty_iso_petersenGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07667

open SimpleGraph

universe u v

/-! ### 1. Vertex Set and Graph Construction of a Treelike Snark -/

/-- Vertex type of the treelike snark obtained from a cubic Halin graph `H`:
- `treeVert v` for each vertex `v` of `H.tree`;
- `leafSplit x false` (`x₁`) and `leafSplit x true` (`x₂`) for each leaf `x` of `H.tree`;
- `poleVert x p` for each vertex `p` of the Petersen $4$-pole replacing the clockwise circuit
  edge `(x, H.succLeaf x)`. -/
inductive TreelikeVert {V : Type u} {D : Type v}
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (H : CubicHalinGraph V D) : Type u
  | treeVert (v : V)
  | leafSplit (x : H.Leaf) (side : Bool)
  | poleVert (x : H.Leaf) (p : PetersenPoleVert)

section TreelikeConstruction

variable {V : Type u} {D : Type v}
  [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Canonical equivalence between `TreelikeVert H` and the disjoint union
`V ⊕ (H.Leaf × Bool) ⊕ (H.Leaf × PetersenPoleVert)`. -/
@[expose] def treelikeVertEquiv (H : CubicHalinGraph V D) :
    TreelikeVert H ≃ V ⊕ (H.Leaf × Bool) ⊕ (H.Leaf × PetersenPoleVert) where
  toFun
    | .treeVert v => Sum.inl v
    | .leafSplit x b => Sum.inr (Sum.inl (x, b))
    | .poleVert x p => Sum.inr (Sum.inr (x, p))
  invFun
    | Sum.inl v => .treeVert v
    | Sum.inr (Sum.inl (x, b)) => .leafSplit x b
    | Sum.inr (Sum.inr (x, p)) => .poleVert x p
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with v | ⟨x, b⟩ | ⟨x, p⟩ <;> rfl

instance instDecidableEqTreelikeVert (H : CubicHalinGraph V D) :
    DecidableEq (TreelikeVert H) := (treelikeVertEquiv H).decidableEq

instance instFintypeTreelikeVert (H : CubicHalinGraph V D) : Fintype (TreelikeVert H) :=
  Fintype.ofEquiv _ (treelikeVertEquiv H).symm

/-- Exact vertex count of a treelike snark: `|V(G)| = 12 * #InternalVert + 22`. -/
theorem card_treelikeVert (H : CubicHalinGraph V D) :
    Fintype.card (TreelikeVert H) = 12 * Fintype.card H.InternalVert + 22 := by
  rw [Fintype.card_congr (treelikeVertEquiv H)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, card_petersenPoleVert]
  have h1 := H.card_vert_eq
  have h2 := H.card_leaf_eq_card_internalVert_add_two
  omega

/-- Every treelike snark has at least `34` vertices. -/
theorem thirtyFour_le_card_treelikeVert (H : CubicHalinGraph V D) :
    34 ≤ Fintype.card (TreelikeVert H) := by
  have h1 := card_treelikeVert H
  have h2 := H.one_le_card_internalVert
  omega

private def treelikeAdj (H : CubicHalinGraph V D) : TreelikeVert H → TreelikeVert H → Prop
  | .treeVert u, .treeVert w => H.tree.Adj u w
  | .treeVert v, .leafSplit x _ => v = x.1
  | .leafSplit x _, .treeVert v => v = x.1
  | .leafSplit x false, .poleVert y p => (y = x ∧ p = .l₁) ∨ (H.succLeaf y = x ∧ p = .r₁)
  | .leafSplit x true, .poleVert y p => (y = x ∧ p = .l₂) ∨ (H.succLeaf y = x ∧ p = .r₂)
  | .poleVert y p, .leafSplit x false => (y = x ∧ p = .l₁) ∨ (H.succLeaf y = x ∧ p = .r₁)
  | .poleVert y p, .leafSplit x true => (y = x ∧ p = .l₂) ∨ (H.succLeaf y = x ∧ p = .r₂)
  | .poleVert x p, .poleVert y q => x = y ∧ petersenPoleGraph.Adj p q
  | _, _ => False

/-- The **treelike snark** constructed from a cubic Halin graph `H` (`Manuscript.tex`, Section 2,
lines 79–84): each leaf `x` of `H.tree` is given two new neighbours `x₁, x₂`, and each clockwise
edge `(x, H.succLeaf x)` of `H.circuit` is replaced by a Petersen $4$-pole whose left dangling
edges `(l₁, l₂)` are joined to `(x₁, x₂)` and right dangling edges `(r₁, r₂)` to `(y₁, y₂)`. -/
def CubicHalinGraph.treelikeSnark (H : CubicHalinGraph V D) : SimpleGraph (TreelikeVert H) where
  Adj := treelikeAdj H
  symm.symm u w h := by
    cases u <;> cases w <;> simp only [treelikeAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · rename_i x b y p; cases b <;> exact h
    · rename_i x p y b; cases b <;> exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl u h := by
    cases u <;> simp only [treelikeAdj] at h
    · exact H.tree.loopless.irrefl _ h
    · exact petersenPoleGraph.loopless.irrefl _ h.2

noncomputable instance instDecidableRelTreelikeSnarkAdj (H : CubicHalinGraph V D) :
    DecidableRel H.treelikeSnark.Adj := Classical.decRel _

@[simp] theorem treelikeSnark_adj_treeVert_treeVert (H : CubicHalinGraph V D) (u w : V) :
    H.treelikeSnark.Adj (.treeVert u) (.treeVert w) ↔ H.tree.Adj u w := by rfl

@[simp] theorem treelikeSnark_adj_treeVert_leafSplit (H : CubicHalinGraph V D) (v : V)
    (x : H.Leaf) (b : Bool) :
    H.treelikeSnark.Adj (.treeVert v) (.leafSplit x b) ↔ v = x.1 := by rfl

@[simp] theorem treelikeSnark_adj_leafSplit_treeVert (H : CubicHalinGraph V D) (x : H.Leaf)
    (b : Bool) (v : V) :
    H.treelikeSnark.Adj (.leafSplit x b) (.treeVert v) ↔ v = x.1 := by rfl

@[simp] theorem treelikeSnark_adj_treeVert_poleVert (H : CubicHalinGraph V D) (v : V)
    (x : H.Leaf) (p : PetersenPoleVert) :
    H.treelikeSnark.Adj (.treeVert v) (.poleVert x p) ↔ False := by rfl

@[simp] theorem treelikeSnark_adj_poleVert_treeVert (H : CubicHalinGraph V D) (x : H.Leaf)
    (p : PetersenPoleVert) (v : V) :
    H.treelikeSnark.Adj (.poleVert x p) (.treeVert v) ↔ False := by rfl

@[simp] theorem treelikeSnark_adj_leafSplit_leafSplit (H : CubicHalinGraph V D)
    (x y : H.Leaf) (b₁ b₂ : Bool) :
    H.treelikeSnark.Adj (.leafSplit x b₁) (.leafSplit y b₂) ↔ False := by
  cases b₁ <;> rfl

@[simp] theorem treelikeSnark_adj_leafSplit_false_poleVert (H : CubicHalinGraph V D)
    (x y : H.Leaf) (p : PetersenPoleVert) :
    H.treelikeSnark.Adj (.leafSplit x false) (.poleVert y p) ↔
      (y = x ∧ p = .l₁) ∨ (H.succLeaf y = x ∧ p = .r₁) := by rfl

@[simp] theorem treelikeSnark_adj_leafSplit_true_poleVert (H : CubicHalinGraph V D)
    (x y : H.Leaf) (p : PetersenPoleVert) :
    H.treelikeSnark.Adj (.leafSplit x true) (.poleVert y p) ↔
      (y = x ∧ p = .l₂) ∨ (H.succLeaf y = x ∧ p = .r₂) := by rfl

@[simp] theorem treelikeSnark_adj_poleVert_leafSplit_false (H : CubicHalinGraph V D)
    (y : H.Leaf) (p : PetersenPoleVert) (x : H.Leaf) :
    H.treelikeSnark.Adj (.poleVert y p) (.leafSplit x false) ↔
      (y = x ∧ p = .l₁) ∨ (H.succLeaf y = x ∧ p = .r₁) := by rfl

@[simp] theorem treelikeSnark_adj_poleVert_leafSplit_true (H : CubicHalinGraph V D)
    (y : H.Leaf) (p : PetersenPoleVert) (x : H.Leaf) :
    H.treelikeSnark.Adj (.poleVert y p) (.leafSplit x true) ↔
      (y = x ∧ p = .l₂) ∨ (H.succLeaf y = x ∧ p = .r₂) := by rfl

@[simp] theorem treelikeSnark_adj_poleVert_poleVert (H : CubicHalinGraph V D)
    (x y : H.Leaf) (p q : PetersenPoleVert) :
    H.treelikeSnark.Adj (.poleVert x p) (.poleVert y q) ↔
      x = y ∧ petersenPoleGraph.Adj p q := by rfl

/-! ### 2. Consecutive Petersen Four-Poles and Betweenness -/

/-- A Petersen $4$-pole indexed by `A : H.Leaf` is *in between* leaves `x` and `y` when it
replaces the circuit edge between `x` and `y` (`Manuscript.tex`, line 85). -/
def CubicHalinGraph.PoleBetween (H : CubicHalinGraph V D) (A x y : H.Leaf) : Prop :=
  (A = x ∧ H.succLeaf x = y) ∨ (A = y ∧ H.succLeaf y = x)

theorem CubicHalinGraph.poleBetween_iff (H : CubicHalinGraph V D) (A x y : H.Leaf) :
    H.PoleBetween A x y ↔ (A = x ∧ H.succLeaf x = y) ∨ (A = y ∧ H.succLeaf y = x) := by rfl

/-- Two Petersen $4$-poles `A` and `B` are *consecutive* when they share a leaf in between them
along the clockwise circuit `H.circuit` (`Manuscript.tex`, line 86). -/
def CubicHalinGraph.AreConsecutivePoles (H : CubicHalinGraph V D) (A B : H.Leaf) : Prop :=
  H.succLeaf A = B ∨ H.succLeaf B = A

theorem CubicHalinGraph.areConsecutivePoles_iff (H : CubicHalinGraph V D) (A B : H.Leaf) :
    H.AreConsecutivePoles A B ↔ H.succLeaf A = B ∨ H.succLeaf B = A := by rfl

/-- A leaf `y` is *in between* Petersen $4$-poles `A` and `B` when `A` and `B` are consecutive
poles incident to `y` (`Manuscript.tex`, lines 86–87). -/
def CubicHalinGraph.LeafBetweenPoles (H : CubicHalinGraph V D) (y A B : H.Leaf) : Prop :=
  (H.succLeaf A = y ∧ B = y) ∨ (H.succLeaf B = y ∧ A = y)

theorem CubicHalinGraph.leafBetweenPoles_iff (H : CubicHalinGraph V D) (y A B : H.Leaf) :
    H.LeafBetweenPoles y A B ↔ (H.succLeaf A = y ∧ B = y) ∨ (H.succLeaf B = y ∧ A = y) := by rfl

theorem CubicHalinGraph.areConsecutivePoles_iff_exists_leaves (H : CubicHalinGraph V D)
    (A B : H.Leaf) :
    H.AreConsecutivePoles A B ↔
      ∃ x y z : H.Leaf, x ≠ z ∧ H.PoleBetween A x y ∧ H.PoleBetween B y z := by
  constructor
  · rintro (rfl | rfl)
    · refine ⟨A, H.succLeaf A, H.succLeaf (H.succLeaf A), ?_, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      intro h
      exact H.succLeaf_ne_succLeaf_symm (H.succLeaf A) (by rw [← h, Equiv.symm_apply_apply])
    · refine ⟨H.succLeaf (H.succLeaf B), H.succLeaf B, B, ?_, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
      intro h
      exact H.succLeaf_ne_succLeaf_symm (H.succLeaf B) (by rw [h, Equiv.symm_apply_apply])
  · rintro ⟨x, y, z, hxz, (⟨rfl, hxy⟩ | ⟨rfl, hyx⟩), (⟨rfl, hyz⟩ | ⟨rfl, hzy⟩)⟩
    · exact Or.inl hxy
    · exact (hxz (H.succLeaf.injective (hxy.trans hzy.symm))).elim
    · exact (hxz (hyx.symm.trans hyz)).elim
    · exact Or.inr hzy

/-! ### 3. Connectedness and $3$-Regularity of Treelike Snarks -/

private lemma petersenPoleGraph_reachable (p q : PetersenPoleVert) :
    petersenPoleGraph.Reachable p q := by
  have h1 : ∀ v : PetersenPoleVert, petersenPoleGraph.Reachable .l₁ v := fun v ↦ by
    have h_l1_m1 : petersenPoleGraph.Adj .l₁ .m₁ := by decide
    have h_m1_r1 : petersenPoleGraph.Adj .m₁ .r₁ := by decide
    have h_r1_m3 : petersenPoleGraph.Adj .r₁ .m₃ := by decide
    have h_m3_l2 : petersenPoleGraph.Adj .m₃ .l₂ := by decide
    have h_l2_m4 : petersenPoleGraph.Adj .l₂ .m₄ := by decide
    have h_m4_r2 : petersenPoleGraph.Adj .m₄ .r₂ := by decide
    have h_l1_m2 : petersenPoleGraph.Adj .l₁ .m₂ := by decide
    cases v
    · exact .refl _
    · exact h_l1_m1.reachable.trans (h_m1_r1.reachable.trans
        (h_r1_m3.reachable.trans h_m3_l2.reachable))
    · exact h_l1_m1.reachable.trans h_m1_r1.reachable
    · exact h_l1_m1.reachable.trans (h_m1_r1.reachable.trans
        (h_r1_m3.reachable.trans (h_m3_l2.reachable.trans
          (h_l2_m4.reachable.trans h_m4_r2.reachable))))
    · exact h_l1_m1.reachable
    · exact h_l1_m2.reachable
    · exact h_l1_m1.reachable.trans (h_m1_r1.reachable.trans h_r1_m3.reachable)
    · exact h_l1_m1.reachable.trans (h_m1_r1.reachable.trans
        (h_r1_m3.reachable.trans (h_m3_l2.reachable.trans h_l2_m4.reachable)))
  exact (h1 p).symm.trans (h1 q)

private def poleVert_hom (H : CubicHalinGraph V D) (x : H.Leaf) :
    petersenPoleGraph →g H.treelikeSnark :=
  ⟨fun p ↦ .poleVert x p, fun h ↦ ⟨rfl, h⟩⟩

private def treeVert_hom (H : CubicHalinGraph V D) : H.tree →g H.treelikeSnark :=
  ⟨fun v ↦ .treeVert v, fun h ↦ h⟩

/-- Every treelike snark `H.treelikeSnark` is connected. -/
theorem CubicHalinGraph.connected_treelikeSnark (H : CubicHalinGraph V D) :
    H.treelikeSnark.Connected := by
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp
    (by have := H.three_le_card_leaf; omega : 0 < Fintype.card H.Leaf)
  have : Nonempty (TreelikeVert H) := ⟨.treeVert x₀.1⟩
  have hreach : ∀ w : TreelikeVert H, H.treelikeSnark.Reachable (.treeVert x₀.1) w := fun w ↦ by
    cases w with
    | treeVert v => exact (H.isTree.connected.preconnected x₀.1 v).map (treeVert_hom H)
    | leafSplit x b =>
      exact ((H.isTree.connected.preconnected x₀.1 x.1).map (treeVert_hom H)).trans
        (SimpleGraph.Adj.reachable (by simp : H.treelikeSnark.Adj (.treeVert x.1) (.leafSplit x b)))
    | poleVert x p =>
      have ht : H.treelikeSnark.Reachable (.treeVert x₀.1) (.poleVert x .l₁) :=
        (((H.isTree.connected.preconnected x₀.1 x.1).map (treeVert_hom H)).trans
          (SimpleGraph.Adj.reachable
            (by simp : H.treelikeSnark.Adj (.treeVert x.1) (.leafSplit x false)))).trans
          (SimpleGraph.Adj.reachable
            (by simp : H.treelikeSnark.Adj (.leafSplit x false) (.poleVert x .l₁)))
      exact ht.trans ((petersenPoleGraph_reachable .l₁ p).map (poleVert_hom H x))
  exact Connected.mk fun a b ↦ (hreach a).symm.trans (hreach b)

private lemma card_triple_eq_three {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
  simp [hab, hac]

private lemma petersenPoleGraph_adj_cases (p q : PetersenPoleVert) :
    (p = .l₁ → (petersenPoleGraph.Adj p q ↔ q = .m₁ ∨ q = .m₂)) ∧
    (p = .l₂ → (petersenPoleGraph.Adj p q ↔ q = .m₃ ∨ q = .m₄)) ∧
    (p = .r₁ → (petersenPoleGraph.Adj p q ↔ q = .m₁ ∨ q = .m₃)) ∧
    (p = .r₂ → (petersenPoleGraph.Adj p q ↔ q = .m₂ ∨ q = .m₄)) ∧
    (p = .m₁ → (petersenPoleGraph.Adj p q ↔ q = .l₁ ∨ q = .r₁ ∨ q = .m₄)) ∧
    (p = .m₂ → (petersenPoleGraph.Adj p q ↔ q = .l₁ ∨ q = .r₂ ∨ q = .m₃)) ∧
    (p = .m₃ → (petersenPoleGraph.Adj p q ↔ q = .l₂ ∨ q = .r₁ ∨ q = .m₂)) ∧
    (p = .m₄ → (petersenPoleGraph.Adj p q ↔ q = .l₂ ∨ q = .r₂ ∨ q = .m₁)) := by
  cases p <;> cases q <;> decide

/-- Every treelike snark `H.treelikeSnark` is $3$-regular (cubic). -/
theorem CubicHalinGraph.isRegularOfDegree_treelikeSnark (H : CubicHalinGraph V D) :
    H.treelikeSnark.IsRegularOfDegree 3 := fun u ↦ by
  rw [← card_neighborFinset_eq_degree]
  cases u with
  | treeVert v =>
    rcases H.degree_tree_eq_one_or_three v with hv1 | hv3
    · let x : H.Leaf := ⟨v, hv1⟩
      have hset : H.treelikeSnark.neighborFinset (.treeVert v) =
          {.treeVert (H.leafNeighbor x), .leafSplit x false, .leafSplit x true} := by
        ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        cases w with
        | treeVert w =>
          simp only [treelikeSnark_adj_treeVert_treeVert, TreelikeVert.treeVert.injEq,
            reduceCtorEq, or_false]
          exact H.tree_adj_leaf_iff x w
        | leafSplit y b =>
          simp only [treelikeSnark_adj_treeVert_leafSplit, reduceCtorEq,
            TreelikeVert.leafSplit.injEq, false_or]
          cases b <;> simp [x, Subtype.ext_iff, eq_comm]
        | poleVert y p => simp
      rw [hset]; exact card_triple_eq_three (by simp) (by simp) (by simp)
    · have hset : H.treelikeSnark.neighborFinset (.treeVert v) =
          (H.tree.neighborFinset v).image TreelikeVert.treeVert := by
        ext w; simp only [mem_neighborFinset, Finset.mem_image]
        cases w with
        | treeVert w => simp
        | leafSplit x b =>
          simp only [treelikeSnark_adj_treeVert_leafSplit, reduceCtorEq, and_false, exists_false,
            iff_false]
          intro h; have hx := x.2; rw [← h] at hx; omega
        | poleVert y p => simp
      rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ TreelikeVert.treeVert.inj h),
        card_neighborFinset_eq_degree, hv3]
  | leafSplit x b =>
    cases b
    · have hset : H.treelikeSnark.neighborFinset (.leafSplit x false) =
          {.treeVert x.1, .poleVert x .l₁, .poleVert (H.succLeaf.symm x) .r₁} := by
        ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        cases w with
        | treeVert v => simp [eq_comm]
        | leafSplit y b => simp
        | poleVert y p =>
          simp only [treelikeSnark_adj_leafSplit_false_poleVert, reduceCtorEq,
            TreelikeVert.poleVert.injEq, false_or]
          exact or_congr Iff.rfl ⟨fun ⟨hy, hp⟩ ↦ ⟨by rw [← hy, Equiv.symm_apply_apply], hp⟩,
            fun ⟨hy, hp⟩ ↦ ⟨by rw [hy, Equiv.apply_symm_apply], hp⟩⟩
      rw [hset]; exact card_triple_eq_three (by simp) (by simp) (by simp)
    · have hset : H.treelikeSnark.neighborFinset (.leafSplit x true) =
          {.treeVert x.1, .poleVert x .l₂, .poleVert (H.succLeaf.symm x) .r₂} := by
        ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        cases w with
        | treeVert v => simp [eq_comm]
        | leafSplit y b => simp
        | poleVert y p =>
          simp only [treelikeSnark_adj_leafSplit_true_poleVert, reduceCtorEq,
            TreelikeVert.poleVert.injEq, false_or]
          exact or_congr Iff.rfl ⟨fun ⟨hy, hp⟩ ↦ ⟨by rw [← hy, Equiv.symm_apply_apply], hp⟩,
            fun ⟨hy, hp⟩ ↦ ⟨by rw [hy, Equiv.apply_symm_apply], hp⟩⟩
      rw [hset]; exact card_triple_eq_three (by simp) (by simp) (by simp)
  | poleVert x p =>
    have hnb : ∀ (a b c : TreelikeVert H), a ≠ b → a ≠ c → b ≠ c →
        (∀ w, H.treelikeSnark.Adj (.poleVert x p) w ↔ w = a ∨ w = b ∨ w = c) →
        (H.treelikeSnark.neighborFinset (.poleVert x p)).card = 3 := fun a b c hab hac hbc hiff ↦ by
      have hset : H.treelikeSnark.neighborFinset (.poleVert x p) = {a, b, c} := by
        ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]; exact hiff w
      rw [hset]; exact card_triple_eq_three hab hac hbc
    cases p
    · refine hnb (.leafSplit x false) (.poleVert x .m₁) (.poleVert x .m₂)
        (by simp) (by simp) (by simp) fun w ↦ ?_
      cases w with
      | treeVert v => simp
      | leafSplit y b => cases b <;> simp [eq_comm]
      | poleVert y q =>
        rw [treelikeSnark_adj_poleVert_poleVert, (petersenPoleGraph_adj_cases .l₁ q).1 rfl]
        simp only [reduceCtorEq, TreelikeVert.poleVert.injEq, false_or]; aesop
    · refine hnb (.leafSplit x true) (.poleVert x .m₃) (.poleVert x .m₄)
        (by simp) (by simp) (by simp) fun w ↦ ?_
      cases w with
      | treeVert v => simp
      | leafSplit y b => cases b <;> simp [eq_comm]
      | poleVert y q =>
        rw [treelikeSnark_adj_poleVert_poleVert, (petersenPoleGraph_adj_cases .l₂ q).2.1 rfl]
        simp only [reduceCtorEq, TreelikeVert.poleVert.injEq, false_or]; aesop
    · refine hnb (.leafSplit (H.succLeaf x) false) (.poleVert x .m₁) (.poleVert x .m₃)
        (by simp) (by simp) (by simp) fun w ↦ ?_
      cases w with
      | treeVert v => simp
      | leafSplit y b => cases b <;> simp [eq_comm]
      | poleVert y q =>
        rw [treelikeSnark_adj_poleVert_poleVert, (petersenPoleGraph_adj_cases .r₁ q).2.2.1 rfl]
        simp only [reduceCtorEq, TreelikeVert.poleVert.injEq, false_or]; aesop
    · refine hnb (.leafSplit (H.succLeaf x) true) (.poleVert x .m₂) (.poleVert x .m₄)
        (by simp) (by simp) (by simp) fun w ↦ ?_
      cases w with
      | treeVert v => simp
      | leafSplit y b => cases b <;> simp [eq_comm]
      | poleVert y q =>
        rw [treelikeSnark_adj_poleVert_poleVert, (petersenPoleGraph_adj_cases .r₂ q).2.2.2.1 rfl]
        simp only [reduceCtorEq, TreelikeVert.poleVert.injEq, false_or]; aesop
    · refine hnb (.poleVert x .l₁) (.poleVert x .r₁) (.poleVert x .m₄)
        (by simp) (by simp) (by simp) fun w ↦ ?_
      cases w with
      | treeVert v => simp
      | leafSplit y b => cases b <;> simp
      | poleVert y q =>
        rw [treelikeSnark_adj_poleVert_poleVert, (petersenPoleGraph_adj_cases .m₁ q).2.2.2.2.1 rfl]
        simp only [TreelikeVert.poleVert.injEq]; aesop
    · refine hnb (.poleVert x .l₁) (.poleVert x .r₂) (.poleVert x .m₃)
        (by simp) (by simp) (by simp) fun w ↦ ?_
      cases w with
      | treeVert v => simp
      | leafSplit y b => cases b <;> simp
      | poleVert y q =>
        rw [treelikeSnark_adj_poleVert_poleVert,
          (petersenPoleGraph_adj_cases .m₂ q).2.2.2.2.2.1 rfl]
        simp only [TreelikeVert.poleVert.injEq]; aesop
    · refine hnb (.poleVert x .l₂) (.poleVert x .r₁) (.poleVert x .m₂)
        (by simp) (by simp) (by simp) fun w ↦ ?_
      cases w with
      | treeVert v => simp
      | leafSplit y b => cases b <;> simp
      | poleVert y q =>
        rw [treelikeSnark_adj_poleVert_poleVert,
          (petersenPoleGraph_adj_cases .m₃ q).2.2.2.2.2.2.1 rfl]
        simp only [TreelikeVert.poleVert.injEq]; aesop
    · refine hnb (.poleVert x .l₂) (.poleVert x .r₂) (.poleVert x .m₁)
        (by simp) (by simp) (by simp) fun w ↦ ?_
      cases w with
      | treeVert v => simp
      | leafSplit y b => cases b <;> simp
      | poleVert y q =>
        rw [treelikeSnark_adj_poleVert_poleVert,
          (petersenPoleGraph_adj_cases .m₄ q).2.2.2.2.2.2.2 rfl]
        simp only [TreelikeVert.poleVert.injEq]; aesop

/-! ### 4. Bridgelessness of Treelike Snarks -/

private lemma not_isBridge_of_walk_avoid {W : Type*} {G : SimpleGraph W} {u v : W}
    (w : G.Walk u v) (hw : s(u, v) ∉ w.edges) : ¬ G.IsBridge s(u, v) := by
  rw [isBridge_iff, reachable_deleteEdges_iff_exists_walk, not_not]; exact ⟨w, hw⟩

private lemma petersenPoleGraph_isBridgeless : petersenPoleGraph.IsBridgeless := by
  rw [isBridgeless_iff_forall_adj]
  have step4 : ∀ (u v a b c : PetersenPoleVert),
      petersenPoleGraph.Adj u a → petersenPoleGraph.Adj a b →
      petersenPoleGraph.Adj b c → petersenPoleGraph.Adj c v →
      s(u, a) ≠ s(u, v) → s(a, b) ≠ s(u, v) → s(b, c) ≠ s(u, v) → s(c, v) ≠ s(u, v) →
      ¬ petersenPoleGraph.IsBridge s(u, v) := fun u v a b c h1 h2 h3 h4 n1 n2 n3 n4 ↦
    not_isBridge_of_walk_avoid
      (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))) (by
        simp [n1.symm, n2.symm, n3.symm, n4.symm])
  intro u v hadj
  cases u <;> cases v <;> first
    | exact absurd hadj (by decide)
    | exact step4 .l₁ .m₁ .m₂ .r₂ .m₄ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .l₁ .m₂ .m₁ .m₄ .r₂ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .l₂ .m₃ .m₄ .r₂ .m₂ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .l₂ .m₄ .m₃ .m₂ .r₂ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .r₁ .m₁ .m₃ .l₂ .m₄ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .r₁ .m₃ .m₁ .l₁ .m₂ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .r₂ .m₂ .m₄ .m₁ .l₁ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .r₂ .m₄ .m₂ .l₁ .m₁ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .m₁ .l₁ .m₄ .r₂ .m₂ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .m₁ .r₁ .m₄ .l₂ .m₃ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .m₁ .m₄ .r₁ .m₃ .l₂ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .m₂ .l₁ .r₂ .m₄ .m₁ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .m₂ .r₂ .l₁ .m₁ .m₄ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .m₂ .m₃ .l₁ .m₁ .r₁ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .m₃ .l₂ .m₂ .r₂ .m₄ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .m₃ .r₁ .m₂ .l₁ .m₁ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .m₃ .m₂ .r₁ .m₁ .l₁ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .m₄ .l₂ .r₂ .m₂ .m₃ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .m₄ .r₂ .m₁ .l₁ .m₂ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    | exact step4 .m₄ .m₁ .l₂ .m₃ .r₁ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)

private lemma exists_walk_pole_only_poleEdges (H : CubicHalinGraph V D) (x : H.Leaf)
    (p q : PetersenPoleVert) :
    ∃ w : H.treelikeSnark.Walk (.poleVert x p) (.poleVert x q),
      ∀ e ∈ w.edges, ∃ a b : PetersenPoleVert, e = s(.poleVert x a, .poleVert x b) := by
  obtain ⟨w₀⟩ := petersenPoleGraph_reachable p q
  refine ⟨w₀.map (poleVert_hom H x), fun e he ↦ ?_⟩
  have he' : e ∈ w₀.edges.map (Sym2.map (poleVert_hom H x)) :=
    (Walk.edges_map (poleVert_hom H x) w₀) ▸ he
  rw [List.mem_map] at he'
  obtain ⟨e₀, _, rfl⟩ := he'
  induction e₀ using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩

private lemma exists_leaf_walk_avoid_treeEdge (H : CubicHalinGraph V D) {u w : V}
    (huw : H.tree.Adj u w) :
    ∃ (a : H.Leaf) (p : H.tree.Walk u a.1), s(u, w) ∉ p.edges := by
  classical
  let S : Finset V := Finset.univ.filter fun z ↦
    ∃ p : H.tree.Walk u z, s(u, w) ∉ p.edges
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Walk.nil, by simp⟩⟩
  obtain ⟨a, haS, hamax⟩ := Finset.exists_max_image S (fun z ↦ H.tree.dist w z) ⟨u, huS⟩
  obtain ⟨pa, hpa⟩ := (Finset.mem_filter.mp haS).2
  have haw : a ≠ w := fun h ↦ by
    subst h
    have hpath : (Walk.cons huw Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [huw.ne])
    have heq : pa.toPath.1 = Walk.cons huw Walk.nil :=
      (H.isTree.existsUnique_path u a).unique pa.toPath.2 hpath
    have hmem : s(u, a) ∈ pa.toPath.1.edges := by rw [heq]; simp
    exact hpa (Walk.edges_toPath_subset_edges pa hmem)
  have ha_leaf : H.tree.degree a = 1 := by
    refine (H.degree_tree_eq_one_or_three a).resolve_right fun hdeg3 ↦ ?_
    let p0 := H.isTree.treeParent w a
    have hp_child : H.isTree.IsChild w p0 a := H.isTree.isChild_treeParent haw
    have hlt : ({p0} : Finset V).card < (H.tree.neighborFinset a).card := by
      rw [card_neighborFinset_eq_degree, hdeg3]; simp
    obtain ⟨b, hb_mem, hbp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hab : H.tree.Adj a b := (H.tree.mem_neighborFinset a b).mp hb_mem
    have hchild : H.isTree.IsChild w a b :=
      (H.isTree.adj_iff_isChild_or_isChild.mp hab).resolve_right fun hba ↦
        hbp (Finset.mem_singleton.mpr (hba.unique_parent hp_child))
    have hdist_b : H.tree.dist w b = H.tree.dist w a + 1 :=
      (H.isTree.isChild_iff_adj_and_dist_eq.mp hchild).2
    have hbw : b ≠ w := fun h ↦ by
      rw [h, SimpleGraph.dist_self] at hdist_b; omega
    have hne_edge : s(a, b) ≠ s(u, w) := fun heq ↦ by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hbw rfl
      · exact haw rfl
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨pa.concat hab, by
        rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
        simp [hpa, hne_edge.symm]⟩⟩
    have hle := hamax b hbS; omega
  exact ⟨⟨a, ha_leaf⟩, pa, hpa⟩

private lemma exists_outer_ring_walk_no_treeEdge (H : CubicHalinGraph V D) (a b : H.Leaf) :
    ∃ w : H.treelikeSnark.Walk (.treeVert a.1) (.treeVert b.1),
      ∀ u v : V, s(.treeVert u, .treeVert v) ∉ w.edges := by
  have hstep : ∀ x : H.Leaf,
      ∃ w : H.treelikeSnark.Walk (.leafSplit x false) (.leafSplit (H.succLeaf x) false),
        ∀ u v : V, s(.treeVert u, .treeVert v) ∉ w.edges := fun x ↦ by
    obtain ⟨wp, hwp⟩ := exists_walk_pole_only_poleEdges H x .l₁ .r₁
    refine ⟨Walk.cons (by simp : H.treelikeSnark.Adj (.leafSplit x false) (.poleVert x .l₁))
      (wp.concat (by simp : H.treelikeSnark.Adj (.poleVert x .r₁)
        (.leafSplit (H.succLeaf x) false))), fun u v hmem ↦ ?_⟩
    simp only [Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | hmid | h2
    · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · obtain ⟨p, q, hpq⟩ := hwp _ hmid
      rw [Sym2.eq_iff] at hpq; rcases hpq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  obtain ⟨k, hk⟩ := (H.succLeaf_sameCycle a b).exists_nat_pow_eq
  have hpow : ∀ n : ℕ,
      ∃ w : H.treelikeSnark.Walk (.leafSplit a false) (.leafSplit ((H.succLeaf ^ n) a) false),
        ∀ u v : V, s(.treeVert u, .treeVert v) ∉ w.edges := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨Walk.nil.copy rfl (by simp), fun u v hm ↦ by simp at hm⟩
    | succ n ih =>
      obtain ⟨w1, hw1⟩ := ih
      obtain ⟨w2, hw2⟩ := hstep ((H.succLeaf ^ n) a)
      refine ⟨(w1.append w2).copy rfl (by rw [pow_succ', Equiv.Perm.mul_apply]), fun u v hm ↦ ?_⟩
      rw [Walk.edges_copy, Walk.edges_append, List.mem_append] at hm
      exact hm.elim (hw1 u v) (hw2 u v)
  obtain ⟨w_ring, hw_ring⟩ := hpow k
  let w_ring' := w_ring.copy rfl (congrArg (fun z ↦ TreelikeVert.leafSplit z false) hk)
  refine ⟨Walk.cons (by simp : H.treelikeSnark.Adj (.treeVert a.1) (.leafSplit a false))
    (w_ring'.concat (by simp : H.treelikeSnark.Adj (.leafSplit b false) (.treeVert b.1))),
    fun u v hm ↦ ?_⟩
  simp only [Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
    List.mem_append, List.not_mem_nil, or_false] at hm
  rcases hm with h1 | hmid | h2
  · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  · exact hw_ring u v (by simpa [w_ring'] using hmid)
  · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h

/-- Every treelike snark `H.treelikeSnark` is bridgeless (`Manuscript.tex`, line 79). -/
theorem CubicHalinGraph.isBridgeless_treelikeSnark (H : CubicHalinGraph V D) :
    H.treelikeSnark.IsBridgeless := by
  rw [isBridgeless_iff_forall_adj]
  have bypass_split_pole : ∀ (x y : H.Leaf) (b : Bool) (p : PetersenPoleVert),
      H.treelikeSnark.Adj (.leafSplit x b) (.poleVert y p) →
      ¬ H.treelikeSnark.IsBridge s(.leafSplit x b, .poleVert y p) := fun x y b p hadj ↦ by
    have hother : ∃ q : PetersenPoleVert,
        H.treelikeSnark.Adj (.leafSplit x (!b)) (.poleVert y q) := by
      cases b <;> simp only [treelikeSnark_adj_leafSplit_false_poleVert,
        treelikeSnark_adj_leafSplit_true_poleVert, Bool.not_false, Bool.not_true] at hadj ⊢
      · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨.l₂, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨.r₂, Or.inr ⟨rfl, rfl⟩⟩
      · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨.l₁, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨.r₁, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨q, hq⟩ := hother
    obtain ⟨wp, hwp⟩ := exists_walk_pole_only_poleEdges H y q p
    refine not_isBridge_of_walk_avoid
      (Walk.cons (by simp : H.treelikeSnark.Adj (.leafSplit x b) (.treeVert x.1))
        (Walk.cons (by simp : H.treelikeSnark.Adj (.treeVert x.1) (.leafSplit x (!b)))
          (Walk.cons hq wp))) ?_
    simp only [Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> cases h1
    · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> cases h1
    · intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Bool.not_ne_self b (TreelikeVert.leafSplit.inj h1).2.symm
      · cases h1
    · intro hm; obtain ⟨a, c, hac⟩ := hwp _ hm
      rw [Sym2.eq_iff] at hac; rcases hac with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  have bypass_tree_split : ∀ (x : H.Leaf) (b : Bool),
      ¬ H.treelikeSnark.IsBridge s(.treeVert x.1, .leafSplit x b) := fun x b ↦ by
    let p : PetersenPoleVert := if b then .l₂ else .l₁
    let q : PetersenPoleVert := if b then .l₁ else .l₂
    have hq : H.treelikeSnark.Adj (.leafSplit x (!b)) (.poleVert x q) := by cases b <;> simp [q]
    have hp : H.treelikeSnark.Adj (.poleVert x p) (.leafSplit x b) := by cases b <;> simp [p]
    obtain ⟨wp, hwp⟩ := exists_walk_pole_only_poleEdges H x q p
    refine not_isBridge_of_walk_avoid
      (Walk.cons (by simp : H.treelikeSnark.Adj (.treeVert x.1) (.leafSplit x (!b)))
        (Walk.cons hq (wp.concat hp))) ?_
    simp only [Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
      · exact Bool.not_ne_self b (TreelikeVert.leafSplit.inj h1).2.symm
      · cases h1
    · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · intro hm; obtain ⟨a, c, hac⟩ := hwp _ hm
      rw [Sym2.eq_iff] at hac; rcases hac with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  intro u w hadj
  cases u with
  | treeVert u =>
    cases w with
    | treeVert w =>
      obtain ⟨a, pa, hpa⟩ := exists_leaf_walk_avoid_treeEdge H hadj
      obtain ⟨b, pb, hpb⟩ := exists_leaf_walk_avoid_treeEdge H hadj.symm
      obtain ⟨wr, hwr⟩ := exists_outer_ring_walk_no_treeEdge H a b
      let pa' : H.treelikeSnark.Walk (.treeVert u) (.treeVert a.1) := pa.map (treeVert_hom H)
      let pb' : H.treelikeSnark.Walk (.treeVert b.1) (.treeVert w) :=
        pb.reverse.map (treeVert_hom H)
      refine not_isBridge_of_walk_avoid ((pa'.append wr).append pb') ?_
      simp only [Walk.edges_append, List.mem_append, not_or]
      refine ⟨⟨?_, hwr u w⟩, ?_⟩
      · intro hm
        have hm' : s(.treeVert u, .treeVert w) ∈ pa.edges.map (Sym2.map (treeVert_hom H)) :=
          (Walk.edges_map (treeVert_hom H) pa) ▸ hm
        rw [List.mem_map] at hm'
        obtain ⟨e, he, hmap⟩ := hm'
        have htarget : Sym2.map (treeVert_hom H) s(u, w) = s(.treeVert u, .treeVert w) := rfl
        have hinj : Function.Injective (treeVert_hom H) := fun _ _ h ↦ TreelikeVert.treeVert.inj h
        exact hpa (Sym2.map.injective hinj (hmap.trans htarget.symm) ▸ he)
      · intro hm
        have hm' : s(.treeVert u, .treeVert w) ∈
            pb.reverse.edges.map (Sym2.map (treeVert_hom H)) :=
          (Walk.edges_map (treeVert_hom H) pb.reverse) ▸ hm
        rw [List.mem_map] at hm'
        obtain ⟨e, he, hmap⟩ := hm'
        have htarget : Sym2.map (treeVert_hom H) s(w, u) = s(.treeVert u, .treeVert w) :=
          Sym2.eq_swap
        have hinj : Function.Injective (treeVert_hom H) := fun _ _ h ↦ TreelikeVert.treeVert.inj h
        rw [Walk.edges_reverse, List.mem_reverse] at he
        exact hpb (Sym2.map.injective hinj (hmap.trans htarget.symm) ▸ he)
    | leafSplit x b =>
      simp only [treelikeSnark_adj_treeVert_leafSplit] at hadj; subst hadj
      exact bypass_tree_split x b
    | poleVert y p => exact hadj.elim
  | leafSplit x b =>
    cases w with
    | treeVert v =>
      simp only [treelikeSnark_adj_leafSplit_treeVert] at hadj; subst hadj
      rw [Sym2.eq_swap]; exact bypass_tree_split x b
    | leafSplit y b' => exact ((treelikeSnark_adj_leafSplit_leafSplit H x y b b').mp hadj).elim
    | poleVert y p => exact bypass_split_pole x y b p hadj
  | poleVert x p =>
    cases w with
    | treeVert v => exact hadj.elim
    | leafSplit y b =>
      rw [Sym2.eq_swap]; exact bypass_split_pole y x b p hadj.symm
    | poleVert y q =>
      simp only [treelikeSnark_adj_poleVert_poleVert] at hadj
      obtain ⟨rfl, hpq⟩ := hadj
      have hnb := (isBridgeless_iff_forall_adj.mp petersenPoleGraph_isBridgeless) p q hpq
      rw [isBridge_iff, reachable_deleteEdges_iff_exists_walk, not_not] at hnb
      obtain ⟨w₀, hw₀⟩ := hnb
      let w₀' : H.treelikeSnark.Walk (.poleVert x p) (.poleVert x q) := w₀.map (poleVert_hom H x)
      refine not_isBridge_of_walk_avoid w₀' fun hm ↦ ?_
      have hm' : s(.poleVert x p, .poleVert x q) ∈ w₀.edges.map (Sym2.map (poleVert_hom H x)) :=
        (Walk.edges_map (poleVert_hom H x) w₀) ▸ hm
      rw [List.mem_map] at hm'
      obtain ⟨e, he, hmap⟩ := hm'
      have htarget : Sym2.map (poleVert_hom H x) s(p, q) = s(.poleVert x p, .poleVert x q) := rfl
      have hinj : Function.Injective (poleVert_hom H x) := fun _ _ h ↦ by cases h; rfl
      exact hw₀ (Sym2.map.injective hinj (hmap.trans htarget.symm) ▸ he)

/-! ### 5. Class II (Non-$3$-Edge-Colourability) and Snark Classification -/

private lemma fin3_eq_of_ne_pair {a b x y : Fin 3} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hay : a ≠ y) (hby : b ≠ y) : x = y := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> first | rfl | contradiction

/-- Every treelike snark `H.treelikeSnark` is Class II (does not admit a proper $3$-edge-colouring).
This follows directly from the Petersen $4$-pole boundary-pair equality theorem
(`petersenFourPole_dangling_color_eq_of_isProperThreeEdgeColoring`). -/
theorem CubicHalinGraph.not_colorable_lineGraph_three_treelikeSnark (H : CubicHalinGraph V D) :
    ¬ H.treelikeSnark.lineGraph.Colorable 3 := by
  rw [colorable_lineGraph_iff_exists_isProperEdgeColoring]
  rintro ⟨c, hc⟩
  rw [isProperEdgeColoring_iff_forall_adj] at hc
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp
    (by have := H.three_le_card_leaf; omega : 0 < Fintype.card H.Leaf)
  have hpole : ∀ y : H.Leaf,
      c ⟨s(.leafSplit y false, .poleVert y .l₁), by simp⟩ =
        c ⟨s(.leafSplit y true, .poleVert y .l₂), by simp⟩ ∧
      c ⟨s(.leafSplit (H.succLeaf y) false, .poleVert y .r₁), by simp⟩ =
        c ⟨s(.leafSplit (H.succLeaf y) true, .poleVert y .r₂), by simp⟩ := fun y ↦ by
    let c_int : Sym2 PetersenPoleVert → Fin 3 := fun e ↦
      if h : e ∈ petersenPoleGraph.edgeSet then
        c ⟨Sym2.map (poleVert_hom H y) e, by
          induction e using Sym2.ind with | _ p q =>
            change H.treelikeSnark.Adj (.poleVert y p) (.poleVert y q)
            exact ⟨rfl, h⟩⟩
      else 0
    have hc_int_apply : ∀ {p q : PetersenPoleVert} (hpq : petersenPoleGraph.Adj p q),
        c_int s(p, q) = c ⟨s(.poleVert y p, .poleVert y q), ⟨rfl, hpq⟩⟩ := fun hpq ↦ by
      simp only [c_int, mem_edgeSet, hpq, ↓reduceDIte]; rfl
    let c_dang : PetersenDangling → Fin 3
      | .l₁ => c ⟨s(.leafSplit y false, .poleVert y .l₁), by simp⟩
      | .l₂ => c ⟨s(.leafSplit y true, .poleVert y .l₂), by simp⟩
      | .r₁ => c ⟨s(.leafSplit (H.succLeaf y) false, .poleVert y .r₁), by simp⟩
      | .r₂ => c ⟨s(.leafSplit (H.succLeaf y) true, .poleVert y .r₂), by simp⟩
    have hprop : petersenFourPole.IsProperThreeEdgeColoring c_int c_dang := by
      rw [Multipole.isProperThreeEdgeColoring_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro v u₁ u₂ h₁ h₂ hne heq
        rw [hc_int_apply h₁, hc_int_apply h₂] at heq
        have hEq := hc (.poleVert y v) (.poleVert y u₁) (.poleVert y u₂) ⟨rfl, h₁⟩ ⟨rfl, h₂⟩ heq
        exact hne (by cases hEq; rfl)
      · intro v u d hvu hdv heq
        rw [hc_int_apply hvu] at heq
        have hstep : ∀ (z : H.Leaf) (b : Bool) (p : PetersenPoleVert)
            (hpu : petersenPoleGraph.Adj p u)
            (hadj : H.treelikeSnark.Adj (.poleVert y p) (.leafSplit z b)),
            c ⟨s(.poleVert y p, .poleVert y u), ⟨rfl, hpu⟩⟩ =
              c ⟨s(.leafSplit z b, .poleVert y p), hadj.symm⟩ → False := fun z b p hpu hadj h ↦ by
          have hs : (⟨s(.leafSplit z b, .poleVert y p), hadj.symm⟩ : H.treelikeSnark.edgeSet) =
              ⟨s(.poleVert y p, .leafSplit z b), hadj⟩ := Subtype.ext Sym2.eq_swap
          rw [hs] at h
          have hEq := hc (.poleVert y p) (.poleVert y u) (.leafSplit z b) ⟨rfl, hpu⟩ hadj h
          cases hEq
        cases d
        · change PetersenPoleVert.l₁ = v at hdv; subst hdv
          exact hstep y false .l₁ hvu (by simp) heq
        · change PetersenPoleVert.l₂ = v at hdv; subst hdv
          exact hstep y true .l₂ hvu (by simp) heq
        · change PetersenPoleVert.r₁ = v at hdv; subst hdv
          exact hstep (H.succLeaf y) false .r₁ hvu (by simp) heq
        · change PetersenPoleVert.r₂ = v at hdv; subst hdv
          exact hstep (H.succLeaf y) true .r₂ hvu (by simp) heq
      · intro d₁ d₂ h12 hne; cases d₁ <;> cases d₂ <;> first | exact (hne rfl).elim | cases h12
    exact petersenFourPole_dangling_color_eq_of_isProperThreeEdgeColoring hprop
  have hR := (hpole x).1
  have hL := (hpole (H.succLeaf.symm x)).2
  simp only [Equiv.apply_symm_apply] at hL
  let a₁ := c ⟨s(.leafSplit x false, .poleVert x .l₁), by simp⟩
  let b₁ := c ⟨s(.leafSplit x false, .poleVert (H.succLeaf.symm x) .r₁), by simp⟩
  let e₁ := c ⟨s(.leafSplit x false, .treeVert x.1), by simp⟩
  let e₂ := c ⟨s(.leafSplit x true, .treeVert x.1), by simp⟩
  have hab : a₁ ≠ b₁ := fun h ↦ by
    have := hc (.leafSplit x false) (.poleVert x .l₁) (.poleVert (H.succLeaf.symm x) .r₁)
      (by simp) (by simp) h
    exact H.succLeaf_symm_ne_self x (TreelikeVert.poleVert.inj this).1.symm
  have hae₁ : a₁ ≠ e₁ := fun h ↦ by
    have := hc (.leafSplit x false) (.poleVert x .l₁) (.treeVert x.1) (by simp) (by simp) h
    cases this
  have hbe₁ : b₁ ≠ e₁ := fun h ↦ by
    have := hc (.leafSplit x false) (.poleVert (H.succLeaf.symm x) .r₁) (.treeVert x.1)
      (by simp) (by simp) h
    cases this
  have hae₂ : a₁ ≠ e₂ := fun h ↦ by
    have := hc (.leafSplit x true) (.poleVert x .l₂) (.treeVert x.1)
      (by simp) (by simp) (hR.symm.trans h)
    cases this
  have hbe₂ : b₁ ≠ e₂ := fun h ↦ by
    have := hc (.leafSplit x true) (.poleVert (H.succLeaf.symm x) .r₂) (.treeVert x.1)
      (by simp) (by simp) (hL.symm.trans h)
    cases this
  have he12 : e₁ = e₂ := fin3_eq_of_ne_pair hab hae₁ hbe₁ hae₂ hbe₂
  have hcontr : TreelikeVert.leafSplit x false = TreelikeVert.leafSplit x true := by
    refine hc (.treeVert x.1) (.leafSplit x false) (.leafSplit x true) (by simp) (by simp) ?_
    have hs1 : (⟨s(.treeVert x.1, .leafSplit x false), by simp⟩ : H.treelikeSnark.edgeSet) =
        ⟨s(.leafSplit x false, .treeVert x.1), by simp⟩ := Subtype.ext Sym2.eq_swap
    have hs2 : (⟨s(.treeVert x.1, .leafSplit x true), by simp⟩ : H.treelikeSnark.edgeSet) =
        ⟨s(.leafSplit x true, .treeVert x.1), by simp⟩ := Subtype.ext Sym2.eq_swap
    rw [hs1, hs2]; exact he12
  cases hcontr

/-- A **snark** in the sense of `Manuscript.tex` (Section 1, line 51): a finite connected
bridgeless $3$-regular (cubic) simple graph that is Class II (not properly $3$-edge-colourable). -/
def IsSnark {W : Type u} (G : SimpleGraph W) [G.LocallyFinite] : Prop :=
  Finite W ∧ G.Connected ∧ G.IsRegularOfDegree 3 ∧ G.IsBridgeless ∧ ¬ G.lineGraph.Colorable 3

theorem isSnark_iff {W : Type u} (G : SimpleGraph W) [G.LocallyFinite] :
    IsSnark G ↔
      Finite W ∧ G.Connected ∧ G.IsRegularOfDegree 3 ∧ G.IsBridgeless ∧
        ¬ G.lineGraph.Colorable 3 := by rfl

/-- Every `H.treelikeSnark` is a snark (finite, connected, cubic, bridgeless, and Class II). -/
theorem CubicHalinGraph.isSnark_treelikeSnark (H : CubicHalinGraph V D) :
    IsSnark H.treelikeSnark :=
  ⟨inferInstance, H.connected_treelikeSnark, H.isRegularOfDegree_treelikeSnark,
    H.isBridgeless_treelikeSnark, H.not_colorable_lineGraph_three_treelikeSnark⟩

/-- A simple graph `G` is a **treelike snark** (`Manuscript.tex`, Section 2, lines 79–84) if it is
isomorphic to `H.treelikeSnark` for some finite cubic Halin graph `H`. -/
def IsTreelikeSnark {W : Type u} (G : SimpleGraph W) : Prop :=
  ∃ (n m : ℕ) (H : CubicHalinGraph (Fin n) (Fin m)), Nonempty (G ≃g H.treelikeSnark)

theorem isTreelikeSnark_iff {W : Type u} (G : SimpleGraph W) :
    IsTreelikeSnark G ↔
      ∃ (n m : ℕ) (H : CubicHalinGraph (Fin n) (Fin m)), Nonempty (G ≃g H.treelikeSnark) := by rfl

theorem IsTreelikeSnark.of_iso {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (e : G₁ ≃g G₂) (h : IsTreelikeSnark G₂) : IsTreelikeSnark G₁ := by
  obtain ⟨n, m, H, ⟨φ⟩⟩ := h
  exact ⟨n, m, H, ⟨e.trans φ⟩⟩

/-- Every treelike snark is a snark (finite, connected, $3$-regular, bridgeless, Class II). -/
theorem IsTreelikeSnark.isSnark {W : Type u} {G : SimpleGraph W} [G.LocallyFinite]
    (hG : IsTreelikeSnark G) : IsSnark G := by
  obtain ⟨n, m, H, ⟨e⟩⟩ := hG
  have hS := H.isSnark_treelikeSnark
  refine ⟨Finite.of_equiv _ e.toEquiv.symm, e.connected_iff.mpr hS.2.1, fun v ↦ ?_,
    e.isBridgeless_iff.mpr hS.2.2.2.1, fun hcol ↦ ?_⟩
  · rw [← card_neighborSet_eq_degree]
    have := H.isRegularOfDegree_treelikeSnark (e v)
    rw [← card_neighborSet_eq_degree] at this
    exact (Fintype.card_congr (e.mapNeighborSet v)).trans this
  · rw [colorable_lineGraph_iff_exists_isProperEdgeColoring] at hcol
    obtain ⟨c, hc⟩ := hcol
    exact hS.2.2.2.2 (colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
      ⟨c.pullback e.symm.toHom, hc.pullback_of_injective e.symm.toHom e.symm.injective⟩)

/-- No treelike snark is isomorphic to the Petersen graph (every treelike snark has at least `34`
vertices, whereas the Petersen graph has `10`). -/
theorem IsTreelikeSnark.isEmpty_iso_petersenGraph {W : Type u} {G : SimpleGraph W}
    (hG : IsTreelikeSnark G) : IsEmpty (G ≃g petersenGraph) := by
  obtain ⟨n, m, H, ⟨e⟩⟩ := hG
  refine ⟨fun φ ↦ ?_⟩
  have hcard := Fintype.card_congr (e.symm.trans φ).toEquiv
  have h34 := thirtyFour_le_card_treelikeVert H
  simp at hcard; omega

end TreelikeConstruction

end Papers.arxiv_2102_07667
