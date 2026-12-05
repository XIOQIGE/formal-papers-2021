module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Caraceni, Michael Fuchs,
   Guan-Ru Yu, "Bijections for Ranked Tree-Child Networks", arXiv:2105.10137 (v2),
   https://arxiv.org/abs/2105.10137 (Discrete Mathematics 345(9), 112944, 2022,
   https://doi.org/10.1016/j.disc.2022.112944). Original paper copyright (c) 2021-2022 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors or licensors is implied.
-/

public import PaperLib.Combinatorics.PhylogeneticTree.Shape
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Order.Prod.Lex.Basic

import PaperLib.Order.Partition.PairingRotation

/-!
# Labeled Tree Growth, Largest-Leaf Contraction, and Odd Double-Factorial Enumeration

This module formalizes the labeled tree-growth bijection onto phylogenetic trees established by
Caraceni, Fuchs, and Yu (*Bijections for Ranked Tree-Child Networks*, `arXiv:2105.10137v2`)
under standard Lean axioms:

1. **Containment choices (`RankContainmentChoice`, `snocChoiceEquiv`)**: Top-down choice tuples
   `∀ k : Fin n, RankContainmentChoice k.val` with cardinality `(2 * n - 1)‼`.
2. **Internal-and-leaf labeled growth trees (`LabeledGrowthTree`, `CanonicalGrowthTree`)**:
   Rooted planar binary trees with leaf labels $1, \ldots, \ell$ and internal barred labels
   $\overline{1}, \ldots, \overline{\ell - 1}$ ordered by
   $1 < \cdots < \ell < \overline{1} < \cdots < \overline{\ell - 1}$ (`topKey`).
3. **Growth rules `(a)`/`(b)` and contraction (`growthStep`, `contractMaxGrowth`,
   `growthStepEquiv`, `choicesEquiv`)**: Explicit step-by-step equivalence between choice
   tuples and `CanonicalGrowthTree n`.
4. **Phylogenetic tree bijection, largest-leaf contraction, and Semple--Steel count
   (`equivPhylogeneticTree`, `contractMaxLeaf`, `card_phylogeneticTree_eq_doubleFactorial`)**:
   Forgetting internal barred labels bijects `CanonicalGrowthTree n` onto `PhylogeneticTree n`
   intertwining largest-bar contraction with largest-leaf contraction, yielding `(2 * n - 1)‼`
   together with canonical benchmark trees (`fig12GrowthTree`, `fig13PhylogeneticTree`).
-/

@[expose] public section

namespace Papers.arxiv_2105_10137

open scoped Nat

/-! ### 1. Top-Down Containment Decisions and Odd Double-Factorial Count -/

/-- The `1 + 2 * m` containment decisions at rank `m + 2`: `.inl ()` keeps the branching event
`(c₁, c₂)`, while `.inr (i, useRight)` connects the `i`-th remaining lineage (`i : Fin m`) with
`c₁` (`useRight = false`) or `c₂` (`useRight = true`). -/
abbrev RankContainmentChoice (m : ℕ) : Type := Unit ⊕ (Fin m × Bool)

/-- Number of containment decisions at rank `m + 2` is `2 * m + 1`. -/
theorem card_rankContainmentChoice (m : ℕ) :
    Fintype.card (RankContainmentChoice m) = 2 * m + 1 := by
  change Fintype.card (Unit ⊕ (Fin m × Bool)) = 2 * m + 1
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Number of `n`-step top-down containment choice sequences is `(2 * n - 1)‼`. -/
theorem card_pi_rankContainmentChoice (n : ℕ) :
    Fintype.card (∀ k : Fin n, RankContainmentChoice k.val) = (2 * n - 1)‼ := by
  rw [Fintype.card_pi]; simp only [card_rankContainmentChoice]
  exact (Nat.doubleFactorial_two_mul_sub_one_eq_prod_fin n).symm

/-- Computable equivalence appending a bottom-rank choice `RankContainmentChoice m` at `Fin.last m`
of a top-down choice tuple `(∀ k : Fin m, RankContainmentChoice k.val)`. -/
def snocChoiceEquiv (m : ℕ) :
    (∀ k : Fin m, RankContainmentChoice k.val) × RankContainmentChoice m ≃
      (∀ k : Fin (m + 1), RankContainmentChoice k.val) where
  toFun p := Fin.lastCases (motive := fun k : Fin (m + 1) ↦ RankContainmentChoice k.val) p.2 p.1
  invFun f := (fun k ↦ f k.castSucc, f (Fin.last m))
  left_inv _ := Prod.ext (funext fun k ↦ by simp) (by simp)
  right_inv f := funext fun i ↦ Fin.lastCases (by simp) (fun k ↦ by simp) i

@[simp] theorem snocChoiceEquiv_apply_castSucc {m : ℕ}
    (f : ∀ k : Fin m, RankContainmentChoice k.val) (ch : RankContainmentChoice m) (k : Fin m) :
    snocChoiceEquiv m (f, ch) k.castSucc = f k := by simp [snocChoiceEquiv]

@[simp] theorem snocChoiceEquiv_apply_last {m : ℕ}
    (f : ∀ k : Fin m, RankContainmentChoice k.val) (ch : RankContainmentChoice m) :
    snocChoiceEquiv m (f, ch) (Fin.last m) = ch := by simp [snocChoiceEquiv]

/-! ### 2. Internal-and-Leaf Labeled Growth Trees and Total Order -/

/-- A rooted planar binary tree whose leaves carry natural-number labels $1, \ldots, \ell$ and whose
internal binary vertices carry barred labels $\overline{1}, \ldots, \overline{\ell - 1}$. -/
inductive LabeledGrowthTree : Type where
  | leaf (label : ℕ) : LabeledGrowthTree
  | node (barLabel : ℕ) (left right : LabeledGrowthTree) : LabeledGrowthTree
  deriving DecidableEq, Repr

namespace LabeledGrowthTree

/-- Forget all internal barred labels of a `LabeledGrowthTree`. -/
def forgetBar : LabeledGrowthTree → BinaryTreeShape ℕ
  | .leaf a => .leaf a
  | .node _ l r => .branch l.forgetBar r.forgetBar

@[simp, grind =] theorem forgetBar_leaf (a : ℕ) : (leaf a).forgetBar = .leaf a := rfl
@[simp, grind =] theorem forgetBar_node (b : ℕ) (l r : LabeledGrowthTree) :
    (node b l r).forgetBar = .branch l.forgetBar r.forgetBar := rfl

/-- Left-to-right list of leaf labels of a `LabeledGrowthTree`. -/
def leafLabels : LabeledGrowthTree → List ℕ
  | .leaf a => [a]
  | .node _ l r => l.leafLabels ++ r.leafLabels

@[simp, grind =] theorem leafLabels_leaf (a : ℕ) : (leaf a).leafLabels = [a] := rfl
@[simp, grind =] theorem leafLabels_node (b : ℕ) (l r : LabeledGrowthTree) :
    (node b l r).leafLabels = l.leafLabels ++ r.leafLabels := rfl
@[simp] theorem leafLabels_forgetBar (τ : LabeledGrowthTree) :
    τ.forgetBar.leafLabels = τ.leafLabels := by
  induction τ with | leaf _ => rfl | node _ _ _ ihl ihr => simp [ihl, ihr]

/-- Preorder list of internal barred labels of a `LabeledGrowthTree`. -/
def barLabels : LabeledGrowthTree → List ℕ
  | .leaf _ => []
  | .node b l r => b :: (l.barLabels ++ r.barLabels)

@[simp, grind =] theorem barLabels_leaf (a : ℕ) : (leaf a).barLabels = [] := rfl
@[simp, grind =] theorem barLabels_node (b : ℕ) (l r : LabeledGrowthTree) :
    (node b l r).barLabels = b :: (l.barLabels ++ r.barLabels) := rfl

/-- Minimum leaf label occurring in a `LabeledGrowthTree`. -/
def minLeaf : LabeledGrowthTree → ℕ
  | .leaf a => a
  | .node _ l r => min l.minLeaf r.minLeaf

@[simp, grind =] theorem minLeaf_leaf (a : ℕ) : (leaf a).minLeaf = a := rfl
@[simp, grind =] theorem minLeaf_node (b : ℕ) (l r : LabeledGrowthTree) :
    (node b l r).minLeaf = min l.minLeaf r.minLeaf := rfl
@[simp] theorem minLabel_forgetBar (τ : LabeledGrowthTree) : τ.forgetBar.minLabel = τ.minLeaf := by
  induction τ with | leaf _ => rfl | node _ _ _ ihl ihr => simp [ihl, ihr]

/-- The minimum leaf label of `τ` occurs in `τ.leafLabels`. -/
theorem minLeaf_mem_leafLabels (τ : LabeledGrowthTree) : τ.minLeaf ∈ τ.leafLabels := by
  rw [← minLabel_forgetBar, ← leafLabels_forgetBar]
  exact BinaryTreeShape.minLabel_mem_leafLabels τ.forgetBar

/-- Root label key modeling $1 < \cdots < \ell < \overline{1} < \cdots < \overline{\ell - 1}$ via
`toLex (false, x)` on `.leaf x` and `toLex (true, b)` on `.node b _ _`. -/
def topKey : LabeledGrowthTree → Bool ×ₗ ℕ
  | .leaf x => toLex (false, x)
  | .node b _ _ => toLex (true, b)

@[simp, grind =] theorem topKey_leaf (x : ℕ) : (leaf x).topKey = toLex (false, x) := rfl
@[simp, grind =] theorem topKey_node (b : ℕ) (l r : LabeledGrowthTree) :
    (node b l r).topKey = toLex (true, b) := rfl

/-- Every leaf label precedes every barred internal label in the `topKey` order. -/
theorem topKey_leaf_lt_node (x b : ℕ) (l r : LabeledGrowthTree) :
    (leaf x).topKey < (node b l r).topKey := Prod.Lex.left _ _ Bool.false_lt_true

/-- Two leaf nodes compare in `topKey` according to their natural-number labels. -/
theorem topKey_leaf_lt_leaf_iff (x y : ℕ) : (leaf x).topKey < (leaf y).topKey ↔ x < y := by
  simp [topKey, Prod.Lex.lt_iff]

/-- Two barred internal nodes compare in `topKey` according to their barred labels. -/
theorem topKey_node_lt_node_iff (b₁ b₂ : ℕ) (l₁ r₁ l₂ r₂ : LabeledGrowthTree) :
    (node b₁ l₁ r₁).topKey < (node b₂ l₂ r₂).topKey ↔ b₁ < b₂ := by simp [topKey, Prod.Lex.lt_iff]

/-- Two subtrees with disjoint leaf-label and bar-label sets have distinct `topKey`s. -/
theorem topKey_ne_of_disjoint {l r : LabeledGrowthTree}
    (hleaf : ∀ x ∈ l.leafLabels, ∀ y ∈ r.leafLabels, x ≠ y)
    (hbar : ∀ b₁ ∈ l.barLabels, ∀ b₂ ∈ r.barLabels, b₁ ≠ b₂) : l.topKey ≠ r.topKey := by
  cases l <;> cases r <;> intro h
  · exact hleaf _ (by simp) _ (by simp) (congrArg (Prod.snd ∘ ofLex) h)
  · exact Bool.false_ne_true (congrArg (Prod.fst ∘ ofLex) h)
  · exact Bool.false_ne_true.symm (congrArg (Prod.fst ∘ ofLex) h)
  · exact hbar _ (by simp) _ (by simp) (congrArg (Prod.snd ∘ ofLex) h)

/-- Canonical sibling ordering: left minimum leaf strictly below right minimum leaf at each node. -/
def IsCanonical : LabeledGrowthTree → Prop
  | .leaf _ => True
  | .node _ l r => l.minLeaf < r.minLeaf ∧ l.IsCanonical ∧ r.IsCanonical

@[simp] theorem isCanonical_leaf (a : ℕ) : (leaf a).IsCanonical := trivial
@[simp, grind =] theorem isCanonical_node_iff (b : ℕ) (l r : LabeledGrowthTree) :
    (node b l r).IsCanonical ↔ l.minLeaf < r.minLeaf ∧ l.IsCanonical ∧ r.IsCanonical := Iff.rfl
@[simp] theorem isCanonical_forgetBar_iff (τ : LabeledGrowthTree) :
    τ.forgetBar.IsCanonical ↔ τ.IsCanonical := by
  induction τ with
  | leaf _ => rfl
  | node _ _ _ ihl ihr => simp [BinaryTreeShape.isCanonical_branch_iff, ihl, ihr]

/-- Growth-bar invariant: every internal `.node b l r` satisfies `b + 1 = r.minLeaf`. -/
def HasGrowthBars : LabeledGrowthTree → Prop
  | .leaf _ => True
  | .node b l r => b + 1 = r.minLeaf ∧ l.HasGrowthBars ∧ r.HasGrowthBars

@[simp] theorem hasGrowthBars_leaf (a : ℕ) : (leaf a).HasGrowthBars := trivial
@[simp, grind =] theorem hasGrowthBars_node_iff (b : ℕ) (l r : LabeledGrowthTree) :
    (node b l r).HasGrowthBars ↔ b + 1 = r.minLeaf ∧ l.HasGrowthBars ∧ r.HasGrowthBars := Iff.rfl

/-- Stage-`k` canonical growth tree predicate on leaves `1, ..., k + 1`. -/
def IsCanonicalGrowth (k : ℕ) (τ : LabeledGrowthTree) : Prop :=
  τ.IsCanonical ∧ τ.HasGrowthBars ∧ τ.leafLabels.Perm (List.range' 1 (k + 1))

@[simp, grind =] theorem isCanonicalGrowth_iff (k : ℕ) (τ : LabeledGrowthTree) :
    τ.IsCanonicalGrowth k ↔
      τ.IsCanonical ∧ τ.HasGrowthBars ∧ τ.leafLabels.Perm (List.range' 1 (k + 1)) := Iff.rfl

private lemma cons_append_perm {α : Type*} (a : α) :
    ∀ (xs ys : List α), (a :: (xs ++ ys)).Perm (xs ++ a :: ys)
  | [], _ => List.Perm.refl _
  | x :: xs, ys => (List.Perm.swap x a (xs ++ ys)).trans ((cons_append_perm a xs ys).cons x)

private lemma minLeaf_cons_map_barLabels_perm {τ : LabeledGrowthTree}
    (hc : τ.IsCanonical) (hb : τ.HasGrowthBars) :
    (τ.minLeaf :: τ.barLabels.map (· + 1)).Perm τ.leafLabels := by
  induction τ with
  | leaf a => exact List.Perm.refl [a]
  | node b l r ihl ihr =>
    rcases hc with ⟨hlt, hcl, hcr⟩; rcases hb with ⟨hbeq, hbl, hbr⟩
    simp only [minLeaf_node, min_eq_left hlt.le, barLabels_node, List.map_cons, List.map_append,
      hbeq, leafLabels_node]
    exact ((cons_append_perm r.minLeaf (l.barLabels.map (· + 1))
      (r.barLabels.map (· + 1))).cons l.minLeaf).trans ((ihl hcl hbl).append (ihr hcr hbr))

private lemma map_add_one_range' :
    ∀ (a k : ℕ), (List.range' a k).map (· + 1) = List.range' (a + 1) k
  | _, 0 => rfl
  | a, k + 1 => congrArg ((a + 1) :: ·) (map_add_one_range' (a + 1) k)

private lemma map_sub_one_map_add_one : ∀ (xs : List ℕ), (xs.map (· + 1)).map (· - 1) = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (map_sub_one_map_add_one xs)

/-- Forgetting bar labels of any `IsCanonicalGrowth k` tree yields a `PhylogeneticTree k`. -/
theorem IsCanonicalGrowth.isPhylogeneticTree_forgetBar {k : ℕ} {τ : LabeledGrowthTree}
    (hτ : τ.IsCanonicalGrowth k) : IsPhylogeneticTree k τ.forgetBar :=
  ⟨(isCanonical_forgetBar_iff τ).mpr hτ.1, (leafLabels_forgetBar τ).symm ▸ hτ.2.2⟩

/-- Every `IsCanonicalGrowth k` tree has minimum leaf label `1`. -/
theorem IsCanonicalGrowth.minLeaf_eq_one {k : ℕ} {τ : LabeledGrowthTree}
    (hτ : τ.IsCanonicalGrowth k) : τ.minLeaf = 1 := by
  have hmem : τ.minLeaf ∈ List.range' 1 (k + 1) := hτ.2.2.mem_iff.mp (minLeaf_mem_leafLabels τ)
  have h1 : 1 ∈ τ.forgetBar.leafLabels := by
    rw [leafLabels_forgetBar]; exact hτ.2.2.mem_iff.mpr (List.mem_range'_1.mpr ⟨le_rfl, by omega⟩)
  have hle : τ.minLeaf ≤ 1 := by
    rw [← minLabel_forgetBar]; exact BinaryTreeShape.minLabel_le_of_mem_leafLabels h1
  have hge := (List.mem_range'_1.mp hmem).1; omega

/-- Every `IsCanonicalGrowth k` tree has internal barred labels permuting `[1, ..., k]`. -/
theorem IsCanonicalGrowth.barLabels_perm {k : ℕ} {τ : LabeledGrowthTree}
    (hτ : τ.IsCanonicalGrowth k) : τ.barLabels.Perm (List.range' 1 k) := by
  have hp := (minLeaf_cons_map_barLabels_perm hτ.1 hτ.2.1).trans hτ.2.2
  rw [hτ.minLeaf_eq_one, List.range'_succ, ← map_add_one_range' 1 k] at hp
  have hmap := (List.Perm.cons_inv hp).map (· - 1)
  rwa [map_sub_one_map_add_one, map_sub_one_map_add_one] at hmap

/-- Internal barred labels of an `IsCanonicalGrowth k` tree are duplicate-free. -/
theorem IsCanonicalGrowth.nodup_barLabels {k : ℕ} {τ : LabeledGrowthTree}
    (hτ : τ.IsCanonicalGrowth k) : τ.barLabels.Nodup :=
  hτ.barLabels_perm.nodup_iff.mpr List.nodup_range'

end LabeledGrowthTree

/-- Stage-`k` canonical labeled growth trees on leaves `1, ..., k + 1` and bars `1, ..., k`. -/
def CanonicalGrowthTree (k : ℕ) : Type := {τ : LabeledGrowthTree // τ.IsCanonicalGrowth k}

namespace CanonicalGrowthTree

/-- Decidable equality on `CanonicalGrowthTree k`. -/
instance instDecidableEq (k : ℕ) : DecidableEq (CanonicalGrowthTree k) :=
  inferInstanceAs (DecidableEq {τ : LabeledGrowthTree // τ.IsCanonicalGrowth k})

/-- Extensionality for `CanonicalGrowthTree k`. -/
@[ext] theorem ext {k : ℕ} {τ₁ τ₂ : CanonicalGrowthTree k} (h : τ₁.val = τ₂.val) : τ₁ = τ₂ :=
  Subtype.ext h

/-- Unique stage-`0` canonical growth tree `.leaf 1`. -/
instance instUniqueZero : Unique (CanonicalGrowthTree 0) where
  default := ⟨.leaf 1, trivial, trivial, List.Perm.refl [1]⟩
  uniq := fun ⟨τ, hτ⟩ ↦ by
    apply Subtype.ext; cases τ with
    | leaf a =>
      have ha : [a] = [1] := List.perm_singleton.mp hτ.2.2; injection ha with h; subst h; rfl
    | node _ l r =>
      have hlen := hτ.2.2.length_eq
      have hll : 1 ≤ l.leafLabels.length := List.length_pos_iff.mpr
        (LabeledGrowthTree.leafLabels_forgetBar l ▸ BinaryTreeShape.leafLabels_ne_nil l.forgetBar)
      have hrl : 1 ≤ r.leafLabels.length := List.length_pos_iff.mpr
        (LabeledGrowthTree.leafLabels_forgetBar r ▸ BinaryTreeShape.leafLabels_ne_nil r.forgetBar)
      simp only [LabeledGrowthTree.leafLabels_node, List.length_append, List.length_range'] at hlen
      omega

@[simp] theorem val_default_zero : (default : CanonicalGrowthTree 0).val = .leaf 1 := rfl

end CanonicalGrowthTree

/-! ### 3. Rules `(a)` and `(b)` and Step-by-Step Contraction Inverse -/

namespace LabeledGrowthTree

/-- Boolean selector for Rule `(b)` deciding whether the right child of `.node b l r` is chosen. -/
def goRightChild (l r : LabeledGrowthTree) (useRight : Bool) : Bool :=
  if l.topKey < r.topKey then useRight else !useRight

/-- Rule `(b)` insertion on `LabeledGrowthTree`: at `.node targetBar l r`, insert
`.node newBar sub (.leaf newLeaf)` into the smaller (`false`) or larger (`true`) `topKey` edge. -/
def insertAtBar (targetBar newBar newLeaf : ℕ) (useRight : Bool) :
    LabeledGrowthTree → LabeledGrowthTree
  | .leaf x => .leaf x
  | .node b l r =>
    if b = targetBar then
      if goRightChild l r useRight then .node b l (.node newBar r (.leaf newLeaf))
      else .node b (.node newBar l (.leaf newLeaf)) r
    else
      .node b (l.insertAtBar targetBar newBar newLeaf useRight)
        (r.insertAtBar targetBar newBar newLeaf useRight)

/-- When `target ∉ s.barLabels`, `insertAtBar` leaves `s` unchanged. -/
theorem insertAtBar_eq_self_of_notMem {target newB newL : ℕ} {useRight : Bool} :
    ∀ {s : LabeledGrowthTree}, target ∉ s.barLabels → s.insertAtBar target newB newL useRight = s
  | .leaf _, _ => rfl
  | .node _ l r, hnot => by
    simp only [barLabels_node, List.mem_cons, List.mem_append, not_or] at hnot
    rcases hnot with ⟨hb, hl, hr⟩
    simp [insertAtBar, Ne.symm hb, insertAtBar_eq_self_of_notMem hl,
      insertAtBar_eq_self_of_notMem hr]

/-- Preservation of `minLeaf`, `IsCanonical`, and `HasGrowthBars` under `insertAtBar`. -/
theorem insertAtBar_invariants (target : ℕ) {newB newL : ℕ} (useRight : Bool)
    (hnew : newB + 1 = newL) :
    ∀ {s : LabeledGrowthTree}, s.IsCanonical → s.HasGrowthBars →
      (∀ x ∈ s.leafLabels, x < newL) →
        (s.insertAtBar target newB newL useRight).minLeaf = s.minLeaf ∧
          (s.insertAtBar target newB newL useRight).IsCanonical ∧
          (s.insertAtBar target newB newL useRight).HasGrowthBars
  | .leaf _, _, _, _ => ⟨rfl, trivial, trivial⟩
  | .node b l r, hc, hb, hlt => by
    rcases hc with ⟨hlr, hcl, hcr⟩; rcases hb with ⟨hbr, hbl, hbr'⟩
    have hl : ∀ x ∈ l.leafLabels, x < newL := fun x hx ↦ hlt x (by simp [hx])
    have hr : ∀ x ∈ r.leafLabels, x < newL := fun x hx ↦ hlt x (by simp [hx])
    have hml : l.minLeaf < newL := hl l.minLeaf (minLeaf_mem_leafLabels l)
    have hmr : r.minLeaf < newL := hr r.minLeaf (minLeaf_mem_leafLabels r)
    dsimp only [insertAtBar]
    split_ifs with hbt hgo
    · simp [min_eq_left hmr.le, hlr, hmr, hcl, hcr, hbr, hnew, hbl, hbr']
    · simp [min_eq_left hml.le, hlr, hml, hcl, hcr, hbr, hnew, hbl, hbr']
    · rcases insertAtBar_invariants target useRight hnew hcl hbl hl with ⟨hml', hcl', hbl'⟩
      rcases insertAtBar_invariants target useRight hnew hcr hbr' hr with ⟨hmr', hcr', hbr''⟩
      refine ⟨?_, ⟨?_, hcl', hcr'⟩, ?_, hbl', hbr''⟩
      · simp [hml', hmr']
      · simpa [hml', hmr'] using hlr
      · simpa [hmr'] using hbr

private lemma append_singleton_append_perm {α : Type*} (xs ys : List α) (a : α) :
    ((xs ++ [a]) ++ ys).Perm ((xs ++ ys) ++ [a]) := by
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left xs List.perm_append_comm

/-- Leaf-label permutation law for `insertAtBar` when `target ∈ s.barLabels`. -/
theorem leafLabels_insertAtBar_perm {target newB newL : ℕ} {useRight : Bool} :
    ∀ {s : LabeledGrowthTree}, target ∈ s.barLabels → s.barLabels.Nodup →
      (s.insertAtBar target newB newL useRight).leafLabels.Perm (s.leafLabels ++ [newL])
  | .leaf _, hmem, _ => nomatch hmem
  | .node b l r, hmem, hnd => by
    rw [barLabels_node, List.nodup_cons] at hnd; rcases hnd with ⟨_, hnd_app⟩
    rw [List.nodup_append] at hnd_app; rcases hnd_app with ⟨hndl, hndr, hdisj⟩
    by_cases hbt : b = target
    · subst b; dsimp only [insertAtBar]; simp only [↓reduceIte]; split_ifs with hgo
      · simp only [leafLabels_node, leafLabels_leaf, List.append_assoc]; exact List.Perm.refl _
      · simp only [leafLabels_node, leafLabels_leaf]
        exact append_singleton_append_perm l.leafLabels r.leafLabels newL
    · simp only [barLabels_node, List.mem_cons, List.mem_append] at hmem
      rcases hmem with hbeq | hl_mem | hr_mem
      · exact absurd hbeq.symm hbt
      · have hr_not : target ∉ r.barLabels := fun hr ↦ hdisj target hl_mem target hr rfl
        simp only [insertAtBar, hbt, ↓reduceIte, insertAtBar_eq_self_of_notMem hr_not,
          leafLabels_node]
        exact ((leafLabels_insertAtBar_perm hl_mem hndl).append_right r.leafLabels).trans
          (append_singleton_append_perm l.leafLabels r.leafLabels newL)
      · have hl_not : target ∉ l.barLabels := fun hl ↦ hdisj target hl target hr_mem rfl
        simp only [insertAtBar, hbt, ↓reduceIte, insertAtBar_eq_self_of_notMem hl_not,
          leafLabels_node, List.append_assoc]
        exact (leafLabels_insertAtBar_perm hr_mem hndr).append_left l.leafLabels

/-- Return `some sub` when the root of a `LabeledGrowthTree` is `.node childBar sub _`. -/
def barNodeLeftChild? (childBar : ℕ) : LabeledGrowthTree → Option LabeledGrowthTree
  | .leaf _ => none
  | .node b sub _ => if b = childBar then some sub else none

/-- Contract the internal node with barred label `targetBar` to its left child. -/
def contractBarNode (targetBar : ℕ) : LabeledGrowthTree → LabeledGrowthTree
  | .leaf x => .leaf x
  | .node b l r =>
    if b = targetBar then l else .node b (l.contractBarNode targetBar) (r.contractBarNode targetBar)

/-- Locate the parent barred label and `useRight` flag of a child node `.node childBar sub _`. -/
def extractBarStep (childBar : ℕ) : LabeledGrowthTree → Option (ℕ × Bool)
  | .leaf _ => none
  | .node b l r =>
    match l.barNodeLeftChild? childBar with
    | some sub => some (b, !decide (sub.topKey < r.topKey))
    | none =>
      match r.barNodeLeftChild? childBar with
      | some sub => some (b, decide (l.topKey < sub.topKey))
      | none => (l.extractBarStep childBar).or (r.extractBarStep childBar)

/-- Computably decode the stage-`k` `RankContainmentChoice k` from barred label `k + 1`. -/
def decodeGrowthChoice (k : ℕ) (t : LabeledGrowthTree) : RankContainmentChoice k :=
  match t.barNodeLeftChild? (k + 1) with
  | some _ => .inl ()
  | none =>
    match t.extractBarStep (k + 1) with
    | some (p, useRight) =>
      if hp : p - 1 < k then .inr (⟨p - 1, hp⟩, useRight) else .inl ()
    | none => .inl ()

private lemma barNodeLeftChild?_eq_none_of_notMem {childBar : ℕ} :
    ∀ {s : LabeledGrowthTree}, childBar ∉ s.barLabels → s.barNodeLeftChild? childBar = none
  | .leaf _, _ => rfl
  | .node b _ _, hnot => by
    simp [barNodeLeftChild?, show b ≠ childBar from fun h ↦ hnot (by simp [h])]

private lemma barNodeLeftChild?_insertAtBar {target newB newL : ℕ} {useRight : Bool} :
    ∀ {s : LabeledGrowthTree}, newB ∉ s.barLabels →
      (s.insertAtBar target newB newL useRight).barNodeLeftChild? newB = none
  | .leaf _, _ => rfl
  | .node b _ _, hnot => by
    dsimp only [insertAtBar]; split_ifs <;>
      simp [barNodeLeftChild?, show b ≠ newB from fun h ↦ hnot (by simp [h])]

private lemma extractBarStep_eq_none_of_notMem {childBar : ℕ} :
    ∀ {s : LabeledGrowthTree}, childBar ∉ s.barLabels → s.extractBarStep childBar = none
  | .leaf _, _ => rfl
  | .node _ l r, hnot => by
    simp only [barLabels_node, List.mem_cons, List.mem_append, not_or] at hnot
    simp [extractBarStep, barNodeLeftChild?_eq_none_of_notMem hnot.2.1,
      barNodeLeftChild?_eq_none_of_notMem hnot.2.2, extractBarStep_eq_none_of_notMem hnot.2.1,
      extractBarStep_eq_none_of_notMem hnot.2.2]

private lemma contractBarNode_eq_self_of_notMem {target : ℕ} :
    ∀ {s : LabeledGrowthTree}, target ∉ s.barLabels → s.contractBarNode target = s
  | .leaf _, _ => rfl
  | .node _ l r, hnot => by
    simp only [barLabels_node, List.mem_cons, List.mem_append, not_or] at hnot
    simp [contractBarNode, Ne.symm hnot.1, contractBarNode_eq_self_of_notMem hnot.2.1,
      contractBarNode_eq_self_of_notMem hnot.2.2]

private lemma contractBarNode_insertAtBar {target newB newL : ℕ} {useRight : Bool} :
    ∀ {s : LabeledGrowthTree}, newB ∉ s.barLabels →
      (s.insertAtBar target newB newL useRight).contractBarNode newB = s
  | .leaf _, _ => rfl
  | .node _ l r, hnot => by
    simp only [barLabels_node, List.mem_cons, List.mem_append, not_or] at hnot
    have hb' := Ne.symm hnot.1; dsimp only [insertAtBar]; split_ifs with hbt hgo
    · simp [contractBarNode, hb', contractBarNode_eq_self_of_notMem hnot.2.1]
    · simp [contractBarNode, hb', contractBarNode_eq_self_of_notMem hnot.2.2]
    · simp [contractBarNode, hb', contractBarNode_insertAtBar hnot.2.1,
        contractBarNode_insertAtBar hnot.2.2]

private lemma extractBarStep_insertAtBar {target newB newL : ℕ} {useRight : Bool} :
    ∀ {s : LabeledGrowthTree}, target ∈ s.barLabels → newB ∉ s.barLabels → s.barLabels.Nodup →
      (s.insertAtBar target newB newL useRight).extractBarStep newB = some (target, useRight)
  | .leaf _, hmem, _, _ => nomatch hmem
  | .node b l r, hmem, hnot, hnd => by
    simp only [barLabels_node, List.mem_cons, List.mem_append, not_or] at hnot
    rcases hnot with ⟨_, hnl, hnr⟩
    rw [barLabels_node, List.nodup_cons, List.nodup_append] at hnd
    rcases hnd with ⟨_, hndl, hndr, hdisj⟩
    by_cases hbt : b = target
    · subst b; have hlnone := barNodeLeftChild?_eq_none_of_notMem hnl
      dsimp only [insertAtBar, goRightChild]; simp only [↓reduceIte]
      by_cases hlt : l.topKey < r.topKey <;> cases useRight
      · simp [hlt, extractBarStep, barNodeLeftChild?]
      · simp only [hlt, ↓reduceIte, extractBarStep, hlnone]; simp [barNodeLeftChild?, hlt]
      · simp only [hlt, ↓reduceIte, Bool.not_false, extractBarStep, hlnone]
        simp [barNodeLeftChild?, hlt]
      · simp [hlt, extractBarStep, barNodeLeftChild?]
    · simp only [barLabels_node, List.mem_cons, List.mem_append] at hmem
      rcases hmem with hbeq | hl_mem | hr_mem
      · exact absurd hbeq.symm hbt
      · have hr_not : target ∉ r.barLabels := fun hr ↦ hdisj target hl_mem target hr rfl
        simp [insertAtBar, hbt, insertAtBar_eq_self_of_notMem hr_not, extractBarStep,
          barNodeLeftChild?_insertAtBar hnl, barNodeLeftChild?_eq_none_of_notMem hnr,
          extractBarStep_insertAtBar hl_mem hnl hndl]
      · have hl_not : target ∉ l.barLabels := fun hl ↦ hdisj target hl target hr_mem rfl
        simp [insertAtBar, hbt, insertAtBar_eq_self_of_notMem hl_not, extractBarStep,
          barNodeLeftChild?_eq_none_of_notMem hnl, barNodeLeftChild?_insertAtBar hnr,
          extractBarStep_eq_none_of_notMem hnl, extractBarStep_insertAtBar hr_mem hnr hndr]

/-- In any canonical growth-bar subtree with leaf labels `≤ m + 1`, `.node m l r` has
`r = .leaf (m + 1)`. -/
theorem right_eq_leaf_of_bar_eq {m : ℕ} {l r : LabeledGrowthTree}
    (hc : (node m l r).IsCanonical) (hb : (node m l r).HasGrowthBars)
    (hle : ∀ x ∈ (node m l r).leafLabels, x ≤ m + 1) : r = .leaf (m + 1) := by
  have hrm : r.minLeaf = m + 1 := hb.1.symm
  cases r with
  | leaf a => rw [minLeaf_leaf] at hrm; rw [hrm]
  | node b₂ l₂ r₂ =>
    have hlt₂ : l₂.minLeaf < r₂.minLeaf := hc.2.2.1
    have hmin₂ : (node b₂ l₂ r₂).minLeaf = l₂.minLeaf := min_eq_left hlt₂.le
    have hle₂ : r₂.minLeaf ≤ m + 1 := hle r₂.minLeaf (by simp [minLeaf_mem_leafLabels r₂])
    omega

/-- Contracting the largest barred node `m` preserves `minLeaf`, `IsCanonical`, and
`HasGrowthBars`, while removing `m + 1` from `leafLabels` up to permutation. -/
theorem contractBarNode_invariants {m : ℕ} :
    ∀ {s : LabeledGrowthTree}, s.IsCanonical → s.HasGrowthBars → s.barLabels.Nodup →
      (∀ x ∈ s.leafLabels, x ≤ m + 1) → m ∈ s.barLabels →
        (s.contractBarNode m).minLeaf = s.minLeaf ∧ (s.contractBarNode m).IsCanonical ∧
          (s.contractBarNode m).HasGrowthBars ∧
          ((s.contractBarNode m).leafLabels ++ [m + 1]).Perm s.leafLabels
  | .leaf _, _, _, _, _, hmem => nomatch hmem
  | .node b l r, hc, hb, hnd, hle, hmem => by
    rcases eq_or_ne b m with rfl | hbm
    · have hr_eq : r = .leaf (b + 1) := right_eq_leaf_of_bar_eq hc hb hle
      subst r; rcases hc with ⟨hlt, hcl, _⟩; have hlt' : l.minLeaf ≤ b + 1 := hlt.le
      simp only [contractBarNode, ↓reduceIte, minLeaf_node, minLeaf_leaf, leafLabels_node,
        leafLabels_leaf]
      exact ⟨(min_eq_left hlt').symm, hcl, hb.2.1, List.Perm.refl _⟩
    · rw [barLabels_node, List.nodup_cons, List.nodup_append] at hnd
      rcases hnd with ⟨_, hndl, hndr, hdisj⟩
      rcases hc with ⟨hlr, hcl, hcr⟩; rcases hb with ⟨hbr, hbl, hbr'⟩
      have hlel : ∀ x ∈ l.leafLabels, x ≤ m + 1 := fun x hx ↦ hle x (by simp [hx])
      have hler : ∀ x ∈ r.leafLabels, x ≤ m + 1 := fun x hx ↦ hle x (by simp [hx])
      simp only [barLabels_node, List.mem_cons, List.mem_append] at hmem
      rcases hmem with hbeq | hl_mem | hr_mem
      · exact absurd hbeq.symm hbm
      · have hr_not : m ∉ r.barLabels := fun hr ↦ hdisj m hl_mem m hr rfl
        rcases contractBarNode_invariants hcl hbl hndl hlel hl_mem with ⟨hml, hcl', hbl', hpl⟩
        simp only [contractBarNode, hbm, ↓reduceIte, contractBarNode_eq_self_of_notMem hr_not,
          minLeaf_node, hml, isCanonical_node_iff, hlr, hcl', hcr, hasGrowthBars_node_iff, hbr,
          hbl', hbr', leafLabels_node, true_and]
        exact (append_singleton_append_perm (l.contractBarNode m).leafLabels
          r.leafLabels (m + 1)).symm.trans (hpl.append_right r.leafLabels)
      · have hl_not : m ∉ l.barLabels := fun hl ↦ hdisj m hl m hr_mem rfl
        rcases contractBarNode_invariants hcr hbr' hndr hler hr_mem with ⟨hmr, hcr', hbr'', hpr⟩
        simp only [contractBarNode, hbm, ↓reduceIte, contractBarNode_eq_self_of_notMem hl_not,
          minLeaf_node, hmr, isCanonical_node_iff, hlr, hcl, hcr', hasGrowthBars_node_iff, hbr,
          hbl, hbr'', leafLabels_node, List.append_assoc, true_and]
        exact hpr.append_left l.leafLabels

/-- Whenever a non-root barred node `m` occurs in `s`, `extractBarStep` recovers its unique parent
bar `p ≠ m` and `useRight` flag reconstructing `s` via `insertAtBar`. -/
theorem extractBarStep_reconstruct {m : ℕ} :
    ∀ {s : LabeledGrowthTree}, s.IsCanonical → s.HasGrowthBars → s.barLabels.Nodup →
      (∀ x ∈ s.leafLabels, x ≤ m + 1) → s.barNodeLeftChild? m = none → m ∈ s.barLabels →
        ∃ p useRight, s.extractBarStep m = some (p, useRight) ∧ p ∈ s.barLabels ∧ p ≠ m ∧
          (s.contractBarNode m).insertAtBar p m (m + 1) useRight = s
  | .leaf _, _, _, _, _, _, hmem => nomatch hmem
  | .node b l r, hc, hb, hnd, hle, hroot, hmem => by
    have hbm : b ≠ m := fun h ↦ by subst b; simp [barNodeLeftChild?] at hroot
    rw [barLabels_node, List.nodup_cons, List.nodup_append] at hnd
    rcases hnd with ⟨hb_not, hndl, hndr, hdisj⟩
    have hlel : ∀ x ∈ l.leafLabels, x ≤ m + 1 := fun x hx ↦ hle x (by simp [hx])
    have hler : ∀ x ∈ r.leafLabels, x ≤ m + 1 := fun x hx ↦ hle x (by simp [hx])
    cases hlc : l.barNodeLeftChild? m with
    | some sub =>
      cases l with
      | leaf _ => simp [barNodeLeftChild?] at hlc
      | node bl sub' rl =>
        simp only [barNodeLeftChild?] at hlc; split_ifs at hlc with hbl
        subst bl; injection hlc with hsub; subst sub'
        have hrl : rl = .leaf (m + 1) := right_eq_leaf_of_bar_eq hc.2.1 hb.2.1 hlel; subst rl
        have hr_not : m ∉ r.barLabels := fun hr ↦ hdisj m (by simp) m hr rfl
        refine ⟨b, !decide (sub.topKey < r.topKey), by simp [extractBarStep, barNodeLeftChild?],
          by simp, hbm, ?_⟩
        simp only [contractBarNode, hbm, ↓reduceIte, contractBarNode_eq_self_of_notMem hr_not,
          insertAtBar, goRightChild]
        by_cases hlt : sub.topKey < r.topKey <;> simp [hlt]
    | none =>
      cases hrc : r.barNodeLeftChild? m with
      | some sub =>
        cases r with
        | leaf _ => simp [barNodeLeftChild?] at hrc
        | node br sub' rr =>
          simp only [barNodeLeftChild?] at hrc; split_ifs at hrc with hbr
          subst br; injection hrc with hsub; subst sub'
          have hrr : rr = .leaf (m + 1) := right_eq_leaf_of_bar_eq hc.2.2 hb.2.2 hler; subst rr
          have hl_not : m ∉ l.barLabels := fun hl ↦ hdisj m hl m (by simp) rfl
          refine ⟨b, decide (l.topKey < sub.topKey), ?_, by simp, hbm, ?_⟩
          · simp only [extractBarStep, hlc]; simp [barNodeLeftChild?]
          · simp only [contractBarNode, hbm, ↓reduceIte, contractBarNode_eq_self_of_notMem hl_not,
              insertAtBar, goRightChild]
            by_cases hlt : l.topKey < sub.topKey <;> simp [hlt]
      | none =>
        simp only [barLabels_node, List.mem_cons, List.mem_append] at hmem
        rcases hmem with hbeq | hl_mem | hr_mem
        · exact absurd hbeq.symm hbm
        · have hr_not : m ∉ r.barLabels := fun hr ↦ hdisj m hl_mem m hr rfl
          rcases extractBarStep_reconstruct hc.2.1 hb.2.1 hndl hlel hlc hl_mem with
            ⟨p, u, hex, hp_mem, hpm, hins⟩
          have hpb : b ≠ p := fun h ↦ hb_not (h ▸ List.mem_append_left _ hp_mem)
          have hpr_not : p ∉ r.barLabels := fun hpr ↦ hdisj p hp_mem p hpr rfl
          exact ⟨p, u, by simp [extractBarStep, hlc, hrc, hex], by simp [hp_mem], hpm,
            by simp [contractBarNode, hbm, contractBarNode_eq_self_of_notMem hr_not, insertAtBar,
              hpb, insertAtBar_eq_self_of_notMem hpr_not, hins]⟩
        · have hl_not : m ∉ l.barLabels := fun hl ↦ hdisj m hl m hr_mem rfl
          rcases extractBarStep_reconstruct hc.2.2 hb.2.2 hndr hler hrc hr_mem with
            ⟨p, u, hex, hp_mem, hpm, hins⟩
          have hpb : b ≠ p := fun h ↦ hb_not (h ▸ List.mem_append_right _ hp_mem)
          have hpl_not : p ∉ l.barLabels := fun hpl ↦ hdisj p hpl p hp_mem rfl
          exact ⟨p, u, by simp [extractBarStep, hlc, hrc, extractBarStep_eq_none_of_notMem hl_not,
            hex], by simp [hp_mem], hpm, by simp [contractBarNode, hbm,
            contractBarNode_eq_self_of_notMem hl_not, insertAtBar, hpb,
            insertAtBar_eq_self_of_notMem hpl_not, hins]⟩

end LabeledGrowthTree

namespace CanonicalGrowthTree

/-- Splitting identity `List.range' 1 (k + 2) = List.range' 1 (k + 1) ++ [k + 2]`. -/
theorem range'_one_append_last (k : ℕ) :
    List.range' 1 (k + 2) = List.range' 1 (k + 1) ++ [k + 2] := by
  have h := (List.range'_append (s := 1) (m := k + 1) (n := 1) (step := 1)).symm
  rwa [one_mul, show 1 + (k + 1) = k + 2 by omega] at h

/-- One-step tree growth from stage `k` to stage `k + 1` under Rules `(a)` and `(b)`. -/
def growthStep (k : ℕ) (τ : CanonicalGrowthTree k) (ch : RankContainmentChoice k) :
    CanonicalGrowthTree (k + 1) :=
  match ch with
  | .inl () =>
    ⟨.node (k + 1) τ.val (.leaf (k + 2)), by
      have hmin : τ.val.minLeaf < k + 2 := by rw [τ.2.minLeaf_eq_one]; omega
      refine ⟨⟨hmin, τ.2.1, trivial⟩, ⟨rfl, τ.2.2.1, trivial⟩, ?_⟩
      rw [LabeledGrowthTree.leafLabels_node, LabeledGrowthTree.leafLabels_leaf,
        range'_one_append_last]
      exact τ.2.2.2.append_right [k + 2]⟩
  | .inr (i, useRight) =>
    ⟨τ.val.insertAtBar (i.val + 1) (k + 1) (k + 2) useRight, by
      have hlt : ∀ x ∈ τ.val.leafLabels, x < k + 2 := fun x hx ↦ by
        have hmem := List.mem_range'_1.mp (τ.2.2.2.mem_iff.mp hx); omega
      have himem : i.val + 1 ∈ τ.val.barLabels :=
        τ.2.barLabels_perm.mem_iff.mpr (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      have hinv := LabeledGrowthTree.insertAtBar_invariants (i.val + 1) useRight rfl τ.2.1
        τ.2.2.1 hlt
      refine ⟨hinv.2.1, hinv.2.2, ?_⟩
      rw [range'_one_append_last]
      exact (LabeledGrowthTree.leafLabels_insertAtBar_perm himem τ.2.nodup_barLabels).trans
        (τ.2.2.2.append_right [k + 2])⟩

/-- One-step largest-leaf / largest-bar contraction inverse from stage `k + 1` back to stage `k`. -/
def contractMaxGrowth (k : ℕ) (σ : CanonicalGrowthTree (k + 1)) :
    CanonicalGrowthTree k × RankContainmentChoice k :=
  have hle : ∀ x ∈ σ.val.leafLabels, x ≤ k + 2 := fun x hx ↦ by
    have hmem := List.mem_range'_1.mp (σ.2.2.2.mem_iff.mp hx); omega
  have hm_mem : k + 1 ∈ σ.val.barLabels :=
    σ.2.barLabels_perm.mem_iff.mpr (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  have hinv := LabeledGrowthTree.contractBarNode_invariants σ.2.1 σ.2.2.1 σ.2.nodup_barLabels
    hle hm_mem
  (⟨σ.val.contractBarNode (k + 1), hinv.2.1, hinv.2.2.1, by
      have hp₁ := List.perm_append_comm (l₁ := [k + 2])
        (l₂ := (σ.val.contractBarNode (k + 1)).leafLabels)
      have hp₂ : σ.val.leafLabels.Perm ((k + 2) :: List.range' 1 (k + 1)) :=
        (range'_one_append_last k ▸ σ.2.2.2).trans
          (List.perm_append_comm (l₁ := List.range' 1 (k + 1)) (l₂ := [k + 2]))
      exact List.Perm.cons_inv ((hp₁.trans hinv.2.2.2).trans hp₂)⟩,
    LabeledGrowthTree.decodeGrowthChoice k σ.val)

@[simp]
theorem val_fst_contractMaxGrowth (k : ℕ) (σ : CanonicalGrowthTree (k + 1)) :
    (contractMaxGrowth k σ).1.val = σ.val.contractBarNode (k + 1) := rfl

@[simp]
theorem snd_contractMaxGrowth (k : ℕ) (σ : CanonicalGrowthTree (k + 1)) :
    (contractMaxGrowth k σ).2 = LabeledGrowthTree.decodeGrowthChoice k σ.val := rfl

/-- Exact step equivalence between `(CanonicalGrowthTree k × RankContainmentChoice k)` and
`CanonicalGrowthTree (k + 1)` given by `growthStep` and `contractMaxGrowth`. -/
def growthStepEquiv (k : ℕ) :
    CanonicalGrowthTree k × RankContainmentChoice k ≃ CanonicalGrowthTree (k + 1) where
  toFun p := growthStep k p.1 p.2
  invFun := contractMaxGrowth k
  left_inv := by
    rintro ⟨τ, u | ⟨i, useRight⟩⟩
    · cases u
      refine Prod.ext (Subtype.ext ?_) ?_
      · change (LabeledGrowthTree.node (k + 1) τ.val (.leaf (k + 2))).contractBarNode (k + 1) =
          τ.val
        simp [LabeledGrowthTree.contractBarNode]
      · change LabeledGrowthTree.decodeGrowthChoice k
          (.node (k + 1) τ.val (.leaf (k + 2))) = .inl ()
        simp [LabeledGrowthTree.decodeGrowthChoice, LabeledGrowthTree.barNodeLeftChild?]
    · have hk_not : k + 1 ∉ τ.val.barLabels := fun hmem ↦ by
        have hr := List.mem_range'_1.mp (τ.2.barLabels_perm.mem_iff.mp hmem); omega
      have himem : i.val + 1 ∈ τ.val.barLabels :=
        τ.2.barLabels_perm.mem_iff.mpr (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      have hroot := LabeledGrowthTree.barNodeLeftChild?_insertAtBar
        (target := i.val + 1) (newL := k + 2) (useRight := useRight) hk_not
      have hex := LabeledGrowthTree.extractBarStep_insertAtBar
        (newL := k + 2) (useRight := useRight) himem hk_not τ.2.nodup_barLabels
      refine Prod.ext (Subtype.ext (LabeledGrowthTree.contractBarNode_insertAtBar hk_not)) ?_
      change LabeledGrowthTree.decodeGrowthChoice k
          (τ.val.insertAtBar (i.val + 1) (k + 1) (k + 2) useRight) = .inr (i, useRight)
      unfold LabeledGrowthTree.decodeGrowthChoice
      rw [hroot, hex]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true (by omega : i.val + 1 - 1 < k))]
      rfl
  right_inv σ := by
    have hle : ∀ x ∈ σ.val.leafLabels, x ≤ k + 2 := fun x hx ↦ by
      have hmem := List.mem_range'_1.mp (σ.2.2.2.mem_iff.mp hx); omega
    have hm_mem : k + 1 ∈ σ.val.barLabels :=
      σ.2.barLabels_perm.mem_iff.mpr (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    apply Subtype.ext
    change (growthStep k (contractMaxGrowth k σ).1
      (LabeledGrowthTree.decodeGrowthChoice k σ.val)).val = σ.val
    unfold LabeledGrowthTree.decodeGrowthChoice
    cases hroot : σ.val.barNodeLeftChild? (k + 1) with
    | some _ =>
      cases hval : σ.val with
      | leaf _ => rw [hval] at hroot; simp [LabeledGrowthTree.barNodeLeftChild?] at hroot
      | node b l r =>
        rw [hval] at hroot; simp only [LabeledGrowthTree.barNodeLeftChild?] at hroot
        split_ifs at hroot with hb; subst b
        have hr_eq : r = .leaf (k + 2) :=
          LabeledGrowthTree.right_eq_leaf_of_bar_eq (hval ▸ σ.2.1) (hval ▸ σ.2.2.1) (hval ▸ hle)
        subst r; dsimp only [growthStep]; rw [val_fst_contractMaxGrowth, hval]
        simp [LabeledGrowthTree.contractBarNode]
    | none =>
      rcases LabeledGrowthTree.extractBarStep_reconstruct σ.2.1 σ.2.2.1 σ.2.nodup_barLabels
          hle hroot hm_mem with ⟨p, useRight, hex, hp_mem, _, hins⟩
      have hpr := List.mem_range'_1.mp (σ.2.barLabels_perm.mem_iff.mp hp_mem)
      rw [hex]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true (by omega : p - 1 < k))]
      dsimp only [growthStep]; rw [val_fst_contractMaxGrowth, show p - 1 + 1 = p by omega]
      exact hins

@[simp]
theorem growthStepEquiv_apply (k : ℕ) (τ : CanonicalGrowthTree k) (ch : RankContainmentChoice k) :
    growthStepEquiv k (τ, ch) = growthStep k τ ch := rfl

@[simp]
theorem growthStepEquiv_symm_apply (k : ℕ) (σ : CanonicalGrowthTree (k + 1)) :
    (growthStepEquiv k).symm σ = contractMaxGrowth k σ := rfl

/-- Iterated tree-growth equivalence from `n`-step top-down choices onto `CanonicalGrowthTree n`. -/
def choicesEquiv : (n : ℕ) → (∀ k : Fin n, RankContainmentChoice k.val) ≃ CanonicalGrowthTree n
  | 0 =>
    { toFun := fun _ ↦ default
      invFun := fun _ k ↦ k.elim0
      left_inv := fun _ ↦ funext fun k ↦ k.elim0
      right_inv := fun τ ↦ Unique.eq_default τ ▸ rfl }
  | n + 1 =>
    (snocChoiceEquiv n).symm.trans <|
      (Equiv.prodCongr (choicesEquiv n) (Equiv.refl (RankContainmentChoice n))).trans
        (growthStepEquiv n)

@[simp]
theorem choicesEquiv_zero_apply (f : ∀ k : Fin 0, RankContainmentChoice k.val) :
    choicesEquiv 0 f = default := rfl

@[simp]
theorem choicesEquiv_succ_snoc (n : ℕ) (f : ∀ k : Fin n, RankContainmentChoice k.val)
    (ch : RankContainmentChoice n) :
    choicesEquiv (n + 1) (snocChoiceEquiv n (f, ch)) =
      growthStep n (choicesEquiv n f) ch := by simp [choicesEquiv]

end CanonicalGrowthTree

/-! ### 4. Bijection onto Phylogenetic Trees, Largest-Leaf Contraction, and Enumeration -/

/-- Contract any branch `.branch l (.leaf m)` with right child `.leaf m` to its left child `l`. -/
def contractRightLeaf (m : ℕ) : BinaryTreeShape ℕ → BinaryTreeShape ℕ
  | .leaf a => .leaf a
  | .branch l r =>
    if r = .leaf m then l else .branch (contractRightLeaf m l) (contractRightLeaf m r)

/-- Reconstruct canonical barred labels by assigning each `.branch l r` the bar `r.minLabel - 1`. -/
def labelInternalFromMin : BinaryTreeShape ℕ → LabeledGrowthTree
  | .leaf a => .leaf a
  | .branch l r => .node (r.minLabel - 1) (labelInternalFromMin l) (labelInternalFromMin r)

@[simp]
theorem forgetBar_labelInternalFromMin (t : BinaryTreeShape ℕ) :
    (labelInternalFromMin t).forgetBar = t := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ihl ihr => simp [labelInternalFromMin, ihl, ihr]

@[simp]
theorem labelInternalFromMin_forgetBar {τ : LabeledGrowthTree} (hb : τ.HasGrowthBars) :
    labelInternalFromMin τ.forgetBar = τ := by
  induction τ with
  | leaf _ => rfl
  | node _ _ _ ihl ihr =>
    rcases hb with ⟨hbr, hbl, hbr'⟩
    simp only [LabeledGrowthTree.forgetBar_node, labelInternalFromMin,
      LabeledGrowthTree.minLabel_forgetBar, ← hbr, Nat.add_sub_cancel, ihl hbl, ihr hbr']

/-- `labelInternalFromMin` satisfies `HasGrowthBars` on canonical trees with positive labels. -/
theorem hasGrowthBars_labelInternalFromMin :
    ∀ {t : BinaryTreeShape ℕ}, t.IsCanonical → (∀ x ∈ t.leafLabels, 1 ≤ x) →
      (labelInternalFromMin t).HasGrowthBars
  | .leaf _, _, _ => trivial
  | .branch l r, hc, hge => by
    rcases (BinaryTreeShape.isCanonical_branch_iff l r).mp hc with ⟨hlr, hcl, hcr⟩
    have hgel : ∀ x ∈ l.leafLabels, 1 ≤ x := fun x hx ↦ hge x (by simp [hx])
    have hger : ∀ x ∈ r.leafLabels, 1 ≤ x := fun x hx ↦ hge x (by simp [hx])
    have hml : 1 ≤ l.minLabel := hgel l.minLabel (BinaryTreeShape.minLabel_mem_leafLabels l)
    have hrm : (labelInternalFromMin r).minLeaf = r.minLabel := by
      rw [← LabeledGrowthTree.minLabel_forgetBar, forgetBar_labelInternalFromMin]
    exact ⟨by rw [hrm]; omega, hasGrowthBars_labelInternalFromMin hcl hgel,
      hasGrowthBars_labelInternalFromMin hcr hger⟩

namespace CanonicalGrowthTree

/-- Bijection between `CanonicalGrowthTree k` and `PhylogeneticTree k` via `forgetBar`. -/
def equivPhylogeneticTree (k : ℕ) : CanonicalGrowthTree k ≃ PhylogeneticTree k where
  toFun τ := ⟨τ.val.forgetBar, τ.2.isPhylogeneticTree_forgetBar⟩
  invFun ψ := ⟨labelInternalFromMin ψ.val, by
    have hge : ∀ x ∈ ψ.val.leafLabels, 1 ≤ x :=
      fun x hx ↦ ((PhylogeneticTree.mem_leafLabels_iff ψ).mp hx).1
    refine ⟨?_, hasGrowthBars_labelInternalFromMin ψ.isCanonical hge, ?_⟩
    · rw [← LabeledGrowthTree.isCanonical_forgetBar_iff, forgetBar_labelInternalFromMin]
      exact ψ.isCanonical
    · rw [← LabeledGrowthTree.leafLabels_forgetBar, forgetBar_labelInternalFromMin]
      exact ψ.leafLabels_perm⟩
  left_inv τ := Subtype.ext (labelInternalFromMin_forgetBar τ.2.2.1)
  right_inv ψ := PhylogeneticTree.ext (forgetBar_labelInternalFromMin ψ.val)

@[simp] theorem val_equivPhylogeneticTree_apply (k : ℕ) (τ : CanonicalGrowthTree k) :
    (equivPhylogeneticTree k τ).val = τ.val.forgetBar := rfl
@[simp] theorem val_equivPhylogeneticTree_symm_apply (k : ℕ) (ψ : PhylogeneticTree k) :
    ((equivPhylogeneticTree k).symm ψ).val = labelInternalFromMin ψ.val := rfl

/-- The canonical `5`-leaf labeled growth tree `τ₄` at the right of `grow.pdf`. -/
def fig12GrowthTree : CanonicalGrowthTree 4 :=
  growthStep 3
    (growthStep 2 (growthStep 1 (growthStep 0 default (.inl ())) (.inr (0, true))) (.inl ()))
    (.inr (2, false))

/-- Explicit labeled tree shape of `fig12GrowthTree` matching `grow.pdf`. -/
theorem val_fig12GrowthTree :
    fig12GrowthTree.val =
      .node 3 (.node 1 (.leaf 1) (.node 2 (.leaf 2) (.leaf 3))) (.node 4 (.leaf 4) (.leaf 5)) := by
  decide

/-- Alias for `fig12GrowthTree`. -/
abbrev fig11GrowthTree : CanonicalGrowthTree 4 := fig12GrowthTree

/-- Explicit labeled tree shape of `fig11GrowthTree`. -/
theorem val_fig11GrowthTree :
    fig11GrowthTree.val =
      .node 3 (.node 1 (.leaf 1) (.node 2 (.leaf 2) (.leaf 3))) (.node 4 (.leaf 4) (.leaf 5)) :=
  val_fig12GrowthTree

/-- The `6`-leaf canonical labeled growth tree built via `(a)`, `(b, i = 1, right)`, `(a)`,
`(b, i = 2, left)`, `(b, i = 3, right)`, exercising `leaf 4 < node 1` at `node 3`. -/
def fiveStepGrowthTree : CanonicalGrowthTree 5 :=
  growthStep 4 (growthStep 3
    (growthStep 2 (growthStep 1 (growthStep 0 default (.inl ())) (.inr (0, true))) (.inl ()))
    (.inr (1, false))) (.inr (2, true))

/-- Explicit labeled tree shape of `fiveStepGrowthTree`. -/
theorem val_fiveStepGrowthTree :
    fiveStepGrowthTree.val =
      .node 3 (.node 5
        (.node 1 (.leaf 1) (.node 2 (.node 4 (.leaf 2) (.leaf 5)) (.leaf 3))) (.leaf 6))
        (.leaf 4) := by decide

/-- Contracting `fiveStepGrowthTree` recovers `.inr (2, true)` and `.inr (1, false)`. -/
theorem contractMaxGrowth_fiveStepGrowthTree :
    (contractMaxGrowth 4 fiveStepGrowthTree).2 = .inr (2, true) ∧
      (contractMaxGrowth 3 (contractMaxGrowth 4 fiveStepGrowthTree).1).2 = .inr (1, false) := by
  decide

end CanonicalGrowthTree

/-- Contracting the largest barred node `m` commutes with `forgetBar` and `contractRightLeaf`. -/
theorem forgetBar_contractBarNode_eq_contractRightLeaf {m : ℕ} :
    ∀ {s : LabeledGrowthTree}, s.IsCanonical → s.HasGrowthBars →
      (∀ x ∈ s.leafLabels, x ≤ m + 1) →
        (s.contractBarNode m).forgetBar = contractRightLeaf (m + 1) s.forgetBar
  | .leaf _, _, _, _ => rfl
  | .node b l r, hc, hb, hle => by
    rcases eq_or_ne b m with rfl | hbm
    · have hr_eq : r = .leaf (b + 1) := LabeledGrowthTree.right_eq_leaf_of_bar_eq hc hb hle
      subst r; simp [LabeledGrowthTree.contractBarNode, contractRightLeaf]
    · have hr_ne : r.forgetBar ≠ .leaf (m + 1) := fun hrf ↦ by
        have hmin : r.minLeaf = m + 1 := by
          rw [← LabeledGrowthTree.minLabel_forgetBar, hrf, BinaryTreeShape.minLabel_leaf]
        have hbr := hb.1; omega
      have hlel : ∀ x ∈ l.leafLabels, x ≤ m + 1 := fun x hx ↦ hle x (by simp [hx])
      have hler : ∀ x ∈ r.leafLabels, x ≤ m + 1 := fun x hx ↦ hle x (by simp [hx])
      simp [LabeledGrowthTree.contractBarNode, hbm, contractRightLeaf, hr_ne,
        forgetBar_contractBarNode_eq_contractRightLeaf hc.2.1 hb.2.1 hlel,
        forgetBar_contractBarNode_eq_contractRightLeaf hc.2.2 hb.2.2 hler]

/-- Largest-leaf contraction on phylogenetic trees: removing leaf `k + 2` and its parent edge. -/
def contractMaxLeaf (k : ℕ) (ψ : PhylogeneticTree (k + 1)) : PhylogeneticTree k :=
  ⟨contractRightLeaf (k + 2) ψ.val, by
    let σ := (CanonicalGrowthTree.equivPhylogeneticTree (k + 1)).symm ψ
    have hle : ∀ x ∈ σ.val.leafLabels, x ≤ k + 2 := fun x hx ↦ by
      have hmem := List.mem_range'_1.mp (σ.2.2.2.mem_iff.mp hx); omega
    have hfg : σ.val.forgetBar = ψ.val :=
      congrArg Subtype.val ((CanonicalGrowthTree.equivPhylogeneticTree (k + 1)).apply_symm_apply ψ)
    have heq : contractRightLeaf (k + 2) ψ.val =
        (CanonicalGrowthTree.contractMaxGrowth k σ).1.val.forgetBar := by
      rw [CanonicalGrowthTree.val_fst_contractMaxGrowth, ← hfg]
      exact (forgetBar_contractBarNode_eq_contractRightLeaf σ.2.1 σ.2.2.1 hle).symm
    rw [heq]; exact (CanonicalGrowthTree.contractMaxGrowth k σ).1.2.isPhylogeneticTree_forgetBar⟩

@[simp] theorem val_contractMaxLeaf (k : ℕ) (ψ : PhylogeneticTree (k + 1)) :
    (contractMaxLeaf k ψ).val = contractRightLeaf (k + 2) ψ.val := rfl

/-- Contracting leaf `k + 2` on `PhylogeneticTree (k + 1)` commutes with `contractMaxGrowth`. -/
theorem contractMaxLeaf_equivPhylogeneticTree (k : ℕ) (σ : CanonicalGrowthTree (k + 1)) :
    contractMaxLeaf k (CanonicalGrowthTree.equivPhylogeneticTree (k + 1) σ) =
      CanonicalGrowthTree.equivPhylogeneticTree k
        (CanonicalGrowthTree.contractMaxGrowth k σ).1 := by
  ext; have hle : ∀ x ∈ σ.val.leafLabels, x ≤ k + 2 := fun x hx ↦ by
    have hmem := List.mem_range'_1.mp (σ.2.2.2.mem_iff.mp hx); omega
  exact (forgetBar_contractBarNode_eq_contractRightLeaf σ.2.1 σ.2.2.1 hle).symm

/-- Semple--Steel formula: `Fintype.card (PhylogeneticTree n) = (2 * n - 1)‼`. -/
theorem card_phylogeneticTree_eq_doubleFactorial (n : ℕ) :
    Fintype.card (PhylogeneticTree n) = (2 * n - 1)‼ := by
  rw [← Fintype.card_congr ((CanonicalGrowthTree.choicesEquiv n).trans
    (CanonicalGrowthTree.equivPhylogeneticTree n)), card_pi_rankContainmentChoice]

/-- For `2 ≤ ℓ`, `Fintype.card (PhylogeneticTree (ℓ - 1)) = (2 * ℓ - 3)‼`. -/
theorem card_phylogeneticTree_sub_one_eq_doubleFactorial {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Fintype.card (PhylogeneticTree (ℓ - 1)) = (2 * ℓ - 3)‼ := by
  rw [card_phylogeneticTree_eq_doubleFactorial, show 2 * (ℓ - 1) - 1 = 2 * ℓ - 3 by omega]

/-- There are `15` phylogenetic trees on `4` leaves (`PhylogeneticTree 3`). -/
theorem card_phylogeneticTree_three : Fintype.card (PhylogeneticTree 3) = 15 := by
  rw [card_phylogeneticTree_eq_doubleFactorial]; decide

/-- The canonical `5`-leaf phylogenetic tree at the right of `bijj.pdf`. -/
def fig13PhylogeneticTree : PhylogeneticTree 4 :=
  CanonicalGrowthTree.equivPhylogeneticTree 4 CanonicalGrowthTree.fig12GrowthTree

/-- Explicit canonical shape of `fig13PhylogeneticTree` and its largest-leaf contraction. -/
theorem val_fig13PhylogeneticTree_and_contract :
    fig13PhylogeneticTree.val =
      .branch (.branch (.leaf 1) (.branch (.leaf 2) (.leaf 3))) (.branch (.leaf 4) (.leaf 5)) ∧
      (contractMaxLeaf 3 fig13PhylogeneticTree).val =
        .branch (.branch (.leaf 1) (.branch (.leaf 2) (.leaf 3))) (.leaf 4) := by decide

/-- Alias for `fig13PhylogeneticTree`. -/
abbrev fig12PhylogeneticTree : PhylogeneticTree 4 := fig13PhylogeneticTree

/-- Explicit canonical shape of `fig12PhylogeneticTree` and its largest-leaf contraction. -/
theorem val_fig12PhylogeneticTree_and_contract :
    fig12PhylogeneticTree.val =
      .branch (.branch (.leaf 1) (.branch (.leaf 2) (.leaf 3))) (.branch (.leaf 4) (.leaf 5)) ∧
      (contractMaxLeaf 3 fig12PhylogeneticTree).val =
        .branch (.branch (.leaf 1) (.branch (.leaf 2) (.leaf 3))) (.leaf 4) :=
  val_fig13PhylogeneticTree_and_contract

end Papers.arxiv_2105_10137
