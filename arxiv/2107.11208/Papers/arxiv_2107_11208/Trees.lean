module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Burton, "Entropy, Derivation
   Operators and Huffman Trees", arXiv:2107.11208 (v1), https://arxiv.org/abs/2107.11208.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11208.Multisets

/-!
# Section 3: Trees over Multisets, Actions, Sum, Product, and Leaf Depth

This module formalizes Definitions 1–5 (commutative multiset-labeled binary trees, scalar action,
left and right thickening, leaf predicates, tree sum, tree product, and leaf depth) of
Simon Burton, *Entropy, Derivation Operators and Huffman Trees* (`arXiv:2107.11208v1`).

## Main definitions

* `Papers.arxiv_2107_11208.Tree`: commutative binary trees with leaves decorated by
  multisets `A →₀ ℕ`, quotiented by child-swap equivalence so that
  `Tree.node Z Δ_X Δ_Y = Tree.node Z Δ_Y Δ_X`.
* `Papers.arxiv_2107_11208.IsTreeOver`: Definition 1 (valid tree over a multiset $X$).
* `Papers.arxiv_2107_11208.scalarAct`: Definition 2 (scalar action $k \cdot \Delta_X$).
* `Papers.arxiv_2107_11208.leftThickening` and `rightThickening`: Definition 3
  (multiset action / $X$-thickening $X \cdot \Delta_Y$ and $\Delta_X \cdot Y$).
* `Papers.arxiv_2107_11208.Tree.leaves`, `IsLeaf`, `treeAdd`, `treeProd`: Definition 4
  (leaf predicate $\mathrm{Leaf}(X, \Delta_Y)$, sum of trees $\Delta_X + \Delta_Y$ by leaf
  attachment, and product of trees $\Delta_X \times \Delta_Y = X\Delta_Y + \Delta_X Y$).
* `Papers.arxiv_2107_11208.leafDepth`: Definition 5 (depth
  $\mathrm{Depth}(X, \Delta_Y)$ of a leaf $X$ in a tree $\Delta_Y$).

## Main results

* `Papers.arxiv_2107_11208.Tree.node_comm`: commutativity of binary tree nodes.
* `Papers.arxiv_2107_11208.IsTreeOver.scalarAct`, `IsTreeOver.leftThickening`,
  `IsTreeOver.rightThickening`, and `IsTreeOver.treeProd`: preservation of `IsTreeOver` under
  scalar action, thickenings, and tree product.
* `Papers.arxiv_2107_11208.eq_zero_of_isLeaf_both`: uniqueness of non-zero leaf occurrences
  across disjoint subtrees.
* `Papers.arxiv_2107_11208.leafDepth_pair_left` and `leafDepth_pair_right`: recursive depth
  equations for non-zero leaves of disjoint merges.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_11208

/-! ## Raw ordered binary trees and commutative child-swap quotient -/

/-- Ordered binary pre-trees with multiset leaves, prior to quotienting by commutativity of the
two child arguments.
Source: `entropy.tex`, lines 266–280. -/
inductive PreTree (A : Type*) : Type _
  | leaf (X : A →₀ ℕ) : PreTree A
  | branch (left right : PreTree A) : PreTree A

/-- Commutative equivalence relation on `PreTree A` identifying `branch l r` with `branch r l`.
Source: `entropy.tex`, lines 278–280. -/
inductive PreTree.Equiv {A : Type*} : PreTree A → PreTree A → Prop
  | leaf (X : A →₀ ℕ) : PreTree.Equiv (.leaf X) (.leaf X)
  | branch_same {l₁ r₁ l₂ r₂ : PreTree A}
      (hl : PreTree.Equiv l₁ l₂) (hr : PreTree.Equiv r₁ r₂) :
      PreTree.Equiv (.branch l₁ r₁) (.branch l₂ r₂)
  | branch_swap {l₁ r₁ l₂ r₂ : PreTree A}
      (hl : PreTree.Equiv l₁ r₂) (hr : PreTree.Equiv r₁ l₂) :
      PreTree.Equiv (.branch l₁ r₁) (.branch l₂ r₂)

lemma PreTree.Equiv.refl {A : Type*} (t : PreTree A) : PreTree.Equiv t t := by
  induction t with
  | leaf X => exact .leaf X
  | branch l r ihl ihr => exact .branch_same ihl ihr

lemma PreTree.Equiv.symm {A : Type*} {t₁ t₂ : PreTree A} (h : PreTree.Equiv t₁ t₂) :
    PreTree.Equiv t₂ t₁ := by
  induction h with
  | leaf X => exact .leaf X
  | branch_same _ _ ihl ihr => exact .branch_same ihl ihr
  | branch_swap _ _ ihl ihr => exact .branch_swap ihr ihl

lemma PreTree.Equiv.trans {A : Type*} {t₁ t₂ t₃ : PreTree A}
    (h₁₂ : PreTree.Equiv t₁ t₂) (h₂₃ : PreTree.Equiv t₂ t₃) :
    PreTree.Equiv t₁ t₃ := by
  induction h₁₂ generalizing t₃ with
  | leaf X => exact h₂₃
  | branch_same _ _ ihl ihr =>
    cases h₂₃ with
    | branch_same hl₂ hr₂ => exact .branch_same (ihl hl₂) (ihr hr₂)
    | branch_swap hl₂ hr₂ => exact .branch_swap (ihl hl₂) (ihr hr₂)
  | branch_swap _ _ ihl ihr =>
    cases h₂₃ with
    | branch_same hl₂ hr₂ => exact .branch_swap (ihl hr₂) (ihr hl₂)
    | branch_swap hl₂ hr₂ => exact .branch_same (ihl hr₂) (ihr hl₂)

/-- Setoid of ordered pre-trees modulo commutativity of sibling branches.
Source: `entropy.tex`, lines 278–280. -/
def PreTree.setoid (A : Type*) : Setoid (PreTree A) where
  r := PreTree.Equiv
  iseqv := ⟨PreTree.Equiv.refl, PreTree.Equiv.symm, PreTree.Equiv.trans⟩

/-- Binary trees with nodes decorated by multisets over $A$, modulo commutativity of the two
branch arguments so that $\mathrm{Tree}(X+Y, \Delta_X, \Delta_Y) =
\mathrm{Tree}(X+Y, \Delta_Y, \Delta_X)$.
Source: `entropy.tex`, lines 266–280 (Definition 1). -/
def Tree (A : Type*) : Type _ :=
  Quotient (PreTree.setoid A)

/-- Single-node tree $\mathrm{Tree}(X)$ over a multiset $X$.
Source: `entropy.tex`, line 268 (Definition 1(1)). -/
def Tree.single {A : Type*} (X : A →₀ ℕ) : Tree A :=
  Quotient.mk (PreTree.setoid A) (.leaf X)

/-- Internal tree constructor $\mathrm{Tree}(\Delta_X, \Delta_Y)$ joining subtrees $\Delta_X$
and $\Delta_Y$.
Source: `entropy.tex`, lines 269–272 (Definition 1(2)). -/
def Tree.pair {A : Type*} (Δ₁ Δ₂ : Tree A) : Tree A :=
  Quotient.lift₂ (fun t₁ t₂ => Quotient.mk (PreTree.setoid A) (.branch t₁ t₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (.branch_same h₁ h₂)) Δ₁ Δ₂

/-- The paper's 3-argument tree notation $\mathrm{Tree}(Z, \Delta_X, \Delta_Y)$ where
$Z = X + Y$ is the root multiset.
Source: `entropy.tex`, line 272 (Definition 1(2)). -/
def Tree.node {A : Type*} (_Z : A →₀ ℕ) (Δ₁ Δ₂ : Tree A) : Tree A :=
  Tree.pair Δ₁ Δ₂

lemma Tree.node_def {A : Type*} (Z : A →₀ ℕ) (Δ₁ Δ₂ : Tree A) :
    Tree.node Z Δ₁ Δ₂ = Tree.pair Δ₁ Δ₂ := by rfl

/-- Commutativity of $\mathrm{Tree}(\cdot, \cdot, \cdot)$ in the last two arguments:
$\mathrm{Tree}(Z, \Delta_X, \Delta_Y) = \mathrm{Tree}(Z, \Delta_Y, \Delta_X)$.
Source: `entropy.tex`, lines 278–280. -/
theorem Tree.pair_comm {A : Type*} (Δ₁ Δ₂ : Tree A) :
    Tree.pair Δ₁ Δ₂ = Tree.pair Δ₂ Δ₁ := by
  refine Quotient.inductionOn₂ Δ₁ Δ₂ (fun t₁ t₂ => ?_)
  exact Quotient.sound (.branch_swap (PreTree.Equiv.refl t₁) (PreTree.Equiv.refl t₂))

theorem Tree.node_comm {A : Type*} (Z : A →₀ ℕ) (Δ₁ Δ₂ : Tree A) :
    Tree.node Z Δ₁ Δ₂ = Tree.node Z Δ₂ Δ₁ :=
  Tree.pair_comm Δ₁ Δ₂

/-! ## Root multiset and Definition 1 (`IsTreeOver`) -/

private noncomputable def PreTree.root {A : Type*} : PreTree A → (A →₀ ℕ)
  | .leaf X => X
  | .branch l r => l.root + r.root

private lemma PreTree.Equiv.root_eq {A : Type*} {t₁ t₂ : PreTree A}
    (h : PreTree.Equiv t₁ t₂) : t₁.root = t₂.root := by
  induction h with
  | leaf X => rfl
  | branch_same _ _ ihl ihr => simp [PreTree.root, ihl, ihr]
  | branch_swap _ _ ihl ihr => simp [PreTree.root, ihl, ihr, add_comm]

/-- The root multiset of a tree $\Delta$.
Source: `entropy.tex`, lines 267–277. -/
noncomputable def Tree.root {A : Type*} (Δ : Tree A) : A →₀ ℕ :=
  Quotient.lift PreTree.root (fun _ _ h => PreTree.Equiv.root_eq h) Δ

@[simp]
lemma Tree.root_single {A : Type*} (X : A →₀ ℕ) :
    (Tree.single X).root = X := by rfl

@[simp]
lemma Tree.root_pair {A : Type*} (Δ₁ Δ₂ : Tree A) :
    (Tree.pair Δ₁ Δ₂).root = Δ₁.root + Δ₂.root := by
  refine Quotient.inductionOn₂ Δ₁ Δ₂ (fun _ _ => rfl)

@[simp]
lemma Tree.root_node {A : Type*} (Z : A →₀ ℕ) (Δ₁ Δ₂ : Tree A) :
    (Tree.node Z Δ₁ Δ₂).root = Δ₁.root + Δ₂.root :=
  Tree.root_pair Δ₁ Δ₂

private def PreTree.IsValid {A : Type*} : PreTree A → Prop
  | .leaf _ => True
  | .branch l r => AreDisjoint l.root r.root ∧ l.IsValid ∧ r.IsValid

private lemma PreTree.Equiv.isValid_iff {A : Type*} {t₁ t₂ : PreTree A}
    (h : PreTree.Equiv t₁ t₂) : t₁.IsValid ↔ t₂.IsValid := by
  induction h with
  | leaf _ => exact Iff.rfl
  | branch_same hl hr ihl ihr =>
    simp only [PreTree.IsValid, PreTree.Equiv.root_eq hl, PreTree.Equiv.root_eq hr, ihl, ihr]
  | branch_swap hl hr ihl ihr =>
    simp only [PreTree.IsValid, PreTree.Equiv.root_eq hl, PreTree.Equiv.root_eq hr, ihl, ihr]
    exact ⟨fun ⟨hd, h1, h2⟩ => ⟨hd.symm, h2, h1⟩, fun ⟨hd, h1, h2⟩ => ⟨hd.symm, h2, h1⟩⟩

/-- Predicate that a tree $\Delta$ has pairwise disjoint child multisets at every internal node.
Source: `entropy.tex`, lines 266–273 (Definition 1). -/
def Tree.IsValid {A : Type*} (Δ : Tree A) : Prop :=
  Quotient.lift PreTree.IsValid (fun _ _ h => propext (PreTree.Equiv.isValid_iff h)) Δ

@[simp]
lemma Tree.isValid_single {A : Type*} (X : A →₀ ℕ) :
    (Tree.single X).IsValid := trivial

@[simp]
lemma Tree.isValid_pair {A : Type*} (Δ₁ Δ₂ : Tree A) :
    (Tree.pair Δ₁ Δ₂).IsValid ↔
      AreDisjoint Δ₁.root Δ₂.root ∧ Δ₁.IsValid ∧ Δ₂.IsValid := by
  refine Quotient.inductionOn₂ Δ₁ Δ₂ (fun _ _ => Iff.rfl)

private def PreTree.ForallInternal {A : Type*} (P : (A →₀ ℕ) → Prop) : PreTree A → Prop
  | .leaf _ => True
  | .branch l r => P (l.root + r.root) ∧ l.ForallInternal P ∧ r.ForallInternal P

private lemma PreTree.Equiv.forallInternal_iff {A : Type*} (P : (A →₀ ℕ) → Prop)
    {t₁ t₂ : PreTree A} (h : PreTree.Equiv t₁ t₂) :
    t₁.ForallInternal P ↔ t₂.ForallInternal P := by
  induction h with
  | leaf _ => exact Iff.rfl
  | branch_same hl hr ihl ihr =>
    simp only [PreTree.ForallInternal, PreTree.Equiv.root_eq hl, PreTree.Equiv.root_eq hr, ihl, ihr]
  | branch_swap hl hr ihl ihr =>
    simp only [PreTree.ForallInternal, PreTree.Equiv.root_eq hl, PreTree.Equiv.root_eq hr,
      ihl, ihr, add_comm]
    exact ⟨fun ⟨h0, h1, h2⟩ => ⟨h0, h2, h1⟩, fun ⟨h0, h1, h2⟩ => ⟨h0, h2, h1⟩⟩

/-- Predicate that every internal node of a tree $\Delta$ has root multiset satisfying $P$.
Source: `entropy.tex`, lines 266–280 (Definition 1). -/
def Tree.ForallInternal {A : Type*} (P : (A →₀ ℕ) → Prop) (Δ : Tree A) : Prop :=
  Quotient.lift (PreTree.ForallInternal P)
    (fun _ _ h => propext (PreTree.Equiv.forallInternal_iff P h)) Δ

@[simp]
lemma Tree.forallInternal_single {A : Type*} (P : (A →₀ ℕ) → Prop) (X : A →₀ ℕ) :
    (Tree.single X).ForallInternal P := trivial

@[simp]
lemma Tree.forallInternal_pair {A : Type*} (P : (A →₀ ℕ) → Prop) (Δ₁ Δ₂ : Tree A) :
    (Tree.pair Δ₁ Δ₂).ForallInternal P ↔
      P (Δ₁.root + Δ₂.root) ∧ Δ₁.ForallInternal P ∧ Δ₂.ForallInternal P := by
  refine Quotient.inductionOn₂ Δ₁ Δ₂ (fun _ _ => Iff.rfl)

/-- Definition 1: $\Delta$ is a tree over a multiset $X$.
(1) For any multiset $X$, $\mathrm{Tree}(X)$ is a tree over $X$.
(2) If $X$ and $Y$ are disjoint multisets, $\Delta_X$ is a tree over $X$, and $\Delta_Y$ is a
tree over $Y$, then $\mathrm{Tree}(X+Y, \Delta_X, \Delta_Y)$ is a tree over $X+Y$.
Source: `entropy.tex`, lines 266–273 (Definition 1). -/
def IsTreeOver {A : Type*} (Δ : Tree A) (X : A →₀ ℕ) : Prop :=
  Δ.IsValid ∧ Δ.root = X

lemma isTreeOver_def {A : Type*} (Δ : Tree A) (X : A →₀ ℕ) :
    IsTreeOver Δ X = (Δ.IsValid ∧ Δ.root = X) := by rfl

@[simp]
theorem isTreeOver_single {A : Type*} (X : A →₀ ℕ) :
    IsTreeOver (Tree.single X) X :=
  ⟨trivial, rfl⟩

@[simp]
theorem isTreeOver_single_iff {A : Type*} (X Y : A →₀ ℕ) :
    IsTreeOver (Tree.single X) Y ↔ X = Y := by
  simp [IsTreeOver]

theorem IsTreeOver.root_eq {A : Type*} {Δ : Tree A} {X : A →₀ ℕ} (h : IsTreeOver Δ X) :
    Δ.root = X :=
  h.2

theorem IsTreeOver.isValid {A : Type*} {Δ : Tree A} {X : A →₀ ℕ} (h : IsTreeOver Δ X) :
    Δ.IsValid :=
  h.1

theorem IsTreeOver.pair {A : Type*} {Δ_X Δ_Y : Tree A} {X Y : A →₀ ℕ}
    (hXY : AreDisjoint X Y) (hX : IsTreeOver Δ_X X) (hY : IsTreeOver Δ_Y Y) :
    IsTreeOver (Tree.pair Δ_X Δ_Y) (X + Y) := by
  refine ⟨?_, ?_⟩
  · rw [Tree.isValid_pair, hX.root_eq, hY.root_eq]
    exact ⟨hXY, hX.isValid, hY.isValid⟩
  · rw [Tree.root_pair, hX.root_eq, hY.root_eq]

theorem IsTreeOver.node {A : Type*} {Δ_X Δ_Y : Tree A} {X Y : A →₀ ℕ}
    (hXY : AreDisjoint X Y) (hX : IsTreeOver Δ_X X) (hY : IsTreeOver Δ_Y Y) :
    IsTreeOver (Tree.node (X + Y) Δ_X Δ_Y) (X + Y) :=
  IsTreeOver.pair hXY hX hY

theorem isTreeOver_pair_iff {A : Type*} {Δ₁ Δ₂ : Tree A} {Z : A →₀ ℕ} :
    IsTreeOver (Tree.pair Δ₁ Δ₂) Z ↔
      ∃ X Y : A →₀ ℕ, AreDisjoint X Y ∧ Z = X + Y ∧ IsTreeOver Δ₁ X ∧ IsTreeOver Δ₂ Y := by
  constructor
  · rintro ⟨hval, hroot⟩
    rw [Tree.isValid_pair] at hval
    rw [Tree.root_pair] at hroot
    exact ⟨Δ₁.root, Δ₂.root, hval.1, hroot.symm, ⟨hval.2.1, rfl⟩, ⟨hval.2.2, rfl⟩⟩
  · rintro ⟨X, Y, hXY, rfl, hX, hY⟩
    exact IsTreeOver.pair hXY hX hY

/-- Structural induction principle for `Tree A`. -/
theorem Tree.inductionOn {A : Type*} {motive : Tree A → Prop} (Δ : Tree A)
    (single : ∀ X : A →₀ ℕ, motive (Tree.single X))
    (pair : ∀ Δ₁ Δ₂ : Tree A, motive Δ₁ → motive Δ₂ → motive (Tree.pair Δ₁ Δ₂)) :
    motive Δ := by
  refine Quotient.inductionOn Δ (fun t => ?_)
  induction t with
  | leaf X => exact single X
  | branch l r ihl ihr =>
    exact pair (Quotient.mk (PreTree.setoid A) l) (Quotient.mk (PreTree.setoid A) r) ihl ihr

/-- Structural induction principle for valid trees `IsTreeOver Δ X` (Definition 1). -/
theorem IsTreeOver.inductionOn {A : Type*} {motive : Tree A → (A →₀ ℕ) → Prop}
    {Δ : Tree A} {X : A →₀ ℕ} (h : IsTreeOver Δ X)
    (single : ∀ X : A →₀ ℕ, motive (Tree.single X) X)
    (pair : ∀ {Δ₁ Δ₂ : Tree A} {X₁ X₂ : A →₀ ℕ},
      AreDisjoint X₁ X₂ → IsTreeOver Δ₁ X₁ → IsTreeOver Δ₂ X₂ →
      motive Δ₁ X₁ → motive Δ₂ X₂ → motive (Tree.pair Δ₁ Δ₂) (X₁ + X₂)) :
    motive Δ X := by
  induction Δ using Tree.inductionOn generalizing X with
  | single Y =>
    rcases (isTreeOver_single_iff Y X).mp h with rfl
    exact single Y
  | pair Δ₁ Δ₂ ih₁ ih₂ =>
    rcases isTreeOver_pair_iff.mp h with ⟨X₁, X₂, hdisj, rfl, h₁, h₂⟩
    exact pair hdisj h₁ h₂ (ih₁ h₁) (ih₂ h₂)

/-! ## Definitions 2 and 3: Scalar and multiset actions (thickenings) -/

private noncomputable def PreTree.scalarAct {A : Type*} (k : ℕ) : PreTree A → PreTree A
  | .leaf X => .leaf (k • X)
  | .branch l r => .branch (l.scalarAct k) (r.scalarAct k)

private lemma PreTree.Equiv.scalarAct {A : Type*} (k : ℕ) {t₁ t₂ : PreTree A}
    (h : PreTree.Equiv t₁ t₂) : PreTree.Equiv (t₁.scalarAct k) (t₂.scalarAct k) := by
  induction h with
  | leaf X => exact .leaf (k • X)
  | branch_same _ _ ihl ihr => exact .branch_same ihl ihr
  | branch_swap _ _ ihl ihr => exact .branch_swap ihl ihr

/-- Definition 2: Scalar action $k \cdot \Delta_X$ of $k \in \mathbb{N}$ on a tree $\Delta_X$:
(1) $k \cdot \mathrm{Tree}(X) := \mathrm{Tree}(k \cdot X)$.
(2) $k \cdot \mathrm{Tree}(X+Y, \Delta_X, \Delta_Y) :=
\mathrm{Tree}(k \cdot (X+Y), k \cdot \Delta_X, k \cdot \Delta_Y)$.
Source: `entropy.tex`, lines 296–301 (Definition 2). -/
noncomputable def scalarAct {A : Type*} (k : ℕ) (Δ : Tree A) : Tree A :=
  Quotient.lift (fun t => Quotient.mk (PreTree.setoid A) (t.scalarAct k))
    (fun _ _ h => Quotient.sound (PreTree.Equiv.scalarAct k h)) Δ

@[simp]
theorem scalarAct_single {A : Type*} (k : ℕ) (X : A →₀ ℕ) :
    scalarAct k (Tree.single X) = Tree.single (k • X) := by rfl

@[simp]
theorem scalarAct_pair {A : Type*} (k : ℕ) (Δ₁ Δ₂ : Tree A) :
    scalarAct k (Tree.pair Δ₁ Δ₂) = Tree.pair (scalarAct k Δ₁) (scalarAct k Δ₂) := by
  refine Quotient.inductionOn₂ Δ₁ Δ₂ (fun _ _ => rfl)

@[simp]
theorem scalarAct_node {A : Type*} (k : ℕ) (Z : A →₀ ℕ) (Δ₁ Δ₂ : Tree A) :
    scalarAct k (Tree.node Z Δ₁ Δ₂) =
      Tree.node (k • Z) (scalarAct k Δ₁) (scalarAct k Δ₂) :=
  scalarAct_pair k Δ₁ Δ₂

@[simp]
lemma root_scalarAct {A : Type*} (k : ℕ) (Δ : Tree A) :
    (scalarAct k Δ).root = k • Δ.root := by
  induction Δ using Tree.inductionOn with
  | single _ => rfl
  | pair _ _ ih₁ ih₂ => simp [ih₁, ih₂, smul_add]

theorem IsTreeOver.scalarAct {A : Type*} (k : ℕ) {Δ : Tree A} {X : A →₀ ℕ}
    (h : IsTreeOver Δ X) :
    IsTreeOver (scalarAct k Δ) (k • X) := by
  induction Δ using Tree.inductionOn generalizing X with
  | single Y =>
    rcases (isTreeOver_single_iff Y X).mp h with rfl
    exact isTreeOver_single (k • Y)
  | pair Δ₁ Δ₂ ih₁ ih₂ =>
    rcases isTreeOver_pair_iff.mp h with ⟨X₁, X₂, hXY, rfl, h₁, h₂⟩
    rw [scalarAct_pair, smul_add]
    exact IsTreeOver.pair ((hXY.smul_left k).smul_right k) (ih₁ h₁) (ih₂ h₂)

private noncomputable def PreTree.leftThickening {A B : Type*} (X : A →₀ ℕ) :
    PreTree B → PreTree (A × B)
  | .leaf Y => .leaf (multisetProd X Y)
  | .branch l r => .branch (l.leftThickening X) (r.leftThickening X)

private lemma PreTree.Equiv.leftThickening {A B : Type*} (X : A →₀ ℕ) {t₁ t₂ : PreTree B}
    (h : PreTree.Equiv t₁ t₂) :
    PreTree.Equiv (t₁.leftThickening X) (t₂.leftThickening X) := by
  induction h with
  | leaf Y => exact .leaf (multisetProd X Y)
  | branch_same _ _ ihl ihr => exact .branch_same ihl ihr
  | branch_swap _ _ ihl ihr => exact .branch_swap ihl ihr

/-- Definition 3: Multiset left action ($X$-thickening) $X \cdot \Delta_Y$:
(1) $X \cdot \mathrm{Tree}(Y) := \mathrm{Tree}(X \times Y)$.
(2) $X \cdot \mathrm{Tree}(Y+Z, \Delta_Y, \Delta_Z) :=
\mathrm{Tree}(X \times (Y+Z), X \cdot \Delta_Y, X \cdot \Delta_Z)$.
Source: `entropy.tex`, lines 304–311 (Definition 3). -/
noncomputable def leftThickening {A B : Type*} (X : A →₀ ℕ) (Δ : Tree B) : Tree (A × B) :=
  Quotient.lift (fun t => Quotient.mk (PreTree.setoid (A × B)) (t.leftThickening X))
    (fun _ _ h => Quotient.sound (PreTree.Equiv.leftThickening X h)) Δ

@[simp]
theorem leftThickening_single {A B : Type*} (X : A →₀ ℕ) (Y : B →₀ ℕ) :
    leftThickening X (Tree.single Y) = Tree.single (multisetProd X Y) := by rfl

@[simp]
theorem leftThickening_pair {A B : Type*} (X : A →₀ ℕ) (Δ₁ Δ₂ : Tree B) :
    leftThickening X (Tree.pair Δ₁ Δ₂) =
      Tree.pair (leftThickening X Δ₁) (leftThickening X Δ₂) := by
  refine Quotient.inductionOn₂ Δ₁ Δ₂ (fun _ _ => rfl)

@[simp]
theorem leftThickening_node {A B : Type*} (X : A →₀ ℕ) (W : B →₀ ℕ) (Δ₁ Δ₂ : Tree B) :
    leftThickening X (Tree.node W Δ₁ Δ₂) =
      Tree.node (multisetProd X W) (leftThickening X Δ₁) (leftThickening X Δ₂) :=
  leftThickening_pair X Δ₁ Δ₂

@[simp]
lemma root_leftThickening {A B : Type*} (X : A →₀ ℕ) (Δ : Tree B) :
    (leftThickening X Δ).root = multisetProd X Δ.root := by
  induction Δ using Tree.inductionOn with
  | single _ => rfl
  | pair _ _ ih₁ ih₂ => simp [ih₁, ih₂, multisetProd_add_right]

theorem IsTreeOver.leftThickening {A B : Type*} (X : A →₀ ℕ) {Δ : Tree B} {Y : B →₀ ℕ}
    (h : IsTreeOver Δ Y) :
    IsTreeOver (leftThickening X Δ) (multisetProd X Y) := by
  induction Δ using Tree.inductionOn generalizing Y with
  | single Y₀ =>
    rcases (isTreeOver_single_iff Y₀ Y).mp h with rfl
    exact isTreeOver_single (multisetProd X Y₀)
  | pair Δ₁ Δ₂ ih₁ ih₂ =>
    rcases isTreeOver_pair_iff.mp h with ⟨Y₁, Y₂, hYZ, rfl, h₁, h₂⟩
    rw [leftThickening_pair, multisetProd_add_right]
    exact IsTreeOver.pair (hYZ.multisetProd_right X) (ih₁ h₁) (ih₂ h₂)

private noncomputable def PreTree.rightThickening {A B : Type*} :
    PreTree A → (B →₀ ℕ) → PreTree (A × B)
  | .leaf X, Y => .leaf (multisetProd X Y)
  | .branch l r, Y => .branch (l.rightThickening Y) (r.rightThickening Y)

private lemma PreTree.Equiv.rightThickening {A B : Type*} {t₁ t₂ : PreTree A} (Y : B →₀ ℕ)
    (h : PreTree.Equiv t₁ t₂) :
    PreTree.Equiv (t₁.rightThickening Y) (t₂.rightThickening Y) := by
  induction h with
  | leaf X => exact .leaf (multisetProd X Y)
  | branch_same _ _ ihl ihr => exact .branch_same ihl ihr
  | branch_swap _ _ ihl ihr => exact .branch_swap ihl ihr

/-- Right multiset action ($\Delta_X$-thickened multiset) $\Delta_X \cdot Y$:
(1) $\mathrm{Tree}(X) \cdot Y := \mathrm{Tree}(X \times Y)$.
(2) $\mathrm{Tree}(X_1 + X_2, \Delta_{X_1}, \Delta_{X_2}) \cdot Y :=
\mathrm{Tree}((X_1 + X_2) \times Y, \Delta_{X_1} \cdot Y, \Delta_{X_2} \cdot Y)$.
Source: `entropy.tex`, lines 338–347. -/
noncomputable def rightThickening {A B : Type*} (Δ : Tree A) (Y : B →₀ ℕ) : Tree (A × B) :=
  Quotient.lift (fun t => Quotient.mk (PreTree.setoid (A × B)) (t.rightThickening Y))
    (fun _ _ h => Quotient.sound (PreTree.Equiv.rightThickening Y h)) Δ

@[simp]
theorem rightThickening_single {A B : Type*} (X : A →₀ ℕ) (Y : B →₀ ℕ) :
    rightThickening (Tree.single X) Y = Tree.single (multisetProd X Y) := by rfl

@[simp]
theorem rightThickening_pair {A B : Type*} (Δ₁ Δ₂ : Tree A) (Y : B →₀ ℕ) :
    rightThickening (Tree.pair Δ₁ Δ₂) Y =
      Tree.pair (rightThickening Δ₁ Y) (rightThickening Δ₂ Y) := by
  refine Quotient.inductionOn₂ Δ₁ Δ₂ (fun _ _ => rfl)

@[simp]
lemma root_rightThickening {A B : Type*} (Δ : Tree A) (Y : B →₀ ℕ) :
    (rightThickening Δ Y).root = multisetProd Δ.root Y := by
  induction Δ using Tree.inductionOn with
  | single _ => rfl
  | pair _ _ ih₁ ih₂ => simp [ih₁, ih₂, multisetProd_add_left]

theorem IsTreeOver.rightThickening {A B : Type*} {Δ : Tree A} {X : A →₀ ℕ} (Y : B →₀ ℕ)
    (h : IsTreeOver Δ X) :
    IsTreeOver (rightThickening Δ Y) (multisetProd X Y) := by
  induction Δ using Tree.inductionOn generalizing X with
  | single X₀ =>
    rcases (isTreeOver_single_iff X₀ X).mp h with rfl
    exact isTreeOver_single (multisetProd X₀ Y)
  | pair Δ₁ Δ₂ ih₁ ih₂ =>
    rcases isTreeOver_pair_iff.mp h with ⟨X₁, X₂, hX₁X₂, rfl, h₁, h₂⟩
    rw [rightThickening_pair, multisetProd_add_left]
    exact IsTreeOver.pair (hX₁X₂.multisetProd_left Y) (ih₁ h₁) (ih₂ h₂)

/-! ## Definition 4: Leaves, tree sum ($\Delta_X + \Delta_Y$), and tree product -/

private noncomputable def PreTree.leaves {A : Type*} : PreTree A → Finset (A →₀ ℕ) := by
  classical
  exact fun t =>
    match t with
    | .leaf X => {X}
    | .branch l r => l.leaves ∪ r.leaves

private lemma PreTree.Equiv.leaves_eq {A : Type*} {t₁ t₂ : PreTree A}
    (h : PreTree.Equiv t₁ t₂) : t₁.leaves = t₂.leaves := by
  classical
  induction h with
  | leaf _ => rfl
  | branch_same _ _ ihl ihr => simp [PreTree.leaves, ihl, ihr]
  | branch_swap _ _ ihl ihr => simp [PreTree.leaves, ihl, ihr, Finset.union_comm]

/-- The finite set of leaf multisets of a tree $\Delta$.
Source: `entropy.tex`, lines 317–326 and 375. -/
noncomputable def Tree.leaves {A : Type*} (Δ : Tree A) : Finset (A →₀ ℕ) :=
  Quotient.lift PreTree.leaves (fun _ _ h => PreTree.Equiv.leaves_eq h) Δ

@[simp]
lemma Tree.leaves_single {A : Type*} (X : A →₀ ℕ) :
    (Tree.single X).leaves = {X} := by rfl

@[simp]
lemma Tree.leaves_pair {A : Type*} [DecidableEq A] (Δ₁ Δ₂ : Tree A) :
    (Tree.pair Δ₁ Δ₂).leaves = Δ₁.leaves ∪ Δ₂.leaves := by
  refine Quotient.inductionOn₂ Δ₁ Δ₂ (fun t₁ t₂ => ?_)
  change (PreTree.branch t₁ t₂).leaves = t₁.leaves ∪ t₂.leaves
  ext X
  simp [PreTree.leaves]

/-- Definition 4: Predicate $\mathrm{Leaf}(X, \Delta_Y)$ that $X$ is a leaf of $\Delta_Y$:
(1) $X$ is a leaf of $\mathrm{Tree}(X)$.
(2) If $X$ is a leaf of $\Delta_Y$ then $X$ is a leaf of $\mathrm{Tree}(Y+Z, \Delta_Y, \Delta_Z)$.
Source: `entropy.tex`, lines 317–326 (Definition 4). -/
def IsLeaf {A : Type*} (X : A →₀ ℕ) (Δ : Tree A) : Prop :=
  X ∈ Δ.leaves

lemma isLeaf_def {A : Type*} (X : A →₀ ℕ) (Δ : Tree A) :
    IsLeaf X Δ = (X ∈ Δ.leaves) := by rfl

@[simp]
theorem isLeaf_single_iff {A : Type*} (X Y : A →₀ ℕ) :
    IsLeaf X (Tree.single Y) ↔ X = Y := by
  simp [IsLeaf]

theorem isLeaf_single_self {A : Type*} (X : A →₀ ℕ) :
    IsLeaf X (Tree.single X) := by
  simp

@[simp]
theorem isLeaf_pair_iff {A : Type*} (X : A →₀ ℕ) (Δ₁ Δ₂ : Tree A) :
    IsLeaf X (Tree.pair Δ₁ Δ₂) ↔ IsLeaf X Δ₁ ∨ IsLeaf X Δ₂ := by
  classical
  simp [IsLeaf, Tree.leaves_pair]

theorem IsLeaf.pair_left {A : Type*} {X : A →₀ ℕ} {Δ_Y : Tree A} (Δ_Z : Tree A)
    (h : IsLeaf X Δ_Y) :
    IsLeaf X (Tree.pair Δ_Y Δ_Z) :=
  (isLeaf_pair_iff X Δ_Y Δ_Z).mpr (Or.inl h)

theorem IsLeaf.pair_right {A : Type*} {X : A →₀ ℕ} (Δ_Y : Tree A) {Δ_Z : Tree A}
    (h : IsLeaf X Δ_Z) :
    IsLeaf X (Tree.pair Δ_Y Δ_Z) :=
  (isLeaf_pair_iff X Δ_Y Δ_Z).mpr (Or.inr h)

lemma support_subset_of_isLeaf {A : Type*} {L : A →₀ ℕ} {Δ : Tree A} (hL : IsLeaf L Δ) :
    L.support ⊆ Δ.root.support := by
  induction Δ using Tree.inductionOn with
  | single X =>
    rcases (isLeaf_single_iff L X).mp hL with rfl
    exact Finset.Subset.refl _
  | pair Δ₁ Δ₂ ih₁ ih₂ =>
    rw [Tree.root_pair]
    have hsupp : ∀ {U V : A →₀ ℕ}, U.support ⊆ (U + V).support := by
      intro U V a ha
      rw [Finsupp.mem_support_iff] at ha ⊢
      simp [ha]
    rcases (isLeaf_pair_iff L Δ₁ Δ₂).mp hL with h₁ | h₂
    · exact (ih₁ h₁).trans hsupp
    · rw [add_comm]
      exact (ih₂ h₂).trans hsupp

/-- In any valid tree $\mathrm{Tree}(X+Y, \Delta_X, \Delta_Y)$ with $X$ and $Y$ disjoint, any
common leaf of $\Delta_X$ and $\Delta_Y$ has empty support and is therefore $0$; hence every
non-zero leaf of $\Delta$ occurs in a unique branch.
Source: `entropy.tex`, lines 327–329. -/
theorem eq_zero_of_isLeaf_both {A : Type*} {L : A →₀ ℕ} {Δ₁ Δ₂ : Tree A}
    (hdisj : AreDisjoint Δ₁.root Δ₂.root) (h₁ : IsLeaf L Δ₁) (h₂ : IsLeaf L Δ₂) :
    L = 0 := by
  rw [areDisjoint_iff_disjoint_support] at hdisj
  have hsub₁ := support_subset_of_isLeaf h₁
  have hsub₂ := support_subset_of_isLeaf h₂
  ext a
  by_contra ha
  have hmem : a ∈ L.support := Finsupp.mem_support_iff.mpr ha
  exact Finset.disjoint_left.mp hdisj (hsub₁ hmem) (hsub₂ hmem)

private noncomputable def PreTree.treeAdd {A : Type*} (t : PreTree A) (Δ_Y : PreTree A) :
    PreTree A := by
  classical
  exact match t with
  | .leaf X => if X = Δ_Y.root then Δ_Y else .leaf X
  | .branch l r => .branch (l.treeAdd Δ_Y) (r.treeAdd Δ_Y)

private lemma PreTree.Equiv.treeAdd {A : Type*} {t₁ t₂ s₁ s₂ : PreTree A}
    (ht : PreTree.Equiv t₁ t₂) (hs : PreTree.Equiv s₁ s₂) :
    PreTree.Equiv (t₁.treeAdd s₁) (t₂.treeAdd s₂) := by
  classical
  induction ht with
  | leaf X =>
    simp only [PreTree.treeAdd, PreTree.Equiv.root_eq hs]
    split_ifs
    · exact hs
    · exact .leaf X
  | branch_same _ _ ihl ihr => exact .branch_same ihl ihr
  | branch_swap _ _ ihl ihr => exact .branch_swap ihl ihr

/-- Sum of trees $\Delta_X + \Delta_Y$ defined by attaching $\Delta_Y$ at the leaf
$Y = \mathrm{root}(\Delta_Y)$ of $\Delta_X$.
Source: `entropy.tex`, lines 329–335 (`pic_add.pdf`). -/
noncomputable def treeAdd {A : Type*} (Δ_X Δ_Y : Tree A) : Tree A :=
  Quotient.lift₂ (fun t s => Quotient.mk (PreTree.setoid A) (t.treeAdd s))
    (fun _ _ _ _ ht hs => Quotient.sound (PreTree.Equiv.treeAdd ht hs)) Δ_X Δ_Y

@[simp]
theorem treeAdd_single_of_eq {A : Type*} {X : A →₀ ℕ} (Δ_Y : Tree A) (h : X = Δ_Y.root) :
    treeAdd (Tree.single X) Δ_Y = Δ_Y := by
  revert h
  refine Quotient.inductionOn Δ_Y (fun s h => ?_)
  change X = s.root at h
  change Quotient.mk (PreTree.setoid A) (PreTree.treeAdd (.leaf X) s) =
    Quotient.mk (PreTree.setoid A) s
  simp [PreTree.treeAdd, h]

theorem treeAdd_single_self {A : Type*} (Δ_Y : Tree A) :
    treeAdd (Tree.single Δ_Y.root) Δ_Y = Δ_Y :=
  treeAdd_single_of_eq Δ_Y rfl

@[simp]
theorem treeAdd_single_of_ne {A : Type*} {X : A →₀ ℕ} (Δ_Y : Tree A) (h : X ≠ Δ_Y.root) :
    treeAdd (Tree.single X) Δ_Y = Tree.single X := by
  revert h
  refine Quotient.inductionOn Δ_Y (fun s h => ?_)
  change X ≠ s.root at h
  change Quotient.mk (PreTree.setoid A) (PreTree.treeAdd (.leaf X) s) = Tree.single X
  simp [PreTree.treeAdd, h, Tree.single]

@[simp]
theorem treeAdd_pair {A : Type*} (Δ₁ Δ₂ Δ_Y : Tree A) :
    treeAdd (Tree.pair Δ₁ Δ₂) Δ_Y =
      Tree.pair (treeAdd Δ₁ Δ_Y) (treeAdd Δ₂ Δ_Y) := by
  refine Quotient.inductionOn₃ Δ₁ Δ₂ Δ_Y (fun _ _ _ => rfl)

@[simp]
lemma root_treeAdd {A : Type*} (Δ_X Δ_Y : Tree A) :
    (treeAdd Δ_X Δ_Y).root = Δ_X.root := by
  induction Δ_X using Tree.inductionOn with
  | single X =>
    by_cases h : X = Δ_Y.root
    · rw [treeAdd_single_of_eq Δ_Y h, Tree.root_single, h]
    · rw [treeAdd_single_of_ne Δ_Y h]
  | pair _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂]

private noncomputable def PreTree.treeProd {A B : Type*} (tX : PreTree A) :
    PreTree B → PreTree (A × B)
  | .leaf Y => tX.rightThickening Y
  | .branch l r => .branch (tX.treeProd l) (tX.treeProd r)

private lemma PreTree.Equiv.treeProd {A B : Type*} {t₁ t₂ : PreTree A} {s₁ s₂ : PreTree B}
    (ht : PreTree.Equiv t₁ t₂) (hs : PreTree.Equiv s₁ s₂) :
    PreTree.Equiv (t₁.treeProd s₁) (t₂.treeProd s₂) := by
  induction hs with
  | leaf Y => exact PreTree.Equiv.rightThickening Y ht
  | branch_same _ _ ihl ihr => exact .branch_same ihl ihr
  | branch_swap _ _ ihl ihr => exact .branch_swap ihl ihr

/-- Product of two trees $\Delta_X \times \Delta_Y = X\Delta_Y + \Delta_X Y$, obtained by taking
the $X$-thickened tree $X \cdot \Delta_Y$ and attaching $\Delta_X \cdot L$ at each leaf
$X \times L$ of $X \cdot \Delta_Y$.
Source: `entropy.tex`, lines 337–355 (`pic_prod.pdf`). -/
noncomputable def treeProd {A B : Type*} (Δ_X : Tree A) (Δ_Y : Tree B) : Tree (A × B) :=
  Quotient.lift₂ (fun t s => Quotient.mk (PreTree.setoid (A × B)) (t.treeProd s))
    (fun _ _ _ _ ht hs => Quotient.sound (PreTree.Equiv.treeProd ht hs)) Δ_X Δ_Y

@[simp]
theorem treeProd_single_right {A B : Type*} (Δ_X : Tree A) (Y : B →₀ ℕ) :
    treeProd Δ_X (Tree.single Y) = rightThickening Δ_X Y := by
  refine Quotient.inductionOn Δ_X (fun _ => rfl)

@[simp]
theorem treeProd_pair_right {A B : Type*} (Δ_X : Tree A) (Δ₁ Δ₂ : Tree B) :
    treeProd Δ_X (Tree.pair Δ₁ Δ₂) =
      Tree.pair (treeProd Δ_X Δ₁) (treeProd Δ_X Δ₂) := by
  refine Quotient.inductionOn₃ Δ_X Δ₁ Δ₂ (fun _ _ _ => rfl)

@[simp]
theorem treeProd_single_left {A B : Type*} (X : A →₀ ℕ) (Δ_Y : Tree B) :
    treeProd (Tree.single X) Δ_Y = leftThickening X Δ_Y := by
  induction Δ_Y using Tree.inductionOn with
  | single _ => rfl
  | pair _ _ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp]
lemma root_treeProd {A B : Type*} (Δ_X : Tree A) (Δ_Y : Tree B) :
    (treeProd Δ_X Δ_Y).root = multisetProd Δ_X.root Δ_Y.root := by
  induction Δ_Y using Tree.inductionOn with
  | single _ => simp
  | pair _ _ ih₁ ih₂ => simp [ih₁, ih₂, multisetProd_add_right]

theorem IsTreeOver.treeProd {A B : Type*} {Δ_X : Tree A} {X : A →₀ ℕ}
    {Δ_Y : Tree B} {Y : B →₀ ℕ} (hX : IsTreeOver Δ_X X) (hY : IsTreeOver Δ_Y Y) :
    IsTreeOver (treeProd Δ_X Δ_Y) (multisetProd X Y) := by
  induction Δ_Y using Tree.inductionOn generalizing Y with
  | single Y₀ =>
    rcases (isTreeOver_single_iff Y₀ Y).mp hY with rfl
    rw [treeProd_single_right]
    exact hX.rightThickening Y₀
  | pair Δ₁ Δ₂ ih₁ ih₂ =>
    rcases isTreeOver_pair_iff.mp hY with ⟨Y₁, Y₂, hY₁Y₂, rfl, h₁, h₂⟩
    rw [treeProd_pair_right, multisetProd_add_right]
    exact IsTreeOver.pair (hY₁Y₂.multisetProd_right X) (ih₁ h₁) (ih₂ h₂)

/-! ## Definition 5: Leaf depth $\mathrm{Depth}(X, \Delta_Y)$ -/

private noncomputable def PreTree.leafDepth {A : Type*} (X : A →₀ ℕ) : PreTree A → ℕ := by
  classical
  exact fun t =>
    match t with
    | .leaf _ => 0
    | .branch l r =>
      if X ∈ l.leaves ∧ X ∉ r.leaves then l.leafDepth X + 1
      else if X ∈ r.leaves ∧ X ∉ l.leaves then r.leafDepth X + 1
      else if X ∈ l.leaves ∧ X ∈ r.leaves then min (l.leafDepth X) (r.leafDepth X) + 1
      else 0

private lemma PreTree.Equiv.leafDepth_eq {A : Type*} (X : A →₀ ℕ) {t₁ t₂ : PreTree A}
    (h : PreTree.Equiv t₁ t₂) : t₁.leafDepth X = t₂.leafDepth X := by
  classical
  induction h with
  | leaf _ => rfl
  | branch_same hl hr ihl ihr =>
    simp only [PreTree.leafDepth, PreTree.Equiv.leaves_eq hl, PreTree.Equiv.leaves_eq hr, ihl, ihr]
  | @branch_swap l₁ r₁ l₂ r₂ hl hr ihl ihr =>
    simp only [PreTree.leafDepth, PreTree.Equiv.leaves_eq hl, PreTree.Equiv.leaves_eq hr, ihl, ihr]
    by_cases hL : X ∈ l₂.leaves <;> by_cases hR : X ∈ r₂.leaves
    · simp [hL, hR, Nat.min_comm]
    · simp [hL, hR]
    · simp [hL, hR]
    · simp [hL, hR]

/-- Definition 5: The depth $\mathrm{Depth}(X, \Delta_Y) \in \mathbb{N}$ of a leaf $X$ in a
tree $\Delta_Y$:
(1) $X$ has depth $0$ in $\mathrm{Tree}(X)$.
(2) If $X$ has depth $k$ in $\Delta_Y$ then $X$ has depth $k + 1$ in
$\mathrm{Tree}(Y + Z, \Delta_Y, \Delta_Z)$.
Source: `entropy.tex`, lines 358–368 (Definition 5). -/
noncomputable def leafDepth {A : Type*} (X : A →₀ ℕ) (Δ : Tree A) : ℕ :=
  Quotient.lift (PreTree.leafDepth X) (fun _ _ h => PreTree.Equiv.leafDepth_eq X h) Δ

@[simp]
theorem leafDepth_single {A : Type*} (X Y : A →₀ ℕ) :
    leafDepth X (Tree.single Y) = 0 := by rfl

theorem leafDepth_pair_of_not_right {A : Type*} {X : A →₀ ℕ} {Δ₁ Δ₂ : Tree A}
    (h₁ : IsLeaf X Δ₁) (h₂ : ¬IsLeaf X Δ₂) :
    leafDepth X (Tree.pair Δ₁ Δ₂) = leafDepth X Δ₁ + 1 := by
  classical
  revert h₁ h₂
  refine Quotient.inductionOn₂ Δ₁ Δ₂ (fun t₁ t₂ h₁ h₂ => ?_)
  change X ∈ t₁.leaves at h₁
  change X ∉ t₂.leaves at h₂
  change PreTree.leafDepth X (.branch t₁ t₂) = PreTree.leafDepth X t₁ + 1
  simp [PreTree.leafDepth, h₁, h₂]

theorem leafDepth_pair_of_not_left {A : Type*} {X : A →₀ ℕ} {Δ₁ Δ₂ : Tree A}
    (h₁ : ¬IsLeaf X Δ₁) (h₂ : IsLeaf X Δ₂) :
    leafDepth X (Tree.pair Δ₁ Δ₂) = leafDepth X Δ₂ + 1 := by
  rw [Tree.pair_comm]
  exact leafDepth_pair_of_not_right h₂ h₁

theorem leafDepth_pair_left {A : Type*} {X : A →₀ ℕ} {Δ₁ Δ₂ : Tree A}
    (hdisj : AreDisjoint Δ₁.root Δ₂.root) (hX : X ≠ 0) (h₁ : IsLeaf X Δ₁) :
    leafDepth X (Tree.pair Δ₁ Δ₂) = leafDepth X Δ₁ + 1 :=
  leafDepth_pair_of_not_right h₁ (fun h₂ => hX (eq_zero_of_isLeaf_both hdisj h₁ h₂))

theorem leafDepth_pair_right {A : Type*} {X : A →₀ ℕ} {Δ₁ Δ₂ : Tree A}
    (hdisj : AreDisjoint Δ₁.root Δ₂.root) (hX : X ≠ 0) (h₂ : IsLeaf X Δ₂) :
    leafDepth X (Tree.pair Δ₁ Δ₂) = leafDepth X Δ₂ + 1 :=
  leafDepth_pair_of_not_left (fun h₁ => hX (eq_zero_of_isLeaf_both hdisj h₁ h₂)) h₂

end Papers.arxiv_2107_11208
