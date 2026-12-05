module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João N. Esteves, "A Quantization of the
   Loday-Ronco Hopf Algebra", arXiv:2109.09680 (v2), https://arxiv.org/abs/2109.09680, DOI:
   https://doi.org/10.1007/s10468-024-10253-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarBinaryTree.OverUnder
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

/-!
# Combinatorics of Planar Binary Loop Graphs

This module develops the combinatorial representation and algebra-ready `@[simp]` API for planar
binary trees with contracted leaf loops (`LoopGraph := BinaryTree Bool`) used throughout Sections
3.2, 4, 4.1, and 5 of João N. Esteves, *A Quantization of the Loday-Ronco Hopf Algebra*
(`arXiv:2109.09680v2`), proved under standard Lean axioms on canonical `Mathlib` and `PaperLib`
binary-tree carriers.

An internal vertex of `BinaryTree Bool` labeled `false` represents plain grafting $l \vee r$
(`graftPlain`), whereas an internal vertex labeled `true` represents bridge grafting
$l \overset{\frown}{\vee} r$ (`graftBridge`), contracting the rightmost leaf of $l$ with the
leftmost leaf of $r$. Under the canonical bijection between the $n$ internal vertices of a planar
binary tree (ordered by in-order traversal) and the $n$ adjacent leaf clefts $(\ell_i, \ell_{i+1})$
for $0 \le i < n$, a loop graph $g$ is uniquely determined (`colorTree`, `loopGraph_ext_iff`) by
its underlying planar binary tree `underlyingTree g : BinaryTree Unit` together with its boolean
in-order loop word `inOrderLoops g : List Bool`.

## Main declarations

- **Grafting constructors and structural recursion**:
  `LoopGraph`, `graftPlain`, `graftBridge`, `loopGraphRecOn`, plus injectivity, disjointness, and
  node/leaf count lemmas.
- **Underlying tree, classical embedding, in-order word, genus, total order, and coloring**:
  `underlyingTree`, `embedTree`, `inOrderLoops`, `loopGenus`, `totalOrder`, `colorTree`,
  `colorTree_underlyingTree_inOrderLoops`, `loopGraph_ext_iff`.
- **Regular vs. irregular loop graphs and genus bounds**:
  `IsRegularWord`, `isRegularWord_iff_adj`, `isRegularWord_append`,
  `count_true_le_of_isRegularWord`, `hasLeftLoop`, `hasRightLoop`, `IsRegularGraph`,
  `loopGenus_le_of_isRegularGraph`.
- **Finite graded sets $(Y^n)^g$ and regular subsets**:
  `boolWordsOfLength`, `loopGraphsOfOrder`, `loopGraphsOfOrderGenus`,
  `regularLoopGraphsOfOrderGenus`, `regularLoopGraphsOfOrder`, together with general Catalan
  factorization formulas and concrete order-$3$ cardinalities ($5$, $15$, $5$, and $25$).
- **Named example loop graphs**:
  `elementaryTree`, `oneLoop`, `treeOneTwo`, `treeTwoOne`, `oneTwoLoopOne`, `oneTwoLoopTwo`,
  `oneTwoLoopOneIrreg`, `twoOneLoopOne`, `twoOneLoopTwo`, `twoOneLoopOneIrreg`,
  `threeOneLoopOne`, `threeOneLoopTwo`, `threeTwoLoopOne`, `threeTwoLoopTwo`, `threeTwoLoopThree`,
  `fourTwoLoopOne`, `fourTwoLoopThree`, `fourTwoLoopFour`, `twoThreeOneTwoLoopIrreg`,
  `threeOneTwoTwoLoopIrreg`, `threeTwoOneTwoLoopIrreg`.
- **Leaf-pair contraction ${}_i\leftrightarrow_{i+1}$ and loop counter $g_i$**:
  `loopsBefore`, `contractLeaves`, `contractLeaves_eq_some_iff`, `contractLeaves_bind_self`,
  `contractLeaves_bind_comm`, `loopsBefore_of_contractLeaves_lt`,
  `loopsBefore_of_contractLeaves_gt`, `not_isRegularGraph_of_contractLeaves`.

## Source correspondence

* `Loday-Ronco-quantum-revised-arxiv.tex`, TikZ macros (lines 43–155):
  named loop graphs of orders $1$, $2$, $3$, and $4$, both regular and irregular.
* Section 3.2 (Genus higher than 0, Definition 2, lines 363–378):
  leaf-pair contraction ${}_i\leftrightarrow_{i+1}$ (`contractLeaves`), graded sets $(Y^n)^g$
  (`loopGraphsOfOrderGenus`), and total order $\|t^g\| = n + g$ (`totalOrder`).
* Section 4 (lines 390–482):
  plain vs. bridge grafting (`graftPlain`, `graftBridge`), irregular graphs with two loops sharing
  a leaf (`IsRegularGraph`), and maximum regular genus $\lfloor(n+1)/2\rfloor$
  (`loopGenus_le_of_isRegularGraph`).
* Section 4.1 (Figure 4.1, lines 762–795):
  regular loop graphs (`regularLoopGraphsOfOrderGenus`, `regularLoopGraphsOfOrder`) and explicit
  order-$3$ counts ($5$ of genus $0$, $15$ of genus $1$, $5$ of genus $2$, $25$ in total).
* Section 5 (Lemma 2, lines 847–872):
  loop count $g_i$ before leaf $i$ (`loopsBefore`), self-annihilation, commutation, and loop-count
  shift relations for ${}_i\leftrightarrow_{i+1}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_09680

open BinaryTree

/-! ### 1. Grafting constructors and structural recursion on `BinaryTree Bool` -/

/-- A planar binary loop graph is a `BinaryTree Bool`, where internal label `false` denotes plain
grafting $l \vee r$ and internal label `true` denotes bridge grafting $l \overset{\frown}{\vee} r$
contracting the rightmost leaf of $l$ with the leftmost leaf of $r$. -/
abbrev LoopGraph : Type := BinaryTree Bool

/-- Plain grafting $l \vee r$ of two loop graphs without contracting adjacent leaves. -/
def graftPlain (l r : BinaryTree Bool) : BinaryTree Bool := .node false l r

/-- Bridge grafting $l \overset{\frown}{\vee} r$ of two loop graphs, contracting the rightmost
leaf of $l$ with the leftmost leaf of $r$ to form a loop. -/
def graftBridge (l r : BinaryTree Bool) : BinaryTree Bool := .node true l r

theorem graftPlain_def : graftPlain = BinaryTree.node false := by rfl
theorem graftBridge_def : graftBridge = BinaryTree.node true := by rfl
theorem graftPlain_eq (l r : BinaryTree Bool) : graftPlain l r = .node false l r := by rfl
theorem graftBridge_eq (l r : BinaryTree Bool) : graftBridge l r = .node true l r := by rfl
theorem node_false_eq_graftPlain (l r : BinaryTree Bool) : .node false l r = graftPlain l r := by
  rfl
theorem node_true_eq_graftBridge (l r : BinaryTree Bool) : .node true l r = graftBridge l r := by
  rfl

@[simp, grind =]
theorem graftPlain_inj {l₁ r₁ l₂ r₂ : BinaryTree Bool} :
    graftPlain l₁ r₁ = graftPlain l₂ r₂ ↔ l₁ = l₂ ∧ r₁ = r₂ := by simp [graftPlain_eq]

@[simp, grind =]
theorem graftBridge_inj {l₁ r₁ l₂ r₂ : BinaryTree Bool} :
    graftBridge l₁ r₁ = graftBridge l₂ r₂ ↔ l₁ = l₂ ∧ r₁ = r₂ := by simp [graftBridge_eq]

/-- `graftPlain` is injective in its left subtree for any fixed right subtree. -/
theorem graftPlain_left_injective (r : BinaryTree Bool) :
    Function.Injective fun l ↦ graftPlain l r :=
  fun _ _ h ↦ (graftPlain_inj.mp h).1

/-- `graftPlain` is injective in its right subtree for any fixed left subtree. -/
theorem graftPlain_right_injective (l : BinaryTree Bool) :
    Function.Injective (graftPlain l) :=
  fun _ _ h ↦ (graftPlain_inj.mp h).2

/-- `graftBridge` is injective in its left subtree for any fixed right subtree. -/
theorem graftBridge_left_injective (r : BinaryTree Bool) :
    Function.Injective fun l ↦ graftBridge l r :=
  fun _ _ h ↦ (graftBridge_inj.mp h).1

/-- `graftBridge` is injective in its right subtree for any fixed left subtree. -/
theorem graftBridge_right_injective (l : BinaryTree Bool) :
    Function.Injective (graftBridge l) :=
  fun _ _ h ↦ (graftBridge_inj.mp h).2

@[simp] theorem graftPlain_ne_graftBridge (l₁ r₁ l₂ r₂ : BinaryTree Bool) :
    graftPlain l₁ r₁ ≠ graftBridge l₂ r₂ := by simp [graftPlain_eq, graftBridge_eq]
@[simp] theorem graftBridge_ne_graftPlain (l₁ r₁ l₂ r₂ : BinaryTree Bool) :
    graftBridge l₁ r₁ ≠ graftPlain l₂ r₂ := by simp [graftPlain_eq, graftBridge_eq]
@[simp] theorem graftPlain_ne_nil (l r : BinaryTree Bool) : graftPlain l r ≠ .nil := by
  simp [graftPlain_eq]
@[simp] theorem nil_ne_graftPlain (l r : BinaryTree Bool) : .nil ≠ graftPlain l r := by
  simp [graftPlain_eq]
@[simp] theorem graftBridge_ne_nil (l r : BinaryTree Bool) : graftBridge l r ≠ .nil := by
  simp [graftBridge_eq]
@[simp] theorem nil_ne_graftBridge (l r : BinaryTree Bool) : .nil ≠ graftBridge l r := by
  simp [graftBridge_eq]

@[simp, grind =] theorem numNodes_graftPlain (l r : BinaryTree Bool) :
    (graftPlain l r).numNodes = l.numNodes + r.numNodes + 1 := by rfl
@[simp, grind =] theorem numNodes_graftBridge (l r : BinaryTree Bool) :
    (graftBridge l r).numNodes = l.numNodes + r.numNodes + 1 := by rfl
@[simp, grind =] theorem numLeaves_graftPlain (l r : BinaryTree Bool) :
    (graftPlain l r).numLeaves = l.numLeaves + r.numLeaves := by rfl
@[simp, grind =] theorem numLeaves_graftBridge (l r : BinaryTree Bool) :
    (graftBridge l r).numLeaves = l.numLeaves + r.numLeaves := by rfl

theorem left_graftPlain (l r : BinaryTree Bool) : (graftPlain l r).left = l := by rfl
theorem right_graftPlain (l r : BinaryTree Bool) : (graftPlain l r).right = r := by rfl
theorem left_graftBridge (l r : BinaryTree Bool) : (graftBridge l r).left = l := by rfl
theorem right_graftBridge (l r : BinaryTree Bool) : (graftBridge l r).right = r := by rfl

theorem loopGraph_numNodes_eq_zero_iff {g : BinaryTree Bool} :
    g.numNodes = 0 ↔ g = .nil := by cases g <;> simp

/-- Structural recursion principle on `BinaryTree Bool` splitting into `.nil`, `graftPlain l r`,
and `graftBridge l r`. -/
@[elab_as_elim]
def loopGraphRecOn {motive : BinaryTree Bool → Sort*} (g : BinaryTree Bool)
    (nil : motive .nil)
    (plain : ∀ l r, motive l → motive r → motive (graftPlain l r))
    (bridge : ∀ l r, motive l → motive r → motive (graftBridge l r)) : motive g :=
  g.recOn nil fun b l r ihl ihr ↦
    Bool.recOn b (plain l r ihl ihr) (bridge l r ihl ihr)

@[simp] theorem loopGraphRecOn_nil {motive : BinaryTree Bool → Sort*} (nil : motive .nil)
    (plain : ∀ l r, motive l → motive r → motive (graftPlain l r))
    (bridge : ∀ l r, motive l → motive r → motive (graftBridge l r)) :
    loopGraphRecOn .nil nil plain bridge = nil := by rfl

@[simp] theorem loopGraphRecOn_graftPlain {motive : BinaryTree Bool → Sort*}
    (l r : BinaryTree Bool) (nil : motive .nil)
    (plain : ∀ l r, motive l → motive r → motive (graftPlain l r))
    (bridge : ∀ l r, motive l → motive r → motive (graftBridge l r)) :
    loopGraphRecOn (graftPlain l r) nil plain bridge =
      plain l r (loopGraphRecOn l nil plain bridge) (loopGraphRecOn r nil plain bridge) := by rfl

@[simp] theorem loopGraphRecOn_graftBridge {motive : BinaryTree Bool → Sort*}
    (l r : BinaryTree Bool) (nil : motive .nil)
    (plain : ∀ l r, motive l → motive r → motive (graftPlain l r))
    (bridge : ∀ l r, motive l → motive r → motive (graftBridge l r)) :
    loopGraphRecOn (graftBridge l r) nil plain bridge =
      bridge l r (loopGraphRecOn l nil plain bridge) (loopGraphRecOn r nil plain bridge) := by rfl

/-! ### 2. Underlying tree, classical embedding, in-order word, genus, total order, and coloring -/

/-- The underlying planar binary tree of a loop graph, obtained by forgetting loop labels. -/
def underlyingTree (g : BinaryTree Bool) : BinaryTree Unit := g.map fun _ ↦ ()

theorem underlyingTree_def : underlyingTree = BinaryTree.map (fun _ ↦ ()) := by rfl
@[simp, grind =] theorem underlyingTree_nil : underlyingTree .nil = .nil := by rfl
@[simp, grind =] theorem underlyingTree_node (b : Bool) (l r : BinaryTree Bool) :
    underlyingTree (.node b l r) = underlyingTree l △ underlyingTree r := by rfl
@[simp, grind =] theorem underlyingTree_graftPlain (l r : BinaryTree Bool) :
    underlyingTree (graftPlain l r) = underlyingTree l △ underlyingTree r := by rfl
@[simp, grind =] theorem underlyingTree_graftBridge (l r : BinaryTree Bool) :
    underlyingTree (graftBridge l r) = underlyingTree l △ underlyingTree r := by rfl
@[simp, grind =] theorem numNodes_underlyingTree (g : BinaryTree Bool) :
    (underlyingTree g).numNodes = g.numNodes := by induction g <;> simp [*]
@[simp] theorem underlyingTree_eq_nil_iff {g : BinaryTree Bool} :
    underlyingTree g = .nil ↔ g = .nil := by cases g <;> simp

/-- Classical genus-$0$ embedding of a planar binary tree as a loop-free `BinaryTree Bool`. -/
def embedTree (t : BinaryTree Unit) : BinaryTree Bool := t.map fun _ ↦ false

theorem embedTree_def : embedTree = BinaryTree.map (fun _ ↦ false) := by rfl
@[simp, grind =] theorem embedTree_nil : embedTree .nil = .nil := by rfl
@[simp, grind =] theorem embedTree_node (l r : BinaryTree Unit) :
    embedTree (l △ r) = graftPlain (embedTree l) (embedTree r) := by rfl
@[simp, grind =] theorem underlyingTree_embedTree (t : BinaryTree Unit) :
    underlyingTree (embedTree t) = t := by induction t using BinaryTree.unitRecOn <;> simp [*]

/-- The genus-$0$ tree embedding `embedTree` is injective. -/
theorem embedTree_injective : Function.Injective embedTree :=
  Function.LeftInverse.injective underlyingTree_embedTree

@[simp] theorem embedTree_inj {t₁ t₂ : BinaryTree Unit} :
    embedTree t₁ = embedTree t₂ ↔ t₁ = t₂ := embedTree_injective.eq_iff
@[simp, grind =] theorem numNodes_embedTree (t : BinaryTree Unit) :
    (embedTree t).numNodes = t.numNodes := by
  rw [← numNodes_underlyingTree, underlyingTree_embedTree]
@[simp] theorem embedTree_eq_nil_iff {t : BinaryTree Unit} :
    embedTree t = .nil ↔ t = .nil := by cases t <;> simp [embedTree_def, BinaryTree.map]

/-- The boolean word of internal loop labels read in left-to-right in-order traversal, indexing
whether each consecutive leaf cleft $(\ell_i, \ell_{i+1})$ is contracted into a loop. -/
def inOrderLoops : BinaryTree Bool → List Bool
  | .nil => []
  | .node b l r => inOrderLoops l ++ [b] ++ inOrderLoops r

@[simp, grind =] theorem inOrderLoops_nil : inOrderLoops .nil = [] := by rfl
@[simp, grind =] theorem inOrderLoops_node (b : Bool) (l r : BinaryTree Bool) :
    inOrderLoops (.node b l r) = inOrderLoops l ++ [b] ++ inOrderLoops r := by rfl
@[simp, grind =] theorem inOrderLoops_graftPlain (l r : BinaryTree Bool) :
    inOrderLoops (graftPlain l r) = inOrderLoops l ++ [false] ++ inOrderLoops r := by rfl
@[simp, grind =] theorem inOrderLoops_graftBridge (l r : BinaryTree Bool) :
    inOrderLoops (graftBridge l r) = inOrderLoops l ++ [true] ++ inOrderLoops r := by rfl

@[simp, grind =] theorem length_inOrderLoops (g : BinaryTree Bool) :
    (inOrderLoops g).length = g.numNodes := by
  induction g with
  | nil => rfl
  | node b l r ihl ihr => simp [ihl, ihr, Nat.add_assoc]

@[simp] theorem inOrderLoops_eq_nil_iff {g : BinaryTree Bool} :
    inOrderLoops g = [] ↔ g = .nil := by
  rw [← List.length_eq_zero_iff, length_inOrderLoops, loopGraph_numNodes_eq_zero_iff]

@[simp, grind =] theorem inOrderLoops_embedTree (t : BinaryTree Unit) :
    inOrderLoops (embedTree t) = List.replicate t.numNodes false := by
  induction t using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r ihl ihr =>
    rw [embedTree_node, inOrderLoops_graftPlain, ihl, ihr, BinaryTree.numNodes]
    have h1 : [false] = List.replicate 1 false := rfl
    rw [h1, List.replicate_append_replicate, List.replicate_append_replicate]
    exact congrArg (List.replicate · false) (by omega)

/-- The loop genus (number of contracted leaf loops) of a loop graph. -/
def loopGenus (g : BinaryTree Bool) : ℕ := (inOrderLoops g).count true

theorem loopGenus_def (g : BinaryTree Bool) : loopGenus g = (inOrderLoops g).count true := by rfl
@[simp, grind =] theorem loopGenus_nil : loopGenus .nil = 0 := by rfl
@[simp, grind =] theorem loopGenus_graftPlain (l r : BinaryTree Bool) :
    loopGenus (graftPlain l r) = loopGenus l + loopGenus r := by simp [loopGenus_def]
@[simp, grind =] theorem loopGenus_graftBridge (l r : BinaryTree Bool) :
    loopGenus (graftBridge l r) = loopGenus l + loopGenus r + 1 := by simp [loopGenus_def]; omega
@[simp, grind =] theorem loopGenus_embedTree (t : BinaryTree Unit) :
    loopGenus (embedTree t) = 0 := by simp [loopGenus_def, List.count_replicate]

/-- The loop genus of a loop graph never exceeds its number of internal vertices. -/
theorem loopGenus_le_numNodes (g : BinaryTree Bool) : loopGenus g ≤ g.numNodes := by
  rw [loopGenus_def, ← length_inOrderLoops]; exact List.count_le_length

@[simp] theorem eq_embedTree_underlyingTree_iff_loopGenus_eq_zero {g : BinaryTree Bool} :
    embedTree (underlyingTree g) = g ↔ loopGenus g = 0 := by
  induction g using loopGraphRecOn <;> simp [*]

theorem loopGenus_eq_zero_iff {g : BinaryTree Bool} :
    loopGenus g = 0 ↔ embedTree (underlyingTree g) = g :=
  eq_embedTree_underlyingTree_iff_loopGenus_eq_zero.symm

/-- Total order $\|t^g\| = n + g$ of a loop graph, summing the number of internal vertices and
the loop genus. -/
def totalOrder (g : BinaryTree Bool) : ℕ := g.numNodes + loopGenus g

theorem totalOrder_def (g : BinaryTree Bool) : totalOrder g = g.numNodes + loopGenus g := by rfl
@[simp, grind =] theorem totalOrder_nil : totalOrder .nil = 0 := by rfl
@[simp, grind =] theorem totalOrder_graftPlain (l r : BinaryTree Bool) :
    totalOrder (graftPlain l r) = totalOrder l + totalOrder r + 1 := by
  simp [totalOrder_def]; omega
@[simp, grind =] theorem totalOrder_graftBridge (l r : BinaryTree Bool) :
    totalOrder (graftBridge l r) = totalOrder l + totalOrder r + 2 := by
  simp [totalOrder_def]; omega
@[simp, grind =] theorem totalOrder_embedTree (t : BinaryTree Unit) :
    totalOrder (embedTree t) = t.numNodes := by simp [totalOrder_def]
@[simp] theorem totalOrder_eq_zero_iff {g : BinaryTree Bool} :
    totalOrder g = 0 ↔ g = .nil := by
  simp +contextual [totalOrder_def, loopGraph_numNodes_eq_zero_iff]

/-- Reconstructs a loop graph from an underlying planar binary tree `t` and a boolean word `w` of
in-order internal vertex labels (defaulting to `false` if `w` is shorter than `t.numNodes`). -/
def colorTree : BinaryTree Unit → List Bool → BinaryTree Bool
  | .nil, _ => .nil
  | .node () l r, w =>
      .node ((w.drop l.numNodes).headD false)
        (colorTree l (w.take l.numNodes))
        (colorTree r (w.drop (l.numNodes + 1)))

@[simp, grind =]
theorem colorTree_nil (w : List Bool) : colorTree .nil w = .nil := by rfl

theorem colorTree_node (l r : BinaryTree Unit) (w : List Bool) :
    colorTree (l △ r) w =
      .node ((w.drop l.numNodes).headD false)
        (colorTree l (w.take l.numNodes))
        (colorTree r (w.drop (l.numNodes + 1))) := by rfl

@[simp, grind =]
theorem underlyingTree_colorTree (t : BinaryTree Unit) (w : List Bool) :
    underlyingTree (colorTree t w) = t := by
  induction t using BinaryTree.unitRecOn generalizing w with
  | base => rfl
  | ind l r ihl ihr => simp [colorTree_node, ihl, ihr]

@[simp, grind =]
theorem numNodes_colorTree (t : BinaryTree Unit) (w : List Bool) :
    (colorTree t w).numNodes = t.numNodes := by
  rw [← numNodes_underlyingTree, underlyingTree_colorTree]

private lemma list_split_at {w : List Bool} {m k : ℕ} (hw : w.length = m + k + 1) :
    w.take m ++ [(w.drop m).headD false] ++ w.drop (m + 1) = w := by
  have hdrop_len : (w.drop m).length = k + 1 := by simp [hw]; omega
  match hdrop : w.drop m with
  | [] => simp [hdrop] at hdrop_len
  | b :: rest =>
    have hrest : w.drop (m + 1) = rest := by rw [← List.drop_drop, hdrop]; rfl
    calc
      w.take m ++ [(b :: rest).headD false] ++ w.drop (m + 1)
          = w.take m ++ (b :: rest) := by simp [hrest]
      _ = w.take m ++ w.drop m := by rw [hdrop]
      _ = w := List.take_append_drop m w

/-- Coloring a planar binary tree `t` by a boolean word `w` of length `t.numNodes` produces a loop
graph whose in-order loop word is `w`. -/
theorem inOrderLoops_colorTree {t : BinaryTree Unit} {w : List Bool}
    (hw : w.length = t.numNodes) :
    inOrderLoops (colorTree t w) = w := by
  induction t using BinaryTree.unitRecOn generalizing w with
  | base =>
    cases w with
    | nil => rfl
    | cons _ _ => simp at hw
  | ind l r ihl ihr =>
    have htake : (w.take l.numNodes).length = l.numNodes := by simp [hw]; omega
    have hdrop : (w.drop (l.numNodes + 1)).length = r.numNodes := by simp [hw]
    rw [colorTree_node, inOrderLoops_node, ihl htake, ihr hdrop]
    exact list_split_at hw

/-- Coloring a planar binary tree `t` by a boolean word `w` of length `t.numNodes` yields genus
`w.count true`. -/
theorem loopGenus_colorTree {t : BinaryTree Unit} {w : List Bool}
    (hw : w.length = t.numNodes) :
    loopGenus (colorTree t w) = w.count true := by
  rw [loopGenus_def, inOrderLoops_colorTree hw]

/-- Every loop graph is uniquely reconstructed by coloring its underlying planar binary tree with
its in-order loop word. -/
@[simp, grind =]
theorem colorTree_underlyingTree_inOrderLoops (g : BinaryTree Bool) :
    colorTree (underlyingTree g) (inOrderLoops g) = g := by
  induction g with
  | nil => rfl
  | node b l r ihl ihr =>
    have hlen : (underlyingTree l).numNodes = (inOrderLoops l).length := by
      rw [numNodes_underlyingTree, length_inOrderLoops]
    have hw : inOrderLoops (.node b l r) = inOrderLoops l ++ (b :: inOrderLoops r) := by simp
    rw [underlyingTree_node, colorTree_node, hlen, hw, List.take_left, List.drop_left]
    have hdrop1 : (inOrderLoops l ++ (b :: inOrderLoops r)).drop ((inOrderLoops l).length + 1) =
        inOrderLoops r := by
      rw [← List.drop_drop, List.drop_left]
      rfl
    rw [hdrop1, ihl, ihr]
    rfl

/-- Two loop graphs are equal if and only if they have the same underlying planar binary tree and
the same in-order loop word. -/
theorem loopGraph_ext_iff {g₁ g₂ : BinaryTree Bool} :
    g₁ = g₂ ↔ underlyingTree g₁ = underlyingTree g₂ ∧ inOrderLoops g₁ = inOrderLoops g₂ := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨ht, hw⟩
    rw [← colorTree_underlyingTree_inOrderLoops g₁, ← colorTree_underlyingTree_inOrderLoops g₂,
      ht, hw]

@[simp]
theorem colorTree_replicate_false (t : BinaryTree Unit) :
    colorTree t (List.replicate t.numNodes false) = embedTree t := by
  rw [loopGraph_ext_iff]
  simp [inOrderLoops_colorTree (List.length_replicate ..)]

/-! ### 3. Regular vs. irregular loop graphs and genus bounds -/

/-- A boolean word is regular if it contains no two consecutive `true` entries. -/
def IsRegularWord : List Bool → Prop
  | [] => True
  | [_] => True
  | b₁ :: b₂ :: w => ¬(b₁ = true ∧ b₂ = true) ∧ IsRegularWord (b₂ :: w)

@[simp]
theorem isRegularWord_nil : IsRegularWord [] := by trivial

@[simp]
theorem isRegularWord_singleton (b : Bool) : IsRegularWord [b] := by trivial

@[simp, grind =]
theorem isRegularWord_cons_cons (b₁ b₂ : Bool) (w : List Bool) :
    IsRegularWord (b₁ :: b₂ :: w) ↔ ¬(b₁ = true ∧ b₂ = true) ∧ IsRegularWord (b₂ :: w) := by rfl

/-- Computable decidability of `IsRegularWord`. -/
instance instDecidablePredIsRegularWord : DecidablePred IsRegularWord
  | [] => isTrue isRegularWord_nil
  | [b] => isTrue (isRegularWord_singleton b)
  | b₁ :: b₂ :: w =>
      let _ := instDecidablePredIsRegularWord (b₂ :: w)
      decidable_of_iff (¬(b₁ = true ∧ b₂ = true) ∧ IsRegularWord (b₂ :: w))
        (isRegularWord_cons_cons b₁ b₂ w).symm

theorem isRegularWord_cons {b : Bool} {w : List Bool} :
    IsRegularWord (b :: w) ↔ ¬(b = true ∧ w.head? = some true) ∧ IsRegularWord w := by
  cases w <;> simp

@[simp]
theorem isRegularWord_replicate_false (n : ℕ) :
    IsRegularWord (List.replicate n false) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, isRegularWord_cons]
    exact ⟨by simp, ih⟩

/-- Characterization of `IsRegularWord` by absence of adjacent `true` entries at consecutive
indices. -/
theorem isRegularWord_iff_adj {w : List Bool} :
    IsRegularWord w ↔ ∀ (i : ℕ) (hi : i + 1 < w.length), ¬(w[i] = true ∧ w[i + 1] = true) := by
  induction w with
  | nil => simp
  | cons b₁ w₁ ih =>
    cases w₁ with
    | nil => simp
    | cons b₂ rest =>
      rw [isRegularWord_cons_cons, ih]
      constructor
      · rintro ⟨h0, hrest⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ j =>
          have hj : j + 1 < (b₂ :: rest).length := by simpa using hi
          simpa using hrest j hj
      · intro h
        refine ⟨by simpa using h 0 (by simp), fun j hj ↦ ?_⟩
        have hj' : (j + 1) + 1 < (b₁ :: b₂ :: rest).length := by simpa using hj
        simpa using h (j + 1) hj'

/-- Concatenation characterization of `IsRegularWord`: `w₁ ++ w₂` is regular if and only if `w₁`
and `w₂` are regular and `w₁` does not end with `true` while `w₂` begins with `true`. -/
theorem isRegularWord_append (w₁ w₂ : List Bool) :
    IsRegularWord (w₁ ++ w₂) ↔
      IsRegularWord w₁ ∧ IsRegularWord w₂ ∧
        ¬(w₁.getLast? = some true ∧ w₂.head? = some true) := by
  induction w₁ with
  | nil => simp
  | cons b₁ rest ih =>
    cases rest with
    | nil =>
      simp [isRegularWord_cons]
      tauto
    | cons b₂ tail =>
      have hlast : (b₁ :: b₂ :: tail).getLast? = (b₂ :: tail).getLast? := rfl
      rw [List.cons_append, List.cons_append, isRegularWord_cons_cons, ← List.cons_append, ih,
        isRegularWord_cons_cons, hlast]
      tauto

private lemma two_mul_count_true_le :
    ∀ {w : List Bool}, IsRegularWord w → 2 * w.count true ≤ w.length + 1
  | [], _ => by simp
  | [false], _ => by simp
  | [true], _ => by simp
  | false :: b₂ :: rest, hw => by
      have ih := two_mul_count_true_le hw.2
      simp only [List.count_cons_of_ne (by decide : false ≠ true), List.length_cons] at ih ⊢
      omega
  | true :: false :: rest, hw => by
      have hrest : IsRegularWord rest := by
        rcases rest with _ | ⟨b₃, tail⟩
        · trivial
        · exact hw.2.2
      have ih := two_mul_count_true_le hrest
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
        List.length_cons]
      omega
  | true :: true :: _, hw => absurd ⟨rfl, rfl⟩ hw.1

/-- Any regular boolean word `w` contains at most `(w.length + 1) / 2` occurrences of `true`. -/
theorem count_true_le_of_isRegularWord {w : List Bool} (hw : IsRegularWord w) :
    w.count true ≤ (w.length + 1) / 2 := by
  have h := two_mul_count_true_le hw
  omega

/-- Whether the leftmost leaf cleft $(\ell_0, \ell_1)$ of `g` is contracted into a loop. -/
def hasLeftLoop (g : BinaryTree Bool) : Bool := (inOrderLoops g).head? == some true

/-- Whether the rightmost leaf cleft $(\ell_{n-1}, \ell_n)$ of `g` is contracted into a loop. -/
def hasRightLoop (g : BinaryTree Bool) : Bool := (inOrderLoops g).getLast? == some true

theorem hasLeftLoop_def (g : BinaryTree Bool) :
    hasLeftLoop g = ((inOrderLoops g).head? == some true) := by rfl

theorem hasRightLoop_def (g : BinaryTree Bool) :
    hasRightLoop g = ((inOrderLoops g).getLast? == some true) := by rfl

theorem hasLeftLoop_eq_true_iff {g : BinaryTree Bool} :
    hasLeftLoop g = true ↔ (inOrderLoops g).head? = some true := by simp [hasLeftLoop_def]

theorem hasLeftLoop_eq_false_iff {g : BinaryTree Bool} :
    hasLeftLoop g = false ↔ (inOrderLoops g).head? ≠ some true := by simp [hasLeftLoop_def]

theorem hasRightLoop_eq_true_iff {g : BinaryTree Bool} :
    hasRightLoop g = true ↔ (inOrderLoops g).getLast? = some true := by simp [hasRightLoop_def]

theorem hasRightLoop_eq_false_iff {g : BinaryTree Bool} :
    hasRightLoop g = false ↔ (inOrderLoops g).getLast? ≠ some true := by simp [hasRightLoop_def]

@[simp, grind =]
theorem hasLeftLoop_nil : hasLeftLoop .nil = false := by rfl

@[simp, grind =]
theorem hasLeftLoop_graftPlain (l r : BinaryTree Bool) :
    hasLeftLoop (graftPlain l r) = hasLeftLoop l := by
  cases h : inOrderLoops l <;> simp [hasLeftLoop_def, h]

@[simp, grind =]
theorem hasLeftLoop_graftBridge (l r : BinaryTree Bool) :
    hasLeftLoop (graftBridge l r) = if l = .nil then true else hasLeftLoop l := by
  by_cases hl : l = .nil
  · subst hl; simp [hasLeftLoop_def]
  · have hne : inOrderLoops l ≠ [] := inOrderLoops_eq_nil_iff.not.mpr hl
    cases h : inOrderLoops l with
    | nil => contradiction
    | cons b rest => simp [hasLeftLoop_def, hl, h]

@[simp, grind =]
theorem hasLeftLoop_embedTree (t : BinaryTree Unit) :
    hasLeftLoop (embedTree t) = false := by
  induction t using BinaryTree.unitRecOn <;> simp [*]

@[simp, grind =]
theorem hasRightLoop_nil : hasRightLoop .nil = false := by rfl

@[simp, grind =]
theorem hasRightLoop_graftPlain (l r : BinaryTree Bool) :
    hasRightLoop (graftPlain l r) = hasRightLoop r := by
  cases h : inOrderLoops r <;> simp [hasRightLoop_def, h]

@[simp, grind =]
theorem hasRightLoop_graftBridge (l r : BinaryTree Bool) :
    hasRightLoop (graftBridge l r) = if r = .nil then true else hasRightLoop r := by
  by_cases hr : r = .nil
  · subst hr; simp [hasRightLoop_def]
  · have hne : inOrderLoops r ≠ [] := inOrderLoops_eq_nil_iff.not.mpr hr
    cases h : inOrderLoops r with
    | nil => contradiction
    | cons b rest => simp [hasRightLoop_def, hr, h]

@[simp, grind =]
theorem hasRightLoop_embedTree (t : BinaryTree Unit) :
    hasRightLoop (embedTree t) = false := by
  induction t using BinaryTree.unitRecOn <;> simp [*]

/-- A loop graph is regular if at most one loop is contracted to each leaf, equivalently if its
in-order loop word contains no two adjacent `true` entries. -/
def IsRegularGraph (g : BinaryTree Bool) : Prop := IsRegularWord (inOrderLoops g)

theorem isRegularGraph_def (g : BinaryTree Bool) :
    IsRegularGraph g ↔ IsRegularWord (inOrderLoops g) := by rfl

/-- Computable decidability of `IsRegularGraph`. -/
instance instDecidablePredIsRegularGraph : DecidablePred IsRegularGraph :=
  fun g ↦ decidable_of_iff (IsRegularWord (inOrderLoops g)) (isRegularGraph_def g).symm

@[simp]
theorem isRegularGraph_nil : IsRegularGraph .nil := by trivial

@[simp, grind =]
theorem isRegularGraph_graftPlain (l r : BinaryTree Bool) :
    IsRegularGraph (graftPlain l r) ↔ IsRegularGraph l ∧ IsRegularGraph r := by
  rw [isRegularGraph_def, inOrderLoops_graftPlain, isRegularWord_append, isRegularWord_append]
  simp [isRegularGraph_def]

@[simp, grind =]
theorem isRegularGraph_graftBridge (l r : BinaryTree Bool) :
    IsRegularGraph (graftBridge l r) ↔
      IsRegularGraph l ∧ IsRegularGraph r ∧ hasRightLoop l = false ∧ hasLeftLoop r = false := by
  rw [isRegularGraph_def, inOrderLoops_graftBridge, isRegularWord_append, isRegularWord_append]
  simp [isRegularGraph_def, hasRightLoop_eq_false_iff, hasLeftLoop_eq_false_iff]
  tauto

@[simp]
theorem isRegularGraph_embedTree (t : BinaryTree Unit) :
    IsRegularGraph (embedTree t) := by
  rw [isRegularGraph_def, inOrderLoops_embedTree]
  exact isRegularWord_replicate_false t.numNodes

theorem isRegularGraph_colorTree_iff {t : BinaryTree Unit} {w : List Bool}
    (hw : w.length = t.numNodes) :
    IsRegularGraph (colorTree t w) ↔ IsRegularWord w := by
  rw [isRegularGraph_def, inOrderLoops_colorTree hw]

/-- Every regular loop graph of order $n$ has genus at most $\lfloor(n + 1) / 2\rfloor$ (namely
$n / 2$ for $n$ even and $(n + 1) / 2$ for $n$ odd). -/
theorem loopGenus_le_of_isRegularGraph {g : BinaryTree Bool} (hg : IsRegularGraph g) :
    loopGenus g ≤ (g.numNodes + 1) / 2 := by
  simpa [loopGenus_def, length_inOrderLoops] using count_true_le_of_isRegularWord hg

/-! ### 4. Finite graded sets `(Y^n)^g` and regular subsets -/

/-- The finite set of all $2^n$ boolean words of length `n`. -/
def boolWordsOfLength : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (boolWordsOfLength n).biUnion fun w ↦ {false :: w, true :: w}

@[simp]
theorem boolWordsOfLength_zero : boolWordsOfLength 0 = {[]} := by rfl

theorem boolWordsOfLength_succ (n : ℕ) :
    boolWordsOfLength (n + 1) = (boolWordsOfLength n).biUnion fun w ↦ {false :: w, true :: w} := by
  rfl

@[simp]
theorem mem_boolWordsOfLength_iff {n : ℕ} {w : List Bool} :
    w ∈ boolWordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [boolWordsOfLength]
  | succ n ih =>
    simp only [boolWordsOfLength, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | nil => simp
    | cons b rest => cases b <;> simp [ih]

@[simp]
theorem card_boolWordsOfLength (n : ℕ) :
    (boolWordsOfLength n).card = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [boolWordsOfLength, Finset.card_biUnion]
    · have hcard : ∀ w ∈ boolWordsOfLength n,
          ({false :: w, true :: w} : Finset (List Bool)).card = 2 :=
        fun w _ ↦ Finset.card_pair (by simp)
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, ih]
      simp [Nat.pow_succ]
    · intro w₁ _ w₂ _ hne
      simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl | rfl) (h | h) <;> cases h <;> exact hne rfl

/-- The finite set of all loop graphs with `n` internal vertices (order `n`). -/
def loopGraphsOfOrder (n : ℕ) : Finset (BinaryTree Bool) :=
  (BinaryTree.treesOfNumNodesEq n ×ˢ boolWordsOfLength n).image fun tw ↦ colorTree tw.1 tw.2

theorem loopGraphsOfOrder_def (n : ℕ) :
    loopGraphsOfOrder n =
      (BinaryTree.treesOfNumNodesEq n ×ˢ boolWordsOfLength n).image fun tw ↦ colorTree tw.1 tw.2 :=
  by rfl

@[simp]
theorem mem_loopGraphsOfOrder_iff {n : ℕ} {g : BinaryTree Bool} :
    g ∈ loopGraphsOfOrder n ↔ g.numNodes = n := by
  simp only [loopGraphsOfOrder_def, Finset.mem_image, Finset.mem_product,
    BinaryTree.mem_treesOfNumNodesEq, mem_boolWordsOfLength_iff, Prod.exists]
  constructor
  · rintro ⟨t, w, ⟨ht, _⟩, rfl⟩
    rw [numNodes_colorTree, ht]
  · intro hn
    exact ⟨underlyingTree g, inOrderLoops g,
      ⟨by rw [numNodes_underlyingTree, hn], by rw [length_inOrderLoops, hn]⟩,
      colorTree_underlyingTree_inOrderLoops g⟩

@[simp]
theorem loopGraphsOfOrder_zero : loopGraphsOfOrder 0 = {.nil} := by
  ext g; simp [loopGraph_numNodes_eq_zero_iff]

/-- The number of loop graphs of order `n` is `catalan n * 2 ^ n`. -/
theorem card_loopGraphsOfOrder (n : ℕ) :
    (loopGraphsOfOrder n).card = catalan n * 2 ^ n := by
  rw [← BinaryTree.treesOfNumNodesEq_card_eq_catalan, ← card_boolWordsOfLength,
    ← Finset.card_product]
  refine Finset.card_nbij' (fun g ↦ (underlyingTree g, inOrderLoops g))
    (fun tw ↦ colorTree tw.1 tw.2) ?_ ?_ ?_ ?_
  · intro g hg
    simp [mem_loopGraphsOfOrder_iff.mp hg]
  · intro tw htw
    rcases Finset.mem_product.mp htw with ⟨ht, _⟩
    simp [BinaryTree.mem_treesOfNumNodesEq.mp ht]
  · intro g _
    exact colorTree_underlyingTree_inOrderLoops g
  · intro tw htw
    rcases tw with ⟨t, w⟩
    rcases Finset.mem_product.mp htw with ⟨ht, hw⟩
    have hlen : w.length = t.numNodes := by
      rw [mem_boolWordsOfLength_iff.mp hw, BinaryTree.mem_treesOfNumNodesEq.mp ht]
    simp [inOrderLoops_colorTree hlen]

/-- The finite graded set $(Y^n)^g$ of loop graphs with `n` internal vertices and genus `g`. -/
def loopGraphsOfOrderGenus (n g : ℕ) : Finset (BinaryTree Bool) :=
  (loopGraphsOfOrder n).filter fun x ↦ loopGenus x = g

theorem loopGraphsOfOrderGenus_def (n g : ℕ) :
    loopGraphsOfOrderGenus n g = (loopGraphsOfOrder n).filter fun x ↦ loopGenus x = g := by rfl

@[simp]
theorem mem_loopGraphsOfOrderGenus_iff {n g : ℕ} {x : BinaryTree Bool} :
    x ∈ loopGraphsOfOrderGenus n g ↔ x.numNodes = n ∧ loopGenus x = g := by
  simp [loopGraphsOfOrderGenus_def]

/-- The finite set of regular loop graphs with `n` internal vertices and genus `g`. -/
def regularLoopGraphsOfOrderGenus (n g : ℕ) : Finset (BinaryTree Bool) :=
  (loopGraphsOfOrderGenus n g).filter IsRegularGraph

theorem regularLoopGraphsOfOrderGenus_def (n g : ℕ) :
    regularLoopGraphsOfOrderGenus n g = (loopGraphsOfOrderGenus n g).filter IsRegularGraph := by
  rfl

@[simp]
theorem mem_regularLoopGraphsOfOrderGenus_iff {n g : ℕ} {x : BinaryTree Bool} :
    x ∈ regularLoopGraphsOfOrderGenus n g ↔
      x.numNodes = n ∧ loopGenus x = g ∧ IsRegularGraph x := by
  simp [regularLoopGraphsOfOrderGenus_def, and_assoc]

/-- The finite set of all regular loop graphs with `n` internal vertices across all genera. -/
def regularLoopGraphsOfOrder (n : ℕ) : Finset (BinaryTree Bool) :=
  (loopGraphsOfOrder n).filter IsRegularGraph

theorem regularLoopGraphsOfOrder_def (n : ℕ) :
    regularLoopGraphsOfOrder n = (loopGraphsOfOrder n).filter IsRegularGraph := by rfl

@[simp]
theorem mem_regularLoopGraphsOfOrder_iff {n : ℕ} {x : BinaryTree Bool} :
    x ∈ regularLoopGraphsOfOrder n ↔ x.numNodes = n ∧ IsRegularGraph x := by
  simp [regularLoopGraphsOfOrder_def]

/-- Product decomposition of the cardinality of `regularLoopGraphsOfOrderGenus n g` into
`catalan n` times the number of regular boolean words of length `n` with `g` `true` entries. -/
theorem card_regularLoopGraphsOfOrderGenus (n g : ℕ) :
    (regularLoopGraphsOfOrderGenus n g).card =
      catalan n *
        ((boolWordsOfLength n).filter fun w ↦ w.count true = g ∧ IsRegularWord w).card := by
  rw [← BinaryTree.treesOfNumNodesEq_card_eq_catalan, ← Finset.card_product]
  refine Finset.card_nbij' (fun x ↦ (underlyingTree x, inOrderLoops x))
    (fun tw ↦ colorTree tw.1 tw.2) ?_ ?_ ?_ ?_
  · intro x hx
    rcases mem_regularLoopGraphsOfOrderGenus_iff.mp hx with ⟨hn, hg, hreg⟩
    simp [hn, ← loopGenus_def, hg, ← isRegularGraph_def, hreg]
  · intro tw htw
    rcases tw with ⟨t, w⟩
    rcases Finset.mem_product.mp htw with ⟨ht, hw⟩
    rcases Finset.mem_filter.mp hw with ⟨hw, hcount, hreg⟩
    have hlen : w.length = t.numNodes := by
      rw [mem_boolWordsOfLength_iff.mp hw, BinaryTree.mem_treesOfNumNodesEq.mp ht]
    simp [BinaryTree.mem_treesOfNumNodesEq.mp ht, loopGenus_colorTree hlen, hcount,
      isRegularGraph_colorTree_iff hlen, hreg]
  · intro x _
    exact colorTree_underlyingTree_inOrderLoops x
  · intro tw htw
    rcases tw with ⟨t, w⟩
    rcases Finset.mem_product.mp htw with ⟨ht, hw⟩
    rcases Finset.mem_filter.mp hw with ⟨hw, _, _⟩
    have hlen : w.length = t.numNodes := by
      rw [mem_boolWordsOfLength_iff.mp hw, BinaryTree.mem_treesOfNumNodesEq.mp ht]
    simp [inOrderLoops_colorTree hlen]

/-- Product decomposition of the cardinality of `regularLoopGraphsOfOrder n` into `catalan n`
times the number of regular boolean words of length `n`. -/
theorem card_regularLoopGraphsOfOrder (n : ℕ) :
    (regularLoopGraphsOfOrder n).card =
      catalan n * ((boolWordsOfLength n).filter IsRegularWord).card := by
  rw [← BinaryTree.treesOfNumNodesEq_card_eq_catalan, ← Finset.card_product]
  refine Finset.card_nbij' (fun x ↦ (underlyingTree x, inOrderLoops x))
    (fun tw ↦ colorTree tw.1 tw.2) ?_ ?_ ?_ ?_
  · intro x hx
    rcases mem_regularLoopGraphsOfOrder_iff.mp hx with ⟨hn, hreg⟩
    simp [hn, ← isRegularGraph_def, hreg]
  · intro tw htw
    rcases tw with ⟨t, w⟩
    rcases Finset.mem_product.mp htw with ⟨ht, hw⟩
    rcases Finset.mem_filter.mp hw with ⟨hw, hreg⟩
    have hlen : w.length = t.numNodes := by
      rw [mem_boolWordsOfLength_iff.mp hw, BinaryTree.mem_treesOfNumNodesEq.mp ht]
    simp [BinaryTree.mem_treesOfNumNodesEq.mp ht, isRegularGraph_colorTree_iff hlen, hreg]
  · intro x _
    exact colorTree_underlyingTree_inOrderLoops x
  · intro tw htw
    rcases tw with ⟨t, w⟩
    rcases Finset.mem_product.mp htw with ⟨ht, hw⟩
    rcases Finset.mem_filter.mp hw with ⟨hw, _⟩
    have hlen : w.length = t.numNodes := by
      rw [mem_boolWordsOfLength_iff.mp hw, BinaryTree.mem_treesOfNumNodesEq.mp ht]
    simp [inOrderLoops_colorTree hlen]

private lemma catalan_three_eq : catalan 3 = 5 := by
  rw [catalan_eq_centralBinom_div]
  decide

/-- There are exactly $5$ regular loop graphs of order $3$ and genus $0$. -/
theorem card_regularLoopGraphsOfOrderGenus_three_zero :
    (regularLoopGraphsOfOrderGenus 3 0).card = 5 := by
  rw [card_regularLoopGraphsOfOrderGenus, catalan_three_eq]
  decide

/-- There are exactly $15$ regular loop graphs of order $3$ and genus $1$. -/
theorem card_regularLoopGraphsOfOrderGenus_three_one :
    (regularLoopGraphsOfOrderGenus 3 1).card = 15 := by
  rw [card_regularLoopGraphsOfOrderGenus, catalan_three_eq]
  decide

/-- There are exactly $5$ regular loop graphs of order $3$ and genus $2$. -/
theorem card_regularLoopGraphsOfOrderGenus_three_two :
    (regularLoopGraphsOfOrderGenus 3 2).card = 5 := by
  rw [card_regularLoopGraphsOfOrderGenus, catalan_three_eq]
  decide

/-- Across all genera ($0$, $1$, and $2$), there are $25$ regular loop graphs of order $3$. -/
theorem card_regularLoopGraphsOfOrder_three :
    (regularLoopGraphsOfOrder 3).card = 25 := by
  rw [card_regularLoopGraphsOfOrder, catalan_three_eq]
  decide

/-! ### 5. Named paper loop graphs -/

/-- The elementary genus-$0$ corolla $| \vee |$ of order $1$. -/
def elementaryTree : BinaryTree Bool := graftPlain .nil .nil

/-- The elementary genus-$1$ one-loop corolla $| \overset{\frown}{\vee} |$ of order $1$. -/
def oneLoop : BinaryTree Bool := graftBridge .nil .nil

/-- Left-leaning genus-$0$ tree $(| \vee |) \vee |$ of order $2$. -/
def treeOneTwo : BinaryTree Bool := graftPlain elementaryTree .nil

/-- Right-leaning genus-$0$ tree $| \vee (| \vee |)$ of order $2$. -/
def treeTwoOne : BinaryTree Bool := graftPlain .nil elementaryTree

/-- Left-leaning order-$2$, genus-$1$ regular loop graph $(| \overset{\frown}{\vee} |) \vee |$. -/
def oneTwoLoopOne : BinaryTree Bool := graftPlain oneLoop .nil

/-- Left-leaning order-$2$, genus-$1$ regular loop graph $(| \vee |) \overset{\frown}{\vee} |$. -/
def oneTwoLoopTwo : BinaryTree Bool := graftBridge elementaryTree .nil

/-- Left-leaning order-$2$, genus-$2$ irregular loop graph
$(| \overset{\frown}{\vee} |) \overset{\frown}{\vee} |$. -/
def oneTwoLoopOneIrreg : BinaryTree Bool := graftBridge oneLoop .nil

/-- Right-leaning order-$2$, genus-$1$ regular loop graph $| \overset{\frown}{\vee} (| \vee |)$. -/
def twoOneLoopOne : BinaryTree Bool := graftBridge .nil elementaryTree

/-- Right-leaning order-$2$, genus-$1$ regular loop graph $| \vee (| \overset{\frown}{\vee} |)$. -/
def twoOneLoopTwo : BinaryTree Bool := graftPlain .nil oneLoop

/-- Right-leaning order-$2$, genus-$2$ irregular loop graph
$| \overset{\frown}{\vee} (| \overset{\frown}{\vee} |)$. -/
def twoOneLoopOneIrreg : BinaryTree Bool := graftBridge .nil oneLoop

/-- Right-comb order-$3$, genus-$1$ regular loop graph
$| \vee (| \vee (| \overset{\frown}{\vee} |))$. -/
def threeOneLoopOne : BinaryTree Bool := graftPlain .nil (graftPlain .nil oneLoop)

/-- Balanced order-$3$, genus-$1$ regular loop graph
$(| \vee |) \vee (| \overset{\frown}{\vee} |)$. -/
def threeOneLoopTwo : BinaryTree Bool := graftPlain elementaryTree oneLoop

/-- Order-$3$, genus-$2$ regular loop graph
$| \overset{\frown}{\vee} ((| \vee |) \overset{\frown}{\vee} |)$. -/
def threeTwoLoopOne : BinaryTree Bool := graftBridge .nil oneTwoLoopTwo

/-- Order-$3$, genus-$2$ regular loop graph
$(| \overset{\frown}{\vee} (| \vee |)) \overset{\frown}{\vee} |$. -/
def threeTwoLoopTwo : BinaryTree Bool := graftBridge twoOneLoopOne .nil

/-- Order-$3$, genus-$2$ regular loop graph
$| \overset{\frown}{\vee} (| \vee (| \overset{\frown}{\vee} |))$. -/
def threeTwoLoopThree : BinaryTree Bool := graftBridge .nil twoOneLoopTwo

/-- Order-$4$, genus-$2$ regular loop graph
$(| \overset{\frown}{\vee} (| \vee |)) \vee (| \overset{\frown}{\vee} |)$. -/
def fourTwoLoopOne : BinaryTree Bool := graftPlain twoOneLoopOne oneLoop

/-- Order-$4$, genus-$2$ regular loop graph
$| \overset{\frown}{\vee} (| \vee (| \vee (| \overset{\frown}{\vee} |)))$. -/
def fourTwoLoopThree : BinaryTree Bool := graftBridge .nil threeOneLoopOne

/-- Order-$4$, genus-$2$ regular loop graph
$| \overset{\frown}{\vee} ((| \vee |) \vee (| \overset{\frown}{\vee} |))$. -/
def fourTwoLoopFour : BinaryTree Bool := graftBridge .nil threeOneLoopTwo

/-- Order-$3$, genus-$2$ irregular loop graph
$(| \vee (| \overset{\frown}{\vee} |)) \overset{\frown}{\vee} |$. -/
def twoThreeOneTwoLoopIrreg : BinaryTree Bool := graftBridge twoOneLoopTwo .nil

/-- Order-$3$, genus-$2$ irregular loop graph
$| \vee ((| \overset{\frown}{\vee} |) \overset{\frown}{\vee} |)$. -/
def threeOneTwoTwoLoopIrreg : BinaryTree Bool := graftPlain .nil oneTwoLoopOneIrreg

/-- Order-$3$, genus-$2$ irregular loop graph
$| \vee (| \overset{\frown}{\vee} (| \overset{\frown}{\vee} |))$. -/
def threeTwoOneTwoLoopIrreg : BinaryTree Bool := graftPlain .nil twoOneLoopOneIrreg

theorem elementaryTree_def : elementaryTree = graftPlain .nil .nil := by rfl
theorem oneLoop_def : oneLoop = graftBridge .nil .nil := by rfl
theorem treeOneTwo_def : treeOneTwo = graftPlain elementaryTree .nil := by rfl
theorem treeTwoOne_def : treeTwoOne = graftPlain .nil elementaryTree := by rfl
theorem oneTwoLoopOne_def : oneTwoLoopOne = graftPlain oneLoop .nil := by rfl
theorem oneTwoLoopTwo_def : oneTwoLoopTwo = graftBridge elementaryTree .nil := by rfl
theorem oneTwoLoopOneIrreg_def : oneTwoLoopOneIrreg = graftBridge oneLoop .nil := by rfl
theorem twoOneLoopOne_def : twoOneLoopOne = graftBridge .nil elementaryTree := by rfl
theorem twoOneLoopTwo_def : twoOneLoopTwo = graftPlain .nil oneLoop := by rfl
theorem twoOneLoopOneIrreg_def : twoOneLoopOneIrreg = graftBridge .nil oneLoop := by rfl
theorem threeOneLoopOne_def : threeOneLoopOne = graftPlain .nil (graftPlain .nil oneLoop) := by rfl
theorem threeOneLoopTwo_def : threeOneLoopTwo = graftPlain elementaryTree oneLoop := by rfl
theorem threeTwoLoopOne_def : threeTwoLoopOne = graftBridge .nil oneTwoLoopTwo := by rfl
theorem threeTwoLoopTwo_def : threeTwoLoopTwo = graftBridge twoOneLoopOne .nil := by rfl
theorem threeTwoLoopThree_def : threeTwoLoopThree = graftBridge .nil twoOneLoopTwo := by rfl
theorem fourTwoLoopOne_def : fourTwoLoopOne = graftPlain twoOneLoopOne oneLoop := by rfl
theorem fourTwoLoopThree_def : fourTwoLoopThree = graftBridge .nil threeOneLoopOne := by rfl
theorem fourTwoLoopFour_def : fourTwoLoopFour = graftBridge .nil threeOneLoopTwo := by rfl
theorem twoThreeOneTwoLoopIrreg_def :
    twoThreeOneTwoLoopIrreg = graftBridge twoOneLoopTwo .nil := by rfl
theorem threeOneTwoTwoLoopIrreg_def :
    threeOneTwoTwoLoopIrreg = graftPlain .nil oneTwoLoopOneIrreg := by rfl
theorem threeTwoOneTwoLoopIrreg_def :
    threeTwoOneTwoLoopIrreg = graftPlain .nil twoOneLoopOneIrreg := by rfl

@[simp]
theorem embedTree_corolla : embedTree BinaryTree.corolla = elementaryTree := by
  rw [BinaryTree.corolla_def, embedTree_node, embedTree_nil, elementaryTree_def]

@[simp] theorem isRegularGraph_elementaryTree : IsRegularGraph elementaryTree := by decide
@[simp] theorem isRegularGraph_oneLoop : IsRegularGraph oneLoop := by decide
@[simp] theorem isRegularGraph_treeOneTwo : IsRegularGraph treeOneTwo := by decide
@[simp] theorem isRegularGraph_treeTwoOne : IsRegularGraph treeTwoOne := by decide
@[simp] theorem isRegularGraph_oneTwoLoopOne : IsRegularGraph oneTwoLoopOne := by decide
@[simp] theorem isRegularGraph_oneTwoLoopTwo : IsRegularGraph oneTwoLoopTwo := by decide
@[simp] theorem not_isRegularGraph_oneTwoLoopOneIrreg : ¬ IsRegularGraph oneTwoLoopOneIrreg := by
  decide
@[simp] theorem isRegularGraph_twoOneLoopOne : IsRegularGraph twoOneLoopOne := by decide
@[simp] theorem isRegularGraph_twoOneLoopTwo : IsRegularGraph twoOneLoopTwo := by decide
@[simp] theorem not_isRegularGraph_twoOneLoopOneIrreg : ¬ IsRegularGraph twoOneLoopOneIrreg := by
  decide
@[simp] theorem isRegularGraph_threeOneLoopOne : IsRegularGraph threeOneLoopOne := by decide
@[simp] theorem isRegularGraph_threeOneLoopTwo : IsRegularGraph threeOneLoopTwo := by decide
@[simp] theorem isRegularGraph_threeTwoLoopOne : IsRegularGraph threeTwoLoopOne := by decide
@[simp] theorem isRegularGraph_threeTwoLoopTwo : IsRegularGraph threeTwoLoopTwo := by decide
@[simp] theorem isRegularGraph_threeTwoLoopThree : IsRegularGraph threeTwoLoopThree := by decide
@[simp] theorem isRegularGraph_fourTwoLoopOne : IsRegularGraph fourTwoLoopOne := by decide
@[simp] theorem isRegularGraph_fourTwoLoopThree : IsRegularGraph fourTwoLoopThree := by decide
@[simp] theorem isRegularGraph_fourTwoLoopFour : IsRegularGraph fourTwoLoopFour := by decide
@[simp]
theorem not_isRegularGraph_twoThreeOneTwoLoopIrreg :
    ¬ IsRegularGraph twoThreeOneTwoLoopIrreg := by decide
@[simp]
theorem not_isRegularGraph_threeOneTwoTwoLoopIrreg :
    ¬ IsRegularGraph threeOneTwoTwoLoopIrreg := by decide
@[simp]
theorem not_isRegularGraph_threeTwoOneTwoLoopIrreg :
    ¬ IsRegularGraph threeTwoOneTwoLoopIrreg := by decide

/-! ### 6. Leaf-pair contraction ${}_i\leftrightarrow_{i+1}$ and loop counter $g_i$ -/

/-- The number $g_i$ of contracted leaf loops occurring strictly before leaf $i$ in left-to-right
order, equal to the number of `true` entries among the first `i` internal vertices in
`inOrderLoops g`. -/
def loopsBefore (i : ℕ) (g : BinaryTree Bool) : ℕ := ((inOrderLoops g).take i).count true

theorem loopsBefore_def (i : ℕ) (g : BinaryTree Bool) :
    loopsBefore i g = ((inOrderLoops g).take i).count true := by rfl

@[simp, grind =]
theorem loopsBefore_zero (g : BinaryTree Bool) : loopsBefore 0 g = 0 := by rfl

@[simp, grind =]
theorem loopsBefore_nil (i : ℕ) : loopsBefore i .nil = 0 := by simp [loopsBefore_def]

/-- When `i` is at least `g.numNodes`, all loops of `g` lie before leaf `i`. -/
theorem loopsBefore_of_ge {i : ℕ} {g : BinaryTree Bool} (hi : g.numNodes ≤ i) :
    loopsBefore i g = loopGenus g := by
  rw [loopsBefore_def, loopGenus_def, List.take_of_length_le]
  rwa [length_inOrderLoops]

@[simp, grind =]
theorem loopsBefore_numNodes (g : BinaryTree Bool) :
    loopsBefore g.numNodes g = loopGenus g :=
  loopsBefore_of_ge le_rfl

@[simp, grind =]
theorem loopsBefore_embedTree (i : ℕ) (t : BinaryTree Unit) :
    loopsBefore i (embedTree t) = 0 := by
  simp [loopsBefore_def, List.take_replicate, List.count_replicate]

@[simp, grind =]
theorem loopsBefore_graftPlain (i : ℕ) (l r : BinaryTree Bool) :
    loopsBefore i (graftPlain l r) =
      if i ≤ l.numNodes then loopsBefore i l
      else loopGenus l + loopsBefore (i - (l.numNodes + 1)) r := by
  have hlen : (inOrderLoops l).length = l.numNodes := length_inOrderLoops l
  split_ifs with hi
  · simp [loopsBefore_def, List.take_append_of_le_length (hlen ▸ hi)]
  · have hsub : i - (inOrderLoops l).length = (i - (l.numNodes + 1)) + 1 := by omega
    rw [loopsBefore_def, inOrderLoops_graftPlain, List.append_assoc, List.singleton_append,
      List.take_append, List.take_of_length_le (by omega), hsub]
    simp [loopsBefore_def, loopGenus_def]

@[simp, grind =]
theorem loopsBefore_graftBridge (i : ℕ) (l r : BinaryTree Bool) :
    loopsBefore i (graftBridge l r) =
      if i ≤ l.numNodes then loopsBefore i l
      else loopGenus l + 1 + loopsBefore (i - (l.numNodes + 1)) r := by
  have hlen : (inOrderLoops l).length = l.numNodes := length_inOrderLoops l
  split_ifs with hi
  · simp [loopsBefore_def, List.take_append_of_le_length (hlen ▸ hi)]
  · have hsub : i - (inOrderLoops l).length = (i - (l.numNodes + 1)) + 1 := by omega
    rw [loopsBefore_def, inOrderLoops_graftBridge, List.append_assoc, List.singleton_append,
      List.take_append, List.take_of_length_le (by omega), hsub]
    simp [loopsBefore_def, loopGenus_def]
    omega

/-- Leaf-pair contraction operator ${}_i\leftrightarrow_{i+1}$, contracting consecutive leaves
`i` and `i + 1` by flipping the `i`-th in-order internal vertex from `false` to `true`, or
returning `none` when `i ≥ g.numNodes` or that cleft is already contracted. -/
def contractLeaves (i : ℕ) : BinaryTree Bool → Option (BinaryTree Bool)
  | .nil => none
  | .node b l r =>
      if i < l.numNodes then
        (contractLeaves i l).map fun l' ↦ .node b l' r
      else if i = l.numNodes then
        if b then none else some (.node true l r)
      else
        (contractLeaves (i - (l.numNodes + 1)) r).map fun r' ↦ .node b l r'

@[simp, grind =]
theorem contractLeaves_nil (i : ℕ) : contractLeaves i .nil = none := by rfl

@[simp, grind =]
theorem contractLeaves_graftPlain (i : ℕ) (l r : BinaryTree Bool) :
    contractLeaves i (graftPlain l r) =
      if i < l.numNodes then
        (contractLeaves i l).map fun l' ↦ graftPlain l' r
      else if i = l.numNodes then
        some (graftBridge l r)
      else
        (contractLeaves (i - (l.numNodes + 1)) r).map fun r' ↦ graftPlain l r' := by rfl

@[simp, grind =]
theorem contractLeaves_graftBridge (i : ℕ) (l r : BinaryTree Bool) :
    contractLeaves i (graftBridge l r) =
      if i < l.numNodes then
        (contractLeaves i l).map fun l' ↦ graftBridge l' r
      else if i = l.numNodes then
        none
      else
        (contractLeaves (i - (l.numNodes + 1)) r).map fun r' ↦ graftBridge l r' := by rfl

/-- Contracting leaf pair `(i, i + 1)` returns `none` whenever `g.numNodes ≤ i`. -/
theorem contractLeaves_of_ge {i : ℕ} {g : BinaryTree Bool} (hi : g.numNodes ≤ i) :
    contractLeaves i g = none := by
  induction g generalizing i with
  | nil => rfl
  | node b l r _ ihr =>
    have hlt : ¬ i < l.numNodes := by simp at hi; omega
    have heq : i ≠ l.numNodes := by simp at hi; omega
    have hge : r.numNodes ≤ i - (l.numNodes + 1) := by simp at hi; omega
    simp [contractLeaves, hlt, heq, ihr hge]

private lemma set_append_left {α : Type*} (w₁ w₂ : List α) {i : ℕ} (hi : i < w₁.length) (a : α) :
    (w₁ ++ w₂).set i a = w₁.set i a ++ w₂ := by
  induction w₁ generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < xs.length := by simp at hi; omega
      simp [ih hj]

private lemma set_append_right {α : Type*} (w₁ w₂ : List α) (k : ℕ) (a : α) :
    (w₁ ++ w₂).set (w₁.length + k) a = w₁ ++ w₂.set k a := by
  induction w₁ with
  | nil => simp
  | cons x xs ih => simp [Nat.succ_add, ih]

private lemma contractLeaves_some_imp {i : ℕ} {g g' : BinaryTree Bool}
    (h : contractLeaves i g = some g') :
    ∃ hi : i < g.numNodes,
      (inOrderLoops g)[i]'(by rw [length_inOrderLoops]; exact hi) = false ∧
        underlyingTree g' = underlyingTree g ∧
        inOrderLoops g' = (inOrderLoops g).set i true := by
  induction g generalizing i g' with
  | nil => simp [contractLeaves] at h
  | node b l r ihl ihr =>
    have hlen_l : (inOrderLoops l).length = l.numNodes := length_inOrderLoops l
    simp only [contractLeaves] at h
    split_ifs at h with hlt heq hb
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨l', hl', rfl⟩
      rcases ihl hl' with ⟨_, hfl, htl, hwl⟩
      have hi : i < (.node b l r : BinaryTree Bool).numNodes := by simp; omega
      refine ⟨hi, ?_, by simp [htl], ?_⟩
      · simp only [inOrderLoops_node, List.append_assoc]
        rwa [List.getElem_append_left (by omega)]
      · simp only [inOrderLoops_node, List.append_assoc, hwl]
        rw [set_append_left _ _ (by omega)]
    · subst heq
      cases b with
      | true => exact absurd rfl hb
      | false =>
        rcases Option.some.inj h with rfl
        have hi : l.numNodes < (.node false l r : BinaryTree Bool).numNodes := by simp; omega
        refine ⟨hi, ?_, rfl, ?_⟩
        · simp only [inOrderLoops_node, List.append_assoc, ← hlen_l]
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp
        · rw [inOrderLoops_node, inOrderLoops_node, ← hlen_l]
          simp
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨r', hr', rfl⟩
      rcases ihr hr' with ⟨_, hfr, htr, hwr⟩
      have hi : i < (.node b l r : BinaryTree Bool).numNodes := by simp; omega
      refine ⟨hi, ?_, by simp [htr], ?_⟩
      · simp only [inOrderLoops_node]
        rw [List.getElem_append_right (by simp [hlen_l]; omega)]
        simpa [hlen_l] using hfr
      · have hik : i = (inOrderLoops l ++ [b]).length + (i - (l.numNodes + 1)) := by
          simp [hlen_l]; omega
        rw [inOrderLoops_node, hwr]
        conv_rhs => rw [inOrderLoops_node, hik, set_append_right]

private lemma exists_contractLeaves_of_eq_false {i : ℕ} {g : BinaryTree Bool}
    (hi : i < g.numNodes)
    (hf : (inOrderLoops g)[i]'(by rw [length_inOrderLoops]; exact hi) = false) :
    ∃ g', contractLeaves i g = some g' := by
  induction g generalizing i with
  | nil => simp at hi
  | node b l r ihl ihr =>
    have hlen_l : (inOrderLoops l).length = l.numNodes := length_inOrderLoops l
    simp only [contractLeaves]
    split_ifs with hlt heq hb
    · have hfl : (inOrderLoops l)[i]'(by omega) = false := by
        simp only [inOrderLoops_node, List.append_assoc] at hf
        rwa [List.getElem_append_left (by omega)] at hf
      rcases ihl hlt hfl with ⟨l', hl'⟩
      exact ⟨.node b l' r, by simp [hl']⟩
    · subst heq hb
      simp only [inOrderLoops_node, List.append_assoc, ← hlen_l] at hf
      rw [List.getElem_append_right (Nat.le_refl _)] at hf
      simp at hf
    · exact ⟨.node true l r, rfl⟩
    · have hkr : i - (l.numNodes + 1) < r.numNodes := by simp at hi; omega
      have hfr : (inOrderLoops r)[i - (l.numNodes + 1)]'(by rw [length_inOrderLoops]; exact hkr) =
          false := by
        simp only [inOrderLoops_node] at hf
        rw [List.getElem_append_right (by simp [hlen_l]; omega)] at hf
        simpa [hlen_l] using hf
      rcases ihr hkr hfr with ⟨r', hr'⟩
      exact ⟨.node b l r', by simp [hr']⟩

/-- Characterization of `contractLeaves` in terms of `underlyingTree` and `inOrderLoops`:
contracting leaf pair `(i, i + 1)` succeeds with `g'` if and only if `i < g.numNodes`, the `i`-th
in-order vertex of `g` is `false`, `g'` has the same underlying tree as `g`, and `inOrderLoops g'`
is obtained from `inOrderLoops g` by setting index `i` to `true`. -/
theorem contractLeaves_eq_some_iff {i : ℕ} {g g' : BinaryTree Bool} :
    contractLeaves i g = some g' ↔
      ∃ hi : i < g.numNodes,
        (inOrderLoops g)[i]'(by rw [length_inOrderLoops]; exact hi) = false ∧
          underlyingTree g' = underlyingTree g ∧
          inOrderLoops g' = (inOrderLoops g).set i true := by
  constructor
  · exact contractLeaves_some_imp
  · rintro ⟨hi, hf, ht, hw⟩
    rcases exists_contractLeaves_of_eq_false hi hf with ⟨g'', hg''⟩
    rcases contractLeaves_some_imp hg'' with ⟨_, _, ht'', hw''⟩
    have heq : g'' = g' := loopGraph_ext_iff.mpr ⟨ht''.trans ht.symm, hw''.trans hw.symm⟩
    exact heq ▸ hg''

theorem contractLeaves_eq_none_iff {i : ℕ} {g : BinaryTree Bool} :
    contractLeaves i g = none ↔
      ∀ hi : i < g.numNodes,
        (inOrderLoops g)[i]'(by rw [length_inOrderLoops]; exact hi) = true := by
  constructor
  · intro hnone hi
    cases hval : (inOrderLoops g)[i]'(by rw [length_inOrderLoops]; exact hi) with
    | true => rfl
    | false =>
      rcases exists_contractLeaves_of_eq_false hi hval with ⟨g', hg'⟩
      rw [hnone] at hg'
      cases hg'
  · intro htrue
    cases h : contractLeaves i g with
    | none => rfl
    | some g' =>
      rcases contractLeaves_some_imp h with ⟨hi, hf, _, _⟩
      rw [htrue hi] at hf
      cases hf

/-- Leaf-pair contraction preserves the underlying planar binary tree. -/
theorem underlyingTree_of_contractLeaves {i : ℕ} {g g' : BinaryTree Bool}
    (h : contractLeaves i g = some g') :
    underlyingTree g' = underlyingTree g :=
  (contractLeaves_eq_some_iff.mp h).2.2.1

/-- Leaf-pair contraction preserves the number of internal vertices `numNodes`. -/
theorem numNodes_of_contractLeaves {i : ℕ} {g g' : BinaryTree Bool}
    (h : contractLeaves i g = some g') :
    g'.numNodes = g.numNodes := by
  rw [← numNodes_underlyingTree g', ← numNodes_underlyingTree g,
    underlyingTree_of_contractLeaves h]

private lemma count_true_set_of_eq_false {w : List Bool} {i : ℕ} (hi : i < w.length)
    (hf : w[i] = false) :
    (w.set i true).count true = w.count true + 1 := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hf
      subst hf
      simp
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      simp only [List.getElem_cons_succ] at hf
      rcases b with _ | _ <;> simp [ih hj hf, Nat.add_assoc]

/-- Leaf-pair contraction increases `loopGenus` by $1$. -/
theorem loopGenus_of_contractLeaves {i : ℕ} {g g' : BinaryTree Bool}
    (h : contractLeaves i g = some g') :
    loopGenus g' = loopGenus g + 1 := by
  rcases contractLeaves_eq_some_iff.mp h with ⟨hi, hfalse, _, hw⟩
  rw [loopGenus_def, loopGenus_def, hw]
  exact count_true_set_of_eq_false (by rwa [length_inOrderLoops]) hfalse

/-- Self-annihilation of leaf-pair contraction: contracting the same leaf cleft `(i, i + 1)` twice
always yields `none`. -/
@[simp]
theorem contractLeaves_bind_self (i : ℕ) (g : BinaryTree Bool) :
    (contractLeaves i g).bind (contractLeaves i) = none := by
  cases h₁ : contractLeaves i g with
  | none => rfl
  | some g₁ =>
    simp only [Option.bind_some]
    rw [contractLeaves_eq_none_iff]
    intro _
    rcases contractLeaves_eq_some_iff.mp h₁ with ⟨_, _, _, hw₁⟩
    simp [hw₁]

private lemma list_set_true_comm (w : List Bool) (i j : ℕ) :
    (w.set i true).set j true = (w.set j true).set i true := by
  induction w generalizing i j with
  | nil => rfl
  | cons b rest ih => cases i <;> cases j <;> simp [ih]

private lemma contractLeaves_bind_comm_aux {i j : ℕ} (hij : i ≠ j) {g g'' : BinaryTree Bool}
    (h : (contractLeaves i g).bind (contractLeaves j) = some g'') :
    (contractLeaves j g).bind (contractLeaves i) = some g'' := by
  simp only [Option.bind_eq_some_iff, contractLeaves_eq_some_iff] at h ⊢
  rcases h with ⟨g₁, ⟨hi, hfi, ht₁, hw₁⟩, ⟨hj₁, hfj₁, ht₂, hw₂⟩⟩
  have hn₁ : g₁.numNodes = g.numNodes := by
    rw [← numNodes_underlyingTree g₁, ← numNodes_underlyingTree g, ht₁]
  have hj : j < g.numNodes := hn₁ ▸ hj₁
  have hfj : (inOrderLoops g)[j]'(by rw [length_inOrderLoops]; exact hj) = false := by
    simpa [hw₁, List.getElem_set_ne hij] using hfj₁
  have hlen : ((inOrderLoops g).set j true).length = (underlyingTree g).numNodes := by simp
  refine ⟨colorTree (underlyingTree g) ((inOrderLoops g).set j true),
    ⟨hj, hfj, underlyingTree_colorTree .., inOrderLoops_colorTree hlen⟩,
    ⟨by simpa using hi, ?_, ?_, ?_⟩⟩
  · simp [inOrderLoops_colorTree hlen, List.getElem_set_ne (Ne.symm hij), hfi]
  · rw [underlyingTree_colorTree, ht₂, ht₁]
  · rw [inOrderLoops_colorTree hlen, hw₂, hw₁, list_set_true_comm]

/-- Leaf-pair contractions at any two indices commute as partial operations. -/
theorem contractLeaves_bind_comm (i j : ℕ) (g : BinaryTree Bool) :
    (contractLeaves i g).bind (contractLeaves j) =
      (contractLeaves j g).bind (contractLeaves i) := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext g''
    exact ⟨contractLeaves_bind_comm_aux hij, contractLeaves_bind_comm_aux (Ne.symm hij)⟩

private lemma take_set_of_lt {α : Type*} (w : List α) {i j : ℕ} (hij : i < j) (a : α) :
    (w.set i a).take j = (w.take j).set i a := by
  induction w generalizing i j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp at hij
    | succ j' =>
      cases i with
      | zero => rfl
      | succ i' => simp [ih (Nat.lt_of_succ_lt_succ hij)]

private lemma take_set_of_le {α : Type*} (w : List α) {i j : ℕ} (hij : i ≤ j) (a : α) :
    (w.set j a).take i = w.take i := by
  induction w generalizing i j with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i' =>
      cases j with
      | zero => simp at hij
      | succ j' => simp [ih (Nat.le_of_succ_le_succ hij)]

/-- Contracting leaf pair `(i, i + 1)` with `i < j` increments the loop count `loopsBefore j`
before leaf `j` by $1$. -/
theorem loopsBefore_of_contractLeaves_lt {i j : ℕ} {g g₁ : BinaryTree Bool}
    (hij : i < j) (h : contractLeaves i g = some g₁) :
    loopsBefore j g₁ = loopsBefore j g + 1 := by
  rcases contractLeaves_eq_some_iff.mp h with ⟨hi, hfalse, _, hw₁⟩
  have hlen : i < ((inOrderLoops g).take j).length := by simp [length_inOrderLoops, hij, hi]
  have hget : ((inOrderLoops g).take j)[i]'hlen = false := by simpa using hfalse
  rw [loopsBefore_def, loopsBefore_def, hw₁, take_set_of_lt _ hij]
  exact count_true_set_of_eq_false hlen hget

/-- Contracting leaf pair `(j, j + 1)` with `i ≤ j` leaves `loopsBefore i` unchanged. -/
theorem loopsBefore_of_contractLeaves_le {i j : ℕ} {g g₂ : BinaryTree Bool}
    (hij : i ≤ j) (h : contractLeaves j g = some g₂) :
    loopsBefore i g₂ = loopsBefore i g := by
  rcases contractLeaves_eq_some_iff.mp h with ⟨_, _, _, hw₂⟩
  rw [loopsBefore_def, loopsBefore_def, hw₂, take_set_of_le _ hij]

/-- Contracting leaf pair `(j, j + 1)` with `i < j` leaves `loopsBefore i` unchanged. -/
theorem loopsBefore_of_contractLeaves_gt {i j : ℕ} {g g₂ : BinaryTree Bool}
    (hij : i < j) (h : contractLeaves j g = some g₂) :
    loopsBefore i g₂ = loopsBefore i g :=
  loopsBefore_of_contractLeaves_le (Nat.le_of_lt hij) h

/-- If a loop contraction of `g` is regular, then `g` itself is regular. -/
theorem isRegularGraph_of_contractLeaves {i : ℕ} {g g' : BinaryTree Bool}
    (h : contractLeaves i g = some g') (hg' : IsRegularGraph g') :
    IsRegularGraph g := by
  rcases contractLeaves_eq_some_iff.mp h with ⟨_, _, _, hw'⟩
  rw [isRegularGraph_def, isRegularWord_iff_adj] at hg' ⊢
  intro k hk ⟨hk0, hk1⟩
  have hk' : k + 1 < (inOrderLoops g').length := by simpa [hw'] using hk
  apply hg' k hk'
  have hmono : ∀ (m : ℕ) (hm : m < (inOrderLoops g).length),
      (inOrderLoops g)[m] = true →
        (inOrderLoops g')[m]'(by simpa [hw'] using hm) = true := by
    intro m hm htrue
    simp only [hw']
    by_cases hmi : i = m
    · subst hmi; simp
    · simpa [List.getElem_set_ne hmi] using htrue
  exact ⟨hmono k (by omega) hk0, hmono (k + 1) hk hk1⟩

/-- Leaf-pair contraction preserves irregularity: contracting any free leaf pair of an irregular
loop graph yields an irregular loop graph. -/
theorem not_isRegularGraph_of_contractLeaves {i : ℕ} {g g' : BinaryTree Bool}
    (hg : ¬ IsRegularGraph g) (h : contractLeaves i g = some g') :
    ¬ IsRegularGraph g' :=
  fun hg' ↦ hg (isRegularGraph_of_contractLeaves h hg')

end Papers.arxiv_2109_09680
