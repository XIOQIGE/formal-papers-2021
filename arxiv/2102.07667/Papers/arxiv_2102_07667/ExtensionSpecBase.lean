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

public import Papers.arxiv_2102_07667.WindmillBase
public import Papers.arxiv_2102_07667.HalinPruning

/-!
# Base Extension Specification and Balance for Near-Leaf Pruning (`Figure 6`)

This module defines `ExtensionSpec`, the lifted vertex colouring `extendColor`, its evaluation
equations on tree, leaf-split, and Petersen $4$-pole vertices, and the balance theorem
`extendColor_isBalanced` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07667

open SimpleGraph

universe u v

section ExtensionSpecBase

variable {V : Type u} {D : Type v}
  [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Package of lifted local colourings extending a $2$-bisection `c'` of the pruned treelike snark
to `H.treelikeSnark` along clockwise near leaves `x`, `y = H.succLeaf x` with common parent `u`
and third tree neighbour `v`. -/
structure ExtensionSpec (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor) where
  /-- Colour assigned to tree vertex `u`. -/
  cu : VertexColor
  /-- Colour assigned to tree leaf `x`. -/
  cx : VertexColor
  /-- Colour assigned to tree leaf `y = H.succLeaf x`. -/
  cy : VertexColor
  /-- Colour assigned to `leafSplit x false` (`x₁`). -/
  cx₁ : VertexColor
  /-- Colour assigned to `leafSplit x true` (`x₂`). -/
  cx₂ : VertexColor
  /-- Colour assigned to `leafSplit y false` (`y₁`). -/
  cy₁ : VertexColor
  /-- Colour assigned to `leafSplit y true` (`y₂`). -/
  cy₂ : VertexColor
  /-- Replacement colouring of Petersen $4$-pole `A` (which coincides with `c'` except possibly on
  `.r₁` or `.r₂` in Case III/Case I recolouring). -/
  cA : PetersenPoleVert → VertexColor
  /-- Colouring of the newly inserted Petersen $4$-pole `B` between `x` and `y`. -/
  cB : PetersenPoleVert → VertexColor
  /-- `c'` already satisfies `HasVertexColorBisection` on the pruned treelike snark. -/
  hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c'
  /-- `cA` agrees with `c'` on all non-right-boundary vertices, and agrees on `.l₁, .l₂` so `A`'s
  left attachments are untouched. -/
  hcA_eq : ∀ p : PetersenPoleVert,
    p ≠ .r₁ → p ≠ .r₂ →
      cA p = c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
        (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) p)
  hcA_mono : HasPoleMonochromaticProp cA
  hcA_l1 : cA .l₁ = c' (.leafSplit (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) false) →
    ¬ HasInternalSameNeighbor cA .l₁
  hcA_l2 : cA .l₂ = c' (.leafSplit (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) true) →
    ¬ HasInternalSameNeighbor cA .l₂
  hcA_r1 : cA .r₁ = cx₁ → ¬ HasInternalSameNeighbor cA .r₁
  hcA_r2 : cA .r₂ = cx₂ → ¬ HasInternalSameNeighbor cA .r₂
  hcB_mono : HasPoleMonochromaticProp cB
  hcB_l1 : cB .l₁ = cx₁ → ¬ HasInternalSameNeighbor cB .l₁
  hcB_l2 : cB .l₂ = cx₂ → ¬ HasInternalSameNeighbor cB .l₂
  hcB_r1 : cB .r₁ = cy₁ → ¬ HasInternalSameNeighbor cB .r₁
  hcB_r2 : cB .r₂ = cy₂ → ¬ HasInternalSameNeighbor cB .r₂
  hcC_r1 : cy₁ = c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) →
    ¬ HasInternalSameNeighbor
      (fun p ↦ c' (.poleVert (H.pruneNewLeaf hInt x hux huy) p)) .l₁
  hcC_r2 : cy₂ = c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) →
    ¬ HasInternalSameNeighbor
      (fun p ↦ c' (.poleVert (H.pruneNewLeaf hInt x hux huy) p)) .l₂
  /-- Tree adjacency constraints at `u`, `x`, `y`, and `v = pruneThirdNeighbor x hux huy`. -/
  hu_ne_v : cu ≠ c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
    H.pruneThirdNeighbor_ne_leaf x hux huy, H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩)
  hu_at_most_one : (cu = cx ∧ cu ≠ cy) ∨ (cu ≠ cx ∧ cu = cy) ∨ (cu ≠ cx ∧ cu ≠ cy)
  hx_at_most_one : (cx = cu ∧ cx ≠ cx₁ ∧ cx ≠ cx₂) ∨
    (cx ≠ cu ∧ ((cx = cx₁ ∧ cx ≠ cx₂) ∨ (cx ≠ cx₁ ∧ cx = cx₂))) ∨
    (cx ≠ cu ∧ cx ≠ cx₁ ∧ cx ≠ cx₂)
  hy_at_most_one : (cy = cu ∧ cy ≠ cy₁ ∧ cy ≠ cy₂) ∨
    (cy ≠ cu ∧ ((cy = cy₁ ∧ cy ≠ cy₂) ∨ (cy ≠ cy₁ ∧ cy = cy₂))) ∨
    (cy ≠ cu ∧ cy ≠ cy₁ ∧ cy ≠ cy₂)
  hx₁_at_most_one : (cx₁ = cx ∧ cx₁ ≠ cA .r₁ ∧ cx₁ ≠ cB .l₁) ∨
    (cx₁ ≠ cx ∧ ((cx₁ = cA .r₁ ∧ cx₁ ≠ cB .l₁) ∨ (cx₁ ≠ cA .r₁ ∧ cx₁ = cB .l₁))) ∨
    (cx₁ ≠ cx ∧ cx₁ ≠ cA .r₁ ∧ cx₁ ≠ cB .l₁)
  hx₂_at_most_one : (cx₂ = cx ∧ cx₂ ≠ cA .r₂ ∧ cx₂ ≠ cB .l₂) ∨
    (cx₂ ≠ cx ∧ ((cx₂ = cA .r₂ ∧ cx₂ ≠ cB .l₂) ∨ (cx₂ ≠ cA .r₂ ∧ cx₂ = cB .l₂))) ∨
    (cx₂ ≠ cx ∧ cx₂ ≠ cA .r₂ ∧ cx₂ ≠ cB .l₂)
  hy₁_at_most_one : (cy₁ = cy ∧ cy₁ ≠ cB .r₁ ∧
      cy₁ ≠ c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁)) ∨
    (cy₁ ≠ cy ∧ ((cy₁ = cB .r₁ ∧
        cy₁ ≠ c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁)) ∨
      (cy₁ ≠ cB .r₁ ∧ cy₁ = c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁)))) ∨
    (cy₁ ≠ cy ∧ cy₁ ≠ cB .r₁ ∧
      cy₁ ≠ c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁))
  hy₂_at_most_one : (cy₂ = cy ∧ cy₂ ≠ cB .r₂ ∧
      cy₂ ≠ c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂)) ∨
    (cy₂ ≠ cy ∧ ((cy₂ = cB .r₂ ∧
        cy₂ ≠ c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂)) ∨
      (cy₂ ≠ cB .r₂ ∧ cy₂ = c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂)))) ∨
    (cy₂ ≠ cy ∧ cy₂ ≠ cB .r₂ ∧
      cy₂ ≠ c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂))
  /-- Exact local colour-`one` count balance: `#1(u, x, y, x₁, x₂, y₁, y₂, B, A)` in `G` equals
  `#1(z, z₁, z₂, A)` in `G'` plus `6` (`|V(G)| = |V(G')| + 12`). -/
  hbal_one :
    (if cu = .one then 1 else 0) + (if cx = .one then 1 else 0) +
      (if cy = .one then 1 else 0) + (if cx₁ = .one then 1 else 0) +
      (if cx₂ = .one then 1 else 0) + (if cy₁ = .one then 1 else 0) +
      (if cy₂ = .one then 1 else 0) +
      (Finset.univ.filter fun p : PetersenPoleVert ↦ cB p = .one).card +
      (Finset.univ.filter fun p : PetersenPoleVert ↦ cA p = .one).card =
    (if c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = .one then 1 else 0) +
      (if c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = .one then 1 else 0) +
      (if c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = .one then 1 else 0) +
      (Finset.univ.filter fun p : PetersenPoleVert ↦
        c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
          (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) p) = .one).card + 6

/-- Vertex colouring of `H.treelikeSnark` constructed from an `ExtensionSpec`. -/
noncomputable def extendColor {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') : TreelikeVert H → VertexColor
  | .treeVert w =>
    if w = x.1 then S.cx
    else if w = (H.succLeaf x).1 then S.cy
    else if hw : w ≠ x.1 ∧ w ≠ (H.succLeaf x).1 then
      if w = u then S.cu else c' (.treeVert ⟨w, hw⟩)
    else .one
  | .leafSplit z b =>
    if hz : z = x then if b then S.cx₂ else S.cx₁
    else if hzy : z = H.succLeaf x then if b then S.cy₂ else S.cy₁
    else c' (.leafSplit (H.pruneLiftLeaf hInt x hux huy z hz hzy) b)
  | .poleVert z p =>
    if hz : z = x then S.cB p
    else if hzy : z = H.succLeaf x then
      c' (.poleVert (H.pruneNewLeaf hInt x hux huy) p)
    else if z = H.succLeaf.symm x then S.cA p
    else c' (.poleVert (H.pruneLiftLeaf hInt x hux huy z hz hzy) p)

section ExtendColorEqs

/-- Evaluation of `extendColor` on tree vertex `x`. -/
theorem extendColor_treeVert_x {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') :
    extendColor S (.treeVert x.1) = S.cx := by
  dsimp only [extendColor]
  simp only [↓reduceIte]

/-- Evaluation of `extendColor` on tree vertex `H.succLeaf x`. -/
theorem extendColor_treeVert_y {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') :
    extendColor S (.treeVert (H.succLeaf x).1) = S.cy := by
  have hxy : (H.succLeaf x).1 ≠ x.1 := fun h ↦ H.succLeaf_ne_self x (Subtype.ext h)
  dsimp only [extendColor]
  simp only [hxy, ↓reduceIte]

/-- Evaluation of `extendColor` on the common parent tree vertex `u`. -/
theorem extendColor_treeVert_u {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') :
    extendColor S (.treeVert u) = S.cu := by
  have hx : u ≠ x.1 := hux.ne
  have hy : u ≠ (H.succLeaf x).1 := huy.ne
  dsimp only [extendColor]
  simp only [hx, hy, ↓reduceIte, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]

/-- Evaluation of `extendColor` on any tree vertex outside `{x, y, u}`. -/
theorem extendColor_treeVert_other {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') {w : V} (hwx : w ≠ x.1)
    (hwy : w ≠ (H.succLeaf x).1) (hwu : w ≠ u) :
    extendColor S (.treeVert w) = c' (.treeVert ⟨w, hwx, hwy⟩) := by
  dsimp only [extendColor]
  simp only [hwx, hwy, hwu, ↓reduceIte, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]

/-- Evaluation of `extendColor` on `leafSplit x false`. -/
theorem extendColor_leafSplit_x_false {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') :
    extendColor S (.leafSplit x false) = S.cx₁ := by
  dsimp only [extendColor]
  simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte]

/-- Evaluation of `extendColor` on `leafSplit x true`. -/
theorem extendColor_leafSplit_x_true {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') :
    extendColor S (.leafSplit x true) = S.cx₂ := by
  dsimp only [extendColor]
  simp only [↓reduceDIte, ↓reduceIte]

/-- Evaluation of `extendColor` on `leafSplit (H.succLeaf x) false`. -/
theorem extendColor_leafSplit_y_false {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') :
    extendColor S (.leafSplit (H.succLeaf x) false) = S.cy₁ := by
  dsimp only [extendColor]
  simp only [H.succLeaf_ne_self x, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]

/-- Evaluation of `extendColor` on `leafSplit (H.succLeaf x) true`. -/
theorem extendColor_leafSplit_y_true {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') :
    extendColor S (.leafSplit (H.succLeaf x) true) = S.cy₂ := by
  dsimp only [extendColor]
  simp only [H.succLeaf_ne_self x, ↓reduceDIte, ↓reduceIte]

/-- Evaluation of `extendColor` on any `leafSplit z b` with `z ∉ {x, y}`. -/
theorem extendColor_leafSplit_other {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') {z : H.Leaf} (hzx : z ≠ x)
    (hzy : z ≠ H.succLeaf x) (b : Bool) :
    extendColor S (.leafSplit z b) =
      c' (.leafSplit (H.pruneLiftLeaf hInt x hux huy z hzx hzy) b) := by
  dsimp only [extendColor]
  simp only [hzx, hzy, ↓reduceDIte]

/-- Evaluation of `extendColor` on pole `B` (`poleVert x p`). -/
theorem extendColor_poleVert_x {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') (p : PetersenPoleVert) :
    extendColor S (.poleVert x p) = S.cB p := by
  dsimp only [extendColor]
  simp only [↓reduceDIte]

/-- Evaluation of `extendColor` on pole `C` (`poleVert (H.succLeaf x) p`). -/
theorem extendColor_poleVert_y {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') (p : PetersenPoleVert) :
    extendColor S (.poleVert (H.succLeaf x) p) =
      c' (.poleVert (H.pruneNewLeaf hInt x hux huy) p) := by
  dsimp only [extendColor]
  simp only [H.succLeaf_ne_self x, ↓reduceDIte]

/-- Evaluation of `extendColor` on pole `A` (`poleVert (H.succLeaf.symm x) p`). -/
theorem extendColor_poleVert_A {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') (p : PetersenPoleVert) :
    extendColor S (.poleVert (H.succLeaf.symm x) p) = S.cA p := by
  dsimp only [extendColor]
  simp only [H.succLeaf_symm_ne_self x, (H.succLeaf_ne_succLeaf_symm x).symm,
    ↓reduceDIte, ↓reduceIte]

/-- Evaluation of `extendColor` on any pole vertex outside `{x, y, A}`. -/
theorem extendColor_poleVert_other {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') {z : H.Leaf} (hzx : z ≠ x)
    (hzy : z ≠ H.succLeaf x) (hzA : z ≠ H.succLeaf.symm x) (p : PetersenPoleVert) :
    extendColor S (.poleVert z p) =
      c' (.poleVert (H.pruneLiftLeaf hInt x hux huy z hzx hzy) p) := by
  dsimp only [extendColor]
  simp only [hzx, hzy, hzA, ↓reduceDIte, ↓reduceIte]

end ExtendColorEqs

private lemma filter_card_split {α : Type*} [Fintype α]
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    (Finset.univ.filter q).card =
      (Finset.univ.filter fun a ↦ p a ∧ q a).card +
      (Finset.univ.filter fun a ↦ ¬ p a ∧ q a).card := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun a ↦ p a ∧ q a)
      (Finset.univ.filter fun a ↦ ¬ p a ∧ q a) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private lemma filter_card_eq_ite {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (q : α → Prop) [DecidablePred q] :
    (Finset.univ.filter fun a ↦ a = a₀ ∧ q a).card = if q a₀ then 1 else 0 := by
  by_cases h : q a₀
  · have : (Finset.univ.filter fun a ↦ a = a₀ ∧ q a) = {a₀} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨ha, _⟩ ↦ ha, fun ha ↦ ⟨ha, ha ▸ h⟩⟩
    rw [this, Finset.card_singleton, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  · have : (Finset.univ.filter fun a ↦ a = a₀ ∧ q a) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hq⟩; exact h hq
    rw [this, Finset.card_empty, ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)]

private lemma filter_card_ne_bij {α β : Type*} [Fintype α] [Fintype β]
    (p : α → Prop) [DecidablePred p] (q : β → Prop) [DecidablePred q]
    (e : {a : α // p a} ≃ {b : β // q b}) (f : α → Prop) [DecidablePred f]
    (g : β → Prop) [DecidablePred g]
    (hfg : ∀ a : {a : α // p a}, f a.1 ↔ g (e a).1) :
    (Finset.univ.filter fun a ↦ p a ∧ f a).card =
      (Finset.univ.filter fun b ↦ q b ∧ g b).card := by
  refine Finset.card_bij
    (fun a ha ↦ (e ⟨a, (Finset.mem_filter.mp ha).2.1⟩).1)
    (fun a ha ↦ by
      have hm := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e ⟨a, hm.1⟩).2,
        (hfg ⟨a, hm.1⟩).mp hm.2⟩)
    (fun a₁ ha₁ a₂ ha₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp ha₁).2.1
      have h2 := (Finset.mem_filter.mp ha₂).2.1
      exact congrArg Subtype.val (e.injective (Subtype.ext heq)))
    (fun b hb ↦ by
      have hm := (Finset.mem_filter.mp hb).2
      let a := e.symm ⟨b, hm.1⟩
      refine ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, ?_⟩, ?_⟩
      · rw [hfg a, Equiv.apply_symm_apply]; exact hm.2
      · simp [a])

private lemma sum_split_one {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (f : α → ℕ) : (∑ a : α, f a) = f a₀ + ∑ a : {a : α // a ≠ a₀}, f a.1 := by
  have heq : ∑ a : {a : α // a ≠ a₀}, f a.1 = ∑ a ∈ Finset.univ.erase a₀, f a := by
    refine Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [heq, ← Finset.add_sum_erase _ f (Finset.mem_univ a₀)]

/-- `extendColor S` is a balanced vertex colouring of `H.treelikeSnark`. -/
theorem extendColor_isBalanced {H : CubicHalinGraph V D}
    {hInt : 2 ≤ Fintype.card H.InternalVert} {x : H.Leaf} {u : V}
    {hux : H.tree.Adj u x.1} {huy : H.tree.Adj u (H.succLeaf x).1}
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (S : ExtensionSpec H hInt x hux huy c') :
    IsBalancedVertexColoring (extendColor S) := by
  classical
  let H' := H.pruneNearLeaves hInt x hux huy
  let y := H.succLeaf x
  let A := H.succLeaf.symm x
  have hxy : x ≠ y := (H.succLeaf_ne_self x).symm
  have hAx : A ≠ x := H.succLeaf_symm_ne_self x
  have hAy : A ≠ y := (H.succLeaf_ne_succLeaf_symm x).symm
  let A' : H'.Leaf := H.pruneLiftLeaf hInt x hux huy A hAx hAy
  let z' : H'.Leaf := H.pruneNewLeaf hInt x hux huy
  have hAz' : A' ≠ z' := H.pruneLiftLeaf_ne_newLeaf hInt x hux huy A hAx hAy
  have hu_ne_x : u ≠ x.1 := hux.ne
  have hu_ne_y : u ≠ y.1 := huy.ne
  have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  have hz'_val : z'.1.1 = u := H.coe_pruneNewLeaf hInt x hux huy
  let c := extendColor S
  have hc'_bal : IsBalancedVertexColoring c' := (hasVertexColorBisection_iff.mp S.hc').1
  rw [isBalancedVertexColoring_iff]
  have htotal : (Finset.univ.filter fun w : TreelikeVert H ↦ c w = .one).card +
      (Finset.univ.filter fun w : TreelikeVert H ↦ c w = .two).card =
      Fintype.card (TreelikeVert H) := card_filter_one_add_card_filter_two c
  have htotal' : (Finset.univ.filter fun w : TreelikeVert H' ↦ c' w = .one).card +
      (Finset.univ.filter fun w : TreelikeVert H' ↦ c' w = .two).card =
      Fintype.card (TreelikeVert H') := card_filter_one_add_card_filter_two c'
  have hbal' : (Finset.univ.filter fun w : TreelikeVert H' ↦ c' w = .one).card =
      (Finset.univ.filter fun w : TreelikeVert H' ↦ c' w = .two).card :=
    (isBalancedVertexColoring_iff c').mp hc'_bal
  have hcardH : Fintype.card (TreelikeVert H) = Fintype.card (TreelikeVert H') + 12 := by
    have hcard_int := H.card_internalVert_pruneNearLeaves hInt x hux huy
    change Fintype.card H'.InternalVert + 1 = Fintype.card H.InternalVert at hcard_int
    rw [card_treelikeVert, card_treelikeVert, ← hcard_int]; omega
  suffices hone : (Finset.univ.filter fun w : TreelikeVert H ↦ c w = .one).card =
      (Finset.univ.filter fun w : TreelikeVert H' ↦ c' w = .one).card + 6 by
    dsimp only [c] at htotal hone
    omega
  rw [card_filter_treelikeVert, card_filter_treelikeVert]
  let restV := Finset.univ.filter fun v : V ↦
    (v ≠ x.1 ∧ v ≠ y.1 ∧ v ≠ u) ∧ c (.treeVert v) = .one
  have htree_H : (Finset.univ.filter fun v : V ↦ c (.treeVert v) = .one).card =
      (if S.cx = .one then 1 else 0) + (if S.cy = .one then 1 else 0) +
        (if S.cu = .one then 1 else 0) + restV.card := by
    rw [filter_card_split (fun v : V ↦ v = x.1) (fun v ↦ c (.treeVert v) = .one),
      filter_card_eq_ite x.1 (fun v ↦ c (.treeVert v) = .one)]
    rw [filter_card_split (fun v : V ↦ v = y.1) (fun v ↦ v ≠ x.1 ∧ c (.treeVert v) = .one)]
    have hy_ite : (Finset.univ.filter fun v : V ↦
        v = y.1 ∧ v ≠ x.1 ∧ c (.treeVert v) = .one).card = if S.cy = .one then 1 else 0 := by
      have : (Finset.univ.filter fun v : V ↦ v = y.1 ∧ v ≠ x.1 ∧ c (.treeVert v) = .one) =
          Finset.univ.filter fun v : V ↦ v = y.1 ∧ c (.treeVert v) = .one := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ hxy_val.symm, h2⟩⟩
      rw [this, filter_card_eq_ite]; simp only [c, y, extendColor_treeVert_y]
    rw [filter_card_split (fun v : V ↦ v = u)
      (fun v ↦ v ≠ y.1 ∧ v ≠ x.1 ∧ c (.treeVert v) = .one)]
    have hu_ite : (Finset.univ.filter fun v : V ↦
        v = u ∧ v ≠ y.1 ∧ v ≠ x.1 ∧ c (.treeVert v) = .one).card =
        if S.cu = .one then 1 else 0 := by
      have : (Finset.univ.filter fun v : V ↦
          v = u ∧ v ≠ y.1 ∧ v ≠ x.1 ∧ c (.treeVert v) = .one) =
          Finset.univ.filter fun v : V ↦ v = u ∧ c (.treeVert v) = .one := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, _, _, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ hu_ne_y, h1 ▸ hu_ne_x, h2⟩⟩
      rw [this, filter_card_eq_ite]; simp only [c, extendColor_treeVert_u]
    have hrest_eq : (Finset.univ.filter fun v : V ↦
        v ≠ u ∧ v ≠ y.1 ∧ v ≠ x.1 ∧ c (.treeVert v) = .one) = restV := by
      ext v; simp only [restV, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hx_val : c (.treeVert x.1) = S.cx := extendColor_treeVert_x S
    rw [hx_val, hy_ite, hu_ite, hrest_eq]; omega
  have htree_H' : (Finset.univ.filter fun v : H.PrunedVert x ↦ c' (.treeVert v) = .one).card =
      (if c' (.treeVert z'.1) = .one then 1 else 0) + restV.card := by
    rw [filter_card_split (fun v : H.PrunedVert x ↦ v = z'.1) (fun v ↦ c' (.treeVert v) = .one),
      filter_card_eq_ite z'.1 (fun v ↦ c' (.treeVert v) = .one)]
    have hbij : (Finset.univ.filter fun v : H.PrunedVert x ↦
        v ≠ z'.1 ∧ c' (.treeVert v) = .one).card = restV.card := by
      refine filter_card_ne_bij (p := fun v : H.PrunedVert x ↦ v ≠ z'.1)
        (q := fun v : V ↦ v ≠ x.1 ∧ v ≠ y.1 ∧ v ≠ u)
        { toFun := fun v ↦ ⟨v.1.1, v.1.2.1, v.1.2.2, fun h ↦
            v.2 (Subtype.ext (h.trans hz'_val.symm))⟩
          invFun := fun v ↦ ⟨⟨v.1, v.2.1, v.2.2.1⟩, fun h ↦
            v.2.2.2 ((congrArg Subtype.val h).trans hz'_val)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
        (fun v ↦ c' (.treeVert v) = .one) (fun v ↦ c (.treeVert v) = .one) fun v ↦ ?_
      have hvu : v.1.1 ≠ u := fun h ↦ v.2 (Subtype.ext (h.trans hz'_val.symm))
      dsimp only [Equiv.coe_fn_mk]
      rw [show c (.treeVert v.1.1) = c' (.treeVert ⟨v.1.1, v.1.2.1, v.1.2.2⟩) from
        extendColor_treeVert_other S v.1.2.1 v.1.2.2 hvu]
    rw [hbij]
  let fLS (z : H.Leaf) := (if c (.leafSplit z false) = .one then 1 else 0) +
    (if c (.leafSplit z true) = .one then 1 else 0)
  let fLS' (z : H'.Leaf) := (if c' (.leafSplit z false) = .one then 1 else 0) +
    (if c' (.leafSplit z true) = .one then 1 else 0)
  let fP (z : H.Leaf) :=
    (Finset.univ.filter fun p : PetersenPoleVert ↦ c (.poleVert z p) = .one).card
  let fP' (z : H'.Leaf) :=
    (Finset.univ.filter fun p : PetersenPoleVert ↦ c' (.poleVert z p) = .one).card
  have heq_rest_sum : ∀ (g : H.Leaf → ℕ) (g' : H'.Leaf → ℕ),
      (∀ w : {w : H.Leaf // w ≠ x ∧ w ≠ y},
        g w.1 = g' (H.pruneLiftLeaf hInt x hux huy w.1 w.2.1 w.2.2)) →
      (∑ w : {w : H.Leaf // w ≠ x ∧ w ≠ y}, g w.1) =
        ∑ w : {z : H'.Leaf // z ≠ z'}, g' w.1 := by
    intro g g' hgg
    refine Fintype.sum_equiv (H.pruneLeafEquiv hInt x hux huy) _ _ fun w ↦ ?_
    rw [H.coe_pruneLeafEquiv]; exact hgg w
  have hLS_eq : (∑ z : H.Leaf, fLS z) =
      fLS x + fLS y + ∑ w : {w : H.Leaf // w ≠ x ∧ w ≠ y}, fLS w.1 := by
    rw [sum_split_one x fLS]
    have : (∑ z : {z : H.Leaf // z ≠ x}, fLS z.1) =
        fLS y + ∑ w : {w : H.Leaf // w ≠ x ∧ w ≠ y}, fLS w.1 := by
      rw [sum_split_one (⟨y, hxy.symm⟩ : {z : H.Leaf // z ≠ x}) (fun z ↦ fLS z.1)]
      congr 1
      refine Fintype.sum_equiv
        ⟨fun z ↦ ⟨z.1.1, z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩,
         fun w ↦ ⟨⟨w.1, w.2.1⟩, fun h ↦ w.2.2 (congrArg Subtype.val h)⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
    rw [this]; omega
  have hLS'_eq : (∑ z : H'.Leaf, fLS' z) =
      fLS' z' + ∑ w : {w : H.Leaf // w ≠ x ∧ w ≠ y}, fLS w.1 := by
    rw [sum_split_one z' fLS', ← heq_rest_sum fLS fLS']
    intro w
    simp only [fLS, fLS', c, extendColor_leafSplit_other S w.2.1 w.2.2]
  have hfLS_x : fLS x = (if S.cx₁ = .one then 1 else 0) + (if S.cx₂ = .one then 1 else 0) := by
    simp only [fLS, c, extendColor_leafSplit_x_false, extendColor_leafSplit_x_true]
  have hfLS_y : fLS y = (if S.cy₁ = .one then 1 else 0) + (if S.cy₂ = .one then 1 else 0) := by
    simp only [fLS, y, c, extendColor_leafSplit_y_false, extendColor_leafSplit_y_true]
  have hP_eq : (∑ z : H.Leaf, fP z) =
      fP x + fP y + fP A + ∑ w : {w : H.Leaf // w ≠ x ∧ w ≠ y ∧ w ≠ A}, fP w.1 := by
    rw [sum_split_one x fP]
    have h1 : (∑ z : {z : H.Leaf // z ≠ x}, fP z.1) =
        fP y + ∑ w : {w : H.Leaf // w ≠ x ∧ w ≠ y}, fP w.1 := by
      rw [sum_split_one (⟨y, hxy.symm⟩ : {z : H.Leaf // z ≠ x}) (fun z ↦ fP z.1)]
      congr 1
      refine Fintype.sum_equiv
        ⟨fun z ↦ ⟨z.1.1, z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩,
         fun w ↦ ⟨⟨w.1, w.2.1⟩, fun h ↦ w.2.2 (congrArg Subtype.val h)⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
    have h2 : (∑ w : {w : H.Leaf // w ≠ x ∧ w ≠ y}, fP w.1) =
        fP A + ∑ w : {w : H.Leaf // w ≠ x ∧ w ≠ y ∧ w ≠ A}, fP w.1 := by
      rw [sum_split_one (⟨A, hAx, hAy⟩ : {w : H.Leaf // w ≠ x ∧ w ≠ y}) (fun w ↦ fP w.1)]
      congr 1
      refine Fintype.sum_equiv
        ⟨fun w ↦ ⟨w.1.1, w.1.2.1, w.1.2.2, fun h ↦ w.2 (Subtype.ext h)⟩,
         fun w ↦ ⟨⟨w.1, w.2.1, w.2.2.1⟩, fun h ↦ w.2.2.2 (congrArg Subtype.val h)⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
    rw [h1, h2]; omega
  have hP'_eq : (∑ z : H'.Leaf, fP' z) =
      fP' z' + fP' A' + ∑ w : {w : H.Leaf // w ≠ x ∧ w ≠ y ∧ w ≠ A}, fP w.1 := by
    rw [sum_split_one z' fP',
      sum_split_one (⟨A', hAz'⟩ : {z : H'.Leaf // z ≠ z'}) (fun z ↦ fP' z.1)]
    have htail : (∑ w : {z : {z : H'.Leaf // z ≠ z'} // z ≠ ⟨A', hAz'⟩}, fP' w.1.1) =
        ∑ w : {w : H.Leaf // w ≠ x ∧ w ≠ y ∧ w ≠ A}, fP w.1 := by
      let eqv : {w : H.Leaf // w ≠ x ∧ w ≠ y ∧ w ≠ A} ≃
          {z : {z : H'.Leaf // z ≠ z'} // z ≠ ⟨A', hAz'⟩} :=
        { toFun := fun w ↦ ⟨H.pruneLeafEquiv hInt x hux huy ⟨w.1, w.2.1, w.2.2.1⟩, fun h ↦
            w.2.2.2 <| Subtype.ext <| by
              have heq : (H.pruneLeafEquiv hInt x hux huy ⟨w.1, w.2.1, w.2.2.1⟩).1 = A' :=
                congrArg Subtype.val h
              rw [H.coe_pruneLeafEquiv] at heq
              calc w.1.1 = ((H.pruneLiftLeaf hInt x hux huy w.1 w.2.1 w.2.2.1).1 : V) :=
                    (H.coe_pruneLiftLeaf hInt x hux huy w.1 w.2.1 w.2.2.1).symm
                _ = (A'.1 : V) := congrArg (fun l : H'.Leaf ↦ (l.1 : V)) heq
                _ = A.1 := H.coe_pruneLiftLeaf hInt x hux huy A hAx hAy⟩
          invFun := fun z ↦
            let w := (H.pruneLeafEquiv hInt x hux huy).symm z.1
            ⟨w.1, w.2.1, w.2.2, fun h ↦ z.2 <| Subtype.ext <| Subtype.ext <| by
              have hpt := H.coe_pruneLiftLeaf hInt x hux huy w.1 w.2.1 w.2.2
              have hw1 : (H.pruneLeafEquiv hInt x hux huy w).1 = z.1.1 :=
                congrArg Subtype.val ((H.pruneLeafEquiv hInt x hux huy).apply_symm_apply z.1)
              rw [H.coe_pruneLeafEquiv] at hw1
              have hval : (z.1.1.1 : V) = (A'.1 : V) := by
                rw [← hw1, hpt, h, H.coe_pruneLiftLeaf hInt x hux huy A hAx hAy]
              exact Subtype.ext hval⟩
          left_inv := fun w ↦ by simp
          right_inv := fun z ↦ by simp }
      symm
      refine Fintype.sum_equiv eqv _ _ fun w ↦ ?_
      have hlift_eq : (eqv w).1.1 = H.pruneLiftLeaf hInt x hux huy w.1 w.2.1 w.2.2.1 :=
        H.coe_pruneLeafEquiv hInt x hux huy ⟨w.1, w.2.1, w.2.2.1⟩
      simp only [fP, fP', c, hlift_eq, extendColor_poleVert_other S w.2.1 w.2.2.1 w.2.2.2]
    rw [htail, add_assoc]
  have hfP_x : fP x = (Finset.univ.filter fun p : PetersenPoleVert ↦ S.cB p = .one).card := by
    simp only [fP, c, extendColor_poleVert_x]
  have hfP_y : fP y = fP' z' := by
    simp only [fP, fP', y, z', c, extendColor_poleVert_y]
  have hfP_A : fP A = (Finset.univ.filter fun p : PetersenPoleVert ↦ S.cA p = .one).card := by
    simp only [fP, A, c, extendColor_poleVert_A]
  have hbal : (if S.cu = .one then 1 else 0) + (if S.cx = .one then 1 else 0) +
      (if S.cy = .one then 1 else 0) + (if S.cx₁ = .one then 1 else 0) +
      (if S.cx₂ = .one then 1 else 0) + (if S.cy₁ = .one then 1 else 0) +
      (if S.cy₂ = .one then 1 else 0) + fP x + fP A =
      (if c' (.treeVert z'.1) = .one then 1 else 0) + fLS' z' + fP' A' + 6 := by
    rw [hfP_x, hfP_A]
    dsimp only [fLS', fP', z', A', A]
    have hbal0 := S.hbal_one
    omega
  dsimp only [fLS, fLS', fP, fP'] at htree_H htree_H' hLS_eq hLS'_eq hfLS_x hfLS_y hP_eq hP'_eq
  dsimp only [fLS, fLS', fP, fP'] at hfP_y hbal
  change (Finset.univ.filter fun v : V ↦ c (.treeVert v) = .one).card +
      ∑ z : H.Leaf, ((if c (.leafSplit z false) = .one then 1 else 0) +
        (if c (.leafSplit z true) = .one then 1 else 0)) +
      ∑ z : H.Leaf,
        (Finset.univ.filter fun p : PetersenPoleVert ↦ c (.poleVert z p) = .one).card =
    (Finset.univ.filter fun v : H.PrunedVert x ↦ c' (.treeVert v) = .one).card +
      ∑ z : H'.Leaf, ((if c' (.leafSplit z false) = .one then 1 else 0) +
        (if c' (.leafSplit z true) = .one then 1 else 0)) +
      ∑ z : H'.Leaf,
        (Finset.univ.filter fun p : PetersenPoleVert ↦ c' (.poleVert z p) = .one).card + 6
  rw [htree_H, htree_H', hLS_eq, hLS'_eq, hfLS_x, hfLS_y, hP_eq, hP'_eq, hfP_y]
  omega

end ExtensionSpecBase

end Papers.arxiv_2102_07667
