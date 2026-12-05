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

public import Papers.arxiv_2102_07667.ExtensionSpec

/-!
# Inductive Step (`Cases I–V`) for Treelike Snarks

This module formalizes the inductive reduction step in the proof of Theorem 1 (``) of Jean Paul
Zerafa, *"Ban–Linial's Conjecture and treelike snarks"*, `arXiv:2102.07667`
(`Manuscript.tex`, lines 131–171, Figure 6 `biggersmaller.pdf`): given a cubic Halin graph `H`
with at least `2` internal vertices, clockwise near leaves `x` and `y = H.succLeaf x` with common
parent `u`, and a $2$-bisection of the smaller treelike snark associated to `H.pruneNearLeaves`,
Cases I–V construct a $2$-bisection of `H.treelikeSnark`.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07667

open SimpleGraph

universe u v

section InductionCases

variable {V : Type u} {D : Type v}
  [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Swapping `VertexColor.one` and `VertexColor.two` preserves `HasVertexColorBisection`. -/
theorem hasVertexColorBisection_swap_comp {W : Type*} [Fintype W] {G : SimpleGraph W}
    {k : ℕ} {c : W → VertexColor} (hc : HasVertexColorBisection G k c) :
    HasVertexColorBisection G k (VertexColor.swap ∘ c) := by
  classical
  rw [hasVertexColorBisection_iff] at hc ⊢
  refine ⟨?_, ?_⟩
  · rw [isBalancedVertexColoring_iff] at *
    have h1 : (Finset.univ.filter fun v ↦ (VertexColor.swap ∘ c) v = .one) =
        Finset.univ.filter fun v ↦ c v = .two := by ext v; simp
    have h2 : (Finset.univ.filter fun v ↦ (VertexColor.swap ∘ c) v = .two) =
        Finset.univ.filter fun v ↦ c v = .one := by ext v; simp
    rw [h1, h2]; exact hc.1.symm
  · rw [isVertexColorMonoBounded_iff] at *
    intro col
    have heq : {v : W | (VertexColor.swap ∘ c) v = col} = {v : W | c v = col.swap} := by
      ext v; cases col <;> simp
    rw [heq]; exact hc.2 col.swap

private inductive SimplePoleScheme : Type
  | allBal (col : VertexColor)
  | ijBal (side : PoleSide) (i j : VertexColor)
  | unbal (d : PetersenDangling) (maj : VertexColor)
  deriving DecidableEq

private def SimplePoleScheme.eval : SimplePoleScheme → PetersenPoleVert → VertexColor
  | .allBal col => allBalancedPoleColoring col
  | .ijBal side i j => ijBalancedPoleColoring side i j
  | .unbal d maj => unbalancedPoleColoring d maj

private def SimplePoleScheme.endColor : SimplePoleScheme → PetersenDangling → VertexColor
  | .allBal col, _ => col
  | .ijBal _ i _, .l₁ => i
  | .ijBal _ i _, .l₂ => i.swap
  | .ijBal _ _ j, .r₁ => j
  | .ijBal _ _ j, .r₂ => j.swap
  | .unbal d₀ maj, d => if d = d₀ then maj.swap else maj

private def SimplePoleScheme.hasSameNb : SimplePoleScheme → PetersenDangling → Bool
  | .allBal _, _ => false
  | .ijBal side _ _, .l₁ => side == .left
  | .ijBal side _ _, .l₂ => side == .left
  | .ijBal side _ _, .r₁ => side == .right
  | .ijBal side _ _, .r₂ => side == .right
  | .unbal d₀ _, .l₁ => d₀ == .r₁ || d₀ == .r₂
  | .unbal d₀ _, .l₂ => d₀ == .r₁ || d₀ == .r₂
  | .unbal d₀ _, .r₁ => d₀ == .l₁ || d₀ == .l₂
  | .unbal d₀ _, .r₂ => d₀ == .l₁ || d₀ == .l₂

private def SimplePoleScheme.oneCount : SimplePoleScheme → ℕ
  | .allBal _ => 4
  | .ijBal _ _ _ => 4
  | .unbal _ maj => if maj = .one then 5 else 3

private lemma SimplePoleScheme.mono (s : SimplePoleScheme) : HasPoleMonochromaticProp s.eval := by
  cases s with
  | allBal col => exact hasPoleMonochromaticProp_allBalancedPoleColoring col
  | ijBal side i j => exact hasPoleMonochromaticProp_ijBalancedPoleColoring side i j
  | unbal d maj => exact hasPoleMonochromaticProp_unbalancedPoleColoring d maj

private lemma SimplePoleScheme.card_one (s : SimplePoleScheme) :
    (Finset.univ.filter fun p : PetersenPoleVert ↦ s.eval p = .one).card = s.oneCount := by
  cases s with
  | allBal col => exact card_filter_allBalancedPoleColoring col .one
  | ijBal side i j => exact card_filter_ijBalancedPoleColoring side i j .one
  | unbal d maj =>
    cases maj
    · exact card_filter_unbalancedPoleColoring d .one .one
    · exact card_filter_unbalancedPoleColoring d .two .one

private lemma SimplePoleScheme.eval_l1 (s : SimplePoleScheme) : s.eval .l₁ = s.endColor .l₁ := by
  cases s <;> simp [SimplePoleScheme.eval, SimplePoleScheme.endColor, eq_comm]

private lemma SimplePoleScheme.eval_l2 (s : SimplePoleScheme) : s.eval .l₂ = s.endColor .l₂ := by
  cases s <;> simp [SimplePoleScheme.eval, SimplePoleScheme.endColor, eq_comm]

private lemma SimplePoleScheme.eval_r1 (s : SimplePoleScheme) : s.eval .r₁ = s.endColor .r₁ := by
  cases s <;> simp [SimplePoleScheme.eval, SimplePoleScheme.endColor, eq_comm]

private lemma SimplePoleScheme.eval_r2 (s : SimplePoleScheme) : s.eval .r₂ = s.endColor .r₂ := by
  cases s <;> simp [SimplePoleScheme.eval, SimplePoleScheme.endColor, eq_comm]

private lemma SimplePoleScheme.not_same_l1 (s : SimplePoleScheme)
    (h : s.hasSameNb .l₁ = false) : ¬ HasInternalSameNeighbor s.eval .l₁ := by
  cases s <;> simp_all [SimplePoleScheme.eval, SimplePoleScheme.hasSameNb]

private lemma SimplePoleScheme.not_same_l2 (s : SimplePoleScheme)
    (h : s.hasSameNb .l₂ = false) : ¬ HasInternalSameNeighbor s.eval .l₂ := by
  cases s <;> simp_all [SimplePoleScheme.eval, SimplePoleScheme.hasSameNb]

private lemma SimplePoleScheme.not_same_r1 (s : SimplePoleScheme)
    (h : s.hasSameNb .r₁ = false) : ¬ HasInternalSameNeighbor s.eval .r₁ := by
  cases s <;> simp_all [SimplePoleScheme.eval, SimplePoleScheme.hasSameNb]

private lemma SimplePoleScheme.not_same_r2 (s : SimplePoleScheme)
    (h : s.hasSameNb .r₂ = false) : ¬ HasInternalSameNeighbor s.eval .r₂ := by
  cases s <;> simp_all [SimplePoleScheme.eval, SimplePoleScheme.hasSameNb]

private lemma card_filter_one_of_isBalanced {f : PetersenPoleVert → VertexColor}
    (hf : IsBalancedVertexColoring f) :
    (Finset.univ.filter fun p : PetersenPoleVert ↦ f p = .one).card = 4 := by
  have h1 := (isBalancedVertexColoring_iff f).mp hf
  have h2 := card_filter_one_add_card_filter_two f
  rw [card_petersenPoleVert] at h2
  omega

private lemma ne_of_at_most_one_two {α : Type*} {G : SimpleGraph α} {c : α → VertexColor}
    (hmono : ∀ u v w : α, c u = c v → c u = c w → G.Adj u v → G.Adj u w → v = w)
    {u v w : α} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    ¬ (c u = c v ∧ c u = c w) :=
  fun ⟨h1, h2⟩ ↦ hvw (hmono u v w h1 h2 huv huw)

private lemma pruned_local_constraints {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    (a₁ a₂ c₁ c₂ z₁ z₂ zc vc : VertexColor)
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = a₁)
    (ha₂ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₂) = a₂)
    (hc₁ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) = c₁)
    (hc₂ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) = c₂)
    (hz₁ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = z₁)
    (hz₂ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = z₂)
    (hzc : c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = zc)
    (hvc : c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
      H.pruneThirdNeighbor_ne_leaf x hux huy,
      H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) = vc) :
    let A' := H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm
    let z' := H.pruneNewLeaf hInt x hux huy
    let cA₀ : PetersenPoleVert → VertexColor := fun p ↦ c' (.poleVert A' p)
    let cC₀ : PetersenPoleVert → VertexColor := fun p ↦ c' (.poleVert z' p)
    HasPoleMonochromaticProp cA₀ ∧
    (a₁ = z₁ → ¬ HasInternalSameNeighbor cA₀ .r₁) ∧
    (a₂ = z₂ → ¬ HasInternalSameNeighbor cA₀ .r₂) ∧
    (c₁ = z₁ → ¬ HasInternalSameNeighbor cC₀ .l₁) ∧
    (c₂ = z₂ → ¬ HasInternalSameNeighbor cC₀ .l₂) ∧
    (¬ (z₁ = a₁ ∧ z₁ = c₁) ∧ ¬ (z₁ = zc ∧ z₁ = a₁) ∧ ¬ (z₁ = zc ∧ z₁ = c₁) ∧
     ¬ (z₂ = a₂ ∧ z₂ = c₂) ∧ ¬ (z₂ = zc ∧ z₂ = a₂) ∧ ¬ (z₂ = zc ∧ z₂ = c₂) ∧
     ¬ (zc = z₁ ∧ zc = z₂) ∧ ¬ (zc = vc ∧ zc = z₁) ∧ ¬ (zc = vc ∧ zc = z₂)) := by
  intro A' z' cA₀ cC₀
  let H' := H.pruneNearLeaves hInt x hux huy
  have hc'_loc := (isVertexColorMonoBounded_two_treelikeSnark_iff H' c').mp
    (hasVertexColorBisection_iff.mp hc').2
  have hmono : ∀ w₁ w₂ w₃ : TreelikeVert H', c' w₁ = c' w₂ → c' w₁ = c' w₃ →
      H'.treelikeSnark.Adj w₁ w₂ → H'.treelikeSnark.Adj w₁ w₃ → w₂ = w₃ := by
    intro w₁ w₂ w₃ h12 h13 ha12 ha13
    cases w₁ with
    | treeVert w => exact hc'_loc.1 w w₂ w₃ h12 h13 ha12 ha13
    | leafSplit q b => exact hc'_loc.2.1 q b w₂ w₃ h12 h13 ha12 ha13
    | poleVert q p =>
      exact (isVertexColorMonoBounded_two_iff.mp
        ((isVertexColorMonoBounded_two_treelikeSnark_iff H' c').mpr hc'_loc))
        (.poleVert q p) w₂ w₃ h12 h13 ha12 ha13
  let v' : H.PrunedVert x := ⟨H.pruneThirdNeighbor x hux huy,
    H.pruneThirdNeighbor_ne_leaf x hux huy, H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩
  have hAz' : A' ≠ z' := H.pruneLiftLeaf_ne_newLeaf hInt x hux huy (H.succLeaf.symm x)
    (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm
  have hsuccA' : H'.succLeaf A' = z' := H.succLeaf_pruneNearLeaves_pred hInt x hux huy
  have adj_zv : H'.treelikeSnark.Adj (.treeVert z'.1) (.treeVert v') :=
    (treelikeSnark_adj_treeVert_treeVert H' z'.1 v').mpr
      ((H.tree_pruneNearLeaves_adj_newLeaf_iff hInt x hux huy v').mpr rfl)
  have adj_zz1 : H'.treelikeSnark.Adj (.treeVert z'.1) (.leafSplit z' false) :=
    (treelikeSnark_adj_treeVert_leafSplit H' z'.1 z' false).mpr rfl
  have adj_zz2 : H'.treelikeSnark.Adj (.treeVert z'.1) (.leafSplit z' true) :=
    (treelikeSnark_adj_treeVert_leafSplit H' z'.1 z' true).mpr rfl
  have adj_z1z : H'.treelikeSnark.Adj (.leafSplit z' false) (.treeVert z'.1) :=
    (treelikeSnark_adj_leafSplit_treeVert H' z' false z'.1).mpr rfl
  have adj_z1c1 : H'.treelikeSnark.Adj (.leafSplit z' false) (.poleVert z' .l₁) :=
    (treelikeSnark_adj_leafSplit_false_poleVert H' z' z' .l₁).mpr (Or.inl ⟨rfl, rfl⟩)
  have adj_z1a1 : H'.treelikeSnark.Adj (.leafSplit z' false) (.poleVert A' .r₁) :=
    (treelikeSnark_adj_leafSplit_false_poleVert H' z' A' .r₁).mpr (Or.inr ⟨hsuccA', rfl⟩)
  have adj_z2z : H'.treelikeSnark.Adj (.leafSplit z' true) (.treeVert z'.1) :=
    (treelikeSnark_adj_leafSplit_treeVert H' z' true z'.1).mpr rfl
  have adj_z2c2 : H'.treelikeSnark.Adj (.leafSplit z' true) (.poleVert z' .l₂) :=
    (treelikeSnark_adj_leafSplit_true_poleVert H' z' z' .l₂).mpr (Or.inl ⟨rfl, rfl⟩)
  have adj_z2a2 : H'.treelikeSnark.Adj (.leafSplit z' true) (.poleVert A' .r₂) :=
    (treelikeSnark_adj_leafSplit_true_poleVert H' z' A' .r₂).mpr (Or.inr ⟨hsuccA', rfl⟩)
  refine ⟨hc'_loc.2.2.1 A', ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact (hc'_loc.2.2.2 A').2.2.1 (by rw [hsuccA']; exact ha₁.trans (h.trans hz₁.symm))
  · intro h; exact (hc'_loc.2.2.2 A').2.2.2 (by rw [hsuccA']; exact ha₂.trans (h.trans hz₂.symm))
  · intro h; exact (hc'_loc.2.2.2 z').1 (hc₁.trans (h.trans hz₁.symm))
  · intro h; exact (hc'_loc.2.2.2 z').2.1 (hc₂.trans (h.trans hz₂.symm))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hz₁, ← ha₁, ← hc₁]
      exact ne_of_at_most_one_two hmono adj_z1a1 adj_z1c1
        (fun h ↦ hAz' (TreelikeVert.poleVert.inj h).1)
    · rw [← hz₁, ← hzc, ← ha₁]
      exact ne_of_at_most_one_two hmono adj_z1z adj_z1a1 (by simp)
    · rw [← hz₁, ← hzc, ← hc₁]
      exact ne_of_at_most_one_two hmono adj_z1z adj_z1c1 (by simp)
    · rw [← hz₂, ← ha₂, ← hc₂]
      exact ne_of_at_most_one_two hmono adj_z2a2 adj_z2c2
        (fun h ↦ hAz' (TreelikeVert.poleVert.inj h).1)
    · rw [← hz₂, ← hzc, ← ha₂]
      exact ne_of_at_most_one_two hmono adj_z2z adj_z2a2 (by simp)
    · rw [← hz₂, ← hzc, ← hc₂]
      exact ne_of_at_most_one_two hmono adj_z2z adj_z2c2 (by simp)
    · rw [← hzc, ← hz₁, ← hz₂]
      exact ne_of_at_most_one_two hmono adj_zz1 adj_zz2 (by simp)
    · rw [← hzc, ← hvc, ← hz₁]
      exact ne_of_at_most_one_two hmono adj_zv adj_zz1 (by simp)
    · rw [← hzc, ← hvc, ← hz₂]
      exact ne_of_at_most_one_two hmono adj_zv adj_zz2 (by simp)

private lemma hasKBisection_of_scheme_aux {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    {a₁ a₂ c₁ c₂ z₁ z₂ zc vc : VertexColor}
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = a₁)
    (ha₂ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₂) = a₂)
    (hc₁ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) = c₁)
    (hc₂ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) = c₂)
    (hz₁ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = z₁)
    (hz₂ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = z₂)
    (hzc : c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = zc)
    (hvc : c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
      H.pruneThirdNeighbor_ne_leaf x hux huy,
      H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) = vc)
    (cu cx cy cx₁ cx₂ cy₁ cy₂ : VertexColor) (s : SimplePoleScheme)
    (hA1 : (a₁ = cx₁ → a₁ = z₁) ∨ ¬ HasInternalSameNeighbor (fun p ↦ c' (.poleVert
      (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x) (H.succLeaf_symm_ne_self x)
        (H.succLeaf_ne_succLeaf_symm x).symm) p)) .r₁)
    (hA2 : (a₂ = cx₂ → a₂ = z₂) ∨ ¬ HasInternalSameNeighbor (fun p ↦ c' (.poleVert
      (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x) (H.succLeaf_symm_ne_self x)
        (H.succLeaf_ne_succLeaf_symm x).symm) p)) .r₂)
    (hC1 : cy₁ = c₁ → c₁ = z₁) (hC2 : cy₂ = c₂ → c₂ = z₂)
    (hs_l1 : s.endColor .l₁ = cx₁ → s.hasSameNb .l₁ = false)
    (hs_l2 : s.endColor .l₂ = cx₂ → s.hasSameNb .l₂ = false)
    (hs_r1 : s.endColor .r₁ = cy₁ → s.hasSameNb .r₁ = false)
    (hs_r2 : s.endColor .r₂ = cy₂ → s.hasSameNb .r₂ = false)
    (hu_ne_v : cu ≠ vc)
    (hu_one : (cu = cx ∧ cu ≠ cy) ∨ (cu ≠ cx ∧ cu = cy) ∨ (cu ≠ cx ∧ cu ≠ cy))
    (hx_one : (cx = cu ∧ cx ≠ cx₁ ∧ cx ≠ cx₂) ∨
      (cx ≠ cu ∧ ((cx = cx₁ ∧ cx ≠ cx₂) ∨ (cx ≠ cx₁ ∧ cx = cx₂))) ∨
      (cx ≠ cu ∧ cx ≠ cx₁ ∧ cx ≠ cx₂))
    (hy_one : (cy = cu ∧ cy ≠ cy₁ ∧ cy ≠ cy₂) ∨
      (cy ≠ cu ∧ ((cy = cy₁ ∧ cy ≠ cy₂) ∨ (cy ≠ cy₁ ∧ cy = cy₂))) ∨
      (cy ≠ cu ∧ cy ≠ cy₁ ∧ cy ≠ cy₂))
    (hx₁_one : (cx₁ = cx ∧ cx₁ ≠ a₁ ∧ cx₁ ≠ s.endColor .l₁) ∨
      (cx₁ ≠ cx ∧ ((cx₁ = a₁ ∧ cx₁ ≠ s.endColor .l₁) ∨
        (cx₁ ≠ a₁ ∧ cx₁ = s.endColor .l₁))) ∨
      (cx₁ ≠ cx ∧ cx₁ ≠ a₁ ∧ cx₁ ≠ s.endColor .l₁))
    (hx₂_one : (cx₂ = cx ∧ cx₂ ≠ a₂ ∧ cx₂ ≠ s.endColor .l₂) ∨
      (cx₂ ≠ cx ∧ ((cx₂ = a₂ ∧ cx₂ ≠ s.endColor .l₂) ∨
        (cx₂ ≠ a₂ ∧ cx₂ = s.endColor .l₂))) ∨
      (cx₂ ≠ cx ∧ cx₂ ≠ a₂ ∧ cx₂ ≠ s.endColor .l₂))
    (hy₁_one : (cy₁ = cy ∧ cy₁ ≠ s.endColor .r₁ ∧ cy₁ ≠ c₁) ∨
      (cy₁ ≠ cy ∧ ((cy₁ = s.endColor .r₁ ∧ cy₁ ≠ c₁) ∨
        (cy₁ ≠ s.endColor .r₁ ∧ cy₁ = c₁))) ∨
      (cy₁ ≠ cy ∧ cy₁ ≠ s.endColor .r₁ ∧ cy₁ ≠ c₁))
    (hy₂_one : (cy₂ = cy ∧ cy₂ ≠ s.endColor .r₂ ∧ cy₂ ≠ c₂) ∨
      (cy₂ ≠ cy ∧ ((cy₂ = s.endColor .r₂ ∧ cy₂ ≠ c₂) ∨
        (cy₂ ≠ s.endColor .r₂ ∧ cy₂ = c₂))) ∨
      (cy₂ ≠ cy ∧ cy₂ ≠ s.endColor .r₂ ∧ cy₂ ≠ c₂))
    (hbal : (if cu = .one then 1 else 0) + (if cx = .one then 1 else 0) +
      (if cy = .one then 1 else 0) + (if cx₁ = .one then 1 else 0) +
      (if cx₂ = .one then 1 else 0) + (if cy₁ = .one then 1 else 0) +
      (if cy₂ = .one then 1 else 0) + s.oneCount =
      (if zc = .one then 1 else 0) + (if z₁ = .one then 1 else 0) +
      (if z₂ = .one then 1 else 0) + 6) :
    H.treelikeSnark.HasKBisection 2 := by
  have hc'_loc := (isVertexColorMonoBounded_two_treelikeSnark_iff
    (H.pruneNearLeaves hInt x hux huy) c').mp (hasVertexColorBisection_iff.mp hc').2
  obtain ⟨_, hAr1_loc, hAr2_loc, hCl1_loc, hCl2_loc, _⟩ :=
    pruned_local_constraints hInt x hux huy hc' a₁ a₂ c₁ c₂ z₁ z₂ zc vc
      ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
  let A' := H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
    (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm
  refine treelikeSnark_hasKBisection_of_spec
    { cu := cu, cx := cx, cy := cy, cx₁ := cx₁, cx₂ := cx₂, cy₁ := cy₁, cy₂ := cy₂
      cA := fun p ↦ c' (.poleVert A' p), cB := s.eval, hc' := hc'
      hcA_eq := fun _ _ _ ↦ rfl
      hcA_mono := hc'_loc.2.2.1 A'
      hcA_l1 := (hc'_loc.2.2.2 A').1
      hcA_l2 := (hc'_loc.2.2.2 A').2.1
      hcA_r1 := fun h ↦ hA1.elim (fun f ↦ hAr1_loc (f (ha₁.symm.trans h))) id
      hcA_r2 := fun h ↦ hA2.elim (fun f ↦ hAr2_loc (f (ha₂.symm.trans h))) id
      hcB_mono := s.mono
      hcB_l1 := fun h ↦ s.not_same_l1 (hs_l1 (s.eval_l1.symm.trans h))
      hcB_l2 := fun h ↦ s.not_same_l2 (hs_l2 (s.eval_l2.symm.trans h))
      hcB_r1 := fun h ↦ s.not_same_r1 (hs_r1 (s.eval_r1.symm.trans h))
      hcB_r2 := fun h ↦ s.not_same_r2 (hs_r2 (s.eval_r2.symm.trans h))
      hcC_r1 := fun h ↦ hCl1_loc (hC1 (h.trans hc₁))
      hcC_r2 := fun h ↦ hCl2_loc (hC2 (h.trans hc₂))
      hu_ne_v := by rw [hvc]; exact hu_ne_v
      hu_at_most_one := hu_one, hx_at_most_one := hx_one, hy_at_most_one := hy_one
      hx₁_at_most_one := by rw [ha₁, s.eval_l1]; exact hx₁_one
      hx₂_at_most_one := by rw [ha₂, s.eval_l2]; exact hx₂_one
      hy₁_at_most_one := by rw [hc₁, s.eval_r1]; exact hy₁_one
      hy₂_at_most_one := by rw [hc₂, s.eval_r2]; exact hy₂_one
      hbal_one := by dsimp only [A']; rw [hzc, hz₁, hz₂, s.card_one]; omega }

private lemma hasKBisection_of_scheme {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    {a₁ a₂ c₁ c₂ z₁ z₂ zc vc : VertexColor}
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = a₁)
    (ha₂ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₂) = a₂)
    (hc₁ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) = c₁)
    (hc₂ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) = c₂)
    (hz₁ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = z₁)
    (hz₂ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = z₂)
    (hzc : c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = zc)
    (hvc : c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
      H.pruneThirdNeighbor_ne_leaf x hux huy,
      H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) = vc)
    (cu cx cy cx₁ cx₂ cy₁ cy₂ : VertexColor) (s : SimplePoleScheme)
    (hA1 : a₁ = cx₁ → a₁ = z₁ := by decide) (hA2 : a₂ = cx₂ → a₂ = z₂ := by decide)
    (hC1 : cy₁ = c₁ → c₁ = z₁ := by decide) (hC2 : cy₂ = c₂ → c₂ = z₂ := by decide)
    (hs_l1 : s.endColor .l₁ = cx₁ → s.hasSameNb .l₁ = false := by decide)
    (hs_l2 : s.endColor .l₂ = cx₂ → s.hasSameNb .l₂ = false := by decide)
    (hs_r1 : s.endColor .r₁ = cy₁ → s.hasSameNb .r₁ = false := by decide)
    (hs_r2 : s.endColor .r₂ = cy₂ → s.hasSameNb .r₂ = false := by decide)
    (hu_ne_v : cu ≠ vc := by decide)
    (hu_one : (cu = cx ∧ cu ≠ cy) ∨ (cu ≠ cx ∧ cu = cy) ∨ (cu ≠ cx ∧ cu ≠ cy) := by decide)
    (hx_one : (cx = cu ∧ cx ≠ cx₁ ∧ cx ≠ cx₂) ∨
      (cx ≠ cu ∧ ((cx = cx₁ ∧ cx ≠ cx₂) ∨ (cx ≠ cx₁ ∧ cx = cx₂))) ∨
      (cx ≠ cu ∧ cx ≠ cx₁ ∧ cx ≠ cx₂) := by decide)
    (hy_one : (cy = cu ∧ cy ≠ cy₁ ∧ cy ≠ cy₂) ∨
      (cy ≠ cu ∧ ((cy = cy₁ ∧ cy ≠ cy₂) ∨ (cy ≠ cy₁ ∧ cy = cy₂))) ∨
      (cy ≠ cu ∧ cy ≠ cy₁ ∧ cy ≠ cy₂) := by decide)
    (hx₁_one : (cx₁ = cx ∧ cx₁ ≠ a₁ ∧ cx₁ ≠ s.endColor .l₁) ∨
      (cx₁ ≠ cx ∧ ((cx₁ = a₁ ∧ cx₁ ≠ s.endColor .l₁) ∨
        (cx₁ ≠ a₁ ∧ cx₁ = s.endColor .l₁))) ∨
      (cx₁ ≠ cx ∧ cx₁ ≠ a₁ ∧ cx₁ ≠ s.endColor .l₁) := by decide)
    (hx₂_one : (cx₂ = cx ∧ cx₂ ≠ a₂ ∧ cx₂ ≠ s.endColor .l₂) ∨
      (cx₂ ≠ cx ∧ ((cx₂ = a₂ ∧ cx₂ ≠ s.endColor .l₂) ∨
        (cx₂ ≠ a₂ ∧ cx₂ = s.endColor .l₂))) ∨
      (cx₂ ≠ cx ∧ cx₂ ≠ a₂ ∧ cx₂ ≠ s.endColor .l₂) := by decide)
    (hy₁_one : (cy₁ = cy ∧ cy₁ ≠ s.endColor .r₁ ∧ cy₁ ≠ c₁) ∨
      (cy₁ ≠ cy ∧ ((cy₁ = s.endColor .r₁ ∧ cy₁ ≠ c₁) ∨
        (cy₁ ≠ s.endColor .r₁ ∧ cy₁ = c₁))) ∨
      (cy₁ ≠ cy ∧ cy₁ ≠ s.endColor .r₁ ∧ cy₁ ≠ c₁) := by decide)
    (hy₂_one : (cy₂ = cy ∧ cy₂ ≠ s.endColor .r₂ ∧ cy₂ ≠ c₂) ∨
      (cy₂ ≠ cy ∧ ((cy₂ = s.endColor .r₂ ∧ cy₂ ≠ c₂) ∨
        (cy₂ ≠ s.endColor .r₂ ∧ cy₂ = c₂))) ∨
      (cy₂ ≠ cy ∧ cy₂ ≠ s.endColor .r₂ ∧ cy₂ ≠ c₂) := by decide)
    (hbal : (if cu = .one then 1 else 0) + (if cx = .one then 1 else 0) +
      (if cy = .one then 1 else 0) + (if cx₁ = .one then 1 else 0) +
      (if cx₂ = .one then 1 else 0) + (if cy₁ = .one then 1 else 0) +
      (if cy₂ = .one then 1 else 0) + s.oneCount =
      (if zc = .one then 1 else 0) + (if z₁ = .one then 1 else 0) +
      (if z₂ = .one then 1 else 0) + 6 := by decide) :
    H.treelikeSnark.HasKBisection 2 :=
  hasKBisection_of_scheme_aux hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
    cu cx cy cx₁ cx₂ cy₁ cy₂ s (Or.inl hA1) (Or.inl hA2) hC1 hC2
    hs_l1 hs_l2 hs_r1 hs_r2 hu_ne_v hu_one hx_one hy_one hx₁_one hx₂_one hy₁_one hy₂_one hbal

private lemma hasKBisection_of_scheme_r1 {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    {a₁ a₂ c₁ c₂ z₁ z₂ zc vc : VertexColor}
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = a₁)
    (ha₂ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₂) = a₂)
    (hc₁ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) = c₁)
    (hc₂ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) = c₂)
    (hz₁ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = z₁)
    (hz₂ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = z₂)
    (hzc : c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = zc)
    (hvc : c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
      H.pruneThirdNeighbor_ne_leaf x hux huy,
      H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) = vc)
    (cu cx cy cx₁ cx₂ cy₁ cy₂ : VertexColor) (s : SimplePoleScheme)
    (hin : ¬ HasInternalSameNeighbor (fun p ↦ c' (.poleVert
      (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x) (H.succLeaf_symm_ne_self x)
        (H.succLeaf_ne_succLeaf_symm x).symm) p)) .r₁)
    (hA2 : a₂ = cx₂ → a₂ = z₂ := by decide)
    (hC1 : cy₁ = c₁ → c₁ = z₁ := by decide) (hC2 : cy₂ = c₂ → c₂ = z₂ := by decide)
    (hs_l1 : s.endColor .l₁ = cx₁ → s.hasSameNb .l₁ = false := by decide)
    (hs_l2 : s.endColor .l₂ = cx₂ → s.hasSameNb .l₂ = false := by decide)
    (hs_r1 : s.endColor .r₁ = cy₁ → s.hasSameNb .r₁ = false := by decide)
    (hs_r2 : s.endColor .r₂ = cy₂ → s.hasSameNb .r₂ = false := by decide)
    (hu_ne_v : cu ≠ vc := by decide)
    (hu_one : (cu = cx ∧ cu ≠ cy) ∨ (cu ≠ cx ∧ cu = cy) ∨ (cu ≠ cx ∧ cu ≠ cy) := by decide)
    (hx_one : (cx = cu ∧ cx ≠ cx₁ ∧ cx ≠ cx₂) ∨
      (cx ≠ cu ∧ ((cx = cx₁ ∧ cx ≠ cx₂) ∨ (cx ≠ cx₁ ∧ cx = cx₂))) ∨
      (cx ≠ cu ∧ cx ≠ cx₁ ∧ cx ≠ cx₂) := by decide)
    (hy_one : (cy = cu ∧ cy ≠ cy₁ ∧ cy ≠ cy₂) ∨
      (cy ≠ cu ∧ ((cy = cy₁ ∧ cy ≠ cy₂) ∨ (cy ≠ cy₁ ∧ cy = cy₂))) ∨
      (cy ≠ cu ∧ cy ≠ cy₁ ∧ cy ≠ cy₂) := by decide)
    (hx₁_one : (cx₁ = cx ∧ cx₁ ≠ a₁ ∧ cx₁ ≠ s.endColor .l₁) ∨
      (cx₁ ≠ cx ∧ ((cx₁ = a₁ ∧ cx₁ ≠ s.endColor .l₁) ∨
        (cx₁ ≠ a₁ ∧ cx₁ = s.endColor .l₁))) ∨
      (cx₁ ≠ cx ∧ cx₁ ≠ a₁ ∧ cx₁ ≠ s.endColor .l₁) := by decide)
    (hx₂_one : (cx₂ = cx ∧ cx₂ ≠ a₂ ∧ cx₂ ≠ s.endColor .l₂) ∨
      (cx₂ ≠ cx ∧ ((cx₂ = a₂ ∧ cx₂ ≠ s.endColor .l₂) ∨
        (cx₂ ≠ a₂ ∧ cx₂ = s.endColor .l₂))) ∨
      (cx₂ ≠ cx ∧ cx₂ ≠ a₂ ∧ cx₂ ≠ s.endColor .l₂) := by decide)
    (hy₁_one : (cy₁ = cy ∧ cy₁ ≠ s.endColor .r₁ ∧ cy₁ ≠ c₁) ∨
      (cy₁ ≠ cy ∧ ((cy₁ = s.endColor .r₁ ∧ cy₁ ≠ c₁) ∨
        (cy₁ ≠ s.endColor .r₁ ∧ cy₁ = c₁))) ∨
      (cy₁ ≠ cy ∧ cy₁ ≠ s.endColor .r₁ ∧ cy₁ ≠ c₁) := by decide)
    (hy₂_one : (cy₂ = cy ∧ cy₂ ≠ s.endColor .r₂ ∧ cy₂ ≠ c₂) ∨
      (cy₂ ≠ cy ∧ ((cy₂ = s.endColor .r₂ ∧ cy₂ ≠ c₂) ∨
        (cy₂ ≠ s.endColor .r₂ ∧ cy₂ = c₂))) ∨
      (cy₂ ≠ cy ∧ cy₂ ≠ s.endColor .r₂ ∧ cy₂ ≠ c₂) := by decide)
    (hbal : (if cu = .one then 1 else 0) + (if cx = .one then 1 else 0) +
      (if cy = .one then 1 else 0) + (if cx₁ = .one then 1 else 0) +
      (if cx₂ = .one then 1 else 0) + (if cy₁ = .one then 1 else 0) +
      (if cy₂ = .one then 1 else 0) + s.oneCount =
      (if zc = .one then 1 else 0) + (if z₁ = .one then 1 else 0) +
      (if z₂ = .one then 1 else 0) + 6 := by decide) :
    H.treelikeSnark.HasKBisection 2 :=
  hasKBisection_of_scheme_aux hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
    cu cx cy cx₁ cx₂ cy₁ cy₂ s (Or.inr hin) (Or.inl hA2) hC1 hC2
    hs_l1 hs_l2 hs_r1 hs_r2 hu_ne_v hu_one hx_one hy_one hx₁_one hx₂_one hy₁_one hy₂_one hbal

private lemma hasKBisection_of_scheme_r2 {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    {a₁ a₂ c₁ c₂ z₁ z₂ zc vc : VertexColor}
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = a₁)
    (ha₂ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₂) = a₂)
    (hc₁ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) = c₁)
    (hc₂ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) = c₂)
    (hz₁ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = z₁)
    (hz₂ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = z₂)
    (hzc : c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = zc)
    (hvc : c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
      H.pruneThirdNeighbor_ne_leaf x hux huy,
      H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) = vc)
    (cu cx cy cx₁ cx₂ cy₁ cy₂ : VertexColor) (s : SimplePoleScheme)
    (hin : ¬ HasInternalSameNeighbor (fun p ↦ c' (.poleVert
      (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x) (H.succLeaf_symm_ne_self x)
        (H.succLeaf_ne_succLeaf_symm x).symm) p)) .r₂)
    (hA1 : a₁ = cx₁ → a₁ = z₁ := by decide)
    (hC1 : cy₁ = c₁ → c₁ = z₁ := by decide) (hC2 : cy₂ = c₂ → c₂ = z₂ := by decide)
    (hs_l1 : s.endColor .l₁ = cx₁ → s.hasSameNb .l₁ = false := by decide)
    (hs_l2 : s.endColor .l₂ = cx₂ → s.hasSameNb .l₂ = false := by decide)
    (hs_r1 : s.endColor .r₁ = cy₁ → s.hasSameNb .r₁ = false := by decide)
    (hs_r2 : s.endColor .r₂ = cy₂ → s.hasSameNb .r₂ = false := by decide)
    (hu_ne_v : cu ≠ vc := by decide)
    (hu_one : (cu = cx ∧ cu ≠ cy) ∨ (cu ≠ cx ∧ cu = cy) ∨ (cu ≠ cx ∧ cu ≠ cy) := by decide)
    (hx_one : (cx = cu ∧ cx ≠ cx₁ ∧ cx ≠ cx₂) ∨
      (cx ≠ cu ∧ ((cx = cx₁ ∧ cx ≠ cx₂) ∨ (cx ≠ cx₁ ∧ cx = cx₂))) ∨
      (cx ≠ cu ∧ cx ≠ cx₁ ∧ cx ≠ cx₂) := by decide)
    (hy_one : (cy = cu ∧ cy ≠ cy₁ ∧ cy ≠ cy₂) ∨
      (cy ≠ cu ∧ ((cy = cy₁ ∧ cy ≠ cy₂) ∨ (cy ≠ cy₁ ∧ cy = cy₂))) ∨
      (cy ≠ cu ∧ cy ≠ cy₁ ∧ cy ≠ cy₂) := by decide)
    (hx₁_one : (cx₁ = cx ∧ cx₁ ≠ a₁ ∧ cx₁ ≠ s.endColor .l₁) ∨
      (cx₁ ≠ cx ∧ ((cx₁ = a₁ ∧ cx₁ ≠ s.endColor .l₁) ∨
        (cx₁ ≠ a₁ ∧ cx₁ = s.endColor .l₁))) ∨
      (cx₁ ≠ cx ∧ cx₁ ≠ a₁ ∧ cx₁ ≠ s.endColor .l₁) := by decide)
    (hx₂_one : (cx₂ = cx ∧ cx₂ ≠ a₂ ∧ cx₂ ≠ s.endColor .l₂) ∨
      (cx₂ ≠ cx ∧ ((cx₂ = a₂ ∧ cx₂ ≠ s.endColor .l₂) ∨
        (cx₂ ≠ a₂ ∧ cx₂ = s.endColor .l₂))) ∨
      (cx₂ ≠ cx ∧ cx₂ ≠ a₂ ∧ cx₂ ≠ s.endColor .l₂) := by decide)
    (hy₁_one : (cy₁ = cy ∧ cy₁ ≠ s.endColor .r₁ ∧ cy₁ ≠ c₁) ∨
      (cy₁ ≠ cy ∧ ((cy₁ = s.endColor .r₁ ∧ cy₁ ≠ c₁) ∨
        (cy₁ ≠ s.endColor .r₁ ∧ cy₁ = c₁))) ∨
      (cy₁ ≠ cy ∧ cy₁ ≠ s.endColor .r₁ ∧ cy₁ ≠ c₁) := by decide)
    (hy₂_one : (cy₂ = cy ∧ cy₂ ≠ s.endColor .r₂ ∧ cy₂ ≠ c₂) ∨
      (cy₂ ≠ cy ∧ ((cy₂ = s.endColor .r₂ ∧ cy₂ ≠ c₂) ∨
        (cy₂ ≠ s.endColor .r₂ ∧ cy₂ = c₂))) ∨
      (cy₂ ≠ cy ∧ cy₂ ≠ s.endColor .r₂ ∧ cy₂ ≠ c₂) := by decide)
    (hbal : (if cu = .one then 1 else 0) + (if cx = .one then 1 else 0) +
      (if cy = .one then 1 else 0) + (if cx₁ = .one then 1 else 0) +
      (if cx₂ = .one then 1 else 0) + (if cy₁ = .one then 1 else 0) +
      (if cy₂ = .one then 1 else 0) + s.oneCount =
      (if zc = .one then 1 else 0) + (if z₁ = .one then 1 else 0) +
      (if z₂ = .one then 1 else 0) + 6 := by decide) :
    H.treelikeSnark.HasKBisection 2 :=
  hasKBisection_of_scheme_aux hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
    cu cx cy cx₁ cx₂ cy₁ cy₂ s (Or.inl hA1) (Or.inr hin) hC1 hC2
    hs_l1 hs_l2 hs_r1 hs_r2 hu_ne_v hu_one hx_one hy_one hx₁_one hx₂_one hy₁_one hy₂_one hbal

private lemma caseI_ext {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    (z₁ z₂ zc vc : VertexColor)
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = .one)
    (ha₂ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₂) = .one)
    (hc₁ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) = .one)
    (hc₂ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) = .one)
    (hz₁ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = z₁)
    (hz₂ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = z₂)
    (hzc : c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = zc)
    (hvc : c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
      H.pruneThirdNeighbor_ne_leaf x hux huy,
      H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) = vc) :
    H.treelikeSnark.HasKBisection 2 := by
  obtain ⟨hcA₀_mono, _, _, _, _, hvalid⟩ :=
    pruned_local_constraints hInt x hux huy hc' .one .one .one .one z₁ z₂ zc vc
      ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
  rcases z₁ with _ | _ <;> rcases z₂ with _ | _ <;>
    rcases zc with _ | _ <;> rcases vc with _ | _
  all_goals try exact absurd hvalid (by decide)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .two .one .one .two .two .two .two (.unbal .r₂ .one)
  · let A' := H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm
    let cA₀ : PetersenPoleVert → VertexColor := fun p ↦ c' (.poleVert A' p)
    by_cases hin : HasInternalSameNeighbor cA₀ .r₂
    · obtain ⟨_, hmonoA, hbalA, hl1A, hl2A, hcntA₀, _⟩ :=
        caseI_recolor_r₂ hcA₀_mono ha₁ ha₂ hin
      let cA := Function.update cA₀ .r₂ VertexColor.one.swap
      have hr1A : cA .r₁ = .one := by
        dsimp only [cA]; rw [Function.update_of_ne (by decide)]; exact ha₁
      have hr2A : cA .r₂ = .two := by
        dsimp only [cA]; rw [Function.update_self]; rfl
      have hcntA : (Finset.univ.filter fun p : PetersenPoleVert ↦ cA p = .one).card = 4 :=
        card_filter_one_of_isBalanced hbalA
      refine treelikeSnark_hasKBisection_of_spec
        { cu := .one, cx := .two, cy := .one, cx₁ := .two, cx₂ := .one, cy₁ := .two, cy₂ := .two
          cA := cA, cB := unbalancedPoleColoring .l₂ .one, hc' := hc'
          hcA_eq := fun p _ hp2 ↦ Function.update_of_ne hp2 _ cA₀
          hcA_mono := hmonoA, hcA_l1 := fun _ ↦ hl1A, hcA_l2 := fun _ ↦ hl2A
          hcA_r1 := fun h ↦ absurd (hr1A.symm.trans h) (by decide)
          hcA_r2 := fun h ↦ absurd (hr2A.symm.trans h) (by decide)
          hcB_mono := hasPoleMonochromaticProp_unbalancedPoleColoring .l₂ .one
          hcB_l1 := by simp
          hcB_l2 := by simp
          hcB_r1 := by simp
          hcB_r2 := by simp
          hcC_r1 := fun h ↦ absurd (h.trans hc₁) (by decide)
          hcC_r2 := fun h ↦ absurd (h.trans hc₂) (by decide)
          hu_ne_v := by rw [hvc]; decide
          hu_at_most_one := by decide
          hx_at_most_one := by decide
          hy_at_most_one := by decide
          hx₁_at_most_one := by simp [hr1A]
          hx₂_at_most_one := by simp [hr2A]
          hy₁_at_most_one := by simp [hc₁]
          hy₂_at_most_one := by simp [hc₂]
          hbal_one := by
            rw [hzc, hz₁, hz₂, show (Finset.univ.filter fun p : PetersenPoleVert ↦
              unbalancedPoleColoring .l₂ .one p = .one).card = 5 by simp, hcntA,
              show (Finset.univ.filter fun p : PetersenPoleVert ↦
                c' (.poleVert A' p) = .one).card = 5 from hcntA₀]
            decide }
    · exact hasKBisection_of_scheme_r2 hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
        .one .two .one .two .one .two .two (.ijBal .left .one .one) hin

private lemma caseII_ext {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    (z₁ z₂ zc vc : VertexColor)
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = .one)
    (ha₂ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₂) = .one)
    (hc₁ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) = .two)
    (hc₂ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) = .two)
    (hz₁ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = z₁)
    (hz₂ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = z₂)
    (hzc : c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = zc)
    (hvc : c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
      H.pruneThirdNeighbor_ne_leaf x hux huy,
      H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) = vc) :
    H.treelikeSnark.HasKBisection 2 := by
  obtain ⟨_, _, _, _, _, hvalid⟩ :=
    pruned_local_constraints hInt x hux huy hc' .one .one .two .two z₁ z₂ zc vc
      ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
  rcases z₁ with _ | _ <;> rcases z₂ with _ | _ <;>
    rcases zc with _ | _ <;> rcases vc with _ | _
  all_goals try exact absurd hvalid (by decide)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .two .one .two .two .two .one .one (.unbal .r₂ .one)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .one .two .two .one .one .one .one (.unbal .r₂ .two)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .two .one .one .two .two .two .two (.unbal .l₂ .one)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .one .one .two .two .two .one .one (.unbal .l₂ .two)

private lemma caseIII_ext {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    (z₁ z₂ zc vc : VertexColor)
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = .one)
    (ha₂ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₂) = .two)
    (hc₁ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) = .one)
    (hc₂ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) = .two)
    (hz₁ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = z₁)
    (hz₂ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = z₂)
    (hzc : c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = zc)
    (hvc : c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
      H.pruneThirdNeighbor_ne_leaf x hux huy,
      H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) = vc) :
    H.treelikeSnark.HasKBisection 2 := by
  obtain ⟨hcA₀_mono, _, _, _, _, hvalid⟩ :=
    pruned_local_constraints hInt x hux huy hc' .one .two .one .two z₁ z₂ zc vc
      ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
  let A' := H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
    (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm
  let cA₀ : PetersenPoleVert → VertexColor := fun p ↦ c' (.poleVert A' p)
  rcases z₁ with _ | _ <;> rcases z₂ with _ | _ <;>
    rcases zc with _ | _ <;> rcases vc with _ | _
  all_goals try exact absurd hvalid (by decide)
  · by_cases hin : HasInternalSameNeighbor cA₀ .r₂
    · obtain ⟨_, hmonoA, hbalA₀, hl1A, hl2A, hcntA_two, _⟩ :=
        caseIII_recolor_r₂ hcA₀_mono (by simpa using ha₁) ha₂ hin
      let cA := Function.update cA₀ .r₂ VertexColor.two.swap
      have hr1A : cA .r₁ = .one := by
        dsimp only [cA]; rw [Function.update_of_ne (by decide)]; exact ha₁
      have hr2A : cA .r₂ = .one := by
        dsimp only [cA]; rw [Function.update_self]; rfl
      have hcntA : (Finset.univ.filter fun p : PetersenPoleVert ↦ cA p = .one).card = 5 := by
        have htot := card_filter_one_add_card_filter_two cA
        rw [card_petersenPoleVert] at htot
        have htwo : (Finset.univ.filter fun p : PetersenPoleVert ↦ cA p = .two).card = 3 :=
          hcntA_two
        omega
      have hcntA₀ : (Finset.univ.filter fun p : PetersenPoleVert ↦ cA₀ p = .one).card = 4 :=
        card_filter_one_of_isBalanced hbalA₀
      refine treelikeSnark_hasKBisection_of_spec
        { cu := .one, cx := .one, cy := .two, cx₁ := .two, cx₂ := .two, cy₁ := .two, cy₂ := .one
          cA := cA, cB := allBalancedPoleColoring .one, hc' := hc'
          hcA_eq := fun p _ hp2 ↦ Function.update_of_ne hp2 _ cA₀
          hcA_mono := hmonoA, hcA_l1 := fun _ ↦ hl1A, hcA_l2 := fun _ ↦ hl2A
          hcA_r1 := fun h ↦ absurd (hr1A.symm.trans h) (by decide)
          hcA_r2 := fun h ↦ absurd (hr2A.symm.trans h) (by decide)
          hcB_mono := hasPoleMonochromaticProp_allBalancedPoleColoring .one
          hcB_l1 := by simp
          hcB_l2 := by simp
          hcB_r1 := by simp
          hcB_r2 := by simp
          hcC_r1 := fun h ↦ absurd (h.trans hc₁) (by decide)
          hcC_r2 := fun h ↦ absurd (h.trans hc₂) (by decide)
          hu_ne_v := by rw [hvc]; decide
          hu_at_most_one := by decide
          hx_at_most_one := by decide
          hy_at_most_one := by decide
          hx₁_at_most_one := by simp [hr1A]
          hx₂_at_most_one := by simp [hr2A]
          hy₁_at_most_one := by simp [hc₁]
          hy₂_at_most_one := by simp [hc₂]
          hbal_one := by
            rw [hzc, hz₁, hz₂, show (Finset.univ.filter fun p : PetersenPoleVert ↦
              allBalancedPoleColoring .one p = .one).card = 4 by simp, hcntA, hcntA₀]
            decide }
    · exact hasKBisection_of_scheme_r2 hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
        .one .one .two .two .two .two .one (.unbal .r₂ .one) hin
  · by_cases hin : HasInternalSameNeighbor cA₀ .r₁
    · obtain ⟨_, hmonoA, hbalA₀, hl1A, hl2A, hcntA, _⟩ :=
        caseIII_recolor_r₁ hcA₀_mono ha₁ ha₂ hin
      let cA := Function.update cA₀ .r₁ VertexColor.one.swap
      have hr1A : cA .r₁ = .two := by
        dsimp only [cA]; rw [Function.update_self]; rfl
      have hr2A : cA .r₂ = .two := by
        dsimp only [cA]; rw [Function.update_of_ne (by decide)]; exact ha₂
      have hcntA₀ : (Finset.univ.filter fun p : PetersenPoleVert ↦ cA₀ p = .one).card = 4 :=
        card_filter_one_of_isBalanced hbalA₀
      refine treelikeSnark_hasKBisection_of_spec
        { cu := .two, cx := .two, cy := .one, cx₁ := .one, cx₂ := .one, cy₁ := .two, cy₂ := .one
          cA := cA, cB := allBalancedPoleColoring .two, hc' := hc'
          hcA_eq := fun p hp1 _ ↦ Function.update_of_ne hp1 _ cA₀
          hcA_mono := hmonoA, hcA_l1 := fun _ ↦ hl1A, hcA_l2 := fun _ ↦ hl2A
          hcA_r1 := fun h ↦ absurd (hr1A.symm.trans h) (by decide)
          hcA_r2 := fun h ↦ absurd (hr2A.symm.trans h) (by decide)
          hcB_mono := hasPoleMonochromaticProp_allBalancedPoleColoring .two
          hcB_l1 := by simp
          hcB_l2 := by simp
          hcB_r1 := by simp
          hcB_r2 := by simp
          hcC_r1 := fun h ↦ absurd (h.trans hc₁) (by decide)
          hcC_r2 := fun h ↦ absurd (h.trans hc₂) (by decide)
          hu_ne_v := by rw [hvc]; decide
          hu_at_most_one := by decide
          hx_at_most_one := by decide
          hy_at_most_one := by decide
          hx₁_at_most_one := by simp [hr1A]
          hx₂_at_most_one := by simp [hr2A]
          hy₁_at_most_one := by simp [hc₁]
          hy₂_at_most_one := by simp [hc₂]
          hbal_one := by
            rw [hzc, hz₁, hz₂, show (Finset.univ.filter fun p : PetersenPoleVert ↦
              allBalancedPoleColoring .two p = .one).card = 4 by simp,
              show (Finset.univ.filter fun p : PetersenPoleVert ↦
                cA p = .one).card = 3 from hcntA, hcntA₀]
            decide }
    · exact hasKBisection_of_scheme_r1 hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
        .two .two .one .one .one .two .one (.unbal .r₁ .two) hin

private lemma caseIV_ext {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    (z₁ z₂ zc vc : VertexColor)
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = .one)
    (ha₂ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₂) = .two)
    (hc₁ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) = .two)
    (hc₂ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) = .one)
    (hz₁ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = z₁)
    (hz₂ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = z₂)
    (hzc : c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = zc)
    (hvc : c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
      H.pruneThirdNeighbor_ne_leaf x hux huy,
      H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) = vc) :
    H.treelikeSnark.HasKBisection 2 := by
  obtain ⟨_, _, _, _, _, hvalid⟩ :=
    pruned_local_constraints hInt x hux huy hc' .one .two .two .one z₁ z₂ zc vc
      ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
  rcases z₁ with _ | _ <;> rcases z₂ with _ | _ <;>
    rcases zc with _ | _ <;> rcases vc with _ | _
  all_goals try exact absurd hvalid (by decide)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .two .one .two .two .one .one .one (.allBal .two)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .one .two .two .one .one .one .one (.unbal .l₂ .two)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .two .one .one .two .two .two .two (.unbal .l₁ .one)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .one .two .one .two .one .two .two (.allBal .one)

private lemma caseV_c2_ext {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    (z₁ z₂ zc vc : VertexColor)
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = .one)
    (ha₂ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₂) = .one)
    (hc₁ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) = .one)
    (hc₂ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) = .two)
    (hz₁ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = z₁)
    (hz₂ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = z₂)
    (hzc : c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = zc)
    (hvc : c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
      H.pruneThirdNeighbor_ne_leaf x hux huy,
      H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) = vc) :
    H.treelikeSnark.HasKBisection 2 := by
  obtain ⟨_, _, _, _, _, hvalid⟩ :=
    pruned_local_constraints hInt x hux huy hc' .one .one .one .two z₁ z₂ zc vc
      ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
  rcases z₁ with _ | _ <;> rcases z₂ with _ | _ <;>
    rcases zc with _ | _ <;> rcases vc with _ | _
  all_goals try exact absurd hvalid (by decide)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .two .one .one .two .two .two .one (.ijBal .right .one .one)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .two .one .one .two .two .two .two (.unbal .r₁ .one)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .one .one .two .two .two .two .one (.allBal .one)

private lemma caseV_c1_ext {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    (z₁ z₂ zc vc : VertexColor)
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = .one)
    (ha₂ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₂) = .one)
    (hc₁ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) = .two)
    (hc₂ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) = .one)
    (hz₁ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = z₁)
    (hz₂ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = z₂)
    (hzc : c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = zc)
    (hvc : c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
      H.pruneThirdNeighbor_ne_leaf x hux huy,
      H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) = vc) :
    H.treelikeSnark.HasKBisection 2 := by
  obtain ⟨_, _, _, _, _, hvalid⟩ :=
    pruned_local_constraints hInt x hux huy hc' .one .one .two .one z₁ z₂ zc vc
      ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
  rcases z₁ with _ | _ <;> rcases z₂ with _ | _ <;>
    rcases zc with _ | _ <;> rcases vc with _ | _
  all_goals try exact absurd hvalid (by decide)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .two .one .one .two .two .one .two (.ijBal .right .two .two)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .two .one .one .two .two .two .two (.unbal .r₂ .one)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .one .one .two .two .two .one .two (.allBal .one)

private lemma caseV_a2_ext {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    (z₁ z₂ zc vc : VertexColor)
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = .one)
    (ha₂ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₂) = .two)
    (hc₁ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) = .one)
    (hc₂ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) = .one)
    (hz₁ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = z₁)
    (hz₂ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = z₂)
    (hzc : c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = zc)
    (hvc : c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
      H.pruneThirdNeighbor_ne_leaf x hux huy,
      H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) = vc) :
    H.treelikeSnark.HasKBisection 2 := by
  obtain ⟨_, _, _, _, _, hvalid⟩ :=
    pruned_local_constraints hInt x hux huy hc' .one .two .one .one z₁ z₂ zc vc
      ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
  rcases z₁ with _ | _ <;> rcases z₂ with _ | _ <;>
    rcases zc with _ | _ <;> rcases vc with _ | _
  all_goals try exact absurd hvalid (by decide)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .two .one .one .two .one .two .two (.ijBal .left .one .one)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .two .one .one .two .two .two .two (.unbal .l₁ .one)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .one .two .one .two .one .two .two (.allBal .one)

private lemma caseV_a1_ext {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    (z₁ z₂ zc vc : VertexColor)
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = .one)
    (ha₂ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₂) = .two)
    (hc₁ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₁) = .two)
    (hc₂ : c' (.poleVert (H.pruneNewLeaf hInt x hux huy) .l₂) = .two)
    (hz₁ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) false) = z₁)
    (hz₂ : c' (.leafSplit (H.pruneNewLeaf hInt x hux huy) true) = z₂)
    (hzc : c' (.treeVert (H.pruneNewLeaf hInt x hux huy).1) = zc)
    (hvc : c' (.treeVert ⟨H.pruneThirdNeighbor x hux huy,
      H.pruneThirdNeighbor_ne_leaf x hux huy,
      H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩) = vc) :
    H.treelikeSnark.HasKBisection 2 := by
  obtain ⟨_, _, _, _, _, hvalid⟩ :=
    pruned_local_constraints hInt x hux huy hc' .one .two .two .two z₁ z₂ zc vc
      ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
  rcases z₁ with _ | _ <;> rcases z₂ with _ | _ <;>
    rcases zc with _ | _ <;> rcases vc with _ | _
  all_goals try exact absurd hvalid (by decide)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .two .one .two .two .one .one .one (.allBal .two)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .one .two .two .one .one .one .one (.unbal .l₂ .two)
  · exact hasKBisection_of_scheme hInt x hux huy hc' ha₁ ha₂ hc₁ hc₂ hz₁ hz₂ hzc hvc
      .one .two .two .two .one .one .one (.ijBal .left .one .one)

private lemma hasKBisection_two_of_a1_eq_one {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {c' : TreelikeVert (H.pruneNearLeaves hInt x hux huy) → VertexColor}
    (hc' : HasVertexColorBisection (H.pruneNearLeaves hInt x hux huy).treelikeSnark 2 c')
    (ha₁ : c' (.poleVert (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
      (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) .r₁) = .one) :
    H.treelikeSnark.HasKBisection 2 := by
  let A' := H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
    (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm
  let z' := H.pruneNewLeaf hInt x hux huy
  rcases ha₂ : c' (.poleVert A' .r₂) with _ | _ <;>
    rcases hc₁ : c' (.poleVert z' .l₁) with _ | _ <;>
    rcases hc₂ : c' (.poleVert z' .l₂) with _ | _
  · exact caseI_ext hInt x hux huy hc' _ _ _ _ ha₁ ha₂ hc₁ hc₂ rfl rfl rfl rfl
  · exact caseV_c2_ext hInt x hux huy hc' _ _ _ _ ha₁ ha₂ hc₁ hc₂ rfl rfl rfl rfl
  · exact caseV_c1_ext hInt x hux huy hc' _ _ _ _ ha₁ ha₂ hc₁ hc₂ rfl rfl rfl rfl
  · exact caseII_ext hInt x hux huy hc' _ _ _ _ ha₁ ha₂ hc₁ hc₂ rfl rfl rfl rfl
  · exact caseV_a2_ext hInt x hux huy hc' _ _ _ _ ha₁ ha₂ hc₁ hc₂ rfl rfl rfl rfl
  · exact caseIII_ext hInt x hux huy hc' _ _ _ _ ha₁ ha₂ hc₁ hc₂ rfl rfl rfl rfl
  · exact caseIV_ext hInt x hux huy hc' _ _ _ _ ha₁ ha₂ hc₁ hc₂ rfl rfl rfl rfl
  · exact caseV_a1_ext hInt x hux huy hc' _ _ _ _ ha₁ ha₂ hc₁ hc₂ rfl rfl rfl rfl

/-- **Inductive reduction step** (`Manuscript.tex` lines 131–171, Figure 6 `biggersmaller.pdf`,
Cases I–V): if `H` has at least `2` internal vertices and `(x, H.succLeaf x)` are clockwise near
leaves with common tree neighbour `u`, then any $2$-bisection of the pruned treelike snark
extends to a $2$-bisection of `H.treelikeSnark`. -/
theorem exists_two_bisection_of_prune {H : CubicHalinGraph V D}
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (hpruned : (H.pruneNearLeaves hInt x hux huy).treelikeSnark.HasKBisection 2) :
    H.treelikeSnark.HasKBisection 2 := by
  obtain ⟨c', hc'⟩ := hasKBisection_iff_exists_vertexColor.mp hpruned
  let A' := H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
    (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm
  cases ha₁ : c' (.poleVert A' .r₁)
  · exact hasKBisection_two_of_a1_eq_one hInt x hux huy hc' ha₁
  · exact hasKBisection_two_of_a1_eq_one hInt x hux huy
      (hasVertexColorBisection_swap_comp hc') (by simp [A', ha₁])

end InductionCases

end Papers.arxiv_2102_07667
